use crate::gen_dsl::{Incoming, Region};

pub trait AddressLogic {
    type Addr;
    type Bool;

    fn add(&self, addr: &Self::Addr, bytes: u64) -> Self::Addr;
    fn known_distance(&self, from: &Self::Addr, to: &Self::Addr) -> Option<u64>;
    fn nonnull(&self, addr: &Self::Addr) -> Self::Bool;
    fn le(&self, left: &Self::Addr, right: &Self::Addr) -> Self::Bool;
    fn at_least(&self, addr: &Self::Addr, bound: u64) -> Self::Bool;
    fn at_most(&self, addr: &Self::Addr, bound: u64) -> Self::Bool;
    fn congruent(&self, addr: &Self::Addr, value: u64, modulus: u64) -> Self::Bool;
    fn all(&self, conjuncts: impl IntoIterator<Item = Self::Bool>) -> Self::Bool;
    fn any(&self, disjuncts: impl IntoIterator<Item = Self::Bool>) -> Self::Bool;
}

struct Concrete;

impl AddressLogic for Concrete {
    type Addr = u64;
    type Bool = bool;

    fn add(&self, addr: &u64, bytes: u64) -> u64 {
        addr.wrapping_add(bytes)
    }
    fn known_distance(&self, from: &u64, to: &u64) -> Option<u64> {
        Some(to.wrapping_sub(*from))
    }
    fn nonnull(&self, addr: &u64) -> bool {
        *addr != 0
    }
    fn le(&self, left: &u64, right: &u64) -> bool {
        left <= right
    }
    fn at_least(&self, addr: &u64, bound: u64) -> bool {
        *addr >= bound
    }
    fn at_most(&self, addr: &u64, bound: u64) -> bool {
        *addr <= bound
    }
    fn congruent(&self, addr: &u64, value: u64, modulus: u64) -> bool {
        addr % modulus == value % modulus
    }
    fn all(&self, conjuncts: impl IntoIterator<Item = bool>) -> bool {
        conjuncts.into_iter().all(|b| b)
    }
    fn any(&self, disjuncts: impl IntoIterator<Item = bool>) -> bool {
        disjuncts.into_iter().any(|b| b)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct WriteSpan {
    region: Region,
    boundaries: Vec<u64>,
}

impl WriteSpan {
    fn admits<L: AddressLogic>(
        &self,
        logic: &L,
        first: &L::Addr,
        last: &L::Addr,
        end: &L::Addr,
        element_bytes: u64,
        grid: bool,
    ) -> L::Bool {
        let bounds = self.region;
        let boundaries: &[u64] = if element_bytes > 1 {
            &self.boundaries
        } else {
            &[]
        };
        let in_bounds = [
            logic.at_least(first, bounds.base),
            logic.at_most(last, bounds.base + bounds.size - element_bytes),
        ];
        let boundary_ok = |&boundary: &u64| {
            let outside = logic.any([
                logic.at_least(first, boundary),
                logic.at_most(end, boundary),
            ]);
            if grid {
                logic.any([
                    outside,
                    logic.all([
                        logic.congruent(first, boundary, element_bytes),
                        logic.congruent(last, boundary, element_bytes),
                    ]),
                ])
            } else {
                outside
            }
        };
        logic.all(
            in_bounds
                .into_iter()
                .chain(boundaries.iter().map(boundary_ok)),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WriteSpans {
    regions: Vec<Region>,
    spans: Vec<WriteSpan>,
}

impl WriteSpans {
    pub fn new(incoming: &Incoming) -> Self {
        let mut regions: Vec<_> = incoming
            .write_regions()
            .map(|(_, region)| region)
            .filter(|region| region.size > 0)
            .collect();
        regions.sort_unstable_by_key(|region| region.base);
        let mut spans: Vec<WriteSpan> = Vec::with_capacity(regions.len());
        for &region in &regions {
            if let Some(span) = spans.last_mut()
                && span.region.base + span.region.size == region.base
            {
                span.boundaries.push(region.base);
                span.region.size += region.size;
            } else {
                spans.push(WriteSpan {
                    region,
                    boundaries: Vec::new(),
                });
            }
        }
        Self { regions, spans }
    }

    pub fn regions(&self) -> &[Region] {
        &self.regions
    }

    pub fn admits<L: AddressLogic>(
        &self,
        logic: &L,
        first: &L::Addr,
        last: &L::Addr,
        element_bytes: u64,
    ) -> Run<L> {
        let ordered = logic.all([logic.nonnull(first), logic.le(first, last)]);
        let end = logic.add(last, element_bytes);
        if element_bytes == 0 {
            return Run {
                valid: ordered,
                end,
                length: Some(0),
            };
        }
        let distance = logic.known_distance(first, last);
        let single = distance == Some(0);
        let length = distance.map(|d| d.wrapping_add(element_bytes));
        let min_span_size = length.unwrap_or(0).max(element_bytes);
        let grid = element_bytes > 1 && !single;
        let contained = || {
            logic.any(
                self.spans
                    .iter()
                    .filter(|span| min_span_size <= span.region.size)
                    .map(|span| span.admits(logic, first, last, &end, element_bytes, grid)),
            )
        };
        let valid = logic.all(std::iter::once(ordered).chain(std::iter::once_with(contained)));
        Run { valid, end, length }
    }

    pub fn admit(&self, first: u64, last: u64, element_bytes: u64) -> Option<Region> {
        let run = self.admits(&Concrete, &first, &last, element_bytes);
        run.valid.then(|| Region {
            base: first,
            size: run
                .length
                .expect("the concrete reading knows every distance"),
        })
    }
}

pub struct Run<L: AddressLogic> {
    pub valid: L::Bool,
    pub end: L::Addr,
    pub length: Option<u64>,
}
