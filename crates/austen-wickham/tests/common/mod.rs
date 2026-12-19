use austen_lib::gen_dsl::{DEFAULT_HEAP_BYTES, Region};

pub fn heap() -> Region {
    Region {
        base: 0x10000,
        size: DEFAULT_HEAP_BYTES,
    }
}
