pub(crate) mod diagnostics;
mod human;
mod jsonl;
mod style;

use std::io::IsTerminal;
use std::sync::Arc;

use austen_lib::observe::{Reporter, RunObserver, Tee};

pub use human::HumanRenderer;
pub use jsonl::JsonlRenderer;

pub(crate) fn count(value: u64) -> String {
    indicatif::HumanCount(value).to_string()
}

fn rate(value: f64) -> String {
    count(value.round() as u64)
}

pub(crate) fn counted(value: u64, noun: &str) -> String {
    let suffix = if value == 1 { "" } else { "s" };
    format!("{} {noun}{suffix}", count(value))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum When {
    #[default]
    Auto,
    Always,
    Never,
}

impl std::str::FromStr for When {
    type Err = ();

    fn from_str(s: &str) -> Result<Self, ()> {
        match s {
            "auto" => Ok(When::Auto),
            "always" => Ok(When::Always),
            "never" => Ok(When::Never),
            _ => Err(()),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Verbosity {
    pub quiet: bool,
    pub level: u8,
}

pub const TRACE_INPUTS_LEVEL: u8 = 3;

impl Verbosity {
    pub fn verbose(self) -> bool {
        self.level > 0 && !self.quiet
    }

    pub fn filter(self) -> String {
        if self.quiet {
            return "off".to_string();
        }
        match self.level {
            0 => "warn".to_string(),
            1 => "warn,austen=debug,austen::input=off".to_string(),
            2 => "warn,austen=trace,austen::input=off".to_string(),
            _ => "warn,austen=trace".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Output {
    pub progress: When,
    pub color: When,
    pub verbosity: Verbosity,
    pub events: Option<std::path::PathBuf>,
}

impl Output {
    pub(crate) fn colors_on(&self) -> bool {
        match self.color {
            When::Always => true,
            When::Never => false,
            When::Auto => {
                anstream::AutoStream::choice(&std::io::stderr()) != anstream::ColorChoice::Never
            }
        }
    }

    pub fn dynamic(&self) -> bool {
        match self.progress {
            When::Always => true,
            When::Never => false,
            When::Auto => std::io::stderr().is_terminal(),
        }
    }

    pub fn reporter(&self) -> std::io::Result<Reporter> {
        let mut sinks: Vec<Arc<dyn RunObserver>> = Vec::new();
        let human = (!self.verbosity.quiet).then(|| Arc::new(HumanRenderer::new(self)));
        if let Some(human) = &human {
            sinks.push(human.clone());
        }
        if let Some(dest) = &self.events {
            sinks.push(Arc::new(JsonlRenderer::open(dest)?));
        }
        diagnostics::set_renderer(human.as_ref());
        Ok(match sinks.len() {
            0 => Reporter::silent(),
            1 => Reporter::new(sinks.pop().expect("one sink")),
            _ => Reporter::new(Arc::new(Tee(sinks))),
        })
    }
}
