#![forbid(unsafe_code)]

pub mod analysis;
pub mod arch;
pub mod core;
pub mod ir;
pub mod loader;

pub const VERSION: &str = env!("CARGO_PKG_VERSION");
