//! The laboratory: five simulations, their results as CSV and their charts as SVG.
//!
//!     cargo run --release              all experiments; EXP-009 only if data/ is there
//!     cargo run --release -- exp011    one experiment

mod chart;
mod linear;
mod networks;
mod numbers;
mod random;
mod report;

use std::path::Path;
use std::time::Instant;
use std::{env, io};

type Experiment = (&'static str, fn(&Path) -> io::Result<()>);

const EXPERIMENTS: [Experiment; 5] = [
    ("exp008", report::random_networks),
    ("exp009", report::real_networks),
    ("exp010", report::spectra),
    ("exp011", report::artin),
    ("exp012", report::rings),
];

fn main() -> io::Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let chosen: Vec<String> = env::args().skip(1).collect();
    if let Some(name) = chosen.iter().find(|c| EXPERIMENTS.iter().all(|(name, _)| name != c)) {
        return Err(io::Error::other(format!("unknown experiment {name}; known: exp008 to exp012")));
    }
    for (name, run) in EXPERIMENTS {
        if chosen.is_empty() || chosen.iter().any(|c| c == name) {
            let start = Instant::now();
            run(root)?;
            println!("{name}: {:.1} s\n", start.elapsed().as_secs_f64());
        }
    }
    Ok(())
}
