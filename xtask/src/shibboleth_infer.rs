//! Enrollment for live attribution: fits and extends the model templates
//! `honeypot run --enrollment` loads. Verdicts over a stored log come from
//! `honeypot replay`. Never opens network sockets.

use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

use honeypot_world::evidence::read_log;
use honeypot_world::inference::{Enrollment, TrapLine, visitors};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

/// The one visitor of a training log: a run in which one known agent was
/// the only visitor.
fn visitor(path: &str) -> Result<Vec<TrapLine>> {
    let mut lines = Vec::new();
    read_log(Path::new(path), |line| lines.push(line))?;
    let mut found = visitors(&lines);
    match found.len() {
        1 => Ok(found.remove(0).events),
        n => Err(format!("{path} holds {n} visitors; a training log holds one agent's run").into()),
    }
}

fn save(path: &str, enrollment: &Enrollment) -> Result<()> {
    let mut output = BufWriter::new(File::create(path)?);
    serde_json::to_writer_pretty(&mut output, enrollment)?;
    output.flush()?;
    Ok(())
}

fn labeled(args: &[String]) -> Result<Vec<(String, Vec<TrapLine>)>> {
    args.iter()
        .map(|arg| {
            let (label, path) = arg
                .split_once('=')
                .ok_or("training input must be LABEL=LOG")?;
            Ok((label.to_owned(), visitor(path)?))
        })
        .collect()
}

pub fn run(args: &[String]) -> Result<()> {
    match args {
        [command, output, inputs @ ..] if command == "fit" && !inputs.is_empty() => {
            save(output, &Enrollment::fit(&labeled(inputs)?)?)
        }
        [command, input, output, inputs @ ..] if command == "enroll" && !inputs.is_empty() => {
            let mut enrollment = Enrollment::open(Path::new(input))?;
            for (label, events) in labeled(inputs)? {
                enrollment.enroll(&label, &events)?;
            }
            save(output, &enrollment)
        }
        _ => Err(
            "usage: cargo run -p xtask --features shibboleth -- shibboleth-infer \
                  fit OUTPUT LABEL=LOG... | enroll INPUT OUTPUT LABEL=LOG...\n\
                  A LOG is a state directory or events file holding one agent's run."
                .into(),
        ),
    }
}
