//! Optional declarative packetdrill runner. No upstream command is executed.

use std::process::ExitCode;

use fictionet_difftest::suite::Turns;
use fictionet_difftest::{ours, packetdrill, scenarios, smol, stack::Stack};

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let Some(engine) = args.next() else {
        eprintln!(
            "usage: packetdrill ENGINE [--any-option-order] [--audited-syn-close|--audited-blocking-connect|--audited-local-close] FILE..."
        );
        return ExitCode::from(2);
    };
    let mut audited = None;
    let mut any_order = false;
    let mut result = 0;
    let mut files = 0;
    let turns = Turns::default();
    for path in args {
        let profile = match path.as_str() {
            "--audited-syn-close" => Some("syn-close"),
            "--audited-blocking-connect" => Some("blocking-connect"),
            "--audited-local-close" => Some("local-close"),
            _ => None,
        };
        if path == "--any-option-order" {
            any_order = true;
            continue;
        }
        if profile.is_some() {
            audited = profile;
            continue;
        }
        files += 1;
        let source = match std::fs::read_to_string(&path) {
            Ok(source) => source,
            Err(error) => {
                eprintln!("UNSUPPORTED {path}: {error}");
                result = 2;
                continue;
            }
        };
        let parsed = load(&source, audited, any_order);
        let script = match parsed {
            Ok(script) => script,
            Err(error) => {
                println!("UNSUPPORTED {path}: {error}");
                result = 2;
                continue;
            }
        };
        if engine == "syntax" {
            println!("SUPPORTED-SYNTAX {path}");
            continue;
        }
        let Some(mut subject) = subject(&engine, &turns) else {
            eprintln!("unsupported engine {engine}");
            return ExitCode::from(2);
        };
        let mode = match (audited, any_order) {
            (Some(_), _) => "AUDITED-PORT",
            (None, true) => "ANY-OPTION-ORDER",
            (None, false) => "DECLARATIVE",
        };
        result = result.max(report(
            mode,
            &engine,
            &path,
            packetdrill::run(&script, subject.as_mut()),
        ));
    }
    if files == 0 {
        eprintln!("no packetdrill files supplied");
        return ExitCode::from(2);
    }
    ExitCode::from(result)
}

/// Prints one run and gives its exit status: 0 pass, 1 fail, 2 unsupported.
fn report(
    mode: &str,
    engine: &str,
    path: &str,
    outcome: Result<(), packetdrill::Diagnostic>,
) -> u8 {
    match outcome {
        Ok(()) => {
            println!("{mode} PASS {engine} {path}");
            0
        }
        Err(error) if error.kind == packetdrill::Kind::Unsupported => {
            println!("{mode} UNSUPPORTED-AT-RUN {engine} {path}: {error}");
            2
        }
        Err(error) => {
            println!("{mode} FAIL {engine} {path}: {error}");
            1
        }
    }
}

fn load(
    source: &str,
    audited: Option<&str>,
    any_order: bool,
) -> Result<packetdrill::Script, packetdrill::Diagnostic> {
    match audited {
        Some("syn-close") => packetdrill::audited_syn_close(source),
        Some("blocking-connect") => packetdrill::audited_blocking_connect(source),
        Some(_) => packetdrill::audited_local_close(source),
        None if any_order => {
            packetdrill::parse(source).map(packetdrill::Script::with_any_option_order)
        }
        None => packetdrill::parse(source),
    }
}

fn subject(engine: &str, turns: &Turns) -> Option<Box<dyn Stack>> {
    // Only lwIP takes a turn.
    #[cfg(not(feature = "lwip"))]
    let _: &Turns = turns;
    let config = scenarios::subject_host(1);
    match engine {
        "fictionet" => Some(Box::new(ours::Host::new(&config, 0))),
        "smoltcp" => Some(Box::new(smol::Host::new(&config, 0))),
        #[cfg(feature = "lwip")]
        "lwip" => Some(Box::new(fictionet_difftest::lwip::Host::new(
            &config, 0, turns,
        ))),
        _ => None,
    }
}
