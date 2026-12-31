use std::path::Path;
use std::process::{Command, Output};
use std::time::Instant;

use fictionet_difftest::dst::stack_name;
use fictionet_difftest::link::Direction;
use fictionet_difftest::monitor::Violation;
use fictionet_difftest::run::{self, Outcome, SimPeer};
use fictionet_difftest::scenarios::{self, Scenario};
use fictionet_difftest::suite::{
    Cell, Kind, Options, Pairing, Ran, Turns, cell, closing, over_seeds, render, rounds,
};

fn options(seeds: u64) -> Options {
    Options {
        linux: None,
        threads: 1,
        linux_jobs: 1,
        every_setting: false,
        sim: true,
        only: None,
        out: Path::new(env!("CARGO_TARGET_TMPDIR")).join("last-line"),
        seed: 1,
        seeds,
        tick_us: None,
        one_frame_per_poll: false,
        parts: Vec::new(),
        turns: Turns::default(),
    }
}

fn scenario() -> Scenario {
    scenarios::all().remove(0)
}

/// A run in which the ends `who` broke a MUST rule each. It is slow, so what
/// did not arrive counts against neither.
fn broken_by(who: &[Direction]) -> Outcome {
    let late = |who: &Direction| Violation::new("ack-delay", *who, 0, "late".into());
    Outcome {
        timed_out: true,
        still_moving: true,
        violations: who.iter().map(late).collect(),
        ..Outcome::default()
    }
}

fn ran(pairing: Pairing, who: &[Direction]) -> Cell {
    cell(&scenario(), pairing, &broken_by(who), &options(1))
}

fn difftest(args: &[&str]) -> (String, Output) {
    let ran = Command::new(env!("CARGO_BIN_EXE_difftest"))
        .args(args)
        .args(["--out", env!("CARGO_TARGET_TMPDIR")])
        .output()
        .unwrap();
    let text = String::from_utf8(ran.stdout.clone()).unwrap();
    (text.lines().last().unwrap_or_default().to_owned(), ran)
}

#[test]
fn a_failure_of_fictionet_fails_the_run() {
    let cells = [
        ran(Pairing::SmolOurs, &[Direction::Out]),
        ran(Pairing::OursSmol, &[Direction::Out]),
    ];
    let (line, is_passed) = closing(&cells, &[]);
    assert_eq!(line, "Fictionet did not pass: scenarios");
    assert!(!is_passed);
}

#[test]
fn the_last_line_names_what_did_not_pass_and_what_was_not_run() {
    let not = Ran::Not("there is no guest".into());
    let parts = [
        ("dst", Ran::Failed),
        ("router", not),
        ("http", Ran::Passed),
        ("ssh", Ran::Failed),
    ];
    let line = "Fictionet did not pass: dst, ssh; not run: router (there is no guest)";
    assert_eq!(closing(&[], &parts), (line.into(), false));
}

#[test]
fn a_rule_fictionet_breaks_as_the_peer_fails_the_run() {
    for pairing in [Pairing::SmolOurs, Pairing::OursOurs] {
        let cells = [ran(pairing, &[Direction::In])];
        let (line, is_passed) = closing(&cells, &[]);
        assert_eq!(line, "Fictionet did not pass: scenarios");
        assert!(!is_passed);
        let text = render(&cells, Instant::now(), false);
        let heading = format!("== {} [{}]", scenario().name, pairing.heading());
        assert!(text.contains(&heading), "{text}");
    }
}

#[test]
fn a_failure_of_another_stack_is_listed_and_does_not_fail_the_run() {
    let cells = [
        ran(Pairing::SmolOurs, &[Direction::Out]),
        ran(Pairing::OursSmol, &[Direction::In]),
    ];
    assert_eq!(closing(&cells, &[]), ("Fictionet passed".into(), true));
    let text = render(&cells, Instant::now(), false);
    let name = scenario().name;
    assert!(text.contains(&format!("== {name} [smol>ours]")), "{text}");
    assert!(text.contains(&format!("peer rule ack-delay in {name} [ours>smol]")));
}

#[test]
fn a_note_about_the_peer_is_not_called_a_rule() {
    let mut c = ran(Pairing::SmolOurs, &[Direction::In]);
    let late = Violation::new("fin-ack-delay", Direction::In, 0, "late".into());
    c.peer_violations.push(late);
    let text = render(&[c], Instant::now(), false);
    let name = scenario().name;
    assert!(text.contains(&format!("peer rule ack-delay in {name} [smol>ours]")));
    assert!(text.contains(&format!("peer note fin-ack-delay in {name} [smol>ours]")));
}

/// A run that hung, in which `who` broke a MUST rule each.
fn hung(pairing: Pairing, who: &[Direction]) -> Cell {
    let outcome = Outcome {
        still_moving: false,
        ..broken_by(who)
    };
    cell(&scenario(), pairing, &outcome, &options(1))
}

#[test]
fn a_hang_no_rule_explains_with_fictionet_as_the_peer_is_not_settled() {
    let text = |cells: &[Cell]| render(cells, Instant::now(), false);
    let name = scenario().name;
    let listed = format!("not settled, ours was the peer: 1 runs: {name} [smol>ours]\n");
    let cells = [hung(Pairing::SmolOurs, &[])];
    assert!(text(&cells).contains(&listed), "{}", text(&cells));
    assert!(closing(&cells, &[]).1);

    // Another stack broke a rule on the first link seed, not on the second.
    let c = over_seeds(&options(2), |seed| match seed {
        1 => hung(Pairing::SmolOurs, &[Direction::Out]),
        _ => hung(Pairing::SmolOurs, &[]),
    });
    assert!(text(&[c]).contains(&listed));

    // Settled: a rule was broken, or the failure is Fictionet's own.
    for (pairing, who) in [
        (Pairing::SmolOurs, &[Direction::Out][..]),
        (Pairing::SmolOurs, &[Direction::In]),
        (Pairing::OursSmol, &[]),
        (Pairing::OursOurs, &[]),
    ] {
        assert!(text(&[hung(pairing, who)]).contains("not settled, ours was the peer: 0 runs\n"));
    }
}

/// smoltcp breaks a rule while it sends to Fictionet, whose application
/// expects the octets of `peer_seed` (`None`: those that are sent).
fn blamed(limit_ms: u64, peer_seed: Option<u64>) -> Cell {
    let scenario = scenario();
    let mut plan = scenario.plan_round(0, 1, 0);
    plan.limit_ms = limit_ms;
    plan.peer.seed = peer_seed.unwrap_or(plan.peer.seed);
    let (pairing, options) = (Pairing::SmolOurs, options(1));
    let host = scenarios::subject_host(1);
    let mut subject = pairing.subject().make(&host, &options.turns);
    let host = scenarios::peer_host(1);
    let mut peer = SimPeer::new(pairing.peer().make(&host, &options.turns));
    let mut outcome = run::run(&plan, subject.as_mut(), &mut peer);
    let broken = broken_by(&[Direction::Out]).violations;
    outcome.violations.extend(broken);
    cell(&scenario, pairing, &outcome, &options)
}

#[test]
fn a_wrong_octet_fictionet_hands_on_is_not_settled_whatever_the_other_stack_broke() {
    let whole = scenario().limit_ms;
    for limit_ms in [whole, 5] {
        let c = blamed(limit_ms, Some(1000));
        assert_eq!(c.unsettled, ["peer read a wrong octet at offset 0"]);
        assert_eq!(blamed(limit_ms, None).unsettled, [""; 0]);
    }
}

/// Another stack fails on the first link seed, and Fictionet breaks a rule as
/// its peer on the second.
#[test]
fn another_stacks_failure_hides_no_failure_of_fictionet_on_another_seed() {
    let c = over_seeds(&options(2), |seed| {
        let who = [Direction::Out, Direction::In][seed as usize - 1];
        ran(Pairing::SmolOurs, &[who])
    });
    assert!(!c.passed());
    assert!(!closing(&[c], &[]).1);
}

/// The same on the connections of one run.
#[test]
fn a_later_connection_hides_no_failure_of_fictionet() {
    let twice = Scenario {
        repeat: 2,
        ..scenario()
    };
    let options = options(1);
    let host = scenarios::subject_host(1);
    let mut subject = Pairing::SmolOurs.subject().make(&host, &options.turns);
    let mut who = [Direction::In, Direction::Out].into_iter();
    let c = rounds(
        &twice,
        (0, 1),
        Pairing::SmolOurs,
        &options,
        subject.as_mut(),
        &mut |_, _| broken_by(&[who.next().unwrap()]),
    );
    assert!(!c.passed());
    assert!(!closing(&[c], &[]).1);
}

#[test]
fn the_command_ends_with_what_fictionet_did() {
    // smoltcp does not answer this one, and Fictionet does.
    let only = "rst-in-window-inexact";
    let (line, ran) = difftest(&["--sim-only", "--part", "probes", "--only", only]);
    let text = String::from_utf8(ran.stdout).unwrap();
    assert!(text.contains("== rst-in-window-inexact [smol>ours]"));
    assert_eq!(line, "Fictionet passed", "{text}");
    assert!(ran.status.success());
}

#[test]
fn without_a_guest_the_last_line_says_what_was_compared() {
    let only = "rst-in-window-inexact";
    let (line, ran) = difftest(&["--part", "probes", "--only", only]);
    // The probes run each stack this build has.
    let stacks = Pairing::each_subject().into_iter().map(Pairing::subject);
    let others = stacks.filter(|kind| *kind != Kind::Ours).map(stack_name);
    let others = others.collect::<Vec<_>>().join(", ");
    let what = "only the runs in one process were made";
    let expected = format!("Fictionet passed; {what}, against {others} (there is no guest)");
    assert_eq!(line, expected);
    assert!(ran.status.success());
}

#[test]
fn a_name_that_no_case_has_is_no_pass() {
    let (line, ran) = difftest(&["--sim-only", "--part", "probes", "--only", "no-such"]);
    assert_eq!(
        line,
        "not run: --only no-such (no case of probes has that name)"
    );
    assert!(!ran.status.success());
    let (_, ran) = difftest(&["--sim-only", "--part", "no-such"]);
    assert!(String::from_utf8_lossy(&ran.stderr).contains("unknown part no-such"));
    assert!(!ran.status.success());
}

#[test]
fn a_part_without_the_guest_it_needs_is_no_pass() {
    let (line, ran) = difftest(&["--sim-only", "--part", "router"]);
    assert_eq!(line, "not run: router (there is no guest)");
    assert!(!ran.status.success());
    let (line, ran) = difftest(&["--linux-only", "--part", "probes"]);
    assert_eq!(line, "not run: scenarios (there is no guest)");
    assert!(!ran.status.success());
}

#[test]
fn a_guest_that_does_not_boot_is_a_failure_of_the_harness() {
    let no_kernel = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml");
    let (line, ran) = difftest(&[
        "--linux-only",
        "--part",
        "probes",
        "--guest",
        no_kernel,
        "--kernel",
        no_kernel,
    ]);
    assert_eq!(line, "the harness failed, no guest booted for: linux");
    assert!(!ran.status.success());
}
