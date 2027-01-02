mod cookie_timestamps;
mod determinism;
mod extension_headers;
mod full_send_buffer_busy_poll;
mod harness;
mod initial_window;
mod last_line;
mod neighbors;
mod next_hops;
#[cfg(feature = "packetdrill")]
mod packetdrill;
mod planted;
mod route_choice;
mod router_allowed;
#[cfg(feature = "smollet")]
mod second_judge;
mod stations;
mod syn_flood_arp_busy_poll;
mod thirdparty;
mod window_probe;
mod withdrawn_route;
mod wrong_octet;
mod zero_window_stall;

/// Runs the test `name` (in the module `module`, from `module_path!()`) in a
/// process of its own, where it runs `body`.
///
/// lwIP and `FreeRTOS` keep their state in the globals of a library one host
/// at a time holds in a process, and tests on other threads take no turns
/// with this one: a test that makes their hosts runs alone in its process.
/// This test binary runs again for the one test, with `DIFFTEST_ALONE`
/// naming it; its output is printed here and the test passes when it ran
/// and passed.
pub fn alone(module: &str, name: &str, body: impl FnOnce()) {
    let test = match module.split_once("::") {
        Some((_, path)) => format!("{path}::{name}"),
        None => name.to_owned(),
    };
    if std::env::var("DIFFTEST_ALONE").is_ok_and(|t| t == test) {
        body();
        return;
    }
    let out = std::process::Command::new(std::env::current_exe().expect("this test binary"))
        .args([test.as_str(), "--exact", "--include-ignored", "--nocapture"])
        .env("DIFFTEST_ALONE", &test)
        .output()
        .expect("the test binary runs");
    let stdout = String::from_utf8_lossy(&out.stdout);
    print!("{stdout}");
    eprint!("{}", String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{test} failed alone: {}", out.status);
    assert!(
        stdout.contains("test result: ok. 1 passed"),
        "{test} did not run alone"
    );
}
