//! Start both ends of a real client test in their own network namespace.
use std::process::Command;

/// The parent waits for this exact test in a fresh namespace. Only the
/// child may open a listener or run a client. Any setup failure is fatal.
pub fn run(test: impl FnOnce()) {
    const PARENT: &str = "FICTIONET_TEST_PARENT_NET";
    let namespace = std::fs::read_link("/proc/self/ns/net").unwrap();
    let Some(parent) = std::env::var_os(PARENT) else {
        let thread = std::thread::current();
        let name = thread.name().expect("named test thread");
        assert_ne!(name, "main");
        let status = Command::new("unshare")
            .args(["-Urn", "--"])
            .arg(std::env::current_exe().unwrap())
            .args(["--ignored", "--exact", name, "--nocapture"])
            .env(PARENT, namespace)
            .status()
            .expect("error starting unshare -Urn for the client test");
        assert!(
            status.success(),
            "error running {name} under unshare -Urn ({status}). Client tests need unprivileged user and network namespaces. Check the host policy if unshare was denied."
        );
        return;
    };
    assert_ne!(namespace.as_os_str(), parent);
    let devices = std::fs::read_to_string("/proc/net/dev").unwrap();
    let names: Vec<_> = devices
        .lines()
        .filter_map(|s| s.split_once(':'))
        .map(|(name, _)| name.trim())
        .collect();
    assert_eq!(names, ["lo"]);
    assert!(
        Command::new("ip")
            .args(["link", "set", "lo", "up"])
            .status()
            .unwrap()
            .success()
    );
    test();
}
