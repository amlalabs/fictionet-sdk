//! Linux set up in other ways: what a guest's kernel and its sockets are
//! told before a scenario, drawn from a seed or written by hand.
//!
//! A setup is a list of `name=value` words. Each name is one line of
//! `SYSCTLS`, of `SOCKET` or one of the interface's words (`IFACE`);
//! what a setup does not name stays as the kernel starts, so the words
//! alone say how the guest was set up. `--linux-setup "cc=bbr sack=0"`
//! sets one by hand, so a finding shrinks by leaving words out.

use std::fmt;
use std::time::Duration;

use crate::app::{Mode, Role};
use crate::dst::plan::Rng;
use crate::vm::Vm;

/// A kernel setting: its word, its key under `/proc/sys`, and the values a
/// draw takes besides the kernel's own. Commas stand for spaces.
struct Sysctl(&'static str, &'static str, &'static [&'static str]);

const SYSCTLS: [Sysctl; 31] = [
    Sysctl(
        "cc",
        "net/ipv4/tcp_congestion_control",
        &["reno", "bbr", "dctcp", "bbr", "reno"],
    ),
    Sysctl("sack", "net/ipv4/tcp_sack", &["0"]),
    Sysctl("dsack", "net/ipv4/tcp_dsack", &["0"]),
    Sysctl("fack", "net/ipv4/tcp_fack", &["1"]),
    // 0: no RACK; 2 and 4: its reordering window fixed, and DUPTHRESH.
    Sysctl("recovery", "net/ipv4/tcp_recovery", &["0", "2", "4"]),
    Sysctl("early_retrans", "net/ipv4/tcp_early_retrans", &["0"]),
    Sysctl("frto", "net/ipv4/tcp_frto", &["0"]),
    // 2: without the random offset. Only where the scenario has them on.
    Sysctl("ts", "net/ipv4/tcp_timestamps", &["2"]),
    Sysctl("wscale", "net/ipv4/tcp_window_scaling", &["0"]),
    // 3 and up: accurate ECN, which only new kernels have.
    Sysctl("ecn", "net/ipv4/tcp_ecn", &["0", "1", "3"]),
    Sysctl("tw_reuse", "net/ipv4/tcp_tw_reuse", &["0", "1"]),
    Sysctl("fin_timeout", "net/ipv4/tcp_fin_timeout", &["1", "5"]),
    Sysctl(
        "rmem",
        "net/ipv4/tcp_rmem",
        &[
            "2304,2304,2304",
            "4096,8192,16384",
            "4096,32768,262144",
            "4096,1048576,33554432",
        ],
    ),
    Sysctl(
        "wmem",
        "net/ipv4/tcp_wmem",
        &["4608,4608,4608", "4096,8192,16384", "4096,1048576,33554432"],
    ),
    Sysctl("autotune", "net/ipv4/tcp_moderate_rcvbuf", &["0"]),
    Sysctl("win_scale", "net/ipv4/tcp_adv_win_scale", &["-2", "2"]),
    Sysctl("shrink", "net/ipv4/tcp_shrink_window", &["1"]),
    Sysctl("mtu_probing", "net/ipv4/tcp_mtu_probing", &["1", "2"]),
    Sysctl("base_mss", "net/ipv4/tcp_base_mss", &["512"]),
    Sysctl("min_snd_mss", "net/ipv4/tcp_min_snd_mss", &["512"]),
    Sysctl("cookies", "net/ipv4/tcp_syncookies", &["0", "2"]),
    Sysctl("overflow", "net/ipv4/tcp_abort_on_overflow", &["1"]),
    Sysctl("autocork", "net/ipv4/tcp_autocorking", &["0"]),
    Sysctl("tso_segs", "net/ipv4/tcp_min_tso_segs", &["1", "16"]),
    Sysctl("idle_restart", "net/ipv4/tcp_slow_start_after_idle", &["0"]),
    Sysctl("metrics", "net/ipv4/tcp_no_metrics_save", &["0"]),
    Sysctl(
        "comp_sack",
        "net/ipv4/tcp_comp_sack_delay_ns",
        &["0", "10000000"],
    ),
    Sysctl("pingpong", "net/ipv4/tcp_pingpong_thresh", &["1", "10"]),
    Sysctl("no_pmtu", "net/ipv4/ip_no_pmtu_disc", &["1", "3"]),
    Sysctl("rfc1337", "net/ipv4/tcp_rfc1337", &["1"]),
    Sysctl("fastopen", "net/ipv4/tcp_fastopen", &["1543"]),
];

/// The words the guest's `tcp` commands take (`guest/src/tcp.rs`), and the
/// values a draw takes.
const SOCKET: [(&str, &[&str]); 16] = [
    // The kernel sizes the buffers, and grows them as the stream needs.
    ("buffers", &["auto"]),
    ("cork", &["1"]),
    ("quickack", &["0", "1"]),
    ("notsent", &["1", "4096", "65536"]),
    ("rcvlowat", &["2", "1000", "4096"]),
    ("clamp", &["1000", "5000", "40000"]),
    ("tos", &["2", "16", "184"]),
    ("defer", &["1"]),
    ("linger_s", &["1", "10"]),
    ("zerocopy", &["1"]),
    ("more", &["1"]),
    ("tfo", &["1"]),
    ("mptcp", &["1"]),
    ("pmtudisc", &["0", "2", "3"]),
    ("thin", &["1"]),
    // Urgent octets stay in the stream, as RFC 9293 3.8.5 has them.
    ("oob_inline", &["1"]),
];

/// The interface's words: the route's metrics, the card's offloads and the
/// queueing discipline (`delay` and `rate` hold packets back in order).
const IFACE: [(&str, &[&str]); 11] = [
    ("route_mtu", &["1280", "1300", "1492"]),
    ("route_mtu_lock", &["1280", "1400"]),
    ("advmss", &["216", "536", "1220"]),
    ("initcwnd", &["1", "2", "40"]),
    ("initrwnd", &["2", "40"]),
    ("rto_min", &["5", "1000"]),
    ("gso", &["0"]),
    ("gro", &["0"]),
    ("qdisc", &["fq"]),
    ("delay", &["3", "30"]),
    ("rate", &["125000", "1250000"]),
];

/// A setup: its words, in order.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LinuxSetup(Vec<(String, String)>);

impl fmt::Display for LinuxSetup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("plain");
        }
        for (i, (word, value)) in self.0.iter().enumerate() {
            let space = if i == 0 { "" } else { " " };
            write!(f, "{space}{word}={value}")?;
        }
        Ok(())
    }
}

impl std::str::FromStr for LinuxSetup {
    type Err = String;

    /// `plain`, or words `name=value` with spaces between.
    fn from_str(text: &str) -> Result<Self, String> {
        let mut words = Vec::new();
        for word in text.split_whitespace().filter(|w| *w != "plain") {
            let (name, value) = word
                .split_once('=')
                .ok_or_else(|| format!("{word}: a setup's words are name=value"))?;
            let known = SYSCTLS.iter().any(|s| s.0 == name)
                || SOCKET.iter().chain(&IFACE).any(|(n, _)| *n == name);
            if !known {
                return Err(format!("{name}: no such word of a setup"));
            }
            words.push((name.to_owned(), value.to_owned()));
        }
        Ok(Self(words))
    }
}

impl LinuxSetup {
    /// Whether its listeners answer every SYN with a SYN cookie.
    #[must_use]
    pub fn syn_cookies(&self) -> bool {
        self.get("cookies") == Some("2")
    }

    /// The number the word `name` sets, if the kernel took it: `unknown` are
    /// the words it did not.
    #[must_use]
    pub fn number(&self, name: &str, unknown: &[String]) -> Option<u64> {
        let refused = |w: &String| w.split('=').next() == Some(name);
        if unknown.iter().any(refused) {
            return None;
        }
        self.get(name)?.parse().ok()
    }

    /// The setup of `seed`: one in six is the kernel as it starts; the
    /// rest change one to eight things.
    #[must_use]
    pub fn draw(seed: u64) -> Self {
        let mut r = Rng::new(seed ^ 0x005e_701f_1140_c5e7);
        if r.chance(16) {
            return Self::default();
        }
        let names: Vec<(&str, &[&str])> = SYSCTLS
            .iter()
            .map(|s| (s.0, s.2))
            .chain(SOCKET)
            .chain(IFACE)
            .collect();
        let mut words: Vec<(String, String)> = Vec::new();
        for _ in 0..r.range(1, 8) {
            let (name, values) = r.pick(&names);
            if words.iter().all(|(n, _)| n != name) {
                words.push((name.to_owned(), r.pick(values).to_owned()));
            }
        }
        // Buffers asked for per socket hide the kernel's own sizes.
        if words.iter().any(|(n, _)| n == "rmem" || n == "wmem")
            && words.iter().all(|(n, _)| n != "buffers")
        {
            words.push(("buffers".into(), "auto".into()));
        }
        // An MPTCP socket takes few of TCP's options, so it goes without.
        if words.iter().any(|(n, _)| n == "mptcp") {
            words.retain(|(n, _)| {
                n == "mptcp" || n == "buffers" || SOCKET.iter().all(|(s, _)| s != n)
            });
        }
        // TCP_FASTOPEN without a cookie needs the kernel's leave, both ways.
        if words.iter().any(|(n, _)| n == "tfo") {
            words.retain(|(n, _)| n != "fastopen");
            words.push(("fastopen".into(), "1543".into()));
        }
        Self(words)
    }

    /// The word `name`'s value.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&str> {
        self.0
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.as_str())
    }

    /// This setup without its `index`-th word.
    #[must_use]
    pub fn without(&self, index: usize) -> Self {
        let mut words = self.0.clone();
        words.remove(index);
        Self(words)
    }

    /// How many words it has.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the kernel stays as it starts.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Sets the guest up: the kernel's settings (each one this setup does
    /// not name goes back to what the kernel started with) and the
    /// interface's. `timestamps` is the scenario's own wish. Gives the
    /// words this kernel does not know.
    ///
    /// # Errors
    ///
    /// When the guest does not answer.
    pub fn apply(&self, vm: &mut Vm, timestamps: bool) -> Result<Vec<String>, String> {
        const LIMIT: Duration = Duration::from_secs(5);
        let mut unknown = Vec::new();
        if vm.sysctls.is_empty() {
            for Sysctl(_, key, _) in &SYSCTLS {
                let answer = vm
                    .run(&format!("sysctl key={key}"), LIMIT)
                    .ok_or("sysctl: no answer")?;
                let value = answer.strip_prefix("value=").map(ToOwned::to_owned);
                vm.sysctls.push((value.clone(), value));
            }
        }
        for (i, Sysctl(word, key, _)) in SYSCTLS.iter().enumerate() {
            let (first, now) = vm.sysctls[i].clone();
            let asked = self
                .get(word)
                .filter(|_| *word != "ts" || timestamps)
                .map(ToOwned::to_owned);
            let Some(first) = first else {
                if asked.is_some() {
                    unknown.push((*word).to_owned());
                }
                continue;
            };
            // The scenario sets its own choice of these before each run.
            let scenarios_own = matches!(*word, "ts" | "sack" | "wscale" | "ecn" | "metrics");
            let want = match asked {
                Some(value) => value,
                None if scenarios_own => continue,
                None => first,
            };
            if !scenarios_own && now.as_ref() == Some(&want) {
                continue;
            }
            let answer = vm
                .run(&format!("sysctl key={key} value={want}"), LIMIT)
                .ok_or("sysctl: no answer")?;
            if answer.contains("err=") {
                unknown.push(format!("{word}={want}"));
            } else {
                vm.sysctls[i].1 = Some(want);
            }
        }
        // A kernel built without MPTCP: the run goes on with TCP sockets.
        if self.get("mptcp").is_some() {
            let answer = vm
                .run("sysctl key=net/mptcp/enabled", LIMIT)
                .ok_or("sysctl: no answer")?;
            if answer.contains("err=") {
                unknown.push("mptcp".to_owned());
                vm.setup.0.retain(|(name, _)| name != "mptcp");
            }
        }
        let words: Vec<String> = IFACE
            .iter()
            .filter_map(|(word, _)| Some(format!("{word}={}", self.get(word)?)))
            .collect();
        let words = words.join(" ");
        // Each time: a new route has none of the path sizes the kernel learned. A
        // write to net/ipv6/route/flush leaves those of IPv6 in place.
        let answer = vm
            .run(&format!("iface {words}"), LIMIT)
            .ok_or("iface: no answer")?;
        if answer.contains("err=") {
            return Err(format!("iface {words}: {answer}"));
        }
        Ok(unknown)
    }

    /// `command` (a guest's `tcp` command in `mode` and `role`) with this
    /// setup's socket words.
    #[must_use]
    pub fn socket(&self, command: &str, mode: Mode, role: Role) -> String {
        let mut words: Vec<String> = command
            .split_whitespace()
            .filter(|w| {
                // The kernel sizes the buffers itself; and MPTCP sockets
                // of some kernels take no TCP_MAXSEG.
                let buffer = w.starts_with("rcvbuf=") || w.starts_with("sndbuf=");
                !(buffer && self.get("buffers").is_some()
                    || w.starts_with("mss=") && self.get("mptcp").is_some())
            })
            .map(ToOwned::to_owned)
            .collect();
        for (word, _) in SOCKET.iter().filter(|(w, _)| *w != "buffers") {
            let Some(value) = self.get(word) else {
                continue;
            };
            // With TCP_FASTOPEN a connect sends its SYN at the first write:
            // a side that writes nothing first would never send one.
            let writes = matches!(
                mode,
                Mode::Source(1..) | Mode::Duplex(1..) | Mode::Trickle(1.., _)
            );
            if *word == "tfo" && matches!(role, Role::Connect(..)) && !writes {
                continue;
            }
            words.push(format!("{word}={value}"));
        }
        words.join(" ")
    }
}

#[cfg(test)]
mod tests {
    use super::{IFACE, LinuxSetup, SOCKET, SYSCTLS};

    #[test]
    fn a_setup_reads_back_from_its_words() {
        for seed in 0..2000 {
            let setup = LinuxSetup::draw(seed);
            assert_eq!(setup.to_string().parse(), Ok(setup), "seed {seed}");
        }
        assert!("sacc=0".parse::<LinuxSetup>().is_err());
        assert!("sack".parse::<LinuxSetup>().is_err());
    }

    #[test]
    fn every_value_is_drawn() {
        let drawn: Vec<LinuxSetup> = (0..20_000).map(LinuxSetup::draw).collect();
        let names = SYSCTLS
            .iter()
            .map(|s| (s.0, s.2))
            .chain(SOCKET)
            .chain(IFACE);
        for (name, values) in names {
            for value in values {
                assert!(
                    drawn.iter().any(|s| s.get(name) == Some(value)),
                    "{name}={value} is never drawn"
                );
            }
        }
        let plain = drawn.iter().filter(|s| s.is_empty()).count();
        assert!((2000..5000).contains(&plain), "{plain} of 20000 are plain");
    }
}
