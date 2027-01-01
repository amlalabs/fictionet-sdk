//! Bringing the guest up: file systems, the network driver, addresses.

use std::fs;
use std::io;
use std::net::IpAddr;
use std::thread;
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{GUEST_V4, GUEST_V6};
use nix::mount::{MsFlags, mount};

use crate::Options;
use crate::netlink;

fn mount_kernel_fs(fstype: &str, target: &str) {
    let _ = fs::create_dir_all(target);
    if let Err(error) = mount(
        Some(fstype),
        target,
        Some(fstype),
        MsFlags::empty(),
        None::<&str>,
    ) {
        eprintln!("difftest-guest: mount {target}: {error}");
    }
}

/// Loads the modules listed, in order, in `/lib/modules/order`.
fn load_modules() -> io::Result<()> {
    let order = fs::read_to_string("/lib/modules/order")?;
    for name in order.lines().filter(|l| !l.is_empty()) {
        let image = fs::read(format!("/lib/modules/{name}"))?;
        if let Err(error) = nix::kmod::init_module(&image, c"") {
            eprintln!("difftest-guest: module {name}: {error}");
        }
    }
    Ok(())
}

fn wait_for(path: &str) -> bool {
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(10) {
        if fs::metadata(path).is_ok() {
            return true;
        }
        thread::sleep(Duration::from_millis(5));
    }
    false
}

/// Mounts, loads the driver, and gives `lo` and `eth0` their addresses.
///
/// # Errors
///
/// The first step that failed.
pub fn boot() -> io::Result<()> {
    mount_kernel_fs("proc", "/proc");
    mount_kernel_fs("sysfs", "/sys");
    mount_kernel_fs("devtmpfs", "/dev");
    load_modules()?;
    // Ping sockets for every group, so `udp ping` needs no raw socket.
    let _ = fs::write("/proc/sys/net/ipv4/ping_group_range", "0 2147483647");
    if !wait_for("/sys/class/net/eth0") {
        return Err(io::Error::other("eth0 never appeared"));
    }
    // The fixed IPv6 address is given without the duplicate test; the
    // link-local one keeps it, as on any Linux host.
    let socket = netlink::Socket::open()?;
    socket.link_up("lo")?;
    socket.add_address("eth0", &GUEST_V4, 24, false)?;
    socket.add_address("eth0", &GUEST_V6, 64, false)?;
    socket.link_up("eth0")?;
    Ok(())
}

/// Writes `value` to `/proc/sys/<key>` (a sysctl), or, with no `value`,
/// answers `value=` what it is. Commas stand for spaces, both ways.
#[must_use]
pub fn sysctl(options: &Options) -> String {
    let Some(key) = options.text("key") else {
        return "done err=usage".to_owned();
    };
    let path = format!("/proc/sys/{}", key.replace('.', "/"));
    let Some(value) = options.text("value") else {
        return match fs::read_to_string(&path) {
            Ok(text) => {
                let words: Vec<&str> = text.split_whitespace().collect();
                format!("done value={}", words.join(","))
            }
            Err(error) => format!("done err=os:{}", error.raw_os_error().unwrap_or(0)),
        };
    };
    match fs::write(&path, value.replace(',', " ")) {
        Ok(()) => "done".to_owned(),
        Err(error) => format!("done err=os:{}", error.raw_os_error().unwrap_or(0)),
    }
}

/// The reassembly queues the kernel holds, IPv4's and IPv6's
/// (`/proc/net/sockstat`'s `FRAG: inuse N memory M`, `sockstat6`'s `FRAG6`):
/// `done v4=N,M v6=N,M`. A queue outlives the run that began it (30 s for
/// IPv4, `ipfrag_time`; 60 s for IPv6), so a guest that runs another seed
/// must hold none.
#[must_use]
pub fn frags() -> String {
    let read = |path: &str, tag: &str| -> Option<String> {
        let text = fs::read_to_string(path).ok()?;
        let line = text.lines().find(|l| l.starts_with(tag))?;
        let words: Vec<&str> = line.split_whitespace().collect();
        // TAG inuse N memory M
        Some(format!("{},{}", words.get(2)?, words.get(4)?))
    };
    match (
        read("/proc/net/sockstat", "FRAG:"),
        read("/proc/net/sockstat6", "FRAG6:"),
    ) {
        (Some(v4), Some(v6)) => format!("done v4={v4} v6={v6}"),
        _ => "done err=no-sockstat".to_owned(),
    }
}

/// The local ports of every TCP socket the kernel holds, those it keeps
/// after their program closed them (TIME-WAIT, LAST-ACK) included:
/// `done ports=N,N`.
#[must_use]
pub fn ports() -> String {
    let read = |path| fs::read_to_string(path).ok();
    let (Some(v4), Some(v6)) = (read("/proc/net/tcp"), read("/proc/net/tcp6")) else {
        return "done err=no-sockets".to_owned();
    };
    let ports: Vec<String> = local_ports(&v4)
        .chain(local_ports(&v6))
        .map(|port| port.to_string())
        .collect();
    format!("done ports={}", ports.join(","))
}

/// The local ports in a table of `/proc/net/tcp`: a head line, then lines of
/// `N: ADDRESS:PORT ADDRESS:PORT STATE ...`, in hexadecimal.
fn local_ports(table: &str) -> impl Iterator<Item = u16> + '_ {
    table.lines().skip(1).filter_map(|line| {
        let (_, port) = line.split_whitespace().nth(1)?.rsplit_once(':')?;
        u16::from_str_radix(port, 16).ok()
    })
}

/// Sets the MTU of the link `dev` (`eth0`) to `value`.
#[must_use]
pub fn mtu(options: &Options) -> String {
    let Some(value) = options.text("value").and_then(|v| v.parse().ok()) else {
        return "done err=usage".to_owned();
    };
    let dev = options.text("dev").unwrap_or("eth0");
    answer(netlink::Socket::open().and_then(|socket| socket.set_mtu(dev, value)))
}

/// Gives the link `dev` the address `ip=` with the prefix length `prefix=`,
/// and sets it up. With `test`, an IPv6 address is tested for a duplicate first.
#[must_use]
pub fn address(options: &Options) -> String {
    let (Some(dev), Some(ip)) = (options.text("dev"), octets(options, "ip")) else {
        return "done err=usage".to_owned();
    };
    let prefix = options.number("prefix", 0) as u8;
    answer(netlink::Socket::open().and_then(|socket| {
        socket.add_address(dev, &ip, prefix, options.flag("test"))?;
        socket.link_up(dev)
    }))
}

/// Adds the route to `to=`/`prefix=` through the router `via=` on `dev`.
#[must_use]
pub fn route(options: &Options) -> String {
    let (Some(dev), Some(to), Some(via)) = (
        options.text("dev"),
        octets(options, "to"),
        octets(options, "via"),
    ) else {
        return "done err=usage".to_owned();
    };
    let prefix = options.number("prefix", 0) as u8;
    answer(netlink::Socket::open().and_then(|socket| socket.add_route(dev, &to, prefix, &via)))
}

/// The octets of the IP address `key` gives.
fn octets(options: &Options, key: &str) -> Option<Vec<u8>> {
    Some(match options.text(key)?.parse().ok()? {
        IpAddr::V4(ip) => ip.octets().to_vec(),
        IpAddr::V6(ip) => ip.octets().to_vec(),
    })
}

fn answer(done: io::Result<()>) -> String {
    match done {
        Ok(()) => "done".to_owned(),
        Err(error) => format!("done err=os:{}", error.raw_os_error().unwrap_or(0)),
    }
}

/// `iface`: the link's routes, card and queueing discipline as a host's
/// administrator sets them; what is not given goes back to how it started.
///
/// - `route_mtu=`, `route_mtu_lock=`, `advmss=`, `initcwnd=`, `initrwnd=`,
///   `rto_min=` (ms): the metrics of both routes to the link's own nets;
/// - `gso=0|1`, `gro=0|1`: the card's offloads;
/// - `ce_from_guest=` (us): fq that sets CE on ECN's packets that waited
///   longer;
/// - `qdisc=fq`, or netem with `delay=` (ms) and `rate=` (octets a second),
///   which keep the frames in order and lose none.
#[must_use]
pub fn iface(options: &Options) -> String {
    let set = || -> io::Result<()> {
        let number = |key: &str| options.text(key).and_then(|v| v.parse::<u32>().ok());
        let mut metrics = Vec::new();
        for (key, metric) in [
            ("route_mtu", netlink::RTAX_MTU),
            ("route_mtu_lock", netlink::RTAX_MTU),
            ("advmss", netlink::RTAX_ADVMSS),
            ("initcwnd", netlink::RTAX_INITCWND),
            ("initrwnd", netlink::RTAX_INITRWND),
            ("rto_min", netlink::RTAX_RTO_MIN),
        ] {
            if let Some(value) = number(key) {
                metrics.push((metric, value));
            }
        }
        if options.text("route_mtu_lock").is_some() {
            metrics.push((netlink::RTAX_LOCK, 1 << netlink::RTAX_MTU));
        }
        let socket = netlink::Socket::open()?;
        socket.metrics("eth0", &[10, 0, 0, 0], 24, &GUEST_V4, &metrics)?;
        let mut net6 = GUEST_V6;
        net6[8..].fill(0);
        socket.metrics("eth0", &net6, 64, &[], &metrics)?;
        for (key, command) in [
            ("gso", netlink::ETHTOOL_SGSO),
            ("gro", netlink::ETHTOOL_SGRO),
        ] {
            netlink::offload("eth0", command, number(key).unwrap_or(1))?;
        }
        let (delay, rate) = (number("delay"), number("rate"));
        if delay.is_some() || rate.is_some() {
            socket.netem("eth0", delay.unwrap_or(0), rate.unwrap_or(0))
        } else if let Some(threshold) = number("ce_from_guest") {
            // fq marks what waited longer than so many microseconds.
            socket.marking_queue("eth0", threshold)
        } else if let Some(kind) = options.text("qdisc") {
            socket.qdisc("eth0", Some((kind, &[])))
        } else {
            socket.qdisc("eth0", None)
        }
    };
    answer(set())
}

/// The device file of the virtio serial port named `name`.
#[must_use]
pub fn port_path(name: &str) -> Option<String> {
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(10) {
        if let Ok(entries) = fs::read_dir("/sys/class/virtio-ports") {
            for entry in entries.flatten() {
                let named = fs::read_to_string(entry.path().join("name")).unwrap_or_default();
                if named.trim() == name {
                    return Some(format!("/dev/{}", entry.file_name().to_string_lossy()));
                }
            }
        }
        thread::sleep(Duration::from_millis(5));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::local_ports;

    #[test]
    fn the_local_ports_of_both_tables_are_read() {
        let v4 = "  sl  local_address rem_address   st tx_queue rx_queue\n   \
                  0: 0200000A:4E21 0100000A:4E20 06 00000000:00000000\n   \
                  1: 00000000:0050 00000000:0000 0A 00000000:00000000\n";
        assert_eq!(local_ports(v4).collect::<Vec<_>>(), [20001, 80]);
        let v6 = "  sl  local_address remote_address st\n   \
                  0: 000000FD000000000000000002000000:4E23 \
                  000000FD000000000000000001000000:4E22 09 00000000:00000000\n";
        assert_eq!(local_ports(v6).collect::<Vec<_>>(), [20003]);
        assert_eq!(local_ports("  sl  local_address\n").count(), 0);
    }
}
