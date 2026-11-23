//! Bringing the guest up: file systems, the network driver, addresses.

use std::fs;
use std::io;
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
    socket.add_address("eth0", &GUEST_V4, 24)?;
    socket.add_address("eth0", &GUEST_V6, 64)?;
    socket.link_up("eth0")?;
    Ok(())
}

/// Writes `value` to `/proc/sys/<key>` (a sysctl).
#[must_use]
pub fn sysctl(options: &Options) -> String {
    let (Some(key), Some(value)) = (options.text("key"), options.text("value")) else {
        return "done err=usage".to_owned();
    };
    let path = format!("/proc/sys/{}", key.replace('.', "/"));
    match fs::write(&path, value) {
        Ok(()) => "done".to_owned(),
        Err(error) => format!("done err=os:{}", error.raw_os_error().unwrap_or(0)),
    }
}

/// Sets `eth0`'s MTU to `value`.
#[must_use]
pub fn mtu(options: &Options) -> String {
    let Some(value) = options.text("value").and_then(|v| v.parse().ok()) else {
        return "done err=usage".to_owned();
    };
    match netlink::Socket::open().and_then(|s| s.set_mtu("eth0", value)) {
        Ok(()) => "done".to_owned(),
        Err(error) => format!("done err=os:{}", error.raw_os_error().unwrap_or(0)),
    }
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
