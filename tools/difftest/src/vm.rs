//! The Linux guest.
//!
//! The Linux guest: a QEMU virtual machine booted from the host's kernel
//! and an initramfs holding only the guest program and the virtio network
//! driver. Its network card is joined to this process by a pair of Unix
//! datagram sockets, one Ethernet frame per datagram, so every frame the
//! guest's kernel sends comes here and nothing else touches the host's
//! network. Optionally a second link reaches QEMU's user-mode network
//! (its DHCP server and DNS forwarder) the same way.

use std::cell::Cell;
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::os::unix::net::{UnixDatagram, UnixStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::thread;
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{GUEST_MAC, GUEST_MAC1};

use crate::linux_setup::LinuxSetup;

/// Where the guest's parts come from.
#[derive(Debug, Clone)]
pub struct VmConfig {
    /// The kernel: an image (bzImage) with its modules in the host's
    /// `/lib/modules`, or a folder a distribution's kernel package was
    /// unpacked in (`boot/vmlinuz*` and `lib/modules/<release>`).
    ///
    /// A kernel built with KASAN reports its own memory faults, which
    /// [`Vm::report`] reads. It is an image with the drivers of `MODULES`
    /// built in. Linux finds a connection by a hash of its addresses and
    /// ports under a secret key, so a fault that needs two connections of one
    /// hash is out of reach of random packets. It shows where `inet_ehashfn`
    /// and `inet6_ehashfn` of that kernel return `lport` alone.
    pub kernel: PathBuf,
    /// The guest program, built for x86_64-unknown-linux-musl.
    pub guest: PathBuf,
    /// A folder for the run's sockets, initramfs and console log.
    pub dir: PathBuf,
    /// The second link, if any.
    pub second: Second,
    /// How the guest is set up; `None`: as each run's seed draws it.
    pub setup: Option<LinuxSetup>,
}

/// What a guest's second link is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Second {
    /// There is none.
    None,
    /// QEMU's user-mode network, which the guest has no card on.
    UserNet,
    /// The guest's second network card, `eth1`.
    Card,
}

/// A running guest.
pub struct Vm {
    child: Child,
    dir: PathBuf,
    frames: UnixDatagram,
    guest_frames: PathBuf,
    second: Option<(UnixDatagram, PathBuf)>,
    commands: UnixStream,
    replies: Receiver<String>,
    pending: Vec<String>,
    next_id: u64,
    kernel: PathBuf,
    release: String,
    traffic: Cell<Traffic>,
    /// The octets of the console log that [`Vm::report`] read.
    console_read: usize,
    /// How the next runs' sockets and kernel are set up.
    pub setup: LinuxSetup,
    /// Each of the setups' kernel settings, as the kernel started and as
    /// it is now; none where this kernel has no such setting.
    pub(crate) sysctls: Vec<(Option<String>, Option<String>)>,
    /// The interface's words as last set.
    pub(crate) iface: String,
}

/// What crossed a guest's network card: that it was driven at all.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Traffic {
    /// Frames and octets given to the guest.
    pub to_guest: (u64, u64),
    /// Frames and octets the guest sent.
    pub from_guest: (u64, u64),
}

impl Traffic {
    /// Adds another guest's.
    pub const fn add(&mut self, other: Self) {
        self.to_guest.0 += other.to_guest.0;
        self.to_guest.1 += other.to_guest.1;
        self.from_guest.0 += other.from_guest.0;
        self.from_guest.1 += other.from_guest.1;
    }

    /// What crossed since `before`.
    #[must_use]
    pub const fn since(self, before: Self) -> Self {
        Self {
            to_guest: (
                self.to_guest.0 - before.to_guest.0,
                self.to_guest.1 - before.to_guest.1,
            ),
            from_guest: (
                self.from_guest.0 - before.from_guest.0,
                self.from_guest.1 - before.from_guest.1,
            ),
        }
    }
}

/// The kernels `path` names: itself, or, for a folder of unpacked kernel
/// packages, each of them, oldest release first.
///
/// # Errors
///
/// When `path` cannot be read, or is a folder that holds no kernel.
pub fn kernels(path: &Path) -> io::Result<Vec<PathBuf>> {
    if !path.is_dir() || path.join("boot").is_dir() {
        return Ok(vec![path.to_owned()]);
    }
    let mut found = Vec::new();
    for entry in fs::read_dir(path)? {
        let folder = entry?.path();
        if folder.join("boot").is_dir() {
            let release = kernel_release(&kernel_image(&folder)?)?;
            found.push((version(&release), folder));
        }
    }
    if found.is_empty() {
        return Err(io::Error::other(format!(
            "{}: no unpacked kernel (a folder with boot/vmlinuz*)",
            path.display()
        )));
    }
    found.sort();
    Ok(found.into_iter().map(|(_, folder)| folder).collect())
}

/// The numbers of a release, to order by: `5.10.180-0-virt` is
/// `[5, 10, 180, 0]`.
fn version(release: &str) -> Vec<u64> {
    release
        .split(|c: char| !c.is_ascii_digit())
        .filter_map(|n| n.parse().ok())
        .collect()
}

/// The image of the kernel `path` names ([`VmConfig::kernel`]).
fn kernel_image(path: &Path) -> io::Result<PathBuf> {
    if !path.is_dir() {
        return Ok(path.to_owned());
    }
    fs::read_dir(path.join("boot"))?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .find(|file| {
            file.file_name()
                .is_some_and(|name| name.to_string_lossy().starts_with("vmlinuz"))
        })
        .ok_or_else(|| io::Error::other(format!("{}: no boot/vmlinuz*", path.display())))
}

/// The release string in a bzImage's header (Linux boot protocol 2.00+).
fn kernel_release(kernel: &Path) -> io::Result<String> {
    let image = fs::read(kernel)?;
    let at = image
        .get(0x20e..0x210)
        .map(|b| usize::from(u16::from_le_bytes([b[0], b[1]])) + 0x200)
        .ok_or_else(|| io::Error::other("not a bzImage"))?;
    let text = image
        .get(at..at + 128)
        .ok_or_else(|| io::Error::other("no version"))?;
    let end = text.iter().position(|b| *b == b' ' || *b == 0).unwrap_or(0);
    Ok(String::from_utf8_lossy(&text[..end]).into_owned())
}

/// The modules the guest needs, where a kernel has them as modules: the
/// network card and the command port, IPv6, and what its setups ask for
/// (congestion controllers, netem).
const MODULES: [&str; 11] = [
    "virtio_pci",
    "virtio_console",
    "failover",
    "net_failover",
    "virtio_net",
    "ipv6",
    "tcp_bbr",
    "tcp_dctcp",
    "tcp_cubic",
    "sch_fq",
    "sch_netem",
];

fn decompress(path: &Path) -> io::Result<Vec<u8>> {
    let name = path.to_string_lossy();
    let tool = if name.ends_with(".zst") {
        Some("zstd")
    } else if name.ends_with(".xz") {
        Some("xz")
    } else if name.ends_with(".gz") {
        Some("gzip")
    } else {
        None
    };
    let Some(tool) = tool else {
        return fs::read(path);
    };
    let output = Command::new(tool).arg("-dc").arg(path).output()?;
    if !output.status.success() {
        return Err(io::Error::other(format!("{tool} -dc {name} failed")));
    }
    Ok(output.stdout)
}

/// The modules to load for `wanted`, dependencies first, from modules.dep.
///
/// A kernel passed with `--kernel` that has no `/lib/modules/<release>` on
/// the host (one built with `virtio_net` and its dependencies =y, such as the
/// latest-stable guest kernel) loads no modules.
fn module_files(kernel: &Path, release: &str, wanted: &[&str]) -> io::Result<Vec<PathBuf>> {
    let modules = if kernel.is_dir() {
        kernel.join("lib/modules")
    } else {
        PathBuf::from("/lib/modules")
    };
    let root = modules.join(release);
    if !root.exists() {
        return Ok(Vec::new());
    }
    let deps = fs::read_to_string(root.join("modules.dep"))?;
    let mut out: Vec<PathBuf> = Vec::new();
    for want in wanted {
        let line = deps.lines().find(|l| {
            l.split(':')
                .next()
                .and_then(|p| p.rsplit('/').next())
                .is_some_and(|f| f.split('.').next() == Some(want))
        });
        // A driver built into the kernel has no line: nothing to load.
        let Some(line) = line else { continue };
        let (path, rest) = line.split_once(':').unwrap_or((line, ""));
        for dep in rest.split_whitespace().rev().chain([path]) {
            let full = root.join(dep);
            if !out.contains(&full) {
                out.push(full);
            }
        }
    }
    Ok(out)
}

/// A newc cpio archive, as the kernel unpacks into its initramfs.
struct Cpio {
    out: Vec<u8>,
    inode: u32,
}

impl Cpio {
    fn entry(&mut self, name: &str, mode: u32, rdev: (u32, u32), data: &[u8]) {
        self.inode += 1;
        let fields = [
            self.inode,
            mode,
            0,
            0,
            1,
            0,
            data.len() as u32,
            0,
            0,
            rdev.0,
            rdev.1,
            name.len() as u32 + 1,
            0,
        ];
        self.out.extend_from_slice(b"070701");
        for field in fields {
            self.out
                .extend_from_slice(format!("{field:08x}").as_bytes());
        }
        self.out.extend_from_slice(name.as_bytes());
        self.out.push(0);
        self.pad();
        self.out.extend_from_slice(data);
        self.pad();
    }

    fn pad(&mut self) {
        while !self.out.len().is_multiple_of(4) {
            self.out.push(0);
        }
    }
}

fn initramfs(config: &VmConfig, release: &str) -> io::Result<Vec<u8>> {
    let mut cpio = Cpio {
        out: Vec::new(),
        inode: 0,
    };
    for dir in ["dev", "proc", "sys", "lib", "lib/modules"] {
        cpio.entry(dir, 0o040_755, (0, 0), &[]);
    }
    cpio.entry("dev/console", 0o020_600, (5, 1), &[]);
    cpio.entry("init", 0o100_755, (0, 0), &fs::read(&config.guest)?);
    let mut order = String::new();
    for path in module_files(&config.kernel, release, &MODULES)? {
        let file = path
            .file_name()
            .map(|f| f.to_string_lossy().into_owned())
            .unwrap_or_default();
        let name = format!("{}.ko", file.split('.').next().unwrap_or("module"));
        cpio.entry(
            &format!("lib/modules/{name}"),
            0o100_644,
            (0, 0),
            &decompress(&path)?,
        );
        order.push_str(&name);
        order.push('\n');
    }
    cpio.entry("lib/modules/order", 0o100_644, (0, 0), order.as_bytes());
    cpio.entry("TRAILER!!!", 0, (0, 0), &[]);
    Ok(cpio.out)
}

fn qemu_acceleration() -> (&'static str, &'static str) {
    // KVM when this user can open /dev/kvm; otherwise QEMU's software
    // emulation (TCG), for build servers without hardware virtualization or
    // where /dev/kvm is there but closed to this user (QEMU then fails with
    // "Permission denied" instead of falling back).
    let kvm = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open("/dev/kvm")
        .is_ok();
    if kvm {
        ("q35,accel=kvm", "host")
    } else {
        ("q35,accel=tcg", "max")
    }
}

fn qemu_args(config: &VmConfig, image: &Path, dir: &Path) -> Vec<String> {
    let p = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let text = |mac: [u8; 6]| mac.map(|b| format!("{b:02x}")).join(":");
    let (machine, cpu) = qemu_acceleration();
    let mut args: Vec<String> = [
        "-machine",
        machine,
        "-cpu",
        cpu,
        "-m",
        "512",
        "-smp",
        "2",
        "-nodefaults",
        "-no-user-config",
        "-display",
        "none",
        "-no-reboot",
    ]
    .iter()
    .map(|s| (*s).to_owned())
    .collect();
    args.extend([
        "-kernel".into(),
        image.to_string_lossy().into_owned(),
        "-initrd".into(),
        p("initramfs"),
        "-append".into(),
        // Level 5 shows warnings, which `reports` looks for.
        "console=ttyS0 loglevel=5 panic=-1 rdinit=/init".into(),
        "-serial".into(),
        format!("file:{}", p("console.log")),
        "-netdev".into(),
        format!(
            "dgram,id=n0,local.type=unix,local.path={},remote.type=unix,remote.path={}",
            p("g0"),
            p("h0")
        ),
        "-device".into(),
        format!("virtio-net-pci,netdev=n0,mac={},romfile=", text(GUEST_MAC)),
        "-device".into(),
        "virtio-serial-pci".into(),
        "-chardev".into(),
        format!("socket,id=c0,path={},server=on,wait=off", p("c")),
        "-device".into(),
        "virtserialport,chardev=c0,name=ctl".into(),
    ]);
    let second = format!(
        "dgram,id=n1,local.type=unix,local.path={},remote.type=unix,remote.path={}",
        p("g1"),
        p("h1")
    );
    match config.second {
        Second::None => {}
        Second::Card => args.extend([
            "-netdev".into(),
            second,
            "-device".into(),
            format!("virtio-net-pci,netdev=n1,mac={},romfile=", text(GUEST_MAC1)),
        ]),
        Second::UserNet => args.extend([
            "-netdev".into(),
            "user,id=u0,net=10.0.2.0/24".into(),
            "-netdev".into(),
            second,
            "-netdev".into(),
            "hubport,id=p0,hubid=1,netdev=u0".into(),
            "-netdev".into(),
            "hubport,id=p1,hubid=1,netdev=n1".into(),
        ]),
    }
    args
}

/// The first fault that a kernel's console text reports, of the kernel or of
/// a checker built into it (KASAN, UBSAN), with the line after it.
fn kernel_fault(console: &str) -> Option<String> {
    const MARKS: [&str; 6] = [
        "BUG: ",
        "WARNING: ",
        "UBSAN: ",
        "Oops: ",
        "general protection fault",
        "Kernel panic",
    ];
    let mut lines = console
        .lines()
        .skip_while(|line| !MARKS.iter().any(|mark| line.contains(mark)));
    let first = lines.next()?.trim();
    Some(format!("{first} {}", lines.next().unwrap_or("").trim()))
}

fn connect_retry(path: &Path, limit: Duration) -> io::Result<UnixStream> {
    let start = Instant::now();
    loop {
        match UnixStream::connect(path) {
            Ok(stream) => return Ok(stream),
            Err(e) if start.elapsed() > limit => return Err(e),
            Err(_) => thread::sleep(Duration::from_millis(5)),
        }
    }
}

/// Sends a frame to the socket at `peer`, waiting for room in its queue,
/// so a guest behind with its frames loses none; gives whether it went.
fn send(socket: &UnixDatagram, frame: &[u8], peer: &Path) -> bool {
    let start = Instant::now();
    loop {
        match socket.send_to(frame, peer) {
            Ok(_) => return true,
            Err(e)
                if e.kind() == io::ErrorKind::WouldBlock
                    && start.elapsed() < Duration::from_secs(10) =>
            {
                thread::sleep(Duration::from_micros(50));
            }
            Err(_) => return false,
        }
    }
}

/// A frame from `socket`, waiting up to `wait`.
///
/// One that is there is taken without a wait, and a short wait is a sleep:
/// the kernel rounds a socket's own timeout up to its tick, 1 to 4 ms,
/// which a look for a frame must not cost.
fn receive(socket: &UnixDatagram, wait: Duration) -> Option<Vec<u8>> {
    const SHORT: Duration = Duration::from_micros(100);
    let mut buffer = [0u8; 16_384];
    let until = Instant::now() + wait;
    loop {
        match socket.recv(&mut buffer) {
            Ok(n) => return Some(buffer[..n].to_vec()),
            Err(e) if e.kind() != io::ErrorKind::WouldBlock => return None,
            Err(_) => {}
        }
        let left = until.saturating_duration_since(Instant::now());
        if left <= Duration::from_micros(1) {
            return None;
        }
        thread::sleep(left.min(SHORT));
    }
}

impl Vm {
    /// Boots the guest and waits until it answers.
    ///
    /// # Errors
    ///
    /// When QEMU or the guest fails to start.
    pub fn boot(config: &VmConfig) -> io::Result<Self> {
        let dir = config.dir.clone();
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        let image = kernel_image(&config.kernel)?;
        let release = kernel_release(&image)?;
        fs::write(dir.join("initramfs"), initramfs(config, &release)?)?;
        let frames = UnixDatagram::bind(dir.join("h0"))?;
        frames.set_nonblocking(true)?;
        let second = if config.second == Second::None {
            None
        } else {
            let socket = UnixDatagram::bind(dir.join("h1"))?;
            socket.set_nonblocking(true)?;
            Some((socket, dir.join("g1")))
        };
        let child = Command::new("qemu-system-x86_64")
            .args(qemu_args(config, &image, &dir))
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(fs::File::create(dir.join("qemu.log"))?)
            .spawn()?;
        let commands = connect_retry(&dir.join("c"), Duration::from_secs(10))?;
        let reader = BufReader::new(commands.try_clone()?);
        let (tx, replies) = channel();
        thread::spawn(move || {
            for line in reader.lines().map_while(Result::ok) {
                if tx.send(line).is_err() {
                    return;
                }
            }
        });
        let mut vm = Self {
            child,
            guest_frames: dir.join("g0"),
            dir,
            frames,
            second,
            commands,
            replies,
            pending: Vec::new(),
            next_id: 0,
            kernel: config.kernel.clone(),
            release,
            traffic: Cell::default(),
            console_read: 0,
            setup: config.setup.clone().unwrap_or_default(),
            sysctls: Vec::new(),
            iface: String::new(),
        };
        vm.wait_alive()?;
        Ok(vm)
    }

    fn wait_alive(&mut self) -> io::Result<()> {
        let start = Instant::now();
        while start.elapsed() < Duration::from_secs(30) {
            let id = self.command("ping");
            let tick = Instant::now();
            while tick.elapsed() < Duration::from_millis(200) {
                if self.done(id).is_some() {
                    return Ok(());
                }
                thread::sleep(Duration::from_millis(2));
            }
        }
        let console = fs::read_to_string(self.dir.join("console.log")).unwrap_or_default();
        Err(io::Error::other(format!(
            "the guest never answered; console:\n{console}"
        )))
    }

    /// The kernel the guest was booted from ([`VmConfig::kernel`]).
    #[must_use]
    pub fn kernel(&self) -> &Path {
        &self.kernel
    }

    /// The release of the guest's kernel.
    #[must_use]
    pub fn release(&self) -> &str {
        &self.release
    }

    /// What crossed the guest's network card since it booted.
    #[must_use]
    pub const fn traffic(&self) -> Traffic {
        self.traffic.get()
    }

    /// Sends a command; gives its id.
    pub fn command(&mut self, text: &str) -> u64 {
        self.next_id += 1;
        let line = format!("{} {text}\n", self.next_id);
        let _ = self.commands.write_all(line.as_bytes());
        self.next_id
    }

    fn drain(&mut self) {
        while let Ok(line) = self.replies.try_recv() {
            self.pending.push(line);
        }
    }

    fn take(&mut self, id: u64, word: &str) -> Option<String> {
        self.drain();
        let head = format!("{id} {word}");
        let at = self.pending.iter().position(|l| l.starts_with(&head))?;
        Some(self.pending.remove(at)[head.len()..].trim().to_owned())
    }

    /// The command's `done` answer (its fields), once given.
    pub fn done(&mut self, id: u64) -> Option<String> {
        self.take(id, "done")
    }

    /// Whether the command answered `ready`.
    pub fn ready(&mut self, id: u64) -> bool {
        self.take(id, "ready").is_some()
    }

    /// Runs a command to its `done`, waiting up to `limit`.
    pub fn run(&mut self, text: &str, limit: Duration) -> Option<String> {
        let id = self.command(text);
        let start = Instant::now();
        while start.elapsed() < limit {
            if let Some(answer) = self.done(id) {
                return Some(answer);
            }
            thread::sleep(Duration::from_millis(1));
        }
        None
    }

    /// Sends a frame to the guest's network card.
    pub fn send_frame(&self, frame: &[u8]) {
        if send(&self.frames, frame, &self.guest_frames) {
            let mut t = self.traffic.get();
            t.to_guest.0 += 1;
            t.to_guest.1 += frame.len() as u64;
            self.traffic.set(t);
        }
    }

    /// A frame from the guest, waiting up to `wait`.
    #[must_use]
    pub fn recv_frame(&self, wait: Duration) -> Option<Vec<u8>> {
        let buffer = receive(&self.frames, wait)?;
        let n = buffer.len();
        let mut t = self.traffic.get();
        t.from_guest.0 += 1;
        t.from_guest.1 += n as u64;
        self.traffic.set(t);
        Some(buffer)
    }

    /// Sends a frame on the second link.
    pub fn send_second_frame(&self, frame: &[u8]) {
        if let Some((socket, peer)) = &self.second {
            let _ = send(socket, frame, peer);
        }
    }

    /// A frame from the second link, waiting up to `wait`.
    #[must_use]
    pub fn recv_second_frame(&self, wait: Duration) -> Option<Vec<u8>> {
        let (socket, _) = self.second.as_ref()?;
        receive(socket, wait)
    }

    /// The first fault of its own that the guest's kernel reported on its
    /// console since the last call, if any.
    pub fn report(&mut self) -> Option<String> {
        let console = fs::read(self.dir.join("console.log")).ok()?;
        let new = String::from_utf8_lossy(console.get(self.console_read..)?).into_owned();
        self.console_read = console.len();
        kernel_fault(&new)
    }

    /// Drops every frame the guest sent that nobody read.
    pub fn flush_frames(&self) {
        while self.recv_frame(Duration::from_micros(1)).is_some() {}
    }
}

impl Drop for Vm {
    fn drop(&mut self) {
        // Our own child, by its handle: never a name match.
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[cfg(test)]
mod tests {
    use super::{kernel_fault, version};

    #[test]
    fn a_kernels_report_is_found_among_its_other_lines() {
        let console = "[    0.1] virtio_net: up\r\n\
            [    1.2] BUG: KASAN: slab-out-of-bounds in f+0x1/0x2\r\n\
            [    1.2] Read of size 4 at addr ff by task init/1\r\n";
        assert_eq!(
            kernel_fault(console).as_deref(),
            Some(
                "[    1.2] BUG: KASAN: slab-out-of-bounds in f+0x1/0x2 \
                 [    1.2] Read of size 4 at addr ff by task init/1"
            )
        );
        assert_eq!(kernel_fault("[    0.1] virtio_net: up\r\n"), None);
    }

    #[test]
    fn releases_order_by_number_not_by_text() {
        assert!(version("5.10.180-0-virt") < version("5.15.208-0-virt"));
        assert!(version("6.6.142-0-virt") < version("6.12.122-0-virt"));
        assert!(version("6.18.68-0-virt") < version("7.3.9-0-virt"));
    }
}
