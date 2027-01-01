//! The site, its connections and its network card, in one loop.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::io::{self, Read};
use std::num::NonZeroUsize;
use std::path::Path;
use std::time::{self, SystemTime, UNIX_EPOCH};

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{
    Net, OwnedNet, Secrets,
    phy::{Device, Loopback, Medium},
};
use fictionet_web::{
    Bytes, Field, Limits, Origin, Reply, Request, Scheme, Server, Site, Turn, Visit,
};
use fictionet_web_app_reddit::{API, HOST, Reddit, Start};

use tun::Tun;

#[path = "checks.rs"]
mod checks;

#[path = "tun.rs"]
mod tun;

/// The directory of the sample.
const SAMPLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/sample");

/// The TUN device, and the address of the site behind it.
const DEVICE: &str = "reddit0";
const ADDRESS: Address = Address::V4([10, 7, 0, 2]);

/// The name of the site here. Its other names end with it.
const NAME: &str = "reddit.test";

/// So many clients can wait until the loop accepts them.
const BACKLOG: usize = 32;

/// The buffers of each connection.
const BUFFERS: TcpBuffers = TcpBuffers::new().receive_bytes(16384).send_bytes(16384);

fn load(start: &Path) -> Result<Reddit, Box<dyn Error>> {
    let mut pictures = BTreeMap::new();
    let directory = start.join("pictures");
    if directory.exists() {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            let name = entry.file_name().to_string_lossy().into_owned();
            pictures.insert(name, fs::read(entry.path())?);
        }
    }
    let text = fs::read_to_string(start.join("start.json"))?;
    let start = serde_json::from_str(&text)?;
    Ok(Reddit::new(Start { pictures, ..start })?)
}

fn random() -> io::Result<[u8; 32]> {
    let mut random = [0; 32];
    fs::File::open("/dev/urandom")?.read_exact(&mut random)?;
    Ok(random)
}

/// Only these local aliases can select an account without a login.
struct Demo {
    site: Reddit,
    port: u16,
    testing: bool,
}

impl Demo {
    fn alias<'a>(&self, origin: Origin<'a>) -> Option<(&'static str, Option<&'a str>)> {
        if origin.scheme != Scheme::Http || origin.port != self.port {
            return None;
        }
        match origin.host.to_ascii_lowercase().as_str() {
            NAME => Some((HOST, None)),
            "api.reddit.test" => Some((API, None)),
            "ann.reddit.test" => Some((HOST, Some("ann"))),
            "bob.reddit.test" => Some((HOST, Some("bob"))),
            "ann.api.reddit.test" => Some((API, Some("ann"))),
            "bob.api.reddit.test" => Some((API, Some("bob"))),
            _ if self.testing => {
                // Each browser test has its own local reader.
                let user = origin.host.strip_suffix(".reddit.test")?;
                (!user.is_empty() && !user.contains('.')).then_some((HOST, Some(user)))
            }
            _ => None,
        }
    }
}

impl Site for Demo {
    type Upload = <Reddit as Site>::Upload;
    type Body = Bytes;

    fn begin(&self, mut request: Request<'_>) -> Result<Self::Upload, Reply<Bytes>> {
        let (host, _) = self
            .alias(request.origin)
            .ok_or_else(|| Reply::empty(421))?;
        request.origin.host = host;
        self.site.begin(request)
    }

    fn receive(&self, upload: &mut Self::Upload, bytes: &[u8]) -> Result<usize, Reply<Bytes>> {
        self.site.receive(upload, bytes)
    }

    fn finish(
        &mut self,
        mut request: Request<'_>,
        upload: Self::Upload,
        trailers: &[Field],
        visit: Visit<'_>,
    ) -> Reply<Bytes> {
        let Some((host, user)) = self.alias(request.origin) else {
            return Reply::empty(421);
        };
        request.origin.host = host;
        self.site
            .finish(request, upload, trailers, Visit { user, ..visit })
    }
}

/// Serves `site` at `port`, for ever.
fn serve<D: Device>(
    site: Reddit,
    port: u16,
    mut device: D,
    mut idle: impl FnMut(&D, &mut OwnedNet, Option<Duration>) -> io::Result<()>,
) -> Result<(), Box<dyn Error>> {
    let testing = device.capabilities().loopback;
    let secrets = Secrets {
        tcp_sequence_numbers: random()?,
        tcp_ports: random()?,
        udp_ports: random()?,
        ipv4_identifications: random()?,
        neighbor_times: random()?,
        duplicate_address_nonces: random()?,
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO)?;
    net.set_ip_addrs(&[Cidr::new(ADDRESS, 24)?])?;
    let listener = net.listen(port, BACKLOG, BUFFERS, TcpOptions::new())?;
    let epoch = i64::try_from(SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs())?;
    let limits = Limits {
        unix_epoch: Some(epoch),
        ..Limits::default()
    };
    let mut server = Server::http1(listener, limits);
    let mut demo = Demo {
        site,
        port,
        testing,
    };
    let budget = NonZeroUsize::new(128).unwrap();
    println!("http://{NAME}:{port}/");
    let start = time::Instant::now();
    loop {
        let elapsed = start.elapsed();
        let at = Instant::from_micros(i64::try_from(elapsed.as_micros())?);
        let now = Time(u64::try_from(elapsed.as_micros())?);
        net.poll(at, &mut device);
        match server.drive(now, &mut net, &demo, budget) {
            Ok(Turn::Request(call)) => {
                let visit = Visit {
                    unix_seconds: epoch.saturating_add(i64::try_from(elapsed.as_secs())?),
                    random: random()?,
                    user: None,
                };
                call.answer(&mut demo, visit);
            }
            Ok(Turn::More) => {}
            Ok(Turn::Idle) => {
                net.poll_egress(at, &mut device);
                let delay = server
                    .wake()
                    .map(|time| Duration::from_micros(time.0.saturating_sub(now.0)));
                let delay = delay.into_iter().chain(net.poll_delay(at)).min();
                idle(&device, &mut net, delay)?;
            }
            Err(error @ fictionet_web::Error::Transport) => return Err(error.into()),
            Err(error) => eprintln!("connection closed after {error}"),
        }
    }
}

pub fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args().skip(1);
    let (start, port) = match args.next() {
        Some(start) => (start, args.next()),
        None => (SAMPLE.to_owned(), Some("80".to_owned())),
    };
    let site = load(Path::new(&start))?;
    let Some(port) = port else {
        println!("{start} is a good beginning");
        return Ok(());
    };
    let port = port.parse()?;
    if args.next().as_deref() == Some("--loopback") {
        let mut clients = checks::Clients::new(port)?;
        return serve(site, port, Loopback::new(Medium::Ip), |_, net, _| {
            clients.drive(net)
        });
    }
    let device = Tun::open(DEVICE).map_err(|error| {
        format!("{DEVICE}: {error}. The start of examples/serve.rs says how to make it.")
    })?;
    serve(site, port, device, |tun, _, delay| tun.wait(delay))
}
