//! The site, its connections and its network card, in one loop.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::io::{self, Read, Write};
use std::mem;
use std::path::Path;
use std::time::{self, SystemTime, UNIX_EPOCH};

use fictionet_core::{Address, Cidr};
use fictionet_net::error::{RecvError, SendError};
use fictionet_net::time::Instant;
use fictionet_net::address::HardwareAddress;
use fictionet_net::{Limits, Net, OwnedNet, Secrets, TcpStream};
use fictionet_web_app_reddit::{API, HOST, Reddit, Request, Start};

use tun::Tun;

#[path = "tun.rs"]
mod tun;

/// The directory of the sample.
const SAMPLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/sample");

/// The TUN device, and the address of the site behind it.
const DEVICE: &str = "reddit0";
const ADDRESS: Address = Address::V4([10, 7, 0, 2]);

/// The name of the site here. Its other names end with it.
const NAME: &str = "reddit.test";

/// A listener takes one connection at a time, so this many can open at once.
const LISTENERS: usize = 32;

/// The listeners, the clients, and for four minutes each client that had the
/// site close the connection (TIME-WAIT). While all are in use, new ones are
/// refused.
const SOCKETS: usize = 1024;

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

/// A browser or a program that is connected.
struct Client {
    stream: TcpStream,
    /// What came and is not answered yet.
    received: Vec<u8>,
    /// What is still to be sent.
    reply: Vec<u8>,
    /// Whether nothing is answered after `reply`.
    last: bool,
}

impl Client {
    const fn new(stream: TcpStream) -> Self {
        Self {
            stream,
            received: Vec::new(),
            reply: Vec::new(),
            last: false,
        }
    }

    /// Answers what came, as far as there is room. Whether the client stays.
    fn serve(&mut self, net: &mut OwnedNet, site: &mut Reddit) -> io::Result<bool> {
        let mut tcp = net.tcp_mut(&self.stream);
        loop {
            while !self.reply.is_empty() {
                match tcp.send(&self.reply) {
                    Ok(sent) => drop(self.reply.drain(..sent)),
                    Err(SendError::WouldBlock) => return Ok(true),
                    Err(_) => return Ok(false),
                }
            }
            if self.last {
                return Ok(false);
            }
            if let Some(length) = whole(&self.received) {
                let request: Vec<_> = self.received.drain(..length).collect();
                (self.reply, self.last) = answer(site, &request)?;
                continue;
            }
            match tcp.recv_with(|data| (data.len(), self.received.extend(data))) {
                Ok(()) => {}
                Err(RecvError::WouldBlock) => return Ok(true),
                Err(_) => return Ok(false),
            }
        }
    }
}

/// The lines of the head of `request`, and where its body begins.
fn head(request: &[u8]) -> Option<(String, usize)> {
    let end = request.windows(4).position(|four| four == b"\r\n\r\n")?;
    Some((String::from_utf8_lossy(&request[..end]).into(), end + 4))
}

/// The value of the field `name` in `head`, or nothing.
fn field<'a>(head: &'a str, name: &str) -> &'a str {
    let mut fields = head.lines().filter_map(|line| line.split_once(':'));
    let field = fields.find(|(field, _)| field.eq_ignore_ascii_case(name));
    field.map_or("", |(_, value)| value.trim())
}

/// How long the first request in `received` is, once all of it is there.
fn whole(received: &[u8]) -> Option<usize> {
    let (head, body) = head(received)?;
    let length = field(&head, "content-length").parse().unwrap_or(0);
    let end = body.saturating_add(length);
    (end <= received.len()).then_some(end)
}

/// The reply to a whole `request`, and whether it is the last.
fn answer(site: &mut Reddit, request: &[u8]) -> io::Result<(Vec<u8>, bool)> {
    let (head, body) = head(request).unwrap_or_default();
    let mut words = head.lines().next().unwrap_or_default().split(' ');
    let (method, path) = (words.next(), words.next());
    let name = field(&head, "host");
    let name = name.split_once(':').map_or(name, |(name, _)| name);
    let before = name.strip_suffix(NAME).unwrap_or_default();
    let before = before.trim_end_matches('.');
    let (user, host) = match before.strip_suffix("api") {
        Some(user) if user.is_empty() || user.ends_with('.') => (user, API),
        _ => (before, HOST),
    };
    let user = user.trim_end_matches('.');
    let now = SystemTime::now().duration_since(UNIX_EPOCH);
    let reply = site.answer(&Request {
        user: Some(user).filter(|user| !user.is_empty()),
        time: now.map_or(0, |time| time.as_secs().cast_signed()),
        host,
        method: method.unwrap_or_default(),
        path: path.unwrap_or_default(),
        cookie: field(&head, "cookie"),
        authorization: field(&head, "authorization"),
        random: random()?,
        body: &request[body..],
    });
    let mut whole = Vec::new();
    write!(whole, "HTTP/1.1 {} {}\r\n", reply.status, reply.reason)?;
    for (name, value) in &reply.headers {
        // This is no HTTPS, without which a browser drops a secure cookie.
        let value = value.replace("; Secure", "");
        write!(whole, "{name}: {value}\r\n")?;
    }
    write!(whole, "Content-Length: {}\r\n\r\n", reply.body.len())?;
    whole.extend(reply.body);
    let last = field(&head, "connection").eq_ignore_ascii_case("close");
    Ok((whole, last))
}

/// Serves `site` at `port`, for ever.
fn serve(mut site: Reddit, port: u16) -> Result<(), Box<dyn Error>> {
    let mut device = Tun::open(DEVICE).map_err(|error| {
        format!("{DEVICE}: {error}. The start of examples/serve.rs says how to make it.")
    })?;
    let secrets = Secrets {
        tcp_sequence_numbers: random()?,
        tcp_ports: random()?,
        udp_ports: random()?,
        ipv4_identifications: random()?,
        neighbor_times: random()?,
        duplicate_address_nonces: random()?,
    };
    let limits = Limits::new()
        .tcp_sockets(SOCKETS)
        .tcp_receive_bytes(16384)
        .tcp_send_bytes(16384);
    let mut net =
        Net::builder(HardwareAddress::Ip, secrets, limits).build(&mut device, Instant::ZERO)?;
    net.set_ip_addrs(&[Cidr::new(ADDRESS, 24)?])?;
    let listeners = (0..LISTENERS).map(|_| net.listen(port));
    let mut listeners = listeners.collect::<Result<Vec<_>, _>>()?;
    let mut clients: Vec<Client> = Vec::new();
    println!("http://{NAME}:{port}/");
    let start = time::Instant::now();
    loop {
        let now = Instant::from_micros(i64::try_from(start.elapsed().as_micros())?);
        net.poll(now, &mut device);
        for listener in &mut listeners {
            clients.extend(net.accept(listener)?.map(Client::new));
        }
        for mut client in mem::take(&mut clients) {
            if client.serve(&mut net, &mut site)? {
                clients.push(client);
            } else {
                net.close(client.stream)?;
            }
        }
        device.wait(net.poll_delay(now))?;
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
    serve(site, port.parse()?)
}
