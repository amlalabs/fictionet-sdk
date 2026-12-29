//! Serves a simulated Reddit with sample communities, posts and photos, to look
//! at it and to take part.
//!
//! ```sh
//! cargo run -p fictionet-web-app-reddit --example serve
//! ```
//!
//! The sample is in `examples/sample`, and `pictures.tsv` there says where each
//! photo is from. To serve another site, give a directory with the file
//! `start.json` and, if it has pictures, the directory `pictures`, and then a
//! port. Without a port the directory is only checked. A port alone is for this
//! machine, and `0.0.0.0:8080` for others too. At
//! <http://localhost:8080/> you sign up and log in as on Reddit, and at
//! <http://ann.localhost:8080/> you are `ann` without. The site for programs is at
//! <http://api.localhost:8080/>, for an app that you make at
//! <http://localhost:8080/prefs/apps>, or as `ann` at
//! <http://ann.api.localhost:8080/>. PRAW works with it:
//!
//! ```python
//! praw.Reddit(
//!     client_id=..., client_secret=..., username=..., password=..., user_agent="me",
//!     reddit_url="http://localhost:8080", oauth_url="http://api.localhost:8080",
//! )
//! ```

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::Mutex;
use std::thread;
use std::time::{SystemTime, UNIX_EPOCH};

use fictionet_web_app_reddit::{API, HOST, Reddit, Request, Start};

/// The directory of the sample.
const SAMPLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/sample");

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

/// Answers the one request that comes on `stream`.
fn serve(site: &Mutex<Reddit>, mut stream: TcpStream) -> io::Result<()> {
    let mut reader = BufReader::new(&stream);
    let mut first = String::new();
    reader.read_line(&mut first)?;
    let (mut user, mut host, mut length) = (String::new(), HOST, 0);
    let (mut cookie, mut authorization) = (String::new(), String::new());
    loop {
        let mut line = String::new();
        reader.read_line(&mut line)?;
        let Some((name, value)) = line.split_once(':') else {
            break;
        };
        match name.to_ascii_lowercase().as_str() {
            "host" => {
                if let Some((name, _)) = value.trim().split_once(".localhost") {
                    let person = name.strip_suffix("api");
                    host = if person.is_some() { API } else { HOST };
                    let person = person.unwrap_or(name).trim_end_matches('.');
                    person.clone_into(&mut user);
                }
            }
            "cookie" => value.trim().clone_into(&mut cookie),
            "authorization" => value.trim().clone_into(&mut authorization),
            "content-length" => length = value.trim().parse().unwrap_or(0),
            _ => {}
        }
    }
    let mut body = Vec::new();
    reader.take(length).read_to_end(&mut body)?;
    let mut words = first.split(' ');
    let (Some(method), Some(path)) = (words.next(), words.next()) else {
        return Ok(());
    };
    let now = SystemTime::now().duration_since(UNIX_EPOCH);
    let now = now.map_or(0, |time| time.as_secs().cast_signed());
    let mut random = [0; 32];
    fs::File::open("/dev/urandom")?.read_exact(&mut random)?;
    let reply = site
        .lock()
        .map_err(|_| io::Error::other("a request failed"))?
        .answer(&Request {
            user: Some(user.as_str()).filter(|user| !user.is_empty()),
            time: now,
            host,
            method,
            path,
            cookie: &cookie,
            authorization: &authorization,
            random,
            body: &body,
        });
    let mut whole = Vec::new();
    write!(whole, "HTTP/1.1 {} {}\r\n", reply.status, reply.reason)?;
    for (name, value) in &reply.headers {
        // This is no HTTPS, without which a browser drops a secure cookie.
        let value = value.replace("; Secure", "");
        write!(whole, "{name}: {value}\r\n")?;
    }
    let length = reply.body.len();
    write!(
        whole,
        "Content-Length: {length}\r\nConnection: close\r\n\r\n"
    )?;
    whole.extend(reply.body);
    stream.write_all(&whole)
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args().skip(1);
    let (start, port) = match args.next() {
        Some(start) => (start, args.next()),
        None => (SAMPLE.to_owned(), Some("8080".to_owned())),
    };
    let site = &Mutex::new(load(Path::new(&start))?);
    let Some(port) = port else {
        println!("{start} is a good beginning");
        return Ok(());
    };
    let address = if port.contains(':') {
        port
    } else {
        format!("127.0.0.1:{port}")
    };
    let listener = TcpListener::bind(&address)?;
    println!("http://{address}/");
    // A browser opens connections it does not use yet, so none waits for
    // another.
    thread::scope(|threads| {
        for stream in listener.incoming().flatten() {
            // One that fails is the browser's to ask again.
            threads.spawn(move || serve(site, stream));
        }
    });
    Ok(())
}
