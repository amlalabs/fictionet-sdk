//! What several tests need.

use std::fs;
use std::path::Path;

use fictionet_core::{Address, Endpoint};
use fictionet_interface_http::{Bytes, Origin, Request, Scheme, Site, Visit};

pub type Reply = fictionet_interface_http::Reply<Bytes>;
pub const PEER: Endpoint = Endpoint::new(Address::V4([192, 0, 2, 1]), 50000);

pub trait Fields {
    fn all<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a str>;
    fn header(&self, name: &str) -> Option<&str>;
}

impl Fields for Reply {
    fn all<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a str> {
        self.fields
            .iter()
            .filter(move |(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| std::str::from_utf8(v).unwrap())
    }

    fn header(&self, name: &str) -> Option<&str> {
        let (_, value) = self
            .fields
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))?;
        Some(std::str::from_utf8(value).unwrap())
    }
}

pub fn head<'a>(host: &'a str, method: &'a str, path: &'a str) -> Request<'a> {
    let (host, port) = host
        .split_once(':')
        .map_or((host, 443), |(name, port)| (name, port.parse().unwrap()));
    Request {
        origin: Origin {
            scheme: Scheme::Https,
            host,
            port,
        },
        peer: PEER,
        method,
        path_and_query: path,
        fields: &[],
        length: None,
    }
}

pub fn visit(user: Option<&str>, unix_seconds: i64) -> Visit<'_> {
    Visit {
        user,
        unix_seconds,
        random: [7; 32],
    }
}

pub fn send(site: &mut Reddit, request: Request<'_>, body: &[u8], visit: Visit<'_>) -> Reply {
    let request = Request {
        length: Some(body.len() as u64),
        ..request
    };
    let mut upload = match site.begin(request) {
        Ok(upload) => upload,
        Err(reply) => return reply,
    };
    match site.receive(&mut upload, body) {
        Ok(n) => assert_eq!(n, body.len()),
        Err(reply) => return reply,
    }
    site.finish(request, upload, &[], visit)
}

use fictionet_web_app_reddit::{Event, NewUser, Reddit, Start};

/// When the tests take place.
pub const NOW: i64 = 1_798_000_000;

/// The site that `examples/sample` has.
pub fn sample() -> Start {
    let sample = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/sample");
    let text = fs::read_to_string(sample.join("start.json")).unwrap();
    let files = fs::read_dir(sample.join("pictures")).unwrap();
    let pictures = files.map(|file| {
        let file = file.unwrap();
        let name = file.file_name().into_string().unwrap();
        (name, fs::read(file.path()).unwrap())
    });
    Start {
        pictures: pictures.collect(),
        ..serde_json::from_str(&text).unwrap()
    }
}

/// The account `name` for a start.
pub fn user(name: &str) -> NewUser {
    NewUser {
        name: name.into(),
        hours_ago: 9.0,
        ..NewUser::default()
    }
}

/// The reply to `user`, or to a visitor when that is empty, who sends
/// `[host, method, path, body]`.
pub fn ask(site: &mut Reddit, user: &str, [host, method, path, body]: [&str; 4]) -> Reply {
    let who = visit(Some(user).filter(|user| !user.is_empty()), NOW);
    send(site, head(host, method, path), body.as_bytes(), who)
}

/// The body of `reply`, which is text.
pub fn text(reply: Reply) -> String {
    String::from_utf8(reply.body.bytes().to_vec()).unwrap()
}

/// That `start` and the events of `site`, stored as JSON, bring it all back.
pub fn comes_back(site: &Reddit, start: Start) {
    let mut again = Reddit::new(start).unwrap();
    for event in site.events() {
        let stored = serde_json::to_string(event).unwrap();
        let Event { user, time, action } = serde_json::from_str(&stored).unwrap();
        again.act(&user, time, action).unwrap();
    }
    assert!(again == *site);
}
