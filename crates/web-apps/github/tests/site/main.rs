//! Public calls to the same site.

use fictionet_web_app_github::{Action, Change, GitHub, NewRepository, Role, Start};

mod actions;
mod api;
mod identity;
mod pages;
mod stream;

fn site() -> GitHub {
    let mut site = GitHub::default();
    for user in ["ann", "bob", "cy"] {
        site.act(user, 1, Action::SignUp { password: None })
            .unwrap();
    }
    site.act(
        "ann",
        2,
        Action::Create(NewRepository {
            name: "book".into(),
            auto_init: true,
            ..NewRepository::default()
        }),
    )
    .unwrap();
    site.act(
        "ann",
        3,
        change(Change::Collaborator {
            login: "bob".into(),
            role: Some(Role::Write),
        }),
    )
    .unwrap();
    site
}

fn change(change: Change) -> Action {
    Action::Repository {
        repo: "ann/book".into(),
        change,
    }
}

fn replay(site: &GitHub) {
    let start = Start {
        events: site.events().to_vec(),
    };
    let json = serde_json::to_string(&start).unwrap();
    let restored = GitHub::new(serde_json::from_str(&json).unwrap()).unwrap();
    assert_eq!(restored.events(), site.events());
    assert_eq!(restored.repository("ann/book"), site.repository("ann/book"));
    assert_eq!(restored.notifications(), site.notifications());
}

fn fork(s: &mut GitHub) {
    s.act(
        "ann",
        4,
        change(Change::Protect {
            branch: "main".into(),
            approvals: Some(1),
        }),
    )
    .unwrap();
    s.act(
        "cy",
        5,
        Action::Fork {
            source: "ann/book".into(),
            name: "book".into(),
        },
    )
    .unwrap();
}

use fictionet_core::{Address, Endpoint};
use fictionet_interface_http::{Origin, Request, Scheme, Site, Visit};
use fictionet_web_app_common::reply::Reply;

const PEER: Endpoint = Endpoint::new(Address::V4([192, 0, 2, 1]), 51000);

const fn head<'a>(host: &'a str, method: &'a str, path: &'a str) -> Request<'a> {
    Request {
        origin: Origin {
            scheme: Scheme::Https,
            host,
            port: 443,
        },
        peer: PEER,
        method,
        path_and_query: path,
        length: None,
        fields: &[],
    }
}

const fn visit(user: Option<&str>, unix_seconds: i64) -> Visit<'_> {
    Visit {
        user,
        unix_seconds,
        random: [97; 32],
    }
}

fn exchange(site: &mut GitHub, mut req: Request<'_>, body: &[u8], visit: Visit<'_>) -> Reply {
    req.length = Some(body.len() as u64);
    let mut upload = site.begin(req).unwrap();
    for piece in body.chunks(13) {
        assert_eq!(site.receive(&mut upload, piece).unwrap(), piece.len());
    }
    site.finish(req, upload, &[], visit)
}

trait Headers {
    fn header(&self, name: &str) -> Option<&str>;
}

impl Headers for Reply {
    fn header(&self, name: &str) -> Option<&str> {
        let (_, v) = self
            .fields
            .iter()
            .find(|(n, _)| n.eq_ignore_ascii_case(name))?;
        Some(std::str::from_utf8(v).unwrap())
    }
}
