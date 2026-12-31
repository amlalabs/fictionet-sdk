//! Time the same pages with ten replies per post and two sizes of community.
use std::hint::black_box;
use std::time::Instant;

use fictionet_core::{Address, Endpoint};
use fictionet_interface_http::{Origin, Request, Scheme, Site, Visit};
use fictionet_web_app_reddit::{
    Action, HOST, Id, NewComment, NewCommunity, NewPost, NewUser, Reddit, Start,
};

const NOW: i64 = 1_798_000_000;

fn sample(posts: usize) -> Start {
    let user = |i: usize| format!("reader{}", i % 10_000);
    let users = (0..10_000)
        .map(|i| NewUser {
            name: user(i),
            ..NewUser::default()
        })
        .collect();
    let community = NewCommunity {
        creator: user(0),
        title: "At the bird table".into(),
        name: "birds".into(),
        ..NewCommunity::default()
    };
    let posts = (0..posts)
        .map(|i| NewPost {
            community: community.name.clone(),
            author: user(i),
            title: format!("A visitor to the bird table {i}"),
            comments: (1..=10)
                .map(|j| NewComment {
                    author: user(i * 10 + j),
                    text: format!("I saw another one today {j}"),
                    ..NewComment::default()
                })
                .collect(),
            ..NewPost::default()
        })
        .collect();
    Start {
        users,
        posts,
        communities: vec![community],
        ..Start::default()
    }
}

fn measure<T>(name: &str, run: impl FnOnce() -> T) -> T {
    let before = Instant::now();
    let result = black_box(run());
    println!("  {name} {:?}", before.elapsed());
    result
}

fn page(site: &mut Reddit, path: &str) {
    let request = Request {
        origin: Origin {
            scheme: Scheme::Https,
            host: HOST,
            port: 443,
        },
        peer: Endpoint::new(Address::V4([192, 0, 2, 1]), 50000),
        method: "GET",
        path_and_query: path,
        fields: &[],
        length: None,
    };
    let visit = Visit {
        user: None,
        unix_seconds: NOW,
        random: [7; 32],
    };
    let upload = site.begin(request).unwrap();
    let reply = site.finish(request, upload, &[], visit);
    assert_eq!(reply.status, 200);
    black_box(reply.body);
}

fn main() {
    for posts in [1_000, 10_000] {
        println!("{posts} posts with {} comments", posts * 10);
        let start = sample(posts);
        let mut site = measure("new", || Reddit::new(start).unwrap());
        measure("first guest", || page(&mut site, "/r/birds/"));
        site.act("reader0", NOW, Action::Arrive).unwrap();
        let path = site.path(Id::Post(posts / 2));
        measure("community", || page(&mut site, "/r/birds/"));
        measure("post", || page(&mut site, &path));
        let mut fork = measure("clone", || site.clone());
        let vote = Action::Vote {
            id: Id::Comment(0),
            up: Some(true),
        };
        measure("first vote in clone", || {
            fork.act("reader0", NOW, vote).unwrap()
        });
        drop(fork);
        let mut fork = site.clone();
        let reply = Action::Comment {
            parent: Id::Post(0),
            text: "I saw one too".into(),
        };
        measure("first reply in clone", || {
            fork.act("reader0", NOW, reply).unwrap()
        });
    }
}
