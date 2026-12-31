//! What several tests need.

use std::fs;
use std::path::Path;

use fictionet_web_app_common::{Reply, Request};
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
    site.answer(&Request {
        user: Some(user).filter(|user| !user.is_empty()),
        time: NOW,
        host,
        method,
        path,
        body: body.as_bytes(),
        ..Request::default()
    })
}

/// The body of `reply`, which is text.
pub fn text(reply: Reply) -> String {
    String::from_utf8(reply.body).unwrap()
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
