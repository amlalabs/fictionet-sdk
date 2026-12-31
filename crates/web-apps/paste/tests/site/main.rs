//! Exercise both sites from the public interface.

mod api;
mod browser;
#[cfg(target_os = "linux")]
mod curl;
mod dpaste;
mod history;
mod limits;
mod tools;

use fictionet_web_app_common::{Reply, Request};
use fictionet_web_app_paste::{HOST, Pastes, Start};

const NOW: i64 = 1_800_000_000;
const DAY: i64 = 86_400;

fn start() -> Start {
    serde_json::from_str(
        r#"{
        "users":[
            {"name":"Ann","developer_key":"app","password":"  the key  ",
             "folders":{"f1":"Index & notes"},"location":"A & B","email":"ann@example.test"},
            {"name":"Max","developer_key":"two","password":"two","pro":true},
            {"name":"Out","developer_key":"three","password":"three","inactive":true}
        ],
        "tokens":{"one":"Q","two":"R"}
    }"#,
    )
    .unwrap()
}

fn site() -> Pastes {
    Pastes::new(start()).unwrap()
}

fn body(reply: Reply) -> String {
    String::from_utf8(reply.body).unwrap()
}

fn send(
    site: &mut Pastes,
    time: i64,
    user: Option<&str>,
    method: &str,
    path: &str,
    data: &str,
) -> Reply {
    let random = [site.events().len() as u8; 32];
    site.answer(&Request {
        method,
        host: HOST,
        time,
        user,
        path,
        random,
        body: data.as_bytes(),
        ..Request::default()
    })
}

fn post(site: &mut Pastes, path: &str, data: &str) -> Reply {
    send(site, NOW, None, "POST", path, data)
}

fn get(site: &mut Pastes, user: Option<&str>, path: &str) -> Reply {
    send(site, NOW, user, "GET", path, "")
}
