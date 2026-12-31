//! Run `cargo run -p fictionet-web-app-paste --example serve_paste`.
//! The first argument can be a path to another Start in JSON.
//! Visit the printed address for Pastebin. Send Host dpaste.com for dpaste.
//! Only local HTTP is served. Returned links still have the real hosts.
//! Always send follow-up requests to the local address.

use std::error::Error;
use std::net::TcpListener;
use std::sync::{Arc, Mutex};

use fictionet_web_app_paste::Pastes;

#[path = "serve/http.rs"]
mod http;

fn main() -> Result<(), Box<dyn Error>> {
    let json = match std::env::args().nth(1) {
        Some(path) => std::fs::read_to_string(path)?,
        None => include_str!("sample.json").into(),
    };
    let site = Arc::new(Mutex::new(Pastes::new(serde_json::from_str(&json)?)?));
    let server = TcpListener::bind(("127.0.0.1", 0))?;
    println!("http://{}/", server.local_addr()?);
    for stream in server.incoming() {
        let stream = stream?;
        let site = Arc::clone(&site);
        std::thread::spawn(move || {
            if let Err(error) = http::serve(&site, stream) {
                eprintln!("{error}");
            }
        });
    }
    Ok(())
}
