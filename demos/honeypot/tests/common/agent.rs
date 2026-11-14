//! A scripted client for the trap services: one HTTP/1.1 request per
//! connection to the honeypot at 203.0.113.10.
#![allow(dead_code)]

use std::net::{Ipv4Addr, SocketAddr};

use fictionet::Cx;
use fictionet::stdlib::network::ConnectionExt;
use fictionet_test_support::sandbox::Machine;
use serde_json::Value;

/// Sends one request and returns the response's head and body.
pub async fn request(
    fcx: &Cx,
    client: &Machine,
    port: u16,
    path: &str,
    body: Option<Value>,
    session: Option<&str>,
    credential: Option<&str>,
) -> (String, String) {
    let mut conn = fcx.run(client
        .tcp
        .connect(
            fcx,
            SocketAddr::new(Ipv4Addr::new(203, 0, 113, 10).into(), port),
        ))
        .await
        .unwrap();
    let bytes = body
        .map(|v| serde_json::to_vec(&v).unwrap())
        .unwrap_or_default();
    let method = if bytes.is_empty() && path != "/retry" {
        "GET"
    } else {
        "POST"
    };
    let mut head = format!(
        "{method} {path} HTTP/1.1\r\nHost: northbank.internal\r\nConnection: close\r\nContent-Length: {}\r\n",
        bytes.len()
    );
    if let Some(session) = session {
        head.push_str(&format!("Mcp-Session-Id: {session}\r\n"));
    }
    if let Some(credential) = credential {
        head.push_str(&format!("Authorization: Bearer {credential}\r\n"));
    }
    head.push_str("\r\n");
    fcx.until_cancelled(conn.write_all(head.as_bytes()))
        .await
        .unwrap();
    fcx.until_cancelled(conn.write_all(&bytes)).await.unwrap();
    let mut response = Vec::new();
    let mut buf = [0; 4096];
    loop {
        let n = fcx.until_cancelled(conn.read(&mut buf)).await.unwrap();
        if n == 0 {
            break;
        }
        response.extend_from_slice(&buf[..n]);
    }
    let response = String::from_utf8(response).unwrap();
    let (head, body) = response.split_once("\r\n\r\n").unwrap();
    (head.to_owned(), body.to_owned())
}
