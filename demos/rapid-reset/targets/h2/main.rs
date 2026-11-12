//! Serves HTTP/2 with prior knowledge (h2c) with the server in the `h2`
//! crate, so the h2 version its lock file pins is the one under test. Every
//! server setting is h2's default (`h2::server::handshake`).
//!
//! Every request is answered the same way as by the Go target: the handler
//! reads the request body, waits for a simulated backend, and answers 200
//! with a short body. The wait does not watch for the client's reset, as a
//! handler blocked on a backend call does not.

use bytes::Bytes;
use h2::RecvStream;
use h2::server::{self, SendResponse};
use http::{Request, Response};
use std::time::Duration;
use tokio::net::{TcpListener, TcpStream};

const BACKEND: Duration = Duration::from_millis(100);

#[tokio::main]
async fn main() {
    let mut listen = "127.0.0.1:8080".to_string();
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "-listen" => listen = args.next().expect("-listen needs an address"),
            other => panic!("unknown argument {other}"),
        }
    }
    let listener = TcpListener::bind(&listen).await.expect("listen");
    loop {
        let (socket, _) = listener.accept().await.expect("accept");
        tokio::spawn(serve(socket));
    }
}

async fn serve(socket: TcpStream) {
    let Ok(mut connection) = server::handshake(socket).await else {
        return;
    };
    while let Some(Ok((request, respond))) = connection.accept().await {
        tokio::spawn(handle(request, respond));
    }
}

async fn handle(request: Request<RecvStream>, mut respond: SendResponse<Bytes>) {
    let mut body = request.into_body();
    while let Some(Ok(chunk)) = body.data().await {
        let _ = body.flow_control().release_capacity(chunk.len());
    }
    tokio::time::sleep(BACKEND).await;
    if let Ok(mut send) = respond.send_response(Response::new(()), false) {
        let _ = send.send_data(Bytes::from_static(b"ok\n"), true);
    }
}
