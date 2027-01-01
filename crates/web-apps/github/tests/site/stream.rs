//! A real TCP connection forked during a chunked HTTP operation.

use super::{head, site, visit};
use fictionet_core::Time;
use fictionet_net::{OwnedNet, TcpStream, phy::Loopback, time::Instant};
use fictionet_web::{Request, Server, Site, Turn};
use fictionet_web_app_github::{API, GitHub};
use std::num::NonZeroUsize;

#[path = "../../examples/serve/net.rs"]
mod net;

#[derive(Clone)]
struct Session {
    net: OwnedNet,
    device: Loopback,
    peer: TcpStream,
    server: Server<GitHub>,
    site: GitHub,
    clock: u64,
}

impl Session {
    fn run(&mut self, wire: &[u8]) -> Vec<u8> {
        if !wire.is_empty() {
            assert_eq!(self.net.tcp_mut(&self.peer).send(wire), Ok(wire.len()));
        }
        let mut response = Vec::new();
        for _ in 0..32 {
            self.clock += 1000;
            self.net
                .poll(Instant::from_micros(self.clock as i64), &mut self.device);
            if let Turn::Request(call) = self
                .server
                .drive(
                    Time(self.clock),
                    &mut self.net,
                    &self.site,
                    NonZeroUsize::new(32).unwrap(),
                )
                .unwrap()
            {
                assert_eq!(call.origin().host, API);
                call.answer(&mut self.site, visit(Some("ann"), 7));
            }
            let mut tcp = self.net.tcp_mut(&self.peer);
            while tcp.status().unwrap().can_recv {
                let bytes = tcp.peek(usize::MAX).unwrap();
                response.extend_from_slice(bytes);
                let count = bytes.len();
                tcp.consume(count).unwrap();
            }
        }
        response
    }
}

#[test]
fn two_branches_commit_different_json_after_a_common_prefix() {
    let (net, device, peer, server) = net::open();
    let mut first = Session {
        net,
        device,
        peer,
        server,
        site: site(),
        clock: 0,
    };
    first.run(&[]);
    assert_eq!(first.server.connections(), 1);
    let original = first.site.clone();
    let head=b"POST /repos/ann/book/issues HTTP/1.1\r\nHost: api.github.com\r\nTransfer-Encoding: chunked\r\nContent-Type: application/json\r\n\r\na\r\n{\"title\":\"\r\n";
    assert_eq!(first.run(head), b"");
    assert_eq!(first.site, original);
    let mut other = first.clone();
    for (session, title) in [(&mut first, "North"), (&mut other, "South")] {
        let bytes = format!("7\r\n{title}\"}}\r\n0\r\n\r\n");
        let reply = String::from_utf8(session.run(bytes.as_bytes())).unwrap();
        assert!(reply.starts_with("HTTP/1.1 201 "), "{reply}");
        assert!(reply.contains(&format!("\"title\":\"{title}\"")));
        let read = b"GET /repos/ann/book/issues/1 HTTP/1.1\r\nHost: api.github.com\r\n\r\n";
        let reply = String::from_utf8(session.run(read)).unwrap();
        assert!(reply.starts_with("HTTP/1.1 200 "));
        assert!(reply.contains(&format!("\"title\":\"{title}\"")));
        assert_eq!(session.site.events().len(), original.events().len() + 1);
    }
    assert_eq!(
        first
            .site
            .repository("ann/book")
            .unwrap()
            .issue(1)
            .unwrap()
            .title,
        "North"
    );
    assert_eq!(
        other
            .site
            .repository("ann/book")
            .unwrap()
            .issue(1)
            .unwrap()
            .title,
        "South"
    );
}

#[test]
fn uploads_are_bounded_and_ambiguous_credentials_never_commit() {
    let mut site = site();
    let before = site.clone();
    let req = head(API, "POST", "/repos/ann/book/issues");
    let huge = Request {
        length: Some(u64::MAX),
        ..req
    };
    assert_eq!(site.begin(huge).unwrap_err().status, 413);
    let fields = [
        ("authorization".into(), b"Bearer one".to_vec()),
        ("Authorization".into(), b"Bearer two".to_vec()),
    ];
    let req = Request {
        fields: &fields,
        ..req
    };
    let mut upload = site.begin(req).unwrap();
    let data = br#"{"title":"North"}"#;
    assert_eq!(site.receive(&mut upload, data).unwrap(), data.len());
    let reply = site.finish(req, upload, &[], visit(Some("ann"), 5));
    assert_eq!(reply.status, 400);
    assert_eq!(site, before);
}
