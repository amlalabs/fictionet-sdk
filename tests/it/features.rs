//! Feature-specific runtime contracts.

#[test]
fn http_alpn_matches_transport_features() {
    use fictionet::stdlib::{web::httpd, world::net::Port};
    let server: Port = httpd::Server::new(fictionet_test_support::handler(|_, _| {
        ::http::Response::builder()
            .status(404)
            .body(bytes::Bytes::new())
            .unwrap()
    }))
    .into();
    assert_eq!(server.alpn, [b"h2".to_vec(), b"http/1.1".to_vec()]);
}

#[test]
fn mutex_guard_excludes_another_lock() {
    let mutex = fictionet::sync::Mutex::new(0);
    let mut guard = mutex.lock();
    assert!(mutex.try_lock().is_none());
    *guard = 9;
    drop(guard);
    assert_eq!(*mutex.try_lock().unwrap(), 9);
}

mod http {
    use fictionet::stdlib::{
        network::{ConnectionExt, ip, tcp},
        web::httpd,
        world::net,
    };
    use fictionet::{Cx, Seed};
    use std::net::{Ipv4Addr, SocketAddr};

    async fn client(fcx: &Cx, router: impl httpd::Handler) -> tcp::TcpConnection {
        let (attacher, attachments) = fictionet::attachments();
        net::Net::new(fictionet_extras::network::cdn_pools())
            .host("site", |host| {
                host.at(Ipv4Addr::new(104, 18, 0, 1))
                    .dns_name("example.test")
                    .port_server(80, httpd::Server::new(router))
            })
            .start(fcx, attachments)
            .unwrap();
        let end = attacher.attach("client").unwrap();
        let (t, _u, _i, _o) = ip::split_protocols(fcx, end);
        let endpoint = tcp::endpoint(fcx, t, Ipv4Addr::new(10, 0, 0, 2).into());
        endpoint
            .connect(fcx, SocketAddr::from(([104, 18, 0, 1], 80)))
            .await
            .unwrap()
    }

    async fn head(fcx: &Cx, conn: &mut tcp::TcpConnection) -> String {
        let mut bytes = Vec::new();
        while !bytes.ends_with(b"\r\n\r\n") {
            let mut byte = [0];
            assert_eq!(
                conn.read(fcx, &mut byte).await.unwrap(),
                1,
                "connection closed: {}",
                String::from_utf8_lossy(&bytes)
            );
            bytes.push(byte[0]);
        }
        String::from_utf8(bytes).unwrap().to_lowercase()
    }

    #[test]
    fn http2_prior_knowledge_works_with_std() {
        use fictionet::stdlib::{codec::Wire, protocols::http2};
        fictionet::block_on(fictionet::lab(Seed::from_u64(1), |fcx| async move {
            let router = fictionet_test_support::handler(
                |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
                 _: http::Request<bytes::Bytes>| {
                    http::Response::new("hello over h2".into())
                },
            );
            let mut conn = client(&fcx, router).await;
            let mut input = http2::PREFACE.to_vec();
            http2::Settings {
                flags: 0,
                entries: Vec::new(),
            }
            .write(&mut input)?;
            let mut fragment = Vec::new();
            for (name, value) in [
                (":method", "GET"),
                (":scheme", "http"),
                (":authority", "example.test"),
                (":path", "/"),
            ] {
                fictionet::stdlib::protocols::hpack::Field::new(name, value)
                    .write(&mut fragment)?;
            }
            http2::Headers {
                stream: 1,
                flags: 5,
                fragment,
                priority: None,
                padding: None,
            }
            .write(&mut input)?;
            conn.write_all(&fcx, &input).await?;
            let mut blocks = http2::HeaderBlocks::with_limits(Default::default());
            let mut body = Vec::new();
            let mut status = None;
            loop {
                let mut bytes = vec![0; 9];
                for byte in &mut bytes {
                    assert_eq!(conn.read(&fcx, std::slice::from_mut(byte)).await?, 1);
                }
                let header = http2::FrameHeader::parse(&bytes)?;
                bytes.resize(9 + header.length, 0);
                let mut at = 9;
                while at < bytes.len() {
                    let n = conn.read(&fcx, &mut bytes[at..]).await?;
                    assert_ne!(n, 0);
                    at += n;
                }
                let frame = http2::Frame::parse(&bytes)?;
                let mut fields = fictionet::stdlib::protocols::fields::Fields::new();
                if blocks
                    .read_frame(&frame, &mut fields, &fictionet::Budget::unlimited())?
                    .complete
                {
                    status = fields.get(b":status").map(<[u8]>::to_vec);
                }
                match frame {
                    http2::Frame::Settings(s) if s.flags & 1 == 0 => {
                        conn.write_all(
                            &fcx,
                            &http2::Settings {
                                flags: 1,
                                entries: Vec::new(),
                            }
                            .to_bytes()?,
                        )
                        .await?;
                    }
                    http2::Frame::Data(d) => {
                        assert_eq!(d.stream, 1);
                        body.extend(d.data);
                        if d.flags & 1 != 0 {
                            break;
                        }
                    }
                    http2::Frame::Reset(r) => panic!("request reset: {r:?}"),
                    http2::Frame::GoAway(g) => panic!("connection ended: {g:?}"),
                    _ => {}
                }
            }
            assert_eq!(status.as_deref(), Some(b"200".as_slice()));
            assert_eq!(body, b"hello over h2");
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    #[cfg(feature = "tokio")]
    #[test]
    fn tower_upgrade_handoff_survives_a_handler_wrapper() {
        struct Wrapped<H>(H);
        impl<H: httpd::Handler> httpd::Handler for Wrapped<H> {
            fn call(
                &self,
                request: fictionet::stdlib::web::Request,
                ex: &mut httpd::Exchange<'_>,
            ) -> httpd::Reply {
                self.0.call(request, ex)
            }
        }
        // The tower service receives the native request body.
        async fn echo(request: axum::extract::Request) -> String {
            let upgradable = request
                .extensions()
                .get::<hyper::upgrade::OnUpgrade>()
                .is_some();
            let body = axum::body::to_bytes(request.into_body(), 64).await.unwrap();
            format!("{upgradable} {}", String::from_utf8_lossy(&body))
        }
        for body in [
            b"Content-Length: 4\r\n\r\nbody".as_slice(),
            b"Transfer-Encoding: chunked\r\n\r\n4\r\nbody\r\n0\r\n\r\n".as_slice(),
        ] {
            fictionet::block_on(fictionet::lab(Seed::from_u64(1), |fcx| async move {
                let app = axum::Router::new().route("/", axum::routing::post(echo));
                let mut conn = client(&fcx, Wrapped(fictionet_extras::httpd::tower(app))).await;
                let mut input = b"POST / HTTP/1.1\r\nHost: example.test\r\nConnection: keep-alive, Upgrade\r\nUpgrade: websocket\r\n".to_vec();
                input.extend_from_slice(body);
                conn.write_all(&fcx, &input).await?;
                assert!(head(&fcx, &mut conn).await.starts_with("http/1.1 200"));
                let mut bytes = [0; 10];
                let mut at = 0;
                while at < bytes.len() {
                    let n = conn.read(&fcx, &mut bytes[at..]).await?;
                    assert_ne!(n, 0);
                    at += n;
                }
                assert_eq!(&bytes, b"false body");
                fcx.cancel();
                Ok(())
            })).unwrap();
        }
    }

    #[cfg(feature = "tokio")]
    #[test]
    fn tower_upgrade_with_a_cut_off_body_is_answered() {
        fictionet::block_on(fictionet::lab(Seed::from_u64(1), |fcx| async move {
            let app = axum::Router::new().route("/", axum::routing::post(|| async { "reached" }));
            let mut conn = client(&fcx, fictionet_extras::httpd::tower(app)).await;
            conn.write_all(&fcx, b"POST / HTTP/1.1\r\nHost: example.test\r\nConnection: Upgrade\r\nUpgrade: websocket\r\nContent-Length: 10\r\n\r\nbody").await?;
            conn.shutdown(&fcx).await?;
            assert!(head(&fcx, &mut conn).await.starts_with("http/1.1 400"));
            while conn.read(&fcx, &mut [0; 64]).await? != 0 {}
            fcx.cancel();
            Ok(())
        })).unwrap();
    }

    #[test]
    fn upgrade_request_can_receive_an_ordinary_response() {
        fictionet::block_on(fictionet::lab(Seed::from_u64(2), |fcx| async move {
            let router = fictionet_test_support::handler(|_: &mut fictionet::stdlib::web::httpd::Exchange<'_>, _: http::Request<bytes::Bytes>| http::Response::new("route response".into()));
            let mut conn = client(&fcx, router).await;
            conn.write_all(&fcx, b"GET / HTTP/1.1\r\nHost: example.test\r\nConnection: upgrade\r\nUpgrade: websocket\r\n\r\n").await?;
            assert!(head(&fcx, &mut conn).await.starts_with("http/1.1 200"));
            let mut body = [0; 14];
            let mut n = 0;
            while n < body.len() {
                let read = conn.read(&fcx, &mut body[n..]).await?;
                assert!(read > 0);
                n += read;
            }
            assert_eq!(&body, b"route response");
            fcx.cancel();
            Ok(())
        })).unwrap();
    }

    #[test]
    fn websocket_continuation_exchanges_messages_through_server() {
        use fictionet::stdlib::{
            codec::{Side, Stream, Wire},
            protocols::websocket::{self, Message, Messages},
        };
        /// Echoes data and handles control messages on the upgraded connection.
        async fn echo(
            fcx: &fictionet::Cx,
            mut conn: Box<dyn fictionet::stdlib::network::Connection>,
        ) -> fictionet::Result {
            let mut stream = Stream::new(Messages::for_receiver(Side::Server));
            loop {
                while let Some(message) = stream.next() {
                    let message = match message.map_err(|e| fictionet::Error::msg(e.to_string()))? {
                        Message::Ping(payload) => Message::Pong(payload),
                        Message::Pong(_) => continue,
                        other => other,
                    };
                    let closing = matches!(message, Message::Close(_));
                    conn.write_all(fcx, &message.to_frame(None)?.to_bytes()?)
                        .await?;
                    if closing {
                        return Ok(());
                    }
                }
                let mut buf = [0; 1024];
                let n = conn.read(fcx, &mut buf).await?;
                if n == 0 {
                    return Ok(());
                }
                let _ = stream.push(&buf[..n]);
            }
        }
        fictionet::block_on(fictionet::lab(Seed::from_u64(3), |fcx| async move {
            let router = fictionet_test_support::handler(|ex: &mut fictionet::stdlib::web::httpd::Exchange<'_>, request: http::Request<bytes::Bytes>| {
                let headers: Vec<_> = request.headers().iter().map(|(n, v)| (n.as_str(), v.to_str().unwrap())).collect();
                let upgrade = websocket::check_request(&headers).unwrap();
                assert!(ex.conn().local.is_some());
                let mut response = ::http::Response::builder().status(101);
                for (name, value) in upgrade.response_headers(None).unwrap() { response = response.header(name, value); }
                let mut response = response.body(bytes::Bytes::new()).unwrap();
                response.extensions_mut().insert(httpd::UpgradeHandler::new(move |fcx, conn| async move {
                    let _ = echo(&fcx, conn).await;
                }));
                response
            });
            let mut conn = client(&fcx, router).await;
            let mut request = b"GET / HTTP/1.1\r\nHost: example.test\r\nConnection: upgrade\r\nUpgrade: websocket\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n".to_vec();
            // Send the first frame with the handshake to check unread bytes survive.
            request.extend(Message::Text("hello".into()).to_frame(Some([1, 2, 3, 4])).unwrap().to_bytes().unwrap());
            request.extend(Message::Ping(b"probe".to_vec()).to_frame(Some([5, 6, 7, 8])).unwrap().to_bytes().unwrap());
            request.extend(Message::Pong(b"unsolicited".to_vec()).to_frame(Some([9, 10, 11, 12])).unwrap().to_bytes().unwrap());
            conn.write_all(&fcx, &request).await?;
            let response = head(&fcx, &mut conn).await;
            assert!(response.starts_with("http/1.1 101"), "{response}");
            assert!(response.contains("connection: upgrade\r\n"), "{response}");
            assert!(response.contains("sec-websocket-accept: s3pplmbitxaq9kygzzhzrbk+xoo="), "{response}");
            let mut stream = Stream::new(Messages::for_receiver(Side::Client));
            for expected in [Message::Text("hello".into()), Message::Pong(b"probe".to_vec())] {
                loop {
                    if let Some(message) = stream.next() {
                        assert_eq!(message.unwrap(), expected);
                        break;
                    }
                    let mut buf = [0; 1024];
                    let n = conn.read(&fcx, &mut buf).await?;
                    assert!(n > 0);
                    assert_eq!(stream.push(&buf[..n]), n);
                }
            }
            assert!(stream.next().is_none());
            let close = Message::Close(Some(websocket::Close::new(1000)));
            conn.write_all(&fcx, &close.to_frame(Some([1, 2, 3, 4]))?.to_bytes()?).await?;
            let mut reply = Vec::new();
            loop {
                let mut buf = [0; 1024];
                let n = conn.read(&fcx, &mut buf).await?;
                if n == 0 { break; }
                reply.extend_from_slice(&buf[..n]);
            }
            // One unmasked Close echoing the code, then nothing before EOF.
            let mut replies = Stream::new(Messages::for_receiver(Side::Client));
            assert_eq!(replies.push(&reply), reply.len());
            replies.end();
            match replies.next() {
                Some(Ok(Message::Close(Some(close)))) => assert_eq!(close.code, 1000),
                other => panic!("expected one close reply, got {other:?}"),
            }
            assert!(replies.next().is_none());
            assert!(replies.is_done() && replies.unread().is_empty(), "bytes after the close reply");
            fcx.cancel();
            Ok(())
        })).unwrap();
    }
}
