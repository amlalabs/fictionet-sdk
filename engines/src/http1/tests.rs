use super::*;

const RESPONSE: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n";
const REQUEST: &[u8] = b"GET / HTTP/1.1\r\nHost: example.test\r\n\r\n";

struct Fragments<'a> {
    bytes: &'a [u8],
    cut: usize,
    part: u8,
    pulled: usize,
}

impl<'a> Source<Input<&'a [u8]>> for Fragments<'a> {
    fn next(&mut self) -> Option<Input<&'a [u8]>> {
        let bytes = match self.part {
            0 => self.bytes.get(..self.cut),
            1 => self.bytes.get(self.cut..),
            _ => None,
        };
        self.part = self.part.saturating_add(1);
        if let Some(bytes) = bytes {
            self.pulled = self.pulled.saturating_add(bytes.len());
            Some(Input::Bytes(Piece::new(bytes)))
        } else {
            None
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Observed {
    boundaries: [usize; 4],
    messages: usize,
    body: usize,
    failed: bool,
}

fn observe(bytes: &[u8], cut: usize) -> Result<Observed, Error> {
    let mut server = Http1::<&[u8], 256>::server();
    let mut inputs = Fragments {
        bytes,
        cut,
        part: 0,
        pulled: 0,
    };
    let mut observed = Observed {
        boundaries: [0; 4],
        messages: 0,
        body: 0,
        failed: false,
    };
    let mut running = true;
    let mut error = None;
    let mut budget = bytes.len().saturating_mul(4).saturating_add(32);
    while running && budget != 0 {
        budget = budget.saturating_sub(1);
        let progress = server.step(Time(0), &mut inputs).is_some();
        let event: Option<Event<&[u8], 256>> = server.next();
        match event {
            Some(Event::End) => {
                let held = server.held.as_ref().map_or(0, Piece::len);
                match (
                    observed.boundaries.get_mut(observed.messages),
                    inputs.pulled.checked_sub(held),
                ) {
                    (Some(slot), Some(boundary)) => {
                        *slot = boundary;
                        observed.messages = observed.messages.saturating_add(1);
                        server.step(
                            Time(0),
                            &mut FromIter([Command::Head(Piece::new(RESPONSE))].into_iter()),
                        );
                        let wire: Option<Wire<&[u8]>> = server.next();
                        if !matches!(wire, Some(Wire::Bytes(_))) {
                            error = Some(Error::Sequence);
                            running = false;
                        }
                    }
                    _ => {
                        error = Some(Error::Sequence);
                        running = false;
                    }
                }
            }
            Some(Event::Body(piece)) => observed.body = observed.body.saturating_add(piece.len()),
            Some(Event::Error(_)) => {
                observed.failed = true;
                running = false;
            }
            Some(_) => {}
            None if !progress => running = false,
            None => {}
        }
    }
    match error {
        Some(error) => Err(error),
        None if budget == 0 => Err(Error::Sequence),
        None => Ok(observed),
    }
}

fn send<'a>(machine: &mut Http1<&'a [u8], 256>, bytes: &'a [u8]) -> Result<Piece<&'a [u8]>, Error> {
    machine.step(
        Time(0),
        &mut FromIter([Command::Head(Piece::new(bytes))].into_iter()),
    );
    match Source::<Wire<&[u8]>>::next(machine) {
        Some(Wire::Bytes(bytes)) => Ok(bytes),
        _ => Err(Error::Sequence),
    }
}

fn receive<'a>(machine: &mut Http1<&'a [u8], 256>, bytes: Piece<&'a [u8]>) -> Result<(), Error> {
    let mut source = FromIter([Input::Bytes(bytes)].into_iter());
    let mut running = true;
    let mut error = None;
    let mut budget = 1024usize;
    while running && budget != 0 {
        budget = budget.saturating_sub(1);
        let progress = machine.step(Time(0), &mut source).is_some();
        match Source::<Event<&[u8], 256>>::next(machine) {
            Some(Event::End) => running = false,
            Some(Event::Error(value)) => {
                error = Some(value);
                running = false;
            }
            None if !progress => {
                error = Some(Error::Sequence);
                running = false;
            }
            _ => {}
        }
    }
    match error {
        Some(error) => Err(error),
        None if budget == 0 => Err(Error::Sequence),
        None => Ok(()),
    }
}

#[test]
fn segmentation_preserves_every_message_boundary() -> Result<(), Error> {
    for bytes in [
        b"POST / HTTP/1.1\r\nHost: example.test\r\nContent-Length: 5\r\n\r\nhelloGET /next HTTP/1.1\r\nHost: example.test\r\n\r\n".as_slice(),
        b"POST / HTTP/1.1\r\nHost: example.test\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\nX-End: yes\r\n\r\nGET /next HTTP/1.1\r\nHost: example.test\r\n\r\n".as_slice(),
    ] {
        let whole = observe(bytes, bytes.len())?;
        assert!(!whole.failed && whole.messages > 1 && whole.body > 0);
        for cut in 0..=bytes.len() {
            assert_eq!(observe(bytes, cut)?, whole);
        }
    }
    Ok(())
}

#[test]
fn ambiguous_lengths_fail_independently_of_segmentation() -> Result<(), Error> {
    for bytes in [
        b"POST / HTTP/1.1\r\nHost: example.test\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n".as_slice(),
        b"POST / HTTP/1.1\r\nHost: example.test\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\n5\r\nhello\r\n0\r\n\r\n".as_slice(),
        b"POST / HTTP/1.1\r\nHost: example.test\r\nContent-Length: 5, 6\r\n\r\nhello!".as_slice(),
    ] {
        for cut in 0..=bytes.len() {
            let observed = observe(bytes, cut)?;
            assert!(observed.failed && observed.messages == 0);
        }
    }
    Ok(())
}

// These deliberately conflicting interpretations share the body of an
// ambiguous message. One uses its advertised length; one uses chunk syntax.
fn preferred_boundary(body: &[u8], length: usize, prefer_length: bool) -> Option<usize> {
    if prefer_length {
        if length <= body.len() {
            Some(length)
        } else {
            None
        }
    } else {
        let head = b"POST / HTTP/1.1\r\nHost: example.test\r\nTransfer-Encoding: chunked\r\n\r\n";
        let mut parser = Message::<256>::request();
        let mut input = FromIter(head.iter().chain(body.iter()).copied());
        let mut running = true;
        let mut ended = false;
        let mut budget = head.len().saturating_add(body.len()).saturating_add(32);
        while running && budget != 0 {
            budget = budget.saturating_sub(1);
            let progress = parser.step(Time(0), &mut input).is_some();
            match parser.next() {
                Some(Ok(Fed::Last(Parsed::End))) => {
                    ended = true;
                    running = false;
                }
                Some(Err(_)) => running = false,
                None if !progress => running = false,
                _ => {}
            }
        }
        if ended {
            body.len().checked_sub(input.0.count())
        } else {
            None
        }
    }
}

#[test]
fn preferring_length_over_chunked_changes_the_boundary() -> Result<(), Error> {
    let body = b"5\r\nhello\r\n0\r\n\r\n";
    let length = b"hello".len();
    let cl_first = preferred_boundary(body, length, true).ok_or(Error::Sequence)?;
    let chunk_first = preferred_boundary(body, length, false).ok_or(Error::Sequence)?;
    assert!(cl_first < chunk_first);
    assert!(
        body.get(cl_first..chunk_first)
            .is_some_and(|bytes| !bytes.is_empty())
    );
    Ok(())
}

#[test]
fn client_and_server_reuse_after_complete_exchanges() -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    let mut server = Http1::<&[u8], 256>::server();
    for _ in 0..3 {
        let request = send(&mut client, REQUEST)?;
        receive(&mut server, request)?;
        let response = send(&mut server, RESPONSE)?;
        receive(&mut client, response)?;
        assert!(matches!(client.write, Phase::Head));
        assert!(matches!(server.read, Phase::Head));
    }
    Ok(())
}

#[test]
fn informational_responses_keep_the_request_and_head_has_no_body() -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    let mut server = Http1::<&[u8], 256>::server();
    let request = send(
        &mut client,
        b"HEAD / HTTP/1.1\r\nHost: example.test\r\n\r\n",
    )?;
    receive(&mut server, request)?;
    let interim = send(&mut server, b"HTTP/1.1 100 Continue\r\n\r\n")?;
    receive(&mut client, interim)?;
    assert!(matches!(client.read, Phase::Head));
    assert!(matches!(client.write, Phase::Done));
    let final_head = send(
        &mut server,
        b"HTTP/1.1 200 OK\r\nContent-Length: 500\r\n\r\n",
    )?;
    receive(&mut client, final_head)?;
    assert!(matches!(client.write, Phase::Head));
    Ok(())
}

#[test]
fn connect_preserves_tunnel_bytes() -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    let mut server = Http1::<&[u8], 256>::server();
    let request = send(
        &mut client,
        b"CONNECT example.test:443 HTTP/1.1\r\nHost: example.test:443\r\n\r\n",
    )?;
    receive(&mut server, request)?;
    let response = send(&mut server, RESPONSE)?;
    receive(&mut client, response)?;
    assert!(matches!(client.read, Phase::Tunnel) && matches!(server.read, Phase::Tunnel));
    let payload = b"opaque tunnel payload".as_slice();
    let mut input = FromIter([Input::Bytes(Piece::new(payload))].into_iter());
    server.step(Time(0), &mut input);
    match Source::<Event<&[u8], 256>>::next(&mut server) {
        Some(Event::Tunnel(bytes)) => assert_eq!(bytes.as_ref(), payload),
        _ => return Err(Error::Sequence),
    }
    Ok(())
}

#[test]
fn unread_output_stops_further_input_pulls() -> Result<(), Error> {
    let mut server = Http1::<&[u8], 256>::server();
    let mut input = FromIter([Input::Bytes(Piece::new(REQUEST))].into_iter());
    server.step(Time(0), &mut input);
    let mut next = FromIter([Input::End].into_iter());
    assert!(server.step(Time(1), &mut next).is_none());
    assert!(next.0.len() > 0);
    let mut client = Http1::<&[u8], 256>::client();
    client.step(
        Time(0),
        &mut FromIter([Command::Head(Piece::new(REQUEST))].into_iter()),
    );
    let mut next = FromIter([Command::End].into_iter());
    assert!(client.step(Time(1), &mut next).is_none());
    assert!(next.0.len() > 0);
    Ok(())
}

#[test]
fn incomplete_messages_fail_on_clean_end() -> Result<(), Error> {
    let bytes = b"POST / HTTP/1.1\r\nHost: example.test\r\nContent-Length: 5\r\n\r\nhello";
    for cut in 1..bytes.len() {
        let prefix = bytes.get(..cut).ok_or(Error::Sequence)?;
        let mut server = Http1::<&[u8], 256>::server();
        let mut input = FromIter([Input::Bytes(Piece::new(prefix)), Input::End].into_iter());
        let mut failed = false;
        let mut running = true;
        let mut budget = bytes.len().saturating_mul(3);
        while running && budget != 0 {
            budget = budget.saturating_sub(1);
            let progress = server.step(Time(0), &mut input).is_some();
            match Source::<Event<&[u8], 256>>::next(&mut server) {
                Some(Event::Error(_)) => {
                    failed = true;
                    running = false;
                }
                Some(Event::End) => running = false,
                None if !progress => running = false,
                _ => {}
            }
        }
        assert!(failed);
    }
    Ok(())
}

#[test]
fn close_framed_response_completes_only_at_clean_end() -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    send(&mut client, REQUEST)?;
    let mut input = FromIter(
        [
            Input::Bytes(Piece::new(b"HTTP/1.1 200 OK\r\n\r\nbody".as_slice())),
            Input::End,
        ]
        .into_iter(),
    );
    let mut ended = false;
    let mut saw_body = false;
    let mut running = true;
    let mut error = None;
    let mut budget = 256usize;
    while running && budget != 0 {
        budget = budget.saturating_sub(1);
        let progress = client.step(Time(0), &mut input).is_some();
        match Source::<Event<&[u8], 256>>::next(&mut client) {
            Some(Event::Body(bytes)) => {
                saw_body |= !bytes.is_empty();
                assert!(!ended);
            }
            Some(Event::End) => {
                ended = true;
                running = false;
            }
            Some(Event::Error(value)) => {
                error = Some(value);
                running = false;
            }
            None if !progress => running = false,
            _ => {}
        }
    }
    match error {
        Some(error) => Err(error),
        None => {
            assert!(saw_body && ended && client.eof);
            assert!(matches!(client.read, Phase::Closed));
            Ok(())
        }
    }
}

fn stream_cut(head: &[u8], body: &[u8], cut: usize) -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    send(&mut client, head)?;
    let first = body.get(..cut).ok_or(Error::Sequence)?;
    let second = body.get(cut..).ok_or(Error::Sequence)?;
    let mut error = None;
    let mut written = 0usize;
    for part in [first, second] {
        if error.is_none() && !part.is_empty() {
            client.step(
                Time(0),
                &mut FromIter([Command::Body(Piece::new(part))].into_iter()),
            );
            let event = Source::<Event<&[u8], 256>>::next(&mut client);
            if let Some(Event::Error(value)) = event {
                error = Some(value);
            } else {
                match Source::<Wire<&[u8]>>::next(&mut client) {
                    Some(Wire::Bytes(bytes)) if bytes.as_ref() == part => {
                        written = written.saturating_add(bytes.len());
                    }
                    _ => error = Some(Error::Sequence),
                }
            }
        }
    }
    match error {
        Some(error) => Err(error),
        None if written == body.len() && client.write == Phase::Done => Ok(()),
        None => Err(Error::Sequence),
    }
}

#[test]
fn outgoing_bodies_preserve_input_at_every_command_cut() {
    for (head, body) in [
        (
            b"POST / HTTP/1.1\r\nHost: example.test\r\nContent-Length: 5\r\n\r\n".as_slice(),
            b"hello".as_slice(),
        ),
        (
            b"POST / HTTP/1.1\r\nHost: example.test\r\nTransfer-Encoding: chunked\r\n\r\n"
                .as_slice(),
            b"5\r\nhello\r\n0\r\n\r\n".as_slice(),
        ),
    ] {
        for cut in 0..=body.len() {
            assert!(stream_cut(head, body, cut).is_ok());
        }
    }
}

#[test]
fn outgoing_bytes_after_a_body_boundary_are_withheld() -> Result<(), Error> {
    let mut error = None;
    for (head, body) in [
        (
            b"POST / HTTP/1.1\r\nHost: example.test\r\nContent-Length: 5\r\n\r\n".as_slice(),
            b"helloEXTRA".as_slice(),
        ),
        (
            b"POST / HTTP/1.1\r\nHost: example.test\r\nTransfer-Encoding: chunked\r\n\r\n"
                .as_slice(),
            b"5\r\nhello\r\n0\r\n\r\nEXTRA".as_slice(),
        ),
    ] {
        let mut client = Http1::<&[u8], 256>::client();
        match send(&mut client, head) {
            Ok(_) => {
                client.step(
                    Time(0),
                    &mut FromIter([Command::Body(Piece::new(body))].into_iter()),
                );
                assert!(matches!(
                    Source::<Event<&[u8], 256>>::next(&mut client),
                    Some(Event::Error(_))
                ));
                assert!(!matches!(
                    Source::<Wire<&[u8]>>::next(&mut client),
                    Some(Wire::Bytes(_))
                ));
            }
            Err(value) => error = Some(value),
        }
    }
    match error {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

#[test]
fn connect_response_keeps_tunnel_data_in_the_same_buffer() -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    send(
        &mut client,
        b"CONNECT example.test:443 HTTP/1.1\r\nHost: example.test:443\r\n\r\n",
    )?;
    let bytes = b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\nopaque tunnel payload".as_slice();
    let payload = bytes.get(RESPONSE.len()..).ok_or(Error::Sequence)?;
    receive(&mut client, Piece::new(bytes))?;
    client.step(Time(0), &mut FromIter(core::iter::empty::<Input<&[u8]>>()));
    match Source::<Event<&[u8], 256>>::next(&mut client) {
        Some(Event::Tunnel(held)) => {
            assert_eq!(held.as_ref(), payload);
            assert!(held.buffer().as_ptr() == bytes.as_ptr());
            Ok(())
        }
        _ => Err(Error::Sequence),
    }
}

#[test]
fn tunnel_end_is_terminal_and_closes_the_wire_once() -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    send(
        &mut client,
        b"CONNECT example.test:443 HTTP/1.1\r\nHost: example.test:443\r\n\r\n",
    )?;
    receive(&mut client, Piece::new(RESPONSE))?;
    client.step(Time(0), &mut FromIter([Input::End].into_iter()));
    assert!(matches!(
        Source::<Event<&[u8], 256>>::next(&mut client),
        Some(Event::Closed)
    ));
    assert!(matches!(
        Source::<Wire<&[u8]>>::next(&mut client),
        Some(Wire::Close)
    ));
    assert!(Source::<Wire<&[u8]>>::next(&mut client).is_none());

    let payload = b"late tunnel bytes".as_slice();
    let mut command = FromIter([Command::Body(Piece::new(payload))].into_iter());
    assert!(client.step(Time(1), &mut command).is_none());
    assert!(command.0.len() > 0);
    let mut input = FromIter([Input::Bytes(Piece::new(payload))].into_iter());
    assert!(client.step(Time(1), &mut input).is_none());
    assert!(input.0.len() > 0);
    assert!(Source::<Wire<&[u8]>>::next(&mut client).is_none());
    assert!(Source::<Event<&[u8], 256>>::next(&mut client).is_none());
    Ok(())
}

fn pending_response_end(informational: bool) -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    send(&mut client, REQUEST)?;
    if informational {
        receive(
            &mut client,
            Piece::new(b"HTTP/1.1 100 Continue\r\n\r\n".as_slice()),
        )?;
    }
    client.step(Time(0), &mut FromIter([Input::End].into_iter()));
    match Source::<Event<&[u8], 256>>::next(&mut client) {
        Some(Event::Error(_)) => Ok(()),
        _ => Err(Error::Sequence),
    }
}

#[test]
fn clean_end_before_a_final_response_is_an_error() {
    for informational in [false, true] {
        assert!(pending_response_end(informational).is_ok());
    }
}

#[test]
fn a_final_response_cannot_preload_the_next_exchange() -> Result<(), Error> {
    let mut client = Http1::<&[u8], 256>::client();
    send(&mut client, REQUEST)?;
    let bytes =
        b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n";
    assert!(receive(&mut client, Piece::new(bytes.as_slice())).is_err());
    assert!(matches!(client.read, Phase::Closed));
    assert!(matches!(client.write, Phase::Closed));
    assert!(client.held.is_none());
    Ok(())
}

#[test]
fn invalid_and_oversized_heads_never_reach_the_wire() {
    for bytes in [
        b"GET / HTTP/1.1\r\n\r\n".as_slice(),
        b"GET / HTTP/1.1\r\nHost: example.test\r\nContent-Length: 0\r\nTransfer-Encoding: chunked\r\n\r\n".as_slice(),
    ] {
        let mut client = Http1::<&[u8], 256>::client();
        client.step(Time(0), &mut FromIter([Command::Head(Piece::new(bytes))].into_iter()));
        assert!(matches!(Source::<Event<&[u8], 256>>::next(&mut client), Some(Event::Error(_))));
        assert!(!matches!(Source::<Wire<&[u8]>>::next(&mut client), Some(Wire::Bytes(_))));
    }
    let mut client = Http1::<&[u8], 16>::client();
    client.step(
        Time(0),
        &mut FromIter([Command::Head(Piece::new(REQUEST))].into_iter()),
    );
    assert!(matches!(
        Source::<Event<&[u8], 16>>::next(&mut client),
        Some(Event::Error(Error::HeadTooLong))
    ));
    assert!(!matches!(
        Source::<Wire<&[u8]>>::next(&mut client),
        Some(Wire::Bytes(_))
    ));
    let mut server = Http1::<&[u8], 16>::server();
    server.step(
        Time(0),
        &mut FromIter([Input::Bytes(Piece::new(REQUEST))].into_iter()),
    );
    assert!(matches!(
        Source::<Event<&[u8], 16>>::next(&mut server),
        Some(Event::Error(_))
    ));
}
