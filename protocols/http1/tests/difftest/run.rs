//! Reads a wire with the decoder and reduces what it reports to what a
//! recipient decided: for each message, whether its head was taken, its
//! content, and whether it ended; then how the stream stopped. The
//! reference implementations' results are reduced to the same shape, so
//! the two can be compared where the RFCs fix the answer.

use fictionet_proto_http1::http1::{After, Asked, BodyKind, Config, Decoder, Event, Limits};

/// Limits roomy enough that no reference case meets them.
pub const CONFIG: Config = Config {
    limits: Limits {
        max_target: 4096,
        max_header: 16384,
        max_method: 64,
        max_trailer: 4096,
        max_field_line: 8192,
        max_status_line: 4170,
    },
    max_content: 1 << 32,
};

pub type Roomy = Decoder<24576, 7000>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Msg {
    pub head: bool,
    pub body: Vec<u8>,
    pub complete: bool,
}

/// How the stream stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// No error: the stream ran out, or the connection closes after the
    /// last message.
    Clean,
    /// A message was refused or its body could not be read.
    Error,
    /// The connection became a tunnel or switched protocol.
    Handed,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub messages: Vec<Msg>,
    pub end: End,
    /// Why the decoder refused, when it did.
    pub why: Option<String>,
}

/// The side that reads: a server reads requests; a client reads responses
/// to requests of these methods, one per message, the last repeated.
#[derive(Clone, Copy, Debug)]
pub enum Side<'a> {
    Server,
    Client(&'a [Asked]),
}

struct Run<'a> {
    decoder: Box<Roomy>,
    side: Side<'a>,
    index: usize,
    out: Outcome,
    kind: BodyKind,
    live: bool,
    /// The request just read closes the connection.
    close: bool,
}

impl Run<'_> {
    fn start(&mut self) {
        match self.side {
            Side::Server => self.decoder.request(),
            Side::Client(asked) => {
                let at = self.index.min(asked.len().saturating_sub(1));
                self.decoder.response(asked[at]);
            }
        }
    }

    fn refused(&mut self, why: String) {
        self.out.messages.push(Msg {
            head: false,
            body: Vec::new(),
            complete: false,
        });
        self.out.end = End::Error;
        self.out.why = Some(why);
    }

    fn event(&mut self, event: Event, segment: &[u8]) {
        match event {
            Event::RequestHead => {
                self.kind = self.decoder.request_head().kind;
                self.close = self.decoder.request_head().close;
                self.out.messages.push(Msg {
                    head: true,
                    body: Vec::new(),
                    complete: false,
                });
            }
            Event::ResponseHead => {
                self.kind = self.decoder.response_head().kind;
                self.out.messages.push(Msg {
                    head: true,
                    body: Vec::new(),
                    complete: false,
                });
            }
            Event::RejectedHead(why) => self.refused(format!("{why:?}")),
            Event::RejectedResponse(why) => self.refused(format!("response {why:?}")),
            Event::Content(span) => {
                let content = span.of(segment).expect("content in the segment");
                self.out
                    .messages
                    .last_mut()
                    .expect("content after a head")
                    .body
                    .extend_from_slice(content);
            }
            Event::EndBody => {
                self.out.messages.last_mut().expect("a message").complete = true;
            }
            Event::BrokenBody(why) => {
                self.out.end = End::Error;
                self.out.why = Some(format!("body {why:?}"));
            }
        }
    }

    fn stop(&mut self, after: After, at_end: bool) {
        // A step stops only once the message is over; the end of the
        // stream stops it over only when the body runs to the close.
        let over = !at_end || self.kind == BodyKind::UntilClose;
        if (self.out.end != End::Error) & over
            && let Some(last) = self.out.messages.last_mut()
        {
            last.complete = true;
        }
        self.index += 1;
        match after {
            // A server processes no request after one that closes the
            // connection (RFC 9112 9.6); the engine stops reading there.
            After::Next if matches!(self.side, Side::Server) && self.close => self.live = false,
            After::Next => self.start(),
            After::Tunnel | After::Switched => {
                if self.out.end != End::Error {
                    self.out.end = End::Handed;
                }
                self.live = false;
            }
            After::Close => self.live = false,
        }
    }
}

/// What the decoder reports for `pieces`, read in order; `eof` says the
/// stream ends after them.
pub fn outcome(pieces: &[&[u8]], side: Side<'_>, eof: bool) -> Outcome {
    let decoder = match side {
        Side::Server => Roomy::server(CONFIG),
        Side::Client(_) => Roomy::client(CONFIG),
    };
    let mut run = Run {
        decoder: Box::new(decoder.expect("limits that fit")),
        side,
        index: 0,
        out: Outcome {
            messages: Vec::new(),
            end: End::Clean,
            why: None,
        },
        kind: BodyKind::None,
        live: true,
        close: false,
    };
    run.start();
    for piece in pieces {
        let mut rest: &[u8] = piece;
        while run.live {
            let step = run.decoder.step(rest);
            if let Some(event) = step.event {
                run.event(event, rest);
            }
            rest = &rest[step.consumed..];
            match step.stop {
                Some(after) => run.stop(after, false),
                None if step.event.is_none() => break,
                None => {}
            }
        }
    }
    if run.live && eof {
        let step = run.decoder.end();
        if let Some(event) = step.event {
            run.event(event, &[]);
        }
        if let Some(after) = step.stop {
            run.stop(after, true);
        }
    }
    run.out
}

/// The outcome of the whole wire, checked to be the same for the wire cut
/// at every octet and fed an octet at a time.
pub fn outcome_at_every_cut(wire: &[u8], side: Side<'_>, eof: bool) -> Outcome {
    let whole = outcome(&[wire], side, eof);
    for cut in 1..wire.len() {
        let (left, right) = wire.split_at(cut);
        assert_eq!(
            outcome(&[left, right], side, eof),
            whole,
            "cut at {cut} of {:?}",
            String::from_utf8_lossy(wire)
        );
    }
    let octets: Vec<&[u8]> = wire.chunks(1).collect();
    assert_eq!(
        outcome(&octets, side, eof),
        whole,
        "octet by octet: {:?}",
        String::from_utf8_lossy(wire)
    );
    whole
}
