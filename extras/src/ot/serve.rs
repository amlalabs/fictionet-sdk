//! The two plain services profiles put beside a device's protocol views:
//! a greeting on a TCP port, and a fixed set of web pages.
//!
//! [`Greeting`] sends what a device's FTP or Telnet server sends the moment
//! a client connects, and reads nothing it gets back: what scanners match a
//! service by. A login session is world code. [`Web`] answers each path it
//! knows with its page and every other with its missing page, byte for
//! byte as the device writes them: embedded web servers write status lines
//! and fields that a general server would not, and scanners match on them.

use std::convert::Infallible;
use std::sync::Arc;

use fictionet::Chunk;
use fictionet::stdlib::devices::station::View;
use fictionet::stdlib::layer::{
    Admit, ByteStream, Discard, Env, Layer, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::web::Head;
use fictionet::stdlib::world::net::Host;
use fictionet_buf::Audit;

/// What a device sends when a client connects to `port`, and nothing more.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Greeting {
    /// The port it is on.
    pub port: u16,
    /// The bytes it sends.
    pub bytes: Vec<u8>,
}

impl View for Greeting {
    fn port(&self) -> u16 {
        self.port
    }

    fn serve(self: Box<Self>, port: u16, host: Host) -> Host {
        let bytes: Arc<[u8]> = self.bytes.into();
        host.tcp_stack(port, Discard, move |_| Greet {
            out: vec![
                StreamCommand::End,
                StreamCommand::Write(Chunk::unpaid(bytes.to_vec())),
            ],
            ended: false,
        })
    }
}

/// One connection to a [`Greeting`]: the greeting, then the end of its
/// side once the client ends theirs.
#[derive(Audit)]
struct Greet {
    /// What is left to send, last first; the end waits for the client's.
    out: Vec<StreamCommand>,
    ended: bool,
}

impl Layer for Greet {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        match event {
            StreamEvent::Ended => self.ended = true,
            StreamEvent::Reset => self.out.clear(),
            StreamEvent::Data(_) | StreamEvent::Written(_) => {}
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
        match self.out.last() {
            Some(StreamCommand::End) if !self.ended => None,
            _ => self.out.pop(),
        }
    }

    fn take_event(&mut self) -> Option<Infallible> {
        None
    }
}

/// The HTTP version a device writes in its status line.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Version {
    /// HTTP/1.0.
    Http10,
    /// HTTP/1.1.
    Http11,
}

/// One header field as the device writes it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Field {
    /// The name, with its casing as written.
    pub name: &'static str,
    /// The value.
    pub value: String,
    /// Whether a space follows the colon. Most servers write one; some
    /// embedded ones do not.
    pub spaced: bool,
}

impl Field {
    /// `name: value`, with the space after the colon.
    pub fn new(name: &'static str, value: impl Into<String>) -> Field {
        Field {
            name,
            value: value.into(),
            spaced: true,
        }
    }
}

/// A web page: its status line, its header fields in order, and its body.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Page {
    /// The version in the status line.
    pub version: Version,
    /// The status code.
    pub code: u16,
    /// The reason phrase, as the device writes it; it may be empty.
    pub reason: &'static str,
    /// The header fields, in order.
    pub fields: Vec<Field>,
    /// The body.
    pub body: Vec<u8>,
}

impl Page {
    /// The page's bytes on the wire.
    pub fn to_bytes(&self) -> Vec<u8> {
        let version = match self.version {
            Version::Http10 => "HTTP/1.0",
            Version::Http11 => "HTTP/1.1",
        };
        let mut out = format!("{version} {}", self.code);
        if !self.reason.is_empty() {
            out.push(' ');
            out.push_str(self.reason);
        }
        out.push_str("\r\n");
        for field in &self.fields {
            out.push_str(field.name);
            out.push_str(if field.spaced { ": " } else { ":" });
            out.push_str(&field.value);
            out.push_str("\r\n");
        }
        out.push_str("\r\n");
        let mut bytes = out.into_bytes();
        bytes.extend_from_slice(&self.body);
        bytes
    }
}

/// A device's small web server: the page for each path it has and the
/// page for every other, written exactly as the device writes them, one
/// request per connection, as an HTTP/1.0 server answers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Web {
    /// The port it is on.
    pub port: u16,
    /// Each path and its page.
    pub pages: Vec<(&'static str, Page)>,
    /// What every other path gets.
    pub missing: Page,
}

impl Web {
    /// The bytes that answer a request for `path`.
    pub fn answer(&self, path: &str) -> Vec<u8> {
        self.pages
            .iter()
            .find(|(at, _)| *at == path)
            .map_or(&self.missing, |(_, page)| page)
            .to_bytes()
    }
}

impl View for Web {
    fn port(&self) -> u16 {
        self.port
    }

    fn serve(self: Box<Self>, port: u16, host: Host) -> Host {
        let web = Arc::new(*self);
        host.tcp_stack(port, Discard, move |_| Serve {
            web: web.clone(),
            head: Vec::new(),
            out: Vec::new(),
        })
    }
}

/// One connection to a [`Web`]: the request head, then the answer and the
/// end of the server's side.
#[derive(Audit)]
struct Serve {
    #[audit(skip)]
    web: Arc<Web>,
    head: Vec<u8>,
    /// What is left to send, last first.
    out: Vec<StreamCommand>,
}

impl Serve {
    fn answer(&mut self, path: &str) {
        let bytes = self.web.answer(path);
        self.out = vec![
            StreamCommand::End,
            StreamCommand::Write(Chunk::unpaid(bytes)),
        ];
    }
}

impl Layer for Serve {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        let answered = !self.out.is_empty();
        match event {
            StreamEvent::Data(bytes) if !answered => {
                self.head.extend_from_slice(&bytes);
                match Head::parse_lenient(&self.head) {
                    Ok(Some((head, _))) => self.answer(head.path()),
                    Ok(None) => {}
                    // Not HTTP: the page for no path.
                    Err(_) => self.answer(""),
                }
            }
            StreamEvent::Ended if !answered => self.answer(""),
            StreamEvent::Reset => self.out.clear(),
            _ => {}
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
        self.out.pop()
    }

    fn take_event(&mut self) -> Option<Infallible> {
        None
    }
}
