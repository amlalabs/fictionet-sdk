use fictionet::stdlib::{
    layer::{
        Admit, ByteStream, Chunk, Env, Handoff, Handover, Layer, LayerWork, StreamCommand,
        StreamEvent, Switch, Top,
    },
    network::ConnInfo,
    services::tls::{Secure, TlsLayer},
};
use fictionet::world::{Env as WorldEnv, Step};
use fictionet::{Spawn, Spawned, time::Instant};
use std::{
    collections::VecDeque,
    convert::Infallible,
    future::poll_fn,
    sync::{Arc, Mutex, Weak},
    task::{Poll, Waker},
    time::Duration,
};

/// What a plaintext [`Mail`] session negotiates at STARTTLS: TLS, and the
/// same session over it once the handshake is done.
pub(super) type MakeMail = Box<dyn FnOnce(&TlsLayer) -> Option<Mail> + Send>;
pub(super) type Secured = Secure<Mail, MakeMail>;

/// A mail connection: plaintext until STARTTLS, then TLS.
pub(super) type Starttls = Switch<Mail, Secured>;

/// SMTP-style STARTTLS as layers: the banner, then `STARTTLS`, then TLS on
/// the same connection with the same session above it.
///
/// After its go-ahead the session reads nothing more in plaintext: what a
/// client pipelines after STARTTLS is dropped, never read as a command and
/// never handed to TLS. TLS takes over once the go-ahead
/// is written, so no completion of a plaintext write reaches it. `SUB`
/// subscribes the session to fills, which its work waits for, on either
/// side of STARTTLS.
#[derive(fictionet_buf::Audit)]
pub(super) struct Mail {
    /// Who the session is with, and over TLS the name the client asked
    /// for.
    pub(super) conn: ConnInfo,
    /// The config STARTTLS shakes hands with, the run state of the TLS it
    /// starts, and how long the client has to; `None` over TLS, where
    /// STARTTLS is refused.
    #[audit(skip)]
    starttls: Option<(Arc<rustls::ServerConfig>, rustls::RunState, Duration)>,
    pub(super) input: Vec<u8>,
    pub(super) out: VecDeque<Vec<u8>>,
    pub(super) produced: u64,
    pub(super) written: u64,
    /// The TLS session STARTTLS negotiated, until it takes over.
    pub(super) next: Option<Box<Secured>>,
    /// What came from below after STARTTLS for TLS to hear: the end of
    /// input or a reset.
    pub(super) below: Vec<StreamEvent>,
    pub(super) input_over: bool,
    pub(super) end_sent: bool,
    /// Where `SUB` subscribes the session to fills.
    book: Book,
    /// The session's fills once it subscribed, carried across STARTTLS.
    inbox: Option<Inbox>,
    /// Whether work waits on the inbox.
    pub(super) waiting: bool,
    /// Held while the session lives: its work ends with it.
    #[audit(skip)]
    alive: Arc<()>,
    /// What a careless session does with plaintext pipelined after
    /// STARTTLS, instead of dropping it.
    pub(super) careless: Option<Careless>,
}

/// How a careless STARTTLS session leaves what the client pipelined after
/// STARTTLS to the switch.
#[derive(fictionet_buf::Audit, Clone, Copy)]
pub(super) enum Careless {
    /// It hands it over, as a protocol does whose successor is a tunnel.
    HandsOver,
    /// It stops taking input at STARTTLS, and the rest waits below.
    Refuses,
}

/// Fills waiting for one subscribed session, and the waker of the work
/// that waits for them.
#[derive(fictionet_buf::Audit, Default)]
pub(super) struct Fills {
    queue: VecDeque<String>,
    waker: Option<Waker>,
}

pub(super) type Inbox = Arc<Mutex<Fills>>;

/// Every subscribed session's inbox.
pub(super) type Book = Arc<Mutex<Vec<Inbox>>>;

/// Sends `fill` to every subscribed session and wakes its work.
pub(super) fn fill(book: &Book, fill: &str) {
    for inbox in book.lock().unwrap().iter() {
        let mut fills = inbox.lock().unwrap();
        fills.queue.push_back(fill.to_owned());
        if let Some(waker) = fills.waker.take() {
            waker.wake();
        }
    }
}

/// Waits for the next fill in one inbox, as a task of the run, for the
/// session that asked while it lives. `None` if it was cancelled before
/// one came.
#[derive(fictionet_buf::Audit)]
pub(super) struct NextFill {
    next: Spawned<String>,
    #[audit(skip)]
    session: Weak<()>,
}

impl NextFill {
    fn new(inbox: Inbox, session: &Arc<()>) -> NextFill {
        let session = Arc::downgrade(session);
        let next = Spawned::new(move |_| {
            poll_fn(move |cx| {
                let mut fills = inbox.lock().unwrap();
                match fills.queue.pop_front() {
                    Some(fill) => Poll::Ready(fill),
                    None => {
                        fills.waker = Some(cx.waker().clone());
                        Poll::Pending
                    }
                }
            })
        });
        NextFill { next, session }
    }
}

impl<S: Spawn, P> Step<S, P> for NextFill {
    type Output = Option<String>;

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<Option<String>> {
        self.next.step(env).map(Result::ok)
    }

    fn cancel(self, env: &mut WorldEnv<'_, S, P>) {
        self.next.cancel(env);
    }
}

/// A session that handed over to TLS is gone, and its wait with it: the
/// session over TLS waits on the inbox in its place.
impl<S: Spawn, P> LayerWork<S, P> for NextFill {
    fn ended(&self) -> bool {
        self.session.strong_count() == 0
    }
}

impl Mail {
    /// A plaintext session with `conn`, which offers STARTTLS with
    /// `config`, its TLS running with `shared`, and gives the client
    /// `handshake` to shake hands.
    pub(super) fn plain(
        conn: ConnInfo,
        config: Arc<rustls::ServerConfig>,
        shared: rustls::RunState,
        handshake: Duration,
    ) -> Mail {
        let mut mail = Mail::secure(conn);
        mail.starttls = Some((config, shared, handshake));
        mail.out.push_back(b"220 mail ready\r\n".to_vec());
        mail
    }

    /// A session with `conn` over TLS, where the client speaks first.
    pub(super) fn secure(conn: ConnInfo) -> Mail {
        Mail {
            conn,
            starttls: None,
            input: Vec::new(),
            out: VecDeque::new(),
            produced: 0,
            written: 0,
            next: None,
            below: Vec::new(),
            input_over: false,
            end_sent: false,
            book: Book::default(),
            inbox: None,
            waiting: false,
            alive: Arc::new(()),
            careless: None,
        }
    }

    /// The same session, subscribing to fills in `book`.
    pub(super) fn subscribing(mut self, book: Book) -> Mail {
        self.book = book;
        self
    }

    fn answer(&mut self, now: Instant, line: &[u8]) {
        match (line, self.starttls.take()) {
            (b"STARTTLS", Some((config, shared, handshake))) => {
                self.out.push_back(b"220 go ahead\r\n".to_vec());
                let tls = TlsLayer::new(config, shared).handshake_by(now + handshake);
                let conn = self.conn.clone();
                let book = self.book.clone();
                let inbox = self.inbox.clone();
                let over: MakeMail = Box::new(move |tls| {
                    let sni = tls.hello().and_then(|hello| hello.server_name());
                    let mut mail = Mail::secure(conn.over_tls(sni, tls.alpn())).subscribing(book);
                    mail.inbox = inbox;
                    Some(mail)
                });
                self.next = Some(Box::new(Secure::new(tls, over)));
            }
            (b"SUB", starttls) => {
                self.starttls = starttls;
                let inbox = Inbox::default();
                self.book.lock().unwrap().push(inbox.clone());
                self.inbox = Some(inbox);
                self.out.push_back(b"250 subscribed\r\n".to_vec());
            }
            (b"EHLO", starttls) => {
                self.starttls = starttls;
                let sni = self.conn.sni.as_deref().unwrap_or("-");
                let reply = format!("250 hello tls={} sni={sni}\r\n", self.conn.tls);
                self.out.push_back(reply.into_bytes());
            }
            (_, starttls) => {
                self.starttls = starttls;
                self.out.push_back(b"500 what\r\n".to_vec());
            }
        }
    }
}

impl Layer for Mail {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = NextFill;
    type Done = Option<String>;
    type Error = Infallible;

    fn is_terminal(&self) -> bool {
        self.end_sent
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        match event {
            StreamEvent::Written(n) => self.written += n,
            StreamEvent::Data(chunk) if self.next.is_some() => match self.careless {
                None => {}
                Some(Careless::HandsOver) => self.below.push(StreamEvent::Data(chunk)),
                Some(Careless::Refuses) => return Ok(Admit::Blocked(StreamEvent::Data(chunk))),
            },
            StreamEvent::Data(_) if self.input_over => return Ok(Admit::Closed(event)),
            StreamEvent::Data(mut chunk) => {
                self.input.extend_from_slice(&chunk);
                while self.next.is_none()
                    && let Some(end) = self.input.iter().position(|b| *b == b'\n')
                {
                    let line: Vec<u8> = self.input.drain(..=end).collect();
                    let line = line.strip_suffix(b"\n").unwrap_or(&line);
                    let line = line.strip_suffix(b"\r").unwrap_or(line);
                    self.answer(env.now(), line);
                }
                if self.next.is_some() {
                    // What came after STARTTLS in this chunk.
                    let rest = std::mem::take(&mut self.input);
                    match self.careless {
                        None => {}
                        Some(Careless::HandsOver) => {
                            self.below.push(StreamEvent::Data(Chunk::unpaid(rest)))
                        }
                        Some(Careless::Refuses) if !rest.is_empty() => {
                            chunk.advance(chunk.len() - rest.len());
                            return Ok(Admit::Partial(StreamEvent::Data(chunk)));
                        }
                        Some(Careless::Refuses) => {}
                    }
                } else if self.input.len() > 512 {
                    self.input_over = true;
                }
            }
            StreamEvent::Ended | StreamEvent::Reset if self.next.is_some() => {
                self.below.push(event)
            }
            StreamEvent::Ended | StreamEvent::Reset => self.input_over = true,
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        if let Some(bytes) = self.out.pop_front() {
            self.produced += bytes.len() as u64;
            return Some(StreamCommand::Write(Chunk::unpaid(bytes)));
        }
        if self.input_over && self.next.is_none() && !self.end_sent {
            self.end_sent = true;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }

    fn take_work(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<NextFill> {
        if self.waiting || self.next.is_some() {
            return None;
        }
        let inbox = self.inbox.clone()?;
        self.waiting = true;
        Some(NextFill::new(inbox, &self.alive))
    }

    fn on_done(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        fill: Option<String>,
    ) -> Result<(), Infallible> {
        self.waiting = false;
        match fill {
            Some(fill) => self
                .out
                .push_back(format!("250 fill {fill}\r\n").into_bytes()),
            // Work that never brought a fill ends the session.
            None => self.input_over = true,
        }
        Ok(())
    }
}

impl Handoff for Mail {
    type Next = Secured;

    fn handover(&mut self) -> Option<Handover<Secured, ByteStream, Top>> {
        if !self.out.is_empty() || self.written < self.produced {
            return None;
        }
        Some(Handover {
            next: *self.next.take()?,
            below: std::mem::take(&mut self.below),
            above: Vec::new(),
        })
    }
}
