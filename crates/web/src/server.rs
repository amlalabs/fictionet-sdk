//! One active upload per connection. The protocol engine orders pipelined requests.
mod incoming;
mod response;
mod row;

use crate::{Error, Field, Limits, Origin, Site, Visit, channel::Channel};
use alloc::vec::Vec;
use core::num::NonZeroUsize;
use fictionet_core::{Endpoint, Time};
use fictionet_net::{OwnedNet, TcpListener};
#[cfg(feature = "rustls")]
use fictionet_tls_rustls::rustls::ServerConfig;
use row::{Row, State};

/// An HTTP/1.1 listener and the connections it has accepted.
pub struct Server<S: Site, T: Channel = ()> {
    config: T::Config,
    listener: TcpListener,
    limits: Limits,
    rows: Vec<Row<S::Upload, S::Body, T>>,
    next: usize,
    quiet: usize,
}

impl<S: Site, T: Channel + Clone> Clone for Server<S, T>
where
    T::Config: Clone,
    S::Upload: Clone,
    S::Body: Clone,
{
    fn clone(&self) -> Self {
        Self {
            config: self.config.clone(),
            listener: self.listener.clone(),
            limits: self.limits,
            rows: self.rows.clone(),
            next: self.next,
            quiet: self.quiet,
        }
    }
}

/// One bounded turn of the server.
#[must_use]
pub enum Turn<'a, S: Site> {
    /// A complete, accepted upload. Supply the site's inputs exactly once.
    Request(Ready<'a, S>),
    /// Work remains or the budget ended before an idle rotation.
    More,
    /// All rows are waiting on the network, a deadline or the site.
    Idle,
}

/// A short borrow of a complete request. Dropping it leaves the request ready.
#[must_use]
pub struct Ready<'a, S: Site> {
    request: crate::Request<'a>,
    trailers: &'a [Field],
    upload: &'a mut Option<S::Upload>,
    slot: &'a mut Option<crate::Reply<S::Body>>,
}
impl<S: Site> Ready<'_, S> {
    /// The target origin of this request.
    #[must_use]
    pub const fn origin(&self) -> Origin<'_> {
        self.request.origin
    }
    /// Source address and port recorded by TCP.
    #[must_use]
    pub const fn peer(&self) -> Endpoint {
        self.request.peer
    }
    /// Commit this upload once. Retries of the response do not revisit the site.
    pub fn answer(self, site: &mut S, visit: Visit<'_>) {
        if let Some(upload) = self.upload.take() {
            *self.slot = Some(site.finish(self.request, upload, self.trailers, visit));
        }
    }
}

impl<S: Site> Server<S> {
    /// Take ownership of a listening socket. Accept at most the configured number of connections.
    #[must_use]
    pub const fn http1(listener: TcpListener, limits: Limits) -> Self {
        Self::new(listener, limits, ())
    }

    /// Serve HTTP/1.1 over TLS. The configuration resolves certificates by
    /// server name. This listener disables early data and offers only HTTP/1.1.
    /// Each request must name the host selected by SNI.
    #[cfg(feature = "rustls")]
    #[must_use]
    pub fn https(
        listener: TcpListener,
        mut config: ServerConfig,
        limits: Limits,
    ) -> Server<S, crate::Https> {
        config.alpn_protocols = alloc::vec![b"http/1.1".to_vec()];
        config.max_early_data_size = 0;
        Server::new(listener, limits, config)
    }
}

impl<S: Site, T: Channel> Server<S, T> {
    const fn new(listener: TcpListener, limits: Limits, config: T::Config) -> Self {
        Self {
            config,
            listener,
            limits,
            rows: Vec::new(),
            next: 0,
            quiet: 0,
        }
    }
    /// Number of active connections, excluding clients still in the backlog.
    #[must_use]
    pub const fn connections(&self) -> usize {
        self.rows.len()
    }

    /// Earliest engine deadline. Also drive after network or site progress.
    #[must_use]
    pub fn wake(&self) -> Option<Time> {
        self.rows
            .iter()
            .filter_map(|r| r.wire.engine.wake())
            .min_by_key(|t| t.0)
    }

    /// Release this listener and abort any remaining connections and uploads.
    pub fn abort(self, net: &mut OwnedNet) {
        for mut row in self.rows {
            row.wire.abort(net);
        }
        let _ = net.close(self.listener);
    }

    /// Alternate the listener and active sockets. Each unit of budget buys
    /// one admission attempt or one connection transition. Drive again when
    /// a paused site becomes ready to consume content.
    ///
    /// # Errors
    /// A failed listener or an invalid local reply or upload contract.
    pub fn drive(
        &mut self,
        now: Time,
        net: &mut OwnedNet,
        site: &S,
        budget: NonZeroUsize,
    ) -> Result<Turn<'_, S>, Error> {
        for _ in 0..budget.get() {
            let at = self.next;
            let changed = if at == 0 {
                let admitted = self.accept(now, net)?;
                self.next = 1;
                admitted
            } else {
                self.next += 1;
                let i = at - 1;
                let result = self.rows[i].step(now, net, site);
                match result {
                    Err(e) => {
                        self.rows.swap_remove(i).wire.abort(net);
                        self.next = i + 1;
                        if self.next > self.rows.len() {
                            self.next = 0;
                        }
                        self.quiet = 0;
                        return Err(e);
                    }
                    Ok(State::Ready) => {
                        if self.next > self.rows.len() {
                            self.next = 0;
                        }
                        self.quiet = 0;
                        return self.rows[i]
                            .ready()
                            .map(Turn::Request)
                            .ok_or(Error::Protocol);
                    }
                    Ok(State::Done) => {
                        self.rows.swap_remove(i);
                        self.next = i + 1;
                        true
                    }
                    Ok(State::Moved) => true,
                    Ok(State::Wait) => false,
                }
            };
            if self.next > self.rows.len() {
                self.next = 0;
            }
            self.quiet = if changed { 0 } else { self.quiet + 1 };
            if self.quiet > self.rows.len() {
                self.quiet = 0;
                return Ok(Turn::Idle);
            }
        }
        Ok(Turn::More)
    }

    fn accept(&mut self, now: Time, net: &mut OwnedNet) -> Result<bool, Error> {
        if self.rows.len() >= self.limits.connections.get() {
            return Ok(false);
        }
        let Some(stream) = net
            .accept(&mut self.listener)
            .map_err(|_| Error::Transport)?
        else {
            return Ok(false);
        };
        let Some(peer) = net.tcp(&stream).status().ok().and_then(|s| s.remote) else {
            let _ = net.abort(stream);
            return Ok(true);
        };
        let Some(row) = Row::new(now, stream.clone(), self.limits, peer, &self.config) else {
            let _ = net.abort(stream);
            return Err(Error::Invalid);
        };
        self.rows.push(row);
        Ok(true)
    }
}
