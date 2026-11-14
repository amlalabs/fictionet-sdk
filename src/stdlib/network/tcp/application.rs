use std::convert::Infallible;
use std::sync::Arc;

use fictionet::RunBoxed;
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Env, Layer, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::network::transport::{TcpOpening, TcpOrigin};
use fictionet_buf::Audit;

use super::{ConnectionRecord, GoneWatch};

type Make = dyn Fn(TcpOpening, GoneWatch, &Budget) -> Option<RunBoxed> + Send + Sync;
type SelectBudget = dyn Fn(&TcpOpening, &GoneWatch) -> Budget + Send + Sync;

pub(crate) struct Application {
    pub(crate) make: Arc<Make>,
    pub(crate) budget: Arc<SelectBudget>,
    pub(crate) region: fictionet::JobRegion,
}

type Report = <RunBoxed as Layer>::Report;
type Error = <RunBoxed as Layer>::Error;

/// Installs the application's stack only after the final handshake is known.
#[derive(Audit)]
pub(super) struct Deferred {
    #[audit(skip)]
    opening: Option<(
        std::net::SocketAddr,
        std::net::SocketAddr,
        Arc<Application>,
        ConnectionRecord,
    )>,
    #[audit(skip)]
    region: fictionet::JobRegion,
    inner: Option<RunBoxed>,
    #[audit(skip)]
    budget: Option<Budget>,
    refused: bool,
    reset_sent: bool,
}

impl Deferred {
    pub(super) fn new(
        local: std::net::SocketAddr,
        remote: std::net::SocketAddr,
        application: Arc<Application>,
        record: ConnectionRecord,
    ) -> Self {
        Self {
            region: application.region.clone(),
            opening: Some((local, remote, application, record)),
            inner: None,
            budget: None,
            refused: false,
            reset_sent: false,
        }
    }

    fn call<T>(
        &mut self,
        env: &mut Env<'_, Report>,
        body: impl FnOnce(&mut RunBoxed, &mut Env<'_, Report>) -> T,
    ) -> Option<T> {
        let inner = self.inner.as_mut()?;
        let budget = self.budget.as_ref().unwrap();
        Some(env.scoped_in(
            budget,
            inner,
            |report| report,
            fictionet::stdlib::layer::Same,
            body,
        ))
    }
}

impl Layer for Deferred {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Report;
    type Timer = ();
    type Work = fictionet::run::RegionWork<<RunBoxed as Layer>::Work>;
    type Done = ();
    type Error = Error;

    fn depth(&self) -> usize {
        1 + self.inner.as_ref().map_or(0, Layer::depth)
    }
    fn is_terminal(&self) -> bool {
        self.refused || self.inner.as_ref().is_some_and(Layer::is_terminal)
    }
    fn on_event(
        &mut self,
        env: &mut Env<'_, Report>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Error> {
        if self.inner.is_none() {
            return Ok(Admit::Blocked(event));
        }
        self.call(env, |inner, env| inner.on_event(env, event))
            .unwrap()
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, Report>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Error> {
        match command {}
    }
    fn on_timer(&mut self, env: &mut Env<'_, Report>, (): ()) -> Result<(), Error> {
        self.call(env, |inner, env| inner.on_timer(env, ()))
            .unwrap_or(Ok(()))
    }
    fn on_done(&mut self, env: &mut Env<'_, Report>, (): ()) -> Result<(), Error> {
        self.call(env, |inner, env| inner.on_done(env, ()))
            .unwrap_or(Ok(()))
    }
    fn advance(&mut self, env: &mut Env<'_, Report>) -> Result<bool, Error> {
        if let Some((_, _, _, record)) = &self.opening {
            let Some(handshake) = record.handshake() else {
                return Ok(false);
            };
            let (local, remote, application, record) = self.opening.take().unwrap();
            let opening = TcpOpening {
                local,
                remote,
                origin: TcpOrigin::Accepted(handshake),
            };
            let watch = GoneWatch { record };
            let budget = (application.budget)(&opening, &watch);
            self.inner = (application.make)(opening, watch, &budget);
            self.budget = Some(budget);
            self.refused = self.inner.is_none();
            return Ok(true);
        }
        self.call(env, |inner, env| inner.advance(env))
            .unwrap_or(Ok(false))
    }
    fn take_command(&mut self, env: &mut Env<'_, Report>) -> Option<StreamCommand> {
        if self.refused && !self.reset_sent {
            self.reset_sent = true;
            return Some(StreamCommand::Reset);
        }
        self.call(env, |inner, env| inner.take_command(env))
            .flatten()
    }
    fn take_event(&mut self, _: &mut Env<'_, Report>) -> Option<Infallible> {
        None
    }
    fn take_work(&mut self, env: &mut Env<'_, Report>) -> Option<Self::Work> {
        self.inner
            .as_mut()?
            .take_work(env)
            .map(|work| fictionet::run::RegionWork::new(self.region.clone(), work))
    }
}
