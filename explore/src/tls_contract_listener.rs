//! Listener selection through host installation, TCP and the public TLS factory.

use crate::{Model, StateKey};
use fictionet::stdlib::layer::{
    Admit, ByteStream, Env, Layer, LayerWork, StreamCommand, StreamEvent,
};
use fictionet::stdlib::network::ConnectionExt;
use fictionet::stdlib::services::{ca::Ca, tls};
use fictionet::stdlib::world::net::{
    Application, Arrival, Host, Net, Opening, Pools, Port, PortStack, Sni,
};
use fictionet::world::{self, Step};
use fictionet::{AsyncState, Cx, RunPickStep, RunProc, Seed};
use fictionet_buf::Audit;
use std::convert::Infallible;
use std::future::Future;
use std::net::Ipv4Addr;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::Poll;

/// Names distinguish exact routes, a fallback and a missing route.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Name {
    Named,
    Other,
    Absent,
}
impl Name {
    fn text(self) -> &'static str {
        match self {
            Self::Named => "named.example",
            Self::Other => "other.example",
            Self::Absent => "absent.example",
        }
    }
}

/// Each listener has two sites; only the first listener has a fallback.
fn route(listener: usize, name: Name) -> Option<usize> {
    match (listener, name) {
        (_, Name::Named) => Some(0),
        (0, _) | (_, Name::Other) => Some(1),
        _ => None,
    }
}

/// One fully executed connection with independent requested and negotiated names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Case {
    pub reversed: u8,
    pub listener: usize,
    pub requested: Name,
    pub negotiated: Name,
    pub protocols: bool,
}

/// Deliberately wrong public TLS components.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adapter {
    Correct,
    WrongCertificate,
    WrongProtocols,
    RequestedApplication,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Seen {
    factories: Vec<(usize, usize)>,
    selected: Option<(usize, Vec<Vec<u8>>)>,
    applications: Vec<Built>,
    preserved: bool,
    completed: bool,
    established: bool,
    early_application: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Built {
    listener: usize,
    site: usize,
    name: Option<String>,
    protocol: Option<Vec<u8>>,
}

#[derive(Audit)]
struct Selecting {
    #[audit(skip)]
    selection: Option<tls::Pick<Option<tls::Selected>, RunPickStep<Option<tls::Selected>>>>,
    #[audit(skip)]
    certificates: Vec<Arc<tls::CertifiedKey>>,
    #[audit(skip)]
    seen: Arc<Mutex<Seen>>,
    #[audit(skip)]
    adapter: Adapter,
}

impl Step<AsyncState, RunProc> for Selecting {
    type Output = Option<tls::Selected>;
    fn step(&mut self, env: &mut world::Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
        let mut selected = match self.selection.take() {
            Some(tls::Pick::Now(selected)) => selected,
            Some(tls::Pick::Step(mut later)) => match later.step(env) {
                Poll::Ready(selected) => selected,
                Poll::Pending => {
                    self.selection = Some(tls::Pick::Step(later));
                    return Poll::Pending;
                }
            },
            None => panic!("a selection is not stepped after its answer"),
        };
        if let Some(selected) = &mut selected {
            if self.adapter == Adapter::WrongCertificate {
                let index = self
                    .certificates
                    .iter()
                    .position(|c| Arc::ptr_eq(c, &selected.certificate))
                    .unwrap();
                selected.certificate = self.certificates[(index + 2) % 4].clone();
            }
            if self.adapter == Adapter::WrongProtocols {
                selected.alpn = vec![b"wrong".to_vec()];
            }
            let index = self
                .certificates
                .iter()
                .position(|c| Arc::ptr_eq(c, &selected.certificate))
                .unwrap();
            self.seen.lock().unwrap().selected = Some((index, selected.alpn.clone()));
        }
        Poll::Ready(selected)
    }
    fn cancel(self, env: &mut world::Env<'_, AsyncState, RunProc>) {
        if let Some(tls::Pick::Step(later)) = self.selection {
            later.cancel(env);
        }
    }
}

impl LayerWork<AsyncState, RunProc> for Selecting {}

#[derive(Audit)]
struct Transport {
    work: Option<Selecting>,
    #[audit(skip)]
    name: Name,
    selected: bool,
    failed: bool,
    reset: bool,
    protocol: Option<Vec<u8>>,
    #[audit(skip)]
    seen: Arc<Mutex<Seen>>,
}
impl tls::Negotiation for Transport {
    fn handshake(&self) -> tls::Handshake<'_> {
        if self.failed {
            tls::Handshake::Failed
        } else if self.selected {
            tls::Handshake::Established {
                server_name: Some(self.name.text()),
                alpn: self.protocol.as_deref(),
            }
        } else {
            tls::Handshake::Pending
        }
    }
}
impl Layer for Transport {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = ();
    type Timer = Infallible;
    type Work = Selecting;
    type Done = Option<tls::Selected>;
    type Error = Infallible;
    fn on_event(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        _: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, Infallible> {
        Ok(Admit::Blocked(command))
    }
    fn on_done(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        selected: Self::Done,
    ) -> Result<(), Infallible> {
        self.failed = selected.is_none();
        self.selected = selected.is_some();
        self.seen.lock().unwrap().established = self.selected;
        self.protocol = selected.and_then(|s| s.alpn.into_iter().next());
        Ok(())
    }
    fn take_command(&mut self, _: &mut Env<'_, (), Infallible>) -> Option<StreamCommand> {
        if self.failed && !self.reset {
            self.reset = true;
            Some(StreamCommand::Reset)
        } else {
            None
        }
    }
    fn take_event(&mut self) -> Option<StreamEvent> {
        None
    }
    fn take_work(&mut self) -> Option<Selecting> {
        self.work.take()
    }
}

struct Site {
    listener: usize,
    site: usize,
    seen: Arc<Mutex<Seen>>,
}
impl Application for Site {
    fn serve_connection(&self, _: Cx, _: Arrival) -> Pin<Box<dyn Future<Output = ()> + Send>> {
        Box::pin(async {})
    }
    fn stack(&self, _: &Cx, opening: &Opening) -> PortStack {
        let mut seen = self.seen.lock().unwrap();
        seen.early_application |= !seen.established;
        seen.applications.push(Built {
            listener: self.listener,
            site: self.site,
            name: opening.info.sni.as_deref().map(str::to_owned),
            protocol: opening.info.alpn.as_deref().map(<[u8]>::to_vec),
        });
        PortStack::Refused
    }
}

/// Selection and application routing observations from a real world episode.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct State {
    case: Option<Case>,
    seen: Seen,
}
impl StateKey for State {
    type Key = Self;
    type Clock = u8;
    fn key(&self) -> Self {
        self.clone()
    }
    fn clock(&self) -> u8 {
        0
    }
}

/// One part of the listener's isolation contract failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    FactoryIsolation,
    FirstFactory,
    CertificateIsolation,
    ProtocolIsolation,
    CertificateUnchanged,
    NegotiatedApplication,
    ApplicationOnce,
    ApplicationAfterNegotiation,
    Progress,
}

/// All local installation orders, names and empty or nonempty protocol lists.
pub struct Contract {
    pub adapter: Adapter,
}

fn episode(case: Case, adapter: Adapter) -> Seen {
    let seen = Arc::new(Mutex::new(Seen::default()));
    let result = seen.clone();
    fictionet::block_on(fictionet::lab(Seed::from_u64(83), move |cx| async move {
        use fictionet::stdlib::protocols::x509;
        let ca = Ca::new(&cx, "Listener CA")?;
        let certificates: Vec<_> = (0..4)
            .map(|_| {
                ca.issue(
                    &cx,
                    &["named.example"],
                    x509::Validity {
                        not_before: x509::Time::from_unix(1_700_000_000).unwrap(),
                        not_after: x509::Time::from_unix(2_000_000_000).unwrap(),
                    },
                )
                .unwrap()
                .certified_key()
            })
            .collect();
        let original: Vec<_> = certificates
            .iter()
            .map(|c| (c.chain.clone(), c.key.secret_der().to_vec()))
            .collect();
        let mut host = Host::new("listeners")
            .ipv4_only()
            .at(Ipv4Addr::new(192, 0, 2, 10));
        for listener in 0..2 {
            for ordinal in 0..2 {
                let site = ordinal ^ usize::from((case.reversed >> listener) & 1);
                let certificate = certificates[listener * 2 + site].clone();
                let factory_certificates = certificates.clone();
                let factory_seen = seen.clone();
                let mut port = Port::new(Site {
                    listener,
                    site,
                    seen: seen.clone(),
                });
                if case.protocols {
                    port.alpn = vec![vec![listener as u8, site as u8]];
                }
                port.tls_factory = tls::Factory::new(move |opening| {
                    factory_seen
                        .lock()
                        .unwrap()
                        .factories
                        .push((listener, site));
                    let select = opening.select;
                    let work = Selecting {
                        selection: Some(select(Some(case.requested.text()))),
                        certificates: factory_certificates.clone(),
                        seen: factory_seen.clone(),
                        adapter,
                    };
                    Transport {
                        work: Some(work),
                        name: if adapter == Adapter::RequestedApplication {
                            case.requested
                        } else {
                            case.negotiated
                        },
                        selected: false,
                        failed: false,
                        reset: false,
                        protocol: None,
                        seen: factory_seen.clone(),
                    }
                });
                let name = if site == 0 {
                    Sni::from("named.example")
                } else if listener == 0 {
                    Sni::Any
                } else {
                    Sni::from("other.example")
                };
                host = host.tls_accept(
                    8443 + listener as u16,
                    name,
                    move |_| certificate.clone(),
                    port,
                );
            }
        }
        let (attacher, attachments) = fictionet::attachments();
        Net::new(Pools::NONE)
            .ipv4_only()
            .host("listeners", |_| host)
            .start(&cx, attachments)?;
        let (tcp, _, _, _) =
            fictionet::stdlib::network::ip::split_protocols(&cx, attacher.attach("client")?);
        let client =
            fictionet::stdlib::network::tcp::endpoint(&cx, tcp, Ipv4Addr::new(10, 0, 0, 2).into());
        let mut conn = client
            .connect(
                &cx,
                (Ipv4Addr::new(192, 0, 2, 10), 8443 + case.listener as u16).into(),
            )
            .await?;
        let _ = cx.until_cancelled(conn.read(&mut [0; 1])).await;
        let mut seen = seen.lock().unwrap();
        seen.completed = true;
        seen.preserved = certificates
            .iter()
            .zip(original)
            .all(|(c, (chain, key))| c.chain == chain && c.key.secret_der() == key);
        drop(seen);
        cx.cancel();
        Ok(())
    }))
    .unwrap_or_else(|error| panic!("{error}: {:?}", result.lock().unwrap()));
    result.lock().unwrap().clone()
}

impl Model for Contract {
    type State = State;
    type Choice = Case;
    type Violation = Violation;
    fn start(&self) -> State {
        State::default()
    }
    fn choices(&self, state: &State, out: &mut Vec<Case>) {
        if state.case.is_some() {
            return;
        }
        for reversed in 0..4 {
            for listener in 0..2 {
                for requested in [Name::Named, Name::Other, Name::Absent] {
                    for negotiated in [Name::Named, Name::Other, Name::Absent] {
                        for protocols in [false, true] {
                            out.push(Case {
                                reversed,
                                listener,
                                requested,
                                negotiated,
                                protocols,
                            });
                        }
                    }
                }
            }
        }
    }
    fn apply(&self, state: &mut State, case: Case) {
        state.seen = episode(case, self.adapter);
        state.case = Some(case);
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        let Some(case) = state.case else {
            return Ok(());
        };
        let seen = &state.seen;
        if !seen.completed {
            return Err(Violation::Progress);
        }
        if seen.early_application {
            return Err(Violation::ApplicationAfterNegotiation);
        }
        if seen.factories.len() != 1 || seen.factories[0].0 != case.listener {
            return Err(Violation::FactoryIsolation);
        }
        if seen.factories[0].1 != usize::from((case.reversed >> case.listener) & 1) {
            return Err(Violation::FirstFactory);
        }
        let selected = route(case.listener, case.requested);
        if seen.selected.as_ref().map(|s| s.0) != selected.map(|site| case.listener * 2 + site) {
            return Err(Violation::CertificateIsolation);
        }
        let protocol = selected
            .filter(|_| case.protocols)
            .map(|site| vec![case.listener as u8, site as u8]);
        if let Some((_, actual)) = &seen.selected
            && *actual != protocol.clone().into_iter().collect::<Vec<_>>()
        {
            return Err(Violation::ProtocolIsolation);
        }
        if !seen.preserved {
            return Err(Violation::CertificateUnchanged);
        }
        let expected: Vec<_> = selected
            .and_then(|_| route(case.listener, case.negotiated))
            .map(|site| Built {
                listener: case.listener,
                site,
                name: Some(case.negotiated.text().to_owned()),
                protocol,
            })
            .into_iter()
            .collect();
        if seen.applications.len() > 1 {
            return Err(Violation::ApplicationOnce);
        }
        if seen.applications != expected {
            return Err(Violation::NegotiatedApplication);
        }
        Ok(())
    }
    fn settled(&self, state: &State) -> bool {
        state.case.is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};
    #[test]
    fn listeners_keep_their_first_factory_and_per_name_material() {
        let report = explore(
            &Contract {
                adapter: Adapter::Correct,
            },
            Bounds {
                states: 200,
                depth: 2,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }
    #[test]
    fn wrong_selection_components_break_isolation() {
        for (adapter, expected) in [
            (Adapter::WrongCertificate, Violation::CertificateIsolation),
            (Adapter::WrongProtocols, Violation::ProtocolIsolation),
            (
                Adapter::RequestedApplication,
                Violation::NegotiatedApplication,
            ),
        ] {
            let report = explore(
                &Contract { adapter },
                Bounds {
                    states: 200,
                    depth: 2,
                },
            );
            assert!(
                matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                "{report}"
            );
        }
    }
}
