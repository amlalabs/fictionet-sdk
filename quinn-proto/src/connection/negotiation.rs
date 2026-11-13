//! Version negotiation state of one connection (RFC 9368, RFC 9369)
//!
//! A client starts in its Original Version and lists the versions its first
//! flight converts to. The server may answer in one of them: compatible
//! negotiation. The client learns the negotiated version from the first
//! long header of another offered version, or settles on the original when
//! the server's CRYPTO data arrives in it. A server that cannot parse the
//! first flight sends Version Negotiation; the client then starts again in
//! a version of the server's list, once, and later checks that the server's
//! Version Information shows the choice was genuine.
//!
//! The decisions are plain functions of this state so they can be proved
//! apart from packet processing. The other version's keys are a type
//! parameter, `Keys` in a connection: no decision reads them, so a proof
//! holds a stand-in where *ring*'s keys cannot be made.

use crate::{
    crypto::Keys,
    packet::{LongHeaderType, LongType},
    transport_parameters::TransportParameters,
    version::{compatible, negotiation_was_genuine, VersionInformation, VersionList},
    TransportError,
};

/// How to treat a received long header packet of some version
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Admission {
    /// Process with the connection's keys for its packet space
    Current,
    /// Process an Initial with the retained keys of the other version
    Other,
    /// A client tries the Initial keys of an offered version; the switch
    /// happens only if the packet authenticates
    Try,
    /// Drop: the version is wrong for this packet kind (RFC 9369 section 4.1)
    Drop,
}

/// What a client does with a Version Negotiation packet
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Reaction {
    /// Ignore it (RFC 9368 section 4)
    Ignore,
    /// Start a new first flight in this version (RFC 9368 section 2.1)
    Restart(u32),
    /// No version in common: abandon the attempt
    Fail,
}

/// Initial keys of the version other than the connection's current one
#[derive(fictionet_buf::Fork)]
pub(crate) struct OtherInitial<K = Keys> {
    pub(super) version: u32,
    pub(super) keys: K,
}

/// Version negotiation state of a connection, by its role. A client's,
/// with its transport parameters, is boxed so a server's stays small.
#[derive(fictionet_buf::Fork)]
pub(crate) enum Negotiation<K = Keys> {
    Client(Box<ClientNegotiation<K>>),
    Server(ServerNegotiation<K>),
}

/// A client's version negotiation
#[derive(fictionet_buf::Fork)]
pub(crate) struct ClientNegotiation<K = Keys> {
    /// The version of this first flight
    pub(super) original: u32,
    /// Every version it accepts, most preferred first
    pub(super) preference: VersionList,
    /// The Available Versions it sent, which the server may switch it to
    pub(super) offered: VersionList,
    /// Whether this first flight answers a Version Negotiation packet
    pub(super) reacted: bool,
    /// Its transport parameters, carrying this first flight's Version
    /// Information
    params: TransportParameters,
    pub(super) progress: Progress<K>,
}

/// Whether a client knows the negotiated version
#[derive(fictionet_buf::Fork)]
pub(crate) enum Progress<K = Keys> {
    /// Not yet; it may hold the Initial keys of an offered version that a
    /// server Initial is being tried with
    Unsettled { tried: Option<OtherInitial<K>> },
    /// It does: the server's first long header in another offered version,
    /// or its CRYPTO data in the original one, said which
    Settled,
}

/// A server's version negotiation
#[derive(fictionet_buf::Fork)]
pub(crate) struct ServerNegotiation<K = Keys> {
    /// The version of the client's first flight
    pub(super) original: u32,
    /// The original version's Initial receive keys, once the session chose
    /// another, kept until a Handshake packet arrives in that one
    pub(super) retained: Option<OtherInitial<K>>,
}

impl<K> ClientNegotiation<K> {
    /// A client sending its first flight in `original` with `params`, to
    /// which this adds the matching Version Information
    pub(crate) fn new(
        original: u32,
        preference: VersionList,
        reacted: bool,
        mut params: TransportParameters,
    ) -> Self {
        let offered = preference.compatible_with(original);
        params.version_information = Some(VersionInformation {
            chosen: original,
            available: offered,
            unknown_available: false,
        });
        Self {
            original,
            preference,
            offered,
            reacted,
            params,
            progress: Progress::Unsettled { tried: None },
        }
    }

    /// The first flight's transport parameters
    pub(crate) fn params(&self) -> &TransportParameters {
        &self.params
    }

    /// A new first flight in `version`, answering Version Negotiation
    pub(super) fn restart(&self, version: u32) -> Self {
        Self::new(version, self.preference, true, self.params)
    }

    fn settled(&self) -> bool {
        matches!(self.progress, Progress::Settled)
    }

    /// Whether a server Initial in `version` may be tried with that
    /// version's keys
    fn may_try(&self, version: u32) -> bool {
        !self.settled() && self.offered.contains(version) && compatible(self.original, version)
    }

    /// A client's answer to a Version Negotiation packet listing versions
    /// for which `listed` holds, given the versions its endpoint can decode
    pub(super) fn react(&self, listed: impl Fn(u32) -> bool, supported: &[u32]) -> Reaction {
        if self.reacted || listed(self.original) {
            return Reaction::Ignore;
        }
        match self
            .preference
            .first_offered(|version| listed(version) && supported.contains(&version))
        {
            Some(version) => Reaction::Restart(version),
            None => Reaction::Fail,
        }
    }

    /// A client's check of the server's transport parameters once the
    /// connection runs `negotiated` (RFC 9368 section 4). The decoder has
    /// already compared the server's Chosen Version with `negotiated`.
    /// After Version Negotiation, `original` is the version the client
    /// attempted in answer, which the server may have upgraded.
    pub(super) fn check_server(
        &self,
        params: &TransportParameters,
        negotiated: u32,
    ) -> Result<(), TransportError> {
        match params.version_information {
            None if self.reacted => Err(TransportError::VERSION_NEGOTIATION_ERROR(
                "Version Information missing after Version Negotiation",
            )),
            None => Ok(()),
            Some(info) if !self.offered.contains(info.chosen) => Err(
                TransportError::VERSION_NEGOTIATION_ERROR("server chose a version not offered"),
            ),
            Some(info)
                if self.reacted
                    && !negotiation_was_genuine(
                        &self.preference,
                        &info,
                        self.original,
                        negotiated,
                    ) =>
            {
                Err(TransportError::VERSION_NEGOTIATION_ERROR(
                    "Version Negotiation contradicts the server's versions",
                ))
            }
            Some(_) => Ok(()),
        }
    }
}

impl<K> Negotiation<K> {
    /// A server answering a first flight in `original`. Its TLS session
    /// chooses the version as it reads the ClientHello (RFC 9368 section
    /// 2.3).
    pub(crate) fn server(original: u32) -> Self {
        Self::Server(ServerNegotiation {
            original,
            retained: None,
        })
    }

    /// The versions packet headers may carry right now
    pub(super) fn decodable(&self, current: u32) -> VersionList {
        let mut versions = VersionList::EMPTY;
        versions.push(current);
        match self {
            Self::Server(server) => {
                versions.push(server.original);
            }
            Self::Client(client) if !client.settled() => {
                for &version in client.offered.as_slice() {
                    versions.push(version);
                }
            }
            Self::Client(_) => {}
        }
        versions
    }

    /// How to treat a long header packet of type `ty` in `version` while
    /// the connection runs `current` (RFC 9369 section 4.1)
    pub(super) fn admit(&self, current: u32, ty: LongHeaderType, version: u32) -> Admission {
        use LongHeaderType::{Initial, Retry, Standard};
        use LongType::{Handshake, ZeroRtt};
        match (self, ty) {
            (_, Standard(Handshake)) if version == current => Admission::Current,
            (_, Standard(Handshake)) => Admission::Drop,
            // 0-RTT is only ever sent in the original version.
            (Self::Server(server), Standard(ZeroRtt)) if version == server.original => {
                Admission::Current
            }
            (_, Standard(ZeroRtt)) => Admission::Drop,
            (_, Initial) if version == current => Admission::Current,
            (Self::Server(server), Initial)
                if server.retained.as_ref().map(|other| other.version) == Some(version) =>
            {
                Admission::Other
            }
            (Self::Server(_), Initial) => Admission::Drop,
            (Self::Client(client), Initial) if client.may_try(version) => Admission::Try,
            (Self::Client(_), Initial) => Admission::Drop,
            // A Retry uses the original version, before anything settled.
            (Self::Client(client), Retry) if version == client.original && !client.settled() => {
                Admission::Current
            }
            (Self::Client(_), Retry) => Admission::Drop,
            // Clients never send Retry; processing reports the violation.
            (Self::Server(_), Retry) => Admission::Current,
        }
    }

    /// The other version's Initial keys, held while it is being negotiated
    fn other(&self) -> Option<&OtherInitial<K>> {
        match self {
            Self::Server(server) => server.retained.as_ref(),
            Self::Client(client) => match &client.progress {
                Progress::Unsettled { tried } => tried.as_ref(),
                Progress::Settled => None,
            },
        }
    }

    /// The keys a packet admitted as `admission` is read with, when they are
    /// not the connection's own
    pub(super) fn keys_for(&self, admission: Admission) -> Option<&K> {
        match admission {
            Admission::Other | Admission::Try => self.other().map(|other| &other.keys),
            Admission::Current | Admission::Drop => None,
        }
    }

    /// Whether the other version's keys held now are `version`'s
    pub(super) fn holds(&self, version: u32) -> bool {
        self.other().is_some_and(|other| other.version == version)
    }

    /// Free the other version's keys
    pub(super) fn drop_other(&mut self) {
        match self {
            Self::Server(server) => server.retained = None,
            Self::Client(client) => {
                if let Progress::Unsettled { tried } = &mut client.progress {
                    *tried = None;
                }
            }
        }
    }

    /// Client: hold `keys` to try a server Initial with
    pub(super) fn try_keys(&mut self, keys: OtherInitial<K>) {
        if let Self::Client(client) = self {
            if let Progress::Unsettled { tried } = &mut client.progress {
                *tried = Some(keys);
            }
        }
    }

    /// Server: keep the original version's keys once its session chose
    /// another
    pub(super) fn retain(&mut self, keys: OtherInitial<K>) {
        if let Self::Server(server) = self {
            server.retained = Some(keys);
        }
    }

    /// Client: a server Initial authenticated under the tried keys, which
    /// settle the version and are returned
    pub(super) fn adopt(&mut self) -> Option<OtherInitial<K>> {
        let Self::Client(client) = self else {
            return None;
        };
        match std::mem::replace(&mut client.progress, Progress::Settled) {
            Progress::Unsettled { tried } => tried,
            Progress::Settled => None,
        }
    }

    /// Client: CRYPTO data arrived in the current version, which settles it
    /// (RFC 9369 section 4.1); tried keys go
    pub(super) fn settle(&mut self) {
        if let Self::Client(client) = self {
            client.progress = Progress::Settled;
        }
    }

    /// The version of the client's first flight, which 0-RTT packets use
    pub(super) fn original(&self) -> u32 {
        match self {
            Self::Client(client) => client.original,
            Self::Server(server) => server.original,
        }
    }

    /// The client's state; `None` on a server
    pub(super) fn client(&self) -> Option<&ClientNegotiation<K>> {
        match self {
            Self::Client(client) => Some(client),
            Self::Server(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::packet::{LongHeaderType::*, LongType::*};
    use crate::version::{QUIC_V1, QUIC_V2};

    const DRAFT: u32 = 0xff00_001d;

    fn both() -> VersionList {
        VersionList::new(&[QUIC_V2, QUIC_V1]).unwrap()
    }

    fn client(original: u32, preference: VersionList, reacted: bool) -> ClientNegotiation {
        ClientNegotiation::new(
            original,
            preference,
            reacted,
            TransportParameters::default(),
        )
    }

    #[test]
    fn a_client_offers_only_versions_its_first_flight_converts_to() {
        let preference = VersionList::new(&[QUIC_V2, DRAFT, QUIC_V1]).unwrap();
        let offered = |c: ClientNegotiation| c.params().version_information.unwrap().available;
        assert_eq!(
            offered(client(QUIC_V1, preference, false)).as_slice(),
            &[QUIC_V2, QUIC_V1]
        );
        assert_eq!(
            offered(client(DRAFT, preference, false)).as_slice(),
            &[DRAFT]
        );
    }

    #[test]
    fn a_client_tries_offered_initials_until_it_settles() {
        let mut negotiation = Negotiation::Client(Box::new(client(QUIC_V1, both(), false)));
        let admit = |n: &Negotiation, ty, version| n.admit(QUIC_V1, ty, version);
        assert_eq!(admit(&negotiation, Initial, QUIC_V1), Admission::Current);
        assert_eq!(admit(&negotiation, Initial, QUIC_V2), Admission::Try);
        assert_eq!(admit(&negotiation, Initial, DRAFT), Admission::Drop);
        assert_eq!(
            admit(&negotiation, Standard(Handshake), QUIC_V2),
            Admission::Drop
        );
        assert_eq!(admit(&negotiation, Retry, QUIC_V1), Admission::Current);
        assert_eq!(admit(&negotiation, Retry, QUIC_V2), Admission::Drop);
        negotiation.settle();
        assert_eq!(admit(&negotiation, Initial, QUIC_V2), Admission::Drop);
        assert_eq!(admit(&negotiation, Retry, QUIC_V1), Admission::Drop);
        assert_eq!(negotiation.decodable(QUIC_V1).as_slice(), &[QUIC_V1]);
    }

    #[test]
    fn a_client_offering_only_its_version_never_switches() {
        let negotiation = Negotiation::Client(Box::new(client(
            QUIC_V1,
            VersionList::new(&[QUIC_V1]).unwrap(),
            false,
        )));
        assert_eq!(
            negotiation.admit(QUIC_V1, Initial, QUIC_V2),
            Admission::Drop
        );
    }

    #[test]
    fn a_server_keeps_original_initials_and_zero_rtt_and_negotiated_handshakes() {
        let server: Negotiation = Negotiation::server(QUIC_V1);
        let admit = |ty, version| server.admit(QUIC_V2, ty, version);
        assert_eq!(admit(Initial, QUIC_V2), Admission::Current);
        // Without retained keys an original Initial cannot be read.
        assert_eq!(admit(Initial, QUIC_V1), Admission::Drop);
        assert_eq!(admit(Standard(ZeroRtt), QUIC_V1), Admission::Current);
        assert_eq!(admit(Standard(ZeroRtt), QUIC_V2), Admission::Drop);
        assert_eq!(admit(Standard(Handshake), QUIC_V2), Admission::Current);
        assert_eq!(admit(Standard(Handshake), QUIC_V1), Admission::Drop);
    }

    #[test]
    fn version_negotiation_restarts_once_in_the_preferred_listed_version() {
        let first = client(QUIC_V1, both(), false);
        let supported = [QUIC_V1, QUIC_V2];
        let lists = |versions: &'static [u32]| move |v: u32| versions.contains(&v);
        assert_eq!(
            first.react(lists(&[QUIC_V2, DRAFT]), &supported),
            Reaction::Restart(QUIC_V2)
        );
        assert_eq!(
            first.react(lists(&[QUIC_V1, QUIC_V2]), &supported),
            Reaction::Ignore
        );
        assert_eq!(first.react(lists(&[DRAFT]), &supported), Reaction::Fail);
        assert_eq!(first.react(lists(&[QUIC_V2]), &[QUIC_V1]), Reaction::Fail);
        let again = first.restart(QUIC_V2);
        assert_eq!(again.react(lists(&[QUIC_V1]), &supported), Reaction::Ignore);
    }

    #[test]
    fn after_version_negotiation_the_server_must_confirm_the_choice() {
        let info = |chosen, available: &[u32]| {
            let mut params = TransportParameters::default();
            params.version_information = Some(VersionInformation {
                chosen,
                available: VersionList::new(available).unwrap(),
                unknown_available: false,
            });
            params
        };
        // The client preferred version 2 but a forged packet sent it to 1.
        let reacted = client(QUIC_V1, both(), true);
        assert!(reacted
            .check_server(&info(QUIC_V1, &[QUIC_V1, QUIC_V2]), QUIC_V1)
            .is_err());
        assert!(reacted
            .check_server(&info(QUIC_V1, &[QUIC_V1]), QUIC_V1)
            .is_ok());
        assert!(reacted
            .check_server(&TransportParameters::default(), QUIC_V1)
            .is_err());
        let plain = client(QUIC_V1, both(), false);
        assert!(plain
            .check_server(&TransportParameters::default(), QUIC_V1)
            .is_ok());
        assert!(plain
            .check_server(&info(QUIC_V1, &[QUIC_V1, QUIC_V2]), QUIC_V1)
            .is_ok());
        let only = client(QUIC_V1, VersionList::new(&[QUIC_V1]).unwrap(), false);
        assert!(only
            .check_server(&info(QUIC_V2, &[QUIC_V2]), QUIC_V2)
            .is_err());
    }
}

#[cfg(kani)]
#[path = "../../../verification/quic/kani/version_negotiation.rs"]
mod version_negotiation;

#[cfg(kani)]
#[path = "../../../verification/quic/kani/negotiation_storage.rs"]
mod negotiation_storage_proofs;
