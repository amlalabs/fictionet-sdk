use alloc::vec::Vec;

use super::ResolvesClientCert;
use crate::budget::crypto::{CryptoBox, CryptoRoom, PaidValue};
use crate::budget::keep::PeerChain;
use crate::log::{debug, trace};
use crate::msgs::enums::ExtensionType;
use crate::msgs::handshake::{ClientExtensions, DistinguishedName, ProtocolName, ServerExtensions};
use crate::sync::Arc;
use crate::{compress, sign, Error, SignatureScheme};

#[derive(Debug)]
/// The server's chain and stapled OCSP response, each copied once out of
/// the message that brought it and paid from that message's keep room.
#[derive(fictionet_buf::Fork)]
pub(super) struct ServerCertDetails {
    pub(super) cert_chain: PeerChain,
    pub(super) ocsp_response: PaidValue<Vec<u8>>,
}

impl ServerCertDetails {
    pub(super) fn new(cert_chain: PeerChain, ocsp_response: PaidValue<Vec<u8>>) -> Self {
        Self {
            cert_chain,
            ocsp_response,
        }
    }

    /// A TLS 1.2 server's chain, whose OCSP response comes in a message of
    /// its own.
    #[cfg(feature = "tls12")]
    pub(super) fn without_ocsp(cert_chain: PeerChain) -> Self {
        Self::new(cert_chain, PaidValue::from_parsed(Vec::new(), None))
    }
}

/// Presence of the known extensions in an emitted hello. The table is
/// the existing encoder's table; the state owns only inline flags.
#[derive(Clone, Copy, Debug)]
pub(super) struct ExtensionSet([bool; ClientExtensions::ALL_EXTENSIONS.len()]);

crate::fork::fork_by_copy!(ExtensionSet);

impl ExtensionSet {
    pub(super) fn empty() -> Self {
        Self([false; ClientExtensions::ALL_EXTENSIONS.len()])
    }

    pub(super) fn from_extensions(extensions: &ClientExtensions<'_>) -> Self {
        Self(core::array::from_fn(|index| {
            extensions.contains_any(&[ClientExtensions::ALL_EXTENSIONS[index]])
        }))
    }

    fn contains(&self, extension: &ExtensionType) -> bool {
        ClientExtensions::ALL_EXTENSIONS
            .iter()
            .position(|known| known == extension)
            .is_some_and(|index| self.0[index])
    }
}

#[derive(fictionet_buf::Fork)]
pub(super) struct ClientHelloDetails {
    pub(super) alpn_protocols: Vec<ProtocolName>,
    _alpn_paid: crate::budget::Paid,
    pub(super) sent_extensions: ExtensionSet,
    pub(super) extension_order_seed: u16,
    pub(super) offered_cert_compression: bool,
}

impl ClientHelloDetails {
    pub(super) fn new(
        alpn_protocols: Vec<ProtocolName>,
        alpn_paid: crate::budget::Paid,
        extension_order_seed: u16,
    ) -> Self {
        Self {
            alpn_protocols,
            _alpn_paid: alpn_paid,
            sent_extensions: ExtensionSet::empty(),
            extension_order_seed,
            offered_cert_compression: false,
        }
    }

    pub(super) fn server_sent_unsolicited_extensions(
        &self,
        received_exts: &ServerExtensions<'_>,
        allowed_unsolicited: &[ExtensionType],
    ) -> bool {
        let extensions = ServerExtensions::ALL_EXTENSIONS
            .iter()
            .copied()
            .filter(|extension| received_exts.contains_any(&[*extension]))
            .chain(
                received_exts
                    .unknown_extensions
                    .iter()
                    .copied()
                    .map(ExtensionType::from),
            );
        for ext_type in extensions {
            if !self.sent_extensions.contains(&ext_type) && !allowed_unsolicited.contains(&ext_type)
            {
                trace!("Unsolicited extension {ext_type:?}");
                return true;
            }
        }

        false
    }
}

#[derive(fictionet_buf::Fork)]
pub(super) enum ClientAuthDetails {
    /// Send an empty `Certificate` and no `CertificateVerify`.
    Empty { auth_context_tls13: Option<Vec<u8>> },
    /// Send a non-empty `Certificate` and a `CertificateVerify`.
    Verify {
        #[fork(share)]
        certkey: Arc<sign::CertifiedKey>,
        signer: CryptoBox<dyn sign::Signer>,
        signing_room: usize,
        auth_context_tls13: Option<Vec<u8>>,
        compressor: Option<&'static dyn compress::CertCompressor>,
    },
}

impl ClientAuthDetails {
    pub(super) fn signing_size(&self) -> usize {
        match self {
            Self::Empty { .. } => 0,
            Self::Verify { signing_room, .. } => *signing_room,
        }
    }

    pub(super) fn resolve(
        resolver: &dyn ResolvesClientCert,
        canames: Option<&[DistinguishedName]>,
        sigschemes: &[SignatureScheme],
        auth_context_tls13: Option<Vec<u8>>,
        compressor: Option<&'static dyn compress::CertCompressor>,
        room: &mut CryptoRoom,
        signing_room: usize,
    ) -> Result<Self, Error> {
        if let Some(certkey) = resolver.resolve(canames.unwrap_or_default(), sigschemes) {
            let selected_size = certkey.key.signing_size()?;
            if selected_size > signing_room {
                return Err(Error::InvalidCryptoBudget);
            }
            if let Some(signer) = certkey.key.choose_scheme(sigschemes, room)? {
                let signing_room = selected_size
                    .checked_sub(size_of_val(&*signer))
                    .ok_or(Error::InvalidCryptoBudget)?;
                debug!("Attempting client auth");
                return Ok(Self::Verify {
                    certkey,
                    signer,
                    signing_room,
                    auth_context_tls13,
                    compressor,
                });
            }
        }

        debug!("Client auth requested but no cert/sigscheme available");
        Ok(Self::Empty { auth_context_tls13 })
    }
}
/// A client name retained inside its already admitted protocol state.
#[derive(Clone, Copy, Debug)]
pub(super) struct ClientName {
    dns_bytes: [u8; 253],
    kind: NameKind,
}

crate::fork::fork_by_copy!(ClientName);

#[derive(Clone, Copy, Debug)]
enum NameKind {
    Dns(u8),
    Ip(pki_types::IpAddr),
}

impl ClientName {
    pub(super) fn new(name: &pki_types::ServerName<'_>) -> Result<Self, Error> {
        match name {
            pki_types::ServerName::DnsName(name) => Ok(Self::dns(ClientDnsName::new(name))),
            pki_types::ServerName::IpAddress(ip) => Ok(Self {
                dns_bytes: [0; 253],
                kind: NameKind::Ip(*ip),
            }),
            _ => Err(Error::UnsupportedNameType),
        }
    }

    pub(super) fn dns(name: ClientDnsName) -> Self {
        Self {
            dns_bytes: name.bytes,
            kind: NameKind::Dns(name.len),
        }
    }

    pub(super) fn borrow(&self) -> pki_types::ServerName<'_> {
        match self.kind {
            NameKind::Dns(len) => {
                let name = core::str::from_utf8(&self.dns_bytes[..usize::from(len)])
                    .expect("a validated DNS name is ASCII");
                pki_types::ServerName::DnsName(
                    pki_types::DnsName::try_from(name).expect("the retained DNS name is valid"),
                )
            }
            NameKind::Ip(ip) => pki_types::ServerName::IpAddress(ip),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ClientDnsName {
    bytes: [u8; 253],
    len: u8,
}

crate::fork::fork_by_copy!(ClientDnsName);

impl ClientDnsName {
    pub(super) fn new(name: &pki_types::DnsName<'_>) -> Self {
        let name: &str = name.as_ref();
        let mut bytes = [0; 253];
        bytes[..name.len()].copy_from_slice(name.as_bytes());
        Self {
            bytes,
            len: name.len() as u8,
        }
    }

    pub(super) fn borrow(&self) -> pki_types::DnsName<'_> {
        let name = core::str::from_utf8(&self.bytes[..usize::from(self.len)])
            .expect("a validated DNS name is ASCII");
        pki_types::DnsName::try_from(name).expect("the retained DNS name is valid")
    }
}

#[cfg(kani)]
#[path = "../../../verification/tls/kani/client_name.rs"]
mod name_proofs;

#[cfg(all(test, feature = "std"))]
mod name_costs {
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};

    #[test]
    fn client_names_keep_case_and_ip_views_without_heap_storage() {
        let mut maximum = [b'A'; 253];
        maximum[63] = b'.';
        maximum[127] = b'.';
        maximum[191] = b'.';
        let maximum = core::str::from_utf8(&maximum).unwrap();
        let mut costs = Costs::new("inline client names");
        for text in ["MiXeD.Example", maximum, "127.0.0.1", "2001:db8::1"] {
            let original = pki_types::ServerName::try_from(text).unwrap();
            costs.step(
                text.len(),
                0,
                Linear {
                    num: 0,
                    den: 1,
                    fixed: 0,
                },
                || {
                    let retained = ClientName::new(&original).unwrap();
                    assert_eq!(retained.borrow(), original);
                    if let pki_types::ServerName::DnsName(view) = retained.borrow() {
                        assert_eq!(view.as_ref(), text);
                    }
                    Charged::new((), 0)
                },
            );
        }
        assert_eq!(costs.live(), 0);
        costs.print();
    }
}
