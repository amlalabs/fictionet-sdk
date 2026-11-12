//! Protocol states share one retained allocation; transitions move values.

#[cfg(feature = "tls12")]
use super::tls12;
use super::{hs, tls13};

crate::conn::state::protocol_states! {
    crate::client::ClientConnectionData;
    HelloServerHello(hs::ExpectServerHello),
    HelloServerHelloOrHelloRetryRequest(hs::ExpectServerHelloOrHelloRetryRequest),
    #[cfg(feature = "tls12")]
    Tls12Certificate(tls12::ExpectCertificate),
    #[cfg(feature = "tls12")]
    Tls12CertificateStatusOrServerKx(tls12::ExpectCertificateStatusOrServerKx<'a>),
    #[cfg(feature = "tls12")]
    Tls12CertificateStatus(tls12::ExpectCertificateStatus<'a>),
    #[cfg(feature = "tls12")]
    Tls12ServerKx(tls12::ExpectServerKx<'a>),
    #[cfg(feature = "tls12")]
    Tls12ServerDoneOrCertReq(tls12::ExpectServerDoneOrCertReq<'a>),
    #[cfg(feature = "tls12")]
    Tls12CertificateRequest(tls12::ExpectCertificateRequest<'a>),
    #[cfg(feature = "tls12")]
    Tls12ServerDone(tls12::ExpectServerDone<'a>),
    #[cfg(feature = "tls12")]
    Tls12NewTicket(tls12::ExpectNewTicket),
    #[cfg(feature = "tls12")]
    Tls12Ccs(tls12::ExpectCcs),
    #[cfg(feature = "tls12")]
    Tls12Finished(tls12::ExpectFinished),
    #[cfg(feature = "tls12")]
    Tls12Traffic(tls12::ExpectTraffic),
    Tls13EncryptedExtensions(tls13::ExpectEncryptedExtensions),
    Tls13CertificateOrCompressedCertificateOrCertReq(tls13::ExpectCertificateOrCompressedCertificateOrCertReq),
    Tls13CertificateOrCompressedCertificate(tls13::ExpectCertificateOrCompressedCertificate),
    Tls13CertificateOrCertReq(tls13::ExpectCertificateOrCertReq),
    Tls13CertificateRequest(tls13::ExpectCertificateRequest),
    Tls13CompressedCertificate(tls13::ExpectCompressedCertificate),
    Tls13Certificate(tls13::ExpectCertificate),
    Tls13CertificateVerify(tls13::ExpectCertificateVerify<'a>),
    Tls13Finished(tls13::ExpectFinished),
    Tls13Traffic(tls13::ExpectTraffic),
    Tls13QuicTraffic(tls13::ExpectQuicTraffic),
}
