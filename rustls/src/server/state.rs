//! Protocol states share one retained allocation; transitions move values.

#[cfg(feature = "tls12")]
use super::tls12;
use super::{hs, tls13};

crate::conn::state::protocol_states! {
    crate::server::ServerConnectionData;
    HelloClientHello(hs::ExpectClientHello),
    #[cfg(feature = "tls12")]
    Tls12Certificate(tls12::ExpectCertificate),
    #[cfg(feature = "tls12")]
    Tls12ClientKx(tls12::ExpectClientKx<'a>),
    #[cfg(feature = "tls12")]
    Tls12CertificateVerify(tls12::ExpectCertificateVerify<'a>),
    #[cfg(feature = "tls12")]
    Tls12Ccs(tls12::ExpectCcs),
    #[cfg(feature = "tls12")]
    Tls12Finished(tls12::ExpectFinished),
    #[cfg(feature = "tls12")]
    Tls12Traffic(tls12::ExpectTraffic),
    Tls13AndSkipRejectedEarlyData(tls13::ExpectAndSkipRejectedEarlyData),
    Tls13CertificateOrCompressedCertificate(tls13::ExpectCertificateOrCompressedCertificate),
    Tls13CompressedCertificate(tls13::ExpectCompressedCertificate),
    Tls13Certificate(tls13::ExpectCertificate),
    Tls13CertificateVerify(tls13::ExpectCertificateVerify),
    Tls13EarlyData(tls13::ExpectEarlyData),
    Tls13Finished(tls13::ExpectFinished),
    Tls13Traffic(tls13::ExpectTraffic),
    Tls13QuicTraffic(tls13::ExpectQuicTraffic),
}
