//! OCSP: reading and writing certificate status requests and responses,
//! with no I/O.
//!
//! DER request and response types implement `Wire`, and `codec::Frames<Frame>` decodes
//! successive DER values. There is no responder server layer, HTTP transport,
//! signature generation, or signature verification.
//!
//! The Online Certificate Status Protocol is how a client asks a
//! certificate authority whether a certificate is still good. The client
//! names each certificate by a [`CertId`]: hashes of its issuer's name and
//! key, and its serial number. The responder answers each one as good,
//! revoked or unknown, and signs the answer. Requests and responses are
//! DER, carried over HTTP, usually on TCP port 80: a request is the body
//! of a POST, or is base64 in the path of a GET. This module follows
//! RFC 6960, with the nonce extension as RFC 9654 describes it.
//!
//! Nothing here reads a socket. A world that plays a responder reads each
//! HTTP request's body (or the path of a GET, with
//! [`Request::from_get_path`]) as a [`Request`], decides each
//! certificate's status, and writes a [`Response`] back as the body
//! of the reply. Which certificates exist and whether they are revoked is
//! up to world code. So is the signature: this module keeps signatures as
//! bytes and never checks or makes one. A world that signs its answers
//! signs the bytes [`ResponseData::write`] gives, and a client that signs
//! its request signs the bytes [`Request::tbs_request`] gives.
//!
//! Every reader checks lengths, tags and the DER rules, because the agent
//! can send any bytes it likes. Messages are at most [`MAX_MESSAGE`]
//! bytes, and each list in them has a limit of its own. Parts this module
//! does not look inside (names, certificates, algorithm parameters) are
//! kept as the DER bytes of one element, checked as DER.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::ocsp::{
//!     AlgorithmIdentifier, BasicResponse, CertId, CertStatus, Extension, Request, ResponderId, Response,
//!     ResponseData, SingleRequest, SingleResponse,
//! };
//!
//! // The client's side: ask about serial number 0x1234 with SHA-1 hashes.
//! let id = CertId {
//!     hash_algorithm: AlgorithmIdentifier::sha1(),
//!     issuer_name_hash: vec![0x11; 20],
//!     issuer_key_hash: vec![0x22; 20],
//!     serial_number: vec![0x12, 0x34],
//! };
//! let mut request = Request::new(vec![SingleRequest { cert_id: id, extensions: vec![] }]);
//! request.extensions.push(Extension::nonce(b"0123456789abcdef").unwrap());
//! let body = request.to_bytes().unwrap();
//!
//! // The responder's side: read the request and say every certificate is good.
//! let request = Request::parse(&body).unwrap();
//! let data = ResponseData {
//!     version: 0,
//!     responder_id: ResponderId::ByKey(vec![0x22; 20]),
//!     produced_at: "20261005120000Z".to_string(),
//!     responses: request
//!         .requests
//!         .iter()
//!         .map(|r| SingleResponse {
//!             cert_id: r.cert_id.clone(),
//!             status: CertStatus::Good,
//!             this_update: "20261005120000Z".to_string(),
//!             next_update: None,
//!             extensions: vec![],
//!         })
//!         .collect(),
//!     extensions: request.nonce().and_then(|n| Extension::nonce(n).ok()).into_iter().collect(),
//! };
//! // A real responder signs `data.to_bytes()`; these bytes stand in for it.
//! let basic = BasicResponse {
//!     data,
//!     signature_algorithm: AlgorithmIdentifier::sha1(),
//!     signature: vec![0; 64],
//!     certs: vec![],
//! };
//! let reply = Response::basic(basic).to_bytes().unwrap();
//!
//! // The client reads the answer, with the nonce it sent.
//! let response = Response::parse(&reply).unwrap();
//! let basic = response.basic_response().unwrap();
//! assert_eq!(basic.data.nonce(), Some(&b"0123456789abcdef"[..]));
//! assert_eq!(basic.data.responses[0].status, CertStatus::Good);
//! assert_eq!(basic.data.responses[0].cert_id.serial_number, [0x12, 0x34]);
//! ```

use fictionet::stdlib::codec::ascii;
use fictionet::stdlib::codec::base64::{self, Padding};
use fictionet::stdlib::codec::{Prefixed, Wire};
use fictionet::stdlib::protocols::asn1::{self, Class, Element, Oid, Reader, Rules, Tag, Writer};

/// The TCP port OCSP responders usually listen on, since OCSP runs over
/// plain HTTP.
pub const PORT: u16 = 80;
/// The HTTP media type of a request body.
pub const REQUEST_MEDIA_TYPE: &str = "application/ocsp-request";
/// The HTTP media type of a response body.
pub const RESPONSE_MEDIA_TYPE: &str = "application/ocsp-response";
/// The longest request or response, in bytes, a reader accepts and a
/// writer writes. Real ones are a few kilobytes at most.
pub const MAX_MESSAGE: usize = 1 << 16;
/// The longest GET path segment [`decode_get_path`] accepts: the
/// percent-encoded base64 of a [`MAX_MESSAGE`]-byte request, with every
/// character escaped.
pub const MAX_GET_PATH: usize = MAX_MESSAGE.div_ceil(3) * 4 * 3;
/// The most certificates one request may ask about.
pub const MAX_REQUESTS: usize = 256;
/// The most single responses one response may hold.
pub const MAX_RESPONSES: usize = 256;
/// The most extensions in one list of extensions.
pub const MAX_EXTENSIONS: usize = 32;
/// The most certificates a signature or response may carry.
pub const MAX_CERTS: usize = 16;

/// The contents of object identifiers OCSP uses.
pub mod oid {
    /// id-pkix-ocsp-basic, 1.3.6.1.5.5.7.48.1.1: a [`BasicResponse`](super::BasicResponse).
    pub const BASIC: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x01, 0x01];
    /// id-pkix-ocsp-nonce, 1.3.6.1.5.5.7.48.1.2: the nonce extension.
    pub const NONCE: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x01, 0x02];
    /// id-sha1, 1.3.14.3.2.26: the hash most clients use in a CertID.
    pub const SHA1: &[u8] = &[0x2b, 0x0e, 0x03, 0x02, 0x1a];
    /// id-sha256, 2.16.840.1.101.3.4.2.1.
    pub const SHA256: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01];
    /// id-sha384, 2.16.840.1.101.3.4.2.2.
    pub const SHA384: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02];
    /// id-sha512, 2.16.840.1.101.3.4.2.3.
    pub const SHA512: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03];
}

/// Why bytes are not the OCSP message a reader asked for, or why a writer
/// could not write one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Encoding would change the value when parsed.
    Unwritable,
    /// The bytes are not the DER the structure needs: a wrong tag, a
    /// missing field, a bad length, bytes left over, and so on.
    Asn1(asn1::Error),
    /// The message is longer than [`MAX_MESSAGE`].
    TooLong,
    /// A list holds more items than its limit allows.
    TooMany,
    /// A field whose value is its DEFAULT was written out. DER leaves such
    /// fields out: version v1, or an extension's critical flag set to
    /// FALSE.
    ExplicitDefault,
    /// A list of extensions is present but empty. RFC 5280 needs at least
    /// one.
    EmptyExtensions,
    /// A signature's BIT STRING does not end on a whole byte.
    UnusedBits,
    /// A certificate status is not good `[0]`, revoked `[1]` or unknown
    /// `[2]`.
    CertStatus,
    /// A responder ID is not a name `[1]` or a key hash `[2]`, or a name
    /// is not a SEQUENCE.
    ResponderId,
    /// A certificate is not a SEQUENCE.
    Certificate,
    /// A GET path segment is not percent-encoded base64.
    GetPath,
    /// A response's status and its responseBytes disagree: a successful
    /// response must carry them, and any other status must not.
    ResponseBytes,
    /// A signed request does not name its requestor, or a requestor name
    /// is not a GeneralName (RFC 5280 4.2.1.6).
    RequestorName,
    /// A nonce is not 1 to 128 bytes long (RFC 9654 2.1).
    Nonce,
    /// A hash is not as long as its algorithm makes it: a CertID's hashes
    /// under SHA-1, SHA-256, SHA-384 or SHA-512, or a responder's key
    /// hash, which is SHA-1.
    HashLength,
    /// A request asks about no certificates. RFC 6960 4.1.2 needs at least
    /// one.
    NoRequests,
    /// A response status or revocation reason is not one of the values
    /// its ENUMERATED type lists.
    Enumerated,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Unwritable => f.write_str("value cannot be written without changing it"),
            Error::Asn1(_) => f.write_str("malformed OCSP DER"),
            Error::TooLong => write!(f, "OCSP message longer than {MAX_MESSAGE} bytes"),
            Error::TooMany => f.write_str("OCSP list longer than its limit"),
            Error::ExplicitDefault => f.write_str("DEFAULT value written out (DER)"),
            Error::EmptyExtensions => f.write_str("empty list of extensions"),
            Error::UnusedBits => f.write_str("signature does not end on a whole byte"),
            Error::CertStatus => f.write_str("certificate status not good, revoked or unknown"),
            Error::ResponderId => f.write_str("responder ID not a name or key hash"),
            Error::Certificate => f.write_str("certificate not a SEQUENCE"),
            Error::GetPath => f.write_str("GET path not percent-encoded base64"),
            Error::ResponseBytes => f.write_str("responseBytes do not match the status"),
            Error::RequestorName => {
                f.write_str("requestor name missing from a signed request, or not a GeneralName")
            }
            Error::Nonce => f.write_str("nonce not 1 to 128 bytes long"),
            Error::HashLength => f.write_str("hash not as long as its algorithm makes it"),
            Error::NoRequests => f.write_str("request asks about no certificates"),
            Error::Enumerated => f.write_str("ENUMERATED value not in its type"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Asn1(e) => Some(e),
            _ => None,
        }
    }
}

impl From<asn1::Error> for Error {
    fn from(e: asn1::Error) -> Error {
        Error::Asn1(e)
    }
}

/// An algorithm and its parameters, such as the hash a [`CertId`] uses or
/// the algorithm of a signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlgorithmIdentifier {
    /// Which algorithm.
    pub algorithm: Oid,
    /// The parameters, as the DER of one element, if there are any. Hashes
    /// usually have a NULL here: `[0x05, 0x00]`.
    pub parameters: Option<Vec<u8>>,
}

impl AlgorithmIdentifier {
    /// SHA-1 with NULL parameters, as most clients name their CertID hash.
    pub fn sha1() -> AlgorithmIdentifier {
        AlgorithmIdentifier {
            algorithm: known_oid(oid::SHA1),
            parameters: Some(vec![0x05, 0x00]),
        }
    }

    /// SHA-256 with NULL parameters.
    pub fn sha256() -> AlgorithmIdentifier {
        AlgorithmIdentifier {
            algorithm: known_oid(oid::SHA256),
            parameters: Some(vec![0x05, 0x00]),
        }
    }
}

/// Which certificate a request or response is about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertId {
    /// The hash used for the two hashes below.
    pub hash_algorithm: AlgorithmIdentifier,
    /// The hash of the issuer's distinguished name, as DER.
    pub issuer_name_hash: Vec<u8>,
    /// The hash of the issuer's public key: the BIT STRING's bytes, without
    /// its tag, length or unused-bit count.
    pub issuer_key_hash: Vec<u8>,
    /// The certificate's serial number, as the INTEGER's two's-complement
    /// bytes in their shortest form: at least one byte, and no leading
    /// byte that only repeats the sign. A writer refuses any other form
    /// with an [`asn1::Error::Integer`], since it would read back
    /// different.
    pub serial_number: Vec<u8>,
}

/// One extension: an identifier, whether a reader that does not know it
/// must refuse the message, and its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extension {
    /// Which extension.
    pub id: Oid,
    /// Whether a reader that does not know the extension must refuse the
    /// message.
    pub critical: bool,
    /// The value: the contents of the extnValue OCTET STRING, which is
    /// usually DER itself.
    pub value: Vec<u8>,
}

impl Extension {
    /// A nonce extension holding `nonce`: its value is the DER of an OCTET
    /// STRING, as RFC 6960 and RFC 9654 say. RFC 9654 allows 1 to
    /// [`MAX_NONCE`] bytes, and asks clients for at least 32. Any other
    /// length is [`Error::Nonce`].
    pub fn nonce(nonce: &[u8]) -> Result<Extension, Error> {
        if !(1..=MAX_NONCE).contains(&nonce.len()) {
            return Err(Error::Nonce);
        }
        let mut w = Writer::new();
        w.octet_string(nonce);
        Ok(Extension {
            id: known_oid(oid::NONCE),
            critical: false,
            value: w.finish()?,
        })
    }
}

/// The longest nonce RFC 9654 allows, in bytes.
pub const MAX_NONCE: usize = 128;

/// The nonce in a list of extensions, if there is one that is 1 to
/// [`MAX_NONCE`] bytes long. Its value should be the DER of an OCTET
/// STRING, and then this is that string's contents. Some old clients put
/// the bare bytes there, and then this is the whole value. RFC 9654 2.1
/// has a responder answer `malformedRequest` to a request whose nonce
/// extension is present but gives `None` here.
pub fn find_nonce(extensions: &[Extension]) -> Option<&[u8]> {
    let ext = extensions.iter().find(|e| e.id.as_bytes() == oid::NONCE)?;
    let mut r = Reader::new(&ext.value, Rules::Der);
    let nonce = match r.read_expected(Tag::OCTET_STRING) {
        Ok(e) if r.is_empty() && !e.tag().constructed => e.contents(),
        _ => &ext.value,
    };
    (1..=MAX_NONCE).contains(&nonce.len()).then_some(nonce)
}

/// One certificate a request asks about: a Request in RFC 6960's ASN.1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleRequest {
    /// The certificate.
    pub cert_id: CertId,
    /// Extensions for this certificate alone. Usually none.
    pub extensions: Vec<Extension>,
}

/// A request's signature. Most requests are not signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    /// The signature algorithm.
    pub algorithm: AlgorithmIdentifier,
    /// The signature's bytes.
    pub signature: Vec<u8>,
    /// Certificates that help check the signature, each as DER.
    pub certs: Vec<Vec<u8>>,
}

/// An OCSPRequest: which certificates a client asks about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// The version: 0 for v1, the only one RFC 6960 defines.
    pub version: i64,
    /// Who sent the request, as the DER of a GeneralName. Usually absent,
    /// and needed only when the request is signed.
    pub requestor_name: Option<Vec<u8>>,
    /// The certificates asked about, at most [`MAX_REQUESTS`].
    pub requests: Vec<SingleRequest>,
    /// Extensions for the whole request, such as the nonce.
    pub extensions: Vec<Extension>,
    /// The signature, if the request is signed. A signed request must
    /// have a `requestor_name` (RFC 6960 4.1.2).
    pub signature: Option<Signature>,
}

impl Request {
    /// A v1 request about `requests`, unsigned, with no extensions.
    pub fn new(requests: Vec<SingleRequest>) -> Request {
        Request {
            version: 0,
            requestor_name: None,
            requests,
            extensions: vec![],
            signature: None,
        }
    }

    fn decode(b: &[u8]) -> Result<Request, Error> {
        Self::decode_with_tbs(b).map(|(request, _)| request)
    }

    fn decode_with_tbs(b: &[u8]) -> Result<(Request, &[u8]), Error> {
        let mut top = outer(b)?;
        let mut req = top.read_sequence()?;
        top.finish()?;
        let tbs_element = req.read_expected(Tag::SEQUENCE)?;
        let mut tbs = tbs_element.reader()?;
        let version = read_version(&mut tbs)?;
        let requestor_name = match tbs.read_optional_explicit(1)? {
            Some(mut inner) => {
                let name = checked_raw(&inner.read()?)?;
                inner.finish()?;
                check_general_name(&name)?;
                Some(name)
            }
            None => None,
        };
        let mut list = tbs.read_sequence()?;
        let mut requests = Vec::new();
        while !list.is_empty() {
            if requests.len() >= MAX_REQUESTS {
                return Err(Error::TooMany);
            }
            let mut one = list.read_sequence()?;
            let cert_id = read_cert_id(&mut one)?;
            let extensions = read_extensions(&mut one, 0)?;
            one.finish()?;
            requests.push(SingleRequest {
                cert_id,
                extensions,
            });
        }
        if requests.is_empty() {
            return Err(Error::NoRequests);
        }
        let extensions = read_extensions(&mut tbs, 2)?;
        tbs.finish()?;
        let signature = match req.read_optional_explicit(0)? {
            Some(mut inner) => {
                let mut s = inner.read_sequence()?;
                inner.finish()?;
                let algorithm = read_algorithm(&mut s)?;
                let signature = read_signature_bits(&mut s)?;
                let certs = read_certs(&mut s)?;
                s.finish()?;
                Some(Signature {
                    algorithm,
                    signature,
                    certs,
                })
            }
            None => None,
        };
        req.finish()?;
        if signature.is_some() && requestor_name.is_none() {
            return Err(Error::RequestorName);
        }
        Ok((
            Request {
                version,
                requestor_name,
                requests,
                extensions,
                signature,
            },
            tbs_element.raw(),
        ))
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        self.check_tbs()?;
        if let Some(s) = &self.signature {
            if self.requestor_name.is_none() {
                return Err(Error::RequestorName);
            }
            check_certs(&s.certs)?;
        }
        let mut w = Writer::new();
        w.sequence(|w| {
            self.write_tbs(w);
            if let Some(s) = &self.signature {
                w.explicit(0, |w| {
                    w.sequence(|w| {
                        write_algorithm(w, &s.algorithm);
                        w.bit_string(&s.signature, 0);
                        write_certs(w, &s.certs);
                    })
                });
            }
        });
        finish(w)
    }

    /// Validates one complete DER request and returns its TBSRequest bytes.
    /// The slice preserves the received encoding for signature verification.
    /// To sign a new request, write it unsigned, take this slice, sign it,
    /// then set the signature and write the request again.
    pub fn tbs_request(der: &[u8]) -> Result<&[u8], Error> {
        Self::decode_with_tbs(der).map(|(_, tbs)| tbs)
    }

    /// The nonce the request carries, if any. See [`find_nonce`].
    pub fn nonce(&self) -> Option<&[u8]> {
        find_nonce(&self.extensions)
    }

    /// Checks what a writer cannot check while writing the TBSRequest.
    fn check_tbs(&self) -> Result<(), Error> {
        if self.requests.is_empty() {
            return Err(Error::NoRequests);
        }
        limit(&self.requests, MAX_REQUESTS)?;
        limit(&self.extensions, MAX_EXTENSIONS)?;
        for r in &self.requests {
            limit(&r.extensions, MAX_EXTENSIONS)?;
            check_cert_id(&r.cert_id)?;
        }
        if let Some(name) = &self.requestor_name {
            check_general_name(name)?;
        }
        Ok(())
    }

    fn write_tbs(&self, w: &mut Writer) {
        w.sequence(|w| {
            write_version(w, self.version);
            if let Some(name) = &self.requestor_name {
                w.explicit(1, |w| w.encoded(name));
            }
            w.sequence(|w| {
                for r in &self.requests {
                    w.sequence(|w| {
                        write_cert_id(w, &r.cert_id);
                        write_extensions(w, 0, &r.extensions);
                    });
                }
            });
            write_extensions(w, 2, &self.extensions);
        });
    }

    /// Reads a request sent with HTTP GET, from the path segment after the
    /// responder's URL and its slash. See [`decode_get_path`].
    pub fn from_get_path(segment: &str) -> Result<Request, Error> {
        Request::parse(&decode_get_path(segment)?)
    }
}

/// Whether the responder could answer, the first field of every response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResponseStatus {
    /// The response holds an answer.
    Successful,
    /// The request was not well formed.
    MalformedRequest,
    /// The responder failed.
    InternalError,
    /// The responder cannot answer now; try later.
    TryLater,
    /// The responder needs requests to be signed.
    SigRequired,
    /// The client may not ask this responder.
    Unauthorized,
}

impl ResponseStatus {
    /// The ENUMERATED value.
    pub fn code(self) -> i64 {
        match self {
            ResponseStatus::Successful => 0,
            ResponseStatus::MalformedRequest => 1,
            ResponseStatus::InternalError => 2,
            ResponseStatus::TryLater => 3,
            ResponseStatus::SigRequired => 5,
            ResponseStatus::Unauthorized => 6,
        }
    }

    /// The status for value `c`, or `None` for a value RFC 6960 4.2.1 does
    /// not list, such as 4. A reader refuses those with
    /// [`Error::Enumerated`].
    pub fn from_code(c: i64) -> Option<ResponseStatus> {
        Some(match c {
            0 => ResponseStatus::Successful,
            1 => ResponseStatus::MalformedRequest,
            2 => ResponseStatus::InternalError,
            3 => ResponseStatus::TryLater,
            5 => ResponseStatus::SigRequired,
            6 => ResponseStatus::Unauthorized,
            _ => return None,
        })
    }
}

/// What a successful response carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResponseBytes {
    /// The basic response type, id-pkix-ocsp-basic, which every responder
    /// sends.
    Basic(BasicResponse),
    /// Any other type, with its bytes unread. A reader never makes this
    /// with the basic type's identifier, and a writer refuses it with
    /// [`Error::ResponseBytes`]: use [`ResponseBytes::Basic`].
    Other {
        /// The response type.
        response_type: Oid,
        /// The response's bytes.
        response: Vec<u8>,
    },
}

/// An OCSPResponse: the status, and the answer if there is one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    /// Whether the responder could answer.
    pub status: ResponseStatus,
    /// The answer: present with [`ResponseStatus::Successful`], and
    /// absent with any other status (RFC 6960 4.2.1). Readers and writers
    /// both insist.
    pub bytes: Option<ResponseBytes>,
}

impl Response {
    /// A response that says only that the request failed with `status`.
    pub fn error(status: ResponseStatus) -> Response {
        Response {
            status,
            bytes: None,
        }
    }

    /// A successful response carrying `basic`.
    pub fn basic(basic: BasicResponse) -> Response {
        Response {
            status: ResponseStatus::Successful,
            bytes: Some(ResponseBytes::Basic(basic)),
        }
    }

    /// The basic response it carries, if any.
    pub fn basic_response(&self) -> Option<&BasicResponse> {
        match &self.bytes {
            Some(ResponseBytes::Basic(b)) => Some(b),
            _ => None,
        }
    }

    fn decode(b: &[u8]) -> Result<Response, Error> {
        let mut top = outer(b)?;
        let mut resp = top.read_sequence()?;
        top.finish()?;
        let status = ResponseStatus::from_code(read_enum(&mut resp)?).ok_or(Error::Enumerated)?;
        let bytes = match resp.read_optional_explicit(0)? {
            Some(mut inner) => {
                let mut rb = inner.read_sequence()?;
                inner.finish()?;
                let response_type = rb.read_oid()?;
                let response = rb.read_octet_string()?;
                rb.finish()?;
                Some(if response_type.as_bytes() == oid::BASIC {
                    ResponseBytes::Basic(BasicResponse::parse(&response)?)
                } else {
                    ResponseBytes::Other {
                        response_type,
                        response: response.into_owned(),
                    }
                })
            }
            None => None,
        };
        resp.finish()?;
        check_status(status, &bytes)?;
        Ok(Response { status, bytes })
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        check_status(self.status, &self.bytes)?;
        let basic;
        let (response_type, response): (Option<&Oid>, &[u8]) = match &self.bytes {
            None => (None, &[]),
            Some(ResponseBytes::Basic(b)) => {
                basic = (known_oid(oid::BASIC), b.encode()?);
                (Some(&basic.0), &basic.1)
            }
            Some(ResponseBytes::Other {
                response_type,
                response,
            }) => {
                if response_type.as_bytes() == oid::BASIC {
                    return Err(Error::ResponseBytes);
                }
                if response.len() > MAX_MESSAGE {
                    return Err(Error::TooLong);
                }
                (Some(response_type), response)
            }
        };
        let mut w = Writer::new();
        w.sequence(|w| {
            w.enumerated(self.status.code());
            if let Some(t) = response_type {
                w.explicit(0, |w| {
                    w.sequence(|w| {
                        w.oid(t);
                        w.octet_string(response);
                    })
                });
            }
        });
        finish(w)
    }
}

/// A BasicOCSPResponse: the answers, and the responder's signature over
/// them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BasicResponse {
    /// The answers, which the signature covers.
    pub data: ResponseData,
    /// The signature algorithm.
    pub signature_algorithm: AlgorithmIdentifier,
    /// The signature's bytes, over the DER of `data`. Never checked here.
    pub signature: Vec<u8>,
    /// Certificates that help check the signature, each as DER, such as a
    /// delegated responder's certificate.
    pub certs: Vec<Vec<u8>>,
}

impl BasicResponse {
    fn decode(b: &[u8]) -> Result<BasicResponse, Error> {
        let mut top = outer(b)?;
        let mut s = top.read_sequence()?;
        top.finish()?;
        let data = read_response_data(&mut s)?;
        let signature_algorithm = read_algorithm(&mut s)?;
        let signature = read_signature_bits(&mut s)?;
        let certs = read_certs(&mut s)?;
        s.finish()?;
        Ok(BasicResponse {
            data,
            signature_algorithm,
            signature,
            certs,
        })
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        self.data.check()?;
        check_certs(&self.certs)?;
        let mut w = Writer::new();
        w.sequence(|w| {
            write_response_data(w, &self.data);
            write_algorithm(w, &self.signature_algorithm);
            w.bit_string(&self.signature, 0);
            write_certs(w, &self.certs);
        });
        finish(w)
    }
}

/// Who signed a response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResponderId {
    /// `[1]`: the responder's distinguished name, as the DER of a Name (a
    /// SEQUENCE).
    ByName(Vec<u8>),
    /// `[2]`: the SHA-1 hash of the responder's public key, 20 bytes.
    /// Any other length is [`Error::HashLength`].
    ByKey(Vec<u8>),
}

/// ResponseData: the part of a basic response the signature covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResponseData {
    /// The version: 0 for v1, the only one RFC 6960 defines.
    pub version: i64,
    /// Who signed the response.
    pub responder_id: ResponderId,
    /// When the response was signed, as GeneralizedTime text in the form
    /// RFC 5280 allows: `YYYYMMDDHHMMSSZ`, such as `"20261005120000Z"`,
    /// with no fractional seconds.
    pub produced_at: String,
    /// One answer per certificate, at most [`MAX_RESPONSES`].
    pub responses: Vec<SingleResponse>,
    /// Extensions for the whole response, such as the nonce.
    pub extensions: Vec<Extension>,
}

impl ResponseData {
    fn decode(bytes: &[u8]) -> Result<Self, Error> {
        let mut r = outer(bytes)?;
        let data = read_response_data(&mut r)?;
        r.finish()?;
        Ok(data)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        self.check()?;
        let mut w = Writer::new();
        write_response_data(&mut w, self);
        finish(w)
    }

    /// The nonce the response carries, if any. See [`find_nonce`].
    pub fn nonce(&self) -> Option<&[u8]> {
        find_nonce(&self.extensions)
    }

    /// Checks what a writer cannot check while writing: the lists' limits,
    /// the responder ID, the hashes' lengths, and that no time has
    /// fractional seconds.
    fn check(&self) -> Result<(), Error> {
        limit(&self.responses, MAX_RESPONSES)?;
        limit(&self.extensions, MAX_EXTENSIONS)?;
        check_time(&self.produced_at)?;
        for r in &self.responses {
            limit(&r.extensions, MAX_EXTENSIONS)?;
            check_time(&r.this_update)?;
            if let Some(t) = &r.next_update {
                check_time(t)?;
            }
            if let CertStatus::Revoked { time, .. } = &r.status {
                check_time(time)?;
            }
        }
        match &self.responder_id {
            ResponderId::ByName(name) if name.first() != Some(&0x30) => {
                return Err(Error::ResponderId);
            }
            ResponderId::ByKey(hash) if hash.len() != 20 => return Err(Error::HashLength),
            _ => {}
        }
        for r in &self.responses {
            check_cert_id(&r.cert_id)?;
        }
        Ok(())
    }
}

/// Why a certificate was revoked: CRLReason from RFC 5280 section 5.3.1,
/// carried in RevokedInfo by RFC 6960 section 4.2.1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CrlReason {
    /// unspecified (0): no reason for revocation is given.
    Unspecified,
    /// keyCompromise (1): the certificate's private key was compromised.
    KeyCompromise,
    /// cACompromise (2): the certificate authority's private key was compromised.
    CaCompromise,
    /// affiliationChanged (3): the certificate holder's affiliation changed.
    AffiliationChanged,
    /// superseded (4): another certificate replaced this one.
    Superseded,
    /// cessationOfOperation (5): the certificate holder ceased operation.
    CessationOfOperation,
    /// certificateHold (6): the certificate is temporarily suspended.
    CertificateHold,
    /// removeFromCRL (8): a delta CRL removes an expired certificate or releases a hold.
    RemoveFromCrl,
    /// privilegeWithdrawn (9): a privilege granted to the certificate holder was withdrawn.
    PrivilegeWithdrawn,
    /// aACompromise (10): the attribute authority's private key was compromised.
    AaCompromise,
}

impl CrlReason {
    /// The ENUMERATED value.
    pub fn code(self) -> i64 {
        match self {
            CrlReason::Unspecified => 0,
            CrlReason::KeyCompromise => 1,
            CrlReason::CaCompromise => 2,
            CrlReason::AffiliationChanged => 3,
            CrlReason::Superseded => 4,
            CrlReason::CessationOfOperation => 5,
            CrlReason::CertificateHold => 6,
            CrlReason::RemoveFromCrl => 8,
            CrlReason::PrivilegeWithdrawn => 9,
            CrlReason::AaCompromise => 10,
        }
    }

    /// The reason for value `c`, or `None` for a value RFC 5280 5.3.1 does
    /// not list, such as 7. A reader refuses those with
    /// [`Error::Enumerated`].
    pub fn from_code(c: i64) -> Option<CrlReason> {
        Some(match c {
            0 => CrlReason::Unspecified,
            1 => CrlReason::KeyCompromise,
            2 => CrlReason::CaCompromise,
            3 => CrlReason::AffiliationChanged,
            4 => CrlReason::Superseded,
            5 => CrlReason::CessationOfOperation,
            6 => CrlReason::CertificateHold,
            8 => CrlReason::RemoveFromCrl,
            9 => CrlReason::PrivilegeWithdrawn,
            10 => CrlReason::AaCompromise,
            _ => return None,
        })
    }
}

/// A certificate's status.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertStatus {
    /// `[0]`: not revoked, as far as the responder knows.
    Good,
    /// `[1]`: revoked.
    Revoked {
        /// When, as GeneralizedTime text: `YYYYMMDDHHMMSSZ`.
        time: String,
        /// Why, if the responder says.
        reason: Option<CrlReason>,
    },
    /// `[2]`: the responder does not know the certificate.
    Unknown,
}

/// The answer about one certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleResponse {
    /// The certificate, as the request named it.
    pub cert_id: CertId,
    /// Its status.
    pub status: CertStatus,
    /// When the status was known to be right, as GeneralizedTime text:
    /// `YYYYMMDDHHMMSSZ`.
    pub this_update: String,
    /// When newer information will be ready, if the responder says, in the
    /// same form.
    pub next_update: Option<String>,
    /// Extensions for this answer alone.
    pub extensions: Vec<Extension>,
}

/// The path segment that sends a request's DER with HTTP GET: its base64,
/// with `+`, `/` and `=` percent-encoded (RFC 6960 appendix A.1). Requests
/// over [`MAX_MESSAGE`] bytes are refused.
pub fn encode_get_path(der: &[u8]) -> Result<String, Error> {
    if der.len() > MAX_MESSAGE {
        return Err(Error::TooLong);
    }
    let mut out = String::with_capacity(der.len().div_ceil(3) * 4 * 3);
    base64::encode_with(der, |c| match c {
        b'+' => out.push_str("%2B"),
        b'/' => out.push_str("%2F"),
        b'=' => out.push_str("%3D"),
        c => out.push(char::from(c)),
    });
    Ok(out)
}

/// Reads a GET path segment back into a request's DER. Percent escapes
/// are decoded first, in either case, and then the base64, whose padding
/// may be left off. Clients that do not escape `+`, `/` or `=` are read
/// too.
pub fn decode_get_path(segment: &str) -> Result<Vec<u8>, Error> {
    let s = segment.as_bytes();
    if s.len() > MAX_GET_PATH {
        return Err(Error::TooLong);
    }
    let text = ascii::percent_decode_strict(s).ok_or(Error::GetPath)?;
    let out = base64::decode(&text, Padding::Optional).ok_or(Error::GetPath)?;
    if out.len() > MAX_MESSAGE {
        return Err(Error::TooLong);
    }
    Ok(out)
}

fictionet::der_wire!(impl Wire for Request, Error, Error::Unwritable, [
    /// Reads a request from its DER, such as a POST body.
    /// Refuses trailing bytes, invalid fields, empty requests, exceeded lists,
    /// and input over [`MAX_MESSAGE`]. Signed requests must name a requestor.
], [
    /// Appends the request as DER, for a world that plays a client. It fails if a
    /// list is empty or over its limit, a hash has the wrong length, a raw
    /// DER part is not one well-formed element, the requestor name is not
    /// a GeneralName, the request is signed but names no requestor, or the
    /// whole is over [`MAX_MESSAGE`].
    /// Refuses values that change when encoded. Leaves `out` unchanged on error.
]);

fictionet::der_wire!(impl Wire for Response, Error, Error::Unwritable, [
    /// Reads a response from its DER, such as an HTTP reply's body. A basic
    /// response inside is read too, and an error in it is an error here.
    /// Refuses trailing bytes, unknown status codes, status/bytes mismatches,
    /// and input over [`MAX_MESSAGE`].
], [
    /// Appends the response as DER, for a world that plays a responder. It fails
    /// where [`BasicResponse::write`] does, if the status and the bytes
    /// disagree or [`ResponseBytes::Other`] has the basic type's
    /// identifier ([`Error::ResponseBytes`]), or if the whole is over
    /// [`MAX_MESSAGE`].
    /// Refuses values that change when encoded. Leaves `out` unchanged on error.
]);

fictionet::der_wire!(impl Wire for BasicResponse, Error, Error::Unwritable, [
    /// Reads a basic response from its DER: the contents of a response's
    /// OCTET STRING.
    /// Refuses trailing bytes, invalid fields, exceeded lists, and input over
    /// [`MAX_MESSAGE`].
], [
    /// Appends the basic response as DER. It fails if a list is over its limit, a
    /// time is not in the form RFC 5280 allows, a raw DER part is not one
    /// well-formed element, or the whole is over [`MAX_MESSAGE`].
    /// Refuses values that change when encoded. Leaves `out` unchanged on error.
]);

/// One bounded message's bytes, with only its framing checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame(pub Vec<u8>);

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Self::parse_prefix(bytes, &Self::default_limit())? {
            Some((data, used)) if used == bytes.len() => Ok(Self(data)),
            Some(_) => Err(asn1::Error::Trailing.into()),
            None => Err(asn1::Error::Truncated.into()),
        }
    }
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        Self::parse(&self.0)?;
        out.extend_from_slice(&self.0);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Frames one OCSP message and yields its uninterpreted bytes.
    /// Partial input needs more bytes, including at EOF. The stream reports truncation.
    Frame => (Vec<u8>, Error, usize);
    name = "OCSP";
    default { MAX_MESSAGE }
    normalize(limit) { limit.min(MAX_MESSAGE) }
    capacity(limit) { (*limit).max(asn1::HEADER_ROOM) }
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Error> {
        let Some(prefix) = asn1::Prefix::parse(input, Rules::Der)? else {
            return Ok(None);
        };
        prefix.header()?;
        let total = prefix.frame_len(input.len(), *limit).map_err(|e| match e {
            asn1::Error::TooLong => Error::TooLong,
            e => e.into(),
        })?;
        Ok(total.map(|total| (input[..total].to_vec(), total)))
    }
}

/// An object identifier from contents known to be well formed.
fn known_oid(contents: &[u8]) -> Oid {
    Oid::from_contents(contents).expect("the constants in `oid` are well formed")
}

/// A reader over a whole message, after checking its size.
fn outer(b: &[u8]) -> Result<Reader<'_>, Error> {
    if b.len() > MAX_MESSAGE {
        return Err(Error::TooLong);
    }
    Ok(Reader::new(b, Rules::Der))
}

/// A writer's bytes, or its error, or [`Error::TooLong`].
fn finish(w: Writer) -> Result<Vec<u8>, Error> {
    let b = w.finish()?;
    if b.len() > MAX_MESSAGE {
        Err(Error::TooLong)
    } else {
        Ok(b)
    }
}

/// Refuses a status and responseBytes that disagree (RFC 6960 4.2.1).
fn check_status(status: ResponseStatus, bytes: &Option<ResponseBytes>) -> Result<(), Error> {
    let successful = status == ResponseStatus::Successful;
    if successful == bytes.is_some() {
        Ok(())
    } else {
        Err(Error::ResponseBytes)
    }
}

/// Refuses a time with fractional seconds, which RFC 6960 4.2.2.1 rules
/// out by taking RFC 5280's form, `YYYYMMDDHHMMSSZ`. The rest of the form
/// is checked as DER by the asn1 reader and writer.
fn check_time(t: &str) -> Result<(), Error> {
    if t.contains(['.', ',']) {
        Err(Error::Asn1(asn1::Error::Time))
    } else {
        Ok(())
    }
}

/// A GeneralizedTime in the form RFC 5280 allows.
fn read_time(r: &mut Reader<'_>) -> Result<String, Error> {
    let t = r.read_generalized_time()?;
    check_time(&t)?;
    Ok(t)
}

fn limit<T>(items: &[T], max: usize) -> Result<(), Error> {
    if items.len() > max {
        Err(Error::TooMany)
    } else {
        Ok(())
    }
}

fn check_certs(certs: &[Vec<u8>]) -> Result<(), Error> {
    limit(certs, MAX_CERTS)?;
    if certs.iter().any(|c| c.first() != Some(&0x30)) {
        return Err(Error::Certificate);
    }
    Ok(())
}

/// One element's DER, checked as [`Writer::encoded`] checks it at the same
/// depth, so a writer can always write back what a reader kept. The
/// recursion is as deep as the element, at most [`asn1::MAX_DEPTH`].
fn checked_raw(e: &Element<'_>) -> Result<Vec<u8>, Error> {
    asn1::validate_der_wrapped(e.raw(), e.depth())?;
    Ok(e.raw().to_vec())
}

fn read_enum(r: &mut Reader<'_>) -> Result<i64, Error> {
    Ok(r.read_enumerated()?.to_i64().ok_or(asn1::Error::Integer)?)
}

/// `[0] EXPLICIT Version DEFAULT v1`.
fn read_version(r: &mut Reader<'_>) -> Result<i64, Error> {
    match r.read_optional_explicit(0)? {
        Some(mut inner) => {
            let v = inner.read_i64()?;
            inner.finish()?;
            if v == 0 {
                Err(Error::ExplicitDefault)
            } else {
                Ok(v)
            }
        }
        None => Ok(0),
    }
}

fn write_version(w: &mut Writer, v: i64) {
    if v != 0 {
        w.explicit(0, |w| w.integer_i64(v));
    }
}

fn read_algorithm(r: &mut Reader<'_>) -> Result<AlgorithmIdentifier, Error> {
    let mut s = r.read_sequence()?;
    let algorithm = s.read_oid()?;
    let parameters = if s.is_empty() {
        None
    } else {
        Some(checked_raw(&s.read()?)?)
    };
    s.finish()?;
    Ok(AlgorithmIdentifier {
        algorithm,
        parameters,
    })
}

fn write_algorithm(w: &mut Writer, a: &AlgorithmIdentifier) {
    w.sequence(|w| {
        w.oid(&a.algorithm);
        if let Some(p) = &a.parameters {
            w.encoded(p);
        }
    });
}

fn read_cert_id(r: &mut Reader<'_>) -> Result<CertId, Error> {
    let mut s = r.read_sequence()?;
    let hash_algorithm = read_algorithm(&mut s)?;
    let issuer_name_hash = s.read_octet_string()?.into_owned();
    let issuer_key_hash = s.read_octet_string()?.into_owned();
    let serial_number = s.read_integer()?.as_bytes().to_vec();
    s.finish()?;
    let id = CertId {
        hash_algorithm,
        issuer_name_hash,
        issuer_key_hash,
        serial_number,
    };
    check_cert_id(&id)?;
    Ok(id)
}

/// The length of a hash, for the hashes this module knows.
fn hash_len(algorithm: &Oid) -> Option<usize> {
    match algorithm.as_bytes() {
        oid::SHA1 => Some(20),
        oid::SHA256 => Some(32),
        oid::SHA384 => Some(48),
        oid::SHA512 => Some(64),
        _ => None,
    }
}

/// Refuses a CertID whose hashes are not as long as its known hash
/// algorithm makes them (RFC 6960 4.1.1), or whose serial number is not in
/// its shortest form. Other algorithms' hashes must not be empty.
fn check_cert_id(c: &CertId) -> Result<(), Error> {
    asn1::Integer::from_bytes(&c.serial_number)?;
    let ok = |h: &[u8]| match hash_len(&c.hash_algorithm.algorithm) {
        Some(n) => h.len() == n,
        None => !h.is_empty(),
    };
    if ok(&c.issuer_name_hash) && ok(&c.issuer_key_hash) {
        Ok(())
    } else {
        Err(Error::HashLength)
    }
}

/// Refuses DER that is not one GeneralName (RFC 5280 4.2.1.6): a context
/// tag from `[0]` to `[8]`, in the form its alternative takes, with the
/// contents the alternative needs where this module can tell. The DER
/// rules themselves are checked elsewhere, by the reader and the writer.
fn check_general_name(der: &[u8]) -> Result<(), Error> {
    let bad = Error::RequestorName;
    let mut r = Reader::new(der, Rules::Der);
    let e = r.read().map_err(|_| bad)?;
    r.finish().map_err(|_| bad)?;
    let t = e.tag();
    if t.class != Class::ContextSpecific {
        return Err(bad);
    }
    let ascii = |b: &[u8]| b.is_ascii();
    let ok = match (t.number, t.constructed) {
        // otherName [0] IMPLICIT SEQUENCE { type-id OID, value [0] EXPLICIT ANY }
        (0, true) => {
            let mut inner = e.reader().map_err(|_| bad)?;
            inner.read_oid().is_ok()
                && inner
                    .read()
                    .is_ok_and(|v| v.tag() == Tag::context(0).as_constructed())
                && inner.is_empty()
        }
        // rfc822Name [1], dNSName [2], uniformResourceIdentifier [6]: IA5String
        (1 | 2 | 6, false) => ascii(e.contents()),
        // x400Address [3] and ediPartyName [5]: SEQUENCEs, IMPLICIT
        (3 | 5, true) => true,
        // directoryName [4]: a Name, a CHOICE, so EXPLICIT: one SEQUENCE
        (4, true) => {
            let mut inner = e.reader().map_err(|_| bad)?;
            inner.read().is_ok_and(|n| n.tag() == Tag::SEQUENCE) && inner.is_empty()
        }
        // iPAddress [7]: an IPv4 or IPv6 address
        (7, false) => matches!(e.contents().len(), 4 | 16),
        // registeredID [8]: an OBJECT IDENTIFIER's contents
        (8, false) => Oid::from_contents(e.contents()).is_ok(),
        _ => false,
    };
    if ok { Ok(()) } else { Err(bad) }
}

fn write_cert_id(w: &mut Writer, c: &CertId) {
    w.sequence(|w| {
        write_algorithm(w, &c.hash_algorithm);
        w.octet_string(&c.issuer_name_hash);
        w.octet_string(&c.issuer_key_hash);
        w.integer_bytes(&c.serial_number);
    });
}

/// `[n] EXPLICIT Extensions OPTIONAL`, read as an empty list when absent.
fn read_extensions(r: &mut Reader<'_>, n: u32) -> Result<Vec<Extension>, Error> {
    let Some(mut inner) = r.read_optional_explicit(n)? else {
        return Ok(Vec::new());
    };
    let mut list = inner.read_sequence()?;
    inner.finish()?;
    let mut out = Vec::new();
    while !list.is_empty() {
        if out.len() >= MAX_EXTENSIONS {
            return Err(Error::TooMany);
        }
        let mut s = list.read_sequence()?;
        let id = s.read_oid()?;
        let critical = match s.read_optional(Tag::BOOLEAN)? {
            Some(e) if e.boolean()? => true,
            Some(_) => return Err(Error::ExplicitDefault),
            None => false,
        };
        let value = s.read_octet_string()?.into_owned();
        s.finish()?;
        out.push(Extension {
            id,
            critical,
            value,
        });
    }
    if out.is_empty() {
        return Err(Error::EmptyExtensions);
    }
    Ok(out)
}

/// Writes `[n] EXPLICIT Extensions`, or nothing for an empty list.
fn write_extensions(w: &mut Writer, n: u32, exts: &[Extension]) {
    if exts.is_empty() {
        return;
    }
    w.explicit(n, |w| {
        w.sequence(|w| {
            for e in exts {
                w.sequence(|w| {
                    w.oid(&e.id);
                    if e.critical {
                        w.boolean(true);
                    }
                    w.octet_string(&e.value);
                });
            }
        })
    });
}

fn read_signature_bits(r: &mut Reader<'_>) -> Result<Vec<u8>, Error> {
    let bits = r.read_bit_string()?;
    if bits.unused() != 0 {
        return Err(Error::UnusedBits);
    }
    Ok(bits.bytes().to_vec())
}

/// `[0] EXPLICIT SEQUENCE OF Certificate OPTIONAL`, read as an empty list
/// when absent.
fn read_certs(r: &mut Reader<'_>) -> Result<Vec<Vec<u8>>, Error> {
    let Some(mut inner) = r.read_optional_explicit(0)? else {
        return Ok(Vec::new());
    };
    let list = inner.read_sequence()?;
    inner.finish()?;
    let mut out = Vec::new();
    for e in list {
        let e = e?;
        if out.len() >= MAX_CERTS {
            return Err(Error::TooMany);
        }
        if e.tag() != Tag::SEQUENCE {
            return Err(Error::Certificate);
        }
        out.push(checked_raw(&e)?);
    }
    Ok(out)
}

/// Writes `[0] EXPLICIT SEQUENCE OF Certificate`, or nothing for none.
fn write_certs(w: &mut Writer, certs: &[Vec<u8>]) {
    if certs.is_empty() {
        return;
    }
    w.explicit(0, |w| {
        w.sequence(|w| {
            for c in certs {
                w.encoded(c);
            }
        })
    });
}

fn read_response_data(r: &mut Reader<'_>) -> Result<ResponseData, Error> {
    let mut s = r.read_sequence()?;
    let version = read_version(&mut s)?;
    let id = s.read()?;
    let t = id.tag();
    let responder_id = match (t.class, t.number) {
        (Class::ContextSpecific, 1) => {
            let mut inner = id.reader()?;
            let name = inner.read()?;
            inner.finish()?;
            if name.tag() != Tag::SEQUENCE {
                return Err(Error::ResponderId);
            }
            ResponderId::ByName(checked_raw(&name)?)
        }
        (Class::ContextSpecific, 2) => {
            let mut inner = id.reader()?;
            let hash = inner.read_octet_string()?.into_owned();
            inner.finish()?;
            if hash.len() != 20 {
                return Err(Error::HashLength);
            }
            ResponderId::ByKey(hash)
        }
        _ => return Err(Error::ResponderId),
    };
    let produced_at = read_time(&mut s)?;
    let mut list = s.read_sequence()?;
    let mut responses = Vec::new();
    while !list.is_empty() {
        if responses.len() >= MAX_RESPONSES {
            return Err(Error::TooMany);
        }
        responses.push(read_single_response(&mut list)?);
    }
    let extensions = read_extensions(&mut s, 1)?;
    s.finish()?;
    Ok(ResponseData {
        version,
        responder_id,
        produced_at,
        responses,
        extensions,
    })
}

fn write_response_data(w: &mut Writer, d: &ResponseData) {
    w.sequence(|w| {
        write_version(w, d.version);
        match &d.responder_id {
            ResponderId::ByName(name) => w.explicit(1, |w| w.encoded(name)),
            ResponderId::ByKey(hash) => w.explicit(2, |w| w.octet_string(hash)),
        }
        w.generalized_time(&d.produced_at);
        w.sequence(|w| {
            for r in &d.responses {
                write_single_response(w, r);
            }
        });
        write_extensions(w, 1, &d.extensions);
    });
}

fn read_single_response(r: &mut Reader<'_>) -> Result<SingleResponse, Error> {
    let mut s = r.read_sequence()?;
    let cert_id = read_cert_id(&mut s)?;
    let e = s.read()?;
    let t = e.tag();
    let status = match (t.class, t.number) {
        // good [0] IMPLICIT NULL
        (Class::ContextSpecific, 0) => {
            e.null()?;
            CertStatus::Good
        }
        // revoked [1] IMPLICIT RevokedInfo
        (Class::ContextSpecific, 1) => {
            let mut info = e.reader()?;
            let time = read_time(&mut info)?;
            let reason = match info.read_optional_explicit(0)? {
                Some(mut inner) => {
                    let v = read_enum(&mut inner)?;
                    inner.finish()?;
                    Some(CrlReason::from_code(v).ok_or(Error::Enumerated)?)
                }
                None => None,
            };
            info.finish()?;
            CertStatus::Revoked { time, reason }
        }
        // unknown [2] IMPLICIT UnknownInfo, a NULL
        (Class::ContextSpecific, 2) => {
            e.null()?;
            CertStatus::Unknown
        }
        _ => return Err(Error::CertStatus),
    };
    let this_update = read_time(&mut s)?;
    let next_update = match s.read_optional_explicit(0)? {
        Some(mut inner) => {
            let t = read_time(&mut inner)?;
            inner.finish()?;
            Some(t)
        }
        None => None,
    };
    let extensions = read_extensions(&mut s, 1)?;
    s.finish()?;
    Ok(SingleResponse {
        cert_id,
        status,
        this_update,
        next_update,
        extensions,
    })
}

fn write_single_response(w: &mut Writer, r: &SingleResponse) {
    w.sequence(|w| {
        write_cert_id(w, &r.cert_id);
        match &r.status {
            CertStatus::Good => w.primitive(Tag::context(0), &[]),
            CertStatus::Revoked { time, reason } => w.constructed(Tag::context(1), |w| {
                w.generalized_time(time);
                if let Some(reason) = reason {
                    w.explicit(0, |w| w.enumerated(reason.code()));
                }
            }),
            CertStatus::Unknown => w.primitive(Tag::context(2), &[]),
        }
        w.generalized_time(&r.this_update);
        if let Some(next) = &r.next_update {
            w.explicit(0, |w| w.generalized_time(next));
        }
        write_extensions(w, 1, &r.extensions);
    });
}

fictionet::der_wire!(impl Wire for ResponseData, Error, Error::Unwritable, [
    /// Reads one complete DER ResponseData. Refuses invalid fields, exceeded
    /// lists, trailing bytes, and input over [`MAX_MESSAGE`].
], [
    /// Appends the DER the responder signs, as it appears inside a
    /// [`BasicResponse`]. Refuses invalid fields, exceeded lists, invalid
    /// responder IDs, hash lengths or times, and output over [`MAX_MESSAGE`].
    /// Refuses values that change when encoded. Leaves `out` unchanged on error.
]);

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        BasicResponse, Frame, MAX_MESSAGE, MAX_NONCE, Request, Response, ResponseData,
        decode_get_path, encode_get_path,
    };
    use fictionet::stdlib::codec::{Frames, Stream, Wire};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// Checks message framing, DER and GET-path round trips, and nonce bounds.
    /// Returns how many of Request, Response and BasicResponse parse the input.
    pub fn check(b: &[u8]) -> usize {
        if let Ok(value) = Request::parse(b) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Response::parse(b) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = BasicResponse::parse(b) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = ResponseData::parse(b) {
            assert_write(&value).unwrap();
        }
        let decoded = decode_all(Frames::<Frame>::new, b);
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Frames::<Frame>::new()),
                chunks(b, &[1, 7, 64]),
                |s| assert!(s.allocated() <= 2 * MAX_MESSAGE)
            ),
            decoded
        );
        for m in &decoded.0 {
            check_message(m);
        }
        let _ = decode_get_path(&String::from_utf8_lossy(b));
        check_message(b)
    }

    fn check_message(b: &[u8]) -> usize {
        let mut ok = 0;
        if let Ok(r) = Request::parse(b) {
            let der = r.to_bytes().unwrap();
            assert_eq!(Request::parse(&der).unwrap(), r);
            assert_eq!(
                Request::from_get_path(&encode_get_path(&r.to_bytes().unwrap()).unwrap()).unwrap(),
                r
            );
            if let Some(nonce) = r.nonce() {
                assert!((1..=MAX_NONCE).contains(&nonce.len()));
            }
            ok += 1;
        }
        if let Ok(r) = Response::parse(b) {
            let der = r.to_bytes().unwrap();
            assert_eq!(Response::parse(&der).unwrap(), r);
            ok += 1;
        }
        if let Ok(r) = BasicResponse::parse(b) {
            let der = r.to_bytes().unwrap();
            assert_eq!(BasicResponse::parse(&der).unwrap(), r);
            ok += 1;
        }
        ok
    }
}

