//! Authentication payloads. The caller chooses credentials, methods and policy.
//!
//! Passwords and keyboard responses are bytes and are never logged by this
//! module. Parsing is bounded by the transport payload limit. Message sixty
//! depends on the active method; use [`Message::parse_with_method`] to decode it.

use super::transport::{Curve, KeyBlobs, PublicKey, UserSignature};
use super::{Error, MAX_NAME, MAX_PAYLOAD, Reader, Strings};
use fictionet::stdlib::codec::{Heap, HeapBound, Wire, most_list_places};

/// The signature algorithms [`Request::verify_public_key`] checks, in the
/// order a server names them in `server-sig-algs` by default.
pub const SIGNATURE_ALGORITHMS: &[&str] = &[
    "ssh-ed25519",
    "ecdsa-sha2-nistp256",
    "ecdsa-sha2-nistp384",
    "ecdsa-sha2-nistp521",
    "rsa-sha2-512",
    "rsa-sha2-256",
];

/// The method name of a public key signature bound to the server's host
/// key (OpenSSH's PROTOCOL section 2.5).
pub const HOSTBOUND: &str = "publickey-hostbound-v00@openssh.com";

/// SHA256 fingerprint of an SSH encoded public key, before display encoding.
pub fn public_key_fingerprint(key: &[u8]) -> [u8; 32] {
    ring::digest::digest(&ring::digest::SHA256, key)
        .as_ref()
        .try_into()
        .expect("SHA256 digest length")
}

/// An authentication request, including the service the user wants to enter.
#[derive(Clone, PartialEq, Eq)]
pub struct Request {
    /// The user name, as the client sent it. RFC 4252 asks for UTF-8; a
    /// server decides which names it takes.
    pub user: Vec<u8>,
    /// Requested service, normally `ssh-connection`, as the server read
    /// it. RFC 4252 asks for a name; a server decides which it takes.
    pub service: Vec<u8>,
    /// Credentials or a method probe.
    pub method: Method,
}

/// Authentication credentials. Debug output deliberately omits secrets.
#[derive(Clone, PartialEq, Eq)]
pub enum Method {
    /// Ask whether authentication is required.
    None,
    /// Password authentication or password change.
    Password {
        /// Current password.
        password: Vec<u8>,
        /// Replacement password, if a change is requested.
        new_password: Option<Vec<u8>>,
    },
    /// Probe a key or prove possession of it.
    PublicKey {
        /// Signature algorithm.
        algorithm: String,
        /// SSH encoded public key.
        key: Vec<u8>,
        /// For `publickey-hostbound-v00@openssh.com`, the server host key
        /// the client signs over; absent for plain `publickey`.
        host_key: Option<Vec<u8>>,
        /// The byte that says whether a signature follows, as the client
        /// sent it: 0 for a probe, and otherwise 1 as RFC 4252 writes it,
        /// though any byte but 0 says so (RFC 4251 section 5). The
        /// signature covers it as sent.
        flag: u8,
        /// SSH encoded signature; absent for a probe.
        signature: Option<Vec<u8>>,
    },
    /// Begin a keyboard interactive exchange.
    KeyboardInteractive {
        /// Language preference.
        language: String,
        /// Comma separated submethod preferences.
        submethods: String,
    },
    /// A method interpreted by the caller: one this module does not know,
    /// or one the server does not run, whose fields it never reads
    /// ([`Request::read`]).
    Other {
        /// Method name, as the server read it.
        name: Vec<u8>,
        /// Method specific fields, as the client sent them.
        data: Vec<u8>,
    },
}

impl std::fmt::Debug for Request {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Request")
            .field("user", &format_args!("{}", self.user.escape_ascii()))
            .field("service", &format_args!("{}", self.service.escape_ascii()))
            .field(
                "method",
                &format_args!("{}", self.method.name().escape_ascii()),
            )
            .finish_non_exhaustive()
    }
}

impl Method {
    /// Wire method name.
    pub fn name(&self) -> &[u8] {
        match self {
            Self::None => b"none",
            Self::Password { .. } => b"password",
            Self::PublicKey { host_key: None, .. } => b"publickey",
            Self::PublicKey {
                host_key: Some(_), ..
            } => HOSTBOUND.as_bytes(),
            Self::KeyboardInteractive { .. } => b"keyboard-interactive",
            Self::Other { name, .. } => name,
        }
    }
}

fictionet::heap_of! { Request { user, service, method } }

impl Heap for Method {
    fn heap(&self) -> usize {
        match self {
            Self::None => 0,
            Self::Password {
                password,
                new_password,
            } => password.heap() + new_password.heap(),
            Self::PublicKey {
                algorithm,
                key,
                host_key,
                flag: _,
                signature,
            } => algorithm.heap() + key.heap() + host_key.heap() + signature.heap(),
            Self::KeyboardInteractive {
                language,
                submethods,
            } => language.heap() + submethods.heap(),
            Self::Other { name, data } => name.heap() + data.heap(),
        }
    }
}

/// Each field, the method's name among them while it is read, is a copy
/// of distinct bytes of the payload, made whole: together at most the
/// payload's length.
impl HeapBound for Request {
    fn most_heap(len: usize) -> usize {
        len
    }
}

impl Wire for Request {
    type ParseError = Error;
    type WriteError = Error;

    /// The request as RFC 4252 reads it: the service and the method are
    /// names, and every method this module knows is read by its fields.
    fn parse(payload: &[u8]) -> Result<Self, Error> {
        let (head, fields) = Head::split(payload)?;
        if !is_name_field(head.service) || !is_name_field(head.method) {
            return Err(Error::Name);
        }
        Self::read_with(head, fields, true, Strings::Rfc4251, None)
    }

    /// The request as RFC 4252 writes it. A service or method name that
    /// is not a name, a method this module knows held as
    /// [`Method::Other`], or a signature flag that says otherwise than
    /// the signature, is refused, so the bytes parse back to the request;
    /// [`read_payload`](Request::read_payload) writes any.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let mut w = Payload::new(out, 50)?;
        if !is_name_field(&self.service)
            || !is_name_field(self.method.name())
            || matches!(&self.method, Method::Other { name, .. } if known(name))
            || matches!(&self.method, Method::PublicKey { flag, signature, .. }
                if (*flag != 0) != signature.is_some())
        {
            return Err(Error::Unwritable);
        }
        self.put(&mut w)?;
        w.finish();
        Ok(())
    }
}

/// Whether `name` is a method this module reads by its fields.
fn known(name: &[u8]) -> bool {
    matches!(
        name,
        b"none" | b"password" | b"publickey" | b"keyboard-interactive"
    ) || name == HOSTBOUND.as_bytes()
}

/// Whether a field is a name (RFC 4251 section 6), as RFC 4252 has the
/// service and the method be.
fn is_name_field(field: &[u8]) -> bool {
    field.len() <= MAX_NAME && super::is_name(field)
}

impl Request {
    /// The request whose head the server read as `head`, with the
    /// method's `fields` after it. A method this module knows that the
    /// server `runs` is read by its fields, which must end the payload.
    /// Any other method is held as [`Method::Other`], its
    /// fields kept as they came and never read, as RFC 4252 section 5
    /// lets a server fail a method it does not support. So is a
    /// `publickey` request whose algorithm, read as `strings` reads names,
    /// is not one of [`SIGNATURE_ALGORITHMS`], or whose key the server's
    /// `keys` do not read as a key of that algorithm: RFC 4252 section 7
    /// has the server simply reject it, and it is read no further than the
    /// key (and the host key, for one bound to it).
    pub fn read(
        head: Head<'_>,
        fields: &[u8],
        runs: bool,
        strings: Strings,
        keys: &dyn KeyBlobs,
    ) -> Result<Self, Error> {
        Self::read_with(head, fields, runs, strings, Some(keys))
    }

    /// [`read`](Self::read), or with no `keys` every `publickey` request
    /// read whole, as the codec reads them.
    fn read_with(
        head: Head<'_>,
        fields: &[u8],
        runs: bool,
        strings: Strings,
        keys: Option<&dyn KeyBlobs>,
    ) -> Result<Self, Error> {
        let mut r = Reader::new(fields);
        let method_name = head.method;
        let unread = || Method::Other {
            name: method_name.to_vec(),
            data: fields.to_vec(),
        };
        let method = match method_name {
            b"none" if runs => Method::None,
            b"password" if runs => {
                let change = r.boolean()?;
                Method::Password {
                    password: r.string_as(strings)?.to_vec(),
                    new_password: if change {
                        Some(r.string_as(strings)?.to_vec())
                    } else {
                        None
                    },
                }
            }
            b"publickey" if runs => match public_key(&mut r, false, strings, keys)? {
                Some(method) => method,
                None => {
                    r = Reader::new(&[]);
                    unread()
                }
            },
            _ if runs && method_name == HOSTBOUND.as_bytes() => {
                match public_key(&mut r, true, strings, keys)? {
                    Some(method) => method,
                    None => {
                        r = Reader::new(&[]);
                        unread()
                    }
                }
            }
            b"keyboard-interactive" if runs => Method::KeyboardInteractive {
                language: r.text(MAX_PAYLOAD)?,
                submethods: r.text(MAX_PAYLOAD)?,
            },
            _ => Method::Other {
                name: method_name.to_vec(),
                data: rest(&mut r),
            },
        };
        r.finish()?;
        Ok(Self {
            user: head.user.to_vec(),
            service: head.service.to_vec(),
            method,
        })
    }

    /// The host key a `publickey-hostbound-v00@openssh.com` request
    /// names, whether its key was read whole or held unread as
    /// [`Method::Other`] (OpenSSH's `userauth_pubkey` reads it, and ends
    /// the connection for another server's, before it looks at the
    /// algorithm). `None` for any other request, or one whose fields end
    /// before it.
    pub fn bound_host_key(&self) -> Option<&[u8]> {
        match &self.method {
            Method::PublicKey { host_key, .. } => host_key.as_deref(),
            Method::Other { name, data } if name == HOSTBOUND.as_bytes() => {
                let mut r = Reader::new(data);
                r.byte().ok()?;
                r.string().ok()?;
                r.string().ok()?;
                r.string().ok()
            }
            _ => None,
        }
    }

    /// The payload as the server read the request: each field as the
    /// request holds it, with no rule on names and no limit on length, so
    /// a method held as [`Method::Other`] comes back with its fields as
    /// the client sent them.
    pub fn read_payload(&self) -> Result<Vec<u8>, Error> {
        let mut out = Vec::new();
        let mut w = Payload::read_back(&mut out, 50)?;
        self.put(&mut w)?;
        w.finish();
        Ok(out)
    }

    /// What a `publickey` request's signature is over (RFC 4252 section
    /// 7): the session identifier, then `user`, then the request's other
    /// fields as the server read them, up to the signature, with the flag
    /// that says one follows as sent. For a request read as RFC 4251 has
    /// strings, these are the bytes the client sent; for one whose strings
    /// were read as C strings, they are the fields without the NULs
    /// dropped, as OpenSSH's `userauth_pubkey` puts them back together.
    fn signed_data(&self, session_id: &[u8], user: &[u8]) -> Result<Vec<u8>, Error> {
        let Method::PublicKey {
            algorithm,
            key,
            host_key,
            flag,
            ..
        } = &self.method
        else {
            return Err(Error::Unwritable);
        };
        let mut out = Vec::new();
        out.extend_from_slice(&(session_id.len() as u32).to_be_bytes());
        out.extend_from_slice(session_id);
        let mut w = Payload::read_back(&mut out, 50)?;
        w.string(user)?;
        w.string(&self.service)?;
        w.string(self.method.name())?;
        w.byte(*flag)?;
        w.string(algorithm.as_bytes())?;
        w.string(key)?;
        if let Some(host_key) = host_key {
            w.string(host_key)?;
        }
        w.finish();
        Ok(out)
    }

    /// Writes the fields after the message number.
    fn put(&self, w: &mut Payload<'_>) -> Result<(), Error> {
        w.string(&self.user)?;
        w.string(&self.service)?;
        w.string(self.method.name())?;
        match &self.method {
            Method::None => (),
            Method::Password {
                password,
                new_password,
            } => {
                w.byte(u8::from(new_password.is_some()))?;
                w.string(password)?;
                if let Some(password) = new_password {
                    w.string(password)?;
                }
            }
            Method::PublicKey {
                algorithm,
                key,
                host_key,
                flag,
                signature,
            } => {
                w.byte(*flag)?;
                w.name(algorithm)?;
                w.string(key)?;
                if let Some(host_key) = host_key {
                    w.string(host_key)?;
                }
                if let Some(signature) = signature {
                    w.string(signature)?;
                }
            }
            Method::KeyboardInteractive {
                language,
                submethods,
            } => {
                w.string(language.as_bytes())?;
                w.string(submethods.as_bytes())?;
            }
            Method::Other { data, .. } => w.raw(data)?,
        }
        Ok(())
    }
}

/// A `publickey` request's fields, with the host key for one bound to it,
/// its algorithm read as `strings` reads names; `None` once the key is
/// read, for an algorithm this module does not check or a key `keys` do
/// not read as one of it ([`Request::read`]).
fn public_key(
    r: &mut Reader<'_>,
    hostbound: bool,
    strings: Strings,
    keys: Option<&dyn KeyBlobs>,
) -> Result<Option<Method>, Error> {
    let flag = r.byte()?;
    let algorithm = r.name_as(strings)?;
    let key = r.string()?;
    let host_key = if hostbound {
        Some(r.string()?.to_vec())
    } else {
        None
    };
    if let Some(keys) = keys
        && (!SIGNATURE_ALGORITHMS.contains(&algorithm.as_str()) || !fits(&algorithm, keys.key(key)))
    {
        return Ok(None);
    }
    Ok(Some(Method::PublicKey {
        algorithm,
        key: key.to_vec(),
        host_key,
        flag,
        signature: if flag != 0 {
            Some(r.string()?.to_vec())
        } else {
            None
        },
    }))
}

/// Whether `key` is a key of the type `algorithm` signs with.
fn fits(algorithm: &str, key: Option<PublicKey<'_>>) -> bool {
    match key {
        Some(PublicKey::Ed25519(_)) => algorithm == "ssh-ed25519",
        Some(PublicKey::Rsa { .. }) => matches!(algorithm, "rsa-sha2-256" | "rsa-sha2-512"),
        Some(PublicKey::Ecdsa { curve, .. }) => algorithm
            .strip_prefix("ecdsa-sha2-")
            .is_some_and(|name| name.as_bytes() == curve.identifier()),
        None => false,
    }
}

/// The fields an authentication request starts with, read before the
/// method's own (RFC 4252 section 5): a server checks them first, as
/// OpenSSH's `input_userauth_request` does, before it reads further.
/// Each is the string as the client sent it; the server reads them its
/// own way before it reads the request ([`Request::read`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Head<'a> {
    /// The user name.
    pub user: &'a [u8],
    /// The service the client would start once authenticated.
    pub service: &'a [u8],
    /// The method's name.
    pub method: &'a [u8],
}

impl<'a> Head<'a> {
    /// Splits a USERAUTH_REQUEST payload into its head and the method's
    /// fields after it, borrowing from it: nothing is allocated, and no
    /// rule is put on the three strings. The payload is as long as the
    /// transport that read it allows.
    pub fn split(payload: &'a [u8]) -> Result<(Self, &'a [u8]), Error> {
        let (&number, fields) = payload.split_first().ok_or(Error::Empty)?;
        if number != 50 {
            return Err(Error::Unwritable);
        }
        let mut r = Reader::new(fields);
        let head = Self {
            user: r.string()?,
            service: r.string()?,
            method: r.string()?,
        };
        Ok((head, r.remaining()))
    }
}

impl Request {
    /// The most [`verify_public_key`](Self::verify_public_key) allocates
    /// for a request of `raw` bytes and a session identifier of
    /// `session_id` bytes, all of it freed before it returns: the signed
    /// data (the identifier and the fields as read, no longer than the
    /// request), and the signature padded to the modulus, which lies
    /// within the request. What `ring` allocates to check an RSA signature
    /// is its own.
    pub fn most_verify_heap(raw: usize, session_id: usize) -> usize {
        (4 + session_id + raw) + raw
    }

    /// Verify a proof by one of [`SIGNATURE_ALGORITHMS`] over the session
    /// identifier, `user` and the request's other fields as the server
    /// read them, up to the signature ([`signed_data`](Self::signed_data)),
    /// which for a host-bound request include the host key. The user is
    /// the one the server holds the client to: the first request's, as
    /// OpenSSH's `userauth_pubkey` signs over the user and style the first
    /// request gave. The key and the signature are read as `keys` read
    /// them. A probe, an unsupported algorithm, a key or signature blob
    /// `keys` refuse, or an invalid signature returns false. Whether a
    /// host-bound request names the right host key, and authorization,
    /// remain the caller's decisions.
    pub fn verify_public_key(
        &self,
        session_id: &[u8],
        user: &[u8],
        keys: &dyn KeyBlobs,
    ) -> Result<bool, Error> {
        let Method::PublicKey {
            algorithm,
            key,
            signature: Some(signature),
            ..
        } = &self.method
        else {
            return Ok(false);
        };
        if !SIGNATURE_ALGORITHMS.contains(&algorithm.as_str()) {
            return Ok(false);
        }
        let (Some(key), Some(signature)) = (keys.key(key), keys.signature(signature, algorithm))
        else {
            return Ok(false);
        };
        if !fits(algorithm, Some(key)) || session_id.len() > MAX_PAYLOAD {
            return Ok(false);
        }
        let signed = self.signed_data(session_id, user)?;
        Ok(match (key, signature) {
            (PublicKey::Ed25519(key), UserSignature::Ed25519(signature)) => {
                ring::signature::UnparsedPublicKey::new(&ring::signature::ED25519, key)
                    .verify(&signed, signature)
                    .is_ok()
            }
            (PublicKey::Ecdsa { curve, point }, UserSignature::Ecdsa { r, s }) => {
                verify_ecdsa(curve, point, r, s, &signed)
            }
            (PublicKey::Rsa { e, n }, UserSignature::Rsa(signature)) => {
                let parameters = if algorithm == "rsa-sha2-256" {
                    &ring::signature::RSA_PKCS1_2048_8192_SHA256
                } else {
                    &ring::signature::RSA_PKCS1_2048_8192_SHA512
                };
                if e.is_empty() || signature.len() > n.len() {
                    return Ok(false);
                }
                let mut padded = vec![0; n.len()];
                padded[n.len() - signature.len()..].copy_from_slice(signature);
                ring::signature::RsaPublicKeyComponents { n, e }
                    .verify(parameters, &signed, &padded)
                    .is_ok()
            }
            _ => false,
        })
    }
}

/// Whether `r` and `s`, integers with no leading zero bytes, are an
/// ECDSA signature of `signed` by the point `point` on `curve` (RFC 5656
/// section 3.1.2), each curve with its own hash: SHA-256, SHA-384 or
/// SHA-512.
fn verify_ecdsa(curve: Curve, point: &[u8], r: &[u8], s: &[u8], signed: &[u8]) -> bool {
    use p256::ecdsa::signature::Verifier;
    /// A scalar as `len` big-endian bytes: no more bytes than the
    /// curve's.
    fn scalar(bytes: &[u8], len: usize, out: &mut [u8]) -> bool {
        if bytes.len() > len {
            return false;
        }
        out[len - bytes.len()..].copy_from_slice(bytes);
        true
    }
    let mut raw = [0u8; 132];
    macro_rules! verify {
        ($curve:ident, $len:expr) => {{
            if !(scalar(r, $len, &mut raw[..$len]) && scalar(s, $len, &mut raw[$len..2 * $len])) {
                return false;
            }
            let (Ok(key), Ok(signature)) = (
                $curve::ecdsa::VerifyingKey::from_sec1_bytes(point),
                $curve::ecdsa::Signature::from_slice(&raw[..2 * $len]),
            ) else {
                return false;
            };
            key.verify(signed, &signature).is_ok()
        }};
    }
    match curve {
        Curve::P256 => verify!(p256, 32),
        Curve::P384 => verify!(p384, 48),
        Curve::P521 => verify!(p521, 66),
    }
}

/// One keyboard interactive prompt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prompt {
    /// Text shown to the user.
    pub text: String,
    /// Whether input may be shown while typed.
    pub echo: bool,
}

/// Authentication messages. Response values intentionally have no Debug
/// implementation because keyboard responses can contain secrets.
#[derive(Clone, PartialEq, Eq)]
pub enum Message {
    /// Client credentials.
    Request(Request),
    /// Remaining methods and whether an earlier factor succeeded.
    Failure {
        /// Methods still available.
        methods: Vec<String>,
        /// Whether a factor has succeeded but more are required.
        partial_success: bool,
    },
    /// Authentication completed.
    Success,
    /// Text displayed before authentication completes.
    Banner {
        /// Banner text.
        message: String,
        /// Language tag.
        language: String,
    },
    /// The server will accept a signed proof for this key.
    PublicKeyOk {
        /// Signature algorithm.
        algorithm: String,
        /// Public key blob.
        key: Vec<u8>,
    },
    /// The current password must be changed.
    PasswordChange {
        /// Instruction shown to the user.
        prompt: String,
        /// Language tag.
        language: String,
    },
    /// A keyboard interactive challenge.
    InfoRequest {
        /// Challenge title.
        name: String,
        /// Instructions shown before the prompts.
        instruction: String,
        /// Language tag.
        language: String,
        /// Ordered prompts.
        prompts: Vec<Prompt>,
    },
    /// Ordered keyboard interactive answers.
    InfoResponse(Vec<Vec<u8>>),
}

impl Message {
    /// Decode with the active authentication method, resolving message sixty.
    pub fn parse_with_method(payload: &[u8], method: &str) -> Result<Self, Error> {
        let mut r = reader(payload)?;
        let message = match r.byte()? {
            50 => return Request::parse(payload).map(Self::Request),
            51 => Self::Failure {
                methods: r.name_list(MAX_PAYLOAD)?,
                partial_success: r.boolean()?,
            },
            52 => Self::Success,
            53 => Self::Banner {
                message: r.text(MAX_PAYLOAD)?,
                language: r.text(MAX_PAYLOAD)?,
            },
            60 => match method {
                "publickey" => Self::PublicKeyOk {
                    algorithm: name(&mut r)?,
                    key: r.string()?.to_vec(),
                },
                "password" => Self::PasswordChange {
                    prompt: r.text(MAX_PAYLOAD)?,
                    language: r.text(MAX_PAYLOAD)?,
                },
                "keyboard-interactive" => {
                    let name = r.text(MAX_PAYLOAD)?;
                    let instruction = r.text(MAX_PAYLOAD)?;
                    let language = r.text(MAX_PAYLOAD)?;
                    let count = r.uint32()? as usize;
                    if count > r.remaining().len() / 5 {
                        return Err(Error::Truncated);
                    }
                    let mut prompts = Vec::with_capacity(count);
                    for _ in 0..count {
                        prompts.push(Prompt {
                            text: r.text(MAX_PAYLOAD)?,
                            echo: r.boolean()?,
                        });
                    }
                    Self::InfoRequest {
                        name,
                        instruction,
                        language,
                        prompts,
                    }
                }
                _ => return Err(Error::Unwritable),
            },
            61 => {
                let count = r.uint32()? as usize;
                if count > r.remaining().len() / 4 {
                    return Err(Error::Truncated);
                }
                let mut responses = Vec::with_capacity(count);
                for _ in 0..count {
                    responses.push(r.string()?.to_vec());
                }
                Self::InfoResponse(responses)
            }
            _ => return Err(Error::Unwritable),
        };
        r.finish()?;
        Ok(message)
    }
}

fictionet::heap_of! { Prompt { text, echo } }

impl Heap for Message {
    fn heap(&self) -> usize {
        match self {
            Self::Request(request) => request.heap(),
            Self::Failure {
                methods,
                partial_success: _,
            } => methods.heap(),
            Self::Success => 0,
            Self::Banner { message, language }
            | Self::PasswordChange {
                prompt: message,
                language,
            } => message.heap() + language.heap(),
            Self::PublicKeyOk { algorithm, key } => algorithm.heap() + key.heap(),
            Self::InfoRequest {
                name,
                instruction,
                language,
                prompts,
            } => name.heap() + instruction.heap() + language.heap() + prompts.heap(),
            Self::InfoResponse(responses) => responses.heap(),
        }
    }
}

/// A message parsed as [`Message::parse`] parses it. Its strings copy
/// distinct bytes of the payload, made whole: at most the payload's
/// length. A FAILURE's name-list also has places for its names, each
/// taking at least two bytes, in a vector grown by pushes; a challenge
/// or its answers have places for their prompts or answers, at most one
/// per five or four bytes left, allocated for exactly their count.
impl HeapBound for Message {
    fn most_heap(len: usize) -> usize {
        len + most_list_places::<String>(len + 1, 2)
            .max(len / 5 * size_of::<Prompt>())
            .max(len / 4 * size_of::<Vec<u8>>())
    }
    fn most_heap_of(payload: &[u8]) -> usize {
        let len = payload.len();
        match payload.first() {
            Some(51) => len + most_list_places::<String>(len + 1, 2),
            Some(52) => 0,
            Some(60) => len + len / 5 * size_of::<Prompt>(),
            Some(61) => len + len / 4 * size_of::<Vec<u8>>(),
            _ => len,
        }
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Decode with keyboard interactive as the context for message sixty.
    fn parse(payload: &[u8]) -> Result<Self, Error> {
        Self::parse_with_method(payload, "keyboard-interactive")
    }

    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let number = match self {
            Self::Request(request) => return request.write(out),
            Self::Failure {
                methods,
                partial_success,
            } => return write_failure(methods.iter().map(String::as_str), *partial_success, out),
            Self::Success => 52,
            Self::Banner { .. } => 53,
            Self::PublicKeyOk { .. } | Self::PasswordChange { .. } | Self::InfoRequest { .. } => 60,
            Self::InfoResponse(_) => 61,
        };
        let mut w = Payload::new(out, number)?;
        match self {
            Self::Request(_) | Self::Failure { .. } => unreachable!(),
            Self::Success => (),
            Self::Banner { message, language } => {
                w.string(message.as_bytes())?;
                w.string(language.as_bytes())?;
            }
            Self::PublicKeyOk { algorithm, key } => {
                w.name(algorithm)?;
                w.string(key)?;
            }
            Self::PasswordChange { prompt, language } => {
                w.string(prompt.as_bytes())?;
                w.string(language.as_bytes())?;
            }
            Self::InfoRequest {
                name,
                instruction,
                language,
                prompts,
            } => {
                w.string(name.as_bytes())?;
                w.string(instruction.as_bytes())?;
                w.string(language.as_bytes())?;
                w.count(prompts.len(), 5)?;
                for prompt in prompts {
                    w.string(prompt.text.as_bytes())?;
                    w.byte(u8::from(prompt.echo))?;
                }
            }
            Self::InfoResponse(responses) => {
                w.count(responses.len(), 4)?;
                for response in responses {
                    w.string(response)?;
                }
            }
        }
        w.finish();
        Ok(())
    }
}

/// A reader over a payload as long as the transport that read it allows
/// ([`super::transport::Limits`]).
pub(super) fn reader(payload: &[u8]) -> Result<Reader<'_>, Error> {
    if payload.is_empty() {
        return Err(Error::Empty);
    }
    Ok(Reader::new(payload))
}

pub(super) fn name(r: &mut Reader<'_>) -> Result<String, Error> {
    let name = r.text(MAX_NAME)?;
    if !super::is_name(name.as_bytes()) {
        return Err(Error::Name);
    }
    Ok(name)
}

pub(super) fn rest(r: &mut Reader<'_>) -> Vec<u8> {
    let data = r.remaining().to_vec();
    *r = Reader::new(&[]);
    data
}

/// Appends one FAILURE (51) naming `methods`, as [`Message::Failure`]
/// writes it, from names it does not own, so a caller that names its
/// methods by static strings writes it into its own room without building
/// a vector of strings first. `out` is unchanged on error.
pub fn write_failure<'a>(
    methods: impl Iterator<Item = &'a str> + Clone,
    partial_success: bool,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    let mut size = 0usize;
    for method in methods.clone() {
        if !super::is_name(method.as_bytes()) {
            return Err(Error::Unwritable);
        }
        size = size
            .checked_add(method.len() + 1)
            .ok_or(Error::Unwritable)?;
        if size > MAX_PAYLOAD {
            return Err(Error::Unwritable);
        }
    }
    let mut w = Payload::new(out, 51)?;
    // The names and the commas between them.
    w.uint32(size.saturating_sub(1) as u32)?;
    for (i, method) in methods.enumerate() {
        if i > 0 {
            w.byte(b',')?;
        }
        w.raw(method.as_bytes())?;
    }
    w.byte(u8::from(partial_success))?;
    w.finish();
    Ok(())
}

/// A payload written in place at the end of `out`: at most
/// [`MAX_PAYLOAD`] bytes of it, its names checked, or for
/// [`read_back`](Self::read_back) what a server read, of any length and
/// with no rule on names. Dropped before
/// [`finish`](Self::finish), as on an error, it takes back what it wrote,
/// so `out` is unchanged.
pub(super) struct Payload<'a> {
    out: &'a mut Vec<u8>,
    start: usize,
    /// The most it holds, or `None` when it writes back what was read.
    limit: Option<usize>,
    finished: bool,
}

impl Drop for Payload<'_> {
    fn drop(&mut self) {
        if !self.finished {
            self.out.truncate(self.start);
        }
    }
}

impl<'a> Payload<'a> {
    pub(super) fn new(out: &'a mut Vec<u8>, number: u8) -> Result<Self, Error> {
        Self::within(out, number, Some(MAX_PAYLOAD))
    }
    /// A payload of any length, each string's within a `uint32`, whose
    /// names are written as they are.
    pub(super) fn read_back(out: &'a mut Vec<u8>, number: u8) -> Result<Self, Error> {
        Self::within(out, number, None)
    }
    fn within(out: &'a mut Vec<u8>, number: u8, limit: Option<usize>) -> Result<Self, Error> {
        let start = out.len();
        let mut payload = Self {
            out,
            start,
            limit,
            finished: false,
        };
        payload.byte(number)?;
        Ok(payload)
    }
    pub(super) fn raw(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let limit = self.limit.unwrap_or(usize::MAX);
        if bytes.len() > limit - (self.out.len() - self.start) {
            return Err(Error::Unwritable);
        }
        self.out
            .try_reserve_exact(bytes.len())
            .map_err(|_| Error::Unwritable)?;
        self.out.extend_from_slice(bytes);
        Ok(())
    }
    pub(super) fn byte(&mut self, byte: u8) -> Result<(), Error> {
        self.raw(&[byte])
    }
    pub(super) fn uint32(&mut self, value: u32) -> Result<(), Error> {
        self.raw(&value.to_be_bytes())
    }
    pub(super) fn string(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let length = u32::try_from(bytes.len()).map_err(|_| Error::Unwritable)?;
        if bytes.len() > self.limit.unwrap_or(usize::MAX) {
            return Err(Error::Unwritable);
        }
        self.uint32(length)?;
        self.raw(bytes)
    }
    pub(super) fn name(&mut self, name: &str) -> Result<(), Error> {
        if self.limit.is_some() && !super::is_name(name.as_bytes()) {
            return Err(Error::Unwritable);
        }
        self.string(name.as_bytes())
    }
    pub(super) fn count(&mut self, count: usize, minimum_size: usize) -> Result<(), Error> {
        if count > self.limit.unwrap_or(usize::MAX) / minimum_size {
            return Err(Error::Unwritable);
        }
        self.uint32(count as u32)
    }
    /// Keeps what was written.
    pub(super) fn finish(mut self) {
        self.finished = true;
    }
}

