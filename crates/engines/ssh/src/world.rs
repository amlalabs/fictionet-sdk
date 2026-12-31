//! What the engine asks of the world, as generic traits (no dynamic dispatch).
//!
//! Cryptography (hashing, signing, Diffie-Hellman, key derivation, random
//! draws) and the codec's measurements are the world's. So are the trusted
//! local policies. Random draws are numbered: the engine counts them, and the
//! world gives one value for each number, the same one every time it is asked.

use crate::ring::Ordered;
use crate::types::{ChanReq, ChanType, Ident, KexInit, Method, Msg, Negotiated, TerminalMode};

/// The world's owned bytes: in practice a range of a buffer the adapter
/// filled, shared by cloning the handle, never by copying octets.
pub trait Bytes: Clone + AsRef<[u8]> {
    /// No bytes.
    fn empty() -> Self;
    /// The bytes from `start` up to `until` of these, sharing storage.
    /// Callers keep `start <= until <= self.as_ref().len()`.
    fn part(&self, start: usize, until: usize) -> Self;
}

/// RFC 4253 section 8: the two Diffie-Hellman groups (`Ssh.dhGroupOf`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Group {
    /// "diffie-hellman-group1-sha1": Oakley group 2.
    One,
    /// "diffie-hellman-group14-sha1" and "diffie-hellman-group14-sha256":
    /// Oakley group 14.
    Fourteen,
}

/// The hash a key exchange method names, for its exchange hash and its key
/// derivation (RFC 4253 sections 7.2, 8; RFC 8268 section 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HashAlg {
    /// SHA-1 (FIPS 180-4), 20 octets.
    Sha1,
    /// SHA-256 (FIPS 180-4), 32 octets.
    Sha256,
}

/// The Diffie-Hellman key exchange methods the engine runs (RFC 4253 sections
/// 8.1, 8.2; RFC 9142 section 3.2.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kex {
    /// "diffie-hellman-group1-sha1".
    Group1Sha1,
    /// "diffie-hellman-group14-sha1".
    Group14Sha1,
    /// "diffie-hellman-group14-sha256".
    Group14Sha256,
}

impl Kex {
    /// The method's group.
    pub fn group(self) -> Group {
        match self {
            Kex::Group1Sha1 => Group::One,
            Kex::Group14Sha1 => Group::Fourteen,
            Kex::Group14Sha256 => Group::Fourteen,
        }
    }

    /// The method's hash.
    pub fn hash(self) -> HashAlg {
        match self {
            Kex::Group1Sha1 => HashAlg::Sha1,
            Kex::Group14Sha1 => HashAlg::Sha1,
            Kex::Group14Sha256 => HashAlg::Sha256,
        }
    }
}

/// RFC 4253 sections 7.2, 8 and RFC 4252 sections 7, 9: one typed field of a
/// hashed or signed concatenation.
#[derive(Clone)]
pub enum Field<B, N> {
    Str(B),
    Mpint(N),
    Byte(u8),
    Raw(B),
    /// A constant method name as a string field.
    Name(Method),
}

/// A forwarding: an address and port.
#[derive(Clone)]
pub struct Forward<B> {
    pub address: B,
    pub port: u32,
}

/// The configuration's services.
pub trait World<B> {
    /// A multiple-precision integer (the value of an `mpint`).
    type Num;
    /// The keys one exchange derived for both directions, with the
    /// algorithms negotiated for them. Cloning it shares them.
    type Material;

    // Identification (RFC 4253 section 4.2).

    /// The server's identification.
    fn identification(&self) -> Ident<B>;
    /// Whether the client's identification `v` keeps the rules of RFC 4253
    /// section 4.2.
    fn ident_valid(&self, v: &Ident<B>) -> bool;
    /// The identification line without its CR LF, for the exchange hash.
    fn ident_body(&self, v: &Ident<B>) -> B;

    // Key exchange (RFC 4253 sections 7, 8).

    /// The algorithm lists offered in an epoch. The first lists are chosen at
    /// identification, before any packet can leave. Later lists are chosen
    /// when each rekey begins.
    fn offer(&self, epoch: u64) -> KexInit<B>;
    /// A fresh random cookie of 16 octets, for draw `draw` of this connection.
    fn cookie(&self, draw: u64) -> B;
    /// The encoded KEXINIT payload.
    fn kex_payload(&self, k: &KexInit<B>) -> B;
    /// The host key blob for an algorithm in an epoch.
    fn host_key(&self, epoch: u64, alg: &B) -> B;
    /// The server's public value `2^y mod p`: `p` is the group's prime and `y`
    /// the secret random exponent of draw `draw`.
    fn dh_public(&self, group: Group, draw: u64) -> Self::Num;
    /// The shared secret `e^y mod p`, with the same `y`.
    fn dh_shared(&self, group: Group, draw: u64, e: &Self::Num) -> Self::Num;
    /// Whether `1 < x < p - 1` (RFC 8268 section 4, amending RFC 4253 section 8).
    fn dh_in_range(&self, group: Group, x: &Self::Num) -> bool;
    /// The hash by `alg` of the fields, each in its wire encoding, one after
    /// the other.
    fn hash(&self, alg: HashAlg, fields: &[Field<B, Self::Num>]) -> B;
    /// The signature blob over the exchange hash `h`, by algorithm `alg` and
    /// the private key of the host key blob `key`.
    fn sign(&self, alg: &B, key: &B, h: &B) -> B;
    /// The keys of RFC 4253 section 7.2, derived with the exchange's hash
    /// `alg`.
    fn material(
        &self,
        alg: HashAlg,
        n: &Negotiated<B>,
        k: &Self::Num,
        h: &B,
        sid: &B,
    ) -> Self::Material;
    /// A copy of a number.
    fn clone_num(&self, n: &Self::Num) -> Self::Num;
    /// A second handle to a material.
    fn clone_material(&self, m: &Self::Material) -> Self::Material;
    /// The algorithms the material was derived for.
    fn negotiated(&self, m: &Self::Material) -> Negotiated<B>;

    // Authentication (RFC 4252).

    /// Whether `sig` is a signature by algorithm `alg` and the key blob `key`
    /// over the fields, each in its wire encoding, one after the other.
    fn verify(&self, alg: &B, key: &B, fields: &[Field<B, Self::Num>], sig: &B) -> bool;
    /// Whether a client may log in to `service` (RFC 4252 section 5).
    fn service_available(&self, service: &B) -> bool;
    /// The plans by which `user` may log in to `service`: the user logs in
    /// when every method of one plan is completed, one that is listed twice,
    /// twice.
    ///
    /// Each public key and host key counts once, whatever the signature
    /// algorithm, so `[Publickey, Publickey]` asks for two different keys.
    /// Keys are compared by their blob. An account has one password, so
    /// `[Password, Password]` asks for the same one twice and is no stronger
    /// than `[Password]`.
    fn plans(&self, user: &B, service: &B) -> &[alloc::vec::Vec<Method>];
    /// The name of the account that a client means by `user`. Every other
    /// question about a user, here and in [`Accounts`], is asked with this
    /// name, and [`Notice::Authenticated`] gives it.
    ///
    /// [`Notice::Authenticated`]: crate::Notice::Authenticated
    fn normalize_user(&self, user: &B) -> B;
    /// The form in which `password` is compared and stored (RFC 4252 section
    /// 8).
    fn normalize_password(&self, password: &B) -> B;
    /// Whether a user may choose `password`, normalized, as the new one.
    fn password_acceptable(&self, password: &B) -> bool;
    /// Whether a client may change a password (RFC 4252 section 8).
    fn password_change_supported(&self) -> bool;
    /// Whether a client's host may vouch for its user (RFC 4252 section 9).
    fn hostbased_supported(&self) -> bool;
    /// Whether `key`, a key for algorithm `alg`, is a host key of the client
    /// host `host`.
    fn host_key_belongs(&self, alg: &B, key: &B, host: &B) -> bool;
    /// Whether `client_user` on the client host `host` may log in as `user`.
    fn host_login_allowed(&self, user: &B, host: &B, client_user: &B) -> bool;
    /// Whether the connection comes from an address of `host`. Asked only when
    /// `host_address_check_possible`.
    fn host_address_matches(&self, host: &B) -> bool;
    /// Whether the address of the client can be compared with its host's name.
    fn host_address_check_possible(&self) -> bool;
    /// Whether a user's key or a client's host key may sign with algorithm
    /// `alg`.
    fn auth_algorithm(&self, alg: &B) -> bool;
    /// The text that asks a user for a new password.
    fn change_prompt(&self) -> B;

    // Connection (RFC 4254).

    /// The random cookie that the X11 client is given in place of the real
    /// one, for draw `draw` (RFC 4254 section 6.3.1).
    fn fake_x11_cookie(&self, draw: u64) -> B;
    /// Whether the client may ask for `service` with a SERVICE_REQUEST (RFC
    /// 4253 section 10).
    fn transport_service_permitted(&self, service: &B) -> bool;
    /// Whether the application knows channels of this kind. An open of another
    /// kind is refused as an unknown channel type.
    fn supported_channel(&self, kind: &ChanType<B>) -> bool;
    /// Whether `user` may have a channel of this kind, opened by either side.
    fn authorize_open(&self, user: &B, kind: &ChanType<B>) -> bool;
    /// Whether `user` may make this request on a channel. Asked when the
    /// application has accepted it.
    fn authorize_request(&self, user: &B, request: &ChanReq<B>) -> bool;
    /// The modes that a pty-req's string `modes` encodes, in order, without
    /// those the application does not know (RFC 4254 section 8).
    fn terminal_modes(&self, modes: &B) -> alloc::vec::Vec<TerminalMode>;
    /// The text of an always-display DEBUG message, safe to show (RFC 4253
    /// section 11.3; RFC 4251 section 9.2: control characters are removed or
    /// replaced with safe sequences, so the result may be longer than the
    /// text).
    fn filter_display(&self, text: &B) -> B;
    /// Whether a client may set the environment variable `label` (RFC 4254
    /// section 6.4).
    fn environment_allowed(&self, label: &B) -> bool;
    /// Whether variables are set only after the server's privileges are
    /// dropped. Then a client may set every one.
    fn privileges_dropped(&self) -> bool;
    /// Whether signals can be delivered to a program (RFC 4254 section 6.9).
    /// If not, the application is told of one and need not answer.
    fn signals_supported(&self) -> bool;
    /// Whether `user` may have the server listen on `address` and `port` (RFC
    /// 4254 section 7.1; `Ssh.bindScope` says what an address stands for).
    /// Port 0 asks for any free port.
    fn authorize_forward(&self, user: &B, address: &B, port: u32) -> bool;
    /// Whether a listener that was asked for with the address `bound` takes
    /// connections to `address` (`Ssh.bindScope`).
    fn listener_matches(&self, bound: &B, address: &B) -> bool;
    /// Whether `address` and `port` can be listened on beside the listeners in
    /// `granted`. The engine sets no limit to the listeners of a connection. A
    /// program that wants one refuses here.
    fn port_available(&self, granted: &Ordered<Forward<B>>, address: &B, port: u32) -> bool;

    // The codec's measurements (RFC 4253 section 6.1, RFC 4254 section 7.1).

    /// Whether every field of `m` can be encoded and keeps the RFCs' rules.
    fn send_valid(&self, m: &Msg<B, Self::Num>) -> bool;
    /// The octets of `m`'s encoded payload.
    fn encoded_size(&self, m: &Msg<B, Self::Num>) -> u64;
    /// The most octets of payload a packet may have under these sending keys,
    /// or with none before the first exchange.
    fn send_payload_limit(&self, material: &Option<Self::Material>) -> u64;
    /// The data of a REQUEST_SUCCESS that names the port listened on.
    fn bound_port_data(&self, port: u32) -> B;
    /// The port that such data names. `None` if it is not that.
    fn parse_bound_port(&self, data: &B) -> Option<u32>;
}

/// The account store, keyed by normalized user names. The engine changes it
/// only to change a password.
pub trait Accounts<B> {
    /// Whether the user exists.
    fn known(&self, user: &B) -> bool;
    /// Whether the user's password has expired.
    fn expired(&self, user: &B) -> bool;
    /// Whether the user is privileged.
    fn privileged(&self, user: &B) -> bool;
    /// Whether the user's normalized password record is `password`.
    fn password_is(&self, user: &B, password: &B) -> bool;
    /// Whether `(alg, key)` is one of the user's public keys.
    fn key_authorized(&self, user: &B, alg: &B, key: &B) -> bool;
    /// Records a new normalized password and clears expiry.
    fn set_password(&mut self, user: &B, password: B);
}
