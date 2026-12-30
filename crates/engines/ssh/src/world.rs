//! What the engine asks of the world: the spec's `Config` services, as
//! generic traits (no dynamic dispatch). Each method is one spec function;
//! the Lean proofs take its meaning as a contract.
//!
//! Cryptography (hashing, signing, Diffie-Hellman, key derivation, random
//! draws) and the codec's measurements are the world's, as in the spec's
//! `Crypto` and `Codec`. So are the trusted local policies. Random draws are
//! indexed, as the spec's `Crypto.cookie` and `Crypto.exponent` are: the
//! engine counts draws and the world maps a draw to its value.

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
/// derivation (RFC 4253 sections 7.2, 8; RFC 8268 section 3;
/// `SshSpec.HashAlg`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HashAlg {
    /// SHA-1 (FIPS 180-4), 20 octets.
    Sha1,
    /// SHA-256 (FIPS 180-4), 32 octets.
    Sha256,
}

/// The Diffie-Hellman key exchange methods the engine runs (RFC 4253
/// sections 8.1, 8.2; RFC 9142 section 3.2.2; `SshSpec.Kex`).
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
    /// The method's group (`SshSpec.Kex.group`).
    pub fn group(self) -> Group {
        match self {
            Kex::Group1Sha1 => Group::One,
            Kex::Group14Sha1 => Group::Fourteen,
            Kex::Group14Sha256 => Group::Fourteen,
        }
    }

    /// The method's hash (`SshSpec.Kex.hash`).
    pub fn hash(self) -> HashAlg {
        match self {
            Kex::Group1Sha1 => HashAlg::Sha1,
            Kex::Group14Sha1 => HashAlg::Sha1,
            Kex::Group14Sha256 => HashAlg::Sha256,
        }
    }
}

/// RFC 4253 sections 7.2, 8 and RFC 4252 sections 7, 9: one typed field of
/// a hashed or signed concatenation (`SshSpec.Field`).
#[derive(Clone)]
pub enum Field<B, N> {
    Str(B),
    Mpint(N),
    Byte(u8),
    Raw(B),
    /// A constant method name as a string field.
    Name(Method),
}

/// A forwarding: an address and port (`SshSpec.Forward`).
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
    /// `Codec.identificationValid`.
    fn ident_valid(&self, v: &Ident<B>) -> bool;
    /// `Codec.identificationBody`: the line without CR LF.
    fn ident_body(&self, v: &Ident<B>) -> B;

    // Key exchange (RFC 4253 sections 7, 8).

    /// `Config.offer`: the algorithm lists offered in an epoch. The first
    /// lists are chosen at identification, before any packet can leave.
    /// Later lists are chosen when each rekey begins.
    fn offer(&self, epoch: u64) -> KexInit<B>;
    /// `Crypto.cookie`: a fresh 16-byte cookie for draw `draw` of this
    /// connection (`Config.connection`).
    fn cookie(&self, draw: u64) -> B;
    /// `Codec.kexPayload`: the encoded KEXINIT payload.
    fn kex_payload(&self, k: &KexInit<B>) -> B;
    /// `Config.hostKey`: the host key blob for an algorithm in an epoch.
    fn host_key(&self, epoch: u64, alg: &B) -> B;
    /// `Crypto.modPow 2 y p`, with `y = Crypto.exponent connection draw q`.
    fn dh_public(&self, group: Group, draw: u64) -> Self::Num;
    /// `Crypto.modPow e y p`, with the same `y`.
    fn dh_shared(&self, group: Group, draw: u64, e: &Self::Num) -> Self::Num;
    /// Whether `1 < x < p - 1` (RFC 8268 section 4, amending RFC 4253 section 8).
    fn dh_in_range(&self, group: Group, x: &Self::Num) -> bool;
    /// `Crypto.hash alg` of the fields.
    fn hash(&self, alg: HashAlg, fields: &[Field<B, Self::Num>]) -> B;
    /// `Crypto.sign alg key h`.
    fn sign(&self, alg: &B, key: &B, h: &B) -> B;
    /// `SshSpec.deriveMaterial`: the keys of RFC 4253 section 7.2, derived
    /// with the exchange's hash `alg`.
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

    /// `Crypto.verify alg key fields sig`.
    fn verify(&self, alg: &B, key: &B, fields: &[Field<B, Self::Num>], sig: &B) -> bool;
    /// `Config.serviceAvailable`.
    fn service_available(&self, service: &B) -> bool;
    /// `Config.plans user service`: the user logs in when every method of
    /// one plan is completed, one that is listed twice, twice.
    ///
    /// Each public key and host key counts once, whatever the signature
    /// algorithm, so `[Publickey, Publickey]` asks for two different keys.
    /// Keys are compared by their blob. An account has one password, so
    /// `[Password, Password]` asks for the same one twice and is no stronger
    /// than `[Password]`.
    fn plans(&self, user: &B, service: &B) -> &[alloc::vec::Vec<Method>];
    /// `Config.normalizeUser`: the name of the account that a client means by
    /// `user`. Every other question about a user, here and in [`Accounts`],
    /// is asked with this name, and [`Notice::Authenticated`] gives it.
    ///
    /// [`Notice::Authenticated`]: crate::Notice::Authenticated
    fn normalize_user(&self, user: &B) -> B;
    /// `Config.normalizePassword`.
    fn normalize_password(&self, password: &B) -> B;
    /// `Config.passwordAcceptable`.
    fn password_acceptable(&self, password: &B) -> bool;
    /// `Config.passwordChangeSupported`.
    fn password_change_supported(&self) -> bool;
    /// `Config.hostbasedSupported`.
    fn hostbased_supported(&self) -> bool;
    /// `Config.hostKeyBelongs`.
    fn host_key_belongs(&self, alg: &B, key: &B, host: &B) -> bool;
    /// `Config.hostLoginAllowed`.
    fn host_login_allowed(&self, user: &B, host: &B, client_user: &B) -> bool;
    /// `Config.hostAddressMatches`.
    fn host_address_matches(&self, host: &B) -> bool;
    /// `Config.hostAddressCheckPossible`.
    fn host_address_check_possible(&self) -> bool;
    /// `alg ∈ Config.authAlgorithms`.
    fn auth_algorithm(&self, alg: &B) -> bool;
    /// `Config.changePrompt`.
    fn change_prompt(&self) -> B;

    // Connection (RFC 4254).

    /// `Crypto.fakeX11Cookie`.
    fn fake_x11_cookie(&self, draw: u64) -> B;
    /// `Config.transportServicePermitted`.
    fn transport_service_permitted(&self, service: &B) -> bool;
    /// `Config.supportedChannel`.
    fn supported_channel(&self, kind: &ChanType<B>) -> bool;
    /// `Config.authorizeOpen`.
    fn authorize_open(&self, user: &B, kind: &ChanType<B>) -> bool;
    /// `Config.authorizeRequest`.
    fn authorize_request(&self, user: &B, request: &ChanReq<B>) -> bool;
    /// `Codec.terminalModes` of a pty-req's encoded modes, keeping only the
    /// modes `Config.knownTerminalMode` knows, in order (RFC 4254 section
    /// 8: unknown modes are ignored).
    fn terminal_modes(&self, modes: &B) -> alloc::vec::Vec<TerminalMode>;
    /// `Codec.filterDisplay` of an always-display DEBUG message's text
    /// (RFC 4253 section 11.3; RFC 4251 section 9.2: control characters are
    /// removed or replaced with safe sequences, so the result may be longer
    /// than the text).
    fn filter_display(&self, text: &B) -> B;
    /// `Config.environmentAllowed`.
    fn environment_allowed(&self, label: &B) -> bool;
    /// `Config.privilegesDropped`.
    fn privileges_dropped(&self) -> bool;
    /// `Config.signalsSupported`.
    fn signals_supported(&self) -> bool;
    /// `Config.authorizeForward user (Ssh.bindScope address) port`.
    fn authorize_forward(&self, user: &B, address: &B, port: u32) -> bool;
    /// `Config.listenerMatches (Ssh.bindScope bound) address`.
    fn listener_matches(&self, bound: &B, address: &B) -> bool;
    /// `Config.portAvailable` of the granted listeners' scopes and ports,
    /// for the scope of `address` and `port`. The engine sets no limit to
    /// the listeners of a connection. A program that wants one refuses here.
    fn port_available(&self, granted: &Ordered<Forward<B>>, address: &B, port: u32) -> bool;

    // The codec's measurements (RFC 4253 section 6.1, RFC 4254 section 7.1).

    /// `Codec.messageSendValid`.
    fn send_valid(&self, m: &Msg<B, Self::Num>) -> bool;
    /// `Codec.encodedSize`.
    fn encoded_size(&self, m: &Msg<B, Self::Num>) -> u64;
    /// `Codec.sendPayloadLimit`.
    fn send_payload_limit(&self, material: &Option<Self::Material>) -> u64;
    /// `Codec.boundPortData`.
    fn bound_port_data(&self, port: u32) -> B;
    /// `Codec.parseBoundPort`.
    fn parse_bound_port(&self, data: &B) -> Option<u32>;
}

/// The account store (`SshSpec.State.accounts`), keyed by normalized user
/// names. The engine changes it only to change a password.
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
