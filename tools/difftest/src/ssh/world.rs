//! What the server engine asks of the outside: cryptography, the accounts and
//! the policy of a server with one user.

use std::sync::Arc;

use ed25519_dalek::SigningKey;
use fictionet_engine_ssh::{
    Accounts, ChanReq, ChanType, Field, Forward, Group, HashAlg, Ident, KexInit, Method, Msg,
    Negotiated, Ordered, TerminalMode, World,
};
use fictionet_proto_ssh::ssh::MAX_PAYLOAD;
use num_bigint::BigUint;

use super::buf::Buf;
use super::cipher::{CIPHERS, MACS};
use super::encode;
use super::fields::{Reader, Writer};
use super::keys::{self, Agreed, ED25519, KEXES};

/// The names a server lists, in the order of its preference.
#[derive(Clone)]
pub struct Offer {
    pub kex: Vec<&'static str>,
    pub ciphers: Vec<&'static str>,
    pub macs: Vec<&'static str>,
}

impl Offer {
    /// Everything the harness has, with strict key exchange.
    pub fn all() -> Self {
        Self {
            kex: [&KEXES[..], &["ext-info-s", "kex-strict-s-v00@openssh.com"]].concat(),
            ciphers: CIPHERS.to_vec(),
            macs: MACS.to_vec(),
        }
    }
}

/// The one user, and what the user may log in with.
#[derive(Clone)]
pub struct User {
    pub name: String,
    /// The public keys as SSH writes them.
    pub keys: Vec<Vec<u8>>,
    pub password: Vec<u8>,
    /// Each a list of methods that together let the user in.
    pub plans: Vec<Vec<Method>>,
}

#[derive(Clone)]
pub struct Services {
    pub offer: Offer,
    pub user: User,
    /// What the host key and the secret numbers of the connection are drawn
    /// from.
    pub secret: [u8; 32],
}

/// The keys one exchange gave, and the algorithms they are for.
pub struct Material {
    pub agreed: Agreed,
    pub negotiated: Negotiated<Buf>,
}

impl Services {
    fn draw(&self, what: u8, draw: u64) -> Vec<u8> {
        let from = Writer::default().raw(&self.secret).byte(what);
        keys::hash(HashAlg::Sha256, &from.raw(&draw.to_be_bytes()).0)
    }

    fn host(&self) -> SigningKey {
        SigningKey::from_bytes(&self.draw(b'h', 0).try_into().expect("32 octets"))
    }

    fn exponent(&self, draw: u64) -> [u8; 32] {
        self.draw(b'y', draw).try_into().expect("32 octets")
    }
}

fn names(list: &[&str]) -> Vec<Buf> {
    list.iter().map(|name| Buf::new(name.as_bytes())).collect()
}

fn octets(fields: &[Field<Buf, BigUint>]) -> Vec<u8> {
    let written = Writer::default();
    let write = |to: Writer, field: &Field<Buf, BigUint>| match field {
        Field::Str(value) => to.string(value.as_ref()),
        Field::Mpint(value) => to.mpint(value),
        Field::Byte(value) => to.byte(*value),
        Field::Raw(value) => to.raw(value.as_ref()),
        Field::Name(method) => to.string(encode::method(*method).as_bytes()),
    };
    fields.iter().fold(written, write).0
}

impl World<Buf> for Services {
    type Num = BigUint;
    type Material = Arc<Material>;

    fn identification(&self) -> Ident<Buf> {
        Ident {
            proto: Buf::new(b"2.0"),
            software: Buf::new(b"Fictionet"),
            comments: None,
        }
    }

    /// The adapter has read the line with `fictionet-proto-ssh`.
    fn ident_valid(&self, _: &Ident<Buf>) -> bool {
        true
    }

    fn ident_body(&self, line: &Ident<Buf>) -> Buf {
        let start = Writer::default().raw(b"SSH-").raw(line.proto.as_ref());
        let mut body = start.byte(b'-').raw(line.software.as_ref());
        if let Some(comments) = &line.comments {
            body = body.byte(b' ').raw(comments.as_ref());
        }
        Buf::new(&body.0)
    }

    fn offer(&self, _: u64) -> KexInit<Buf> {
        let (ciphers, macs) = (names(&self.offer.ciphers), names(&self.offer.macs));
        KexInit {
            cookie: Buf::new(&[0; 16]),
            kex: names(&self.offer.kex),
            host_key: vec![Buf::new(ED25519)],
            enc_c2s: ciphers.clone(),
            enc_s2c: ciphers,
            mac_c2s: macs.clone(),
            mac_s2c: macs,
            comp_c2s: names(&["none"]),
            comp_s2c: names(&["none"]),
            lang_c2s: Vec::new(),
            lang_s2c: Vec::new(),
            first_kex_follows: false,
            reserved: 0,
        }
    }

    fn cookie(&self, draw: u64) -> Buf {
        Buf::new(&self.draw(b'c', draw)[..16])
    }

    fn kex_payload(&self, lists: &KexInit<Buf>) -> Buf {
        Buf::new(&encode::kexinit(lists))
    }

    fn host_key(&self, _: u64, _: &Buf) -> Buf {
        Buf::new(&keys::blob(&self.host().verifying_key()))
    }

    fn dh_public(&self, group: Group, draw: u64) -> BigUint {
        keys::public(group, &self.exponent(draw))
    }

    fn dh_shared(&self, group: Group, draw: u64, e: &BigUint) -> BigUint {
        keys::power(group, e, &self.exponent(draw))
    }

    fn dh_in_range(&self, group: Group, x: &BigUint) -> bool {
        *x > BigUint::from(1u8) && *x < keys::prime(group) - 1u8
    }

    fn hash(&self, alg: HashAlg, fields: &[Field<Buf, BigUint>]) -> Buf {
        Buf::new(&keys::hash(alg, &octets(fields)))
    }

    fn sign(&self, _: &Buf, _: &Buf, hash: &Buf) -> Buf {
        Buf::new(&keys::sign(&self.host(), hash.as_ref()))
    }

    fn material(
        &self,
        alg: HashAlg,
        negotiated: &Negotiated<Buf>,
        shared: &BigUint,
        hash: &Buf,
        session: &Buf,
    ) -> Arc<Material> {
        let agreed = Agreed {
            alg,
            shared: shared.clone(),
            hash: hash.as_ref().to_vec(),
            session: session.as_ref().to_vec(),
        };
        let negotiated = negotiated.clone();
        Arc::new(Material { agreed, negotiated })
    }

    fn clone_num(&self, number: &BigUint) -> BigUint {
        number.clone()
    }

    fn clone_material(&self, material: &Arc<Material>) -> Arc<Material> {
        Arc::clone(material)
    }

    fn negotiated(&self, material: &Arc<Material>) -> Negotiated<Buf> {
        material.negotiated.clone()
    }

    fn verify(&self, _: &Buf, key: &Buf, fields: &[Field<Buf, BigUint>], signature: &Buf) -> bool {
        keys::verify(key.as_ref(), &octets(fields), signature.as_ref())
    }

    fn service_available(&self, service: &Buf) -> bool {
        service.as_ref() == b"ssh-connection"
    }

    fn plans(&self, user: &Buf, _: &Buf) -> &[Vec<Method>] {
        if self.user.known(user) {
            &self.user.plans
        } else {
            &[]
        }
    }

    /// Small and capital letters are the same in the user's name.
    fn normalize_user(&self, user: &Buf) -> Buf {
        let name = self.user.name.as_bytes();
        if user.as_ref().eq_ignore_ascii_case(name) {
            Buf::new(name)
        } else {
            user.clone()
        }
    }

    fn normalize_password(&self, password: &Buf) -> Buf {
        password.clone()
    }

    fn password_acceptable(&self, _: &Buf) -> bool {
        false
    }

    fn password_change_supported(&self) -> bool {
        false
    }

    fn hostbased_supported(&self) -> bool {
        false
    }

    fn host_key_belongs(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        false
    }

    fn host_login_allowed(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        false
    }

    fn host_address_matches(&self, _: &Buf) -> bool {
        false
    }

    fn host_address_check_possible(&self) -> bool {
        false
    }

    fn auth_algorithm(&self, alg: &Buf) -> bool {
        alg.as_ref() == ED25519
    }

    fn change_prompt(&self) -> Buf {
        Buf::new(b"")
    }

    fn fake_x11_cookie(&self, draw: u64) -> Buf {
        Buf::new(&self.draw(b'x', draw)[..16])
    }

    fn transport_service_permitted(&self, service: &Buf) -> bool {
        service.as_ref() == b"ssh-userauth"
    }

    fn supported_channel(&self, kind: &ChanType<Buf>) -> bool {
        !matches!(kind, ChanType::Other { .. })
    }

    fn authorize_open(&self, user: &Buf, kind: &ChanType<Buf>) -> bool {
        let refused = matches!(kind, ChanType::X11 { .. } | ChanType::Other { .. });
        self.user.known(user) && !refused
    }

    fn authorize_request(&self, user: &Buf, request: &ChanReq<Buf>) -> bool {
        if !self.user.known(user) {
            return false;
        }
        match request {
            ChanReq::X11Req { .. } => false,
            ChanReq::Subsystem { label } => label.as_ref() == b"sftp",
            _ => true,
        }
    }

    /// RFC 4254 section 8. The programs here have no use for them.
    fn terminal_modes(&self, _: &Buf) -> Vec<TerminalMode> {
        Vec::new()
    }

    fn filter_display(&self, text: &Buf) -> Buf {
        text.clone()
    }

    fn environment_allowed(&self, _: &Buf) -> bool {
        false
    }

    fn privileges_dropped(&self) -> bool {
        false
    }

    fn signals_supported(&self) -> bool {
        true
    }

    fn authorize_forward(&self, user: &Buf, _: &Buf, _: u32) -> bool {
        self.user.known(user)
    }

    fn listener_matches(&self, bound: &Buf, address: &Buf) -> bool {
        bound.as_ref() == address.as_ref()
    }

    /// The machine has one address and no other listeners.
    fn port_available(&self, granted: &Ordered<Forward<Buf>>, _: &Buf, port: u32) -> bool {
        let mut granted = (0..granted.len()).filter_map(|at| granted.get(at));
        granted.all(|forward| forward.port != port)
    }

    /// `encode` writes no other form than the RFCs' own.
    fn send_valid(&self, _: &Msg<Buf, BigUint>) -> bool {
        true
    }

    fn encoded_size(&self, message: &Msg<Buf, BigUint>) -> u64 {
        encode::message(message).len() as u64
    }

    fn send_payload_limit(&self, _: &Option<Arc<Material>>) -> u64 {
        MAX_PAYLOAD as u64
    }

    fn bound_port_data(&self, port: u32) -> Buf {
        Buf::new(&port.to_be_bytes())
    }

    fn parse_bound_port(&self, data: &Buf) -> Option<u32> {
        Reader(data.as_ref()).uint32()
    }
}

impl Accounts<Buf> for User {
    fn known(&self, user: &Buf) -> bool {
        user.as_ref() == self.name.as_bytes()
    }

    fn expired(&self, _: &Buf) -> bool {
        false
    }

    fn privileged(&self, _: &Buf) -> bool {
        false
    }

    fn password_is(&self, _: &Buf, password: &Buf) -> bool {
        password.as_ref() == self.password
    }

    fn key_authorized(&self, _: &Buf, _: &Buf, key: &Buf) -> bool {
        self.keys.iter().any(|own| own == key.as_ref())
    }

    fn set_password(&mut self, _: &Buf, password: Buf) {
        self.password = password.as_ref().to_vec();
    }
}
