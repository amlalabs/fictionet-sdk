//! The packets of the scripted client: it encrypts and numbers what it sends,
//! and reads what the server sends, whatever order the script has.

use fictionet_engine_ssh::{Group, HashAlg};
use num_bigint::BigUint;

use super::cipher::{Broken, Protection, TO_CLIENT, TO_SERVER};
use super::fields::{Reader, Writer};
use super::keys::{self, Agreed, KEXES};

/// The most octets in a packet for the client: enough for the largest data that
/// a script lets the server send at once.
const MOST: usize = 1 << 17;

/// The one algorithm of each kind that the client lists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Suite {
    pub kex: &'static str,
    pub cipher: &'static str,
    pub mac: &'static str,
}

impl Suite {
    pub fn group(&self) -> Group {
        if self.kex.contains("group1-") {
            Group::One
        } else {
            Group::Fourteen
        }
    }

    /// Whether the servers like its key exchange best, so that a guess of it
    /// is right.
    pub fn guesses_right(&self) -> bool {
        self.kex == KEXES[0]
    }

    fn hash(&self) -> HashAlg {
        if self.kex.ends_with("sha1") {
            HashAlg::Sha1
        } else {
            HashAlg::Sha256
        }
    }
}

const KEXINIT: u8 = 20;
const NEWKEYS: u8 = 21;
const KEXDH_INIT: u8 = 30;
const KEXDH_REPLY: u8 = 31;

#[allow(
    clippy::struct_excessive_bools,
    reason = "each is a fact of its own about the connection"
)]
pub struct Wire {
    suite: Suite,
    /// The secret of every key exchange of the connection.
    secret: [u8; 32],
    input: Vec<u8>,
    sending: Protection,
    receiving: Protection,
    pub sent: u32,
    received: u32,
    /// The two identifications, without their line ends.
    identifications: [Vec<u8>; 2],
    /// The latest KEXINIT of each side.
    offers: [Vec<u8>; 2],
    /// Both sides offered strict key exchange at first.
    strict: bool,
    /// What each direction's next NEWKEYS puts into use.
    agreed: [Option<Agreed>; 2],
    pub session: Vec<u8>,
    /// A `KEXDH_INIT` has gone out and no answer to it has come.
    pub awaits: bool,
    /// The client is between its KEXINIT and its NEWKEYS.
    pub exchanging: bool,
    /// The server ignores the next packet, as a guess that was wrong.
    pub skipped: bool,
    /// What the client sends is encrypted.
    pub keyed: bool,
    /// The client sent a NEWKEYS out of turn. No text says whether strict key
    /// exchange counts the packets anew then, so the client can send no more.
    pub uncounted: bool,
}

/// Whether `name` is among the key exchange methods of the KEXINIT `offer`.
fn offers(offer: &[u8], name: &str) -> bool {
    let mut fields = Reader(&offer[17..]);
    let names = fields.string().unwrap_or_default();
    (names.split(|&octet| octet == b',')).any(|listed| listed == name.as_bytes())
}

impl Wire {
    /// After the client sent the line `identification`.
    pub fn new(suite: Suite, secret: [u8; 32], identification: &[u8]) -> Self {
        Self {
            suite,
            secret,
            input: Vec::new(),
            sending: Protection::none(),
            receiving: Protection::none(),
            sent: 0,
            received: 0,
            identifications: [identification.trim_ascii_end().to_vec(), Vec::new()],
            offers: [Vec::new(), Vec::new()],
            strict: false,
            agreed: [None, None],
            session: Vec::new(),
            awaits: false,
            exchanging: false,
            skipped: false,
            keyed: false,
            uncounted: false,
        }
    }

    /// The packet with `payload`.
    pub fn seal(&mut self, payload: &[u8]) -> Vec<u8> {
        let packet = self.sending.seal(self.sent, payload);
        self.sent += 1;
        if std::mem::take(&mut self.skipped) {
            return packet;
        }
        match payload[0] {
            // One that comes too early changes nothing, nor does a NEWKEYS
            // when nothing is agreed on.
            KEXINIT if !self.exchanging => {
                self.offers[0] = payload.to_vec();
                self.exchanging = true;
                let follows = payload.iter().nth_back(4) == Some(&1);
                self.skipped = follows && !self.suite.guesses_right();
            }
            KEXDH_INIT => self.awaits = self.exchanging,
            NEWKEYS => {
                if let Some(agreed) = self.agreed[0].take() {
                    self.exchanging = false;
                    self.sending = self.protection(&agreed, TO_SERVER);
                    self.keyed = true;
                    if self.strict {
                        self.sent = 0;
                    }
                } else {
                    self.uncounted = self.strict;
                }
            }
            _ => {}
        }
        packet
    }

    fn protection(&self, agreed: &Agreed, letters: [u8; 3]) -> Protection {
        let Suite { cipher, mac, .. } = self.suite;
        Protection::new(cipher.as_bytes(), mac.as_bytes(), agreed, letters)
    }

    pub fn feed(&mut self, octets: &[u8]) {
        self.input.extend_from_slice(octets);
    }

    /// Whether the server has sent a packet yet.
    pub const fn heard(&self) -> bool {
        !self.offers[1].is_empty()
    }

    /// The payload of the server's next packet, once all of it is there.
    pub fn open(&mut self) -> Result<Option<Vec<u8>>, Broken> {
        if self.identifications[1].is_empty() {
            let Some(end) = self.input.iter().position(|&octet| octet == b'\n') else {
                return Ok(None);
            };
            let line: Vec<u8> = self.input.drain(..=end).collect();
            self.identifications[1] = line.trim_ascii_end().to_vec();
        }
        let Some(payload) = self.receiving.open(self.received, MOST, &mut self.input)? else {
            return Ok(None);
        };
        self.received += 1;
        match payload.first() {
            Some(&KEXINIT) => self.offers[1].clone_from(&payload),
            Some(&NEWKEYS) => {
                let agreed = self.agreed[1].take().ok_or(Broken::Mac)?;
                self.receiving = self.protection(&agreed, TO_CLIENT);
                if self.strict {
                    self.received = 0;
                }
            }
            Some(&KEXDH_REPLY) => {
                self.awaits = false;
                let agreed = self.agree(&payload).ok_or(Broken::Mac)?;
                if self.session.is_empty() {
                    self.session.clone_from(&agreed.hash);
                    self.strict = offers(&self.offers[0], "kex-strict-c-v00@openssh.com")
                        && offers(&self.offers[1], "kex-strict-s-v00@openssh.com");
                }
                self.agreed = [Some(agreed.clone()), Some(agreed)];
            }
            _ => {}
        }
        Ok(Some(payload))
    }

    /// RFC 4253 section 8: what the server's `KEXDH_REPLY` agrees on; `None`
    /// when its signature is wrong.
    fn agree(&self, reply: &[u8]) -> Option<Agreed> {
        let mut fields = Reader(&reply[1..]);
        let (key, f, signature) = (fields.string()?, fields.string()?, fields.last()?);
        let f = BigUint::from_bytes_be(f);
        let (group, alg) = (self.suite.group(), self.suite.hash());
        let shared = keys::power(group, &f, &self.secret);
        let hashed = Writer::default()
            .string(&self.identifications[0])
            .string(&self.identifications[1])
            .string(&self.offers[0])
            .string(&self.offers[1])
            .string(key)
            .mpint(&keys::public(group, &self.secret))
            .mpint(&f)
            .mpint(&shared);
        let hash = keys::hash(alg, &hashed.0);
        let first = self.session.is_empty();
        keys::verify(key, &hash, signature).then(|| Agreed {
            alg,
            shared,
            session: if first { &hash } else { &self.session }.clone(),
            hash,
        })
    }

    /// The good `KEXDH_INIT` value of this client.
    pub fn public(&self) -> BigUint {
        keys::public(self.suite.group(), &self.secret)
    }
}
