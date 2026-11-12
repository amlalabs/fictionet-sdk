//! The algorithms the transport runs, by their SSH names.
//!
//! Each family is a closed set: a name in a KEXINIT that is not one of
//! these is one the transport does not run, and is never chosen. `ALL`
//! lists a family in the transport's default preference order, strongest
//! first. A world that wants another order sets its own proposal.

macro_rules! algorithms {
    (
        $(#[$meta:meta])*
        pub enum $name:ident {
            $( $(#[$variant_meta:meta])* $variant:ident = $text:literal, )*
        }
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum $name {
            $( $(#[$variant_meta])* $variant, )*
        }

        impl $name {
            /// Every algorithm of this family, in default preference order.
            pub const ALL: &'static [$name] = &[$($name::$variant,)*];

            /// The algorithm's SSH name.
            pub fn name(self) -> &'static str {
                match self {
                    $($name::$variant => $text,)*
                }
            }

            /// The algorithm a name stands for, if the transport runs it.
            pub fn from_name(name: &str) -> Option<$name> {
                match name {
                    $($text => Some($name::$variant),)*
                    _ => None,
                }
            }
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(self.name())
            }
        }
    };
}

algorithms! {
    /// A key exchange method.
    pub enum Kex {
        /// Streamlined NTRU Prime 761 with X25519, SHA-512
        /// (draft-josefsson-ntruprime-ssh).
        Sntrup761X25519 = "sntrup761x25519-sha512@openssh.com",
        /// X25519 with SHA-256 (RFC 8731).
        Curve25519 = "curve25519-sha256",
        /// The same method under its earlier name (RFC 8731 section 2).
        Curve25519Libssh = "curve25519-sha256@libssh.org",
        /// ECDH on NIST P-256 (RFC 5656).
        EcdhP256 = "ecdh-sha2-nistp256",
        /// ECDH on NIST P-384 (RFC 5656).
        EcdhP384 = "ecdh-sha2-nistp384",
        /// ECDH on NIST P-521 (RFC 5656).
        EcdhP521 = "ecdh-sha2-nistp521",
        /// Diffie-Hellman over a group the client asks for (RFC 4419).
        GroupExchangeSha256 = "diffie-hellman-group-exchange-sha256",
        /// Diffie-Hellman over the 4096-bit MODP group (RFC 8268).
        Group16Sha512 = "diffie-hellman-group16-sha512",
        /// Diffie-Hellman over the 8192-bit MODP group (RFC 8268).
        Group18Sha512 = "diffie-hellman-group18-sha512",
        /// Diffie-Hellman over the 2048-bit MODP group (RFC 8268).
        Group14Sha256 = "diffie-hellman-group14-sha256",
    }
}

algorithms! {
    /// A host signature algorithm.
    pub enum HostAlgorithm {
        /// RSA with SHA-512 (RFC 8332).
        RsaSha512 = "rsa-sha2-512",
        /// RSA with SHA-256 (RFC 8332).
        RsaSha256 = "rsa-sha2-256",
        /// ECDSA on NIST P-256 with SHA-256 (RFC 5656).
        EcdsaP256 = "ecdsa-sha2-nistp256",
        /// ECDSA on NIST P-384 with SHA-384 (RFC 5656).
        EcdsaP384 = "ecdsa-sha2-nistp384",
        /// ECDSA on NIST P-521 with SHA-512 (RFC 5656).
        EcdsaP521 = "ecdsa-sha2-nistp521",
        /// Ed25519 (RFC 8709).
        Ed25519 = "ssh-ed25519",
    }
}

algorithms! {
    /// A packet cipher.
    pub enum Cipher {
        /// OpenSSH's ChaCha20-Poly1305 (PROTOCOL.chacha20poly1305).
        Chacha20Poly1305 = "chacha20-poly1305@openssh.com",
        /// AES-128 in counter mode (RFC 4344).
        Aes128Ctr = "aes128-ctr",
        /// AES-192 in counter mode (RFC 4344).
        Aes192Ctr = "aes192-ctr",
        /// AES-256 in counter mode (RFC 4344).
        Aes256Ctr = "aes256-ctr",
        /// AES-128 in GCM (RFC 5647, OpenSSH's PROTOCOL section 1.6).
        Aes128Gcm = "aes128-gcm@openssh.com",
        /// AES-256 in GCM (RFC 5647, OpenSSH's PROTOCOL section 1.6).
        Aes256Gcm = "aes256-gcm@openssh.com",
    }
}

algorithms! {
    /// A message authentication code, for a cipher that does not
    /// authenticate packets itself.
    pub enum Mac {
        /// UMAC-64 over the encrypted packet (RFC 4418; OpenSSH's PROTOCOL
        /// section 1.7).
        Umac64Etm = "umac-64-etm@openssh.com",
        /// UMAC-128 over the encrypted packet.
        Umac128Etm = "umac-128-etm@openssh.com",
        /// HMAC-SHA-256 over the encrypted packet.
        HmacSha256Etm = "hmac-sha2-256-etm@openssh.com",
        /// HMAC-SHA-512 over the encrypted packet.
        HmacSha512Etm = "hmac-sha2-512-etm@openssh.com",
        /// HMAC-SHA-1 over the encrypted packet.
        HmacSha1Etm = "hmac-sha1-etm@openssh.com",
        /// UMAC-64 over the plaintext packet (RFC 4418).
        Umac64 = "umac-64@openssh.com",
        /// UMAC-128 over the plaintext packet (RFC 4418).
        Umac128 = "umac-128@openssh.com",
        /// HMAC-SHA-256 (RFC 6668).
        HmacSha256 = "hmac-sha2-256",
        /// HMAC-SHA-512 (RFC 6668).
        HmacSha512 = "hmac-sha2-512",
        /// HMAC-SHA-1 (RFC 4253).
        HmacSha1 = "hmac-sha1",
    }
}

algorithms! {
    /// A payload compression method.
    pub enum Compression {
        /// No compression (RFC 4253 section 6.2).
        None = "none",
        /// zlib, started once user authentication succeeds (OpenSSH's
        /// PROTOCOL section 1.4).
        ZlibOpenssh = "zlib@openssh.com",
    }
}

/// The hash a key exchange method uses, for its exchange hash and keys.
pub(super) fn kex_hash(kex: Kex) -> &'static ring::digest::Algorithm {
    use ring::digest::{SHA256, SHA384, SHA512};
    match kex {
        Kex::Curve25519
        | Kex::Curve25519Libssh
        | Kex::EcdhP256
        | Kex::GroupExchangeSha256
        | Kex::Group14Sha256 => &SHA256,
        Kex::EcdhP384 => &SHA384,
        Kex::Sntrup761X25519 | Kex::EcdhP521 | Kex::Group16Sha512 | Kex::Group18Sha512 => &SHA512,
    }
}

impl Cipher {
    /// The key's length in bytes.
    pub fn key_len(self) -> usize {
        match self {
            Cipher::Chacha20Poly1305 => 64,
            Cipher::Aes128Ctr | Cipher::Aes128Gcm => 16,
            Cipher::Aes192Ctr => 24,
            Cipher::Aes256Ctr | Cipher::Aes256Gcm => 32,
        }
    }

    /// The initial vector's length in bytes.
    pub fn iv_len(self) -> usize {
        match self {
            Cipher::Chacha20Poly1305 => 0,
            Cipher::Aes128Gcm | Cipher::Aes256Gcm => 12,
            Cipher::Aes128Ctr | Cipher::Aes192Ctr | Cipher::Aes256Ctr => 16,
        }
    }

    /// The block size packets are padded to.
    pub fn block_size(self) -> usize {
        match self {
            Cipher::Chacha20Poly1305 => 8,
            _ => 16,
        }
    }

    /// Whether the cipher authenticates packets itself, so no MAC is
    /// negotiated for it (OpenSSH's PROTOCOL section 1.6).
    pub fn is_aead(self) -> bool {
        matches!(
            self,
            Cipher::Chacha20Poly1305 | Cipher::Aes128Gcm | Cipher::Aes256Gcm
        )
    }
}

impl Mac {
    /// The key's length in bytes.
    pub fn key_len(self) -> usize {
        match self {
            Mac::Umac64Etm | Mac::Umac128Etm | Mac::Umac64 | Mac::Umac128 => 16,
            Mac::HmacSha256Etm | Mac::HmacSha256 => 32,
            Mac::HmacSha512Etm | Mac::HmacSha512 => 64,
            Mac::HmacSha1Etm | Mac::HmacSha1 => 20,
        }
    }

    /// The tag's length in bytes.
    pub fn tag_len(self) -> usize {
        match self {
            Mac::Umac64Etm | Mac::Umac64 => 8,
            Mac::Umac128Etm | Mac::Umac128 => 16,
            Mac::HmacSha256Etm | Mac::HmacSha256 => 32,
            Mac::HmacSha512Etm | Mac::HmacSha512 => 64,
            Mac::HmacSha1Etm | Mac::HmacSha1 => 20,
        }
    }

    /// Whether the tag covers the encrypted packet, whose length then
    /// travels in the clear (encrypt-then-MAC).
    pub fn is_etm(self) -> bool {
        matches!(
            self,
            Mac::Umac64Etm
                | Mac::Umac128Etm
                | Mac::HmacSha256Etm
                | Mac::HmacSha512Etm
                | Mac::HmacSha1Etm
        )
    }
}

impl Kex {
    /// Whether the method is a group exchange, whose first client
    /// message asks for a group rather than carrying a key share.
    pub fn is_group_exchange(self) -> bool {
        self == Kex::GroupExchangeSha256
    }
}
