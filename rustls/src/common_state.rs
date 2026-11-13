use crate::sync::Arc;
use alloc::boxed::Box;
use alloc::vec::Vec;

use pki_types::CertificateDer;

use crate::budget::{
    chain_bytes, handshake_room, Account, Paid, CONTROL_PAYLOAD, CONTROL_RECORDS,
    HANDSHAKE_RECORDS, HANDSHAKE_ROOM,
};
use crate::conn::kernel::KernelState;
use crate::crypto::SupportedKxGroup;
use crate::enums::{AlertDescription, ContentType, HandshakeType, ProtocolVersion};
use crate::error::{Error, InvalidMessage, PeerMisbehaved};
use crate::hash_hs::HandshakeHash;
use crate::log::{debug, error, warn};
use crate::msgs::alert::AlertMessagePayload;
use crate::msgs::base::Payload;
use crate::msgs::codec::Codec;
use crate::msgs::enums::{AlertLevel, KeyUpdateRequest};
use crate::msgs::fragmenter::MessageFragmenter;
use crate::msgs::handshake::HandshakeMessagePayload;
use crate::msgs::message::{
    Message, MessagePayload, OutboundChunks, OutboundPlainMessage, PlainMessage, HEADER_SIZE,
};
use crate::record_layer::PreEncryptAction;
use crate::suites::{PartiallyExtractedSecrets, SupportedCipherSuite};
#[cfg(feature = "tls12")]
use crate::tls12::ConnectionSecrets;
use crate::unbuffered::{EncryptError, InsufficientSizeError};
use crate::vecbuf::ChunkVecBuffer;
use crate::{quic, record_layer};

/// The single negotiated ALPN name, bounded by its one-byte wire length.
#[derive(Debug, fictionet_buf::Fork)]
pub(crate) struct SelectedProtocol {
    bytes: [u8; 255],
    len: u8,
}

impl SelectedProtocol {
    pub(crate) fn new(protocol: &[u8]) -> Result<Self, Error> {
        let len = u8::try_from(protocol.len()).map_err(|_| InvalidMessage::MessageTooLarge)?;
        if len == 0 {
            return Err(InvalidMessage::InvalidEmptyPayload.into());
        }
        let mut bytes = [0; 255];
        bytes[..protocol.len()].copy_from_slice(protocol);
        Ok(Self { bytes, len })
    }
}

impl AsRef<[u8]> for SelectedProtocol {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }
}

/// Connection state common to both client and server connections.
pub struct CommonState {
    pub(crate) negotiated_version: Option<ProtocolVersion>,
    pub(crate) handshake_kind: Option<HandshakeKind>,
    pub(crate) side: Side,
    pub(crate) record_layer: record_layer::RecordLayer,
    pub(crate) suite: Option<SupportedCipherSuite>,
    pub(crate) kx_state: KxState,
    pub(crate) alpn_protocol: Option<SelectedProtocol>,
    pub(crate) aligned_handshake: bool,
    pub(crate) may_send_application_data: bool,
    pub(crate) may_receive_application_data: bool,
    pub(crate) early_traffic: bool,
    /// This side sent its final alert (a fatal alert or `close_notify`) or
    /// received a fatal alert: nothing more is protected or sent (RFC 8446
    /// sections 6.1 and 6.2).
    sending_closed: bool,
    /// If we signaled end of stream.
    pub(crate) has_sent_close_notify: bool,
    /// If the peer has signaled end of stream.
    pub(crate) has_received_close_notify: bool,
    #[cfg(feature = "std")]
    pub(crate) has_seen_eof: bool,
    pub(crate) peer_certificates: Option<crate::budget::keep::PeerChain>,
    message_fragmenter: MessageFragmenter,
    /// Plaintext received and not yet read: the records it arrived in,
    /// decrypted where they were read.
    pub(crate) received_plaintext: ChunkVecBuffer,
    /// The state just took the plaintext of the application data record
    /// being processed, which the connection keeps.
    pub(crate) plaintext_kept: bool,
    pub(crate) sendable_tls: ChunkVecBuffer,
    /// A key update notification encrypted and paid for in `sendable_tls`,
    /// with what was paid, waiting to go before the next record.
    queued_key_update_message: Option<(Vec<u8>, usize)>,

    /// The budget the connection's buffers are paid from, if any.
    pub(crate) account: Account,
    pub(crate) crypto_room: crate::budget::crypto::CryptoRoom,
    pub(crate) crypto_admitted: bool,
    pub(crate) crypto_signing_bound: Option<usize>,
    /// The last `process_new_packets` stopped before a record or message
    /// it could not pay for.
    wants_budget: bool,
    /// Output for a received message outgrew the room charged for it and
    /// the budget refused the rest. Nothing more is queued, and the
    /// connection fails.
    output_unpaid: bool,
    /// The record being made is the final alert: a fatal alert or a
    /// `close_notify`, paid from the room kept for it if need be.
    final_alert: bool,
    /// The room, in bytes and records, charged before each handshake
    /// message for the output it makes.
    pub(crate) handshake_room: (usize, usize),
    /// Pays for what parsing the handshake message being processed
    /// allocates ([`parse_room`]), charged before it is taken: a peer's
    /// message parses into many times its size.
    parse_room: Paid,
    /// Pays for what handling the handshake message being processed copies
    /// out of it and keeps ([`keep`](crate::budget::keep)), charged with
    /// the parse room and kept apart from it.
    keep_room: Paid,
    /// Pays for encoding the handshake messages a step sends, charged with
    /// the room for its output: the encoding and the records made from it
    /// are both held until the encoding is freed.
    encoding_room: Paid,

    /// Protocol whose key schedule should be used. Unused for TLS < 1.3.
    pub(crate) protocol: Protocol,
    pub(crate) quic: quic::Quic,
    pub(crate) enable_secret_extraction: bool,
    temper_counters: TemperCounters,
    pub(crate) refresh_traffic_keys_pending: bool,
    pub(crate) fips: bool,
    pub(crate) tls13_tickets_received: u32,
    /// The rule an exploration broke on purpose, if any.
    #[cfg(feature = "explore")]
    pub(crate) mutation: Option<crate::explore::Mutation>,
}

/// A fork of a connection's common state is a fork of each part. Its account
/// is none: a fork pays for nothing (see [`Paid`]), so its buffers and rooms
/// charge no budget, and nor does what it grows later.
impl fictionet_buf::Fork for CommonState {
    fn fork(&self) -> Self {
        Self {
            negotiated_version: self.negotiated_version.fork(),
            handshake_kind: self.handshake_kind.fork(),
            side: self.side.fork(),
            record_layer: self.record_layer.fork(),
            suite: self.suite.fork(),
            kx_state: self.kx_state.fork(),
            alpn_protocol: self.alpn_protocol.fork(),
            aligned_handshake: self.aligned_handshake,
            may_send_application_data: self.may_send_application_data,
            may_receive_application_data: self.may_receive_application_data,
            early_traffic: self.early_traffic,
            sending_closed: self.sending_closed,
            has_sent_close_notify: self.has_sent_close_notify,
            has_received_close_notify: self.has_received_close_notify,
            #[cfg(feature = "std")]
            has_seen_eof: self.has_seen_eof,
            peer_certificates: self.peer_certificates.fork(),
            message_fragmenter: self.message_fragmenter.fork(),
            received_plaintext: self.received_plaintext.fork(),
            plaintext_kept: self.plaintext_kept,
            sendable_tls: self.sendable_tls.fork(),
            queued_key_update_message: self.queued_key_update_message.fork(),
            account: None,
            crypto_room: self.crypto_room.fork(),
            crypto_admitted: self.crypto_admitted,
            crypto_signing_bound: self.crypto_signing_bound,
            wants_budget: self.wants_budget,
            output_unpaid: self.output_unpaid,
            final_alert: self.final_alert,
            handshake_room: self.handshake_room,
            parse_room: self.parse_room.fork(),
            keep_room: self.keep_room.fork(),
            encoding_room: self.encoding_room.fork(),
            protocol: self.protocol.fork(),
            quic: self.quic.fork(),
            enable_secret_extraction: self.enable_secret_extraction,
            temper_counters: self.temper_counters.fork(),
            refresh_traffic_keys_pending: self.refresh_traffic_keys_pending,
            fips: self.fips,
            tls13_tickets_received: self.tls13_tickets_received,
            #[cfg(feature = "explore")]
            mutation: self.mutation,
        }
    }
}

impl CommonState {
    pub(crate) fn new(side: Side) -> Self {
        Self {
            negotiated_version: None,
            handshake_kind: None,
            side,
            record_layer: record_layer::RecordLayer::new(),
            suite: None,
            kx_state: KxState::default(),
            alpn_protocol: None,
            aligned_handshake: true,
            may_send_application_data: false,
            may_receive_application_data: false,
            early_traffic: false,
            sending_closed: false,
            has_sent_close_notify: false,
            has_received_close_notify: false,
            #[cfg(feature = "std")]
            has_seen_eof: false,
            peer_certificates: None,
            message_fragmenter: MessageFragmenter::default(),
            received_plaintext: ChunkVecBuffer::new(Some(DEFAULT_RECEIVED_PLAINTEXT_LIMIT)),
            plaintext_kept: false,
            sendable_tls: ChunkVecBuffer::new(Some(DEFAULT_BUFFER_LIMIT)),
            queued_key_update_message: None,
            account: None,
            crypto_room: crate::budget::crypto::CryptoRoom::new(None),
            crypto_admitted: false,
            crypto_signing_bound: None,
            wants_budget: false,
            output_unpaid: false,
            final_alert: false,
            handshake_room: (HANDSHAKE_ROOM, HANDSHAKE_RECORDS),
            parse_room: Paid::default(),
            keep_room: Paid::default(),
            encoding_room: Paid::default(),
            protocol: Protocol::Tcp,
            quic: quic::Quic::default(),
            enable_secret_extraction: false,
            temper_counters: TemperCounters::default(),
            refresh_traffic_keys_pending: false,
            fips: false,
            tls13_tickets_received: 0,
            #[cfg(feature = "explore")]
            mutation: None,
        }
    }

    /// The common state's flags and the bytes it keeps, for explorations.
    #[cfg(feature = "explore")]
    pub(crate) fn snapshot(&self) -> crate::explore::Common {
        let TemperCounters {
            allowed_warning_alerts,
            allowed_renegotiation_requests,
            allowed_key_update_requests,
            allowed_middlebox_ccs,
        } = self.temper_counters;
        crate::explore::Common {
            flags: crate::explore::Flags {
                aligned_handshake: self.aligned_handshake,
                may_send_application_data: self.may_send_application_data,
                may_receive_application_data: self.may_receive_application_data,
                early_traffic: self.early_traffic,
                sending_closed: self.sending_closed,
                has_sent_close_notify: self.has_sent_close_notify,
                has_received_close_notify: self.has_received_close_notify,
                #[cfg(feature = "std")]
                has_seen_eof: self.has_seen_eof,
                #[cfg(not(feature = "std"))]
                has_seen_eof: false,
                plaintext_kept: self.plaintext_kept,
                wants_budget: self.wants_budget,
                output_unpaid: self.output_unpaid,
                refresh_traffic_keys_pending: self.refresh_traffic_keys_pending,
            },
            sendable: self.sendable_tls.explore_bytes(),
            received: self.received_plaintext.explore_bytes(),
            key_update: self
                .queued_key_update_message
                .as_ref()
                .map(|(message, _)| message.clone()),
            temper: [
                allowed_warning_alerts,
                allowed_renegotiation_requests,
                allowed_key_update_requests,
                allowed_middlebox_ccs,
            ],
            tickets_received: self.tls13_tickets_received,
            mutation: self.mutation,
        }
    }

    /// Whether the exploration broke `mutation` on purpose.
    #[cfg(feature = "explore")]
    fn mutated(&self, mutation: crate::explore::Mutation) -> bool {
        self.mutation == Some(mutation)
    }

    /// Whether a final alert already went: this side sent its
    /// `close_notify` or a fatal alert, or received a fatal alert, and
    /// queues no alert after it.
    fn alerts_closed(&self) -> bool {
        #[cfg(feature = "explore")]
        if self.mutated(crate::explore::Mutation::LoudAfterClose) {
            return false;
        }
        self.sending_closed
    }

    /// Returns true if the caller should call [`Connection::write_tls`] as soon as possible.
    ///
    /// [`Connection::write_tls`]: crate::Connection::write_tls
    pub fn wants_write(&self) -> bool {
        !self.sendable_tls.is_empty()
    }

    /// How many bytes of TLS messages are queued for [`Connection::write_tls`]:
    /// what a buffer must hold to take them all in one call.
    ///
    /// [`Connection::write_tls`]: crate::Connection::write_tls
    pub fn sendable_tls_len(&self) -> usize {
        self.sendable_tls.len()
    }

    /// Whether the last [`Connection::process_new_packets`] stopped before a
    /// record or message because the connection's
    /// [`BufferBudget`](crate::budget::BufferBudget) had no room for what it
    /// would hold or send. It is still buffered: calling
    /// [`Connection::process_new_packets`] again once the budget has room
    /// carries on from it.
    ///
    /// [`Connection::process_new_packets`]: crate::Connection::process_new_packets
    pub fn wants_budget(&self) -> bool {
        self.wants_budget
    }

    pub(crate) fn reserve_handshake_spans(
        &mut self,
        deframer: &mut crate::msgs::deframer::handshake::HandshakeDeframer,
    ) -> bool {
        let reserved = deframer.reserve_input();
        self.wants_budget |= !reserved;
        reserved
    }

    /// Pays for this connection's buffers from `account`. The buffers are
    /// still empty: this is part of making the connection.
    pub(crate) fn pay_from(&mut self, account: Account) {
        debug_assert!(self.received_plaintext.is_empty() && self.sendable_tls.is_empty());
        self.received_plaintext =
            ChunkVecBuffer::paid_with(Some(DEFAULT_RECEIVED_PLAINTEXT_LIMIT), Paid::open(&account));
        self.sendable_tls =
            ChunkVecBuffer::paid_with(Some(DEFAULT_BUFFER_LIMIT), Paid::open(&account));
        self.parse_room = Paid::open(&account);
        self.keep_room = Paid::open(&account);
        self.encoding_room = Paid::open(&account);
        self.crypto_room = crate::budget::crypto::CryptoRoom::new(account.clone());
        self.account = account;
    }

    /// Charges room for what parsing a handshake message of `len` bytes
    /// allocates, before the message is taken. `false`, charging nothing
    /// more, if the budget has no room; [`Self::wants_budget`] then says so,
    /// and the message waits, whole, until a later call has room. The room
    /// is kept until [`Self::release_parse`].
    #[cfg(test)]
    pub(crate) fn reserve_parse(&mut self, len: usize) -> bool {
        self.reserve_message_room((crate::budget::parse_room(self.side, len), 0))
    }

    /// Charges room for parsing the handshake message `message` (its
    /// header included) and for what handling it keeps
    /// ([`message_room`](crate::budget::keep::message_room)): a peer's
    /// chain, its OCSP response, a decompressed certificate message. The
    /// same rules as [`Self::reserve_parse`]; a parse room charged before
    /// the keep room was refused stays for the retry.
    pub(crate) fn reserve_message(&mut self, message: &[u8]) -> bool {
        self.reserve_message_room(crate::budget::keep::message_room(self.side, message))
    }

    fn reserve_message_room(&mut self, (parse, keep): (usize, usize)) -> bool {
        let reserved = self
            .parse_room
            .grow_by(parse.saturating_sub(self.parse_room.bytes()))
            && self
                .keep_room
                .grow_by(keep.saturating_sub(self.keep_room.bytes()));
        self.wants_budget |= !reserved;
        reserved
    }

    /// Moves the payment for a copy kept out of the message being
    /// processed from its keep room, before the copy is made.
    pub(crate) fn retain_keep(
        &mut self,
        bytes: usize,
    ) -> Result<Option<crate::budget::BufferCharge>, Error> {
        if !self.keep_room.covers(bytes) {
            return Err(Error::InvalidCryptoBudget);
        }
        Ok(self.keep_room.split(bytes))
    }

    /// What the keep room has left for copies of the message.
    #[cfg(test)]
    pub(crate) fn keep_left(&self) -> usize {
        self.keep_room.bytes()
    }

    /// Notes a state's admission ([`State::admit`]): `false` when the
    /// budget refused it, which [`Self::wants_budget`] then says.
    pub(crate) fn admitted(&mut self, admitted: bool) -> bool {
        self.wants_budget |= !admitted;
        admitted
    }

    /// Returns temporary parse scratch after its backing has been freed.
    pub(crate) fn recycle_parse(&mut self, paid: Option<crate::budget::BufferCharge>) {
        assert!(self.parse_room.absorb(paid));
    }

    /// Moves the payment for retained parsed storage to its new owner,
    /// without asking for room after the message has been consumed.
    pub(crate) fn retain_parse(
        &mut self,
        bytes: usize,
    ) -> Result<Option<crate::budget::BufferCharge>, Error> {
        if !self.parse_room.covers(bytes) {
            return Err(Error::InvalidCryptoBudget);
        }
        Ok(self.parse_room.split(bytes))
    }

    /// Gives back the room charged for parsing, once what was parsed is
    /// gone.
    pub(crate) fn release_parse(&mut self) {
        self.parse_room.shrink_by(self.parse_room.bytes());
        self.keep_room.shrink_by(self.keep_room.bytes());
    }

    /// The room, in bytes and records, for the output of `records` control
    /// records: key updates and alerts.
    fn control_room(&self, records: usize) -> (usize, usize) {
        let record = HEADER_SIZE + self.record_layer.encrypted_len(CONTROL_PAYLOAD);
        (records * record, records)
    }

    /// Charges room for the most output the next received message can make,
    /// and for the crypto operation processing it may run, in one charge,
    /// before any of it is taken. `false`, charging nothing more, if the
    /// budget has no room for all of it; [`Self::wants_budget`] then says
    /// so.
    pub(crate) fn reserve_step(&mut self, crypto: CryptoRequirements) -> bool {
        let more = self.crypto_room.more_for(crypto.bytes);
        let paid = match self.is_handshaking() {
            true => self.reserve_output(self.handshake_room, more),
            // Control records encode nothing on the heap.
            false => {
                let (bytes, records) = self.control_room(CONTROL_RECORDS);
                self.sendable_tls.reserve_with(bytes, records, more)
            }
        };
        let reserved = paid.is_some();
        if let Some(paid) = paid {
            self.crypto_room.reclaim(paid, more);
            self.crypto_signing_bound = crypto.signing;
        }
        self.crypto_admitted = reserved;
        self.wants_budget |= !reserved;
        reserved
    }

    /// Charges room for `bytes` of handshake output in `records` records,
    /// as much again for encoding it, and `more` bytes besides, returned
    /// for their owner, in one charge. `None`, charging nothing more, if
    /// the budget has no room for all of it.
    fn reserve_output(&mut self, (bytes, records): (usize, usize), more: usize) -> Option<Paid> {
        let encoding = bytes.saturating_sub(self.encoding_room.bytes());
        let mut paid =
            self.sendable_tls
                .reserve_with(bytes, records, encoding.checked_add(more)?)?;
        let encoding = paid.split_off(encoding);
        assert!(
            self.encoding_room.join(encoding),
            "the output and its encoding are paid from one budget"
        );
        Some(paid)
    }

    pub(crate) fn reserve_crypto(&mut self, requirement: CryptoRequirements) -> bool {
        let reserved = self.crypto_room.reserve(requirement.bytes);
        if reserved {
            self.crypto_signing_bound = requirement.signing;
        }
        self.crypto_admitted = reserved;
        self.wants_budget |= !reserved;
        reserved
    }

    /// Charges room for a place in the plaintext queue before a record is
    /// decrypted: its plaintext stays in the record's own buffer, which is
    /// paid for already. `false`, charging nothing, if the budget has no
    /// room; [`Self::wants_budget`] then says so.
    pub(crate) fn reserve_plaintext(&mut self) -> bool {
        let reserved = self.received_plaintext.reserve(0, 1);
        self.wants_budget |= !reserved;
        reserved
    }

    /// Sets the room charged before each handshake message to the most a
    /// server's config says one message's output takes
    /// ([`ServerConfig::most_connection`](crate::ServerConfig::most_connection)).
    pub(crate) fn bound_handshake(&mut self, room: Option<(usize, usize)>) {
        if let Some(room) = room {
            self.handshake_room = room;
        }
    }

    /// Charges room for a server's handshake flight once its certificate
    /// chain is known: the room set by [`Self::bound_handshake`], which
    /// covers every chain the config's resolver returns, or, for a config
    /// that does not bound it, room for the rest and for this chain and its
    /// OCSP response. Later handshake messages are given the same room. The
    /// room is kept charged until the end of the step. `false`, charging
    /// nothing more, if the budget has no room.
    pub(crate) fn reserve_flight(
        &mut self,
        chain: &[CertificateDer<'_>],
        ocsp: Option<&[u8]>,
    ) -> bool {
        self.bound_chain(chain, ocsp);
        self.reserve_output(self.handshake_room, 0).is_some()
    }

    /// Raises the room charged before each later handshake message to
    /// cover the rest of a flight and this chain and OCSP response: a
    /// server's once its chain is chosen, a client's once it has chosen the
    /// chain it authenticates with.
    pub(crate) fn bound_chain(&mut self, chain: &[CertificateDer<'_>], ocsp: Option<&[u8]>) {
        let (bytes, records) = handshake_room(
            chain_bytes(chain, ocsp),
            self.message_fragmenter.max_fragment_len(),
        );
        self.handshake_room = (
            bytes.max(self.handshake_room.0),
            records.max(self.handshake_room.1),
        );
    }

    /// Starts processing received records.
    pub(crate) fn start_step(&mut self) {
        self.wants_budget = false;
    }

    /// Gives back the room charged for processing received records and not
    /// used.
    pub(crate) fn release_step(&mut self) {
        self.crypto_room.release();
        self.crypto_admitted = false;
        self.crypto_signing_bound = None;
        self.sendable_tls.release_reserve();
        self.received_plaintext.release_reserve();
        self.encoding_room.shrink_by(self.encoding_room.bytes());
        self.release_parse();
    }

    /// Encodes `message`, adds it to `transcript` if there is one, and
    /// sends it.
    pub(crate) fn send_handshake(
        &mut self,
        transcript: Option<&mut HandshakeHash>,
        version: ProtocolVersion,
        message: HandshakeMessagePayload<'_>,
        must_encrypt: bool,
    ) {
        self.send_encoded(
            transcript,
            version,
            |bytes| message.encode(bytes),
            must_encrypt,
        );
    }

    /// Sends the handshake message `encode` writes, as [`Self::send_handshake`].
    pub(crate) fn send_encoded(
        &mut self,
        transcript: Option<&mut HandshakeHash>,
        version: ProtocolVersion,
        encode: impl FnOnce(&mut Vec<u8>),
        must_encrypt: bool,
    ) {
        let mut encoding = self.encoding();
        encode(&mut encoding.body);
        if let Some(transcript) = transcript {
            transcript.add(&encoding.body);
        }
        self.send_encoding(encoding, version, must_encrypt);
    }

    /// An empty buffer for the handshake messages this step sends, with
    /// the whole encoding room as its capacity and payment.
    fn encoding(&mut self) -> Encoding {
        let room = self.encoding_room.bytes();
        Encoding {
            body: Vec::with_capacity(room),
            paid: self.encoding_room.split_off(room),
        }
    }

    /// Sends encoded handshake messages, then returns the encoding's
    /// payment to the room once the encoding is freed. An encoding that
    /// outgrew its room (output a config does not bound) is charged the
    /// rest, as such output is; if that is refused, it is dropped and the
    /// connection fails.
    fn send_encoding(&mut self, encoding: Encoding, version: ProtocolVersion, must_encrypt: bool) {
        let Encoding { body, mut paid } = encoding;
        let held = body.capacity();
        if !paid.covers(held) && !paid.grow_by(held - paid.bytes()) {
            drop(body);
            self.output_unpaid = true;
            assert!(self.encoding_room.join(paid));
            return;
        }
        self.send_msg(
            Message {
                version,
                payload: MessagePayload::HandshakeFlight(Payload::new(body)),
            },
            must_encrypt,
        );
        assert!(self.encoding_room.join(paid));
    }

    /// Fails if output went unpaid, which nothing undoes.
    pub(crate) fn output_paid(&self) -> Result<(), Error> {
        match self.output_unpaid {
            true => Err(Error::BudgetExhausted),
            false => Ok(()),
        }
    }

    /// Runs `send` with room for `records` control records charged first,
    /// giving back what it did not use after. `false`, running nothing, if
    /// the budget has no room.
    pub(crate) fn with_control_room(
        &mut self,
        records: usize,
        send: impl FnOnce(&mut Self),
    ) -> bool {
        let (bytes, records) = self.control_room(records);
        if !self.sendable_tls.reserve(bytes, records) {
            return false;
        }
        send(self);
        self.sendable_tls.release_reserve();
        true
    }

    /// Returns true if the connection is currently performing the TLS handshake.
    ///
    /// During this time plaintext written to the connection is buffered in memory. After
    /// [`Connection::process_new_packets()`] has been called, this might start to return `false`
    /// while the final handshake packets still need to be extracted from the connection's buffers.
    ///
    /// [`Connection::process_new_packets()`]: crate::Connection::process_new_packets
    pub fn is_handshaking(&self) -> bool {
        !(self.may_send_application_data && self.may_receive_application_data)
    }

    /// Retrieves the certificate chain or the raw public key used by the peer to authenticate.
    ///
    /// The order of the certificate chain is as it appears in the TLS
    /// protocol: the first certificate relates to the peer, the
    /// second certifies the first, the third certifies the second, and
    /// so on.
    ///
    /// When using raw public keys, the first and only element is the raw public key.
    ///
    /// This is made available for both full and resumed handshakes.
    ///
    /// For clients, this is the certificate chain or the raw public key of the server.
    ///
    /// For servers, this is the certificate chain or the raw public key of the client,
    /// if client authentication was completed.
    ///
    /// The return value is None until this value is available.
    ///
    /// Note: the return type of the 'certificate', when using raw public keys is `CertificateDer<'static>`
    /// even though this should technically be a `SubjectPublicKeyInfoDer<'static>`.
    /// This choice simplifies the API and ensures backwards compatibility.
    pub fn peer_certificates(&self) -> Option<&[CertificateDer<'static>]> {
        self.peer_certificates.as_ref().map(|chain| &***chain)
    }

    /// Retrieves the protocol agreed with the peer via ALPN.
    ///
    /// A return value of `None` after handshake completion
    /// means no protocol was agreed (because no protocols
    /// were offered or accepted by the peer).
    pub fn alpn_protocol(&self) -> Option<&[u8]> {
        self.get_alpn_protocol()
    }

    /// Retrieves the ciphersuite agreed with the peer.
    ///
    /// This returns None until the ciphersuite is agreed.
    pub fn negotiated_cipher_suite(&self) -> Option<SupportedCipherSuite> {
        self.suite
    }

    /// Retrieves the key exchange group agreed with the peer.
    ///
    /// This function may return `None` depending on the state of the connection,
    /// the type of handshake, and the protocol version.
    ///
    /// If [`CommonState::is_handshaking()`] is true this function will return `None`.
    /// Similarly, if the [`CommonState::handshake_kind()`] is [`HandshakeKind::Resumed`]
    /// and the [`CommonState::protocol_version()`] is TLS 1.2, then no key exchange will have
    /// occurred and this function will return `None`.
    pub fn negotiated_key_exchange_group(&self) -> Option<Arc<dyn SupportedKxGroup>> {
        match &self.kx_state {
            KxState::Complete(group) => Some(group.clone()),
            _ => None,
        }
    }

    /// Retrieves the protocol version agreed with the peer.
    ///
    /// This returns `None` until the version is agreed.
    pub fn protocol_version(&self) -> Option<ProtocolVersion> {
        self.negotiated_version
    }

    /// Which kind of handshake was performed.
    ///
    /// This tells you whether the handshake was a resumption or not.
    ///
    /// This will return `None` before it is known which sort of
    /// handshake occurred.
    pub fn handshake_kind(&self) -> Option<HandshakeKind> {
        self.handshake_kind
    }

    pub(crate) fn is_tls13(&self) -> bool {
        matches!(self.negotiated_version, Some(ProtocolVersion::TLSv1_3))
    }

    pub(crate) fn process_main_protocol<Data: crate::conn::SideData>(
        &mut self,
        msg: Message<'_>,
        state: crate::conn::state::StateBox<Data>,
        data: &mut Data,
        sendable_plaintext: Option<&mut ChunkVecBuffer>,
        shared: &mut crate::RunState,
    ) -> Result<crate::conn::state::StateBox<Data>, Error> {
        // TCP admits this before deframing. Unbudgeted callers declare
        // the operation room here; this consuming call cannot retry.
        if !self.crypto_admitted && !self.reserve_crypto(state.crypto_room()?) {
            return Err(Error::BudgetExhausted);
        }
        // For TLS1.2, outside of the handshake, send rejection alerts for
        // renegotiation requests.  These can occur any time.
        if self.may_receive_application_data && !self.is_tls13() {
            let reject_ty = match self.side {
                Side::Client => HandshakeType::HelloRequest,
                Side::Server => HandshakeType::ClientHello,
            };
            if msg.is_handshake_type(reject_ty) {
                self.temper_counters.received_renegotiation_request()?;
                self.send_warning_alert(AlertDescription::NoRenegotiation);
                self.crypto_admitted = false;
                return Ok(state);
            }
        }

        let mut cx = Context {
            shared,
            common: self,
            data,
            sendable_plaintext,
        };
        let result = state.handle(&mut cx, msg);
        self.crypto_admitted = false;
        match result {
            Ok(next) => Ok(next),
            Err(e @ Error::InappropriateMessage { .. })
            | Err(e @ Error::InappropriateHandshakeMessage { .. }) => {
                Err(self.send_fatal_alert(AlertDescription::UnexpectedMessage, e))
            }
            Err(e) => Err(e),
        }
    }

    /// Ask for a TLS 1.3 key update before encrypting `payload`, if one of its records would
    /// take the last sequence number allowed by the current keys.
    ///
    /// The key update then takes that sequence number instead.
    pub(crate) fn request_key_update_for(&mut self, payload: OutboundChunks<'_>) {
        let records = self
            .message_fragmenter
            .fragment_payload(
                ContentType::ApplicationData,
                ProtocolVersion::TLSv1_2,
                payload,
            )
            .len();

        if records > 0
            && self.negotiated_version == Some(ProtocolVersion::TLSv1_3)
            && self.record_layer.write_seq() > 0
            && self.record_layer.pre_encrypt_action(records as u64) != PreEncryptAction::Nothing
        {
            // driven by caller, as we don't have the `State` here
            self.refresh_traffic_keys_pending = true;
        }
    }

    pub(crate) fn write_plaintext(
        &mut self,
        payload: OutboundChunks<'_>,
        outgoing_tls: &mut [u8],
    ) -> Result<usize, EncryptError> {
        // RFC 8446 sections 6.1 and 6.2: nothing is protected after this
        // side's final alert or a fatal alert from the peer.
        if self.sending_closed {
            return Err(EncryptError::SendingClosed);
        }
        if payload.is_empty() {
            return Ok(0);
        }

        let fragments = self.message_fragmenter.fragment_payload(
            ContentType::ApplicationData,
            ProtocolVersion::TLSv1_2,
            payload.clone(),
        );

        for f in 0..fragments.len() {
            match self.record_layer.pre_encrypt_action(f as u64) {
                PreEncryptAction::Nothing => {}
                PreEncryptAction::RefreshOrClose => match self.negotiated_version {
                    Some(ProtocolVersion::TLSv1_3) => {
                        // driven by caller, as we don't have the `State` here
                        self.refresh_traffic_keys_pending = true;
                    }
                    _ => {
                        error!(
                            "traffic keys exhausted, closing connection to prevent security failure"
                        );
                        self.queue_close_notify();
                        return Err(EncryptError::EncryptExhausted);
                    }
                },
                PreEncryptAction::Refuse => {
                    return Err(EncryptError::EncryptExhausted);
                }
            }
        }

        self.perhaps_write_key_update();

        self.check_required_size(outgoing_tls, fragments)?;

        let fragments = self.message_fragmenter.fragment_payload(
            ContentType::ApplicationData,
            ProtocolVersion::TLSv1_2,
            payload,
        );

        Ok(self.write_fragments(outgoing_tls, fragments))
    }

    // Changing the keys must not span any fragmented handshake
    // messages.  Otherwise the defragmented messages will have
    // been protected with two different record layer protections,
    // which is illegal.  Not mentioned in RFC.
    pub(crate) fn check_aligned_handshake(&mut self) -> Result<(), Error> {
        if !self.aligned_handshake {
            Err(self.send_fatal_alert(
                AlertDescription::UnexpectedMessage,
                PeerMisbehaved::KeyEpochWithPendingFragment,
            ))
        } else {
            Ok(())
        }
    }

    /// Fragment `m`, encrypt the fragments, and then queue
    /// the encrypted fragments for sending.
    pub(crate) fn send_msg_encrypt(&mut self, m: PlainMessage) {
        let iter = self.message_fragmenter.fragment_message(&m);
        for m in iter {
            if !self.send_single_fragment(m) {
                self.output_unpaid = true;
                return;
            }
        }
    }

    /// Like send_msg_encrypt, but operate on an appdata directly.
    ///
    /// If `stop_for_key_update` is true, this stops before a TLS 1.3 record that would take
    /// the last sequence number allowed by the current keys, so that the caller can first send
    /// a `key_update` request with that sequence number. In that case, the return value is the
    /// number of bytes sent so far.
    fn send_appdata_encrypt(
        &mut self,
        payload: OutboundChunks<'_>,
        limit: Limit,
        stop_for_key_update: bool,
    ) -> usize {
        // RFC 8446 sections 6.1 and 6.2: nothing is protected after this
        // side's final alert or a fatal alert from the peer.
        if self.sending_closed {
            return 0;
        }
        // Here, the limit on sendable_tls applies to encrypted data,
        // but we're respecting it for plaintext data -- so we'll
        // be out by whatever the cipher+record overhead is.  That's a
        // constant and predictable amount, so it's not a terrible issue.
        let len = match limit {
            #[cfg(feature = "std")]
            Limit::Yes => self.sendable_tls.apply_limit(payload.len()),
            Limit::No => payload.len(),
        };

        let iter = self.message_fragmenter.fragment_payload(
            ContentType::ApplicationData,
            ProtocolVersion::TLSv1_2,
            payload.split_at(len).0,
        );

        // Check the record limit for the last fragment before encrypting any of them, so
        // that a write crossing the limit is not sent in part.
        if let Some(last) = (iter.len() as u64).checked_sub(1) {
            if !self.check_pre_encrypt_action(last) {
                return len;
            }
        }

        let mut sent = 0;
        for m in iter {
            // The key update takes the last sequence number allowed by the current keys,
            // unless they have not been used yet (as updating them would not help then).
            if stop_for_key_update
                && self.negotiated_version == Some(ProtocolVersion::TLSv1_3)
                && self.record_layer.write_seq() > 0
                && self.record_layer.pre_encrypt_action(1) != PreEncryptAction::Nothing
            {
                // driven by caller, as we don't have the `State` here
                self.refresh_traffic_keys_pending = true;
                return sent;
            }

            let len = m.payload.len();
            if !self.send_single_fragment(m) {
                // The budget has no room for this record: the caller takes
                // what went before it.
                return sent;
            }
            sent += len;
        }

        len
    }

    /// Pays for the record `m` makes, from the room reserved for output
    /// first, then encrypts and queues it. `false` if it was not sent:
    /// encrypting nothing if the budget has no room for it.
    ///
    /// A record whose allocation comes out larger than paid for, and whose
    /// extra the budget refuses, is dropped after it was encrypted. It has
    /// taken its sequence number, and any record after it would leave a gap
    /// the peer refuses: so the connection fails ([`Self::output_paid`]),
    /// and nothing more is encrypted.
    #[must_use = "an unpaid record was not sent"]
    fn send_single_fragment(&mut self, m: OutboundPlainMessage<'_>) -> bool {
        if self.output_unpaid {
            return false;
        }
        // Alerts are always sendable -- never quashed by a PreEncryptAction.
        if m.typ != ContentType::Alert && !self.check_pre_encrypt_action(0) {
            return true;
        }

        let len = m.encoded_len(&self.record_layer);
        if !self.pay_record(len) {
            return false;
        }
        let em = self.record_layer.encrypt_outgoing(m).encode();
        if !self.queue_paid(em, len) {
            self.output_unpaid = true;
            return false;
        }
        true
    }

    /// Take the remedial action needed before encrypting the record `add` records after the next.
    ///
    /// Returns `false` if that record must not be encrypted.
    fn check_pre_encrypt_action(&mut self, add: u64) -> bool {
        match self.record_layer.pre_encrypt_action(add) {
            PreEncryptAction::Nothing => true,

            // Close connection once we start to run out of
            // sequence space.
            PreEncryptAction::RefreshOrClose => match self.negotiated_version {
                Some(ProtocolVersion::TLSv1_3) => {
                    // driven by caller, as we don't have the `State` here
                    self.refresh_traffic_keys_pending = true;
                    true
                }
                _ => {
                    error!(
                        "traffic keys exhausted, closing connection to prevent security failure"
                    );
                    self.queue_close_notify();
                    false
                }
            },

            // Refuse to wrap counter at all costs.  This
            // is basically untestable unfortunately.
            PreEncryptAction::Refuse => false,
        }
    }

    fn send_plain_non_buffering(
        &mut self,
        payload: OutboundChunks<'_>,
        limit: Limit,
        stop_for_key_update: bool,
    ) -> usize {
        debug_assert!(self.may_send_application_data);
        debug_assert!(self.record_layer.is_encrypting());

        if payload.is_empty() {
            // Don't send empty fragments.
            return 0;
        }

        self.send_appdata_encrypt(payload, limit, stop_for_key_update)
    }

    /// Mark the connection as ready to send application data.
    ///
    /// Also flush `sendable_plaintext` if it is `Some`.
    pub(crate) fn start_outgoing_traffic(
        &mut self,
        sendable_plaintext: &mut Option<&mut ChunkVecBuffer>,
    ) {
        self.may_send_application_data = true;
        if let Some(sendable_plaintext) = sendable_plaintext {
            self.flush_plaintext(sendable_plaintext);
        }
    }

    /// Mark the connection as ready to send and receive application data.
    ///
    /// Also flush `sendable_plaintext` if it is `Some`.
    pub(crate) fn start_traffic(&mut self, sendable_plaintext: &mut Option<&mut ChunkVecBuffer>) {
        self.may_receive_application_data = true;
        self.start_outgoing_traffic(sendable_plaintext);
    }

    /// Send any buffered plaintext.  Plaintext is buffered if
    /// written during handshake.
    ///
    /// Stops at the first record the budget has no room for, keeping the
    /// rest buffered for the next call. Returns whether none is left.
    pub(crate) fn flush_plaintext(&mut self, sendable_plaintext: &mut ChunkVecBuffer) -> bool {
        if !self.may_send_application_data {
            return sendable_plaintext.is_empty();
        }

        while let Some(buf) = sendable_plaintext.chunk() {
            let len = buf.len();
            let sent = self.send_plain_non_buffering(buf.into(), Limit::No, false);
            sendable_plaintext.consume_first_chunk(sent);
            if sent < len {
                return false;
            }
        }
        true
    }

    /// Pays for a record of `len` bytes about to be made: the final alert
    /// from the room kept for it if need be, any other from the reserve
    /// and the budget.
    #[must_use = "an unpaid record must not be made"]
    fn pay_record(&mut self, len: usize) -> bool {
        match self.final_alert {
            true => self.sendable_tls.pay_final_alert(len),
            false => self.sendable_tls.pay(len, 1),
        }
    }

    /// Sends `desc` as the connection's final alert at `level`: nothing
    /// goes out after it.
    fn send_final_alert(&mut self, level: AlertLevel, desc: AlertDescription) {
        self.final_alert = true;
        let m = Message::build_alert(level, desc);
        self.send_msg(m, self.record_layer.is_encrypting());
        self.final_alert = false;
    }

    /// Queues `record`, paid for in `sendable_tls` as `paid` bytes, after a
    /// key update waiting to go first. `false` if it went unpaid after all.
    #[must_use = "an unpaid record was not sent"]
    fn queue_paid(&mut self, record: Vec<u8>, paid: usize) -> bool {
        self.perhaps_write_key_update();
        if self.output_unpaid {
            // The key update before it was dropped: a record under the new
            // keys must not go without it. Its payment is given back.
            drop(record);
            self.sendable_tls.refund(paid, self.final_alert);
            return false;
        }
        match self.final_alert {
            true => self.sendable_tls.push_final_alert(record, paid),
            false => self.sendable_tls.push_paid(record, paid),
        }
    }

    pub(crate) fn perhaps_write_key_update(&mut self) {
        if let Some((message, paid)) = self.queued_key_update_message.take() {
            if !self.sendable_tls.push_paid(message, paid) {
                self.output_unpaid = true;
            }
        }
    }

    /// Send a raw TLS message, fragmenting it if needed.
    pub(crate) fn send_msg(&mut self, m: Message<'_>, must_encrypt: bool) {
        {
            if let Protocol::Quic = self.protocol {
                if let MessagePayload::Alert(alert) = m.payload {
                    self.quic.alert = Some(alert.description);
                } else {
                    debug_assert!(
                        matches!(
                            m.payload,
                            MessagePayload::Handshake { .. } | MessagePayload::HandshakeFlight(_)
                        ),
                        "QUIC uses TLS for the cryptographic handshake only"
                    );
                    let mut bytes = Vec::new();
                    m.payload.encode(&mut bytes);
                    self.quic.hs_queue.push_back((must_encrypt, bytes));
                }
                return;
            }
        }
        // Output went unpaid: the connection is failing, and nothing more
        // goes after the gap.
        if self.output_unpaid {
            return;
        }
        if !must_encrypt {
            let msg = &m.into();
            let iter = self.message_fragmenter.fragment_message(msg);
            for m in iter {
                let len = HEADER_SIZE + m.payload.len();
                if !self.pay_record(len)
                    || !self.queue_paid(m.to_unencrypted_opaque().encode(), len)
                {
                    self.output_unpaid = true;
                    return;
                }
            }
        } else {
            self.send_msg_encrypt(m.into());
        }
    }

    /// Takes the plaintext of the application data record being processed:
    /// the connection keeps it, in the buffer the record arrived in.
    pub(crate) fn accept_received_plaintext(&mut self) {
        self.temper_counters.received_app_data();
        self.plaintext_kept = true;
    }

    #[cfg(feature = "tls12")]
    pub(crate) fn start_encryption_tls12(
        &mut self,
        secrets: &ConnectionSecrets,
        side: Side,
    ) -> Result<(), Error> {
        let (dec, enc) = secrets.make_cipher_pair(side, &mut self.crypto_room)?;
        self.record_layer
            .prepare_message_encrypter(enc, secrets.suite().common.confidentiality_limit);
        self.record_layer.prepare_message_decrypter(dec);
        Ok(())
    }

    pub(crate) fn missing_extension(&mut self, why: PeerMisbehaved) -> Error {
        self.send_fatal_alert(AlertDescription::MissingExtension, why)
    }

    fn send_warning_alert(&mut self, desc: AlertDescription) {
        if self.alerts_closed() {
            return;
        }
        warn!("Sending warning alert {desc:?}");
        self.send_warning_alert_no_log(desc);
    }

    pub(crate) fn process_alert(&mut self, alert: &AlertMessagePayload) -> Result<(), Error> {
        // Reject unknown AlertLevels.
        if let AlertLevel::Unknown(_) = alert.level {
            return Err(self.send_fatal_alert(
                AlertDescription::IllegalParameter,
                Error::AlertReceived(alert.description),
            ));
        }

        // If we get a CloseNotify, make a note to declare EOF to our
        // caller.  But do not treat unauthenticated alerts like this.
        if self.may_receive_application_data && alert.description == AlertDescription::CloseNotify {
            self.has_received_close_notify = true;
            return Ok(());
        }

        let err = Error::AlertReceived(alert.description);
        if alert.level != AlertLevel::Warning {
            // RFC 8446 section 6.2: on receipt of a fatal alert the
            // connection is closed at once. Nothing more goes out, not even
            // a close_notify the application asks for.
            self.sending_closed = true;
            return Err(err);
        }

        // Warnings are nonfatal for TLS1.2, but outlawed in TLS1.3
        // (except, for no good reason, user_cancelled).
        self.temper_counters.received_warning_alert()?;
        if self.is_tls13() && alert.description != AlertDescription::UserCanceled {
            return Err(self.send_fatal_alert(AlertDescription::DecodeError, err));
        }

        // Some implementations send pointless `user_canceled` alerts, don't log them
        // in release mode (https://bugs.openjdk.org/browse/JDK-8323517).
        if alert.description != AlertDescription::UserCanceled || cfg!(debug_assertions) {
            warn!("TLS alert warning received: {alert:?}");
        }

        Ok(())
    }

    /// Whether this side may protect or send nothing more: it sent its
    /// `close_notify` or a fatal alert, or received a fatal alert.
    pub(crate) fn sending_closed(&self) -> bool {
        self.sending_closed
    }

    pub(crate) fn send_cert_verify_error_alert(&mut self, err: Error) -> Error {
        self.send_fatal_alert(
            match &err {
                Error::InvalidCertificate(e) => e.clone().into(),
                Error::PeerMisbehaved(_) => AlertDescription::IllegalParameter,
                _ => AlertDescription::HandshakeFailure,
            },
            err,
        )
    }

    pub(crate) fn send_fatal_alert(
        &mut self,
        desc: AlertDescription,
        err: impl Into<Error>,
    ) -> Error {
        // After close_notify the peer may still send; nothing more goes out.
        if self.alerts_closed() {
            return err.into();
        }
        self.send_final_alert(AlertLevel::Fatal, desc);
        self.sending_closed = true;
        err.into()
    }

    /// Queues a `close_notify` warning alert to be sent in the next
    /// [`Connection::write_tls`] call.  This informs the peer that the
    /// connection is being closed.
    ///
    /// Does nothing if any `close_notify` or fatal alert was already sent.
    ///
    /// With a [`BufferBudget`](crate::budget::BufferBudget), it is paid
    /// from the budget, or from the room the connection keeps for its final
    /// alert from its first read. Returns `false`, queuing nothing, only if
    /// neither has room; call it again once there is. Without a budget it
    /// always queues.
    ///
    /// [`Connection::write_tls`]: crate::Connection::write_tls
    #[must_use = "a close_notify the budget had no room for was not queued"]
    pub fn send_close_notify(&mut self) -> bool {
        if self.sending_closed || self.with_control_room(1, Self::queue_close_notify) {
            return true;
        }
        if !self.sendable_tls.keeps_alert_room() {
            return false;
        }
        self.queue_close_notify();
        true
    }

    /// Pays for the room the final alert takes, once, so that it goes out
    /// whatever the budget says when it is sent. `false`, changing nothing,
    /// if the budget has no room.
    #[must_use = "without the room an alert may go unsent"]
    pub(crate) fn keep_alert_room(&mut self) -> bool {
        self.sendable_tls.keep_alert_room()
    }

    /// Queues a `close_notify`, paid for from the room charged for the
    /// output being made.
    pub(crate) fn queue_close_notify(&mut self) {
        if self.sending_closed {
            return;
        }
        debug!("Sending warning alert {:?}", AlertDescription::CloseNotify);
        self.sending_closed = true;
        self.has_sent_close_notify = true;
        self.send_final_alert(AlertLevel::Warning, AlertDescription::CloseNotify);
    }

    pub(crate) fn eager_send_close_notify(
        &mut self,
        outgoing_tls: &mut [u8],
    ) -> Result<usize, EncryptError> {
        self.queue_close_notify();
        self.check_required_size(outgoing_tls, [].into_iter())?;
        Ok(self.write_fragments(outgoing_tls, [].into_iter()))
    }

    fn send_warning_alert_no_log(&mut self, desc: AlertDescription) {
        let m = Message::build_alert(AlertLevel::Warning, desc);
        self.send_msg(m, self.record_layer.is_encrypting());
    }

    /// What [`Self::eager_send_close_notify`] writes: the records queued, a
    /// key update waiting to go, and the alert unless a final alert went
    /// already.
    pub(crate) fn close_notify_len(&self) -> usize {
        let alert = match self.sending_closed {
            true => 0,
            false => HEADER_SIZE + self.record_layer.encrypted_len(2),
        };
        self.encrypted_len(0) + alert
    }

    /// What [`Self::write_plaintext`] writes for `len` bytes: the records
    /// queued before them, a key update waiting to go, and the records the
    /// bytes make.
    pub(crate) fn encrypted_len(&self, len: usize) -> usize {
        let queued = self.sendable_tls.len()
            + self
                .queued_key_update_message
                .as_ref()
                .map_or(0, |(message, _)| message.len());
        let max = self.message_fragmenter.max_fragment_len();
        let records = (len + max - 1) / max;
        let last = len - records.saturating_sub(1) * max;
        let full = records.saturating_sub(1) * (HEADER_SIZE + self.record_layer.encrypted_len(max));
        let tail = match records {
            0 => 0,
            _ => HEADER_SIZE + self.record_layer.encrypted_len(last),
        };
        queued + full + tail
    }

    fn check_required_size<'a>(
        &self,
        outgoing_tls: &mut [u8],
        fragments: impl Iterator<Item = OutboundPlainMessage<'a>>,
    ) -> Result<(), EncryptError> {
        let mut required_size = self.sendable_tls.len();

        for m in fragments {
            required_size += m.encoded_len(&self.record_layer);
        }

        if required_size > outgoing_tls.len() {
            return Err(EncryptError::InsufficientSize(InsufficientSizeError {
                required_size,
            }));
        }

        Ok(())
    }

    fn write_fragments<'a>(
        &mut self,
        outgoing_tls: &mut [u8],
        fragments: impl Iterator<Item = OutboundPlainMessage<'a>>,
    ) -> usize {
        let mut written = 0;

        // Any pre-existing encrypted messages in `sendable_tls` must
        // be output before encrypting any of the `fragments`.
        while let Some(message) = self.sendable_tls.pop() {
            let len = message.len();
            outgoing_tls[written..written + len].copy_from_slice(&message);
            written += len;
        }

        // Each record is sealed where it is written: nothing is allocated.
        for m in fragments {
            let len = m.encoded_len(&self.record_layer);
            self.record_layer
                .encrypt_outgoing_into(m, &mut outgoing_tls[written..written + len]);
            written += len;
        }

        written
    }

    pub(crate) fn set_max_fragment_size(&mut self, new: Option<usize>) -> Result<(), Error> {
        self.message_fragmenter.set_max_fragment_size(new)
    }

    pub(crate) fn get_alpn_protocol(&self) -> Option<&[u8]> {
        self.alpn_protocol.as_ref().map(AsRef::as_ref)
    }

    /// Returns true if the caller should call [`Connection::read_tls`] as soon
    /// as possible.
    ///
    /// If there is pending plaintext data to read with [`Connection::reader`],
    /// this returns false.  If your application respects this mechanism,
    /// only one full TLS message will be buffered by rustls.
    ///
    /// [`Connection::reader`]: crate::Connection::reader
    /// [`Connection::read_tls`]: crate::Connection::read_tls
    pub fn wants_read(&self) -> bool {
        // We want to read more data all the time, except when we have unprocessed plaintext.
        // This provides back-pressure to the TCP buffers. We also don't want to read more after
        // the peer has sent us a close notification.
        //
        // In the handshake case we don't have readable plaintext before the handshake has
        // completed, but also don't want to read if we still have sendable tls.
        self.received_plaintext.is_empty()
            && !self.has_received_close_notify
            && (self.may_send_application_data || self.sendable_tls.is_empty())
    }

    pub(crate) fn current_io_state(&self) -> IoState {
        IoState {
            tls_bytes_to_write: self.sendable_tls.len(),
            plaintext_bytes_to_read: self.received_plaintext.len(),
            peer_has_closed: self.has_received_close_notify,
        }
    }

    pub(crate) fn is_quic(&self) -> bool {
        self.protocol == Protocol::Quic
    }

    pub(crate) fn should_update_key(
        &mut self,
        key_update_request: &KeyUpdateRequest,
    ) -> Result<bool, Error> {
        self.temper_counters.received_key_update_request()?;

        match key_update_request {
            KeyUpdateRequest::UpdateNotRequested => Ok(false),
            // RFC 8446 sections 4.6.3 and 6.1: after its close_notify (or a
            // fatal alert) this side sends no more messages, so it does not
            // answer with a KeyUpdate of its own, nor change its sending keys.
            KeyUpdateRequest::UpdateRequested => {
                Ok(!self.sending_closed && self.queued_key_update_message.is_none())
            }
            _ => Err(self.send_fatal_alert(
                AlertDescription::IllegalParameter,
                InvalidMessage::InvalidKeyUpdate,
            )),
        }
    }

    /// Encrypts a key update notification to go before the next record,
    /// paid for first from the room charged for the output being made.
    pub(crate) fn enqueue_key_update_notification(&mut self) {
        let message = PlainMessage::from(Message::build_key_update_notify());
        let paid = message.borrow_outbound().encoded_len(&self.record_layer);
        if self.output_unpaid || !self.sendable_tls.pay(paid, 1) {
            self.output_unpaid = true;
            return;
        }
        let encrypted = self
            .record_layer
            .encrypt_outgoing(message.borrow_outbound())
            .encode();
        self.queued_key_update_message = Some((encrypted, paid));
    }

    pub(crate) fn received_tls13_change_cipher_spec(&mut self) -> Result<(), Error> {
        self.temper_counters.received_tls13_change_cipher_spec()
    }
}

#[cfg(feature = "std")]
impl CommonState {
    /// Send plaintext application data, fragmenting and
    /// encrypting it as it goes out.
    ///
    /// If internal buffers are too small, or if the traffic keys must be
    /// updated first, this function will not accept all the data.
    pub(crate) fn buffer_plaintext(
        &mut self,
        payload: OutboundChunks<'_>,
        sendable_plaintext: &mut ChunkVecBuffer,
    ) -> usize {
        self.perhaps_write_key_update();
        self.send_plain(payload, Limit::Yes, sendable_plaintext)
    }

    pub(crate) fn send_early_plaintext(&mut self, data: &[u8]) -> usize {
        debug_assert!(self.early_traffic);
        debug_assert!(self.record_layer.is_encrypting());

        if data.is_empty() {
            // Don't send empty fragments.
            return 0;
        }

        self.send_appdata_encrypt(data.into(), Limit::Yes, false)
    }

    /// Encrypt and send some plaintext `data`.  `limit` controls
    /// whether the per-connection buffer limits apply.
    ///
    /// Returns the number of bytes written from `data`: this might
    /// be less than `data.len()` if buffer limits were exceeded.
    fn send_plain(
        &mut self,
        payload: OutboundChunks<'_>,
        limit: Limit,
        sendable_plaintext: &mut ChunkVecBuffer,
    ) -> usize {
        if !self.may_send_application_data {
            // If we haven't completed handshaking, buffer
            // plaintext to send once we do.
            // With a budget, none is taken if it has no room.
            let len = match limit {
                Limit::Yes => sendable_plaintext.append_limited_copy(payload),
                Limit::No => {
                    match sendable_plaintext.append_with(payload.len(), || payload.to_vec()) {
                        true => payload.len(),
                        false => 0,
                    }
                }
            };
            return len;
        }

        self.send_plain_non_buffering(payload, limit, true)
    }
}

/// Describes which sort of handshake happened.
#[derive(Debug, PartialEq, Clone, Copy, fictionet_buf::Fork)]
pub enum HandshakeKind {
    /// A full handshake.
    ///
    /// This is the typical TLS connection initiation process when resumption is
    /// not yet unavailable, and the initial `ClientHello` was accepted by the server.
    Full,

    /// A full TLS1.3 handshake, with an extra round-trip for a `HelloRetryRequest`.
    ///
    /// The server can respond with a `HelloRetryRequest` if the initial `ClientHello`
    /// is unacceptable for several reasons, the most likely if no supported key
    /// shares were offered by the client.
    FullWithHelloRetryRequest,

    /// A resumed handshake.
    ///
    /// Resumed handshakes involve fewer round trips and less cryptography than
    /// full ones, but can only happen when the peers have previously done a full
    /// handshake together, and then remember data about it.
    Resumed,
}

/// Values of this structure are returned from [`Connection::process_new_packets`]
/// and tell the caller the current I/O state of the TLS connection.
///
/// [`Connection::process_new_packets`]: crate::Connection::process_new_packets
#[derive(Debug, Eq, PartialEq)]
pub struct IoState {
    tls_bytes_to_write: usize,
    plaintext_bytes_to_read: usize,
    peer_has_closed: bool,
}

impl IoState {
    /// How many bytes could be written by [`Connection::write_tls`] if called
    /// right now.  A non-zero value implies [`CommonState::wants_write`].
    ///
    /// [`Connection::write_tls`]: crate::Connection::write_tls
    pub fn tls_bytes_to_write(&self) -> usize {
        self.tls_bytes_to_write
    }

    /// How many plaintext bytes could be obtained via [`std::io::Read`]
    /// without further I/O.
    pub fn plaintext_bytes_to_read(&self) -> usize {
        self.plaintext_bytes_to_read
    }

    /// True if the peer has sent us a close_notify alert.  This is
    /// the TLS mechanism to securely half-close a TLS connection,
    /// and signifies that the peer will not send any further data
    /// on this connection.
    ///
    /// This is also signalled via returning `Ok(0)` from
    /// [`std::io::Read`], after all the received bytes have been
    /// retrieved.
    pub fn peer_has_closed(&self) -> bool {
        self.peer_has_closed
    }
}

pub(crate) struct CryptoRequirements {
    pub(crate) bytes: usize,
    pub(crate) signing: Option<usize>,
}

impl From<usize> for CryptoRequirements {
    fn from(bytes: usize) -> Self {
        Self {
            bytes,
            signing: None,
        }
    }
}

/// What a connection does with its state, which is one side's `NextState`.
pub(crate) trait State<Data>: Send + Sync + Sized {
    fn crypto_room(&self) -> Result<CryptoRequirements, Error> {
        Ok(0.into())
    }

    /// Admits, before the next handshake message (`len` bytes, header
    /// included) is taken, what handling it grows in this state's own
    /// storage: a TLS 1.2 client-authentication transcript. `false` changes
    /// nothing, and the message waits.
    fn admit(&mut self, _common: &CommonState, _len: usize) -> bool {
        true
    }

    fn handle(
        self: Box<Self>,
        cx: &mut Context<'_, Data>,
        message: Message<'_>,
    ) -> Result<Box<Self>, Error>;

    fn export_keying_material(
        &self,
        _output: &mut [u8],
        _label: &[u8],
        _context: Option<&[u8]>,
    ) -> Result<(), Error> {
        Err(Error::HandshakeNotComplete)
    }

    fn extract_secrets(&self) -> Result<PartiallyExtractedSecrets, Error> {
        Err(Error::HandshakeNotComplete)
    }

    fn send_key_update_request(&mut self, _common: &mut CommonState) -> Result<(), Error> {
        Err(Error::HandshakeNotComplete)
    }

    fn handle_decrypt_error(&self, _shared: &mut crate::RunState) {}

    fn into_external_state(self: Box<Self>) -> Result<Box<dyn KernelState + 'static>, Error> {
        Err(Error::HandshakeNotComplete)
    }
}

pub(crate) trait Transition<Data>: Send + Sync + Sized {
    type Next<'a>;

    fn crypto_room(&self) -> Result<CryptoRequirements, Error> {
        Ok(0.into())
    }

    /// Admits, before the next handshake message (`len` bytes, header
    /// included) is taken, what handling it grows in this state's own
    /// storage: a TLS 1.2 client-authentication transcript. `false` changes
    /// nothing, and the message waits.
    fn admit(&mut self, _common: &CommonState, _len: usize) -> bool {
        true
    }

    fn handle<'m>(
        self,
        cx: &mut Context<'_, Data>,
        message: Message<'m>,
    ) -> Result<Self::Next<'m>, Error>
    where
        Self: 'm;

    fn export_keying_material(
        &self,
        _output: &mut [u8],
        _label: &[u8],
        _context: Option<&[u8]>,
    ) -> Result<(), Error> {
        Err(Error::HandshakeNotComplete)
    }

    fn extract_secrets(&self) -> Result<PartiallyExtractedSecrets, Error> {
        Err(Error::HandshakeNotComplete)
    }

    fn send_key_update_request(&mut self, _common: &mut CommonState) -> Result<(), Error> {
        Err(Error::HandshakeNotComplete)
    }

    fn handle_decrypt_error(&self, _shared: &mut crate::RunState) {}

    fn kernel(&mut self) -> Option<&mut dyn KernelState> {
        None
    }

    fn into_owned(self) -> Self::Next<'static>;
}

pub(crate) struct Context<'a, Data> {
    pub(crate) shared: &'a mut crate::RunState,
    pub(crate) common: &'a mut CommonState,
    pub(crate) data: &'a mut Data,
    /// Buffered plaintext. This is `Some` if any plaintext was written during handshake and `None`
    /// otherwise.
    pub(crate) sendable_plaintext: Option<&'a mut ChunkVecBuffer>,
}

/// Side of the connection.
#[derive(Clone, Copy, Debug, PartialEq, fictionet_buf::Fork)]
pub enum Side {
    /// A client initiates the connection.
    Client,
    /// A server waits for a client to connect.
    Server,
}

impl Side {
    pub(crate) fn peer(&self) -> Self {
        match self {
            Self::Client => Self::Server,
            Self::Server => Self::Client,
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug, fictionet_buf::Fork)]
pub(crate) enum Protocol {
    Tcp,
    Quic,
}

impl Protocol {
    pub(crate) fn supports_version(&self, version: ProtocolVersion) -> bool {
        match self {
            Self::Quic => version == ProtocolVersion::TLSv1_3,
            Self::Tcp => true,
        }
    }
}

enum Limit {
    #[cfg(feature = "std")]
    Yes,
    No,
}

/// Tracking technically-allowed protocol actions
/// that we limit to avoid denial-of-service vectors.
#[derive(fictionet_buf::Fork)]
struct TemperCounters {
    allowed_warning_alerts: u8,
    allowed_renegotiation_requests: u8,
    allowed_key_update_requests: u8,
    allowed_middlebox_ccs: u8,
}

impl TemperCounters {
    fn received_warning_alert(&mut self) -> Result<(), Error> {
        match self.allowed_warning_alerts {
            0 => Err(PeerMisbehaved::TooManyWarningAlertsReceived.into()),
            _ => {
                self.allowed_warning_alerts -= 1;
                Ok(())
            }
        }
    }

    fn received_renegotiation_request(&mut self) -> Result<(), Error> {
        match self.allowed_renegotiation_requests {
            0 => Err(PeerMisbehaved::TooManyRenegotiationRequests.into()),
            _ => {
                self.allowed_renegotiation_requests -= 1;
                Ok(())
            }
        }
    }

    fn received_key_update_request(&mut self) -> Result<(), Error> {
        match self.allowed_key_update_requests {
            0 => Err(PeerMisbehaved::TooManyKeyUpdateRequests.into()),
            _ => {
                self.allowed_key_update_requests -= 1;
                Ok(())
            }
        }
    }

    fn received_tls13_change_cipher_spec(&mut self) -> Result<(), Error> {
        match self.allowed_middlebox_ccs {
            0 => Err(PeerMisbehaved::IllegalMiddleboxChangeCipherSpec.into()),
            _ => {
                self.allowed_middlebox_ccs -= 1;
                Ok(())
            }
        }
    }

    fn received_app_data(&mut self) {
        self.allowed_key_update_requests = Self::INITIAL_KEY_UPDATE_REQUESTS;
    }

    // cf. BoringSSL `kMaxKeyUpdates`
    // <https://github.com/google/boringssl/blob/dec5989b793c56ad4dd32173bd2d8595ca78b398/ssl/tls13_both.cc#L35-L38>
    const INITIAL_KEY_UPDATE_REQUESTS: u8 = 32;
}

impl Default for TemperCounters {
    fn default() -> Self {
        Self {
            // cf. BoringSSL `kMaxWarningAlerts`
            // <https://github.com/google/boringssl/blob/dec5989b793c56ad4dd32173bd2d8595ca78b398/ssl/tls_record.cc#L137-L139>
            allowed_warning_alerts: 4,

            // we rebuff renegotiation requests with a `NoRenegotiation` warning alerts.
            // a second request after this is fatal.
            allowed_renegotiation_requests: 1,

            allowed_key_update_requests: Self::INITIAL_KEY_UPDATE_REQUESTS,

            // At most two CCS are allowed: one after each ClientHello (recall a second
            // ClientHello happens after a HelloRetryRequest).
            //
            // note BoringSSL allows up to 32.
            allowed_middlebox_ccs: 2,
        }
    }
}

#[derive(Debug, Default, fictionet_buf::Fork)]
pub(crate) enum KxState {
    #[default]
    None,
    Start(#[fork(share)] Arc<dyn SupportedKxGroup>),
    Complete(#[fork(share)] Arc<dyn SupportedKxGroup>),
}

impl KxState {
    pub(crate) fn complete(&mut self) {
        debug_assert!(matches!(self, Self::Start(_)));
        if let Self::Start(group) = self {
            *self = Self::Complete(group.clone());
        }
    }
}

/// Handshake messages being encoded, in storage paid from the step's
/// encoding room until they are sent and freed.
struct Encoding {
    body: Vec<u8>,
    paid: Paid,
}

impl Encoding {
    /// Grows the encoding to hold at least `need` bytes and twice its old
    /// capacity: the replacement and the old allocation paid together while
    /// both live, the old payment returned once it is freed. `false`,
    /// changing nothing, if the budget refuses.
    fn grow_to(&mut self, need: usize) -> bool {
        let old = self.body.capacity();
        let need = need.max(old.saturating_mul(2));
        if !self.paid.grow_by(need) {
            return false;
        }
        let mut grown = Vec::with_capacity(need);
        grown.extend_from_slice(&self.body);
        self.body = grown;
        self.paid.shrink_by(old);
        true
    }
}

#[cfg(kani)]
#[path = "../../verification/tls/kani/encoding.rs"]
mod encoding_proofs;

pub(crate) struct HandshakeFlight<'a, const TLS13: bool> {
    pub(crate) transcript: &'a mut HandshakeHash,
    encoding: Encoding,
}

impl<'a, const TLS13: bool> HandshakeFlight<'a, TLS13> {
    pub(crate) fn new(transcript: &'a mut HandshakeHash, common: &mut CommonState) -> Self {
        Self {
            transcript,
            encoding: common.encoding(),
        }
    }

    pub(crate) fn add(&mut self, hs: HandshakeMessagePayload<'_>) {
        self.add_encoded(|bytes| hs.encode(bytes));
    }

    /// Adds a Certificate message for a chain it borrows
    /// ([`encode_certificate`](crate::msgs::handshake::encode_certificate)).
    pub(crate) fn add_certificate(
        &mut self,
        tls13: Option<(&[u8], Option<&[u8]>)>,
        chain: &[CertificateDer<'_>],
    ) {
        self.add_encoded(|bytes| crate::msgs::handshake::encode_certificate(tls13, chain, bytes));
    }

    /// Admits `more` bytes of messages before they are encoded, for output
    /// whose size the config does not bound (a ticket sealing the
    /// client's chain): room in the output queue for the flight's records,
    /// and an encoding grown into a replacement paid together with the old
    /// allocation while both live, the old payment returned once it is
    /// freed. The replacement holds at least twice the old capacity, so
    /// admitting many messages copies the flight a few times. `false` if
    /// the budget refuses: the messages are not sent.
    pub(crate) fn admit(&mut self, common: &mut CommonState, more: usize) -> bool {
        let Some(need) = self.encoding.body.len().checked_add(more) else {
            return false;
        };
        if need <= self.encoding.body.capacity() {
            return true;
        }
        let (bytes, records) = handshake_room(need, common.message_fragmenter.max_fragment_len());
        common.sendable_tls.reserve(bytes, records) && self.encoding.grow_to(need)
    }

    fn add_encoded(&mut self, encode: impl FnOnce(&mut Vec<u8>)) {
        let body = &mut self.encoding.body;
        let start_len = body.len();
        encode(body);
        self.transcript.add(&body[start_len..]);
    }

    pub(crate) fn finish(self, common: &mut CommonState) {
        let version = match TLS13 {
            true => ProtocolVersion::TLSv1_3,
            false => ProtocolVersion::TLSv1_2,
        };
        common.send_encoding(self.encoding, version, TLS13);
    }
}

#[cfg(feature = "tls12")]
pub(crate) type HandshakeFlightTls12<'a> = HandshakeFlight<'a, false>;
pub(crate) type HandshakeFlightTls13<'a> = HandshakeFlight<'a, true>;

const DEFAULT_RECEIVED_PLAINTEXT_LIMIT: usize = 16 * 1024;
pub(crate) const DEFAULT_BUFFER_LIMIT: usize = 64 * 1024;

#[cfg(all(test, feature = "std"))]
mod nonce_vectors;

#[cfg(all(test, feature = "std"))]
mod close_tests;

#[cfg(all(test, feature = "std"))]
mod dropped_record_tests {
    use super::*;
    use crate::budget::testing::Limit as Budget;
    use crate::crypto::cipher::fakes::{boxed_encrypter as test_cipher, FakeEncrypter};

    /// A record the budget pays for, in an allocation it does not, is
    /// dropped after it took its sequence number: the connection fails, and
    /// nothing is encrypted after the gap, even once there is room.
    #[test]
    fn a_record_dropped_after_encryption_fails_the_connection() {
        let budget = Budget::new(1 << 20);
        let mut common = CommonState::new(Side::Server);
        common.pay_from(Some(crate::budget::BudgetHandle::from_shared(
            budget.clone(),
        )));
        common
            .record_layer
            .set_message_encrypter(test_cipher(FakeEncrypter::Roomy), u64::MAX);
        common.may_send_application_data = true;
        budget.set_limit(budget.used() + 1000);

        let sent = common.send_plain_non_buffering(b"first"[..].into(), Limit::No, false);
        assert_eq!(sent, 0);
        assert_eq!(common.output_paid(), Err(Error::BudgetExhausted));
        let seq = common.record_layer.write_seq();

        budget.set_limit(1 << 20);
        let sent = common.send_plain_non_buffering(b"second"[..].into(), Limit::No, false);
        assert_eq!(sent, 0);
        assert_eq!(
            common.record_layer.write_seq(),
            seq,
            "a record was encrypted after the gap"
        );
        assert!(!common.wants_write());
    }

    /// A record encrypted and then refused by the budget took a sequence
    /// number the peer will expect next. Nothing may go after that hole
    /// (RFC 8446 section 5.3): the connection fails instead.
    #[test]
    fn nothing_goes_out_after_an_overallocated_record() {
        let limit = crate::budget::testing::Limit::new(1 << 20);
        let mut state = CommonState::new(Side::Server);
        state.pay_from(Some(crate::budget::BudgetHandle::from_shared(
            limit.clone(),
        )));
        state.record_layer.set_message_encrypter(
            test_cipher(FakeEncrypter::Overallocating {
                typ: ContentType::ApplicationData,
            }),
            u64::MAX,
        );
        state.may_send_application_data = true;

        let data = [7; 10];
        limit.set_limit(limit.used() + HEADER_SIZE + data.len());
        let sent = state.send_plain_non_buffering(data[..].into(), Limit::No, false);
        assert_eq!(sent, 0);
        assert_eq!(state.record_layer.write_seq(), 1);
        assert_eq!(state.output_paid(), Err(Error::BudgetExhausted));

        limit.set_limit(1 << 20);
        state.send_plain_non_buffering(data[..].into(), Limit::No, false);
        assert!(!state.wants_write(), "a record went out after the hole");
        assert_eq!(state.record_layer.write_seq(), 1);
    }

    /// A key update notification that cannot be queued fails the
    /// connection, and the record that would follow it under the new keys
    /// is not queued without it (RFC 8446 section 4.6.3).
    #[test]
    fn a_record_never_goes_without_the_key_update_before_it() {
        let limit = crate::budget::testing::Limit::new(1 << 20);
        let mut state = CommonState::new(Side::Server);
        state.pay_from(Some(crate::budget::BudgetHandle::from_shared(
            limit.clone(),
        )));
        state.record_layer.set_message_encrypter(
            test_cipher(FakeEncrypter::Overallocating {
                typ: ContentType::Handshake,
            }),
            u64::MAX,
        );
        state.may_send_application_data = true;

        state.enqueue_key_update_notification();
        assert_eq!(state.output_paid(), Ok(()));
        assert!(!state.wants_write());

        // Room for the record and the places of a queue of two chunks, but
        // not for the larger allocation the key update came in.
        let data = [7; 10];
        let places = crate::vecbuf::FIRST_PLACES * crate::vecbuf::PLACE;
        limit.set_limit(limit.used() + HEADER_SIZE + data.len() + places);
        assert_eq!(
            state.send_plain_non_buffering(data[..].into(), Limit::No, false),
            0
        );
        assert_eq!(state.output_paid(), Err(Error::BudgetExhausted));
        assert!(!state.wants_write(), "a record went without its key update");
        assert!(state.sendable_tls.accounted());
    }
}
