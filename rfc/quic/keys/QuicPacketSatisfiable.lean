import QuicKeyProperties
import Quic.Facts.PacketRoundTrip
import Quic.Witnesses.Fixtures
import CryptoSpec.AeadValid

/-!
# A protected packet can be sent and must be received

`QuicSatisfiable` meets the frame-level rules of `rfc/quic` at once. This
file goes down to the packet and the datagram, with the keys RFC 9001
derives and the crypto specification's AEAD_AES_128_GCM:

* the client protects a 1-RTT packet carrying the request "GET" on stream 0
  under the 1-RTT keys of `OneRttKeysOk` (RFC 9001 5.1, 5.3, 6.1), applies
  header protection (5.4) with any header protection primitives, and sends
  it alone in a datagram: `ProtectedDatagramSendOk`, which checks the
  packet rules (`PacketSendOk`), the payload rules (`PayloadSendOk`), the
  AEAD opening of the bytes on the wire and the datagram rules
  (`DatagramSendOk`);
* the server, holding the same keys, receives that datagram and accepts the
  packet with the client's frames: `CoalescedRecvAllowed` and `RecvAllowed`
  with the `accept` outcome;
* the server must process it (RFC 9000 12.3, 12.4, 5.2, RFC 9001 5.4):
  discarding it, buffering it or treating it as a Stateless Reset is not
  allowed (`must_process`).

The theorem holds for every first 1-RTT secret TLS can provide and every
header protection primitive (`HpPrims`): the AEAD is the crypto
specification's AEAD_AES_128_GCM, whose RFC 5116 properties are proved there
(`CryptoSpec.aes128GcmRef_valid`); nothing about AES itself is assumed.
-/

namespace QuicSpec.PacketSatisfiable

open QuicSpec QuicSpec.KeySchedule QuicSpec.KeyProperties QuicSpec.HeaderProtection
  QuicSpec.PacketWire QuicSpec.PacketRoundTrip QuicSpec.WireProofs QuicSpec.Satisfiable

/-! ## Keys -/

/-- The 1-RTT keys of the client's direction (RFC 9001 5.1, 6.1) from the
secret TLS provides, with SHA-256 and AEAD_AES_128_GCM (header protection
AES-128, a 16-byte key). Both endpoints use them: the client to protect,
the server to open. -/
def hpKeys (first : Wire.Bytes) : HpKeys := fun _ v => hpKeyOf CryptoSpec.sha256 16 v (secretAt CryptoSpec.sha256 .v1 first)

def opens (first : Wire.Bytes) : AeadOpen := fun _ v gen ad pn ct =>
  openOf CryptoSpec.sha256 CryptoSpec.aes128GcmRef v (secretAt CryptoSpec.sha256 .v1 first) gen ad pn ct

/-- RFC 9001 5.1, 6.1: they are the keys the rules require. -/
theorem keys_ok (first : Wire.Bytes) :
    OneRttKeysOk CryptoSpec.sha256 CryptoSpec.aes128GcmRef 16 .v1 first (hpKeys first) (opens first) :=
  one_rtt_satisfiable _ _ _ _ _

theorem fromWire_toWire (bs : Bytes) : fromWire (toWire bs) = bs := by
  simp only [fromWire, toWire, List.map_map]
  conv => rhs; rw [← List.map_id bs]
  rfl

theorem toWire_fromWire (bs : Wire.Bytes) : toWire (fromWire bs) = bs := by
  simp only [fromWire, toWire, List.map_map]
  conv => rhs; rw [← List.map_id bs]
  rfl

theorem length_fromWire (bs : Wire.Bytes) : (fromWire bs).length = bs.length := by
  simp [fromWire]

/-- The AEAD key and nonce of generation 0 for packet number `pn`. -/
def key (first : Wire.Bytes) : Wire.Bytes :=
  CryptoSpec.quicKey CryptoSpec.sha256 (cryptoVersion .v1) (secretAt CryptoSpec.sha256 .v1 first 0)
    CryptoSpec.aes128GcmRef.params.keyLen

def nonce (first : Wire.Bytes) (pn : Nat) : Wire.Bytes :=
  CryptoSpec.xorNonce (CryptoSpec.quicIv CryptoSpec.sha256 (cryptoVersion .v1)
    (secretAt CryptoSpec.sha256 .v1 first 0) CryptoSpec.aes128GcmRef.params) pn

theorem length_key (first : Wire.Bytes) : (key first).length = 16 :=
  CryptoSpec.length_expandLabel CryptoSpec.sha256_valid _ _ _ _

theorem length_nonce (first : Wire.Bytes) (pn : Nat) : (nonce first pn).length = 12 := by
  rw [nonce, CryptoSpec.length_xorNonce]
  exact CryptoSpec.length_expandLabel CryptoSpec.sha256_valid _ _ _ _

theorem length_hpKey (first : Wire.Bytes) (pt : PacketType) (v : Version) :
    (hpKeys first pt v).length = 16 := by
  simp only [hpKeys, hpKeyOf, length_fromWire]
  exact CryptoSpec.length_expandLabel CryptoSpec.sha256_valid _ _ _ _

/-- AEAD_AES_128_GCM encryption of `plain` with associated data `ad`, as the
sender computes it (RFC 9001 5.3). -/
@[irreducible] def protect (first : Wire.Bytes) (pn : Nat) (plain ad : Bytes) : Bytes :=
  fromWire (CryptoSpec.gcmSeal CryptoSpec.aes128 (key first) (nonce first pn) (toWire plain) (toWire ad))

theorem admits (first : Wire.Bytes) (pn : Nat) {plain ad : Bytes} (hp : plain.length ≤ 1000)
    (ha : ad.length ≤ 1000) :
    CryptoSpec.aes128GcmRef.params.Admits (key first) (nonce first pn) (toWire plain) (toWire ad) := by
  refine ⟨length_key first, ?_, ?_, ?_, ?_⟩ <;>
    simp [length_nonce, toWire, CryptoSpec.aes128GcmRef, CryptoSpec.aeadOf, CryptoSpec.AeadAlg.params] <;>
    omega

theorem encrypt_eq (first : Wire.Bytes) (pn : Nat) {plain ad : Bytes} (hp : plain.length ≤ 1000)
    (ha : ad.length ≤ 1000) :
    CryptoSpec.aes128GcmRef.encrypt (key first) (nonce first pn) (toWire plain) (toWire ad) =
      some (toWire (protect first pn plain ad)) := by
  simp only [protect, toWire_fromWire, CryptoSpec.aes128GcmRef, CryptoSpec.aeadOf]
  exact ite_eq_left_of_eq_true _ _ (eq_true (admits first pn hp ha))

/-- RFC 5116 2.2 for the crypto specification's AEAD_AES_128_GCM: the
server's opening of what the client protected returns the client's
plaintext. -/
theorem opens_protect (first : Wire.Bytes) (pn : Nat) {plain ad : Bytes} (hp : plain.length ≤ 1000)
    (ha : ad.length ≤ 1000) :
    opens first .oneRtt .v1 0 ad pn (protect first pn plain ad) = some plain := by
  have := CryptoSpec.aes128GcmRef_valid.decrypt_encrypt _ _ _ _ _ (encrypt_eq first pn hp ha)
  simp only [opens, openOf]
  rw [show CryptoSpec.quicKey CryptoSpec.sha256 (cryptoVersion .v1) (secretAt CryptoSpec.sha256 .v1 first 0)
      CryptoSpec.aes128GcmRef.params.keyLen = key first from rfl]
  rw [show CryptoSpec.xorNonce (CryptoSpec.quicIv CryptoSpec.sha256 (cryptoVersion .v1)
      (secretAt CryptoSpec.sha256 .v1 first 0) CryptoSpec.aes128GcmRef.params) pn = nonce first pn from rfl]
  rw [this]
  simp [fromWire_toWire]

theorem length_protect (first : Wire.Bytes) (pn : Nat) {plain ad : Bytes} (hp : plain.length ≤ 1000)
    (ha : ad.length ≤ 1000) : (protect first pn plain ad).length = plain.length + 16 := by
  have := CryptoSpec.aes128GcmRef_valid.length_encrypt _ _ _ _ _ (encrypt_eq first pn hp ha)
  rw [show (protect first pn plain ad).length = (toWire (protect first pn plain ad)).length by simp [toWire], this]
  simp [toWire, CryptoSpec.aes128GcmRef, CryptoSpec.aeadOf, CryptoSpec.AeadAlg.params]

/-! ## The client's packet -/

/-- The connection ID the server issued with sequence number 0. -/
def serverCid : Bytes := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The request on stream 0, with the FIN. -/
def frame : Frame := .stream 0 0 request true

/-- Its encoding: the plaintext the client protects. -/
def plain : Bytes := frameBytes frame

theorem plain_eq : plain = [0x0f, 0, 0, 3, 0x47, 0x45, 0x54] := by decide

/-- 17.3.1: Header Form 0, Fixed Bit 1, spin 0, reserved 0, Key Phase 0,
Packet Number Length 1; the server's connection ID; packet number 0. The
associated data of RFC 9001 5.3. -/
def header : Bytes := [0x40] ++ serverCid ++ [0]

/-- The protected payload (RFC 9001 5.3). -/
def ct (first : Wire.Bytes) : Bytes := protect first 0 plain header

/-- The packet, with header protection removed. -/
def packet (first : Wire.Bytes) : Packet := .oneRtt false 0 false serverCid 1 0 (ct first)

/-- Its image before header protection. -/
def image (first : Wire.Bytes) : Bytes := header ++ ct first

/-- The bytes on the wire: header protection applied (RFC 9001 5.4.1) with
the 1-RTT header protection key and AES-128 (5.4.3) as the primitives `P`
compute it. -/
@[irreducible] def wire (P : HpPrims) (first : Wire.Bytes) : Bytes :=
  hpApply (hpMask P .aes128 (hpKeys first .oneRtt .v1) (hpSample 9 (image first))) 9 (image first)

theorem length_ct (first : Wire.Bytes) : (ct first).length = 23 := by
  rw [ct, length_protect _ _ (by rw [plain_eq]; decide) (by decide), plain_eq]
  rfl

theorem length_header : header.length = 10 := by decide

theorem length_wire (P : HpPrims) (first : Wire.Bytes) : (wire P first).length = 33 := by
  rw [wire, length_hpApply, image, List.length_append, length_ct, length_header]

theorem packet_image (first : Wire.Bytes) : PacketImage 8 (packet first) (image first) 9 := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, by decide, by rw [length_ct]; decide, rfl, ?_⟩
  rfl

theorem opens_ct (first : Wire.Bytes) :
    opens first .oneRtt .v1 0 ((image first).take 10) 0 (ct first) = some plain := by
  have : (image first).take 10 = header := by
    rw [image, List.take_append_of_le_length (by decide)]
    rfl
  rw [this]
  exact opens_protect _ _ (by rw [plain_eq]; decide) (by decide)

/-! ## What the client knows when it sends -/

/-- The client after its handshake: it sent Initial and Handshake packets
(number 0 in each space), learned the server's connection ID from the
server's Initial, installed 1-RTT keys of generation 0, and confirmed the
handshake; it uses AEAD_AES_128_GCM and has protected nothing with the
1-RTT keys yet. -/
def clientPkt : PacketSendCtx where
  role := .client
  sentPacketNumbers := fun sp => if sp = .appData then [] else [0]
  largestAcked := fun _ => none
  spinEnabled := false
  spinPolicy := ⟨0, 1, true, false, True⟩
  spinEvents := []
  spinSelector := 0
  originalVersion := .v1
  negotiatedVersion := .v1
  peerTransportParametersProcessed := True
  initialAbandoned := True
  processedOneRtt := True
  oneRttKeysInstalled := True
  clientDcid := .established serverCid
  retryReceived := none
  firstScid := [11, 12, 13, 14, 15, 16, 17, 18]
  firstHello := []
  clientFirstScid := []
  peerIssuedCids := []
  peerIssuedCidSeqs := [(0, serverCid)]
  dcidRetired := False
  keys := ⟨0, 0, True, fun _ => False⟩
  suite := .aes128gcm
  smallPackets := false
  protectedCount := fun _ _ _ => 0
  integrityReached := False
  tokenVersion := fun _ => none
  ticketVersion := none

/-- The path to the server is validated (RFC 9000 8.1) and carries 1200-byte
datagrams (14). -/
def clientDg : DatagramSendCtx := ⟨.client, False, 0, 0, false, 1200, False⟩

/-- The frame-level context of the packet: the client's 1-RTT context of
`QuicSatisfiable` (`clientCtx`), as `ProtectedPacketsSendOk` sets its packet
type. -/
def fcOne : SendCtx := { clientCtx with pt := .oneRtt }

/-- The sent packet. -/
def sent (P : HpPrims) (first : Wire.Bytes) : SentPacket := ⟨packet first, [frame], wire P first⟩

theorem frame_fields : FieldsOk frame := by
  simp [frame, FieldsOk, request, varintMax, Wire.Varint.max]

/-- RFC 9000 2.2, 3.1, 4.1, 12.4, 19.8: the payload meets the sender
rules. -/
theorem payload_ok : PayloadSendOk fcOne clientSend [frame] plain := by
  refine ⟨?_, ?_, by simp, .cons ?_ .nil, frames_enc_exists (fun f m => by
    simp only [List.mem_singleton] at m; subst m; exact frame_fields)⟩
  · refine ⟨by simp [fcOne, clientCtx, varintMax, Wire.Varint.max], fun _ => by
      simp [fcOne, clientCtx, varintMax, Wire.Varint.max], fun _ => by simp [fcOne, clientCtx], by simp [fcOne, clientCtx]⟩
  · refine ⟨?_, fun _ => by simp [clientSend], fun _ _ => rfl, by simp [clientSend]⟩
    simp only [clientSend]
    exact (sum_zero _).symm
  · refine ⟨by simp [frame, Frame.PermittedIn, Frame.pkts, fcOne, clientCtx], ?_, ?_⟩
    · intro s hs
      simp only [frame, Frame.streamId?, Option.some.injEq] at hs
      subst hs
      refine ⟨fun _ => by decide, fun h => by simp [fcOne, clientCtx, streamInitiator] at h,
        fun _ => ⟨by simp [RecvOnly, streamDir], by simp [clientSend], by simp [clientSend]⟩,
        fun h => h.elim⟩
    · simp only [frame]
      refine ⟨by simp [clientSend], by simp [clientSend], by
        simp [request, varintMax, Wire.Varint.max], by simp [fcOne, clientCtx, request], ?_,
        by simp [clientSend], fun _ => by simp [clientSend]⟩
      simp [SendState.advance, clientSend, fcOne, clientCtx, request]

/-- RFC 9000 12.3, 17.1, 17.3.1, 17.4, 5.1, 7.2; RFC 9001 5.3, 5.4, 6, 6.6:
the client's packet meets every sender rule for a protected packet. -/
theorem packet_ok (P : HpPrims) (first : Wire.Bytes) :
    ProtectedPacketSendOk clientPkt fcOne clientSend P (hpKeys first) (opens first)
      (packet first) 0 0 [frame] (wire P first) := by
  refine ⟨rfl, rfl, by simp [fcOne, clientCtx, clientPkt, packet, Packet.dcid],
    by simp [fcOne, clientCtx, clientPkt], fun h => absurd rfl h, ?_, ?_, ?_,
    fun _ h => by simp [fcOne, clientCtx] at h, by simp [SmallPacketOk, clientPkt],
    plain, image first, 9, payload_ok, packet_image first, opens_ct first, ?_⟩
  · refine ⟨fun pt h => ?_, fun sp n h => ?_, fun pt h => ?_, fun h => by simp [clientPkt] at h, ?_⟩
    · simp only [packet, Packet.packetType?, Option.some.injEq] at h
      subst h
      simp [clientPkt, ConfWithin, aeadFor]
    · simp only [clientPkt] at h
      split at h <;> simp_all [pnMax]
    · simp only [packet, Packet.packetType?, Option.some.injEq] at h
      subst h
      refine ⟨by simp [pnMax], ?_⟩
      simp [clientPkt, PacketType.space, PnSequenceOk, PnIncreasing, pnMax]
    · show DcidSendOk clientPkt serverCid ∧ (0 : Nat) = 0 ∧
        SpinBitOk .client false ⟨0, 1, true, false, True⟩ 0 [] false ∧
        OneRttGenOk ⟨0, 0, True, fun _ => False⟩ 0 ∧ false = keyPhaseOf 0 ∧ PnLenOk none 0 1 ∧
        0 = pnTruncate 0 1 ∧ 1 + (ct first).length ≥ 4 + hpSampleLen
      refine ⟨⟨fun _ => .inl rfl, fun h => by simp [clientPkt] at h, fun h => h⟩, rfl,
        ⟨⟨⟨by decide, by decide, trivial⟩, by decide, fun h => by simp at h⟩, fun h => by simp at h⟩,
        by simp [OneRttGenOk], by decide, by simp [PnLenOk], by decide, by rw [length_ct]; decide⟩
  · intro _ retry h
    simp [clientPkt] at h
  · intro _ h
    have := h .initial
    simp [clientPkt] at this
  · refine ⟨length_hpKey _ _ _, ?_, by rw [wire]; rfl⟩
    unfold SampleComplete
    rw [image, List.length_append, length_ct, length_header]
    decide

/-- RFC 9000 12.2, 14.1, 8, 8.2: the datagram that carries the packet alone
meets the datagram rules. -/
theorem datagram_ok (P : HpPrims) (first : Wire.Bytes) :
    ProtectedDatagramSendOk clientDg clientPkt clientCtx clientSend P (hpKeys first) (opens first)
      [(sent P first, 0, 0)] (wire P first) := by
  have one : ProtectedPacketSendOk clientPkt { clientCtx with pt := PacketType.oneRtt } clientSend P
      (hpKeys first) (opens first) (sent P first).hdr 0 0 (sent P first).frames (sent P first).wire :=
    packet_ok P first
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact .cons rfl one .nil
  refine ⟨by simp, by simp [sent], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p m h
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at m
    subst m
    simp [sent, packet] at h
  · intro i h
    simp at h
  · intro p mp q mq
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at mp mq
    subst mp mq
    rfl
  · intro _ h
    obtain ⟨p, m, init⟩ := h
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at m
    subst m
    simp [SentPacket.isInitial, sent, packet, Packet.packetType?] at init
  · intro h
    simp [clientDg] at h
  · intro h
    simp [clientDg] at h
  · intro h
    obtain ⟨p, m, d, hd⟩ := h
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at m
    subst m
    simp [sent, frame] at hd
  · intro h
    obtain ⟨p, m, d, hd⟩ := h
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at m
    subst m
    simp [sent, frame] at hd
  · intro p m
    simp [SmallPacketOk, clientDg]
  · intro h
    simp [clientDg] at h

/-! ## The server receives it -/

/-- The server after the handshake, as the datagram `w` arrives: it issued
`serverCid` (sequence 0), processed Initial and Handshake packets numbered 0
and no 1-RTT packet yet, holds the current and next 1-RTT receive keys
(RFC 9001 6.3), knows the client's handshake is confirmed, and has no
Stateless Reset token to check. The datagram facts (length, last 16 bytes,
first packet, a packet processed) are those `CoalescedRecvAllowed` derives
from `w`. -/
def serverConn (w : Bytes) : RecvConn where
  role := .server
  cidLen := 8
  originalVersion := .v1
  negotiatedVersion := .v1
  originalDcid := [9, 9, 9, 9, 9, 9, 9, 9]
  retryScid := none
  sawServerInitialOrRetry := False
  datagramLen := w.length
  expected := fun sp => if sp = .appData then 0 else 1
  processed := fun sp n => sp ≠ .appData ∧ n = 0
  dropBelow := fun _ => 0
  initialAbandoned := True
  helloBeforeRetry := none
  curGen := 0
  pnGen := fun _ => none
  peerUpdateUnacked := False
  firstInDatagram := True
  datagramProcessed := True
  datagramTail := w.drop (w.length - 16)
  resetTokens := []
  peerScid := some [11, 12, 13, 14, 15, 16, 17, 18]
  pnsBeforeRetry := fun _ _ => False
  authFailures := 0
  smallRecv := false
  keysHeld := fun pt v g => pt = .oneRtt ∧ v = .v1 ∧ g ≤ 1
  oneRttKeysReady := True
  peerHandshakeConfirmed := True
  acknowledgedCurrentKeyPhase := False
  peerMayUpdate := True
  nextKeysDeferred := False
  localCids := [serverCid]
  activeIssuedCids := [serverCid]
  issuedCidSeqs := [(0, serverCid)]
  addrMatches := False

/-- RFC 9000 5.1.1, 12.3; RFC 9001 6.1, 6.3: the server's state meets the
receiver requirements. -/
theorem serverConn_ok (w : Bytes) : RecvConnOk (serverConn w) := by
  refine ⟨by simp [serverConn], fun sp => ?_, fun sp => by simp [serverConn], fun _ => trivial,
    by simp [serverConn], fun h => h.elim, fun c m => m, fun c m => ⟨0, by simpa [serverConn] using m⟩,
    fun n d m h h' => ?_, fun _ => ⟨by simp [serverConn], fun _ _ => by simp [serverConn],
      fun h => by simp [serverConn] at h⟩, fun _ h => absurd ⟨0, by simp [serverConn]⟩ h⟩
  · simp only [serverConn, pnMax]
    split <;> omega
  · simp only [serverConn, List.mem_singleton, Prod.mk.injEq] at h h'
    rw [h.1, h'.1]

theorem image_eq (first : Wire.Bytes) : image first = 0x40 :: (serverCid ++ 0 :: ct first) := by
  simp [image, header]

/-- The first byte of the wire: Header Form 0, Fixed Bit 1. -/
theorem wire_short (P : HpPrims) (first : Wire.Bytes) : ¬ IsLong (wire P first) := by
  rw [wire, isLong_hpApply _ _ _ (by decide), image_eq]
  simp [IsLong, byte0]

theorem wire_fixed (P : HpPrims) (first : Wire.Bytes) : FixedBit (wire P first) := by
  rw [wire, fixedBit_hpApply _ _ _ (by decide), image_eq]
  simp [FixedBit, byte0]

theorem wire_longType (P : HpPrims) (first : Wire.Bytes) : longTypeOf? (wire P first) = none := by
  have := wire_short P first
  unfold IsLong at this
  simp [longTypeOf?, this]

theorem take_drop_image (first : Wire.Bytes) : ((image first).drop 1).take 8 = serverCid := by
  rw [image_eq]
  simp [serverCid]

/-- 17.3.1: the Destination Connection ID is in the clear. -/
theorem wire_dcid (P : HpPrims) (first : Wire.Bytes) : WireDcid 8 (wire P first) serverCid := by
  refine .inr ⟨wire_short P first, by rw [length_wire]; decide, ?_⟩
  rw [← take_drop_image first]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  split
  · rw [wire, getElem?_hpApply _ _ _ (by omega) (by omega)]
  · rfl

theorem dcid_matches (P : HpPrims) (first : Wire.Bytes) : DcidMatches (serverConn (wire P first)) (wire P first) :=
  ⟨serverCid, wire_dcid P first, .inl ⟨by decide, by simp [serverConn]⟩⟩

/-- RFC 9000 5.2, 17.2, 17.3.1, 14.1, 7.2: no header rule requires the
server to discard the packet. -/
theorem no_header_discard (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    ¬ MustDiscardHeader (serverConn (wire P first)) gcm (wire P first) := by
  have short := wire_short P first
  have lt := wire_longType P first
  have fixed := wire_fixed P first
  have dcm := dcid_matches P first
  unfold MustDiscardHeader
  simp only [dcm, not_true, false_or]
  simp [lt, short, fixed, serverConn]

/-- RFC 9000 17.1: the server, which has processed no 1-RTT packet,
reconstructs packet number 0. -/
theorem pn_decode : PnDecode 0 1 0 0 := by
  unfold PnDecode
  decide

theorem key_gen (w : Bytes) (first : Wire.Bytes) : KeyGenAllowed (serverConn w) (packet first) .oneRtt 0 :=
  ⟨⟨rfl, rfl, by decide⟩, rfl, .inl rfl⟩

/-- RFC 9000 17.3.1, RFC 9001 5.3, 5.4: the server decodes the client's
packet and the plaintext the client protected. -/
theorem server_decodes (P : HpPrims) (first : Wire.Bytes) :
    ∃ bs, FramesEnc [frame] bs ∧
      Decoded (serverConn (wire P first)) P .aes128gcm (hpKeys first) (opens first) (wire P first)
        (packet first) .oneRtt 0 0 (some bs) := by
  obtain ⟨bs, ok, d⟩ := oneRtt_decoded (rc := serverConn (wire P first)) (packet_ok P first) rfl rfl rfl
    (key_gen _ first) pn_decode
  exact ⟨bs, ok.2.2.2.2, d⟩

theorem accepts_payload {bs : Bytes} (enc : FramesEnc [frame] bs) :
    PayloadAcceptAllowed serverPacket serverRecv bs [frame] := by
  refine ⟨server_recv_ok, fun h => ?_, _, frames_parse enc, rfl, ?_⟩
  · have := (frames_empty enc).mpr h
    simp at this
  · intro e h
    cases h with
    | head v => exact no_stream_violation v
    | tail rest => cases rest

/-- RFC 9000 12.3, 12.4, 17.3.1, RFC 9001 5.4, 6.6: the server may accept the
packet with the client's frames. -/
theorem server_accepts (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    RecvAllowed (serverConn (wire P first)) gcm P .aes128gcm (hpKeys first) (opens first) serverRecv
      (some 0) (wire P first) (.accept (packet first) 0 [frame]) := by
  obtain ⟨bs, enc, d⟩ := server_decodes P first
  refine ⟨serverConn_ok _, server_recv_ok, rfl,
    fun _ => ⟨serverCid, wire_dcid P first, by simp [serverConn]⟩, ?_⟩
  refine ⟨no_header_discard gcm P first, by simp [serverConn, IntegWithin], .oneRtt, 0, bs, d,
    ⟨by simp [serverConn, PacketType.space], by simp [serverConn]⟩, rfl, by simp [serverConn], ?_,
    accepts_payload enc⟩
  rintro ⟨-, q, h, -, hq, -⟩
  simp [serverConn] at hq

/-- RFC 9000 12.2, 10.3.1: the datagram, received whole, with the server's
one receive attempt. -/
def attempt (P : HpPrims) (first : Wire.Bytes) : ReceiveAttempt :=
  ⟨serverConn (wire P first), some 0, .accept (packet first) 0 [frame]⟩

theorem datagram_received (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    CoalescedRecvAllowed gcm P .aes128gcm (hpKeys first) (opens first) serverRecv (wire P first)
      [attempt P first] := by
  have ne : wire P first ≠ [] := by
    intro h
    have := length_wire P first
    rw [h] at this
    simp at this
  refine ⟨[wire P first], wire P first, serverCid,
    .packet ne (.inl ⟨wire_short P first, rfl, rfl⟩) .empty, rfl,
    ⟨attempt P first, rfl, .inl (wire_dcid P first)⟩, ?_, ?_⟩
  · refine .cons ?_ (fun next rest h => by simp at h) .nil
    simp only [serverRecv, Bool.false_eq_true, ite_false]
    exact .inl (server_accepts gcm P first)
  · intro i a h
    match i, h with
    | 0, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨rfl, rfl, by simp [attempt, serverConn], ?_⟩
      simp only [attempt, serverConn, List.mem_singleton, true_iff]
      exact ⟨_, rfl, _, _, _, rfl⟩

/-! ## Doing nothing with it is not allowed -/

/-- RFC 9000 12.3 ("A receiver MUST discard a newly unprotected packet
unless it is certain that it has not processed another packet with the same
packet number from the same packet number space" holds the other way: a packet it is certain is
new, that decrypts and whose frames break no rule, is not among the
packets it may discard), 5.2 and 12.2 (discarding or buffering is allowed
only for packets that cannot be processed), 10.3.1 (only a datagram ending
in a stateless reset token is a Stateless Reset): the server may not drop,
buffer or treat as a reset the client's packet. Its only allowed outcomes
are to process the packet or, where a rule allows, to close. -/
theorem must_process (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    let rc := serverConn (wire P first)
    let recv := RecvAllowed rc gcm P .aes128gcm (hpKeys first) (opens first) serverRecv (some 0) (wire P first)
    ¬ recv .discard ∧ ¬ recv .buffer ∧ ¬ recv .statelessReset := by
  intro rc recv
  obtain ⟨bs, -, d⟩ := server_decodes P first
  have short := wire_short P first
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨-, -, -, -, -, -, h⟩
    rcases h with hd | nd | ⟨p, pt, full, ⟨gen, dn⟩, all⟩ | ⟨p, pt, full, gen, pl, ds, why⟩
    · exact no_header_discard gcm P first hd
    · exact nd ⟨_, _, _, _, _, d⟩
    · obtain ⟨rfl, rfl, rfl, -⟩ := short_decoded_unique short d dn
      have := all 0 (some bs) ⟨⟨rfl, rfl, by decide⟩, rfl, .inl rfl⟩ d
      cases this
    · obtain ⟨-, rfl, rfl, -⟩ := short_decoded_unique short d ds
      rcases why with nc | ⟨cl, -⟩ | ⟨-, pti, -⟩ | ⟨pti, -⟩
      · exact nc ⟨by simp [rc, serverConn, PacketType.space], by simp [rc, serverConn]⟩
      · simp [rc, serverConn] at cl
      · cases pti
      · cases pti
  · rintro ⟨-, -, -, -, -, -, -, -, -, nd⟩
    exact nd ⟨_, _, _, _, _, d⟩
  · rintro ⟨-, -, -, -, ⟨-, mem⟩⟩
    simp [rc, serverConn] at mem

/-! ## All at once -/

/-- RFC 9000 12 to 14 and 17, RFC 9001 5 and 6: for every 1-RTT secret TLS
can provide and every header protection primitive, with the keys RFC 9001
derives from that secret (`OneRttKeysOk`) and the crypto specification's
AEAD_AES_128_GCM, there is a datagram the client may send carrying its
request in a protected 1-RTT packet, the server may receive it and accept
the packet with the client's frames, and the server may not discard,
buffer or treat it as a Stateless Reset. -/
theorem satisfiable (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    OneRttKeysOk CryptoSpec.sha256 CryptoSpec.aes128GcmRef 16 .v1 first (hpKeys first) (opens first) ∧
    ProtectedDatagramSendOk clientDg clientPkt clientCtx clientSend P (hpKeys first) (opens first)
      [(sent P first, 0, 0)] (wire P first) ∧
    CoalescedRecvAllowed gcm P .aes128gcm (hpKeys first) (opens first) serverRecv (wire P first)
      [attempt P first] ∧
    (let recv := RecvAllowed (serverConn (wire P first)) gcm P .aes128gcm (hpKeys first) (opens first)
        serverRecv (some 0) (wire P first);
      recv (.accept (packet first) 0 [frame]) ∧
      ¬ recv .discard ∧ ¬ recv .buffer ∧ ¬ recv .statelessReset) :=
  ⟨keys_ok first, datagram_ok P first, datagram_received gcm P first, server_accepts gcm P first,
    must_process gcm P first⟩

#print axioms satisfiable

end QuicSpec.PacketSatisfiable
