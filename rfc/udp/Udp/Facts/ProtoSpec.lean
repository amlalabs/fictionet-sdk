import Udp.Spec.ProtoSpec
import WirePrelude

section

namespace Udp
/-! ## Facts about the spec itself -/

/-- Without options no source route changes the addresses. -/
@[simp] theorem sourceRouted_nil (addrs : IpAddrs) : sourceRouted addrs [] = addrs := by
  unfold sourceRouted
  rw [FictionetSpec.Ip.frameIpv4Options]
  cases addrs <;> rfl

/-- IPv6 has no source route in IP options. -/
theorem checksumAddrs_v6 {ctx : SendCtx} (v6 : ctx.addrs.isV6 = true) :
    ctx.checksumAddrs = routingAddrs ctx.addrs ctx.route ctx.routeSegmentsLeft := by
  unfold SendCtx.checksumAddrs routingAddrs
  cases is : ctx.addrs with
  | v4 => rw [is] at v6; cases v6
  | v6 => split <;> [split <;> rfl; rfl]

/-- Logging is a recommendation, not a requirement for discard
(RFC 8200 8.1). This helper does not assert recommended reception. -/
theorem rejectWithoutLogs {ctx : RecvCtx} {b : Bytes} {e : RecvError}
    (h : RejectAllowed ctx b e) : Receive ctx b (.reject e false false) :=
  ⟨h, Or.inl rfl⟩

/-- An allowed discard, with the zero-checksum error logged apart from the
standard log exactly when the packet has it (RFC 8200 8.1; RFC 6936
section 4, items 8 and 9), is recommended reception. -/
theorem rejectRecommended {ctx : RecvCtx} {b : Bytes} {e : RecvError}
    (h : RejectAllowed ctx b e) : ∃ zeroLogged, ReceiveRecommended ctx b (.reject e false zeroLogged) := by
  classical
  by_cases hz : ZeroChecksumError ctx b
  · refine ⟨true, ⟨h, Or.inr hz⟩, fun _ e' l z ho => ?_⟩
    cases ho
    exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨false, ⟨h, Or.inl rfl⟩, fun hz' => absurd hz' hz⟩

/-- An accepted datagram has no zero-checksum error to log. -/
theorem acceptRecommended {ctx : RecvCtx} {b : Bytes} {d : Delivered}
    (h : AcceptAllowed ctx b d) : ReceiveRecommended ctx b (.accept d) :=
  ⟨h, fun _ _ _ _ ho => by cases ho⟩

/-- Every byte input has a recommended outcome for a coherent IP delivery
context (RFC 768; RFC 1122 3.2.1.3 and 4.1.3.5). -/
theorem receiveRecommended_total (ctx : RecvCtx) (b : Bytes) (hi : SpecificDestinationValid ctx) :
    ∃ o, ReceiveRecommended ctx b o := by
  classical
  have rej : ∀ e, RejectAllowed ctx b e → ∃ o, ReceiveRecommended ctx b o := fun e h =>
    (rejectRecommended h).elim fun z hz => ⟨_, hz⟩
  cases hs : ctx.sourceInvalid
  · cases hp : parseHeader b with
    | none => exact rej .truncatedHeader hp
    | some h =>
      by_cases hmin : h.length < headerLen
      · exact rej .lengthBelowMinimum ⟨h, hp, hmin⟩
      by_cases hmax : b.length < h.length
      · exact rej .lengthExceedsPayload ⟨h, hp, hmax⟩
      have hl : LengthOk b h := ⟨by omega, by omega⟩
      by_cases hz : h.checksum = noChecksum
      · by_cases hperm : ZeroChecksumPermitted ctx h.dstPort
        · by_cases hav : ZeroChecksumAddressesValid ctx h.dstPort
          · cases hr : RefusesNoChecksum ctx
            · exact ⟨.accept (Delivered.mk (replyPort h.srcPort) h.dstPort (datagramData b h)
                  ctx.addrs false ctx.specificDestination),
                acceptRecommended ⟨h, hp, hl, hs, Or.inr ⟨hz, hperm, hav, hr, rfl⟩, rfl, rfl, rfl,
                  rfl, rfl, hi⟩⟩
            · exact rej .noChecksumRefused ⟨h, hp, hz, hperm, hr⟩
          · exact rej .zeroChecksumAddresses ⟨h, hp, hz, hperm, hav⟩
        · exact rej .zeroChecksumIPv6 ⟨h, hp, hz, hperm⟩
      · by_cases hm : ChecksumMatches ctx b h
        · exact ⟨.accept (Delivered.mk (replyPort h.srcPort) h.dstPort (datagramData b h) ctx.addrs
              true ctx.specificDestination),
            acceptRecommended ⟨h, hp, hl, hs, Or.inl ⟨hz, hm, rfl⟩, rfl, rfl, rfl, rfl, rfl, hi⟩⟩
        · exact rej .checksumMismatch ⟨h, hp, hl, hz, hm⟩
  · exact rej .invalidSource hs

/-- Every byte input has an allowed outcome for a coherent IP delivery
context (RFC 768; RFC 1122 3.2.1.3 and 4.1.3.5). -/
theorem receive_total (ctx : RecvCtx) (b : Bytes) (hi : SpecificDestinationValid ctx) :
    ∃ o, Receive ctx b o :=
  (receiveRecommended_total ctx b hi).elim fun o h => ⟨o, h.1⟩

def exAddrs6ProtoSpecEx : IpAddrs :=
  .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [2]) rfl rfl

theorem exZeroError (length : UInt8) :
    ZeroChecksumError { addrs := exAddrs6ProtoSpecEx, sourceInvalid := false }
      [0, 0, 0, 53, 0, length, 0, 0] :=
  ⟨⟨0, 53, be16 0 length, 0⟩, rfl, rfl, rfl, fun ht => Bool.false_ne_true ht⟩

theorem toWire_beBytes (w n : Nat) : toWire (beBytes w n) = Wire.beBytes w n := by
  simp only [toWire, beBytes, List.map_map]
  exact List.map_id' _

/-- The two octets of a 16-bit value read back as that value. -/
theorem be16_beBytes {n : Nat} (hn : n < 65536) {hi lo : UInt8} (h : beBytes 2 n = [hi, lo]) :
    be16 hi lo = n := by
  show Wire.beNat (toWire [hi, lo]) = n
  rw [← h, toWire_beBytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt hn

theorem beBytes_two (n : Nat) : ∃ hi lo, beBytes 2 n = [hi, lo] := ⟨_, _, rfl⟩

/-- A datagram's octets are its header's octets followed by its data. -/
theorem layout_eq (d : Datagram) (x : Nat) :
    layout d x = headerBytes ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ ++ d.data :=
  rfl

/-- A written header reads back, whatever follows it (RFC 768 Format). -/
theorem parseHeader_headerBytes (h : Header) (hw : h.Writable) (rest : Bytes) :
    parseHeader (headerBytes h ++ rest) = some h := by
  obtain ⟨hs, hd, -, hl, hc⟩ := hw
  obtain ⟨a, b, hab⟩ := beBytes_two h.srcPort
  obtain ⟨c, e, hce⟩ := beBytes_two h.dstPort
  obtain ⟨f, g, hfg⟩ := beBytes_two h.length
  obtain ⟨x, y, hxy⟩ := beBytes_two h.checksum
  simp only [headerBytes, hab, hce, hfg, hxy, List.cons_append, List.nil_append, parseHeader,
    be16_beBytes hs hab, be16_beBytes hd hce, be16_beBytes hl hfg, be16_beBytes hc hxy]

theorem decodeHeader_headerBytes (h : Header) (hw : h.Writable) (rest : Bytes) :
    decodeHeader (headerBytes h ++ rest) = .ok h := by
  simp only [decodeHeader, parseHeader_headerBytes h hw rest]
  simp only [Nat.not_lt.mpr hw.2.2.1, ↓reduceIte]

/-- Reading the header finds exactly the headers the receive rules accept. -/
theorem decodeHeader_ok (b : Bytes) (h : Header) :
    decodeHeader b = .ok h ↔ parseHeader b = some h ∧ headerLen ≤ h.length := by
  unfold decodeHeader
  split
  · rename_i hp; simp [hp]
  · rename_i h' hp
    rw [hp]
    by_cases hl : h'.length < headerLen
    · simp only [hl, ↓reduceIte]
      constructor
      · intro e; cases e
      · rintro ⟨e, hle⟩; cases e; omega
    · simp only [hl, ↓reduceIte]
      constructor
      · intro e; cases e; exact ⟨rfl, by omega⟩
      · rintro ⟨e, -⟩; cases e; rfl

/-- Each refusal of the header read is a rejection the receive rules allow,
whatever the context. -/
theorem decodeHeader_rejects (b : Bytes) (e : RecvError) (he : decodeHeader b = .error e)
    (ctx : RecvCtx) : RejectAllowed ctx b e := by
  unfold decodeHeader at he
  split at he
  · rename_i hp; cases he; exact hp
  · rename_i h hp
    split at he
    · rename_i hl; cases he; exact ⟨h, hp, hl⟩
    · cases he

/-- A datagram can be encoded exactly when it fits the header (RFC 768): the
transmitted computed checksum is always an allowed Checksum field. -/
theorem encodes_iff_fits (ctx : SendCtx) (d : Datagram) :
    (∃ out, Encodes ctx d out) ↔ d.Fits := by
  constructor
  · rintro ⟨_, hs, hd, hl, _⟩
    exact ⟨hs, hd, hl⟩
  · rintro ⟨hs, hd, hl⟩
    exact ⟨_, hs, hd, hl, _, rfl, Or.inl rfl⟩

/-- What is sent reads back (RFC 768): an encoding is the datagram's header,
with Length header plus data, followed by the data and nothing else; the
header decodes, and the receiver's data is the sent data. -/
theorem encodes_decodes (ctx : SendCtx) (d : Datagram) (out : Bytes) (he : Encodes ctx d out) :
    ∃ x, out = layout d x ∧
      decodeHeader out = .ok ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ ∧
      datagramBytes out ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ = out ∧
      datagramData out ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ = d.data := by
  obtain ⟨hs, hd, hl, x, rfl, hx⟩ := he
  have hx16 : x < 65536 := by
    rcases hx with rfl | ⟨rfl, -⟩
    · unfold transmittedChecksum computedChecksum
      split
      · decide
      · have := Nat.sub_le 65535 (Wire.onesSum (toWire (pseudoHeader ctx.checksumAddrs
          (layout d 0).length ++ zeroChecksumField (layout d 0))))
        unfold Wire.internetChecksum
        omega
    · decide
  have hw : Header.Writable ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ :=
    ⟨hs, hd, by simp [headerLen], by unfold maxLength at hl; dsimp only; omega, hx16⟩
  have hlen : (layout d x).length = headerLen + d.data.length := by
    rw [layout_eq, List.length_append, length_headerBytes]
  refine ⟨x, rfl, by rw [layout_eq]; exact decodeHeader_headerBytes _ hw _, ?_, ?_⟩
  · simp only [datagramBytes]
    rw [← hlen, List.take_length]
  · simp only [datagramData, datagramBytes]
    rw [← hlen, List.take_length, layout_eq, List.drop_left' (length_headerBytes _)]

-- Reading the fields takes more unfolding than the default depth allows.
end Udp

end
