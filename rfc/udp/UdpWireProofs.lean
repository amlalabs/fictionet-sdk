import UdpProtoSpec

/-!
# The UDP wire rules, proved about themselves

Properties of the rules in `UdpProtoSpec`, from the rules alone:

* `receiveOutcome` is the receive rules as a function. On every input it gives
  an outcome `ReceiveRecommended` allows (`receiveOutcome_recommended`), and it
  accepts exactly the inputs the rules accept (`receiveOutcome_accept_iff`).
* A received datagram has one meaning (`accept_unique`), and an input is either
  acceptable or has a discard reason, never both (`accept_not_reject`,
  `accept_iff_no_reject`).
* The header reads back from its octets and its octets from it
  (`parseHeader_inv`, `parseHeader_headerBytes`).
* What a sender encodes, a receiver with the same addresses accepts, with the
  sender's ports and data (`encodes_accepted`).
-/

namespace Udp

/-! ## Decidability of the rules -/

instance (ctx : RecvCtx) : Decidable (SpecificDestinationValid ctx) := by
  unfold SpecificDestinationValid; split <;> infer_instance

instance (ports : TunnelPorts) (port : Nat) : Decidable (TunnelEnabled ports port) :=
  inferInstanceAs (Decidable (_ = _))

instance (ctx : RecvCtx) (port : Nat) : Decidable (ZeroChecksumPermitted ctx port) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (ctx : RecvCtx) (port : Nat) : Decidable (ZeroChecksumAddressesValid ctx port) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Whether the packet has the IPv6 zero-checksum error (`ZeroChecksumError`). -/
def zeroChecksumErrorB (ctx : RecvCtx) (b : Bytes) : Bool :=
  match parseHeader b with
  | some h => decide (h.checksum = noChecksum ∧ ctx.addrs.isV6 = true ∧
      ¬ TunnelEnabled ctx.tunnelPorts h.dstPort)
  | none => false

theorem zeroChecksumErrorB_iff (ctx : RecvCtx) (b : Bytes) :
    zeroChecksumErrorB ctx b = true ↔ ZeroChecksumError ctx b := by
  unfold zeroChecksumErrorB ZeroChecksumError
  split
  · rename_i h hp
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨h, hp, a, b, c⟩
    · rintro ⟨h', hp', a, b, c⟩; rw [hp] at hp'; cases hp'; exact ⟨a, b, c⟩
  · rename_i hp
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨h', hp', _⟩
    rw [hp] at hp'; cases hp'

/-! ## The receive rules as a function -/

/-- A discard with the logging the RFCs recommend: not in the standard log,
and in the zero-checksum log exactly when the packet has that error (RFC 8200
8.1; RFC 6936 section 4, items 8 and 9). -/
def rejectWith (ctx : RecvCtx) (b : Bytes) (e : RecvError) : Outcome :=
  .reject e false (zeroChecksumErrorB ctx b)

/-- The meaning of an acceptable datagram with header `h` (RFC 768 User
Interface; RFC 1122 4.1.3.5). -/
def meaning (ctx : RecvCtx) (b : Bytes) (h : Header) (checksummed : Bool) : Delivered :=
  ⟨replyPort h.srcPort, h.dstPort, datagramData b h, ctx.addrs, checksummed,
    ctx.specificDestination⟩

/-- Each input's outcome, decided by the rules in the order RFC 768 reads a
datagram: source, header, Length, then the checksum. -/
def receiveOutcome (ctx : RecvCtx) (b : Bytes) : Outcome :=
  if ctx.sourceInvalid = true then rejectWith ctx b .invalidSource else
  match parseHeader b with
  | none => rejectWith ctx b .truncatedHeader
  | some h =>
    if h.length < headerLen then rejectWith ctx b .lengthBelowMinimum
    else if b.length < h.length then rejectWith ctx b .lengthExceedsPayload
    else if h.checksum = noChecksum then
      if ZeroChecksumPermitted ctx h.dstPort then
        if ZeroChecksumAddressesValid ctx h.dstPort then
          if RefusesNoChecksum ctx = true then rejectWith ctx b .noChecksumRefused
          else .accept (meaning ctx b h false)
        else rejectWith ctx b .zeroChecksumAddresses
      else rejectWith ctx b .zeroChecksumIPv6
    else if ChecksumMatches ctx b h then .accept (meaning ctx b h true)
    else rejectWith ctx b .checksumMismatch

theorem rejectWith_recommended {ctx : RecvCtx} {b : Bytes} {e : RecvError}
    (h : RejectAllowed ctx b e) : ReceiveRecommended ctx b (rejectWith ctx b e) := by
  refine ⟨⟨h, ?_⟩, ?_⟩
  · cases hz : zeroChecksumErrorB ctx b
    · exact Or.inl rfl
    · exact Or.inr ((zeroChecksumErrorB_iff ctx b).1 hz)
  · intro hz e' logged zeroLogged ho
    cases ho
    exact ⟨(zeroChecksumErrorB_iff ctx b).2 hz, fun _ => rfl⟩

/-- On every input the function gives an outcome the rules allow, with the
logging they recommend, for a coherent IP delivery context. -/
theorem receiveOutcome_recommended (ctx : RecvCtx) (b : Bytes)
    (hi : SpecificDestinationValid ctx) : ReceiveRecommended ctx b (receiveOutcome ctx b) := by
  unfold receiveOutcome
  split
  · exact rejectWith_recommended (e := .invalidSource) (by assumption)
  · rename_i hs
    have hs : ctx.sourceInvalid = false := by simpa using hs
    split
    · rename_i hp; exact rejectWith_recommended (e := .truncatedHeader) hp
    · rename_i h hp
      split
      · rename_i hmin; exact rejectWith_recommended (e := .lengthBelowMinimum) ⟨h, hp, hmin⟩
      split
      · rename_i _ hmax; exact rejectWith_recommended (e := .lengthExceedsPayload) ⟨h, hp, hmax⟩
      rename_i hmin hmax
      have hl : LengthOk b h := ⟨by omega, by omega⟩
      split
      · rename_i hz
        split
        · rename_i hperm
          split
          · rename_i hav
            split
            · rename_i hr
              exact rejectWith_recommended (e := .noChecksumRefused) ⟨h, hp, hz, hperm, hr⟩
            · rename_i hr
              exact acceptRecommended ⟨h, hp, hl, hs,
                Or.inr ⟨hz, hperm, hav, by simpa using hr, rfl⟩, rfl, rfl, rfl, rfl, rfl, hi⟩
          · rename_i hav
            exact rejectWith_recommended (e := .zeroChecksumAddresses) ⟨h, hp, hz, hperm, hav⟩
        · rename_i hperm
          exact rejectWith_recommended (e := .zeroChecksumIPv6) ⟨h, hp, hz, hperm⟩
      · rename_i hz
        split
        · rename_i hm
          exact acceptRecommended ⟨h, hp, hl, hs, Or.inl ⟨hz, hm, rfl⟩, rfl, rfl, rfl, rfl, rfl, hi⟩
        · rename_i hm
          exact rejectWith_recommended (e := .checksumMismatch) ⟨h, hp, hl, hz, hm⟩

/-! ## One meaning, and accept or discard -/

/-- A datagram the rules accept has one meaning. -/
theorem accept_unique {ctx : RecvCtx} {b : Bytes} {d d' : Delivered}
    (h1 : AcceptAllowed ctx b d) (h2 : AcceptAllowed ctx b d') : d = d' := by
  obtain ⟨h, hp, _, _, hc, hs, hd, hdata, ha, hsd, _⟩ := h1
  obtain ⟨h', hp', _, _, hc', hs', hd', hdata', ha', hsd', _⟩ := h2
  rw [hp] at hp'; cases hp'
  have hck : d.checksummed = d'.checksummed := by
    rcases hc with ⟨hz, _, c1⟩ | ⟨hz, _, _, _, c1⟩ <;>
      rcases hc' with ⟨hz', _, c2⟩ | ⟨hz', _, _, _, c2⟩
    · rw [c1, c2]
    · exact absurd hz' hz
    · exact absurd hz hz'
    · rw [c1, c2]
  cases d; cases d'
  simp_all

/-- No input is both acceptable and a discard the rules allow. -/
theorem accept_not_reject {ctx : RecvCtx} {b : Bytes} {d : Delivered}
    (ha : AcceptAllowed ctx b d) (e : RecvError) : ¬ RejectAllowed ctx b e := by
  obtain ⟨h, hp, hl, hs, hc, _⟩ := ha
  cases e with
  | truncatedHeader => intro hn; rw [hn] at hp; cases hp
  | lengthBelowMinimum =>
    rintro ⟨h', hp', hlt⟩; rw [hp] at hp'; cases hp'; exact absurd hl.1 (by omega)
  | lengthExceedsPayload =>
    rintro ⟨h', hp', hlt⟩; rw [hp] at hp'; cases hp'; exact absurd hl.2 (by omega)
  | checksumMismatch =>
    rintro ⟨h', hp', _, hz, hm⟩; rw [hp] at hp'; cases hp'
    rcases hc with ⟨_, hm', _⟩ | ⟨hz', _⟩
    · exact hm hm'
    · exact hz hz'
  | zeroChecksumIPv6 =>
    rintro ⟨h', hp', hz, hperm⟩; rw [hp] at hp'; cases hp'
    rcases hc with ⟨hz', _⟩ | ⟨_, hperm', _⟩
    · exact hz' hz
    · exact hperm hperm'
  | zeroChecksumAddresses =>
    rintro ⟨h', hp', hz, _, hav⟩; rw [hp] at hp'; cases hp'
    rcases hc with ⟨hz', _⟩ | ⟨_, _, hav', _⟩
    · exact hz' hz
    · exact hav hav'
  | noChecksumRefused =>
    rintro ⟨h', hp', hz, _, hr⟩; rw [hp] at hp'; cases hp'
    rcases hc with ⟨hz', _⟩ | ⟨_, _, _, hr', _⟩
    · exact hz' hz
    · rw [hr] at hr'; cases hr'
  | invalidSource => intro hi; rw [hi] at hs; cases hs

/-- The function's acceptances are exactly the rules'. -/
theorem receiveOutcome_accept_iff (ctx : RecvCtx) (b : Bytes) (hi : SpecificDestinationValid ctx)
    (d : Delivered) : receiveOutcome ctx b = .accept d ↔ AcceptAllowed ctx b d := by
  constructor
  · intro he
    have := (receiveOutcome_recommended ctx b hi).1
    rw [he] at this; exact this
  · intro ha
    have hr := (receiveOutcome_recommended ctx b hi).1
    generalize hout : receiveOutcome ctx b = o at hr
    cases o with
    | accept d' => rw [accept_unique ha hr]
    | reject e _ _ => exact absurd hr.1 (accept_not_reject ha e)

/-- The rules decide every input of a coherent delivery: it is acceptable
exactly when no discard reason applies. -/
theorem accept_iff_no_reject (ctx : RecvCtx) (b : Bytes) (hi : SpecificDestinationValid ctx) :
    (∃ d, AcceptAllowed ctx b d) ↔ ∀ e, ¬ RejectAllowed ctx b e := by
  constructor
  · rintro ⟨d, hd⟩ e; exact accept_not_reject hd e
  · intro hn
    have hr := (receiveOutcome_recommended ctx b hi).1
    generalize receiveOutcome ctx b = o at hr
    cases o with
    | accept d => exact ⟨d, hr⟩
    | reject e _ _ => exact absurd hr.1 (hn e)

/-! ## The header reads back -/

theorem beBytes_be16 (x y : UInt8) : beBytes 2 (be16 x y) = [x, y] := by
  have hb := Wire.beBytes_beNat (toWire [x, y])
  simp only [toWire, List.length_map, List.length_cons, List.length_nil] at hb
  simp only [beBytes, be16, toWire, hb]
  rfl

theorem be16_lt (x y : UInt8) : be16 x y < 65536 := by
  unfold be16
  have h := Wire.beNat_lt (toWire [x, y])
  have hl : (toWire [x, y]).length = 2 := by simp [toWire]
  rw [hl] at h
  exact h

/-- A header read from octets is a writable header, and those octets are its
octets: the header has one meaning, and it reads back. -/
theorem parseHeader_inv {b : Bytes} {h : Header} (hp : parseHeader b = some h) :
    h.srcPort < 65536 ∧ h.dstPort < 65536 ∧ h.length < 65536 ∧ h.checksum < 65536 ∧
      b = headerBytes h ++ b.drop headerLen := by
  match b, hp with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, hp =>
    simp only [parseHeader, Option.some.injEq] at hp
    subst hp
    refine ⟨be16_lt _ _, be16_lt _ _, be16_lt _ _, be16_lt _ _, ?_⟩
    simp [headerBytes, beBytes_be16, headerLen]

/-! ## What is sent is received -/

theorem zeroChecksumField_layout (d : Datagram) (x : Nat) :
    zeroChecksumField (layout d x) = zeroChecksumField (layout d 0) := by
  obtain ⟨a, b, hab⟩ := beBytes_two d.srcPort
  obtain ⟨c, e, hce⟩ := beBytes_two d.dstPort
  obtain ⟨f, g, hfg⟩ := beBytes_two (headerLen + d.data.length)
  obtain ⟨u, v, huv⟩ := beBytes_two x
  obtain ⟨u', v', huv'⟩ := beBytes_two 0
  simp [zeroChecksumField, layout, hab, hce, hfg, huv, huv']

theorem computedChecksum_layout (addrs : IpAddrs) (d : Datagram) (x : Nat) :
    computedChecksum addrs (layout d x) = computedChecksum addrs (layout d 0) := by
  have hl : (layout d x).length = (layout d 0).length := by simp [layout]
  simp only [computedChecksum, hl, zeroChecksumField_layout]

theorem transmittedChecksum_ne_zero (c : Nat) : transmittedChecksum c ≠ noChecksum := by
  unfold transmittedChecksum noChecksum; split <;> omega

/-- What a sender encodes, a receiver whose IP addresses are the ones the
checksum covered (RFC 8200 8.1: the final destination) accepts, with the
sender's ports and data, from a valid source with a coherent specific
destination. A datagram sent without a checksum is accepted where the
receiver permits a zero checksum and has not refused it. -/
theorem encodes_accepted (sctx : SendCtx) (d : Datagram) (out : Bytes)
    (he : Encodes sctx d out) (ctx : RecvCtx) (haddrs : ctx.addrs = sctx.checksumAddrs)
    (hsrc : ctx.sourceInvalid = false) (hi : SpecificDestinationValid ctx)
    (hzero : out = layout d noChecksum →
      ZeroChecksumPermitted ctx d.dstPort ∧ ZeroChecksumAddressesValid ctx d.dstPort ∧
        RefusesNoChecksum ctx = false) :
    ∃ c, Receive ctx out (.accept ⟨replyPort d.srcPort, d.dstPort, d.data, ctx.addrs, c,
      ctx.specificDestination⟩) := by
  obtain ⟨hs, hd, hl, x, rfl, hx⟩ := he
  have hx16 : x < 65536 := by
    rcases hx with rfl | ⟨rfl, -⟩
    · unfold transmittedChecksum computedChecksum Wire.internetChecksum; split <;> omega
    · decide
  have hw : Header.Writable ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ :=
    ⟨hs, hd, by simp [headerLen], by unfold maxLength at hl; dsimp only; omega, hx16⟩
  have hp : parseHeader (layout d x) = some ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ := by
    rw [layout_eq]; exact parseHeader_headerBytes _ hw _
  have hlen : (layout d x).length = headerLen + d.data.length := by
    rw [layout_eq, List.length_append, length_headerBytes]
  have hbytes : datagramBytes (layout d x) ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ =
      layout d x := by
    simp only [datagramBytes]; rw [← hlen, List.take_length]
  have hdata : datagramData (layout d x) ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ =
      d.data := by
    simp only [datagramData, hbytes]; rw [layout_eq, List.drop_left' (length_headerBytes _)]
  have hlo : LengthOk (layout d x) ⟨d.srcPort, d.dstPort, headerLen + d.data.length, x⟩ :=
    ⟨by simp [headerLen], by rw [hlen]⟩
  rcases hx with hx | ⟨hx, _⟩
  · refine ⟨true, _, hp, hlo, hsrc, Or.inl ⟨?_, ?_, rfl⟩, rfl, rfl, hdata.symm, rfl, rfl, hi⟩
    · dsimp only; rw [hx]; exact transmittedChecksum_ne_zero _
    · show x = transmittedChecksum (computedChecksum ctx.addrs (datagramBytes (layout d x) _))
      rw [hbytes, computedChecksum_layout, haddrs]
      exact hx
  · obtain ⟨h1, h2, h3⟩ := hzero (by rw [hx])
    exact ⟨false, _, hp, hlo, hsrc, Or.inr ⟨hx, h1, h2, h3, rfl⟩, rfl, rfl, hdata.symm, rfl, rfl, hi⟩

/-! ## A sender that meets the sending rule, computed -/

instance (d : Datagram) : Decidable d.Fits := inferInstanceAs (Decidable (_ ∧ _))

/-- The sending rule as a function: every datagram that fits is sent with its
checksum computed. -/
def ruleSend (ctx : SendCtx) (d : Datagram) : Option Bytes :=
  if d.Fits then
    some (layout d (transmittedChecksum (computedChecksum ctx.checksumAddrs (layout d 0))))
  else none

/-- What `ruleSend` gives is an encoding the sending rule allows (`Encodes`),
and it gives one for every datagram that fits, so whenever one exists
(`encodes_iff_fits`). -/
theorem ruleSend_encodes (ctx : SendCtx) (d : Datagram) :
    (∀ out, ruleSend ctx d = some out → Encodes ctx d out) ∧
      (d.Fits → (ruleSend ctx d).isSome = true) := by
  refine ⟨fun out he => ?_, fun hf => by simp [ruleSend, hf]⟩
  simp only [ruleSend] at he
  split at he
  · rename_i hf; cases he; exact ⟨hf.1, hf.2.1, hf.2.2, _, rfl, Or.inl rfl⟩
  · cases he

/-- The sender does work: the RFC 768 worked datagram (192.0.2.1 port 1234
to 198.51.100.2 port 53, data "abc") is sent with checksum 0x4A37. -/
def exampleAddrs : IpAddrs := .v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl

def exampleDatagram : Datagram := ⟨1234, 53, [97, 98, 99]⟩

example : ruleSend { addrs := exampleAddrs } exampleDatagram =
    some (layout exampleDatagram 0x4A37) := by
  decide +kernel


#print axioms receiveOutcome_recommended
#print axioms receiveOutcome_accept_iff
#print axioms accept_unique
#print axioms accept_iff_no_reject
#print axioms parseHeader_inv
#print axioms encodes_accepted
#print axioms ruleSend_encodes

end Udp
