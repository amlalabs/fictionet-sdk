import UdpProtoSpec

/-!
# Deciding the UDP spec's predicates

The UDP wire spec (`UdpProtoSpec`) states its rules as propositions. This
file gives each one a decision procedure: by unfolding when a standard
instance applies, and otherwise through an equivalent decidable statement
whose equivalence is proved here. Every instance decides the spec's own
proposition, so a verdict proved with `decide +kernel` is a proof of the
spec's statement or of its negation.
-/

namespace UdpTrace
open Udp

/-- `∃ a, x = some a ∧ P a`, decided by looking at `x`. -/
instance decExistsSome {α : Type} (x : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a, x = some a ∧ P a) :=
  match x with
  | none => isFalse (fun ⟨_, h, _⟩ => by cases h)
  | some a =>
    if h : P a then isTrue ⟨a, rfl, h⟩
    else isFalse (fun ⟨b, hb, hp⟩ => by cases hb; exact h hp)

/-- `∃ b : Bool, P b`, decided by trying both values. -/
instance decExistsBool (P : Bool → Prop) [DecidablePred P] : Decidable (∃ b, P b) :=
  decidable_of_iff (P false ∨ P true) (by
    constructor
    · rintro (h | h)
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    · rintro ⟨b, h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h)

/-- Two IP address pairs are equal when their families and octets are. -/
instance : DecidableEq IpAddrs
  | .v4 s d _ _, .v4 s' d' _ _ =>
    if h : s = s' ∧ d = d' then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => by cases e; exact h ⟨rfl, rfl⟩)
  | .v6 s d _ _, .v6 s' d' _ _ =>
    if h : s = s' ∧ d = d' then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => by cases e; exact h ⟨rfl, rfl⟩)
  | .v4 .., .v6 .. => isFalse (fun e => by cases e)
  | .v6 .., .v4 .. => isFalse (fun e => by cases e)

instance (ports : TunnelPorts) (port : Nat) : Decidable (TunnelEnabled ports port) :=
  inferInstanceAs (Decidable ((ports.modeAt port).isSome = true))

instance (ctx : RecvCtx) (dstPort : Nat) : Decidable (ZeroChecksumPermitted ctx dstPort) :=
  inferInstanceAs (Decidable (ctx.addrs.isV6 = false ∨ TunnelEnabled ctx.tunnelPorts dstPort))

instance (ctx : RecvCtx) (dstPort : Nat) : Decidable (ZeroChecksumAddressesValid ctx dstPort) :=
  inferInstanceAs (Decidable (ctx.addrs.isV6 = false ∨
    ((ctx.tunnelPorts.modeAt dstPort).any (fun m => m.addressesValid ctx.addrs)) = true))

instance (b : Bytes) (h : Header) : Decidable (LengthOk b h) :=
  inferInstanceAs (Decidable (headerLen ≤ h.length ∧ h.length ≤ b.length))

instance (ctx : RecvCtx) : Decidable (SpecificDestinationValid ctx) := by
  unfold SpecificDestinationValid
  split
  · split <;> exact inferInstance
  · exact inferInstance

instance (ctx : RecvCtx) (b : Bytes) (d : Delivered) : Decidable (AcceptAllowed ctx b d) :=
  inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧ LengthOk b h ∧ ctx.sourceInvalid = false ∧
    ((h.checksum ≠ noChecksum ∧ ChecksumMatches ctx b h ∧ d.checksummed = true) ∨
     (h.checksum = noChecksum ∧ ZeroChecksumPermitted ctx h.dstPort ∧
       ZeroChecksumAddressesValid ctx h.dstPort ∧ RefusesNoChecksum ctx = false ∧
       d.checksummed = false)) ∧
    d.srcPort = replyPort h.srcPort ∧ d.dstPort = h.dstPort ∧ d.data = datagramData b h ∧
    d.addrs = ctx.addrs ∧ d.specificDestination = ctx.specificDestination ∧
    SpecificDestinationValid ctx))

instance (ctx : RecvCtx) (b : Bytes) : (e : RecvError) → Decidable (RejectAllowed ctx b e)
  | .truncatedHeader => inferInstanceAs (Decidable (parseHeader b = none))
  | .lengthBelowMinimum =>
    inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧ h.length < headerLen))
  | .lengthExceedsPayload =>
    inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧ b.length < h.length))
  | .checksumMismatch =>
    inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧ LengthOk b h ∧
      h.checksum ≠ noChecksum ∧ ¬ ChecksumMatches ctx b h))
  | .zeroChecksumIPv6 =>
    inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧ h.checksum = noChecksum ∧
      ¬ ZeroChecksumPermitted ctx h.dstPort))
  | .zeroChecksumAddresses =>
    inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧ h.checksum = noChecksum ∧
      ZeroChecksumPermitted ctx h.dstPort ∧ ¬ ZeroChecksumAddressesValid ctx h.dstPort))
  | .noChecksumRefused =>
    inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧ h.checksum = noChecksum ∧
      ZeroChecksumPermitted ctx h.dstPort ∧ RefusesNoChecksum ctx = true))
  | .invalidSource => inferInstanceAs (Decidable (ctx.sourceInvalid = true))

instance (ctx : SendCtx) (srcPort dstPort : Nat) : Decidable (MayOmitChecksum ctx srcPort dstPort) :=
  inferInstanceAs (Decidable (ctx.requireChecksum = false ∧
    ((ctx.addrs.isV6 = false ∧ ctx.checksumOff = true) ∨
     (ctx.addrs.isV6 = true ∧ TunnelEnabled ctx.tunnelPorts srcPort ∧
       TunnelEnabled ctx.receiverTunnelPorts dstPort))))

/-- The Checksum field of an encoding is one of two values, so the
existential of `Encodes` is a disjunction. -/
theorem encodesField_iff (ctx : SendCtx) (d : Datagram) (out : Bytes) :
    (∃ x, out = layout d x ∧
      (x = transmittedChecksum (computedChecksum ctx.checksumAddrs (layout d 0)) ∨
       (x = noChecksum ∧ MayOmitChecksum ctx d.srcPort d.dstPort))) ↔
    (out = layout d (transmittedChecksum (computedChecksum ctx.checksumAddrs (layout d 0))) ∨
     (out = layout d noChecksum ∧ MayOmitChecksum ctx d.srcPort d.dstPort)) := by
  constructor
  · rintro ⟨x, rfl, rfl | ⟨rfl, hm⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hm⟩
  · rintro (h | ⟨h, hm⟩)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr ⟨rfl, hm⟩⟩

instance (ctx : SendCtx) (d : Datagram) (out : Bytes) : Decidable (Encodes ctx d out) :=
  decidable_of_iff (d.srcPort < 65536 ∧ d.dstPort < 65536 ∧ headerLen + d.data.length ≤ maxLength ∧
      (out = layout d (transmittedChecksum (computedChecksum ctx.checksumAddrs (layout d 0))) ∨
       (out = layout d noChecksum ∧ MayOmitChecksum ctx d.srcPort d.dstPort)))
    (by unfold Encodes; rw [encodesField_iff])

end UdpTrace
