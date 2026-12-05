import Udp.Spec.ProtoSpec

/-! # The clauses of `rfc/udp`'s wire rules, by name

`Udp.AcceptAllowed` (the `.accept` clause of `Udp.Receive`), the
`Udp.RejectAllowed` clauses and `Udp.Encodes` state their facts as one
conjunction each, so a proof that reads one reads it by position. For each
clause with more than four facts and witnesses: a structure with one named
field per fact, in the spec's order, and `<clause>_iff` between the clause and
the structure. These lemmas are the only place the clauses are read by
position; the spec itself is unchanged. -/

set_option autoImplicit false

namespace UdpClause

/-- The zero-checksum arm of `Udp.AcceptAllowed`, by name. -/
structure AcceptUnchecked (ctx : Udp.RecvCtx) (h : Udp.Header) (d : Udp.Delivered) : Prop where
  no_checksum : h.checksum = Udp.noChecksum
  permitted : Udp.ZeroChecksumPermitted ctx h.dstPort
  addresses_valid : Udp.ZeroChecksumAddressesValid ctx h.dstPort
  not_refused : Udp.RefusesNoChecksum ctx = false
  unchecked : d.checksummed = false

/-- The facts of `Udp.AcceptAllowed`, by name; its checksum arms are the
checksummed one (three facts) or `AcceptUnchecked`. -/
structure Accept (ctx : Udp.RecvCtx) (b : Udp.Bytes) (d : Udp.Delivered) (h : Udp.Header) :
    Prop where
  header : Udp.parseHeader b = some h
  length_ok : Udp.LengthOk b h
  source_valid : ctx.sourceInvalid = false
  checksum : (h.checksum ≠ Udp.noChecksum ∧ Udp.ChecksumMatches ctx b h ∧ d.checksummed = true) ∨
    AcceptUnchecked ctx h d
  src_port : d.srcPort = Udp.replyPort h.srcPort
  dst_port : d.dstPort = h.dstPort
  data : d.data = Udp.datagramData b h
  addrs : d.addrs = ctx.addrs
  specific_destination : d.specificDestination = ctx.specificDestination
  specific_valid : Udp.SpecificDestinationValid ctx

theorem accept_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} {d : Udp.Delivered} :
    Udp.AcceptAllowed ctx b d ↔ ∃ h, Accept ctx b d h := by
  constructor
  · rintro ⟨h, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h, ⟨h0, h1, h2, ?_, h4, h5, h6, h7, h8, h9⟩⟩
    rcases h3 with h3 | ⟨z0, z1, z2, z3, z4⟩
    · exact Or.inl h3
    · exact Or.inr ⟨z0, z1, z2, z3, z4⟩
  · rintro ⟨h, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
    refine ⟨h, h0, h1, h2, ?_, h4, h5, h6, h7, h8, h9⟩
    rcases h3 with h3 | ⟨z0, z1, z2, z3, z4⟩
    · exact Or.inl h3
    · exact Or.inr ⟨z0, z1, z2, z3, z4⟩

/-- `Udp.Receive` at `.accept` is `Udp.AcceptAllowed`. -/
theorem receive_accept_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} {d : Udp.Delivered} :
    Udp.Receive ctx b (.accept d) ↔ ∃ h, Accept ctx b d h :=
  accept_iff

/-- The facts of `Udp.RejectAllowed` at `.checksumMismatch`, by name. -/
structure RejectMismatch (ctx : Udp.RecvCtx) (b : Udp.Bytes) (h : Udp.Header) : Prop where
  header : Udp.parseHeader b = some h
  length_ok : Udp.LengthOk b h
  has_checksum : h.checksum ≠ Udp.noChecksum
  mismatch : ¬ Udp.ChecksumMatches ctx b h

theorem checksumMismatch_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} :
    Udp.RejectAllowed ctx b .checksumMismatch ↔ ∃ h, RejectMismatch ctx b h := by
  constructor
  · rintro ⟨h, h0, h1, h2, h3⟩
    exact ⟨h, ⟨h0, h1, h2, h3⟩⟩
  · rintro ⟨h, ⟨h0, h1, h2, h3⟩⟩
    exact ⟨h, h0, h1, h2, h3⟩

/-- The facts of `Udp.RejectAllowed` at `.zeroChecksumAddresses`, by name. -/
structure RejectZeroAddresses (ctx : Udp.RecvCtx) (b : Udp.Bytes) (h : Udp.Header) : Prop where
  header : Udp.parseHeader b = some h
  no_checksum : h.checksum = Udp.noChecksum
  permitted : Udp.ZeroChecksumPermitted ctx h.dstPort
  addresses_invalid : ¬ Udp.ZeroChecksumAddressesValid ctx h.dstPort

theorem zeroChecksumAddresses_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} :
    Udp.RejectAllowed ctx b .zeroChecksumAddresses ↔ ∃ h, RejectZeroAddresses ctx b h := by
  constructor
  · rintro ⟨h, h0, h1, h2, h3⟩
    exact ⟨h, ⟨h0, h1, h2, h3⟩⟩
  · rintro ⟨h, ⟨h0, h1, h2, h3⟩⟩
    exact ⟨h, h0, h1, h2, h3⟩

/-- The facts of `Udp.RejectAllowed` at `.noChecksumRefused`, by name. -/
structure RejectNoChecksum (ctx : Udp.RecvCtx) (b : Udp.Bytes) (h : Udp.Header) : Prop where
  header : Udp.parseHeader b = some h
  no_checksum : h.checksum = Udp.noChecksum
  permitted : Udp.ZeroChecksumPermitted ctx h.dstPort
  refuses : Udp.RefusesNoChecksum ctx = true

theorem noChecksumRefused_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} :
    Udp.RejectAllowed ctx b .noChecksumRefused ↔ ∃ h, RejectNoChecksum ctx b h := by
  constructor
  · rintro ⟨h, h0, h1, h2, h3⟩
    exact ⟨h, ⟨h0, h1, h2, h3⟩⟩
  · rintro ⟨h, ⟨h0, h1, h2, h3⟩⟩
    exact ⟨h, h0, h1, h2, h3⟩

/-- The facts of `Udp.Datagram.Fits`, by name. -/
structure DatagramFit (d : Udp.Datagram) : Prop where
  src_port : d.srcPort < 65536
  dst_port : d.dstPort < 65536
  length : Udp.headerLen + d.data.length ≤ Udp.maxLength

theorem datagramFits_iff {d : Udp.Datagram} : d.Fits ↔ DatagramFit d := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, h2⟩

/-- The facts of `Udp.Encodes`, by name, with the Checksum field `x`. -/
structure Encoding (ctx : Udp.SendCtx) (d : Udp.Datagram) (out : Udp.Bytes) (x : Nat) : Prop where
  src_port : d.srcPort < 65536
  dst_port : d.dstPort < 65536
  length : Udp.headerLen + d.data.length ≤ Udp.maxLength
  octets : out = Udp.layout d x
  checksum : x = Udp.transmittedChecksum (Udp.computedChecksum ctx.checksumAddrs (Udp.layout d 0)) ∨
    (x = Udp.noChecksum ∧ Udp.MayOmitChecksum ctx d.srcPort d.dstPort)

theorem encodes_iff {ctx : Udp.SendCtx} {d : Udp.Datagram} {out : Udp.Bytes} :
    Udp.Encodes ctx d out ↔ ∃ x, Encoding ctx d out x := by
  constructor
  · rintro ⟨h0, h1, h2, x, h3, h4⟩
    exact ⟨x, ⟨h0, h1, h2, h3, h4⟩⟩
  · rintro ⟨x, ⟨h0, h1, h2, h3, h4⟩⟩
    exact ⟨h0, h1, h2, x, h3, h4⟩

end UdpClause
