import Udp.Spec.ProtoSpec

/-! # The clauses of `rfc/udp`'s wire rules, by name

`Udp.AcceptAllowed` (the `.accept` clause of `Udp.Receive`), the
`Udp.RejectAllowed` clauses and `Udp.Encodes` state their facts as one
conjunction each, so a proof that reads one reads it by position. For each
clause with more than four facts and witnesses: a structure with one named
field per fact, in the spec's order, and `<clause>_iff` between the clause and
the structure. `mk_iff` states each structure as its chain of fields
(`<structure>_fields`), so no proof here reads a clause by position; the spec
itself is unchanged. -/

set_option autoImplicit false

namespace UdpClause

/-- The zero-checksum arm of `Udp.AcceptAllowed`, by name. -/
@[mk_iff acceptUnchecked_fields]
structure AcceptUnchecked (ctx : Udp.RecvCtx) (h : Udp.Header) (d : Udp.Delivered) : Prop where
  no_checksum : h.checksum = Udp.noChecksum
  permitted : Udp.ZeroChecksumPermitted ctx h.dstPort
  addresses_valid : Udp.ZeroChecksumAddressesValid ctx h.dstPort
  not_refused : Udp.RefusesNoChecksum ctx = false
  unchecked : d.checksummed = false

/-- The facts of `Udp.AcceptAllowed`, by name; its checksum arms are the
checksummed one (three facts) or `AcceptUnchecked`. -/
@[mk_iff accept_fields]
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
  simp only [accept_fields, acceptUnchecked_fields]
  exact Iff.rfl

/-- `Udp.Receive` at `.accept` is `Udp.AcceptAllowed`. -/
theorem receive_accept_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} {d : Udp.Delivered} :
    Udp.Receive ctx b (.accept d) ↔ ∃ h, Accept ctx b d h :=
  accept_iff

/-- The facts of `Udp.RejectAllowed` at `.checksumMismatch`, by name. -/
@[mk_iff rejectMismatch_fields]
structure RejectMismatch (ctx : Udp.RecvCtx) (b : Udp.Bytes) (h : Udp.Header) : Prop where
  header : Udp.parseHeader b = some h
  length_ok : Udp.LengthOk b h
  has_checksum : h.checksum ≠ Udp.noChecksum
  mismatch : ¬ Udp.ChecksumMatches ctx b h

theorem checksumMismatch_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} :
    Udp.RejectAllowed ctx b .checksumMismatch ↔ ∃ h, RejectMismatch ctx b h := by
  simp only [rejectMismatch_fields]
  exact Iff.rfl

/-- The facts of `Udp.RejectAllowed` at `.zeroChecksumIPv6`, by name. -/
@[mk_iff rejectZeroChecksum_fields]
structure RejectZeroChecksum (ctx : Udp.RecvCtx) (b : Udp.Bytes) (h : Udp.Header) : Prop where
  header : Udp.parseHeader b = some h
  no_checksum : h.checksum = Udp.noChecksum
  not_permitted : ¬ Udp.ZeroChecksumPermitted ctx h.dstPort

theorem zeroChecksumIPv6_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} :
    Udp.RejectAllowed ctx b .zeroChecksumIPv6 ↔ ∃ h, RejectZeroChecksum ctx b h := by
  simp only [rejectZeroChecksum_fields]
  exact Iff.rfl

/-- The facts of `Udp.RejectAllowed` at `.zeroChecksumAddresses`, by name. -/
@[mk_iff rejectZeroAddresses_fields]
structure RejectZeroAddresses (ctx : Udp.RecvCtx) (b : Udp.Bytes) (h : Udp.Header) : Prop where
  header : Udp.parseHeader b = some h
  no_checksum : h.checksum = Udp.noChecksum
  permitted : Udp.ZeroChecksumPermitted ctx h.dstPort
  addresses_invalid : ¬ Udp.ZeroChecksumAddressesValid ctx h.dstPort

theorem zeroChecksumAddresses_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} :
    Udp.RejectAllowed ctx b .zeroChecksumAddresses ↔ ∃ h, RejectZeroAddresses ctx b h := by
  simp only [rejectZeroAddresses_fields]
  exact Iff.rfl

/-- The facts of `Udp.RejectAllowed` at `.noChecksumRefused`, by name. -/
@[mk_iff rejectNoChecksum_fields]
structure RejectNoChecksum (ctx : Udp.RecvCtx) (b : Udp.Bytes) (h : Udp.Header) : Prop where
  header : Udp.parseHeader b = some h
  no_checksum : h.checksum = Udp.noChecksum
  permitted : Udp.ZeroChecksumPermitted ctx h.dstPort
  refuses : Udp.RefusesNoChecksum ctx = true

theorem noChecksumRefused_iff {ctx : Udp.RecvCtx} {b : Udp.Bytes} :
    Udp.RejectAllowed ctx b .noChecksumRefused ↔ ∃ h, RejectNoChecksum ctx b h := by
  simp only [rejectNoChecksum_fields]
  exact Iff.rfl

/-- The group arm of `Udp.SpecificDestinationValid`, by name: the specific
destination `sd?` is `sd`, an IPv4 address among the interface's `ifaces`. -/
@[mk_iff specificIn_fields]
structure SpecificIn (sd? : Option Udp.Bytes) (ifaces : List Udp.Bytes) (sd : Udp.Bytes) : Prop where
  specific : sd? = some sd
  length : sd.length = 4
  held : sd ∈ ifaces

/-- The group arm of `Udp.SpecificDestinationValid` with `SpecificIn`. -/
theorem groupSpecific_iff {sd? : Option Udp.Bytes} {ifaces : List Udp.Bytes} {R : Prop} :
    ((∃ sd, sd? = some sd ∧ sd.length = 4 ∧ sd ∈ ifaces) ∨ R) ↔
      ((∃ sd, SpecificIn sd? ifaces sd) ∨ R) := by
  simp only [specificIn_fields]

/-- The facts of `Udp.Datagram.Fits`, by name. -/
@[mk_iff datagramFit_fields]
structure DatagramFit (d : Udp.Datagram) : Prop where
  src_port : d.srcPort < 65536
  dst_port : d.dstPort < 65536
  length : Udp.headerLen + d.data.length ≤ Udp.maxLength

theorem datagramFits_iff {d : Udp.Datagram} : d.Fits ↔ DatagramFit d := by
  simp only [datagramFit_fields]
  exact Iff.rfl

/-- The facts of `Udp.Encodes`, by name, with the Checksum field `x`. -/
@[mk_iff encoding_fields]
structure Encoding (ctx : Udp.SendCtx) (d : Udp.Datagram) (out : Udp.Bytes) (x : Nat) : Prop where
  src_port : d.srcPort < 65536
  dst_port : d.dstPort < 65536
  length : Udp.headerLen + d.data.length ≤ Udp.maxLength
  octets : out = Udp.layout d x
  checksum : x = Udp.transmittedChecksum (Udp.computedChecksum ctx.checksumAddrs (Udp.layout d 0)) ∨
    (x = Udp.noChecksum ∧ Udp.MayOmitChecksum ctx d.srcPort d.dstPort)

theorem encodes_iff {ctx : Udp.SendCtx} {d : Udp.Datagram} {out : Udp.Bytes} :
    Udp.Encodes ctx d out ↔ ∃ x, Encoding ctx d out x := by
  unfold Udp.Encodes
  simp only [encoding_fields, exists_and_left]

/-- The layout with its checksum computed encodes the datagram, over the address that a source route among the options
ends at. -/
theorem encodes_layout {addrs : Udp.IpAddrs} {options : Udp.Bytes} {d : Udp.Datagram} (src : d.srcPort < 65536)
    (dst : d.dstPort < 65536) (length : 8 + d.data.length ≤ 65535) :
    Udp.Encodes { addrs, options } d (Udp.layout d (Udp.transmittedChecksum
      (Udp.computedChecksum (Udp.sourceRouted addrs options) (Udp.layout d 0)))) :=
  encodes_iff.mpr ⟨_, { src_port := src, dst_port := dst, length, octets := rfl
                        checksum := .inl (by cases addrs <;> rfl) }⟩

end UdpClause
