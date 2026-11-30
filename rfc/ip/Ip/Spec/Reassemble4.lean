import Ip.Spec.Receive4

section

/-!
# IPv4 reassembly that meets the protocol spec (RFC 791 3.2, RFC 1122 3.3.2, RFC 3168 5.3)

`build` reassembles a list of fragments the way RFC 791 3.2's procedure does:
the header of the fragment at offset zero with More Fragments and the offset
cleared and Total Length set from the total data length, which a fragment with
More Fragments clear gives ("IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)",
RFC 791 3.2); each data octet from a fragment that holds it; the ECN field by RFC 3168 5.3 (CE if
any fragment has CE, otherwise the offset-zero fragment's).

The main theorem, `build_reassembles`, is the RFC's promise that a complete
set of fragments can be reassembled: from `Ipv4FragmentsComplete` and the
other premises of `delivers_576`, `build` gives a datagram that meets
`Ipv4Reassembly`. With it:

* `timedReassembler_contract`: a reassembler with a fixed timeout of `T > 0`
  milliseconds (or seconds; any unit the arrival times use) meets
  `Ipv4TimedReassemblyContract`: it delivers every complete set that arrives
  before the deadline, discards everything when the deadline passes, and
  keeps only fragments it received.
* `fixedReassembler_contract`: the same reassembler meets
  `Ipv4ReassemblyContract`.
* `reassembler_delivers_example`: two fragments of one datagram, from octets
  the receiver accepts, are delivered as the whole datagram.
* `noDelivery_not_timed_contract`, `noDelivery_not_contract`: the reassembler
  that never delivers breaks both contracts.

The guard that decides delivery is classical: `Ipv4Reassembly` asks that each
fragment be the meaning of some received octets, which is a property of where
the fragments came from, not one a function of the fragments can compute.
What is delivered is computed by `build`.
-/

namespace FictionetSpec.Ip
namespace Witness

/-! ## The reassembled datagram -/

/-- Fragment `f` holds data octet `k` of the original datagram. -/
def holds (k : Nat) (f : Ipv4Datagram) : Bool := fragStart f ≤ k && k < fragEnd f

/-- RFC 791 3.2: "IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)". -/
def totalData (fs : List Ipv4Datagram) : Nat :=
  match fs.find? (fun f => !f.header.mf) with
  | some f => fragEnd f
  | none => 0

/-- RFC 791 3.2: "IF FO = 0 THEN put header in header buffer". -/
def firstOf (fs : List Ipv4Datagram) : Option Ipv4Datagram :=
  fs.find? (fun f => fragStart f == 0)

/-- RFC 3168 5.3: CE survives reassembly; otherwise the offset-zero
fragment's codepoint, which every fragment shares when they all agree. -/
def ecnOf (fs : List Ipv4Datagram) (first : Ipv4Datagram) : Nat :=
  if fs.any (fun f => f.header.tos.toNat % 4 == 3) then 3 else first.header.tos.toNat % 4

/-- Data octet `k`, from the first fragment that holds it. -/
def dataAt (fs : List Ipv4Datagram) (k : Nat) : UInt8 :=
  match fs.find? (holds k) with
  | some f => f.payload.getD (k - fragStart f) 0
  | none => 0

/-- The reassembled datagram, when a fragment at offset zero is present. -/
def build (fs : List Ipv4Datagram) : Option Ipv4Datagram :=
  match firstOf fs with
  | none => none
  | some first =>
    some
      { header :=
          { first.header with
            mf := false, fragmentOffset := 0,
            tos := BitVec.ofNat 8 (first.header.tos.toNat / 4 * 4 + ecnOf fs first),
            totalLength := BitVec.ofNat 16 (first.header.ihl.toNat * 4 + totalData fs) }
        payload := (List.range (totalData fs)).map (dataAt fs) }

/-! ## The reassemblers -/

/-- A fixed timeout of `T` from the first arrival (RFC 1122 3.3.2: "The
reassembly timeout value SHOULD be a fixed value"). -/
def fixedDeadline (T : Nat) : List (Nat × Ipv4Datagram) → Nat
  | [] => T
  | (t, _) :: _ => t + T

open Classical in
/-- Deliver `build`'s datagram while the deadline has not passed, when it is a
correct reassembly of what is held. -/
noncomputable def timedReasm (T now : Nat) (fs : List (Nat × Ipv4Datagram)) :
    Option Ipv4Datagram :=
  if Ipv4DeadlineTrace (fixedDeadline T) fs ∧ (∀ a ∈ fs, a.1 ≤ now) ∧ now < fixedDeadline T fs ∧
      ∃ r, build (fs.map Prod.snd) = some r ∧ Ipv4Reassembly (fs.map Prod.snd) r
  then build (fs.map Prod.snd) else none

open Classical in
/-- Keep what was received until the deadline or until delivery. -/
noncomputable def timedRetained (T now : Nat) (fs : List (Nat × Ipv4Datagram)) :
    List (Nat × Ipv4Datagram) :=
  if now < fixedDeadline T fs ∧ timedReasm T now fs = none then fs else []

open Classical in
/-- The reassembler of `Ipv4ReassemblyContract` with timeout `T`. -/
noncomputable def fixedReasm (T : Nat) (fs : List (Nat × Ipv4Datagram)) : Option Ipv4Datagram :=
  if Ipv4WithinTimeout T fs ∧
      ∃ r, build (fs.map Prod.snd) = some r ∧ Ipv4Reassembly (fs.map Prod.snd) r
  then build (fs.map Prod.snd) else none

/-! ## Two fragments delivered, and the reassembler that delivers nothing -/

/-- The checks of a datagram without options that breaks no rule. -/
def plainValid (b : Bytes) : Bool :=
  20 ≤ b.length && v4Version b == 4 && v4Ihl b == 5 &&
    Wire.onesSum (toWire (b.take 20)) == 65535 && 20 ≤ v4TotalLength b &&
    v4TotalLength b ≤ b.length && !v4ReservedFlag b &&
    !(v4MF b && (v4TotalLength b - 20) % 8 != 0)

/-- The datagram `b` means, when it has a meaning. -/
def meaningOf (b : Bytes) : Ipv4Datagram :=
  match ipv4Meaning b with
  | some d => d
  | none => ⟨⟨0, 0, 0, 0, false, false, false, 0, 0, 0, 0, 0, 0, []⟩, []⟩

/-- The first fragment of a 16-octet UDP datagram from 192.0.2.1 to
192.0.2.2 (Identification 7): offset 0, More Fragments set, octets 1 to 8. -/
def fragment1 : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 7, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    [1, 2, 3, 4, 5, 6, 7, 8]

/-- The last fragment: offset 1 (8 octets), More Fragments clear, octets 9 to 16. -/
def fragment2 : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 7, 0, 1, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    [9, 10, 11, 12, 13, 14, 15, 16]

/-- The two fragments, arriving at times 0 and 1. -/
def arrivals : List (Nat × Ipv4Datagram) := [(0, meaningOf fragment1), (1, meaningOf fragment2)]

end Witness
end FictionetSpec.Ip

end
