import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.Queue.Fragmentation6
import IpLayer.Lemmas.V4.Base.Icmp4Cases
import IpLayer.Lemmas.V4.Base.ChecksumOctets
import IpLayer.Lemmas.V6.Base.WalkUpper
import IpLayer.Top.Form.NamesProtocol

/-! # An ICMP Destination Unreachable, and the protocol of the packet it is about

Read off the octets of a packet of the host itself, whose IPv4 header has no options (`UnreachableAbout`). The packet it answers
names the same protocol, whole or cut in the quote (`unreachable4_reads`, `unreachable6_reads`). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerWireFacts IpLayerOwedSource IpLayerQueue

set_option autoImplicit false

namespace IpLayerTop

/-- The IPv4 datagram, or the first fragment of it, tells that a datagram with the protocol `n` was not delivered. -/
structure Unreachable4 (n : Nat) (b : List UInt8) : Prop where
  header : byteAt b 0 = 69
  first : v4FragmentOffset b = 0
  icmp : v4Protocol b = 1
  long : 38 ≤ v4TotalLength b
  type : byteAt b 20 = 3
  names : byteAt b 37 = n

/-- The IPv6 packet tells that a packet whose headers lead to the protocol `n` was not delivered. -/
structure Unreachable6 (n : Nat) (b : List UInt8) : Prop where
  version : byteAt b 0 / 16 = 6
  icmp : v6NextHeader b = nhIcmpv6
  type : byteAt b 40 = 1
  long : 88 ≤ b.length
  names : ∃ upper, chainUpperAt (v6NextHeader (b.drop 48)) 0 (b.drop 88) = some (n, upper)

/-- The packet tells that one of the protocol `n` was not delivered. -/
def UnreachableAbout (n : Nat) (b : List UInt8) : Prop := Unreachable4 n b ∨ Unreachable6 n b

variable {n : Nat} {f : StackBoundary.Frame} {owe : List StackBoundary.Frame} {limit : Nat}

section

variable {out full : Ipv4Datagram}

/-- What the first fragment of an answer carries is the start of what the answer does. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.Carries4Reply.starts (carries : Carries4Reply limit out owe) (whole : Ipv4Whole out)
    (member : f ∈ owe) (first : v4FragmentOffset f.bytes = 0) : WellFormed4 f.bytes ∧ payload4 f.bytes <+: out.payload := by
  rcases carries with ⟨g, rfl, ⟨encodes, -⟩, -⟩ | ⟨-, dgs, ⟨-, -, -, -, joined, parts⟩, same, each⟩
  · cases List.mem_singleton.mp member
    exact ⟨(encodes4_source encodes).1, (meaning4_reads encodes.2.2.2.2).2.2.2.2.2 ▸ List.prefix_rfl⟩
  · obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have insideD : i < dgs.length := by omega
    have encodes := (each (dgs[i], owe[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)).1.1
    obtain ⟨-, -, -, -, offset, data⟩ := meaning4_reads encodes.2.2.2.2
    obtain ⟨-, -, -, at_, -⟩ := parts i dgs[i] (List.getElem?_eq_getElem insideD)
    have before := IpLayerQueue.OwedMessage.lengths_joined ((dgs.take i).map (·.payload))
    rw [List.map_map] at before
    have none_ : ((dgs.take i).map (·.payload)).foldr (· ++ ·) [] = [] := List.length_eq_zero_iff.mp (by
      rw [← before, ← Nat.add_left_cancel_iff (n := out.header.fragmentOffset.toNat * 8)]
      exact at_.symm.trans (by rw [offset, first, whole.1]))
    refine ⟨(encodes4_source encodes).1, data ▸ ?_⟩
    have split : dgs = dgs.take i ++ dgs[i] :: dgs.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons insideD, List.take_append_drop]
    rw [← joined, congrArg (List.map _) split]
    simp only [List.map_append, List.map_cons, List.foldr_append, List.foldr_cons]
    rw [show ∀ (parts : List (List UInt8)) rest, parts.foldr (· ++ ·) rest = parts.foldr (· ++ ·) [] ++ rest from fun parts
        rest => by
      induction parts with
      | nil => rfl
      | cons a _ ih => exact (congrArg (a ++ ·) ih).trans (List.append_assoc ..).symm, none_]
    exact List.prefix_append ..

/-- The first octets that such an answer carries, up to those that name the protocol. -/
private theorem Unreachable4.reads (told : Unreachable4 n f.bytes) (carries : Carries4Reply limit out owe) (whole : Ipv4Whole out)
    (member : f ∈ owe) : 18 ≤ out.payload.length ∧ ∀ i < 18, byteAt out.payload i = byteAt f.bytes (20 + i) := by
  obtain ⟨formed, starts⟩ := carries.starts whole member told.first
  have header : v4Ihl f.bytes * 4 = 20 := by rw [v4Ihl, told.header]
  have long := told.long
  have fits := formed.fields.total_le_len
  have some_ : 18 ≤ (payload4 f.bytes).length := by simp only [payload4, header, slice, List.length_take, List.length_drop]; omega
  refine ⟨some_.trans starts.length_le, fun i inside => ?_⟩
  obtain ⟨rest, is⟩ := starts
  rw [← is, byteAt, List.getElem?_append_left (by omega), ← byteAt, payload4, header, slice, byteAt_take _ _ _ (by omega), byteAt,
      byteAt,
    List.getElem?_drop]

/-- **The answer to an ICMPv4 message or to a datagram that is given up is a Destination Unreachable only as the message `x` it
carries.** -/
theorem Unreachable4.message (told : Unreachable4 n f.bytes) {x : Icmp4Message} (carries : Carries4Reply limit out owe)
    (whole : Ipv4Whole out) (member : f ∈ owe) (means : icmp4Meaning out.payload = some x) :
    ∃ code mtu, x = .destinationUnreachable code mtu (out.payload.drop 8) := by
  have type := ((told.reads carries whole member).2 0 (by omega)).trans told.type
  have cases_ := (IpLayerV4.icmp4Meaning_cases _ _ means).2
  cases x <;> dsimp only at cases_
  case destinationUnreachable => obtain ⟨-, -, -, rfl⟩ := cases_; exact ⟨_, _, rfl⟩
  case redirect => exact absurd (cases_.type_eq.symm.trans type) (by decide)
  case unknown => exact absurd type cases_.not_unreachable
  all_goals omega

/-- An error about the datagram `a` that is a Destination Unreachable names its protocol. -/
theorem Unreachable4.quotes (told : Unreachable4 n f.bytes) {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {cause : Icmp4Cause}
    {cap : Nat}
    {orig : List UInt8} {x : Icmp4Message} (error : Icmp4ErrorResponse ctx a cause full x)
    (cut : out = full ∨ QuoteCut cap orig full out) (carries : Carries4Reply limit out owe) (member : f ∈ owe) :
    (∃ code mtu quote, x = .destinationUnreachable code mtu quote) ∧ v4Protocol a.octets = n := by
  obtain ⟨-, -, -, -, -, -, whole, -, -, -, ⟨-, means, -⟩, -, quoted⟩ := error
  have wholeOut : Ipv4Whole out := by
    rcases cut with rfl | ⟨-, -, -, header⟩
    · exact whole
    · unfold Ipv4Whole; rw [header]; exact whole
  obtain ⟨long, reads⟩ := told.reads carries wholeOut member
  obtain ⟨some_, same⟩ : 18 ≤ full.payload.length ∧ ∀ i < 18, (i < 2 ∨ 4 ≤ i) → byteAt full.payload i = byteAt out.payload i := by
    rcases cut with rfl | ⟨-, -, payload, -⟩
    · exact ⟨long, fun _ _ _ => rfl⟩
    · have size : (full.payload.take (cap - 20)).length = out.payload.length := by
        rw [payload] at long ⊢
        simp only [withChecksum, overwrite, List.length_append, List.length_take, List.length_drop, IpLayerWire.length_natBytes,
          List.length_cons, List.length_nil] at long ⊢
        omega
      have kept := List.length_take_le' (cap - 20) full.payload
      refine ⟨by omega, fun i inside outside => ?_⟩
      rw [payload, byteAt_withChecksum 2 i (by omega) outside, byteAt_take _ _ _ (by rw [List.length_take] at size; omega)]
  have type := (same 0 (by omega) (by omega)).trans ((reads 0 (by omega)).trans told.type)
  have named := (same 17 (by omega) (by omega)).trans ((reads 17 (by omega)).trans told.names)
  have cases_ := (IpLayerV4.icmp4Meaning_cases _ _ means).2
  cases x <;> dsimp only at cases_ quoted
  case destinationUnreachable =>
    obtain ⟨-, -, -, rfl⟩ := cases_
    obtain ⟨rest, is⟩ := quoted.1
    refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    rw [v4Protocol, ← is, byteAt, List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop]
    exact named
  case redirect => exact absurd (cases_.type_eq.symm.trans type) (by decide)
  all_goals omega

end

variable {c : Ipv6Config} {out : List UInt8}

/-- No Echo Reply is a Destination Unreachable, and no fragment of one. -/
theorem Unreachable6.no_reply (told : Unreachable6 n f.bytes) {cfg : HostConfig} {addresses : Ipv6NodeAddresses}
    {src dst : BitVec 128}
    {request : List UInt8} {ident : Option (BitVec 32)} (echo : Icmp6EchoReplyFor c addresses src dst request out)
    (carries : Carries6Reply cfg limit out owe ident) (member : f ∈ owe) : False := by
  obtain ⟨-, -, -, _, _, _, _, -, ⟨_, _, encodes, -, -, -, means, -⟩, -⟩ := echo
  rcases carries with ⟨_, g, rfl, bytes, _⟩ | ⟨_, _, _, pkts, _, split, fragments, count, each⟩
  · cases List.mem_singleton.mp member
    rw [← bytes] at encodes
    obtain ⟨_, is⟩ := encodes6_unreachable encodes told.icmp means told.type
    cases is
  · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
    have insideP : j < pkts.length := by omega
    have bytes : owe[j].bytes = pkts[j] := (each (pkts[j], owe[j]) (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩)).1
    have next := fragment6_next split fragments pkts[j] (List.getElem_mem insideP)
    rw [← bytes, told.icmp] at next
    exact next.elim (absurd · (by decide)) fun ⟨same, other⟩ => other same.symm

/-- An ICMPv6 error about the packet `a` that is a Destination Unreachable names its protocol. -/
theorem Unreachable6.quotes (told : Unreachable6 n out) {addresses : Ipv6NodeAddresses} {a : Ipv6Arrival} {cause : Icmp6Cause}
    {required : Prop} {burst perSecond now : Nat} {past : List Nat} {x : Icmp6Message}
    (report : Icmp6ReportFor c addresses a cause required burst perSecond now past (some (out, x))) :
    (∃ code quote, Icmp6ErrorFor c a.packet cause (.destinationUnreachable code quote)) ∧
      ∀ protocol, NamesProtocol protocol a.packet → protocol = n := by
  obtain ⟨-, -, -, -, -, -, version, -, -, about, ⟨_, _, encodes, -, -, ⟨-, means, -⟩, quoted⟩, -⟩ := report
  obtain ⟨_, rfl⟩ := encodes6_unreachable encodes told.icmp means told.type
  refine ⟨⟨_, _, about⟩, ?_⟩
  rintro protocol (⟨four, -⟩ | ⟨cfg, position, ipsec, -, -, ends⟩)
  · exact absurd (version.symm.trans four) (by decide)
  · obtain ⟨upper, chain⟩ := told.names
    have reads : Reads a.packet 0 (out.drop 48) := quoted.2 ▸
      (Reads.take (fun _ _ => by rw [Nat.zero_add]) _).take _
    have long := told.long
    have next : v6NextHeader (out.drop 48) = byteAt a.packet 6 := reads 6 (by rw [List.length_drop]; omega)
    have rest := reads.drop 40
    rw [List.drop_drop] at rest
    exact walk_upper_chain ipsec _ _ _ _ _ _ _ rest ends (next ▸ chain)

end IpLayerTop
