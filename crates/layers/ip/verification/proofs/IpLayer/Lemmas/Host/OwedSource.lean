import RfcFormIpHostOwedFirst
import RfcFormIpHostDraws4Owed
import IpLayer.Top.HostSettings
import IpLayer.Top.UpperHeader
import IpLayer.Lemmas.SpecFields.HeaderPositions
import IpLayer.Lemmas.SpecFields.Icmp4Error
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Lemmas.Addresses6
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import Ip.Facts.Padding

/-! # Every message owed goes from an address the host holds

`rfc/ip` sends an ICMP answer from an address of the host: an ICMPv4 one from an address it holds
(`Ipv4HostMaySend`), an ICMPv6 one from one of its unicast addresses (`Ipv6NodeMaySend`). So each
event keeps the owed messages from held addresses (`step_owedSource`). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerOwedSource

/-- An owed message goes from an address the host holds, or, for an IGMPv2
message or an MLDv2 report, from the unspecified address. An IPv4 one has a
header its receiver accepts (`WellFormed4`). -/
def OwedSourceHeld (cfg : HostConfig) (f : StackBoundary.Frame) : Prop :=
  if 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6 then SourceHeld6 cfg f.bytes
  else WellFormed4 f.bytes ∧ (cfg.local4 (source4 f.bytes) = true ∨
    (source4 f.bytes = List.replicate 4 0 ∧ FictionetSpec.Ip.v4Protocol f.bytes = 2))

variable {cfg : HostConfig} {f : StackBoundary.Frame}

theorem held4 (formed : WellFormed4 f.bytes) (held : cfg.local4 (source4 f.bytes) = true) :
    OwedSourceHeld cfg f := by
  unfold OwedSourceHeld
  rw [ite_eq_right fun h => by have := formed.2.1; omega]
  exact ⟨formed, .inl held⟩

/-- What the header of an IPv6 packet names next, or, in a fragment, what the Fragment header right after it names. -/
def carried6 (b : List UInt8) : Nat := if v6NextHeader b = nhFragment then byteAt b 40 else v6NextHeader b

/-- The octets are an IPv6 packet that carries neither TCP nor UDP. When ICMPv6 comes right after its header, the message is
whole and is no Echo Request and no Packet Too Big. -/
structure Plain6 (b : List UInt8) : Prop where
  long : 40 ≤ b.length
  version : byteAt b 0 / 16 = 6
  carries : carried6 b ≠ 6 ∧ carried6 b ≠ 17
  answer : v6NextHeader b = nhIcmpv6 → WellFormed6 b ∧ byteAt b 40 ≠ 128 ∧ byteAt b 40 ≠ 2

/-- An owed message is an IPv6 packet from a unicast address of the host. -/
structure Sent6 (cfg : HostConfig) (f : StackBoundary.Frame) : Prop extends Plain6 f.bytes where
  source : cfg.own6 (source6 f.bytes) = true

theorem Sent6.held (sent : Sent6 cfg f) : OwedSourceHeld cfg f := by
  unfold OwedSourceHeld
  rw [ite_eq_left ⟨sent.long, sent.version⟩]
  exact .inl sent.source

theorem slice_eq (P : List UInt8) (a n : Nat) (h : a + n ≤ P.length) :
    slice P a n = natBytes n (beNat P a n) := IpLayerWireFacts.slice_natBytes P a n h

/-- The octets of an encoded IPv4 datagram: well formed, from the datagram's source. -/
theorem encodes4_source {d : Ipv4Datagram} {b : List UInt8} (h : Ipv4Encodes d b) :
    WellFormed4 b ∧ source4 b = natBytes 4 d.header.src.toNat := by
  have valid := h.1
  have meaning := h.2.2.2.2
  unfold ipv4Meaning at meaning
  dsimp only at meaning
  split at meaning
  · rename_i shape
    constructor
    · have version := valid .badVersion
      have checksum := valid .badChecksum
      simp only [Ipv4HasError, v4Version, not_and, Decidable.not_not] at version checksum
      exact ⟨shape.1, version (by omega), shape.2.1, shape.2.2.1, shape.2.2.2.1,
        Classical.not_not.mp (checksum shape.1 shape.2.1 (by omega))⟩
    · split at meaning
      · have eq := Option.some.inj meaning
        rw [← eq]
        have small : v4Src b < 2 ^ 32 := IpLayerWire.beNat_lt b 12 4
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
        exact slice_eq b 12 4 (by omega)
      · cases meaning
  · cases meaning

theorem carries4_held {d : Ipv4Datagram} (carries : Carries4 d f)
    (own : (hostAddresses cfg).ownAddress d.header.src) : OwedSourceHeld cfg f := by
  obtain ⟨formed, source⟩ := encodes4_source carries.1
  exact held4 formed (by rw [source]; exact own)

theorem carries4Reply_held {limit : Nat} {out : Ipv4Datagram} {fs : List StackBoundary.Frame}
    (carries : Carries4Reply limit out fs) (own : (hostAddresses cfg).ownAddress out.header.src) :
    ∀ f ∈ fs, OwedSourceHeld cfg f := by
  rcases carries with ⟨g, rfl, one, _⟩ | ⟨_, dgs, fragments, same, each⟩
  · intro f member
    rw [List.mem_singleton.mp member]
    exact carries4_held one own
  · intro f member
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have insideD : i < dgs.length := by omega
    have paired := (each (dgs[i], fs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp; omega, by simp⟩)).1
    have facts := fragments.2.2.2.2.2 i dgs[i] (List.getElem?_eq_getElem insideD)
    have src : dgs[i].header.src = out.header.src := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, src, _⟩ := facts
      exact src
    exact carries4_held paired (by rw [src]; exact own)

/-- Cutting the quote of an error leaves its source. -/
theorem cut_source {limit : Nat} {orig : List UInt8} {full out : Ipv4Datagram}
    (cut : out = full ∨ QuoteCut limit orig full out) : full.header.src = out.header.src := by
  rcases cut with rfl | ⟨_, _, _, header⟩
  · rfl
  · rw [header]

/-- An encoded IPv6 packet has the version 6. -/
theorem encodes6_version {c : Ipv6Config} {p : Ipv6Packet} {out : List UInt8}
    (encodes : Ipv6Encodes c p out) : byteAt out 0 / 16 = 6 := by
  have meaning := encodes.2.2.1
  unfold ipv6Meaning at meaning
  split at meaning
  · rename_i shape
    exact shape.2.2
  · cases meaning

/-- When an upper layer that the node knows comes right after the header, the walk of a packet ends there. -/
theorem walk6_upper {c : Ipv6Config} {b : List UInt8} (upper : UpperHeader (v6NextHeader b))
    (known : v6NextHeader b = nhIcmpv6 ∨ c.recognizesUpper (v6NextHeader b) = true) :
    ipv6Walk c b = { exts := [], soft := [], result := .ok (.upper (v6NextHeader b) 40) } := by
  simp only [UpperHeader, List.mem_cons, List.not_mem_nil, or_false, not_or] at upper
  unfold ipv6Walk walkChain
  simp [upper, known, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]

/-- Such an encoded packet has no extension header, and its message is all that comes after the header. -/
theorem encodes6_icmp {c : Ipv6Config} {p : Ipv6Packet} {out : List UInt8} (encodes : Ipv6Encodes c p out)
    (icmp : v6NextHeader out = nhIcmpv6) :
    WellFormed6 out ∧ p.exts = [] ∧ p.body = slice out 40 (v6PacketPayloadLength out) := by
  have meaning := encodes.2.2.1
  unfold ipv6Meaning at meaning
  split at meaning
  · rename_i shape
    rw [walk6_upper (by rw [icmp]; decide) (.inl icmp)] at meaning
    cases meaning
    exact ⟨⟨shape.1, shape.2.2, shape.2.1⟩, rfl, by simp [Ipv6Tail.offset]⟩
  · cases meaning

/-- An ICMPv6 message that is no Echo Request and no Packet Too Big has another type. -/
theorem icmp6_type {m : Bytes} {x : Icmp6Message} (read : icmp6Meaning m = some x)
    (other : ∀ c id sq data, x ≠ .echoRequest c id sq data) (size : ∀ mtu q, x ≠ .packetTooBig mtu q) :
    0 < m.length ∧ byteAt m 0 ≠ 128 ∧ byteAt m 0 ≠ 2 := by
  unfold icmp6Meaning at read
  dsimp only at read
  by_cases short : m.length < if icmp6IsKnown (icmpType m) then 8 else 4
  · rw [ite_eq_left short] at read; cases read
  · rw [ite_eq_right short] at read
    refine ⟨by split at short <;> omega, fun type => ?_, fun type => ?_⟩
    · have type : icmpType m = 128 := type
      simp only [type, Nat.reduceEqDiff, ↓reduceIte, Option.some.injEq] at read
      exact other _ _ _ _ read.symm
    · have type : icmpType m = 2 := type
      simp only [type, Nat.reduceEqDiff, ↓reduceIte, Option.some.injEq] at read
      exact size _ _ read.symm

/-- The packet with an ICMPv6 message of type 1 right after its header tells that a packet could not be delivered, and quotes it. -/
theorem encodes6_unreachable {c : Ipv6Config} {p : Ipv6Packet} {out : List UInt8} {x : Icmp6Message} (encodes : Ipv6Encodes c p out)
    (icmp : v6NextHeader out = nhIcmpv6) (read : icmp6Meaning p.body = some x) (type : byteAt out 40 = 1) :
    ∃ code, x = .destinationUnreachable code (out.drop 48) := by
  have body : p.body = out.drop 40 := by
    rw [(encodes6_icmp encodes icmp).2.2, slice, List.take_of_length_le (by rw [List.length_drop]; have := encodes.2.1; omega)]
  replace type : icmpType (out.drop 40) = 1 := by simpa [icmpType, byteAt] using type
  rw [body] at read
  simp only [icmp6Meaning, type, show icmp6IsKnown 1 = true from rfl, ↓reduceIte, List.drop_drop] at read
  split_ifs at read
  cases read
  exact ⟨_, rfl⟩

/-- Headers that end at an ICMPv6 message do not start with one of TCP or UDP. -/
private theorem walk6_start {c : Ipv6Config} {pl nh at_ pos base off : Nat} {first : Bool} {l : Bytes}
    (walked : (walkChain c pl nh at_ first pos l base).result = .ok (.upper nhIcmpv6 off)) : nh ≠ 6 ∧ nh ≠ 17 := by
  constructor <;> rintro rfl <;> unfold walkChain at walked <;>
    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6] at walked <;>
    split at walked <;> cases walked

/-- Neither does the Fragment header name one of them, where it comes first. -/
private theorem walk6_fragment {c : Ipv6Config} {pl at_ pos base off : Nat} {first : Bool} {l : Bytes}
    (walked : (walkChain c pl nhFragment at_ first pos l base).result = .ok (.upper nhIcmpv6 off)) :
    8 ≤ l.length ∧ byteAt l 0 ≠ 6 ∧ byteAt l 0 ≠ 17 := by
  unfold walkChain at walked
  simp only [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, Nat.reduceEqDiff, false_and, or_self,
    ↓reduceIte] at walked
  split at walked
  · cases walked
  split at walked
  · cases walked
  split at walked
  · cases walked
  split at walked
  · exact ⟨by omega, walk6_start walked⟩
  · split_ifs at walked <;> cases walked

/-- An encoded ICMPv6 packet carries neither TCP nor UDP. -/
theorem encodes6_plain {c : Ipv6Config} {p : Ipv6Packet} {out : List UInt8} {off : Nat} {x : Icmp6Message}
    (encodes : Ipv6Encodes c p out) (icmp : p.tail = .upper nhIcmpv6 off) (read : icmp6Meaning p.body = some x)
    (other : ∀ c id sq data, x ≠ .echoRequest c id sq data) (size : ∀ mtu q, x ≠ .packetTooBig mtu q) : Plain6 out where
  long := Witness.encodes6_len encodes
  version := encodes6_version encodes
  carries := by
    have meaning := encodes.2.2.1
    unfold ipv6Meaning at meaning
    split at meaning
    · split at meaning
      · rename_i tail walked
        cases meaning
        dsimp only at icmp
        subst icmp
        unfold ipv6Walk at walked
        split at walked
        · next special => simp [carried6, special.2.1, nhHopByHop, nhFragment]
        unfold carried6
        split
        · rename_i fragment
          obtain ⟨long, names⟩ := walk6_fragment (fragment ▸ walked)
          simp only [v6Payload, slice, List.length_take] at long
          rwa [byteAt, v6Payload, slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at names
        · exact walk6_start walked
      · cases meaning
    · cases meaning
  answer first := by
    obtain ⟨formed, -, body⟩ := encodes6_icmp encodes first
    obtain ⟨some_, type⟩ := icmp6_type read other size
    rw [body] at some_ type
    refine ⟨formed, ?_⟩
    unfold byteAt slice at type
    simp only [slice, List.length_take] at some_
    rwa [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at type

/-- An encoded ICMPv6 packet the node may put on the network goes from one of its unicast
addresses, once it does so when the source is the unspecified address. -/
theorem encodes6_held {c : Ipv6Config} {n : Ipv6NodeAddresses} {p : Ipv6Packet} {out : List UInt8}
    (encodes : Ipv6Encodes c p out) (send : Ipv6NodeMaySend n true p.header)
    (specified : (BitVec.ofNat 128 (v6Src out)).toNat = 0 → cfg.own6 (source6 out) = true)
    (same : n.ownUnicast = (nodeAddresses cfg).ownUnicast := by rfl) :
    40 ≤ out.length ∧ byteAt out 0 / 16 = 6 ∧ cfg.own6 (source6 out) = true := by
  have long := Witness.encodes6_len encodes
  have meaning := encodes.2.2.1
  unfold ipv6Meaning at meaning
  split at meaning
  · rename_i shape
    have src : p.header.src = BitVec.ofNat 128 (v6Src out) := by
      split at meaning
      · rw [← Option.some.inj meaning]
      · cases meaning
    refine ⟨long, encodes6_version encodes, ?_⟩
    by_cases zero : (BitVec.ofNat 128 (v6Src out)).toNat = 0
    · exact specified zero
    have small : v6Src out < 2 ^ 128 := IpLayerWire.beNat_lt out 8 16
    have own : (nodeAddresses cfg).ownUnicast p.header.src := by
      rcases send.1 with own | unspecified | inside
      · exact same ▸ own
      · exact absurd (src ▸ unspecified) zero
      · cases inside.1
    rw [src] at own
    have eq : source6 out = natBytes 16 (v6Src out) := IpLayerV6.source6_eq out long
    have back : (BitVec.ofNat 128 (v6Src out)).toNat = v6Src out := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    have := show cfg.own6 (natBytes 16 (BitVec.ofNat 128 (v6Src out)).toNat) = true from own
    rwa [back, ← eq] at this
  · cases meaning

/-- Only a packet too long for a link makes a Packet Too Big. -/
private theorem _root_.FictionetSpec.Ip.Icmp6ErrorFor.no_size {c : Ipv6Config} {p : Bytes} {cause : Icmp6Cause} {x : Icmp6Message}
    (about : Icmp6ErrorFor c p cause x) (size : ∀ mtu, cause ≠ .tooBig mtu) : ∀ mtu q, x ≠ .packetTooBig mtu q := by
  rintro _ _ rfl
  unfold Icmp6ErrorFor at about
  cases cause <;> grind [Icmp6Cause.unreachableCode]

/-- An ICMPv6 error goes from one of the node's unicast addresses. -/
theorem report6_sent {c : Ipv6Config} {n : Ipv6NodeAddresses} {a : Ipv6Arrival} {cause : Icmp6Cause} {required : Prop}
    {burst perSecond now : Nat} {past : List Nat} {out : List UInt8} {x : Icmp6Message}
    (network : a.onLoopback = false)
    (report : Icmp6ReportFor c n a cause required burst perSecond now past (some (out, x))) (bytes : f.bytes = out)
    (same : n.ownUnicast = (nodeAddresses cfg).ownUnicast := by rfl) (size : ∀ mtu, cause ≠ .tooBig mtu := by nofun) : Sent6 cfg
        f := by
  obtain ⟨_, _, _, _, _, _, _, _, _, about, ⟨p, off, encodes, send, icmp, body, quote⟩, _, source⟩ := report
  rw [network] at send
  obtain ⟨_, _, own⟩ := encodes6_held encodes send (fun zero => absurd zero source.1) same
  exact .mk (bytes ▸ encodes6_plain encodes icmp body.2.1 (by rintro _ _ _ _ rfl; exact quote)
    (about.no_size size)) (by rw [bytes]; exact own)

/-- The ICMPv6 error a report makes, if any, goes from one of the node's unicast addresses. -/
theorem reported6_sent {c : Ipv6Config} {n : Ipv6NodeAddresses} {a : Ipv6Arrival} {cause : Icmp6Cause} {required : Prop}
    {burst perSecond now : Nat} {past : List Nat} {report : Option (Bytes × Icmp6Message)}
    {owe : Option StackBoundary.Frame} (same : n.ownUnicast = (nodeAddresses cfg).ownUnicast)
    (network : a.onLoopback = false)
    (shape : match report, owe with
      | none, none => True
      | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
      | _, _ => False)
    (sent : Icmp6ReportFor c n a cause required burst perSecond now past report) (size : ∀ mtu, cause ≠ .tooBig mtu := by nofun) :
    ∀ f ∈ owe.toList, Sent6 cfg f := by
  intro f member
  obtain rfl := Option.mem_toList.mp member
  cases report with
  | none => cases shape
  | some r => exact report6_sent network sent shape.1 same size

/-- Octets written over others leave those outside them. -/
private theorem overwrite_outside {b v : Bytes} {off k : Nat} (fits : off ≤ b.length) (inside : k < b.length)
    (clear : k < off ∨ off + v.length ≤ k) : (overwrite b off v)[k]? = b[k]? := by
  unfold overwrite
  rcases clear with before | after
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt before]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1
    simp
    omega

/-- The Next Header field that a fragment changes is the IPv6 header's, which then is all that each fragment repeats, or that of
a header after it. -/
private theorem split6_parts {c : Ipv6Config} {upper : Nat} {out : List UInt8} {parts : Ipv6Parts}
    (split : Ipv6Split c upper out parts) :
    parts.nhField = 6 ∧ parts.perFragment = out.take 40 ∨ 40 ≤ parts.nhField ∧ v6NextHeader out ≠ nhIcmpv6 := by
  obtain ⟨p, encodes, _, _, _, per, field, _⟩ := split
  rw [field]
  split
  · rename_i last
    have inside := List.mem_filter.mp (List.mem_of_getLast? last)
    refine .inr ⟨(of_decide_eq_true inside.2).2, fun icmp => ?_⟩
    rw [(encodes6_icmp encodes icmp).2.1] at inside
    cases inside.1
  · rename_i none_
    obtain ⟨after, head⟩ := exts6_positions encodes.2.2.1
    refine .inl ⟨rfl, per.trans (congrArg (out.take ·) ?_)⟩
    simp only [List.getLast?_eq_none_iff, List.filter_eq_nil_iff, decide_eq_true_eq] at none_
    split
    · rename_i r last
      have inside := (List.mem_filter.mp (List.mem_of_getLast? last)).1
      have := none_ r inside
      simp only [last] at this
      have := after r inside
      grind
    · rename_i none2
      split
      · rename_i h first
        split
        · rename_i zero
          have := none_ h (List.mem_of_head? first)
          simp only [none2, first, zero, ↓reduceIte] at this
          have := head h first
          grind
        · rfl
      · rfl
/-- The seventh octet of a fragment is that of the header with the field changed. -/
private theorem fragment6_seventh {mtu : Nat} {parts : Ipv6Parts} {ident : BitVec 32} {pkts : List Bytes}
    (fragments : Ipv6Fragmentation mtu ident parts pkts) :
    ∀ pkt ∈ pkts, pkt[6]? = (overwrite parts.perFragment parts.nhField [44])[6]? := by
  obtain ⟨pieces, _, count, _, long, field, _, _, each⟩ := fragments
  intro pkt member
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  have made := (each i pieces[i] pkts[i] (List.getElem?_eq_getElem (by omega))
    (List.getElem?_eq_getElem inside)).2.2.2.2.2.1
  have inner : (overwrite parts.perFragment parts.nhField [44]).length = parts.perFragment.length := by
    simp [overwrite]; omega
  rw [made, List.append_assoc, List.append_assoc, List.getElem?_append_left (by simp [overwrite, natBytes]; omega),
    overwrite_outside (by omega) (by omega) (by simp [natBytes])]

/-- When the field is that of a later header, each fragment names what the packet does. -/
private theorem fragment6_keeps {c : Ipv6Config} {upper mtu : Nat} {out : List UInt8} {parts : Ipv6Parts}
    {ident : BitVec 32} {pkts : List Bytes} (split : Ipv6Split c upper out parts)
    (fragments : Ipv6Fragmentation mtu ident parts pkts) (later : 40 ≤ parts.nhField) :
    ∀ pkt ∈ pkts, v6NextHeader pkt = v6NextHeader out := by
  intro pkt member
  have read := fragment6_seventh fragments pkt member
  obtain ⟨_, _, _, _, _, per, _⟩ := split
  obtain ⟨_, _, _, _, long, field, _⟩ := fragments
  unfold v6NextHeader byteAt
  rw [read, overwrite_outside (by omega) (by omega) (.inl (by omega)), per, List.getElem?_take_of_lt (by
    rw [per, List.length_take] at long; omega)]

/-- A fragment of an IPv6 packet names the Fragment header after its own, or what the packet does (RFC 8200 4.5). -/
theorem fragment6_next {c : Ipv6Config} {upper mtu : Nat} {out : List UInt8} {parts : Ipv6Parts}
    {ident : BitVec 32} {pkts : List Bytes} (split : Ipv6Split c upper out parts)
    (fragments : Ipv6Fragmentation mtu ident parts pkts) :
    ∀ pkt ∈ pkts, v6NextHeader pkt = nhFragment ∨ v6NextHeader pkt = v6NextHeader out ∧ v6NextHeader out ≠ nhIcmpv6 := by
  intro pkt member
  have read := fragment6_seventh fragments pkt member
  rcases split6_parts split with ⟨is, -⟩ | ⟨later, other⟩
  · obtain ⟨_, _, _, _, long, _⟩ := fragments
    refine .inl ?_
    unfold v6NextHeader byteAt
    rw [read, is, overwrite, List.append_assoc, List.getElem?_append_right (by simp)]
    simp [show min 6 parts.perFragment.length = 6 by omega, nhFragment]
  · exact .inr ⟨fragment6_keeps split fragments later pkt member, other⟩

/-- Either no fragment has its Fragment header right behind the IPv6 header, or each one has. Then the header has the number of the
datagram, and says whether more come. -/
theorem fragment6_parts {c : Ipv6Config} {upper mtu : Nat} {out : List UInt8} {parts : Ipv6Parts} {ident : BitVec 32}
    {pkts : List Bytes} (split : Ipv6Split c upper out parts) (fragments : Ipv6Fragmentation mtu ident parts pkts) :
    (∀ pkt ∈ pkts, v6NextHeader pkt ≠ nhFragment) ∨ ∀ (i : Nat) pkt, pkts[i]? = some pkt →
      v6NextHeader pkt = nhFragment ∧ fragId pkt 40 = ident.toNat ∧ fragMore pkt 40 = decide (i + 1 < pkts.length) := by
  rcases split6_parts split with ⟨field, per⟩ | ⟨later, -⟩
  · refine .inr fun i pkt here => ?_
    obtain ⟨pieces, two, count, _, long, _, _, _, each⟩ := fragments
    have inside := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨-, -, -, -, -, made, -⟩ := each i (pieces[i]'(by omega)) pkt (List.getElem?_eq_getElem _) here
    have length : parts.perFragment.length = 40 := by
      rw [per, List.length_take] at long ⊢; omega
    have small := ident.isLt
    generalize written : _ / 8 * 8 = eights at made
    have even : eights % 2 = 0 := by omega
    rw [made]
    refine ⟨?_, ?_, ?_⟩
    · simp only [field, v6NextHeader, byteAt]
      simp [overwrite, length, natBytes, List.getElem?_append, List.range_succ, nhFragment]
    · simp only [field, fragId, be32, beNat, byteAt]
      simp [overwrite, length, natBytes, List.getElem?_append, List.range_succ]
      omega
    · simp only [field, fragMore, be16, beNat, byteAt]
      simp [overwrite, length, natBytes, List.getElem?_append, List.range_succ]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      split_ifs <;> omega
  · exact .inl fun pkt member => fragment6_keeps split fragments later pkt member ▸ split_next split

/-- The first fragment of a packet without a Fragment header is none that comes later. -/
theorem fragment6_starts {c : Ipv6Config} {upper mtu : Nat} {out pkt : List UInt8} {parts : Ipv6Parts}
    {ident : BitVec 32} {pkts : List Bytes} (split : Ipv6Split c upper out parts)
    (fragments : Ipv6Fragmentation mtu ident parts pkts) (first : pkts[0]? = some pkt)
    (plain : v6NextHeader out ≠ nhFragment) : v6NextHeader pkt ≠ nhFragment ∨ fragOffset pkt 40 = 0 := by
  rcases split6_parts split with ⟨field, per⟩ | ⟨later, -⟩
  · obtain ⟨pieces, two, count, _, long, _, _, _, each⟩ := fragments
    obtain ⟨-, -, -, -, -, made, -⟩ := each 0 pieces[0] pkt (List.getElem?_eq_getElem (by omega)) first
    refine .inr ?_
    have length : parts.perFragment.length = 40 := by
      rw [per, List.length_take] at long ⊢; omega
    have more : ¬ 0 + 1 = pieces.length := by omega
    rw [made]
    simp only [more, ↓reduceIte, field, fragOffset, be16, beNat, byteAt]
    simp [overwrite, length, natBytes, List.getElem?_append, List.range_succ]
  · exact .inl (fragment6_keeps split fragments later pkt (List.mem_of_getElem? first) ▸ plain)

/-- A fragment of an IPv6 packet has the packet's version, source and destination (RFC 8200 4.5). -/
theorem fragment6_source {c : Ipv6Config} {upper mtu : Nat} {out : List UInt8} {parts : Ipv6Parts}
    {ident : BitVec 32} {pkts : List Bytes} (split : Ipv6Split c upper out parts)
    (fragments : Ipv6Fragmentation mtu ident parts pkts) :
    ∀ pkt ∈ pkts, 40 ≤ pkt.length ∧ byteAt pkt 0 = byteAt out 0 ∧ source6 pkt = source6 out ∧
      destination6 pkt = destination6 out ∧ trafficClass6 pkt = trafficClass6 out := by
  have away := (split6_parts split).imp And.left And.left
  obtain ⟨_, _, _, _, _, per, _⟩ := split
  obtain ⟨pieces, _, count, _, perLong, _, _, _, each⟩ := fragments
  intro pkt member
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  have made := (each i pieces[i] pkts[i] (List.getElem?_eq_getElem (by omega))
    (List.getElem?_eq_getElem inside)).2.2.2.2.2.1
  have reads : ∀ k, k < 40 → (k < 4 ∨ 8 ≤ k) → pkts[i][k]? = out[k]? := by
    intro k small free
    have base : parts.perFragment[k]? = out[k]? := by
      have : k < parts.perFragment.length := by omega
      rw [per] at this ⊢
      rw [List.length_take] at this
      exact List.getElem?_take_of_lt (by omega)
    have inner : (overwrite parts.perFragment parts.nhField [44]).length = parts.perFragment.length := by
      simp [overwrite]; omega
    have outer : ∀ v : Bytes, v.length = 2 →
        (overwrite (overwrite parts.perFragment parts.nhField [44]) 4 v).length =
          parts.perFragment.length := by
      intro v two
      simp only [overwrite, List.length_append, List.length_take, List.length_drop, two] at inner ⊢
      simp only [List.length_cons, List.length_nil] at inner ⊢
      omega
    rw [made, ← base, List.append_assoc, List.append_assoc,
      List.getElem?_append_left (by rw [outer _ (by simp [natBytes])]; omega),
      overwrite_outside (by omega) (by omega) (by simp [natBytes]; omega),
      overwrite_outside (by omega) (by omega) (by simp; omega)]
  have long' : 40 ≤ pkts[i].length := by
    rw [made]
    simp [overwrite, natBytes]
    omega
  have address (at_ : Nat) (low : 8 ≤ at_) (high : at_ ≤ 24) : slice pkts[i] at_ 16 = slice out at_ 16 := by
    apply List.ext_getElem?
    intro k
    unfold slice
    by_cases small : k < 16
    · rw [List.getElem?_take_of_lt small, List.getElem?_take_of_lt small, List.getElem?_drop,
        List.getElem?_drop, reads (at_ + k) (by omega) (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have first (k : Nat) (low : k < 4) : byteAt pkts[i] k = byteAt out k := by
    unfold byteAt; rw [reads k (by omega) (.inl low)]
  exact ⟨long', first 0 (by omega), address 8 le_rfl (by omega), address 24 (by omega) le_rfl,
    by rw [trafficClass6, trafficClass6, first 0 (by omega), first 1 (by omega)]⟩

/-- A fragment of an IPv6 packet carries what the packet does. -/
private theorem fragment6_carries {c : Ipv6Config} {upper mtu : Nat} {out pkt : List UInt8} {parts : Ipv6Parts}
    {ident : BitVec 32} {pkts : List Bytes} (split : Ipv6Split c upper out parts)
    (fragments : Ipv6Fragmentation mtu ident parts pkts) (member : pkt ∈ pkts) : carried6 pkt = carried6 out := by
  have whole : carried6 out = v6NextHeader out := ite_eq_right (split_next split)
  rcases split6_parts split with ⟨field, per⟩ | ⟨later, -⟩
  · obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    obtain ⟨pieces, two, count, _, long, _, _, _, each⟩ := fragments
    obtain ⟨-, -, -, -, -, made, -⟩ := each i (pieces[i]'(by omega)) pkts[i] (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem inside)
    have length : parts.perFragment.length = 40 := by
      rw [per, List.length_take] at long ⊢; omega
    have names : byteAt parts.perFragment 6 = v6NextHeader out := by
      rw [per, byteAt, List.getElem?_take_of_lt (by omega)]; rfl
    rw [whole, ← names, made]
    simp [field, carried6, v6NextHeader, byteAt, overwrite, length, natBytes, List.getElem?_append, List.range_succ, nhFragment]
  · have same := fragment6_keeps split fragments later pkt member
    rw [whole, ← same]
    exact ite_eq_right (same ▸ split_next split)

/-- So is a fragment of such a packet, and it names no ICMPv6. -/
theorem Plain6.fragment {c : Ipv6Config} {upper mtu : Nat} {out pkt : List UInt8} {parts : Ipv6Parts}
    {ident : BitVec 32} {pkts : List Bytes} (plain : Plain6 out) (split : Ipv6Split c upper out parts)
    (fragments : Ipv6Fragmentation mtu ident parts pkts) (member : pkt ∈ pkts) : Plain6 pkt := by
  obtain ⟨long, version, _⟩ := fragment6_source split fragments pkt member
  have next := fragment6_next split fragments pkt member
  simp only [nhFragment, nhIcmpv6] at next
  exact ⟨long, version ▸ plain.version, fragment6_carries split fragments member ▸ plain.carries, fun icmp => by
    simp only [nhIcmpv6] at icmp; omega⟩

/-- What `rfc/ip` answers an ICMPv4 message with goes from an address of the host. -/
theorem answer4_held {ch : Choices} {now : Nat} {st st' : HostPaths} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {owe : List StackBoundary.Frame}
    {cache : Pmtu4Cache} {longest : Nat} (answer : Answer4 cfg ch now st cache longest p link act owe st') :
    ∀ f ∈ owe, OwedSourceHeld cfg f := by
  have none_owed : owe = [] → ∀ f ∈ owe, OwedSourceHeld cfg f := by
    rintro rfl f member; cases member
  by_cases accepted : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, _, sound, bad⟩ := answer.1 accepted
    by_cases wrong : ∃ e, Icmp4HasError d.payload e
    · exact none_owed (bad wrong).2.1
    · obtain ⟨x, spec, _, _, _, _, _, _, allowed, owes⟩ := sound (not_exists.mp wrong)
      cases act with
      | reply out =>
        rcases owes.1 with carries | ⟨silent, _⟩
        · refine carries4Reply_held carries ?_
          obtain ⟨_, _, _, action⟩ := allowed
          have sends : ∀ out', Icmp4Action.reply out = .reply out' →
              Ipv4HostMaySend (hostAddresses cfg) false true false out' →
              (hostAddresses cfg).ownAddress out.header.src := by
            intro out' same send
            cases same
            rcases send.2.1 with own | initializing
            · exact own.1
            · cases initializing.1
          cases x with
          | echo =>
            rcases action with ⟨out', same, send, _⟩ | ⟨silent, _⟩
            · exact sends out' same send
            · cases silent
          | timestamp =>
            rcases action with ⟨_, out', same, send, _⟩ | ⟨silent, _⟩
            · exact sends out' same send
            · cases silent
          | informationRequest =>
            rcases action with silent | ⟨own, out', same, src, _⟩
            · cases silent
            · cases same
              rw [src]; exact own
          | redirect =>
            rcases action with ⟨_, _, other⟩ | ⟨_, other⟩ | ⟨_, other⟩ <;> cases other
          | sourceQuench =>
            rcases action with other | ⟨_, _, other⟩ <;> cases other
          | echoReply =>
            rcases action with other | ⟨_, other⟩ <;> cases other
          | informationReply =>
            rcases action with other | other <;> cases other
          | timestampReply => cases action
          | unknown => cases action
          | _ =>
            dsimp only at action
            split at action <;> cases action
        · exact none_owed silent
      | updateRoute _ _ _ => exact none_owed owes.1
      | toTransport _ y => cases y <;> exact none_owed owes.1
      | _ => exact none_owed owes.1
  · exact none_owed (answer.2 accepted).2.1

/-- What the host owes for an ICMPv6 message is an Echo Reply, whole or in fragments. -/
theorem answer6_reply {c : HostConfig} {ch : Choices} {now : Nat} {st st' : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)}
    {frag frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    {had : Bool} {slots : Nat} {room : Nat} {heldSource : List UInt8 → Bool}
    (answer : Answer6 c ch now st sent6 frag room p position act owe frag' st' had slots heldSource)
    (member : f ∈ owe) : ∃ limit out ident, Icmp6EchoReplyFor (protocolConfig6 c) (nodeAddresses c) (addr6 (source6 p))
      (addr6 (destination6 p)) (slice p position (limit6 p - position)) out ∧ Carries6Reply c limit out owe ident := by
  have some_ : owe ≠ [] := List.ne_nil_of_mem member
  by_cases wrong : ∃ e, Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p))
      (slice p position (limit6 p - position)) e
  · exact absurd (answer.2 wrong).2.1 some_
  · obtain ⟨x, refused, _, _, allowed, owes⟩ := answer.1 (not_exists.mp wrong)
    cases act with
    | reply out =>
      obtain ⟨ident, carries, _⟩ := owes.1.resolve_right fun silent => some_ silent.1
      refine ⟨_, out, ident, ?_, carries⟩
      have echoes : Icmp6MessageAction (protocolConfig6 c) ch.recognizes6 (nodeAddresses c)
          (addr6 (source6 p)) (addr6 (destination6 p)) (slice p position (limit6 p - position))
          x (.reply out) false had := by
        split_ifs at allowed
        unfold Icmp6AllowedAction at allowed
        split at allowed
        · split at allowed
          · cases allowed.2
          · exact allowed
        · exact allowed
      have action := echoes.2
      split at action
      · cases action
      · split at action
        all_goals first
          | (split at action <;> first | cases action | (split at action <;> cases action))
          | (rcases action with ⟨out', eq, echo⟩ | ⟨silent, _⟩
             · cases eq; exact echo
             · cases silent)
          | cases action
    | toUpperLayer _ y => cases y <;> exact absurd owes.1 some_
    | _ => exact absurd owes.1 some_

/-- What `rfc/ip` answers an ICMPv6 message with is IPv6, from one of the node's unicast addresses. -/
theorem answer6_held {c : HostConfig} {ch : Choices} {now : Nat} {st st' : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)}
    {frag frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    {had : Bool} {slots : Nat} (formed : WellFormed6 p) (addressed : Addressed6 cfg p)
    (same : nodeAddresses c = nodeAddresses cfg)
    {room : Nat} {heldSource : List UInt8 → Bool}
    (answer : Answer6 c ch now st sent6 frag room p position act owe frag' st' had slots heldSource) :
    ∀ f ∈ owe, Sent6 cfg f := by
  intro f member
  obtain ⟨_, out, _, echo, carries⟩ := answer6_reply answer member
  rw [same] at echo
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, encodes, send, icmp, body⟩, _, many, one⟩ := echo
  have own := encodes6_held encodes send (by
    intro zero
    by_cases several : v6IsMulticast (addr6 (destination6 p)).toNat = true ∨
        (nodeAddresses cfg).ownAnycast (addr6 (destination6 p))
    · exact absurd zero (many several).2.2.2.1
    · have dest := one several
      have width : (destination6 p).length = 16 := by
        have := formed.1
        simp [destination6, slice]; omega
      have long := Witness.encodes6_len encodes
      have eqS : source6 out = destination6 p := by
        rw [← natBytes_addr6 _ width, ← dest]
        have small : v6Src out < 2 ^ 128 := IpLayerWire.beNat_lt out 8 16
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
        exact IpLayerV6.source6_eq out long
      have eqD : destination6 p = natBytes 16 0 := by
        rw [← natBytes_addr6 _ width, ← dest, zero]
      rw [eqS]
      have here := addressed.2.1
      have single : multicast6 (destination6 p) = false := by rw [eqD]; decide
      simpa [single] using here)
  have plain := encodes6_plain encodes icmp body.2.1 nofun nofun
  rcases carries with ⟨_, g, rfl, bytes, _⟩ | ⟨i, n, parts, pkts, _, split, fragments, count, each⟩
  · rw [List.mem_singleton.mp member]
    exact .mk (bytes ▸ plain) (by rw [bytes]; exact own.2.2)
  · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
    have insideP : j < pkts.length := by omega
    have bytes := (each (pkts[j], owe[j]) (List.mem_iff_getElem.mpr
      ⟨j, by simp; omega, by simp⟩)).1
    obtain ⟨_, _, source, -⟩ :=
      fragment6_source split fragments pkts[j] (List.getElem_mem insideP)
    exact .mk (by
        rw [bytes]
        exact plain.fragment split fragments (List.getElem_mem insideP))
      (by rw [bytes]; dsimp only; rw [source]; exact own.2.2)

/-- What `rfc/ip` rejects an IPv6 packet with goes from one of the node's unicast addresses. -/
theorem reject6_sent {ch : Choices} {now : Nat} {past : List Nat} {p : List UInt8} {group : Bool}
    {e : Ipv6Error} {owe : Option StackBoundary.Frame} (answer : Reject6 cfg ch now past p group e owe) :
    ∀ f, owe = some f → Sent6 cfg f := by
  rintro f rfl
  obtain ⟨_, report, ⟨_, sent⟩, shape⟩ := answer
  cases report with
  | none => cases shape
  | some r => exact report6_sent rfl sent shape.1

/-- A packet handed back is not too long for a link. -/
theorem handBack6_no_size {why : HandBack} {cause : Icmp6Cause} (port : why = .noPort → cause = .portUnreachable)
    (transport : why = .noTransport → ∃ ptr, cause = .headerError (.nextHeaderUnrecognized ptr)) (mtu : Nat) :
    cause ≠ .tooBig mtu := by
  cases why with
  | noPort => rw [port rfl]; nofun
  | noTransport => obtain ⟨_, is⟩ := transport rfl; rw [is]; nofun

/-- What `rfc/ip` answers a packet handed back with goes from one of the node's unicast addresses. -/
theorem handBack6_sent {ch : Choices} {now : Nat} {past : List Nat} {p : List UInt8} {group : Bool}
    {why : HandBack} {owe : Option StackBoundary.Frame}
    (answer : HandBack6 cfg ch now past p group why owe) :
    ∀ f, owe = some f → Sent6 cfg f := by
  rintro f rfl
  obtain ⟨_, _, _, _, report, port, transport, sent, shape⟩ := answer
  cases report with
  | none => cases shape
  | some r => exact report6_sent rfl sent shape.1 (size := handBack6_no_size port transport)

/-- The messages owed after a route changed keep their octets, so their sources. -/
theorem forall₂_held {owed owed' : List StackBoundary.Frame} {st : HostPaths}
    (moved : Rerouted cfg st owed owed') (held : ∀ f ∈ owed, OwedSourceHeld cfg f) :
    ∀ f ∈ owed', OwedSourceHeld cfg f := by
  have same := moved.bytes
  clear moved
  induction same with
  | nil => exact held
  | @cons a b _ _ first _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih fun g inside => held g (List.mem_cons_of_mem _ inside)⟩
    have old := held a List.mem_cons_self
    unfold OwedSourceHeld at old ⊢
    rwa [first]

/-- Every event keeps the owed messages from addresses the host holds. -/
theorem step_owedSource {ch : Choices} {q q' : State} {e : Ev} (step : Step cfg ch q e q')
    (held : ∀ f ∈ q.owed, OwedSourceHeld cfg f) : ∀ f ∈ q'.owed, OwedSourceHeld cfg f := by
  have both : ∀ {owed owe : List StackBoundary.Frame}, (∀ f ∈ owed, OwedSourceHeld cfg f) →
      (∀ f ∈ owe, OwedSourceHeld cfg f) → ∀ f ∈ owed ++ owe, OwedSourceHeld cfg f := by
    intro owed owe first second f member
    exact (List.mem_append.mp member).elim (first f) (second f)
  cases e
  case icmp4 =>
    obtain ⟨_, _, _, paths, owed', answer, moved, rfl⟩ := step
    exact both (forall₂_held moved held) (answer4_held answer)
  case completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, paths, owed', answer, moved, rfl⟩ := step
    exact both (forall₂_held moved held) (answer4_held answer)
  case reject6 =>
    obtain ⟨answer, rfl⟩ := step
    refine both held (fun f member => ?_)
    have some_ := Option.mem_toList.mp member
    rcases answer with sent | silent
    · exact (reject6_sent sent f some_).held
    · rw [silent.1] at some_; cases some_
  case icmp6 =>
    obtain ⟨_, _, _, _, accepted, answer, rfl⟩ := step
    exact both held (fun f member =>
      (answer6_held (c := q.cfg6 cfg) accepted.1 accepted.2.1 rfl answer f member).held)
  case handBack4 =>
    obtain ⟨answer, rfl⟩ := step
    refine both held ?_
    rcases answer with rfl | ⟨full, out, x, cut, carries, error⟩
    · intro f member; cases member
    · exact carries4Reply_held carries (cut_source cut ▸ error.2.2.2.2.1)
  case handBack6 =>
    obtain ⟨answer, rfl⟩ := step
    refine both held (fun f member => ?_)
    have some_ := Option.mem_toList.mp member
    rcases answer with sent | silent
    · exact (handBack6_sent sent f some_).held
    · rw [silent.1] at some_; cases some_
  case expireReasm4 =>
    obtain ⟨_, _, _, _, _, answer, rfl⟩ := step
    refine both held ?_
    rcases answer with ⟨rfl, _⟩ | ⟨_, _, full, out, x, _, _, _, cut, carries, error⟩
    · intro f member; cases member
    · exact carries4Reply_held carries (cut_source cut ▸ error.2.2.2.2.1)
  case expireReasm6 =>
    obtain ⟨_, _, _, _, _, answer, rfl⟩ := step
    refine both held (fun f member => ?_)
    rw [Option.mem_toList.mp member] at answer
    obtain ⟨z, report, out, x, _, _, sent, rfl, bytes, _⟩ := answer
    exact (report6_sent rfl sent bytes).held
  case completeReasmIcmp6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, accepted, answer, rfl⟩ := step
    exact both held (fun f member =>
      (answer6_held (c := q.cfg6 cfg) accepted.1 accepted.2.1 rfl answer f member).held)
  case completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, answer, rfl⟩ := step
    refine both held (fun f member => ?_)
    have some_ := Option.mem_toList.mp member
    rcases answer with sent | silent
    · exact (reject6_sent sent f some_).held
    · rw [silent.1] at some_; cases some_
  case out =>
    obtain ⟨rest, _, front, _, _, _, _, _, after⟩ := step
    rw [front] at held
    have kept : q'.owed = rest := by
      split at after
      · rw [after]
      · obtain ⟨-, -, _, _, _, rfl⟩ := after; rfl
    rw [kept]; exact fun f member => held f (List.mem_cons_of_mem _ member)
  case outUnsent =>
    obtain ⟨rest, front, _, rfl⟩ := step
    exact fun f member => held f (front ▸ .tail _ ((List.dropWhile_sublist _).subset member))
  case outTooBig =>
    obtain ⟨rest, front, _, _, rfl⟩ := step
    exact fun f member => held f (front ▸ .tail _ ((List.dropWhile_sublist _).subset member))
  case linkUnreachable =>
    obtain ⟨-, _, -, rfl⟩ := step
    exact fun f member => held f (List.mem_filter.mp member).1
  all_goals
    simp only [Step, Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) |
      (rcases step with step | step))
    all_goals first | exact held | (rename_i branch; rw [branch.2]; exact held)

/-- The owed messages kept when the IPv6 addresses or router change go from addresses the host
holds now, once every message for a 4-octet next hop is an IPv4 one. -/
theorem revalidated_owedSource {cfg' : HostConfig} {st : HostPaths} {begun : Bool}
    {owed owed' : List StackBoundary.Frame} (same : cfg'.local4 = cfg.local4)
    (kept : Revalidated6 cfg' st begun owed owed')
    (hops : ∀ f ∈ owed, f.nextHop.length = 4 → ¬ (40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6))
    (held : ∀ f ∈ owed, OwedSourceHeld cfg f) : ∀ f ∈ owed', OwedSourceHeld cfg' f := by
  induction kept with
  | nil => intro f member; cases member
  | @keep4 g _ _ v4 _ ih =>
    intro f member
    rcases List.mem_cons.mp member with rfl | later
    · have old := held f List.mem_cons_self
      unfold OwedSourceHeld at old ⊢
      rw [ite_eq_right (hops f List.mem_cons_self v4)] at old ⊢
      rwa [same]
    · exact ih (fun g inside => hops g (List.mem_cons_of_mem _ inside))
        (fun g inside => held g (List.mem_cons_of_mem _ inside)) f later
  | keep6 _ packet source _ _ ih =>
    intro f member
    rcases List.mem_cons.mp member with rfl | later
    · unfold OwedSourceHeld
      rw [ite_eq_left packet]
      exact source
    · exact ih (fun g inside => hops g (List.mem_cons_of_mem _ inside))
        (fun g inside => held g (List.mem_cons_of_mem _ inside)) f later
  | drop6 _ _ _ ih =>
    exact ih (fun g inside => hops g (List.mem_cons_of_mem _ inside))
      (fun g inside => held g (List.mem_cons_of_mem _ inside))

end IpLayerOwedSource
