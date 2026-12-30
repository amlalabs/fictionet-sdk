import Ip.Facts.ProtoSpec
import Ip.Spec.HostRules

section

namespace FictionetSpec.Ip.Host
open FictionetSpec.Ip (byteAt be16 be32 slice natBytes overwrite ChecksumVerifies toWire v4Ihl v4TotalLength v4Identification v4DF v4MF v4FragmentOffset v4Ttl v4Protocol v6PayloadLength Icmp4Message Icmp6Message withChecksum)
/-- Passing the octet check is exactly successful shared framing and
interpretation; the host rules add no second route-entry or pointer policy. -/
theorem optionFault_none_iff (fuel position : Nat) (area : List UInt8)
    (timestampImplemented : Bool := true) :
    optionFault fuel area position timestampImplemented = none ↔
      (FictionetSpec.Ip.frameIpv4Options position area).error = none ∧
      ∃ opts, FictionetSpec.Ip.interpretAll
        (FictionetSpec.Ip.frameIpv4Options position area).items false timestampImplemented = .ok opts := by
  unfold optionFault
  cases hf : (FictionetSpec.Ip.frameIpv4Options position area).error with
  | some e => simp [hf]
  | none =>
    cases hi : FictionetSpec.Ip.interpretAll
        (FictionetSpec.Ip.frameIpv4Options position area).items false timestampImplemented <;> simp [hf, hi]

theorem reassemblyEcn_available (fragments : List Fragment)
    (valid : ∀ f ∈ fragments, f.ecn < 4)
    (compatible : ¬ (0 ∈ fragments.map Fragment.ecn ∧ 3 ∈ fragments.map Fragment.ecn)) :
    ∃ code, ReassemblyEcn fragments code := by
  classical
  by_cases ce : 3 ∈ fragments.map Fragment.ecn
  · refine ⟨3, by decide, fun _ => ⟨fun zero => compatible ⟨zero, ce⟩, rfl⟩, ?_⟩
    intro code _ same
    exact same 3 ce
  · cases fragments with
    | nil => exact ⟨0, by simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly]⟩
    | cons f fs =>
      refine ⟨f.ecn, valid f (by simp), fun h => False.elim (ce h), ?_⟩
      intro code _ same
      exact same f.ecn (by simp)

theorem Reassembly.finish_le_reach (r : Reassembly) {g : Fragment} (held : g ∈ r.fragments) :
    g.finish ≤ r.reach := by
  have general : ∀ fragments : List Fragment, g ∈ fragments →
      g.finish ≤ (fragments.map Fragment.finish).foldr max 0 := by
    intro fragments
    induction fragments with
    | nil => intro held; cases held
    | cons a rest ih =>
        intro held
        rcases List.mem_cons.mp held with same | later
        · subst same; exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)
  exact general r.fragments held

/-- A complete reassembly that is not `TooLong` has a Payload Length within
65,535: its end is the end of a fragment held. -/
theorem Finished.payload_fits {r : Reassembly} {n : Nat} {z : Zero} (done : Finished r n z)
    (short : ¬ r.TooLong) : z.header.length - 40 + n ≤ 65535 := by
  obtain ⟨last, complete, zero⟩ := done
  have bound : z.header.length - 40 + r.reach ≤ 65535 :=
    Nat.le_of_not_lt fun long => short ⟨z, zero, long⟩
  obtain ⟨m, same, covered⟩ := complete
  have eq : m = n := Option.some.inj (same.symm.trans last)
  subst eq
  cases m with
  | zero => omega
  | succ k =>
      obtain ⟨g, held, -, past⟩ := covered k (Nat.lt_succ_self k)
      have := r.finish_le_reach held
      omega

namespace Control
export StackBoundary.Control (mk)
end Control
namespace Delivery
export StackBoundary.IpDelivery (mk)
end Delivery
namespace Send
export StackBoundary.IpSend (mk)
end Send
/-- The message of a `problem6` report: the Pointer field is the walk's
pointer in 32 bits (RFC 4443 3.4), whether or not the report reduced it. -/
theorem errorMessage_problem6 (p : List UInt8) (limit code pointer : Nat)
    (quote : List UInt8) :
    errorMessage (problem6 p limit code pointer) quote =
      .v6 (.parameterProblem (BitVec.ofNat 8 code) (BitVec.ofNat 32 pointer) quote) := by
  have h : BitVec.ofNat 32 (pointer % 2 ^ 32) = BitVec.ofNat 32 pointer :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [← h]
  rfl

theorem natBytes_addr6 (a : List UInt8) (h : a.length = 16) : natBytes 16 (addr6 a).toNat = a := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    have b0 := a0.toNat_lt; have b1 := a1.toNat_lt; have b2 := a2.toNat_lt
    have b3 := a3.toNat_lt; have b4 := a4.toNat_lt; have b5 := a5.toNat_lt
    have b6 := a6.toNat_lt; have b7 := a7.toNat_lt; have b8 := a8.toNat_lt
    have b9 := a9.toNat_lt; have b10 := a10.toNat_lt; have b11 := a11.toNat_lt
    have b12 := a12.toNat_lt; have b13 := a13.toNat_lt; have b14 := a14.toNat_lt
    have b15 := a15.toNat_lt
    simp only [addr6, FictionetSpec.Ip.beNat, natBytes, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, byteAt, BitVec.toNat_ofNat] at *
    simp only [Nat.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Nat.reducePow, Nat.reduceSub, Nat.zero_mul, Nat.zero_add,
      Option.getD_some, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)

open FictionetSpec.Ip (Ipv4HasError Ipv4MustReject ipv4Meaning Ipv4Error v4HeaderLen) in
/-- The octet silent-discard check (`WellFormed4`) is exactly the protocol's five
header-level receive rules (RFC 791 3.1; RFC 1122 3.2.1.1, 3.2.1.2). -/
theorem wellFormed4_iff (p : List UInt8) :
    WellFormed4 p ↔ ¬ Ipv4HasError p .truncated ∧ ¬ Ipv4HasError p .badVersion ∧
      ¬ Ipv4HasError p .badIhl ∧ ¬ Ipv4HasError p .badChecksum ∧
      ¬ Ipv4HasError p .badTotalLength := by
  simp only [WellFormed4, Ipv4HasError, FictionetSpec.Ip.V4HeaderTrusted, header4, v4HeaderLen,
    FictionetSpec.Ip.v4Version]
  constructor
  · rintro ⟨len, ver, ihl, tl, tlLen, sum⟩
    exact ⟨by omega, by omega, by omega, fun h => h.2.2.2 sum, fun h => by omega⟩
  · intro ⟨tr, ver, ihl, bad, total⟩
    have len : 20 ≤ p.length := by omega
    have v : byteAt p 0 / 16 = 4 := by omega
    have i : 5 ≤ FictionetSpec.Ip.v4Ihl p := by omega
    have hl : FictionetSpec.Ip.v4Ihl p * 4 ≤ p.length := by omega
    have sum : ChecksumVerifies (p.take (FictionetSpec.Ip.v4Ihl p * 4)) :=
      Classical.byContradiction fun no => bad ⟨len, i, hl, no⟩
    exact ⟨len, v, i, Nat.not_lt.mp fun lt => total ⟨⟨len, v, i, hl, sum⟩, lt⟩, by omega, sum⟩

/-! ### Host contracts of the protocol spec

The protocol spec states what a host does with a decoded datagram
(`FictionetSpec.Ip.Ipv4DestinedForHost`, `Ipv4SourceInvalid`,
`Ipv6DestinedForNode`, `Ipv6SourceInvalid`; RFC 1122 3.2.1.3 and RFC 4291
2.5.2, 2.5.3, 2.7, 2.8). This file states the host rules on octets. The
theorems below join the two: what the octet rules accept as addressed to the
host, the protocol spec's host contract accepts.
-/

theorem natBytes_addr4 (a : List UInt8) (h : a.length = 4) : natBytes 4 (addr4 a).toNat = a := by
  match a, h with
  | [a0, a1, a2, a3], _ =>
    have b0 := a0.toNat_lt; have b1 := a1.toNat_lt; have b2 := a2.toNat_lt
    have b3 := a3.toNat_lt
    simp only [addr4, FictionetSpec.Ip.beNat, natBytes, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, byteAt, BitVec.toNat_ofNat] at *
    simp only [Nat.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Nat.reducePow, Nat.reduceSub, Nat.zero_mul, Nat.zero_add, Option.getD_some,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)

/-- The first octet is the high-order octet of the address. -/
theorem addr4_head (a : List UInt8) (h : a.length = 4) :
    (addr4 a).toNat / 2 ^ 24 = byteAt a 0 := by
  match a, h with
  | [a0, a1, a2, a3], _ =>
    have b0 := a0.toNat_lt; have b1 := a1.toNat_lt; have b2 := a2.toNat_lt
    have b3 := a3.toNat_lt
    simp only [addr4, FictionetSpec.Ip.beNat, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, byteAt,
      BitVec.toNat_ofNat] at *
    simp only [Nat.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Nat.reducePow, Nat.zero_mul, Nat.zero_add, Option.getD_some]
    omega

/-- The first two octets are the two high-order octets of the address. -/
theorem addr6_head (a : List UInt8) (h : a.length = 16) :
    (addr6 a).toNat / 2 ^ 120 = byteAt a 0 ∧ (addr6 a).toNat / 2 ^ 112 % 256 = byteAt a 1 := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    have b0 := a0.toNat_lt; have b1 := a1.toNat_lt; have b2 := a2.toNat_lt
    have b3 := a3.toNat_lt; have b4 := a4.toNat_lt; have b5 := a5.toNat_lt
    have b6 := a6.toNat_lt; have b7 := a7.toNat_lt; have b8 := a8.toNat_lt
    have b9 := a9.toNat_lt; have b10 := a10.toNat_lt; have b11 := a11.toNat_lt
    have b12 := a12.toNat_lt; have b13 := a13.toNat_lt; have b14 := a14.toNat_lt
    have b15 := a15.toNat_lt
    simp only [addr6, FictionetSpec.Ip.beNat, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, byteAt,
      BitVec.toNat_ofNat] at *
    simp only [Nat.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Nat.reducePow, Nat.zero_mul, Nat.zero_add, Option.getD_some]
    omega

section HostAcceptance
open FictionetSpec.Ip (Ipv4DestinedForHost Ipv4SourceInvalid Ipv4HostAccepts Ipv4HostDelivery Ipv4IncompleteSourceRoute ipv4Meaning v4IsLimitedBroadcast v4IsZeroBroadcast v4IsMulticast v4IsLoopback v4IsClassE Ipv6DestinedForNode Ipv6SourceInvalid Ipv6HostDelivery)

theorem own4_iff (cfg : HostConfig) (a : List UInt8) (h : a.length = 4) :
    (hostAddresses cfg).ownAddress (addr4 a) ↔ cfg.local4 a = true := by
  show cfg.local4 (natBytes 4 (addr4 a).toNat) = true ↔ _
  rw [natBytes_addr4 a h]

theorem directed4_iff (cfg : HostConfig) (a : List UInt8) (h : a.length = 4) :
    (hostAddresses cfg).directedBroadcast (addr4 a) ↔ cfg.broadcast4 a = true := by
  show cfg.broadcast4 (natBytes 4 (addr4 a).toNat) = true ↔ _
  rw [natBytes_addr4 a h]

theorem member4_iff (cfg : HostConfig) (a : List UInt8) (h : a.length = 4) :
    (hostAddresses cfg).memberOf (addr4 a) ↔ cfg.groups4 a = true := by
  show cfg.groups4 (natBytes 4 (addr4 a).toNat) = true ↔ _
  rw [natBytes_addr4 a h]

theorem linkLocalBroadcast4_iff (a : List UInt8) (h : a.length = 4) :
    addr4 a = 0xA9FEFFFF#32 ↔ linkLocalBroadcast4 a = true := by
  constructor
  · intro same
    have bytes : a = [169, 254, 255, 255] := by rw [← natBytes_addr4 a h, same]; decide
    subst bytes; decide
  · intro same
    have bytes : a = [169, 254, 255, 255] := by simpa [linkLocalBroadcast4] using same
    subst bytes; decide

theorem limited4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsLimitedBroadcast (addr4 a) ↔ limited4 a = true := by
  simp only [v4IsLimitedBroadcast]
  constructor
  · intro all
    have bytes : a = [255, 255, 255, 255] := by rw [← natBytes_addr4 a h, all]; decide
    subst bytes; decide
  · intro all
    have bytes : a = [255, 255, 255, 255] := by simpa [limited4] using all
    subst bytes; decide

theorem zero4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsZeroBroadcast (addr4 a) ↔ zero4 a = true := by
  simp only [v4IsZeroBroadcast]
  constructor
  · intro all
    have bytes : a = [0, 0, 0, 0] := by rw [← natBytes_addr4 a h, all]; decide
    subst bytes; decide
  · intro all
    have bytes : a = [0, 0, 0, 0] := by simpa [zero4] using all
    subst bytes; decide

theorem multicast4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsMulticast (addr4 a) ↔ multicast4 a = true := by
  have head := addr4_head a h
  simp only [v4IsMulticast, multicast4, beq_iff_eq]
  omega

theorem loopback4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsLoopback (addr4 a) ↔ loopback4 a = true := by
  have head := addr4_head a h
  simp only [v4IsLoopback, loopback4, beq_iff_eq]
  omega

theorem classE4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsClassE (addr4 a) ↔ (classE4 a = true ∧ limited4 a = false) := by
  have head := addr4_head a h
  simp only [v4IsClassE, limited4_iff a h, classE4, beq_iff_eq, Bool.not_eq_true]
  constructor <;> rintro ⟨high, other⟩ <;> exact ⟨by omega, other⟩

/-- RFC 1122 3.2.1.3 and 3.3.6: `Addressed4` takes a datagram as addressed to
this host exactly when the protocol spec's host contract says it is destined
for the host, its source is valid, and it did not arrive as a link-layer
broadcast for a destination that is neither broadcast nor multicast. -/
theorem addressed4_iff (cfg : HostConfig) (p : List UInt8) (b : LinkCast) (long : 20 ≤ p.length) :
    Addressed4 cfg p b ↔
      Ipv4DestinedForHost (hostAddresses cfg) true (addr4 (destination4 p)) ∧
      ¬ Ipv4SourceInvalid (hostAddresses cfg) true (addr4 (source4 p)) ∧
      (b = .broadcast →
        v4IsLimitedBroadcast (addr4 (destination4 p)) ∨
        v4IsZeroBroadcast (addr4 (destination4 p)) ∨
        (hostAddresses cfg).directedBroadcast (addr4 (destination4 p)) ∨
        v4IsMulticast (addr4 (destination4 p))) := by
  have dl : (destination4 p).length = 4 := by
    simp only [destination4, slice, List.length_take, List.length_drop]; omega
  have sl : (source4 p).length = 4 := by
    simp only [source4, slice, List.length_take, List.length_drop]; omega
  unfold Addressed4
  generalize destination4 p = d at *
  generalize source4 p = src at *
  simp only [destined4, broadcastTo4, validSource4InProfile, validSource4, Ipv4DestinedForHost,
    Ipv4SourceInvalid, own4_iff cfg d dl, directed4_iff cfg d dl, member4_iff cfg d dl,
    limited4_iff d dl, zero4_iff d dl, multicast4_iff d dl, loopback4_iff d dl,
    directed4_iff cfg src sl, limited4_iff src sl, linkLocalBroadcast4_iff src sl, multicast4_iff src sl, loopback4_iff src sl,
    own4_iff cfg src sl, show (hostAddresses cfg).rejectOwnSource = cfg.rejectOwnSource4 from rfl, true_and]
  refine and_congr ?_ (and_congr ?_ ?_)
  · cases cfg.local4 d <;> cases limited4 d <;> cases zero4 d <;> cases cfg.broadcast4 d <;>
      cases multicast4 d <;> cases cfg.groups4 d <;> cases loopback4 d <;> simp
  · cases limited4 src <;> cases linkLocalBroadcast4 src <;> cases cfg.broadcast4 src <;> cases multicast4 src <;>
      cases loopback4 src <;> cases cfg.rejectOwnSource4 <;> cases cfg.local4 src <;> simp
  · cases b <;> cases limited4 d <;> cases zero4 d <;> cases cfg.broadcast4 d <;>
      cases multicast4 d <;> simp

theorem beNat_slice4 (p : List UInt8) (off : Nat) :
    FictionetSpec.Ip.beNat (slice p off 4) 0 4 = be32 p off := by
  simp [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, List.range_succ, byteAt, slice,
    List.getElem?_take, List.getElem?_drop]

theorem options_area (p : List UInt8) :
    (header4 p).drop 20 = slice p 20 (FictionetSpec.Ip.v4HeaderLen p - 20) := by
  simp [header4, slice, FictionetSpec.Ip.v4HeaderLen, List.drop_take]

/-- A datagram that passes the octet header and option checks has the
protocol spec's meaning, with these addresses and options. -/
theorem meaning4 (p : List UInt8) (ok : WellFormed4 p) (sound : optionsFault4 p = none) :
    ∃ d opts, ipv4Meaning p = some d ∧
      FictionetSpec.Ip.interpretAll
        (FictionetSpec.Ip.frameIpv4Options 20 ((header4 p).drop 20)).items = .ok opts ∧
      d.header.options = opts.map Prod.snd ∧
      d.header.dst = addr4 (destination4 p) ∧ d.header.src = addr4 (source4 p) := by
  obtain ⟨framed, opts, interpreted⟩ := (optionFault_none_iff _ 20 _).mp sound
  obtain ⟨len, _, ihl, total, fits, _⟩ := ok
  have known := interpreted
  rw [options_area] at framed interpreted
  have meaning : ∃ d, ipv4Meaning p = some d ∧ d.header.options = opts.map Prod.snd ∧
      d.header.dst = BitVec.ofNat 32 (FictionetSpec.Ip.v4Dst p) ∧
      d.header.src = BitVec.ofNat 32 (FictionetSpec.Ip.v4Src p) := by
    have cond : p.length ≥ 20 ∧ v4Ihl p ≥ 5 ∧
        FictionetSpec.Ip.v4HeaderLen p ≤ v4TotalLength p ∧ v4TotalLength p ≤ p.length ∧
        (FictionetSpec.Ip.frameIpv4Options 20
          (slice p 20 (FictionetSpec.Ip.v4HeaderLen p - 20))).error = none :=
      ⟨len, ihl, total, fits, framed⟩
    unfold ipv4Meaning
    simp only [cond, and_self, ite_true, interpreted]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨d, meaning, options, dst, src⟩ := meaning
  refine ⟨d, opts, meaning, known, options, ?_, ?_⟩
  · rw [dst]; simp only [addr4, destination4, beNat_slice4, FictionetSpec.Ip.v4Dst]
  · rw [src]; simp only [addr4, source4, beNat_slice4, FictionetSpec.Ip.v4Src]

/-- The octet incomplete-source-route test (`routeOpen4`) is the protocol spec's. -/
theorem routeOpen4_iff (p : List UInt8) (ok : WellFormed4 p) (sound : optionsFault4 p = none)
    (d : FictionetSpec.Ip.Ipv4Datagram) (meaning : ipv4Meaning p = some d) :
    routeOpen4 p = true ↔ Ipv4IncompleteSourceRoute d := by
  obtain ⟨d', opts, meaning', interpreted, options, _, _⟩ := meaning4 p ok sound
  have same : d' = d := Option.some.inj (meaning'.symm.trans meaning)
  subst same
  simp only [routeOpen4, interpreted, Ipv4IncompleteSourceRoute, options, List.any_eq_true,
    List.mem_map]
  constructor
  · rintro ⟨o, member, open'⟩
    exact ⟨o.2, ⟨o, member, rfl⟩, open'⟩
  · rintro ⟨_, ⟨o, member, rfl⟩, open'⟩
    exact ⟨o, member, open'⟩

/-- RFC 1122 3.2.1.3, 3.2.1.8(c) and 3.3.6: every datagram that meets the octet
rules for local delivery (well formed, addressed to the host, no incomplete
source route) is one the protocol spec's `Ipv4HostDelivery` allows
delivering. -/
theorem hostDelivery4_accept (cfg : HostConfig) (p : List UInt8) (b : LinkCast)
    (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p) :
    ∃ d, ipv4Meaning p = some d ∧
      Ipv4HostDelivery (hostAddresses cfg) true (b == .broadcast) d true := by
  obtain ⟨d, opts, meaning, _, _, dst, src⟩ := meaning4 p ok clean.1
  obtain ⟨destined, valid, _⟩ := (addressed4_iff cfg p b ok.1).mp addressed
  refine ⟨d, meaning, ?_⟩
  simp only [Ipv4HostDelivery, ite_true, Ipv4HostAccepts, dst, src]
  refine ⟨destined, valid, fun open' => ?_⟩
  have := (routeOpen4_iff p ok clean.1 d meaning).mpr open'
  rw [clean.2] at this; cases this

/-- No datagram from the broadcast address of the Link-Local prefix is taken, and no ICMP error goes to it (RFC 1122 3.2.1.3, 3.2.2),
on whatever networks the host is. -/
theorem link_local_broadcast_source_refused (cfg : HostConfig) (p : List UInt8) (link : LinkCast)
    (from_ : source4 p = [169, 254, 255, 255]) : ¬ Addressed4 cfg p link ∧ mayReport4 cfg p link = false := by
  constructor
  · rintro ⟨-, valid, -⟩
    rw [from_] at valid
    simp [validSource4InProfile, validSource4, linkLocalBroadcast4] at valid
  · simp [mayReport4, singleHost4, linkLocalBroadcast4, from_]

/-- The other direction: every well-formed datagram the octet rules discard
for its addresses (not `Addressed4`) or for an incomplete source route
(`routeOpen4`) is one the protocol spec's `Ipv4HostDelivery` allows
discarding. With `hostDelivery4_accept`, the octet rules deliver exactly what
the protocol contract accepts, less the link-layer broadcasts RFC 1122 3.3.6
says a host SHOULD discard. -/
theorem hostDelivery4_discard (cfg : HostConfig) (p : List UInt8) (b : LinkCast)
    (ok : WellFormed4 p) (sound : optionsFault4 p = none)
    (bad : ¬ Addressed4 cfg p b ∨ routeOpen4 p = true) :
    ∃ d, ipv4Meaning p = some d ∧
      Ipv4HostDelivery (hostAddresses cfg) true (b == .broadcast) d false := by
  obtain ⟨d, opts, meaning, _, _, dst, src⟩ := meaning4 p ok sound
  refine ⟨d, meaning, ?_⟩
  simp only [Ipv4HostDelivery, Bool.false_eq_true, ite_false, Ipv4HostAccepts, dst, src]
  classical
  rcases bad with unaddressed | open'
  · rw [addressed4_iff cfg p b ok.1] at unaddressed
    by_cases accepted : Ipv4DestinedForHost (hostAddresses cfg) true (addr4 (destination4 p)) ∧
        ¬ Ipv4SourceInvalid (hostAddresses cfg) true (addr4 (source4 p))
    · right
      have link : ¬ (b = .broadcast → _) := fun h => unaddressed ⟨accepted.1, accepted.2, h⟩
      cases b with
      | unicast => exact absurd (fun h => by cases h) link
      | multicast => exact absurd (fun h => by cases h) link
      | broadcast => exact ⟨rfl, fun group => link fun _ => group⟩
    · left
      exact fun h => accepted ⟨h.1, h.2.1⟩
  · left
    exact fun h => h.2.2 ((routeOpen4_iff p ok sound d meaning).mp open')

theorem solicited_bytes (n : Nat) :
    natBytes 16 (FictionetSpec.Ip.v6SolicitedNode n) =
      [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ (natBytes 16 n).drop 13 := by
  simp only [FictionetSpec.Ip.v6SolicitedNode, natBytes, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.drop_succ_cons,
    List.drop_zero, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat', UInt8.toNat_ofNat]; omega)

/-- RFC 4291 2.5.2, 2.5.3, 2.7 and 2.8: `Addressed6` takes a packet as addressed
to this node exactly when the protocol spec's contract says it is for this
node (one of its unicast addresses or joined groups, with All-Nodes and its
Solicited-Node groups always among them; never unspecified, loopback from the
network or a scope-zero group) and its source breaks no sender rule. -/
theorem addressed6_iff (cfg : HostConfig) (valid : cfg.Valid) (p : List UInt8)
    (long : 40 ≤ p.length) :
    Addressed6 cfg p ↔
      Ipv6DestinedForNode (nodeAddresses cfg) true (addr6 (destination6 p)) ∧
      ¬ Ipv6SourceInvalid true (addr6 (source6 p)) := by
  have dl : (destination6 p).length = 16 := by
    simp only [destination6, slice, List.length_take, List.length_drop]; omega
  have sl : (source6 p).length = 16 := by
    simp only [source6, slice, List.length_take, List.length_drop]; omega
  unfold Addressed6
  generalize destination6 p = d at *
  generalize source6 p = src at *
  have dround := natBytes_addr6 d dl
  have sround := natBytes_addr6 src sl
  obtain ⟨dhead, dsecond⟩ := addr6_head d dl
  obtain ⟨shead, _⟩ := addr6_head src sl
  have own : (nodeAddresses cfg).ownUnicast (addr6 d) ↔ cfg.own6 d = true := by
    show cfg.own6 (natBytes 16 (addr6 d).toNat) = true ↔ _
    rw [dround]
  have member : (nodeAddresses cfg).memberOf (addr6 d) ↔ cfg.groups6 d = true := by
    show cfg.groups6 (natBytes 16 (addr6 d).toNat) = true ↔ _
    rw [dround]
  have loopD : (addr6 d).toNat = 1 ↔ loopback6 d = true := by
    constructor
    · intro one
      have bytes : d = List.replicate 15 0 ++ [1] := by rw [← dround, one]; decide
      subst bytes; decide
    · intro loop
      have bytes : d = List.replicate 15 0 ++ [1] := by simpa [loopback6] using loop
      subst bytes; decide
  have loopS : (addr6 src).toNat = 1 ↔ loopback6 src = true := by
    constructor
    · intro one
      have bytes : src = List.replicate 15 0 ++ [1] := by rw [← sround, one]; decide
      subst bytes; decide
    · intro loop
      have bytes : src = List.replicate 15 0 ++ [1] := by simpa [loopback6] using loop
      subst bytes; decide
  have groupD : (addr6 d).toNat / 2 ^ 120 = 255 ↔ multicast6 d = true := by
    simp only [multicast6, beq_iff_eq]; omega
  have groupS : (addr6 src).toNat / 2 ^ 120 = 255 ↔ multicast6 src = true := by
    simp only [multicast6, beq_iff_eq]; omega
  have scope : (multicast6 d = true ∧ (addr6 d).toNat / 2 ^ 112 % 16 = 0) ↔
      scopeZero6 d = true := by
    simp only [scopeZero6, multicast6, Bool.and_eq_true, beq_iff_eq]; omega
  have near : (multicast6 d = true ∧ (addr6 d).toNat / 2 ^ 112 % 16 = 1) ↔
      interfaceLocal6 d = true := by
    simp only [interfaceLocal6, multicast6, Bool.and_eq_true, beq_iff_eq]; omega
  have loops : (nodeAddresses cfg).loopback ↔ cfg.loopback = true := Iff.rfl
  unfold Ipv6DestinedForNode Ipv6SourceInvalid
  simp only [FictionetSpec.Ip.v6Unspecified, FictionetSpec.Ip.v6Loopback,
    FictionetSpec.Ip.v6IsMulticast, FictionetSpec.Ip.v6MulticastScope, decide_eq_true_eq,
    true_and, own, member, loopD, loopS, groupD, groupS, scope, near, loops, Bool.or_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro ⟨notLoop, mine, srcGroup, srcLoop, notReserved, inside⟩
    refine ⟨⟨?_, by simp [notLoop], by simp [notReserved], fun h => h.1 (inside h.2), ?_⟩, by simp [srcGroup, srcLoop]⟩
    · intro zero
      have bytes : d = List.replicate 16 0 := by rw [← dround, zero]; decide
      rcases mine with mine | ⟨group, _⟩
      · have nonzero := (valid.own6 d mine).2.2
        rw [bytes] at nonzero; exact absurd nonzero (by decide)
      · rw [bytes] at group; exact absurd group (by decide)
    · rcases mine with mine | ⟨group, joined⟩
      · exact Or.inl mine
      · exact Or.inr (Or.inr ⟨group, Or.inl joined⟩)
  · rintro ⟨⟨_, notLoop, notReserved, inside, mine⟩, source⟩
    refine ⟨by simpa using notLoop, ?_, by simpa using fun h => source (Or.inl h),
      by simpa using fun h => source (Or.inr h), by simpa using notReserved,
      fun h => Classical.byContradiction fun away => inside ⟨away, h⟩⟩
    rcases mine with mine | loop | ⟨group, joined | nodes | ⟨u, uOwn, solicited⟩⟩
    · exact Or.inl mine
    · exact absurd loop notLoop
    · exact Or.inr ⟨group, joined⟩
    · refine Or.inr ⟨group, ?_⟩
      rcases nodes with one | two
      · have bytes : d = [255, 1] ++ List.replicate 13 0 ++ [1] := by
          rw [← dround, one]; decide
        rw [bytes]; exact valid.allNodes6.1
      · have bytes : d = [255, 2] ++ List.replicate 13 0 ++ [1] := by
          rw [← dround, two]; decide
        rw [bytes]; exact valid.allNodes6.2
    · refine Or.inr ⟨group, ?_⟩
      have uOwn' : cfg.own6 (natBytes 16 u.toNat) = true := uOwn
      have bytes : d = [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++
          (natBytes 16 u.toNat).drop 13 := by
        rw [← dround, solicited, solicited_bytes]
      rw [bytes]
      exact valid.solicitedNodes6 _ uOwn' (valid.own6 _ uOwn').1

/-- RFC 8200 4 with RFC 4291: the octet rules process a packet exactly when the
protocol spec's `Ipv6HostDelivery` allows processing it, and drops it exactly
when that contract allows dropping it. -/
theorem hostDelivery6 (cfg : HostConfig) (valid : cfg.Valid) (p : List UInt8) (long : 40 ≤ p.length)
    (h : FictionetSpec.Ip.Ipv6Header) (dst : h.dst = addr6 (destination6 p))
    (src : h.src = addr6 (source6 p)) :
    (Addressed6 cfg p → Ipv6HostDelivery (nodeAddresses cfg) true h true) ∧
    (¬ Addressed6 cfg p → Ipv6HostDelivery (nodeAddresses cfg) true h false) := by
  rw [addressed6_iff cfg valid p long]
  simp only [Ipv6HostDelivery, ite_true, Bool.false_eq_true, ite_false, dst, src]
  classical
  refine ⟨fun h => h.1, fun h => ?_⟩
  by_cases destined : Ipv6DestinedForNode (nodeAddresses cfg) true (addr6 (destination6 p))
  · exact Or.inr (Classical.byContradiction fun valid => h ⟨destined, valid⟩)
  · exact Or.inl destined

end HostAcceptance
end FictionetSpec.Ip.Host

end
