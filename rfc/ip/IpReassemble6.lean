import IpReceive6

/-!
# IPv6 reassembly (RFC 8200 4.5, 5; RFC 5722; RFC 3168 5.3)

`reasm6` delivers a reassembly of the fragments it holds whenever each is a
fragment received from octets the node accepts and a reassembly exists; it
meets `Ipv6ReassemblyContract` for every recognition profile and either
reading of duplicates (`reasm6_contract`). The reassembly is chosen from the
spec's relation: what may be delivered is fixed by the fragments (RFC 8200
4.5, `Ipv6Reassembly`).

It does real work: the ICMPv6 Echo Request `echo6`, sent in two fragments
(`frag6a`, `frag6b`, octets the receiver accepts), is delivered
(`reasm6_delivers_example`), and the original packet is a reassembly of them
(`example6_reassembles`). The reassembler that never delivers breaks the
contract (`ipv6_noDelivery_not_contract`).
-/

namespace FictionetSpec.Ip
namespace Witness

/-- A node that recognizes no option or upper-layer protocol beyond ICMPv6. -/
def cfg6 : Ipv6Config := ⟨fun _ => false, fun _ => false, fun _ => 0⟩

/-- An IPv6 header from 2001:db8::1 to 2001:db8::2 with this Payload Length
and Next Header. -/
def header6 (pl nh : Nat) : Bytes :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat pl, UInt8.ofNat nh, 64] ++ natBytes 16 doc6a.toNat ++
    natBytes 16 doc6b.toNat

/-- The ICMPv6 Echo Request `echo6` in two fragments (Identification 7): the
first 8 octets (its whole ICMPv6 header) at offset 0 with M set, the last 2 at
offset 1 with M clear. -/
def fragA : Ipv6Fragment :=
  { arrival := 0, src := doc6a, dst := doc6b, ident := 7, perFragment := header6 16 44,
    nhField := 6, nextHeader := 58, offset := 0, more := true, data := echo6.take 8 }

def fragB : Ipv6Fragment :=
  { arrival := 1, src := doc6a, dst := doc6b, ident := 7, perFragment := header6 10 44,
    nhField := 6, nextHeader := 58, offset := 1, more := false, data := echo6.drop 8 }

def frag6a : Bytes := header6 16 44 ++ [58, 0, 0, 1, 0, 0, 0, 7] ++ echo6.take 8
def frag6b : Bytes := header6 10 44 ++ [58, 0, 0, 8, 0, 0, 0, 7] ++ echo6.drop 8

theorem fragA_wire : fragA.wire = frag6a := by decide +kernel
theorem fragB_wire : fragB.wire = frag6b := by decide +kernel

/-- A packet whose walk records no soft error and ends without error breaks
no rule beyond its fixed header. -/
theorem valid6_of_walk {cfg : Ipv6Config} {b : Bytes} (len : 40 ≤ b.length)
    (ver : v6Version b = 6) (early : v6EarlyHbhError cfg b = none)
    (pl : 40 + v6PacketPayloadLength b ≤ b.length)
    (soft : (ipv6Walk cfg b).soft = [])
    (ok : (match (ipv6Walk cfg b).result with | .ok _ => true | .error _ => false) = true) :
    Ipv6Valid cfg b := by
  intro e he
  cases e with
  | truncated => rcases he with l | ⟨_, _, l⟩ <;> omega
  | badVersion => exact he.2 ver
  | _ =>
    obtain ⟨-, -, ear | ⟨-, s | ⟨es, err, -⟩⟩⟩ := (hasError_walk rfl).mp he
    · rw [early] at ear; cases ear
    · rw [soft] at s; cases s
    · rw [err] at ok; cases ok

theorem frag6a_valid : Ipv6Valid cfg6 frag6a :=
  valid6_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem frag6b_valid : Ipv6Valid cfg6 frag6b :=
  valid6_of_walk (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem fragA_of : Ipv6FragmentOf cfg6 fragA.wire fragA := by
  rw [fragA_wire]
  have valid := frag6a_valid
  obtain ⟨q, hq⟩ := (decode6_contract cfg6).accepts_valid _ valid
  have meaning := (decode6_contract cfg6).accepts_with_meaning _ q hq
  have shape : (ipv6Meaning cfg6 frag6a).map
      (fun p => (p.exts, p.tail, p.header.src, p.header.dst, p.body)) =
      some ([⟨40, .fragment 0 true 7, 58⟩], .fragmentData 48, doc6a, doc6b, echo6.take 8) := by
    decide +kernel
  rw [meaning] at shape
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at shape
  obtain ⟨exts, tail, src, dst, body⟩ := shape
  refine ⟨(decode6_accepts_iff cfg6 frag6a).mp ⟨q, hq⟩, q, ⟨40, .fragment 0 true 7, 58⟩, meaning,
    by rw [exts]; simp, rfl, tail, src.symm, dst.symm, by decide +kernel, rfl, body.symm, ?_⟩
  rw [exts]
  rfl

theorem fragB_of : Ipv6FragmentOf cfg6 fragB.wire fragB := by
  rw [fragB_wire]
  have valid := frag6b_valid
  obtain ⟨q, hq⟩ := (decode6_contract cfg6).accepts_valid _ valid
  have meaning := (decode6_contract cfg6).accepts_with_meaning _ q hq
  have shape : (ipv6Meaning cfg6 frag6b).map
      (fun p => (p.exts, p.tail, p.header.src, p.header.dst, p.body)) =
      some ([⟨40, .fragment 1 false 7, 58⟩], .fragmentData 48, doc6a, doc6b, echo6.drop 8) := by
    decide +kernel
  rw [meaning] at shape
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at shape
  obtain ⟨exts, tail, src, dst, body⟩ := shape
  refine ⟨(decode6_accepts_iff cfg6 frag6b).mp ⟨q, hq⟩, q, ⟨40, .fragment 1 false 7, 58⟩, meaning,
    by rw [exts]; simp, rfl, tail, src.symm, dst.symm, by decide +kernel, rfl, body.symm, ?_⟩
  rw [exts]
  rfl

/-- The original packet: the IPv6 header with Next Header 58 and Payload
Length 10, then `echo6`. -/
def original6 : Bytes := header6 10 58 ++ echo6

theorem example6_reassembles (dropDuplicates : Bool) :
    Ipv6Reassembly dropDuplicates [fragA, fragB] original6 := by
  refine ⟨fragA, fragB, by simp, rfl, by simp, rfl, ?_, ?_, ?_⟩
  · unfold SameIpv6Packet; decide +kernel
  · intro i j a c ne hi hj
    match i, j, hi, hj with
    | 0, 1, hi, hj =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
      subst hi hj
      unfold Ipv6Overlap Ipv6Fragment.start Ipv6Fragment.stop
      cases dropDuplicates <;> decide +kernel
    | 1, 0, hi, hj =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
      subst hi hj
      unfold Ipv6Overlap Ipv6Fragment.start Ipv6Fragment.stop
      cases dropDuplicates <;> decide +kernel
    | 0, 0, _, _ => exact absurd rfl ne
    | 1, 1, _, _ => exact absurd rfl ne
    | i + 2, _, hi, _ => simp at hi
    | _, j + 2, _, hj => simp at hj
  · unfold Ipv6Fragment.start Ipv6Fragment.stop EcnReassembly; decide +kernel

open Classical in
/-- Deliver a reassembly of what is held when the fragments were received
from accepted octets and one exists. -/
noncomputable def reasm6 (cfg : Ipv6Config) (dropDuplicates : Bool) (fs : List Ipv6Fragment) :
    Option Bytes :=
  if h : (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) ∧ ∃ r, Ipv6Reassembly dropDuplicates fs r
  then some (Classical.choose h.2) else none

theorem reasm6_contract (cfg : Ipv6Config) (dropDuplicates : Bool) :
    Ipv6ReassemblyContract cfg dropDuplicates (reasm6 cfg dropDuplicates) where
  sound := by
    intro fs r h
    unfold reasm6 at h
    split at h
    · rename_i g
      cases h
      exact ⟨g.1, Classical.choose_spec g.2⟩
    · cases h
  delivers_1500 := by
    intro fs r ofWire _ _ reassembly _
    unfold reasm6
    split
    · exact ⟨_, rfl⟩
    · rename_i no
      exact absurd ⟨ofWire, r, reassembly⟩ no

theorem example6_premises :
    (∀ f ∈ [fragA, fragB], Ipv6FragmentOf cfg6 f.wire f) ∧
    (∀ f ∈ [fragA, fragB], ¬ Ipv6HasError cfg6 f.wire .firstFragmentIncomplete) ∧
    ¬ ((∃ f ∈ [fragA, fragB], v6TrafficClass f.perFragment % 4 = 0) ∧
       (∃ f ∈ [fragA, fragB], v6TrafficClass f.perFragment % 4 = 3)) ∧
    original6.length ≤ ipv6MinReassembly := by
  refine ⟨?_, ?_, ?_, by decide +kernel⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact fragA_of
    · exact fragB_of
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · rw [fragA_wire]; exact frag6a_valid _
    · rw [fragB_wire]; exact frag6b_valid _
  · decide +kernel

/-- The reassembler delivers the two fragments. -/
theorem reasm6_delivers_example (dropDuplicates : Bool) :
    ∃ r, reasm6 cfg6 dropDuplicates [fragA, fragB] = some r := by
  obtain ⟨ofWire, complete, ecn, size⟩ := example6_premises
  exact (reasm6_contract cfg6 dropDuplicates).delivers_1500 _ original6 ofWire complete ecn
    (example6_reassembles dropDuplicates) size

/-- The reassembler that never delivers breaks the contract. -/
theorem ipv6_noDelivery_not_contract (dropDuplicates : Bool) :
    ¬ Ipv6ReassemblyContract cfg6 dropDuplicates (fun _ => none) := by
  intro c
  obtain ⟨ofWire, complete, ecn, size⟩ := example6_premises
  obtain ⟨r, hr⟩ := c.delivers_1500 _ original6 ofWire complete ecn
    (example6_reassembles dropDuplicates) size
  cases hr

/-! ## RFC 5722 §4 / RFC 8200 §4.5 `Ipv6ReassemblyReport` positive and negative witnesses -/

/-- Positive witness (RFC 5722 §4): abandoning reassembly on overlapping IPv6
fragments with no ICMPv6 error (`none`) satisfies `Ipv6ReassemblyReport`. -/
theorem ipv6_reasm_report_overlap_none_pos :
    Ipv6ReassemblyReport [fragA, fragB] .overlap none := trivial

/-- Negative witness (RFC 5722 §4): sending an ICMPv6 error quoting even the
offset-zero fragment on an overlap is forbidden by `Ipv6ReassemblyReport`. -/
theorem ipv6_reasm_report_overlap_some_neg :
    ¬ Ipv6ReassemblyReport [fragA, fragB] .overlap (some fragA) := id

/-- Positive witness (RFC 8200 §4.5): sending ICMPv6 Time Exceeded quoting the
received offset-zero fragment `fragA` on a reassembly timeout is allowed. -/
theorem ipv6_reasm_report_timeout_first_pos :
    Ipv6ReassemblyReport [fragA, fragB] .timeout (some fragA) :=
  ⟨List.mem_cons_self, rfl⟩

/-- Negative witness (RFC 8200 §4.5): sending ICMPv6 Time Exceeded quoting a
non-initial fragment (`fragB`, offset 1) on timeout is forbidden. -/
theorem ipv6_reasm_report_timeout_nonfirst_neg :
    ¬ Ipv6ReassemblyReport [fragA, fragB] .timeout (some fragB) := by
  intro ⟨_, hoff⟩
  cases hoff

end Witness
end FictionetSpec.Ip
