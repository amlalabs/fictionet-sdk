import IpLayer.Lemmas.Reconfig.Ipv4

/-! # What IP's state keeps when its IPv4 default gateway changes

`Ip::set_gateway4` changes only `gateway4` of IP's configuration. The host `rfc/ip` reads from it
then has the same addresses, so whether a path is direct (`direct4_gateway4`) and the reassembly
table's invariant (`reasmInv_gateway4`) carry over; an owed IPv6 frame keeps its first hop
(`owedFrameOk_gateway4_v6`), and an owed IPv4 frame is ready again once it goes to the first hop
its path has under the new gateway (`owedFrameOk_gateway4_v4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSetters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Whether a path is direct does not depend on the IPv4 default gateway. -/
theorem direct4_gateway4 (c : Config) (g : U32) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (src dst : List UInt8) :
    direct4 (hostOf { c with gateway4 := g } e4 e6 g4 g6) src dst =
      direct4 (hostOf c e4 e6 g4 g6) src dst := by
  unfold direct4 connected4 sameNet4 broadcastTo4
  simp only [hostOf_local4, hostOf_broadcast4, hostOf_masks4]

/-- A reassembly matched to its slot stays matched: `SlotMatches` reads the host only through
`destined4`. -/
theorem slotMatches_gateway4 (c : Config) (g : U32) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    {k : Key} {q : Reassembly} (h : SlotMatches (hostOf c e4 e6 g4 g6) dataMax bs i sl k q) :
    SlotMatches (hostOf { c with gateway4 := g } e4 e6 g4 g6) dataMax bs i sl k q := by
  have hd : destined4 (hostOf { c with gateway4 := g } e4 e6 g4 g6) =
      destined4 (hostOf c e4 e6 g4 g6) := rfl
  refine (SlotMatchesFrame.matches_iff _ _ _ _ _ _ _).2 fun f => ?_
  have hf := (SlotMatchesFrame.matches_iff _ _ _ _ _ _ _).1 h f
  cases f
  case gathering => show _ → _; rw [hd]; exact hf
  all_goals exact hf

/-- The reassembly table's invariant holds under the host with the new gateway. -/
theorem reasmInv_gateway4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (g : U32) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {qr : List (Key × Reassembly)} (h : ReasmInv mem (hostOf c e4 e6 g4 g6) r qr) :
    ReasmInv mem (hostOf { c with gateway4 := g } e4 e6 g4 g6) r qr := by
  refine { wf := h.wf, pairwise := h.pairwise, matchSlices := fun ss bs h1 h2 => ?_, turnOrder := h.turnOrder }
  obtain ⟨a, d1, d2⟩ := h.matchSlices ss bs h1 h2
  refine ⟨a, fun i hi hl ha => ?_, fun k q hk => ?_⟩
  · obtain ⟨q, hq, hm⟩ := d1 i hi hl ha
    exact ⟨q, hq, slotMatches_gateway4 c g e4 e6 g4 g6 hm⟩
  · obtain ⟨i, hi⟩ := d2 k q hk
    exact ⟨i,
      { lt_count := hi.lt_count
        lt_len := hi.lt_len
        active := hi.active
        slot_matches := slotMatches_gateway4 c g e4 e6 g4 g6 hi.slot_matches }⟩

/-- An owed frame whose next hop is no IPv4 address is an IPv6 packet. -/
theorem owed_ipv6_of_hop (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (f : StackBoundary.Frame) (valid : OwedFrameOk c e4 e6 g4 g6 redir f)
    (family : f.nextHop.length ≠ 4) :
    decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true := by
  cases is6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) with
  | true => rfl
  | false =>
    obtain ⟨carried, _⟩ := valid.2.2.1 is6
    obtain ⟨_, datagram⟩ := IpLayerSend.owed_ipv4 carried
    obtain ⟨source, destination, tos, key⟩ :=
      IpLayerRedirect.key4_form f.bytes (IpLayerRedirect.ipv4Meaning_len datagram.meaning)
    have old := (valid.2.2.2 st hp).1
    simp only [is6, Bool.false_eq_true, ↓reduceIte, key] at old
    obtain ⟨hop, _, same⟩ := IpLayerRedirect.owedHop4 c e4 e6 g4 g6 redir st hp
      source destination tos f.nextHop old
    rw [same] at family
    exact absurd (by simp [natBytes]) family

/-- An owed IPv6 frame stays ready for `Step.out` when the IPv4 default gateway, the Redirect
held and the IPv4 route cache entries change: its first hop reads none of them. -/
theorem owedFrameOk_gateway4_v6 (c : Config) (g : U32) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (redir redir' : Option (U32 × U32 × U8 × U32))
    (st : HostPaths) (hp : PathsInv c redir st) (f : StackBoundary.Frame)
    (is6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true)
    (valid : OwedFrameOk c e4 e6 g4 g6 redir f) :
    OwedFrameOk { c with gateway4 := g } e4 e6 g4 g6 redir' f := by
  have enough := (of_decide_eq_true is6).1
  obtain ⟨dst, key⟩ := IpLayerRedirect.key6_form f.bytes enough
  have old := (valid.2.2.2 st hp).1
  simp only [is6, ↓reduceIte, key] at old
  obtain ⟨hop, chosen, same⟩ := IpLayerRedirect.owedHop6 c e4 e6 g4 g6 redir st hp
    (source6 f.bytes) dst (trafficClass6 f.bytes) f.nextHop old
  refine ⟨valid.1, valid.2.1, valid.2.2.1, fun current currentPaths => ?_⟩
  have route := firstHop6_of_hop6 { c with gateway4 := g } e4 e6 g4 g6
    redir' current currentPaths (source6 f.bytes) dst (trafficClass6 f.bytes)
  have chosenAfter : hop6Of ({ c with gateway4 := g } : Config).gateway6 e6 dst = some hop := chosen
  rw [chosenAfter] at route
  simpa only [is6, ↓reduceIte, key, same] using route

/-- An owed IPv4 frame, sent to the first hop its path has under the new gateway and Redirect, is
ready for `Step.out`. -/
theorem owedFrameOk_gateway4_v4 (c : Config) (g : U32) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (redir redir' : Option (U32 × U32 × U8 × U32))
    (f : StackBoundary.Frame)
    (is4 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false)
    (valid : OwedFrameOk c e4 e6 g4 g6 redir f) (s d : U32) (t : U8)
    (key : Whole.key4 f.bytes = ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩) (y : U32)
    (chosen : hop4For { c with gateway4 := g } e4 redir' s d t = some y) :
    OwedFrameOk { c with gateway4 := g } e4 e6 g4 g6 redir' { f with nextHop := natBytes 4 y.val } := by
  refine ⟨valid.1, valid.2.1, valid.2.2.1, fun current currentPaths => ?_⟩
  have route := firstHop4_of_hop4For { c with gateway4 := g } e4 e6 g4 g6
    redir' current currentPaths s d t
  rw [chosen] at route
  simpa only [is4, Bool.false_eq_true, ↓reduceIte, key] using route

end IpLayerSetters
