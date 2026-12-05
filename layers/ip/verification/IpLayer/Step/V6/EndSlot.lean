import IpLayer.Lemmas.V6.EndSlot

/-! # `Ip::end_slot` on an IPv6 reassembly

This file: `expire_key6_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-- What `Ip::expire_key` on an IPv6 key gives, with the live reassembly invariant. -/
structure ExpireKey6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (key : reasm.Key) (eff : U64)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  expire_key_ok : Ip.expire_key mem s key eff = ok s1
  arrival_pre : ArrivalPre6 mem c e4 e6 g4 g6 eff s s1 q q0 pre
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  reasm6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  config : s1.host.config = s.host.config
  now_le : s1.host.now.val ≤ eff.val
  sent4 : q0.sent4 = q.sent4
  /-- Nothing logged means nothing changed. -/
  pre_nil : (pre = [] → s1 = s ∧ q0 = q)
  reasm_subset : (∀ e ∈ q0.reasm, e ∈ q.reasm)
  /-- Every reassembly of `key` left is before its deadline at `eff`. -/
  key_unexpired : (∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key))

theorem expire_key6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv6 : key.version = .V6)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKey6Post mem c e4 e6 g4 g6 s q key eff s1 q0 pre := by
  obtain ⟨s1, q0, pre, hk⟩ :=
    expire_key6_carried_spec mem c e4 e6 g4 g6 s q hinv True
      ⟨reasmV6Inv_stored hinv6, fun _ => hinv6⟩ hunf key hcanon hv6 eff heff_ge heff_lt
  have live0 := hk.reasm6.2 True.intro
  have beforeLive : ArrivalPre6 mem c e4 e6 g4 g6 eff s s1 q q0 pre := by
    rcases hk.arrival_pre with empty | ⟨ev, single, step, below, above, up, down, time, inv0, _, now0, sent0, core⟩
    · exact Or.inl empty
    · exact Or.inr ⟨ev, single, step, below, above, up, down, time, inv0, live0, now0, sent0, core⟩
  exact ⟨s1, q0, pre, { hk with arrival_pre := beforeLive, reasm6 := live0 }⟩

#print axioms end_slot6_spec
#print axioms expire_key6_carried_spec
#print axioms expire_key6_spec

end IpLayerV6
