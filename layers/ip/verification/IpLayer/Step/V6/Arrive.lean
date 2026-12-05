import IpLayer.Lemmas.V6.Arrive.V6ArriveCarried

/-! # IPv6 arrival, delivery, and fragment gathering (`v6.gather`, `v6.deliver`, `v6.arrive`)

This file: `v6_arrive_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

theorem v6_arrive_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
      ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s' := by
  obtain ⟨a, s', run, allowed, result⟩ :=
    v6_arrive_carried_spec mem c e4 e6 g4 g6 s q hinv True
      ⟨reasmV6Inv_stored hinv6, fun _ => hinv6⟩ hunf hcnt_pos now t ht ht_lt link p
  refine ⟨a, s', run, allowed, ?_⟩
  rcases result with control |
    ⟨s1, q0, pre, before, inv0, carried0, sent0, ev, q', step, below, above, down, time, disposition⟩
  · exact Or.inl control
  · have live0 := carried0.2 True.intro
    have beforeLive : ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now)
        s s1 q q0 pre ∨ IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre := by
      rcases before with arrival | settled
      · rcases arrival with empty | ⟨event, single, next, bel, abv, upward, dwn, clk, inv1, _, now1, sent1, core⟩
        · exact Or.inl (Or.inl empty)
        · exact Or.inl (Or.inr ⟨event, single, next, bel, abv, upward, dwn, clk, inv1, live0, now1, sent1, core⟩)
      · exact Or.inr settled
    refine Or.inr ⟨s1, q0, pre, beforeLive, inv0, live0, sent0, ev, q', step, below, above, down, time, ?_⟩
    rcases disposition with ⟨done, up, final⟩ |
      ⟨u, u', raised, up, read, transport, inv', carried, sent⟩ | ⟨held, clock, up, data, sent⟩
    · refine Or.inl ⟨done, up, ?_⟩
      rcases final with ⟨inv', carried, sent⟩ |
        ⟨event, q2, clock, next, bel, abv, upward, dwn, clk, inv', carried, sent⟩
      · exact Or.inl ⟨inv', carried.2 True.intro, sent⟩
      · exact Or.inr ⟨event, q2, clock, next, bel, abv, upward, dwn, clk, inv', carried.2 True.intro, sent⟩
    · exact Or.inr (Or.inl ⟨u, u', raised, up, read, transport, inv', carried.2 True.intro, sent⟩)
    · exact Or.inr (Or.inr ⟨held, clock, up, v6HeldCarried_live True.intro data, sent⟩)

#print axioms v6_gather_spec
#print axioms v6_arrive_spec

end IpLayerV6
