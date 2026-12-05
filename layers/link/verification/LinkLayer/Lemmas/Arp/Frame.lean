import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Receive

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `arp_frame_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

theorem arp_frame_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8)
    (hrec : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.tag = none)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire)) :
    (s.owed_len.val = 8 ∧ fictionet_layer_link.Link.arp_frame Mem s p =
      (do
        let s_t ← if s.now ≥ s.due then fictionet_layer_link.discovery.Link.timers Mem s s.now else ok s
        let s_p ← if s_t.owed_len > 0#usize then fictionet_layer_link.discovery.Link.prune_owed Mem s_t s.now else ok s_t
        let (admitted, s2) ← fictionet_layer_link.discovery.Link.reclaim_unready_owed Mem s_p s.now
        if admitted then fictionet_layer_link.Link.arp Mem s2 s.now p else ok s2)) ∨
    (s.owed_len.val < 8 ∧ ∃ s' es q',
      fictionet_layer_link.Link.arp_frame Mem s p = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame b] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q') := by
  unfold fictionet_layer_link.Link.arp_frame
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : ∀ x : ArrayLink, x.owed.to_slice.len = 8#usize := fun x => by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  rw [hlen8 s]
  by_cases hfull : s.owed_len = 8#usize
  · left
    refine ⟨by rw [hfull]; rfl, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfull), Std.bind_assoc]
  · right
    have hlt8 : s.owed_len.val < 8 := by
      have hle := inv.owed_len_le
      have hne : s.owed_len.val ≠ 8 := fun e => hfull (UScalar.eq_of_val_eq e)
      omega
    have hlt_u : s.owed_len < 8#usize := hlt8
    rw [ite_eq_right_of_eq_false _ _ (eq_false hfull), Std.bind_ok]
    have hrec_lt : fictionet_layer_link.discovery.Link.reclaim_unready_owed Mem s s.now = ok (true, s) := by
      unfold fictionet_layer_link.discovery.Link.reclaim_unready_owed
      simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8 s,
        ite_eq_left_of_eq_true _ _ (eq_true hlt_u)]
    simp only [hrec_lt, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
    obtain ⟨s', es, q', arp_post⟩ := arp_spec inv b f p hrec hrecog htag hpay hlt8
    exact ⟨hlt8, s', es, q', arp_post.run, arp_post.runs, arp_post.below_out, arp_post.above_out,
      arp_post.up_out, arp_post.down_out, arp_post.time_ok, arp_post.inv⟩

end LinkLayerArp
