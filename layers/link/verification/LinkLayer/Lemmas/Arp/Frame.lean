import LinkLayer.Effect.ArpFrame
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Receive

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `arp_frame_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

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
        let s_p ← fictionet_layer_link.discovery.Link.prune_owed Mem s_t s.now
        if s_p.owed_len = 8#usize then ok s_p else fictionet_layer_link.Link.arp Mem s_p s.now p)) ∨
    (s.owed_len.val < 8 ∧ ∃ s' es q',
      fictionet_layer_link.Link.arp_frame Mem s p = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame b] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q') := by
  rw [LinkEffect.arp_frame_eq]
  by_cases hfull : s.owed_len = 8#usize
  · left
    refine ⟨by rw [hfull]; rfl, ?_⟩
    rw [ite_eq_left hfull, Std.bind_assoc]
  · right
    have hlt8 : s.owed_len.val < 8 := by
      have bound := inv.owed_len_le
      have ne : s.owed_len.val ≠ 8 := fun eq => hfull (UScalar.eq_of_val_eq eq)
      omega
    rw [ite_eq_right hfull, Std.bind_ok, ite_eq_right hfull]
    obtain ⟨s', es, q', arp_post⟩ := arp_spec inv b f p hrec hrecog htag hpay hlt8
    exact ⟨hlt8, s', es, q', arp_post.run, arp_post.runs, arp_post.below_out, arp_post.above_out,
      arp_post.up_out, arp_post.down_out, arp_post.time_ok, arp_post.inv⟩

end LinkLayerArp
