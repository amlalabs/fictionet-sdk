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

/-- A receive keeps the actual reply and forgets exactly the entries with no live returned row. -/
theorem arp_spec_kept {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8)
    (receives : _root_.Link.Eth.Receives b (.ok f))
    (recognizes : c.station.recog.Recognizes f.dst) (untagged : f.tag = none)
    (payload : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire))
    (room : s.owed_len.val < 8) :
    ∃ s' observed mid forgot q',
      ArpSpecPost c s q b p s' observed mid ∧
      ArpSpecPost c s q b p s' (observed ++ forgot) q' ∧
      Machines.Rfc.Runs (· = mid) (_root_.Link.Calls.Step c) forgot q' ∧
      (∀ entry ∈ q'.arp.table, ArpEntryHasRow s' entry) ∧
      (∀ ev ∈ forgot, ∃ entry ∈ mid.arp.table, ¬ ArpEntryHasRow s' entry ∧
        ev = .station (.forget entry.1 entry.2)) ∧
      (∀ entry ∈ mid.arp.table, ¬ ArpEntryHasRow s' entry →
        .station (.forget entry.1 entry.2) ∈ forgot) := by
  obtain ⟨s', observed, mid, received⟩ := arp_spec inv b f p receives recognizes untagged payload room
  obtain ⟨forgot, q', suffix, quiet, kept, frame, _, noneLeft, _, removed, complete⟩ :=
    received.inv.forget_entries (fun entry => ¬ ArpEntryHasRow s' entry) (fun _ _ missing => missing)
  refine ⟨s', observed, mid, forgot, q', received, ?_, suffix, fun entry member => Classical.byContradiction
    (noneLeft entry member), removed, complete⟩
  refine
    { run := received.run
      runs := runs_append received.runs suffix
      inv := kept
      requests_recorded := fun before row member at_ asked => by
        have eq := congrArg (fun st : _root_.Link.Calls.State => st.arp.asked) frame
        rw [eq]
        exact received.requests_recorded before row member at_ asked
      below_out := ?_
      above_out := ?_
      up_out := ?_
      down_out := ?_
      time_ok := ?_
      keeps := List.forall_mem_append.mpr
        ⟨received.keeps, fun ev member => keeps_of_untimed (quiet ev member).time_eq⟩ }
  · rw [List.flatMap_append, received.below_out,
      List.flatMap_eq_nil_iff.mpr (fun ev member => (quiet ev member).below_nil), List.append_nil]
  · rw [List.flatMap_append, received.above_out,
      List.flatMap_eq_nil_iff.mpr (fun ev member => (quiet ev member).above_nil), List.append_nil]
  · rw [List.flatMap_append, received.up_out,
      List.flatMap_eq_nil_iff.mpr (fun ev member => (quiet ev member).up_nil), List.append_nil]
  · rw [List.flatMap_append, received.down_out,
      List.flatMap_eq_nil_iff.mpr (fun ev member => (quiet ev member).down_nil), List.append_nil]
  · intro ev member
    rcases List.mem_append.mp member with old | forgot
    · exact received.time_ok ev old
    · exact .inl (quiet ev forgot).time_eq

#print axioms arp_spec_kept


attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- A frame received with room keeps pair and request provenance in the same returned record. -/
theorem arp_frame_spec_kept {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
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
      StateInv c s' q' ∧
      (∀ entry ∈ q'.arp.table, ArpEntryHasRow s' entry) ∧
      (ArpRequestsRecorded s q → ArpRequestsRecorded s' q') ∧ ∀ e ∈ es, KeepsPlaces e) := by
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
    obtain ⟨s', received, _, forgot, q', _, arp_post, _, table, _, _⟩ :=
      arp_spec_kept inv b f p hrec hrecog htag hpay hlt8
    exact ⟨hlt8, s', received ++ forgot, q', arp_post.run, arp_post.runs, arp_post.below_out, arp_post.above_out,
      arp_post.up_out, arp_post.down_out, arp_post.time_ok, arp_post.inv, table, arp_post.requests_recorded,
      arp_post.keeps⟩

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
  rcases arp_frame_spec_kept inv b f p hrec hrecog htag hpay with full | ⟨room, s', es, q', run,
    runs, below, above, up, down, times, kept, _⟩
  · exact .inl full
  · exact .inr ⟨room, s', es, q', run, runs, below, above, up, down, times, kept⟩

#print axioms arp_frame_spec_kept

end LinkLayerArp
