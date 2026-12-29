import LinkLayer.Effect.ArpFrame
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Receive

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `arp_spec_kept`, `asked_by_total`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A receive keeps the actual reply and forgets exactly the entries with no live returned row. -/
theorem arp_spec_kept {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8)
    (receives : _root_.Link.Eth.Receives b (.ok f))
    (recognizes : c.station.recog.Recognizes f.dst) (untagged : f.NoVlan)
    (payload : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire))
    (read : ¬ LinkEffect.ArpUnread s p) :
    ∃ s' observed mid forgot q',
      ArpSpecPost c s q b p s' observed mid ∧
      ArpSpecPost c s q b p s' (observed ++ forgot) q' ∧
      Machines.Rfc.Runs (· = mid) (_root_.Link.Calls.Step c) forgot q' ∧
      (∀ entry ∈ q'.arp.table, ArpEntryHasRow s' entry) ∧
      (∀ ev ∈ forgot, ∃ entry ∈ mid.arp.table, ¬ ArpEntryHasRow s' entry ∧
        ev = .station (.forget entry.1 entry.2)) ∧
      (∀ entry ∈ mid.arp.table, ¬ ArpEntryHasRow s' entry →
        .station (.forget entry.1 entry.2) ∈ forgot) := by
  obtain ⟨s', observed, mid, received⟩ := arp_spec inv b f p receives recognizes untagged payload read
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

/-- `asked_by` always answers. -/
theorem asked_by_total {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (p : Slice U8) : ∃ asked, Link.asked_by lm.mem s p = ok asked := by
  obtain ⟨decoded, decode, -⟩ := LinkRfc.arp_decode_rfc p
  refine LinkEffect.asked_by_returns ⟨decoded, decode⟩ (fun d decode length => ?_)
    fun target => ⟨_, ours_spec s target inv.addrs4_len⟩
  obtain ⟨-, -, -, -, -, -, -, -, inside, -⟩ := arp_decode_spans p d decode
  obtain ⟨target, read, -⟩ := be32_spec p d.target_protocol.start (by rw [length] at inside; exact inside)
  exact ⟨target, read⟩

end LinkLayerArp
