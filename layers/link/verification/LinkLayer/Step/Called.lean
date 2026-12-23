import LinkLayer.Effect.Entry.Deferred
import LinkLayer.Effect.New
import LinkLayer.Effect.Refused
import LinkLayer.Effect.SetReceiveLimit
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.ReadySteps
import LinkLayer.Step.Arp.TableBroadcasts
import LinkLayer.Top.Called
import LinkLayer.Top.EmptySpaced.Calls
import LinkLayer.Top.Hardware
import LinkLayer.Top.WantRetry

/-! # What holds of every link that calls lead to -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

/-- Every link calls lead to is ready, and so is its ARP table; an empty row's last request is a
second old, and the clock is below the largest `u64`. -/
theorem LinkCalled.ready {s : ArrayLink} (called : LinkCalled s) :
    LinkReady s ∧ (LinkCoherent s ∧ Distinct s) ∧ EmptySpaced s ∧ s.now.val < U64.max := by
  have K := linkReadyKeeper.both (neighbourReadyKeeper.both (emptySpacedKeeper.both
    (clockKeeper (R := fun clock => clock.val < U64.max) fun on => on.below_max)))
  have hintOnly {s s' : ArrayLink} {request answer}
      (before : LinkReady s ∧ (LinkCoherent s ∧ Distinct s) ∧ EmptySpaced s ∧ s.now.val < U64.max)
      (ran : linkLayer.header s request = ok (answer, s')) :
      LinkReady s' ∧ (LinkCoherent s' ∧ Distinct s') ∧ EmptySpaced s' ∧ s'.now.val < U64.max := by
    obtain ⟨ready, table, spaced, clock⟩ := before
    obtain ⟨frame, coherent⟩ := header_preserves_coherent table.1 ran
    exact ⟨ready.unread (by rw [frame]; rfl), ⟨coherent, table.2.same (by rw [frame])⟩,
      EmptySpacedAt.of_rows spaced (by rw [frame]) (by rw [frame]), by rw [frame]; exact clock⟩
  induction called with
  | @new config arenas medium address sources deviceMtu s ran =>
    have clock : s.now = 0#u64 := by
      match link_new_to_run Mem config arenas medium address sources deviceMtu (some s) ran with
      | .created (fields := f) .. => exact f.nowEq
    exact ⟨.of_new ran, new_table ran, EmptySpacedAt.new ran, by rw [clock]; scalar_tac⟩
  | advance _ ran ih => exact K.step ih (advance_step_kept ran)
  | arrive _ ran ih => exact arrive_preserves K ih ran
  | @refused s now why s' _ ran ih =>
    rw [← Library.ok_inj ((refused_eq Mem s now why).symm.trans ran)]
    exact ih
  | pull _ ran ih => exact pull_preserves K ih ran
  | prepare _ ran ih => exact prepare_preserves K ih ran
  | emit _ ran ih => exact emit_preserves K ih ran
  | @unsent s now why s' _ ran ih => exact unsent_preserves (why := why) K ih ran
  | deferred _ ran ih => exact deferred_preserves K ih ran
  | unblocked _ ran ih => exact unblocked_preserves K ih ran
  | want _ ran ih => exact want_preserves K ih ran
  | want_retry _ ran ih => exact want_preserves K ih (want_of_want_retry Mem ran)
  | header _ ran ih => exact hintOnly ih ran
  | wrap _ ran ih => exact wrap_preserves K ih ran
  | send_to _ ran ih => exact hintOnly ih (header_of_send_to Mem _ _ _ _ ran).choose_spec
  | wrap_resolved _ ran ih => exact wrap_resolved_preserves K ih ran
  | learn _ ran ih =>
    exact ⟨learn_ready ih.1 ran, learn_table ih.2.1 ran, EmptySpacedAt.learn ih.2.2.1 ran,
      clock_of_clockParts (learn_clockParts ran) ▸ ih.2.2.2⟩
  | call _ ran ih => exact call_preserves K ih ran
  | address4 _ ran ih => exact K.step ih (address4_step_kept ran)
  | request _ ran ih => exact K.step ih (request_step_kept ran)
  | set_ipv4_broadcasts _ ran ih =>
    exact ⟨ih.1.set_ipv4_broadcasts ran, set_ipv4_broadcasts_table ih.2.1 ih.2.2.1 ran,
      ih.2.2.1.set_ipv4_broadcasts ran, (set_ipv4_broadcasts_settings ran).1 ▸ ih.2.2.2⟩
  | set_hardware_addr _ ran ih =>
    rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at ran
    split at ran
    · split at ran <;> cases ran
      · exact ih
      · exact K.step ih (.kept rfl)
    all_goals cases ran; exact ih
  | set_receive_limit _ ran ih =>
    have keep := set_receive_limit_keeps_parts Mem ran
    refine K.step ih (.kept ?_)
    simp only [keptParts, heldParts, settingParts, broadcastParts, readyParts, keep.device_mtu,
      keep.broadcasts_capacity, keep.ipv4_broadcasts, keep.broadcasts_len, keep.neighbours,
      keep.neighbours_used, keep.neighbour_hint, keep.now, keep.nd,
      keep.owed_start, keep.owed_len, keep.owed_up_start, keep.owed_up_len, keep.upward_notices]

end LinkLayerTop
