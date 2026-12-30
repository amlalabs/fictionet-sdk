import LinkLayer.Effect.Entry.Deferred
import LinkLayer.Effect.Learn
import LinkLayer.Effect.New
import LinkLayer.Effect.Refused
import LinkLayer.Effect.SetReceiveLimit
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.ReadySteps
import LinkLayer.Step.Arp.TableBroadcasts
import LinkLayer.Top.Called
import LinkLayer.Top.Hardware
import LinkLayer.Top.WantRetry

/-! # What holds of every link that calls lead to -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The link has the room for directed broadcasts and for notices that `config` gives it. It holds no more broadcasts than
that, and at most four. -/
def MadeWith (config : memory.Config) (s : lm.State) : Prop :=
  s.broadcasts_capacity = config.addresses ∧ s.broadcasts_len.val ≤ min config.addresses.val 4 ∧
    s.upward_notices = config.upward_notices

private theorem MadeWith.held {config : memory.Config} {s s' : lm.State} (same : heldParts s' = heldParts s)
    (old : MadeWith config s) : MadeWith config s' :=
  ⟨(congrArg (·.1.2.1) same).trans old.1, (congrArg (·.2.2.val) same).trans_le old.2.1, (congrArg (·.1.2.2.1) same).trans old.2.2⟩

private theorem LinkCalled.ready_and_requests {config : memory.Config} {defers : Prop} {s : lm.State}
    (called : LinkCalled config defers s) :
    (LinkReady s ∧ (LinkCoherent s ∧ Distinct s) ∧ EmptyCleared s.neighbours ∧ s.now.val < U64.max ∧ MadeWith config s) ∧
      UnresolvedRequestsSent s := by
  have K := ((linkReadyKeeper (lm := lm)).both (neighbourReadyKeeper.both (emptyClearedKeeper.both
    ((clockKeeper (R := fun clock => clock.val < U64.max) fun {_ now} _ below => by
      have := now.hBounds; rw [advancedNow_val]; omega).both
      (heldKeeper (R := MadeWith config) .held))))).both unresolvedRequestsKeeper
  have hintOnly {s s' : lm.State} {request answer}
      (before : (LinkReady s ∧ (LinkCoherent s ∧ Distinct s) ∧ EmptyCleared s.neighbours ∧ s.now.val < U64.max ∧ MadeWith config s) ∧
        UnresolvedRequestsSent s)
      (ran : lm.layer.header s request = ok (answer, s')) :
      (LinkReady s' ∧ (LinkCoherent s' ∧ Distinct s') ∧ EmptyCleared s'.neighbours ∧ s'.now.val < U64.max ∧ MadeWith config s') ∧
        UnresolvedRequestsSent s' := by
    obtain ⟨⟨ready, table, cleared, clock, held⟩, sent⟩ := before
    obtain ⟨frame, coherent⟩ := header_preserves_coherent table.1 ran
    exact ⟨⟨ready.unread (by rw [frame]; rfl), ⟨coherent, table.2.same (by rw [frame])⟩,
      by rw [frame]; exact cleared, by rw [frame]; exact clock,
      .held (by rw [frame]; rfl) held⟩, sent.same (by rw [frame])⟩
  induction called with
  | @new _ _ arenas medium address sources deviceMtu s ran =>
    have made : s.now = 0#u64 ∧ MadeWith config s := by
      match link_new_to_run lm.mem _ arenas medium address sources deviceMtu (some s) ran with
      | .created (fields := f) .. =>
        exact ⟨f.nowEq, f.broadcastsCapacityEq, by rw [f.broadcastsLenEq]; exact Nat.zero_le _, f.upwardNoticesEq⟩
    exact ⟨⟨.of_new ran, new_table ran, EmptyCleared.new ran, by rw [made.1]; scalar_tac, made.2⟩,
      unresolvedRequests_new ran⟩
  | advance _ ran ih => exact K.advanced ih ran
  | arrive _ ran ih => exact arrive_preserves K ih ran
  | @refused s now why s' _ ran ih =>
    rw [← Library.ok_inj ((refused_eq lm.mem s now why).symm.trans ran)]
    exact ih
  | pull _ ran ih => exact pull_preserves K ih ran
  | prepare _ ran ih => exact prepare_preserves K.sending ih ran
  | emit _ ran ih => exact emit_preserves K.sending ih ran
  | @unsent s now why s' _ ran ih => exact unsent_preserves (why := why) K.sending ih ran
  | deferred _ _ ran ih => exact deferred_preserves K ih ran
  | unblocked _ ran ih => exact unblocked_preserves K ih ran
  | want _ ran ih => exact want_preserves K.sending ih ran
  | want_retry _ ran ih => exact want_preserves K.sending ih (want_of_want_retry lm.mem ran)
  | header _ ran ih => exact hintOnly ih ran
  | wrap _ ran ih => exact wrap_preserves K.sending ih ran
  | send_to _ ran ih => exact hintOnly ih (header_of_send_to lm.mem _ _ _ _ ran).choose_spec
  | wrap_resolved _ ran ih => exact wrap_resolved_preserves K.sending ih ran
  | learn _ ran ih =>
    have ran := merge_of_learn ran
    obtain ⟨⟨ready, table, cleared, clock, held⟩, sent⟩ := ih
    exact ⟨⟨merge_ready ready ran, merge_table table ran, cleared.learn ran,
      clock_of_clockParts (merge_clockParts ran) ▸ clock, .held (held_of_clockParts (merge_clockParts ran)) held⟩,
      sent.learn ran⟩
  | call _ ran ih => exact call_preserves K ih ran
  | address4 _ ran ih => exact K.step ih (address4_step_kept ran) id
  | request _ ran ih => exact K.step ih (request_step_kept ran)
  | set_ipv4_broadcasts _ ran ih =>
    obtain ⟨⟨ready, table, cleared, clock, held⟩, sent⟩ := ih
    exact ⟨⟨ready.set_ipv4_broadcasts ran, set_ipv4_broadcasts_table table cleared ran,
      cleared.set_ipv4_broadcasts ran, (set_ipv4_broadcasts_settings ran).1 ▸ clock,
      (congrArg (·.2.1) (set_ipv4_broadcasts_settings ran).2).trans held.1, by
        rw [(set_ipv4_broadcasts_list ran).1, held.1]; exact Nat.min_le_right _ _,
      (congrArg (·.2.2.1) (set_ipv4_broadcasts_settings ran).2).trans held.2.2⟩, sent.broadcasts ran⟩
  | set_hardware_addr _ ran ih =>
    rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at ran
    split at ran
    · split at ran <;> cases ran
      · exact ih
      · obtain ⟨⟨ready, table, cleared, clock, held⟩, sent⟩ := ih
        exact ⟨⟨ready.unread, ⟨LinkCoherent.of_unchanged table.1 ⟨rfl, rfl, rfl⟩, table.2⟩, cleared, clock, held⟩, sent⟩
    all_goals cases ran; exact ih
  | set_receive_limit _ ran ih =>
    have keep := set_receive_limit_keeps_parts lm.mem ran
    refine K.step ih (.kept ?_)
    simp only [keptParts, heldParts, settingParts, broadcastParts, timerParts, addressParts, readyParts, keep.device_mtu,
      keep.medium, keep.address, keep.addresses, keep.addresses_len, keep.arp_due,
      keep.broadcasts_capacity, keep.ipv4_broadcasts, keep.broadcasts_len, keep.neighbours,
      keep.neighbours_used, keep.neighbour_hint, keep.now, keep.nd,
      keep.owed_start, keep.owed_len, keep.owed_up_start, keep.owed_up_len, keep.owed_up, keep.upward_notices, tablePlaces]

/-- Every link calls lead to is ready, and so is its ARP table. An empty row names no request and no
time, the clock is below the largest `u64`, and the directed broadcasts and the notices have the room `config` gives. -/
theorem LinkCalled.ready {config : memory.Config} {defers : Prop} {s : lm.State} (called : LinkCalled config defers s) :
    LinkReady s ∧ (LinkCoherent s ∧ Distinct s) ∧ EmptyCleared s.neighbours ∧ s.now.val < U64.max ∧ MadeWith config s :=
  called.ready_and_requests.1

/-- At every reached link, an unresolved row has counted a request. -/
theorem LinkCalled.unresolved_requests_sent {config : memory.Config} {defers : Prop} {s : lm.State}
    (called : LinkCalled config defers s) : UnresolvedRequestsSent s :=
  called.ready_and_requests.2

end LinkLayerTop
