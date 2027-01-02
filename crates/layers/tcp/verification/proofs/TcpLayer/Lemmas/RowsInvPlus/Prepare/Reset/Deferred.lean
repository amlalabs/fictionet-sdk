import TcpLayer.Lemmas.Queue.OwedAfter
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Steps
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.ReplyTaken
import TcpLayer.Lemmas.RowsInvPlus.WithUnread
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.ClearDeferredKeepsWithReads

/-! # The neighbor of the chosen owed reply is not resolved yet

The reply waits with the others to its address. At the last two times of the
clock, where no later one comes to wait for, the oldest reply is dropped. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerStepClock (effNow effNow_val stepped_of_le effNow_lt_far)
open TcpLayerTopTimersReset (or_deferred_owed_ne_zero or_deferred_owed_and_rows_ne_of
  deferred_mask_bits_or_owed kept_append_same_host_silent)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

/-- `deferred` puts the chosen reply off below the clock's ceiling. -/
private theorem reply_waits {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (some_ : 0 < s.owed_len.val)
    (reached : s.clock = effNow s now)
    (since : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (early : (effNow s now).val < seq.FAR.val - 1) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { s with owed_behind := TcpEffect.chosenOwed s, prepared := .Nothing,
               deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
               deferred_at := effNow s now } l h := by
  have queue := H.host_queue
  have rows_at (put : (s.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8) :
      s.deferred_at = effNow s now := since fun none_ => put (by
    rw [none_]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp)
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact
    { H with
      clock_inv := by
        refine H.clock_inv.frame [.deferredMask, .deferredAt] ?_ ?_
        · clock_same
        · clock_rest
          case deferred_clock => exact fun _ => reached ▸ le_rfl
      host_queue :=
        { queue with
          deferred_rows_sync := fun waits =>
            or_deferred_owed_and_rows_ne_of _ (queue.deferred_rows_sync waits)
          deferred_row_logged := fun i row slot live put =>
            rows_at (queue.deferred_rows_sync ⟨i, row, slot, live, put⟩) ▸
              queue.deferred_row_logged i row slot live put
          deferred_timers := fun i row slot live put =>
            rows_at (queue.deferred_rows_sync ⟨i, row, slot, live, put⟩) ▸
              queue.deferred_timers i row slot live put
          deferred_owed_imp := fun _ => ⟨some_, early⟩
          deferred_mask_bits := deferred_mask_bits_or_owed _ queue.deferred_mask_bits
          deferred_at_far := fun none_ => absurd none_ (or_deferred_owed_ne_zero _) }
      witness := ⟨cs, reads, tcpWitness_congr (a := s) rfl rfl rfl rows notBefore due⟩ }

/-- `deferred` on a chosen reply. -/
theorem deferred_reset_plus (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (selected : s.prepared = .Reset) (below : (TcpEffect.chosenOwed s).val < s.owed_len.val)
    (reached : s.clock = effNow s now)
    (since : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s', (tcpTakes mem).LayerInst.deferred s now = ok s' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ deferredSteps mem s now) h ∧
      r.At (r.clock l now) (deferredSteps mem s now) ∧
      OnTime r l (deferredSteps mem s now) (r.clock l now) (r.clock l now) ∧ OwedAfter laws s s' l (deferredSteps mem s now) := by
  intro r
  by_cases early : (effNow s now).val < seq.FAR.val - 1
  · rw [deferredSteps_waits selected early, List.append_nil]
    have run := TcpLayerTopTimersChosen.deferred_chosen_reset mem s now selected early
    rw [stepped_of_le s now (by have := effNow_val s now; rw [← reached] at this; omega)] at run
    refine ⟨_, run, ?_, List.forall_mem_nil _, fun recoverable => by rwa [List.append_nil], .stays (.of_same rfl rfl rfl)⟩
    exact reply_waits H (Nat.zero_lt_of_lt below) reached since early
  · rw [deferredSteps_dropped selected early]
    have clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8 := by
      by_contra set_
      have waited := (H.host_queue.deferred_owed_imp set_).2
      rw [since fun none_ => set_ (by
        rw [none_]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp)] at waited
      exact early waited
    have ring := H.clock_inv.owed_ring
    obtain ⟨reply, read⟩ := ring.some 0
    have chosen := ChosenReply.first clear (Nat.zero_lt_of_lt below) read
    obtain ⟨ost, owes, -⟩ := H.host_queue.owed_match
    obtain ⟨entry, -, oldest, first⟩ := chosen.entry H.host_queue owes
    obtain ⟨owed, start, len, take, taken⟩ := take_chosen now ring chosen
    have last : (effNow s now).val = 18446744073709551614 := by
      have := effNow_lt_far s now H.clock_inv.clock_lt_far
      have := seq.FAR_val
      omega
    have dropped : owedStep ost (.droppedReply (effNow s now).val : CallsEv Msg) =
        owedStep ost (replySent (effNow s now).val entry) := by
      rw [owedStep_replySent first]
      rw [TcpEffect.chosenOwed_first clear] at oldest ⊢
      obtain ⟨replies, aborts⟩ := ost
      cases replies with
      | nil => cases oldest
      | cons => simp [HostCalls.owedStep, last]
    obtain ⟨kept, atTime, onTime, left⟩ := reply_taken now H taken below owes first
      (ev := .droppedReply (effNow s now).val) (h' := h) dropped rfl rfl (fun _ => rfl) nofun rfl rfl
      (kept_append_same_host_silent H.kept rfl rfl rfl rfl rfl)
    exact ⟨_, (TcpLayerTopTimersChosen.deferred_chosen_reset_ceiling mem s now selected
      (Nat.le_of_not_lt early)).trans (TcpEffect.Tcp.unsent_chosen_reset selected take),
      kept.with_unread _ _ _ _ _, atTime, onTime, .taken owes left rfl taken⟩

end TcpLayerTopRowsInvPlusPrepare
