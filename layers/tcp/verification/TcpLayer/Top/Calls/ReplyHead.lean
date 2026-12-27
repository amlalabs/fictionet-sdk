import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.CallLesson
import TcpLayer.Effect.Tcp.LowerLesson
import TcpLayer.Top.Calls.FailedV6
import TcpLayer.Lemmas.NoHangs.Fixed.HostKept
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts

/-! # Preparing and appending preserve the first owed reply -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerNoHangs TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {s after : Tcp M Bf Rn Rw Ow} {head : Owed}

/-- The first reply is unique. -/
theorem reply_head_unique (first : FirstOwed mem s head) {other : Owed}
    (second : FirstOwed mem s other) : head = other := by
  obtain ⟨_, _, read, at_⟩ := first
  obtain ⟨_, _, read', at'⟩ := second
  obtain rfl := Library.ok_inj (read.symm.trans read')
  exact Option.some.inj (at_.symm.trans at')

private theorem queue_preserves_reply_head (laws : TcpStorageLaws mem) {item : Owed}
    {r : Bool × Tcp M Bf Rn Rw Ow} (run : Tcp.queue_owed mem s item = ok r)
    (first : FirstOwed mem s head) : FirstOwed mem r.2 head := by
  obtain ⟨positive, _, found, at_⟩ := first
  obtain ⟨places, _, read, again, back⟩ := laws.owed s.owed
  obtain rfl := Library.ok_inj (read.symm.trans found)
  cases (TcpEffect.queue_owed_effect mem s item _).mp run with
  | full asMut _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans asMut)
    exact ⟨positive, places, back places rfl, at_⟩
  | @queued _ written _ tail slot len asMut room sum wrap write grow =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans asMut)
    have length := TcpLayerQueue.update_len write
    have inside : slot.val < places.length := by
      by_contra outside
      unfold Slice.update at write
      rw [show places.val[slot.val]? = none from List.getElem?_eq_none (by simpa [Slice.length] using outside)] at write
      simp at write
    obtain ⟨_, again', rfl⟩ := Library.ok_of_spec (Slice.update_spec places slot item inside)
    obtain rfl := Library.ok_inj (again'.symm.trans write)
    have start : s.owed_start.val < places.val.length := (List.getElem?_eq_some_iff.mp at_).1
    have total := TcpLayerArrive.add_ok _ _ _ sum
    have longer := TcpLayerArrive.add_ok _ _ _ grow
    have different : slot.val ≠ s.owed_start.val := by
      unfold TcpEffect.wrapAt at wrap
      split at wrap
      · have := TcpLayerArrive.sub_ok _ _ _ wrap
        scalar_tac
      · obtain rfl := Library.ok_inj wrap
        scalar_tac
    refine ⟨by change 0 < len.val; omega, _, back _ length, ?_⟩
    simpa only [Slice.set_val_eq, List.getElem?_set_ne different] using at_

private theorem reply_head_keeper (laws : TcpStorageLaws mem) :
    TcpLayerQueue.OwedOnly mem (fun s => FirstOwed mem s head) where
  frame _ _ first ring start len _ := by
    unfold FirstOwed at *
    rwa [ring, start, len]
  owe run first := by
    rcases (TcpEffect.owe_with_ts_effect mem _ _ _ _ _ _ _ _ _).mp run with
      _ | _ | ⟨_, queued⟩ | ⟨_, queued⟩
    · exact first
    · exact first
    all_goals
      exact queue_preserves_reply_head laws ((TcpEffect.queue_owed_effect mem _ _ _).mpr queued) first

/-- Preparing may append a reply, and the first reply stays first. -/
theorem prepare_keeps_reply_head (laws : TcpStorageLaws mem) {now : U64}
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (header, after))
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  obtain ⟨_, choose⟩ := ((TcpEffect.Tcp.prepare_effect mem s now _ _).mp run).chosen_len
  exact TcpLayerQueue.choose_len_keeps (reply_head_keeper laws) s now _ after first choose

/-- When prepare chooses a reply, the request is determined by the head of the ring it leaves. -/
theorem prepare_reset_offer {now : U64} (laws : TcpStorageLaws mem) {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    {header : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (some header, after))
    (reset : after.prepared = .Reset) :
    ∃ head, FirstOwed mem after head ∧ Owed.wire_len head = ok header.len ∧
      send_of_owed head header.len = ok header.requested ∧ header.least = 0#usize ∧ header.len.val ≤ 32 ∧
      after.clock.val ≤ max s.clock.val now.val := by
  have ran := (TcpEffect.Tcp.prepare_effect mem s now _ _).mp run
  cases ran with
  | @reset len _ places head requested chosen picked read first request =>
    obtain ⟨owes, now_, _, actual, actualRead, length⟩ :=
      TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws s _ now len count counted chosen picked
    have known := (owedLaw laws).as_ref after.owed
    obtain rfl := Library.ok_inj (read.symm.trans known)
    obtain rfl := Library.ok_inj (actualRead.symm.trans first)
    have atHead := first
    unfold Slice.index_usize at atHead
    split at atHead
    · simp at atHead
    · next indexed => exact ⟨_, ⟨owes, _, read, indexed.trans (congrArg some (Library.ok_inj atHead))⟩,
        (TcpEffect.owed_wire_len_eq _).trans (congrArg ok length.symm), request, rfl,
        by rw [length, TcpEffect.wireLen_val]; split <;> first | omega | (split <;> omega),
        by
          rw [now_, TcpLayerStepClock.effNow_val]
          have capped := TcpLayerStepClock.callTime_le now
          omega⟩
  | row _ picked _ _ _ => cases picked.symm.trans reset

/-- Naming a lookup leaves the first reply in place. -/
theorem waiting_for_v6_keeps_reply_head {hop : U128}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s hop = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rcases TcpEffect.waiting_v6_effect mem run with rfl | ⟨_, _, _, _, rfl⟩ <;> exact first

/-- Deferring at a time below the clock ceiling leaves the first reply in place. -/
theorem deferred_keeps_reply_head {now : U64}
    (early : s.prepared = .Reset → max s.clock.val now.val < U64.max - 1)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem s now = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rw [TcpEffect.Tcp.layer_deferred_eq, TcpEffect.Tcp.deferred_chosen_eq,
    TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, bind_ok] at run
  simp only [uncurry_apply_pair] at run
  cases pick : s.prepared with
  | Nothing =>
    simp only [pick] at run
    obtain rfl := Library.ok_inj run
    exact first
  | Reset =>
    have early := early pick
    have last : seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by rw [seq.FAR_eq]; rfl
    have prior : TcpLayerStepClock.effNow s now < 18446744073709551614#u64 := by
      change (TcpLayerStepClock.effNow s now).val < (18446744073709551614#u64 : U64).val
      rw [TcpLayerStepClock.effNow_val]
      have capped := TcpLayerStepClock.callTime_le now
      have ceiling := U64.max_eq
      have number : (18446744073709551614#u64 : U64).val = 18446744073709551614 := rfl
      omega
    simp only [pick, last, bind_ok, prior, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact first
  | Row slot =>
    simp only [pick] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;> obtain rfl := Library.ok_inj run <;> exact first

/-- A failed IPv6 lookup leaves the first reply in place. -/
theorem failed_v6_keeps_reply_head {now : U64} {hop : U128}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now hop = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rw [(TcpLayerTop.failed_v6_frame (now := now) run).1]
  exact first

/-- Clearing deferrals leaves the first reply in place. -/
theorem unblocked_keeps_reply_head (laws : TcpStorageLaws mem)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · exact TcpLayerQueue.clear_deferred_keeps (reply_head_keeper laws) _ _ first run
  · exact Library.ok_inj run ▸ first

private theorem flush_keeps_reply_head (laws : TcpStorageLaws mem) {slot : Usize}
    (run : Tcp.flush_row_reset mem s slot = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s slot after).mp run with
  | vacant | quiet => exact first
  | owed _ _ owe => exact (reply_head_keeper laws).owe owe first

/-- Settling a row can append a reply without removing the first one. -/
theorem settle_keeps_reply_head (laws : TcpStorageLaws mem) {slot : Usize} {done : Bool}
    (run : Tcp.settle mem s slot = ok (done, after))
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rw [TcpEffect.Tcp.settle_eq] at run
  walk_lesson with_reducible (first
    | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; unfold FirstOwed at first ⊢; exact first)
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       replace first := flush_keeps_reply_head laws call first))

/-- Emitting a segment selected from a row does not take the first reply. -/
theorem emit_keeps_reply_head {now : U64} {out written : Slice U8}
    (selected : s.prepared ≠ .Reset)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out = ok (after, written))
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rw [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq,
    TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, bind_ok] at run
  cases pick : s.prepared with
  | Reset => exact (selected pick).elim
  | Nothing | Row =>
    simp only [uncurry_apply_pair, pick] at run
    walk_lesson with_reducible (obtain ⟨rfl, -⟩ := Library.ok_pair_inj run; unfold FirstOwed at first ⊢; exact first)

private theorem unsent_chosen_keeps_reply_head {now : U64}
    (selected : s.prepared ≠ .Reset) (run : Tcp.unsent_chosen mem s now = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq,
    TcpLayerStepClock.stepped_eq, bind_ok] at run
  cases pick : s.prepared with
  | Reset => exact (selected pick).elim
  | Nothing | Row =>
    simp only [uncurry_apply_pair, pick] at run
    walk_lesson with_reducible (obtain rfl := Library.ok_inj run; unfold FirstOwed at first ⊢; exact first)

private theorem too_large_keeps_reply_head {now : U64} {limit : icmp.Limit}
    (selected : s.prepared ≠ .Reset) (run : Tcp.too_large_chosen mem s now limit = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rw [TcpEffect.Tcp.too_large_chosen_eq] at run
  cases pick : s.prepared with
  | Reset => exact (selected pick).elim
  | Nothing => exact unsent_chosen_keeps_reply_head selected (by simpa only [pick] using run) first
  | Row slot =>
    simp only [pick] at run
    obtain ⟨⟨row, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases row with
    | none =>
      exact unsent_chosen_keeps_reply_head (by simp) run first
    | some row =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      rcases TcpLayerWalk.ite_cases run with ⟨_, smaller⟩ | ⟨_, same⟩
      · rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, bind_ok] at smaller
        obtain rfl := Library.ok_inj smaller
        exact first
      · exact unsent_chosen_keeps_reply_head (by simp) same first

/-- Refusing a segment selected from a row does not take the first reply. -/
theorem unsent_keeps_reply_head {now : U64} {why : TcpLayerTopInv.Nr}
    (selected : s.prepared ≠ .Reset)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now why = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  rw [TcpEffect.Tcp.layer_unsent_eq] at run
  cases why with
  | TooLarge => exact too_large_keeps_reply_head selected run first
  | Arguments | NoRoute =>
    cases pick : s.prepared with
    | Nothing => exact unsent_chosen_keeps_reply_head selected (by simpa only [pick] using run) first
    | Reset => exact (selected pick).elim
    | Row =>
      exact deferred_keeps_reply_head (fun reset => (selected reset).elim)
        ((TcpEffect.Tcp.layer_deferred_eq mem s now).trans (by simpa only [pick] using run)) first
  | LocalNetwork => exact unsent_chosen_keeps_reply_head selected run first
  | AddressUnreachable6 =>
    cases pick : s.prepared with
    | Nothing =>
      exact unsent_chosen_keeps_reply_head (s := { s with prepared := .Nothing }) (by simp)
        (by simpa only [pick, bind_ok, uncurry_apply_pair] using run) first
    | Reset => exact (selected pick).elim
    | Row slot =>
      simp only [pick, Std.bind_assoc] at run
      obtain ⟨⟨row, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases row with
      | none =>
        try simp only [bind_ok, uncurry_apply_pair] at run
        exact unsent_chosen_keeps_reply_head (by simp) run first
      | some row =>
        simp only [Std.bind_assoc] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        simp only [bind_ok, uncurry_apply_pair] at run
        exact unsent_chosen_keeps_reply_head (by simp) run first

/-- Reading TCP's reports leaves the first reply in the ring. -/
theorem pull_keeps_reply_head (laws : TcpStorageLaws mem) {now : U64} {report}
    (run : (tcpTakes mem).pull s now = ok (report, after))
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  replace run := (TcpEffect.Tcp.takes_pull_eq mem s now).symm.trans run
  obtain ⟨clocked, moved, run⟩ := Library.bind_ok_inv run
  have firstClocked : FirstOwed mem clocked head := by
    split at moved
    · obtain ⟨⟨_, _⟩, clock, moved⟩ := Library.bind_ok_inv moved
      obtain rfl := Library.ok_inj moved
      exact TcpLayerQueue.step_clock_keeps (reply_head_keeper laws) clock first
    · exact Library.ok_inj moved ▸ first
  split at run
  · rw [TcpEffect.Tcp.pull_report_at_eq] at run
    obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
    have first := TcpLayerQueue.step_clock_keeps (reply_head_keeper laws) clock firstClocked
    rw [uncurry_apply_pair, TcpEffect.Tcp.pull_report_eq] at run
    walk_lesson with_reducible
      (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; unfold FirstOwed at first ⊢; exact first)
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact firstClocked


/-- Timing unsent text leaves the first reply in the ring. -/
theorem held_text_waits_keeps_reply_head {now : U64}
    (run : Tcp.held_text_waits mem s now = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  cases (TcpEffect.held_text_waits_effect mem).mp run <;> exact first

/-- Running the TCP timers leaves the first reply in the ring. -/
theorem run_timers_keeps_reply_head (laws : TcpStorageLaws mem) {now : U64}
    (run : Tcp.run_timers mem s now = ok after)
    (first : FirstOwed mem s head) : FirstOwed mem after head := by
  obtain ⟨tick, clocked, ready, _, clock, clear, _, walk⟩ := TcpEffect.run_timers_ran mem run
  have clockedFirst := TcpLayerQueue.step_clock_keeps (reply_head_keeper laws) clock first
  have readyFirst : FirstOwed mem ready head := by
    split at clear
    · exact TcpLayerQueue.maybe_clear_deferred_keeps (reply_head_keeper laws) clocked ready tick clockedFirst clear
    · exact Library.ok_inj clear ▸ clockedFirst
  refine walk (fun host => FirstOwed mem host head) readyFirst ?_
  intro _ _ _ _ step first
  unfold TcpEffect.timersAt at step
  obtain ⟨⟨slot, _⟩, _, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases slot with
  | none => cases Library.ok_inj step; exact first
  | some =>
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact first

end TcpTop
