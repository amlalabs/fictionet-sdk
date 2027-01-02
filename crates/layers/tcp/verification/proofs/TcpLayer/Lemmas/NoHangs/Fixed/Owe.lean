import TcpLayer.Lemmas.NoHangs.Fixed.HostKept
import TcpLayer.Lemmas.NoHangs.Fixed.Store
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.QueueOwedRing
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.TaggedList

/-! # Owing a reset keeps the arena counts

`queue_owed` writes the owed arena through `as_mut`, a slice of the length it
read (`Slice.update` keeps the length) with each reset still in its place, and writes no row; `owe_with_ts` owes
through it; `flush_row_reset` writes its row back, its send buffer as it was, and owes
the row's reset;
`step_clock` moves the clock alone. Each keeps `HostKept`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpRowKept

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {s₁ : Tcp M Bf Rn Rw Ow}

/-- The resets put off stay where they are when another is owed. -/
private theorem queue_owed_resets (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {o : Owed}
    {r : Bool × Tcp M Bf Rn Rw Ow} (h : Tcp.queue_owed mem s o = ok r) : ResetsKept mem s r.2 := by
  have chosen : TcpEffect.chosenOwed r.2 = TcpEffect.chosenOwed s := by
    cases (TcpEffect.queue_owed_effect mem s o r).mp h <;> exact TcpEffect.chosenOwed_congr rfl rfl
  refine .of_places chosen fun stands => ?_
  have queued := TcpEffect.Tcp.queue_owed_spec (stands.ring (owedLaw laws)) h
  have low := stands.chosen
  refine ⟨.of_ring queued.ring (by rw [chosen, queued.len]; omega), fun nth before owed => ?_⟩
  simp only [owedNth_iff (owedLaw laws), queued.places nth (show nth < _ by omega)]

theorem queue_owed_kept (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {o : Owed}
    {r : Bool × Tcp M Bf Rn Rw Ow}
    (h : Tcp.queue_owed mem s o = ok r) (sends : PlainHost mem s₁ → PlainSend o.tos o.hop_limit) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ r.2 := by
  have resets := queue_owed_resets laws h
  have stays := fun quiet => (hq.stays quiet).trans (TcpEffect.QueueStays.of_queued h)
  obtain ⟨places, _, read, again, back⟩ := laws.owed s.owed
  cases (TcpEffect.queue_owed_effect mem s o r).mp h with
  | full asMut _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans asMut)
    refine ⟨hq.table, { hq.choice with }, (owedPlaces_back laws asMut rfl rfl).trans hq.owed, stays, hq.time,
      fun on => (hq.reset on).imp_right (·.trans resets), fun was =>
        ⟨(hq.plain was).rows, fun reset ⟨nth, below, _, left, held⟩ => ?_⟩⟩
    obtain rfl := Library.ok_inj ((back _ rfl).symm.trans left)
    exact (hq.plain was).owed reset ⟨nth, below, _, read, held⟩
  | @queued _ written _ tail slot _ asMut room sum wrap write grow =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans asMut)
    have length := TcpLayerQueue.update_len write
    have inside : slot.val < places.length := by
      by_contra outside
      unfold Slice.update at write
      rw [show places.val[slot.val]? = none from List.getElem?_eq_none (by simpa [Slice.length] using outside)] at write
      simp at write
    obtain ⟨_, again', rfl⟩ := Library.ok_of_spec (Slice.update_spec places slot o inside)
    obtain rfl := Library.ok_inj (again'.symm.trans write)
    refine ⟨hq.table, { hq.choice with }, (owedPlaces_back laws asMut length rfl).trans hq.owed, stays, hq.time,
      fun on => (hq.reset on).imp_right (·.trans resets), fun was =>
        ⟨(hq.plain was).rows, fun reset ⟨k, lt, _, left, held⟩ => ?_⟩⟩
    obtain rfl := Library.ok_inj ((back _ length).symm.trans left)
    have len := TcpLayerArrive.add_ok _ _ _ grow
    have same : (Slice.set places slot o).length = places.length := by simp
    rw [ringAt, same, Slice.set_val_eq, List.getElem?_set] at held
    split at held
    · exact Option.some.inj held ▸ sends was
    next other =>
    refine (hq.plain was).owed reset ⟨k, lt_of_le_of_ne (by scalar_tac) fun last => other ?_, _, read, held⟩
    have total := TcpLayerArrive.add_ok _ _ _ sum
    rw [last, ← total]
    unfold TcpEffect.wrapAt at wrap
    split at wrap
    · have := TcpLayerArrive.sub_ok _ _ _ wrap
      rw [Nat.mod_eq_sub_mod (by scalar_tac), Nat.mod_eq_of_lt] <;> scalar_tac
    · obtain rfl := Library.ok_inj wrap
      exact (Nat.mod_eq_of_lt inside).symm

theorem owe_with_ts_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}
    {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsP : Bool} {tsV tsE : U32}
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsP tsV tsE = ok s') (sends : PlainHost mem s₁ → PlainSend tos hop)
    (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  rcases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop tsP tsV tsE s').mp h with
    _ | _ | ⟨_, q⟩ | ⟨_, q⟩
  · exact hq
  · exact hq.of_frame (.refl _)
  · exact queue_owed_kept laws ((TcpEffect.queue_owed_effect mem _ _ _).mpr q) sends hq
  · exact queue_owed_kept laws ((TcpEffect.queue_owed_effect mem _ _ _).mpr q) sends (hq.of_frame (.refl _))

theorem flush_row_reset_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (h : Tcp.flush_row_reset mem s at_ = ok s') (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s').mp h with
  | vacant slot => exact hq.of_frame (.none laws slot)
  | quiet slot _ => exact hq.of_frame (.some laws slot (.same rfl rfl rfl))
  | owed slot owedReset owe =>
    exact owe_with_ts_kept laws owe (fun was => by simpa only [owedReset, PlainReset] using ((hq.plain was).slot laws slot).reset)
      (hq.of_frame (.some laws slot ⟨rfl, .same rfl rfl, fun plain => { plain with reset := .none_ }, rfl, .same rfl⟩))

/-- Setting the marks of replies keeps the host. -/
private theorem owed_go_first_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}
    (h : Tcp.owed_go_first mem s ends = ok s') (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  have stays := TcpEffect.QueueStays.of_marked h
  obtain ⟨owed, rfl, ⟨same, -⟩⟩ := TcpEffect.owed_go_first_marks (owedLaw laws) h
  have items (nth other) : OwedNth mem { s with owed } nth other ↔ OwedNth mem s nth other := by
    rw [owedNth_iff (owedLaw laws), owedNth_iff (owedLaw laws)]
    exact iff_of_eq (congrArg (· = _) (same.places _ _))
  refine ⟨hq.table, { hq.choice with }, ?_, fun quiet => (hq.stays quiet).trans stays, hq.time, fun on =>
    (hq.reset on).imp_right (·.trans ?_), fun was =>
    ⟨(hq.plain was).rows, fun reset ⟨nth, below, held⟩ => (hq.plain was).owed reset ⟨nth, below, (items nth reset).mp held⟩⟩⟩
  · rw [← hq.owed, owedPlaces_of_eq mem ((owedLaw laws).as_ref _), owedPlaces_of_eq mem ((owedLaw laws).as_ref _), same.length]
  · refine .of_places (TcpEffect.chosenOwed_congr rfl rfl) fun stands => ⟨.of_ring (lw := owedLaw laws) ?_ stands.chosen,
      fun nth _ owed => items nth owed⟩
    have ring := stands.ring (owedLaw laws)
    exact ⟨same.length.symm ▸ ring.start_lt, same.length.symm ▸ ring.len_le⟩

theorem flush_resets_first_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {ends : conn.Ends}
    {opens : Bool} (h : Tcp.flush_resets_first mem s at_ ends opens = ok s')
    (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' :=
  TcpEffect.flush_resets_first_induct (P := HostKept mem scope s₁) h (flush_row_reset_kept laws) (owed_go_first_kept laws) hq

theorem step_clock_kept {s s' : Tcp M Bf Rn Rw Ow} {now t : U64}
    (h : Tcp.step_clock mem s now = ok (t, s')) (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq] at h
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
  exact hq.of_frame (.refl _)

/-- The time that `step_clock` answers is no earlier than one before `effNow`, and is the clock. -/
theorem step_clock_within {s s' : Tcp M Bf Rn Rw Ow} {now eff : U64}
    (h : Tcp.step_clock mem s now = ok (eff, s')) (from_ : scope.start ≤ (TcpLayerStepClock.effNow s now).val) :
    scope.start ≤ eff.val ∧ eff.val ≤ s'.clock.val := by
  obtain ⟨rfl, rfl⟩ := TcpLayerStepClock.step_clock_ok mem h
  exact ⟨from_, le_rfl⟩

end TcpLayerNoHangs
