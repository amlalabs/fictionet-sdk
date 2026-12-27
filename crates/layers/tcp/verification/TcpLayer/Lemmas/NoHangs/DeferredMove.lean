import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.NoHangs.Deferred.SilentParts
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.NoHangs.Deferred.ResetFresh
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts

/-! # `deferred` lowers `nhSilent` from the prepared state

`deferred_move_silent_lt_of_below`: from the state `prepare` left, when the
segment it offered is a row's, or a reset with the time the move runs at
(`effNow s₁ now`) below the clock's ceiling, `deferred` lowers
`nhSilent now`: the row's deferral bit (or the owed head's, not already set:
`prepare_reset_fresh_at`) falls with the mark set at the time the moves run
(`deferred_at` = `effAt now`), and the mark stops its timers but the idle one (`tickingAt`,
the due timeout's part); the other rows' marks, now read as holding, raise
nothing. The row's bit falls because a row `prepare` offers owes
(`prepare_row_deferred_facts`) or is not marked. At the ceiling `deferred`
drops the reset as `unsent` does, proved with `unsent`'s lemmas.
Native check: `no_hangs.rs` (`check_from_prepared`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerTopTimersBurst
open TcpLayerTopTimersChosen (deferRow)
open TcpLayerStepClock (effNow effNow_val stepped stepped_eq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A host whose clock is the one `step_clock` answers for `s` runs moves at
`now` at the time `s` does. -/
theorem effAt_of_effNow_clock {s t : Tcp M Bf Rn Rw Ow} {now : U64} (h : t.clock = effNow s now) :
    effAt now t = effAt now s := by
  rw [effAt_eq, effAt_eq, effNow_val, effNow_val, h, effNow_val]
  omega

theorem deferred_move_silent_lt_of_below {s s₁ s' : Tcp M Bf Rn Rw Ow}
    {l es : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hmove : (tcpTakes mem).LayerInst.deferred s₁ now = ok s')
    (below : s₁.prepared = .Reset → (effNow s₁ now).val < seq.FAR.val - 1) :
    nhSilent mem now s' < nhSilent mem now s₁ := by
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  obtain ⟨_, _, chosen, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s₁ now
    (some len) count hcnt rel.clock_inv.clock_lt_far hcl
  change Tcp.deferred_chosen mem s₁ now = ok s' at hmove
  have heffv : (effNow s₁ now).val = effAt now s₁ := (effAt_eq now s₁).symm
  rcases chosen len rfl with hreset | ⟨ridx, _, hp, _⟩
  · -- The owed head reset, not already deferred: its bit falls.
    obtain ⟨hpos, _, _⟩ := TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws s s₁ now len
      count hcnt hcl hreset
    have fresh := prepare_reset_fresh_at rel hprep hreset (below hreset)
    rw [TcpLayerTopTimersChosen.deferred_chosen_reset mem s₁ now hreset (below hreset), stepped_eq,
      ok.injEq] at hmove
    have heff : effAt now s' = effAt now s₁ := effAt_of_effNow_clock (by rw [← hmove])
    have hrows : s'.rows = s₁.rows := by rw [← hmove]
    have hmarks : marksAt (effAt now s') s' = true := by
      unfold marksAt
      rw [heff, ← hmove]
      simp only [decide_eq_true_eq]
      exact heffv
    apply nhSilent_lt_of_head mem now (by rw [← hmove])
    · refine ⟨hpos, fun hdef => (And.right hdef) ?_⟩
      rw [← UScalar.val_and, fresh]
      rfl
    · rw [heff, ← hmove]
      exact ⟨heffv, owed_bit_or _⟩
    · rw [hmarks, hrows, heff]
      exact sumRows_le_of_le mem _ _ _ (fun r => rowSilent_marked_le _ _ r)
  · -- A row's segment: the row's bit falls, its mark leaves only its idle timer.
    obtain ⟨_, c, ⟨n, hcnt1, hlt, hc⟩, _, _, _, howes⟩ :=
      TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts rel.toRel hprep hp
    obtain ⟨armed, arm, armFields⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c s₁.built.plan (effNow s₁ now)
    obtain ⟨t', turn', hdef_eq, hcnt', _, hread⟩ :=
      TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s₁ now ridx c armed n hp hcnt1 hlt hc arm
    rw [hdef_eq, stepped_eq, ok.injEq] at hmove
    have heff : effAt now s' = effAt now s₁ := effAt_of_effNow_clock (by rw [← hmove])
    have hmarks : marksAt (effAt now s') s' = true := by
      unfold marksAt
      rw [heff, ← hmove]
      simp only [decide_eq_true_eq]
      exact heffv
    have shape : ArmedOf (effNow s₁ now) c armed := by
      rcases armFields with same | ⟨una, far, _, _, eq, _, _⟩
      · exact Or.inl same
      · refine Or.inr ⟨una, far, _, _, ?_, ?_, ?_, ?_, eq⟩ <;> rfl
    have slot₁ : SlotSome mem s₁ ridx c := ⟨n, hcnt1, hlt, hc⟩
    obtain ⟨_, _, hRows₁, hNb₁, _⟩ := nextRel.toRel.witness
    have hidle := deferRow_idle (.of_inv hNb₁ slot₁)
      (.of_slot hRows₁ slot₁)
      (TcpLayerStepClock.effNow_lt_far s₁ now nextRel.clock_inv.clock_lt_far) shape
    rw [heffv] at hidle
    have hfall := rowSilent_deferRow_lt (effAt now s₁) c armed shape hidle (Or.inl howes)
    have hupd := sumRows_update mem s₁.rows t' (rowSilent (effAt now s₁) true) n ridx c
      (deferRow armed) hcnt1 hcnt' hlt hc (by rw [hread]; simp)
      (fun j hj => by rw [hread]; simp [hj])
    have hmono := sumRows_le_of_le mem s₁.rows _ _
      (fun r => rowSilent_marked_le (effAt now s₁) (marksAt (effAt now s₁) s₁) r)
    apply nhSilent_lt_of_rows mem now (by rw [← hmove])
    · intro ⟨pos, notDeferred⟩
      refine ⟨by rw [← hmove] at pos; exact pos, fun hdef => notDeferred ?_⟩
      rw [heff, ← hmove]
      exact And.intro heffv (owed_bit_or_rows _ (And.right hdef))
    · rw [hmarks, heff, ← hmove]
      change sumRows mem t' (rowSilent (effAt now s₁) true) < _
      omega

end TcpLayerNoHangs
