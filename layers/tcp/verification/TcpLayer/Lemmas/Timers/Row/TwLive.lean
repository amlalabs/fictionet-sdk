import TcpLayer.Lemmas.Timers.Tick.TwLive
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Progress
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.RetransAllowed
/-! # The prepared row is live in TIME-WAIT (`TcpLayerTopTimersRowTwLive`)

`Layer.prepare` (lib.rs `choose_len` -> `offer`) answers with a row only after
the row was ticked at the prepare's clock `eff` (`offer_after_tick`), unless its
wake lies past `eff` (`wake <= time_wait`, so the 2 MSL deadline does too) or the
row is deferred (`tick_if_not_deferred` skips it; then `deferred_at = eff`
and `deferred_tw_live` covers it). A tick leaves no expired TIME-WAIT row
(`tick_tw_live`), and `plan_row` keeps the state, the deadline and `tw_at_far`.
So the prepared row is `TwLive` at the prepare's clock.

* `RowTw eff r`: what the walk reads of each row of the loop-start state.
* `offer_tw_live`: one offer.
* `choose_len_loop0_tw`, `choose_rows_cold_loop_tw`: the walks, rows not yet
  visited unchanged (`UnvisitedSame`, cyclic distance `cycDist`).
* `prepare_row_tw_live_of`: the prepare, from `RowTw` of every row after the
  clock step and `maybe_clear_deferred`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offerTail offer_reset_facts offer_none_facts cycDist
  settle_listen_facts choose_len_loop1_eq_loop0 choose_len_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)
open TcpLayerTopTimersTickTwLive (TwLive)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowTwLive

/-- `c` keeps the state, the 2 MSL deadline and `tw_at_far` of `r`. -/
def TwKeep {B E : Type} (c r : conn.Conn B E) : Prop :=
  c.incarnation.state = r.incarnation.state ∧
    c.incarnation.timers.time_wait = r.incarnation.timers.time_wait ∧
    c.incarnation.tw_at_far = r.incarnation.tw_at_far

theorem TwKeep.live {B E : Type} {now : U64} {c r : conn.Conn B E} (k : TwKeep c r)
    (h : TwLive now r) : TwLive now c := by
  intro hs
  obtain ⟨k1, k2, k3⟩ := k
  rw [k2, k3]
  exact h (k1 ▸ hs)

/-- `plan_row` keeps the state, the 2 MSL deadline and `tw_at_far`. -/
theorem plan_row_keep {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (hflags : flags ≠ 0#u8) :
    TwKeep after row := by
  unfold plan_row at run
  obtain ⟨b, hb, run⟩ := bind_ok_inv run
  obtain ⟨selected, hsel, run⟩ := bind_ok_inv run
  have selectedKeep : TwKeep selected row := by
    cases b with
    | true =>
      simp only [↓reduceIte] at hsel
      obtain ⟨_, _, seated, hSeatRun, _, _, _, _, _, hSeatEq⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec bR bM eR eM row key now
      rw [hSeatRun] at hsel
      obtain rfl := ok_inj hsel
      rw [hSeatEq]
      exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsel
      obtain rfl := ok_inj hsel
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨plan, planned, run⟩ := bind_ok_inv run
  cases plan with
  | Nothing =>
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj run)
    exact (hflags rfl).elim
  | Held =>
    obtain ⟨_, _, finished⟩ := bind_ok_inv run
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
    exact (hflags rfl).elim
  | Segment plan =>
    dsimp only at run
    by_cases hasText : plan.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at run
      let restarted := selected
      have unchanged : restarted = selected := rfl
      rw [← unchanged] at run
      have restartedKeep : TwKeep restarted row := selectedKeep
    case' pos =>
      rw [ite_eq_left hasText] at run
      obtain ⟨idle, _, run⟩ := bind_ok_inv run
      obtain ⟨rto, _, run⟩ := bind_ok_inv run
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at run
        let restarted := selected
        have unchanged : restarted = selected := rfl
        rw [← unchanged] at run
        have restartedKeep : TwKeep restarted row := selectedKeep
      case' pos =>
        rw [ite_eq_left idleDue] at run
        obtain ⟨⟨again, restarted⟩, restartRun, run⟩ := bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have restartedKeep : TwKeep restarted row := by
          unfold output.Conn.restart_after_idle at restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨⟨_, _⟩, _, restartRun⟩ := bind_ok_inv restartRun
          simp only [uncurry_apply_pair] at restartRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj restartRun)
          exact selectedKeep
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at run
        case' pos =>
          rw [ite_eq_left retry] at run
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj run)
          exact restartedKeep
    all_goals
      have builtFacts (current : conn.Conn B E) (clock : U64) (keep : TwKeep current row)
          (chosen : output.Plan)
          (builtRun : (do
            let output ← output.Conn.build bR bM eR eM { current with now := clock } chosen
            match output with
            | none => ok (0#u8, { current with now := clock }, built)
            | some out => ok (1#u8, { current with now := clock }, out)) =
              ok (flags, after, built')) : TwKeep after row := by
        obtain ⟨output, _, finished⟩ := bind_ok_inv builtRun
        cases output with
        | none =>
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
          exact (hflags rfl).elim
        | some output =>
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
          exact keep
      split at run
      · simp only [lift, bind_ok] at run
        split at run
        · obtain ⟨⟨allow, checked⟩, checkedRun, run⟩ := bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨actualAllow, actual, actualRun, denied, allowed⟩ :=
            TcpLayerRetransAllowed.retransmission_allowed_spec bR bM eR eM restarted plan.flags now
          obtain ⟨sameAllow, sameRow⟩ := Prod.mk.inj (ok_inj (actualRun.symm.trans checkedRun))
          subst actualAllow
          subst actual
          have checkedKeep : TwKeep checked row := by
            cases allow with
            | false => rw [(denied rfl).2]; exact restartedKeep
            | true => rw [(allowed rfl).1]; exact restartedKeep
          cases allow with
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨clock, _, finished⟩ := bind_ok_inv run
            exact builtFacts checked clock checkedKeep plan finished
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨_, _, finished⟩ := bind_ok_inv run
            obtain ⟨timers, htimers, finished⟩ := bind_ok_inv finished
            obtain ⟨ack, _, finished⟩ := bind_ok_inv finished
            have timersKeep : timers.time_wait = checked.incarnation.timers.time_wait := by
              split at htimers
              · obtain ⟨w, hw, _⟩ := TcpLayerTopCloseArriveAckSpec.timers_settle_spec
                  { checked.incarnation.timers with persist := seq.FAR }
                rw [hw] at htimers; obtain rfl := ok_inj htimers; rfl
              · obtain rfl := ok_inj htimers; rfl
            cases ack with
            | none =>
              obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
              exact (hflags rfl).elim
            | some ack =>
              obtain ⟨clock, _, finished⟩ := bind_ok_inv finished
              exact builtFacts { checked with incarnation.timers := timers } clock
                ⟨checkedKeep.1, timersKeep.trans checkedKeep.2.1, checkedKeep.2.2⟩ ack finished
        · obtain ⟨clock, _, finished⟩ := bind_ok_inv run
          exact builtFacts restarted clock restartedKeep plan finished
      · obtain ⟨clock, _, finished⟩ := bind_ok_inv run
        exact builtFacts restarted clock restartedKeep plan finished

/-- What the walk reads of a row of the loop-start state at the prepare's clock
`eff`: TIME-WAIT has its wake no later than its deadline (`timers_wake_eq`), a
deferred row is live at `eff` (`deferred_tw_live`, with `deferred_at = eff` after
`maybe_clear_deferred`), and a tick at `eff` leaves no expired TIME-WAIT row. -/
def RowTw {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (eff : U64) (r : conn.Conn B E) : Prop :=
  (r.incarnation.state = .TimeWait →
    r.incarnation.timers.wake.val ≤ r.incarnation.timers.time_wait.val) ∧
  ((r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → TwLive eff r) ∧
  ((r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    TcpLayerTier1.offerWakeActive r = true → r.incarnation.timers.wake.val ≤ eff.val →
    (∃ r1, output.Conn.tick bR bM eR eM r eff = ok r1) ∧
    ∀ r1, output.Conn.tick bR bM eR eM r eff = ok r1 → TwLive eff r1)

section Walk

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `tick_if_not_deferred`: a deferred row comes back as it was; otherwise the row is
ticked, and the relisten flag means the tick left it in LISTEN. -/
private theorem tick_if_not_deferred_cases {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row1 : conn.Conn B E) (now : U64) (rep adv rl : Bool)
    (hex : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      ∃ r1, output.Conn.tick bR bM eR eM row now = ok r1)
    (h : tick_if_not_deferred bR bM eR eM row now = ok ((rep, adv, rl), row1)) :
    ((row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row1 = row ∧ rl = false) ∨
    ((row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      output.Conn.tick bR bM eR eM row now = ok row1 ∧
      (rl = true → row1.incarnation.state = .Listen)) := by
  have hval : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED).val =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := rfl
  by_cases hb : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  · right
    obtain ⟨row1', htk⟩ := hex hb
    obtain ⟨_, h2⟩ := TcpLayerTopTimersTickRto.tick_if_not_deferred_spec bR bM eR eM row now
      (fun _ => ⟨row1', htk⟩)
    obtain ⟨r1, hr1, heq⟩ := h2 hb
    rw [heq] at h
    obtain ⟨hflags, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨hb, hr1, fun hrl => ?_⟩
    have hl := (Prod.mk.inj (Prod.mk.inj hflags).2).2
    rw [hrl] at hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact hl.2
  · left
    obtain ⟨h1, _⟩ := TcpLayerTopTimersTickRto.tick_if_not_deferred_spec bR bM eR eM row now
      (fun h0 => absurd h0 hb)
    rw [h1 hb] at h
    obtain ⟨hflags, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨hb, rfl, ((Prod.mk.inj (Prod.mk.inj hflags).2).2).symm⟩

private theorem plan_again_ne : PLAN_AGAIN ≠ 0#u8 := by unfold PLAN_AGAIN; decide

private theorem one_ne : (1#u8 : U8) ≠ 0#u8 := by decide

private def offerReplanLocal (s : Tcp M Bf Rn Rw Ow) (eff : U64)
    (row : conn.Conn Bf Rn) (built : output.Built) (flags : U8) :
    Result (output.Built × conn.Conn Bf Rn × U8) :=
  if flags = PLAN_AGAIN then do
    let (nextFlags, next, nextBuilt) ←
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key built eff
    ok (nextBuilt, next, nextFlags)
  else ok (built, row, flags)

/-- `offerTail` keeps the state, the deadline and `tw_at_far` of the row it plans. -/
private theorem offerTail_keep
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (some len, s1)) :
    s1.prepared = Prepared.Reset ∨ (s1.prepared = Prepared.Row at_ ∧ s1.clock = effNow s now ∧
    ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
      TwKeep c row) := by
  unfold offerTail at h
  cases howes : row.owes with
  | false =>
    simp only [howes, Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | true =>
    simp only [howes, ↓reduceIte] at h
    obtain ⟨⟨r, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i, eff⟩, hi, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hiv : i = effNow s now := by
        unfold effNow; split at hi <;> (rename_i hc; simp only [hc, ↓reduceIte]; exact (Prod.mk.inj (ok_inj hi)).1.symm)
      obtain ⟨⟨res, c, b3⟩, planned, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨b4, selected, flags⟩, replanned, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      by_cases hfl : (flags != 1#u8) = true
      · simp only [hfl, ↓reduceIte] at h
        cases (Prod.mk.inj (ok_inj h)).1
      · have hfl_f : (flags != 1#u8) = false := Bool.eq_false_iff.mpr hfl
        have hfl1 : flags = 1#u8 := by
          have : ¬ (flags ≠ 1#u8) := fun hn => hfl (bne_iff_ne.mpr hn)
          exact Classical.not_not.mp this
        simp only [hfl_f, Bool.false_eq_true, ↓reduceIte] at h
        have hsel : TwKeep selected row := by
          change offerReplanLocal mem s eff c b3 res = ok (b4, selected, flags) at replanned
          unfold offerReplanLocal at replanned
          split at replanned
          · rename_i hres
            obtain ⟨⟨code, cand, packet⟩, second, result⟩ := bind_ok_inv replanned
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj result)
            have k1 := plan_row_keep mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ _ _ _ _ _ planned (by rw [hres]; exact plan_again_ne)
            have k2 := plan_row_keep mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ _ _ _ _ _ second (by rw [hfl1]; exact one_ne)
            exact ⟨k2.1.trans k1.1, k2.2.1.trans k1.2.1, k2.2.2.trans k1.2.2⟩
          · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj replanned)
            have k1 := plan_row_keep mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ _ _ _ _ _ planned (by rw [hfl1]; exact one_ne)
            exact ⟨k1.1, k1.2.1, k1.2.2⟩
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨_, hread1⟩ := hRows.2.1 s.rows at_ row back hmut selected
        refine Or.inr ⟨rfl, hiv, selected, ?_, hsel⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some selected)) at_ = ok (some selected)
        rw [hread1 at_]; simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, _, h4, _⟩ := offer_reset_facts mem hRows _ s1 at_ now (some len) h
      exact Or.inl (h4 len rfl)

/-- **One offer.** The row `offer` prepares at `at_` is live at `eff` when the row
it read satisfies `RowTw eff`. -/
theorem offer_tw_live
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (asked eff : U64) (len : Usize) (r : conn.Conn Bf Rn)
    (heff : effNow s asked = eff)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r))
    (hr : RowTw mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst eff r)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt asked) = ok (some len, s1)) :
    s1.prepared = Prepared.Reset ∨ (s1.prepared = Prepared.Row at_ ∧ s1.clock = eff ∧
    ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧ TwLive eff c) := by
  have hcall := TcpLayerStepClock.clockAt_val asked
  have hasked : (TcpLayerStepClock.clockAt asked).val ≤ eff.val := by rw [← heff, effNow_val]; omega
  have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  obtain ⟨hwt, hdef, htk⟩ := hr
  by_cases hwf : TcpLayerTier1.offerWakeActive r = true
  · simp only [hwf, ↓reduceIte] at h
    obtain ⟨e2, he2, h⟩ := bind_ok_inv h
    have he2v : e2 = eff := by
      rw [← heff]
      apply UScalar.eq_of_val_eq
      rw [effNow_val]
      split at he2
      · rename_i hlt; have hv := ok_inj he2; subst hv
        have : (TcpLayerStepClock.clockAt asked).val < s.clock.val := hlt; omega
      · rename_i hge; obtain rfl := ok_inj he2
        have : ¬ (TcpLayerStepClock.clockAt asked).val < s.clock.val := hge; omega
    subst he2v
    by_cases hle : r.timers.wake <= e2
    · simp only [hle, ↓reduceIte] at h
      have hlev : r.incarnation.timers.wake.val ≤ e2.val := hle
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ r back0 hmut0 r
      unfold Tcp.offer_after_tick at h
      obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 (back0 (some r)) at_
      rw [hread0 at_] at hrow1; simp only [↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      rw [hmut1, bind_ok] at h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨⟨rep, adv, rl⟩, row1⟩, htk1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hlive1 : TwLive e2 row1 ∧ (rl = true → row1.incarnation.state = .Listen) := by
        rcases tick_if_not_deferred_cases _ _ _ _ r row1 e2 rep adv rl
            (fun hb => (htk hb hwf hlev).1) htk1 with ⟨hb, rfl, rfl⟩ | ⟨hb, ht, hl⟩
        · exact ⟨hdef hb, fun h0 => by cases h0⟩
        · exact ⟨(htk hb hwf hlev).2 _ ht, hl⟩
      obtain ⟨⟨t1, b⟩, ht1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have htb : t1 = back1 (some row1) := by
        split at ht1 <;> exact (Prod.mk.inj (ok_inj ht1)).1.symm
      subst htb
      obtain ⟨b1, _, h⟩ := bind_ok_inv h
      obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
      obtain ⟨_, hread1⟩ := hRows.2.1 (back0 (some r)) at_ r back1 hmut1 row1
      have hat1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row1)) at_ =
          ok (some row1) := by rw [hread1 at_]; simp
      have hX : self1.clock = e2 ∧ ∃ X, mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows at_ = ok (some X) ∧
          TwLive e2 X := by
        split at hself1
        · rename_i hrl
          obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
          simp only [uncurry_apply_pair] at hself1
          obtain rfl := ok_inj hself1
          obtain ⟨hs2, _, _, hat2⟩ := settle_listen_facts mem hRows _ _ at_ _ hset
          have hc2 : self2.clock = e2 := by rw [hs2]
          rcases hat2 with hsame | ⟨r0, r1, hr0, hcl, hr1⟩
          · exact ⟨hc2, row1, hsame.trans hat1, hlive1.1⟩
          · refine ⟨hc2, r1, hr1, fun hs => ?_⟩
            exfalso
            obtain ⟨_, _, _, hc', hshape⟩ := TcpLayerTopTimersTickRow.close_row_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst r0
            rw [hcl] at hc'; obtain rfl := ok_inj hc'
            rw [hshape.1] at hs; cases hs
        · obtain rfl := ok_inj hself1
          exact ⟨rfl, row1, hat1, hlive1.1⟩
      obtain ⟨hXc, X, hXr, hXl⟩ := hX
      have heffX : effNow self1 asked = e2 := by
        apply UScalar.eq_of_val_eq; rw [effNow_val, hXc]; omega
      obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
      rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
      rw [hXr] at hrow2; obtain rfl := ok_inj hrow2
      rcases offerTail_keep mem hRows self1 s1 at_ asked len X back2 hmut2 h with hres | ⟨hp, hcl1, c, hc, hk⟩
      · exact Or.inl hres
      · exact Or.inr ⟨hp, hcl1.trans heffX, c, hc, hk.live hXl⟩
    · simp only [hle, ↓reduceIte] at h
      have hlt : e2.val < r.incarnation.timers.wake.val := by
        have : ¬ r.incarnation.timers.wake.val ≤ e2.val := hle
        omega
      rcases offerTail_keep mem hRows s s1 at_ asked len r back0 hmut0 h with hres | ⟨hp, hcl1, c, hc, hk⟩
      · exact Or.inl hres
      · exact Or.inr ⟨hp, hcl1.trans heff, c, hc, hk.live (fun htw => Or.inl (Nat.lt_of_lt_of_le hlt (hwt htw)))⟩
  · simp only [hwf, ↓reduceIte] at h
    rcases offerTail_keep mem hRows s s1 at_ asked len r back0 hmut0 h with hres | ⟨hp, hcl1, c, hc, hk⟩
    · exact Or.inl hres
    refine Or.inr ⟨hp, hcl1.trans heff, c, hc, hk.live (fun htw => Or.inr ?_)⟩
    have hwf' := hwf
    simp only [TcpLayerTier1.offerWakeActive, htw, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_true, not_or] at hwf'
    obtain ⟨hw1, hw2⟩ := hwf'
    have hwv : seq.FAR.val ≤ r.incarnation.timers.wake.val := by
      have : ¬ r.incarnation.timers.wake.val < seq.FAR.val := hw1
      omega
    have htwv := hwt htw
    have htwle : r.incarnation.timers.time_wait.val ≤ 18446744073709551615 := by scalar_tac
    refine ⟨UScalar.eq_of_val_eq (by omega), ?_⟩
    cases hf : r.incarnation.tw_at_far
    · rfl
    · exact absurd hf hw2

/-- The rows not yet visited (cyclic distance from `at_` below `count - seen`)
satisfy `RowTw eff`. -/
private def UnvisitedTw (s : Tcp M Bf Rn Rw Ow) (eff : U64) (count at_ seen : Usize) : Prop :=
  ∀ j r, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r) →
    RowTw mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst eff r

private theorem cycDist_step_tw (count at_ at1 j0 : Nat)
    (hat : at_ < count) (hj0 : j0 < count) (hne : j0 ≠ at_)
    (hat1 : at1 = if at_ + 1 = count then 0 else at_ + 1) :
    at1 < count ∧ cycDist count at1 j0 + 1 = cycDist count at_ j0 := by
  unfold cycDist; split at hat1 <;> (subst hat1; split <;> split <;> omega)

private theorem unvisitedTw_step
    {s s1 : Tcp M Bf Rn Rw Ow} {eff : U64} {count at_ at1 seen seen1 : Usize}
    (hlt : seen.val < count.val) (hat : at_.val < count.val)
    (hseen1 : seen1.val = seen.val + 1) (hat1 : at1.val = at_.val + 1)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (huv : UnvisitedTw mem s eff count at_ seen) :
    let nextAt : Usize := if at1 = count then 0#usize else at1
    nextAt.val < count.val ∧ UnvisitedTw mem s1 eff count nextAt seen1 := by
  intro nextAt
  have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
    dsimp [nextAt]; split
    · rename_i heq; have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
      simp [h1]
    · rename_i hne1; have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
      simp [h1, hat1]
  refine ⟨by rw [hnv]; split <;> omega, fun j row hj hdist hrow1 => ?_⟩
  have hne : j ≠ at_ := by
    intro heq; subst heq
    have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
      unfold cycDist; rw [hnv]; split <;> (split <;> omega)
    omega
  have hrow0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) := by
    rw [← hother j hne]; exact hrow1
  have hne_v : j.val ≠ at_.val := fun hv => hne (UScalar.eq_of_val_eq hv)
  have ⟨_, hds⟩ := cycDist_step_tw count.val at_.val nextAt.val j.val hat hj hne_v hnv
  exact huv j row hj (by omega) hrow0

private theorem effNow_between_tw (s s1 : Tcp M Bf Rn Rw Ow) (now : U64)
    (h1 : s.clock.val ≤ s1.clock.val) (h2 : s1.clock.val ≤ max s.clock.val (callTime now)) :
    effNow s1 now = effNow s now := by
  apply UScalar.eq_of_val_eq
  rw [effNow_val, effNow_val]
  omega

/-- The row the walk visits at `at_` was not visited before (cyclic distance 0). -/
private theorem visit_rowTw {s : Tcp M Bf Rn Rw Ow} {eff : U64} {count at_ seen : Usize}
    (hlt : seen.val < count.val) (hat : at_.val < count.val)
    (huv : UnvisitedTw mem s eff count at_ seen) (r : conn.Conn Bf Rn)
    (hr : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r)) :
    RowTw mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst eff r :=
  huv at_ r hat (by unfold cycDist; simp; omega) hr

private theorem choose_len_loop0_tw
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) (eff : U64) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option Usize),
      count.val - seen.val ≤ fuel →
      (seen.val < count.val → at_.val < count.val) →
      effNow s now = eff →
      UnvisitedTw mem s eff count at_ seen →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      ∀ ridx, s1.prepared = Prepared.Row ridx → s1.clock = eff ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
          TwLive eff c := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o _ _ _ _ hloop ridx hprep
    rw [Tcp.choose_len_loop0] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    cases hprep
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hat heff huv hloop ridx hprep
    rw [Tcp.choose_len_loop0] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      have hat_lt : at_.val < count.val := hat hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | some len0 =>
        obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj hloop)
        subst hs_eq
        obtain ⟨o0', back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
        cases o0' with
        | none =>
          exfalso
          unfold Tcp.offer at hoff
          simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at hoff
          rw [hmut0, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
          cases (Prod.mk.inj (ok_inj hoff)).1
        | some r =>
          rcases offer_tw_live mem hRows s _ at_ now eff len0 r heff hrow0
              (visit_rowTw mem hlt hat_lt huv r hrow0) hoff with hres | ⟨hpr, hcl2, c, hc, hl⟩
          · rw [hprep] at hres; cases hres
          · rw [hprep] at hpr; obtain rfl := Prepared.Row.inj hpr
            exact ⟨hcl2, c, hc, hl⟩
      | none =>
        obtain ⟨hclk1, hclk2, _, _, _, _, _, hother, _⟩ :=
          offer_none_facts mem hRows s s2 at_ now hoff
        have heff2 : effNow s2 now = eff := (effNow_between_tw s s2 now hclk1 hclk2).trans heff
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext, huv2⟩ := unvisitedTw_step mem hlt hat_lt hseen1v hat1v hother huv
        split at hloop
        · rename_i heq
          have huv2' : UnvisitedTw mem s2 eff count 0#usize seen1 := by
            have : (if at1 = count then (0#usize : Usize) else at1) = 0#usize := by simp [heq]
            rw [this] at huv2; exact huv2
          exact ih s2 s1 now count 0#usize seen1 o (by omega) (fun _ => by
            have : (if at1 = count then (0#usize : Usize) else at1) = 0#usize := by simp [heq]
            rw [this] at hnext; exact hnext) heff2 huv2' hloop ridx hprep
        · rename_i hne_cnt
          have hsel : (if at1 = count then (0#usize : Usize) else at1) = at1 := by simp [hne_cnt]
          rw [hsel] at huv2 hnext
          exact ih s2 s1 now count at1 seen1 o (by omega) (fun _ => hnext) heff2 huv2 hloop ridx hprep
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      cases hprep

private theorem choose_rows_cold_loop_tw
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) (eff : U64) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      (seen.val < count.val → at_.val < count.val) →
      effNow s now = eff →
      UnvisitedTw mem s eff count at_ seen →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      ∀ ridx len, o = some (ridx, len) → s1.clock = eff ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
          TwLive eff c := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o _ _ _ _ hloop ridx len ho
    rw [Tcp.choose_rows_cold_loop] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨hnone, _⟩ := Prod.mk.inj (ok_inj hloop)
    rw [← hnone] at ho; cases ho
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hat heff huv hloop ridx len ho
    rw [Tcp.choose_rows_cold_loop] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      have hat_lt : at_.val < count.val := hat hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | some len0 =>
        obtain ⟨o0', back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
        cases o0' with
        | none =>
          exfalso
          unfold Tcp.offer at hoff
          simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at hoff
          rw [hmut0, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
          cases (Prod.mk.inj (ok_inj hoff)).1
        | some r =>
          rcases offer_tw_live mem hRows s _ at_ now eff len0 r heff hrow0
              (visit_rowTw mem hlt hat_lt huv r hrow0) hoff with hres | ⟨hpr, hcl2, c, hc, hl⟩
          · simp only [hres] at hloop
            obtain ⟨hnone, _⟩ := Prod.mk.inj (ok_inj hloop)
            rw [← hnone] at ho; cases ho
          · simp only [hpr] at hloop
            obtain ⟨hsome, rfl⟩ := Prod.mk.inj (ok_inj hloop)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hsome.trans ho))
            exact ⟨hcl2, c, hc, hl⟩
      | none =>
        obtain ⟨hclk1, hclk2, _, _, _, _, _, hother, _⟩ :=
          offer_none_facts mem hRows s s2 at_ now hoff
        have heff2 : effNow s2 now = eff := (effNow_between_tw s s2 now hclk1 hclk2).trans heff
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext, huv2⟩ := unvisitedTw_step mem hlt hat_lt hseen1v hat1v hother huv
        split at hloop
        · rename_i heq
          have huv2' : UnvisitedTw mem s2 eff count 0#usize seen1 := by
            have : (if at1 = count then (0#usize : Usize) else at1) = 0#usize := by simp [heq]
            rw [this] at huv2; exact huv2
          exact ih s2 s1 now count 0#usize seen1 o (by omega) (fun _ => by
            have : (if at1 = count then (0#usize : Usize) else at1) = 0#usize := by simp [heq]
            rw [this] at hnext; exact hnext) heff2 huv2' hloop ridx len ho
        · rename_i hne_cnt
          have hsel : (if at1 = count then (0#usize : Usize) else at1) = at1 := by simp [hne_cnt]
          rw [hsel] at huv2 hnext
          exact ih s2 s1 now count at1 seen1 o (by omega) (fun _ => hnext) heff2 huv2 hloop ridx len ho
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨hnone, _⟩ := Prod.mk.inj (ok_inj hloop)
      rw [← hnone] at ho; cases ho

end Walk

section Main

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowTw` of every row of a host with the invariants, at a clock `eff` at or past
its own, when a deferral is at `eff`. -/
theorem rowTw_of_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h) (eff : U64)
    (hda : s.deferred_mask ≠ 0#u8 → s.deferred_at = eff)
    (j : Usize) (r : conn.Conn Bf Rn) (hslot : SlotSome mem s j r) :
    RowTw mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst eff r := by
  obtain ⟨cs, _, rows, nb, due⟩ := rel.witness
  have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
  refine ⟨fun _ => ?_, fun hbit => ?_, fun hbit hwf hle => ?_⟩
  · have hw := nb.timers_wake_eq j r hslot
    change r.incarnation.timers.wake.val = _ at hw
    rw [hw]
    exact (Nat.min_le_right ..).trans ((Nat.min_le_right ..).trans (Nat.min_le_left ..))
  · intro htw
    have hlive : r.state ≠ .Closed := fun h0 => by
      change r.incarnation.state = _ at h0; rw [h0] at htw; cases htw
    have hd := rel.host_queue.deferred_tw_live j r hslot hlive hbit
    have hm : s.deferred_mask ≠ 0#u8 := fun h0 => by
      apply rel.host_queue.deferred_rows_sync ⟨j, r, hslot, hlive, hbit⟩
      rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
    rw [hda hm] at hd
    exact hd htw
  · have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due hslot
    have due' : TcpLayerTopTimersTickEarly.TickDue r eff := by
      by_cases hw : r.incarnation.timers.wake.val < seq.FAR.val
      · exact Or.inl ⟨hle, hw⟩
      · simp only [TcpLayerTier1.offerWakeActive, Bool.or_eq_true, decide_eq_true_eq,
          Bool.and_eq_true] at hwf
        rcases hwf with hw' | ⟨hf, htw⟩
        · exact absurd hw' hw
        · right
          have hst : r.incarnation.state = .TimeWait := by
            revert htw; cases r.incarnation.state <;> simp
          refine ⟨hst, Or.inr ⟨?_, hf⟩⟩
          have hev : eff.val ≤ 18446744073709551615 := by scalar_tac
          apply UScalar.eq_of_val_eq; omega
    have hft := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv due'
    have prem := TcpLayerTopTimersTickCloseRow.tick_premises inv hft
    refine ⟨TcpLayerTopTimersTickRelCalm.output_tick_exists _ _ _ _ eff inv hft, fun r1 ht => ?_⟩
    refine TcpLayerTopTimersTickTwLive.tick_tw_live _ _ _ _ r r1 eff prem (fun htw => ?_) ht
    have hfr := (rows.slot_wf j r hslot).connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, _, hrm, _⟩ := hfr hft
    exact hrm.tw_retransmit_clear htw

private theorem slotSome_of_count {s : Tcp M Bf Rn Rw Ow} {count : Usize}
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count) {j : Usize}
    {r : conn.Conn Bf Rn} (hj : j.val < count.val)
    (hr : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r)) : SlotSome mem s j r :=
  ⟨count, hcnt, hj, hr⟩

/-- **The walk.** The row `choose_len` prepares is live at `effNow s now`. -/
theorem choose_len_tw {s s1 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h) (now : U64) (o : Option Usize) (count ridx : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hcl : Tcp.choose_len mem s now = ok (o, s1))
    (hprep : s1.prepared = Prepared.Row ridx) :
    s1.clock = effNow s now ∧
    ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
      TwLive (effNow s now) c := by
  have hRows := laws.rows
  unfold Tcp.choose_len at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have relSt := (TcpLayerTopTimersReset.step_clock_rel now rel).1
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_fields : (∃ l2 h2, TcpTopRel mem laws config key s2 l2 h2) ∧ s2.clock = effNow s now ∧
        (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = effNow s now) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok count := by
      by_cases hdm : ((stepped s now).deferred_mask != 0#u8) = true
      · simp only [hdm, ↓reduceIte] at hs2
        unfold Tcp.maybe_clear_deferred at hs2
        by_cases hne : ((stepped s now).deferred_at != effNow s now) = true
        · simp only [hne, ↓reduceIte] at hs2
          obtain ⟨s', hcd, rel'⟩ := TcpLayerTopTimersDeferred.clear_deferred_keeps relSt
          rw [hcd] at hs2; obtain rfl := ok_inj hs2
          obtain ⟨t', ht', hc', _⟩ := clear_deferred_spec mem hRows (stepped s now)
            (fun _ => ⟨count, by rw [hst_rows]; exact hcnt⟩)
          rw [ht'] at hcd; obtain rfl := ok_inj hcd
          exact ⟨⟨_, _, rel'⟩, stepped_clock s now, fun hn => absurd rfl hn,
            hc'.trans (by rw [hst_rows]; exact hcnt)⟩
        · have hne_f : ((stepped s now).deferred_at != effNow s now) = false := Bool.eq_false_iff.mpr hne
          simp only [hne_f, Bool.false_eq_true, ↓reduceIte] at hs2
          obtain rfl := ok_inj hs2
          have heq : (stepped s now).deferred_at = effNow s now := by
            have : ¬ ((stepped s now).deferred_at ≠ effNow s now) := fun h0 => hne (bne_iff_ne.mpr h0)
            exact Classical.not_not.mp this
          exact ⟨⟨_, _, relSt⟩, stepped_clock s now, fun _ => heq, by rw [hst_rows]; exact hcnt⟩
      · have hdm_f : ((stepped s now).deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
        simp only [hdm_f, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain rfl := ok_inj hs2
        have hdm0 : (stepped s now).deferred_mask = 0#u8 := by
          have : ¬ ((stepped s now).deferred_mask ≠ 0#u8) := fun h0 => hdm (bne_iff_ne.mpr h0)
          exact Classical.not_not.mp this
        exact ⟨⟨_, _, relSt⟩, stepped_clock s now, fun hn => absurd hdm0 hn, by rw [hst_rows]; exact hcnt⟩
    obtain ⟨⟨l2, h2, rel2⟩, hs2_clk, hs2_da, hs2_cnt⟩ := hs2_fields
    have huv0 : ∀ at_, UnvisitedTw mem s2 (effNow s now) count at_ 0#usize :=
      fun at_ j r hj _ hr => rowTw_of_rel rel2 (effNow s now) hs2_da j r (slotSome_of_count hs2_cnt hj hr)
    by_cases how : s2.owed_len > 0#usize
    · simp only [how, ↓reduceIte, lift, bind_ok] at hcl
      by_cases hdo : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true
      · simp only [hdo, ↓reduceIte] at hcl
        obtain ⟨⟨oc, s3⟩, hcold, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        unfold Tcp.choose_rows_cold at hcold
        rw [hs2_cnt, bind_ok] at hcold
        obtain ⟨at0, hat0, hcold⟩ := bind_ok_inv hcold
        have hat0_lt : 0 < count.val → at0.val < count.val := by
          intro hpos
          split at hat0
          · rename_i hlt; obtain rfl := ok_inj hat0; exact hlt
          · obtain rfl := ok_inj hat0; exact hpos
        cases oc with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
          cases hts : o1.ts_present with
          | false =>
            simp only [hts, Bool.false_eq_true, ↓reduceIte] at hcl
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            cases hprep
          | true =>
            simp only [hts, ↓reduceIte] at hcl
            obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            cases hprep
        | some p =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          obtain rfl := Prepared.Row.inj hprep
          have heff2 : effNow s2 (effNow s now) = effNow s now := by
            have := TcpLayerStepClock.callTime_le (effNow s now)
            apply UScalar.eq_of_val_eq; rw [effNow_val, hs2_clk]; omega
          have hcold' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt (effNow s now)) count at0
              0#usize = ok (some p, s3) := by
            have hlt := TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far
            have hmax : U64.max = 18446744073709551615 := U64.max_eq
            have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
            rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hcold
          exact choose_rows_cold_loop_tw mem hRows (effNow s now) count.val s2 s3 (effNow s now) count at0
            0#usize (some p) (by simp) (fun h0 => hat0_lt (by omega)) heff2 (huv0 at0) hcold' p.1 p.2 rfl
      · have hdo_f : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = false := Bool.eq_false_iff.mpr hdo
        simp only [hdo_f, Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        cases hts : o1.ts_present with
        | false =>
          simp only [hts, Bool.false_eq_true, ↓reduceIte] at hcl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          cases hprep
        | true =>
          simp only [hts, ↓reduceIte] at hcl
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          cases hprep
    · simp only [how, ↓reduceIte, hs2_cnt, bind_ok] at hcl
      obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
      have hat0_lt : 0 < count.val → at0.val < count.val := by
        intro hpos
        split at hat0
        · rename_i hlt; obtain rfl := ok_inj hat0; exact hlt
        · obtain rfl := ok_inj hat0; exact hpos
      have heff2 : effNow s2 now = effNow s now := by
        apply UScalar.eq_of_val_eq; rw [effNow_val, hs2_clk, effNow_val]; omega
      exact choose_len_loop0_tw mem hRows (effNow s now) count.val s2 s1 now count at0 0#usize o
        (by simp) (fun h0 => hat0_lt (by omega)) heff2 (huv0 at0) hcl ridx hprep
  · have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok] at hcl
    have hdm0 : s.deferred_mask = 0#u8 := by
      have h2 : (s.deferred_mask != 0#u8) = false := (Bool.or_eq_false_iff.mp hcond_f).2
      have : ¬ (s.deferred_mask ≠ 0#u8) := fun h0 => by rw [bne_iff_ne.mpr h0] at h2; cases h2
      exact Classical.not_not.mp this
    obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
    have hat0_lt : 0 < count.val → at0.val < count.val := by
      intro hpos
      split at hat0
      · rename_i hlt; obtain rfl := ok_inj hat0; exact hlt
      · obtain rfl := ok_inj hat0; exact hpos
    rw [choose_len_loop1_eq_loop0 mem s now count at0 0#usize] at hcl
    exact choose_len_loop0_tw mem hRows (effNow s now) count.val s s1 now count at0 0#usize o
      (by simp) (fun h0 => hat0_lt (by omega)) rfl
      (fun j r hj _ hr => rowTw_of_rel rel (effNow s now) (fun hn => absurd hdm0 hn) j r
        (slotSome_of_count hcnt hj hr)) hcl ridx hprep

/-- **The prepared row is live in TIME-WAIT** at the prepared host's clock. -/
theorem prepare_row_tw_live {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {at_ : Usize}
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_) :
    effNow s' now = s'.clock ∧ ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.DeferredTwLive s'.clock c := by
  obtain ⟨_, _, hRows, _, _⟩ := rel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at prep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at prep
  obtain ⟨⟨o, s1⟩, hcl, prep⟩ := bind_ok_inv prep; simp only [uncurry_apply_pair] at prep
  obtain ⟨hclk_ge, _, _, _⟩ := choose_len_facts mem laws.rows s s1 now o count hcnt
    rel.clock_inv.clock_lt_far hcl
  cases o with
  | none => cases (Prod.mk.inj (ok_inj prep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing => simp only [hp] at prep; cases (Prod.mk.inj (ok_inj prep)).1
    | Reset =>
      simp only [hp] at prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj prep)
      subst hs_eq
      rw [hp] at selected
      cases selected
    | Row ridx =>
      simp only [hp] at prep
      obtain ⟨o_row, _, prep⟩ := bind_ok_inv prep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj prep)).1
      | some row0 =>
        simp only [lift, bind_ok] at prep
        obtain ⟨⟨b_out, _, _⟩, hbo, prep⟩ := bind_ok_inv prep; simp only [uncurry_apply_pair] at prep
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        obtain ⟨_, _, prep⟩ := bind_ok_inv prep
        obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj prep)
        have hs'_eq : s' = s1 := by rw [← hs_eq, ← hp, hb_eq]
        rw [hs'_eq] at selected ⊢
        rw [hp] at selected
        obtain rfl := Prepared.Row.inj selected
        obtain ⟨hclk1, c, hc, hl⟩ := choose_len_tw rel now (some len) count ridx hcnt hcl hp
        refine ⟨?_, fun c' hc' => ?_⟩
        · apply UScalar.eq_of_val_eq
          rw [effNow_val, hclk1, effNow_val]; omega
        obtain ⟨_, hcnt', _, hr'⟩ := hc'
        rw [hc] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
        rw [hclk1]; exact hl

end Main

end TcpLayerTopTimersRowTwLive
