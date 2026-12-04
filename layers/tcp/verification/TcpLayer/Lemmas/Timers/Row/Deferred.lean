import TcpLayer.Lemmas.Timers.Progress
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Row.TwLive
import TcpLayer.Lemmas.RetransAllowed
/-! # Phase 4: `timerRowDeferred` discharge (`TcpLayerTopTimersRowDeferred`)

Discharges the `timerRowDeferred` hypothesis of
`TcpLayerTopAssemblyDischarges.prepareStep_live` and
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`:
when `Layer.prepare s now = ok (some hd, s')` selects `s'.prepared = .Row at_`,
`Layer.deferred s' now` succeeds and preserves `TcpTopRel`, `r.At`, and `OnTime`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offerTail offer_reset_facts offer_none_facts
  settle_listen_facts choose_len_loop1_eq_loop0 choose_len_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowDeferred

/-- Arming a lower deferral and marking the row keeps the fresh ISS
equation along with its recorded selection time. -/
theorem deferRow_keeps_fresh_iss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {key : Array U8 32#usize} {row armed : conn.Conn B E} {plan : output.Plan} {now : U64}
    {cutoff : Nat}
    (selected : TcpLayerTopTimersEmitRow.FreshIssSelected key row)
    (before : row.incarnation.isn_chosen_at.val ≤ cutoff)
    (arm : output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed) :
    TcpLayerTopTimersEmitRow.FreshIssSelected key (TcpLayerTopTimersChosen.deferRow armed) ∧
      (TcpLayerTopTimersChosen.deferRow armed).incarnation.isn_chosen_at.val ≤ cutoff := by
  obtain ⟨_, ends, iss, clock⟩ :=
    TcpLayerTopTimersChosen.deferRow_keeps_isn_selection bR bM eR eM row armed plan now arm
  exact ⟨selected.frame ends iss clock, by rwa [clock]⟩

/-- A row whose ISS is no longer to be chosen: `plan_row` seats the ISS of a row
whose first SYN is still to go (`syn_unsent`) before it plans, so the row it
answers with a segment is not one. -/
abbrev SynSeated {B E : Type} (c : conn.Conn B E) : Prop :=
  c.isn = .Due → (c.state = .SynSent ∨ c.state = .SynReceived) → c.send.max ≠ c.send.iss

section Helpers

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem effNow_of_clock_eq_effNow
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (hclk : s1.clock = effNow s now) :
    effNow s1 now = effNow s now := by
  apply UScalar.eq_of_val_eq
  rw [effNow_val, hclk, effNow_val]
  omega

private theorem effNow_of_clock_between
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64)
    (h1 : s.clock.val ≤ s1.clock.val) (h2 : s1.clock.val ≤ max s.clock.val (callTime now)) :
    effNow s1 now = effNow s now := by
  apply UScalar.eq_of_val_eq
  rw [effNow_val, effNow_val]
  omega

private theorem effNow_self_of_clock_eq
    (s1 : Tcp M Bf Rn Rw Ow) (eff : U64) (hclk : s1.clock = eff) :
    effNow s1 eff = eff := by
  have := TcpLayerStepClock.callTime_le eff
  apply UScalar.eq_of_val_eq
  rw [effNow_val, hclk]
  omega

private theorem clear_deferred_fields_local
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hcd : Tcp.clear_deferred mem s = ok s1) :
    s1.clock = s.clock ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = 0#u8 ∧
    s1.deferred_at = seq.FAR ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n := by
  obtain ⟨t', ht', hc', _⟩ := clear_deferred_spec mem hRows s (fun _ => ⟨n, hcnt⟩)
  rw [ht'] at hcd
  obtain rfl := ok_inj hcd
  exact ⟨rfl, rfl, rfl, rfl, hc'.trans hcnt⟩

private theorem maybe_clear_deferred_fields_local
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (eff : U64) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hmcd : Tcp.maybe_clear_deferred mem s eff = ok s1) :
    s1.clock = s.clock ∧
    s1.owed_len = s.owed_len ∧
    (s1.deferred_mask ≠ 0#u8 → s1.deferred_at = eff ∧ s1.deferred_mask = s.deferred_mask) ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n := by
  unfold Tcp.maybe_clear_deferred at hmcd
  by_cases hne : (s.deferred_at != eff) = true
  · simp only [hne, ↓reduceIte] at hmcd
    obtain ⟨h1, h2, h3, _, h5⟩ := clear_deferred_fields_local mem hRows s s1 n hcnt hmcd
    exact ⟨h1, h2, fun h => absurd h3 h, h5⟩
  · have hne_f : (s.deferred_at != eff) = false := Bool.eq_false_iff.mpr hne
    simp only [hne_f, Bool.false_eq_true, ↓reduceIte] at hmcd
    obtain rfl := ok_inj hmcd
    have heq : s.deferred_at = eff := by
      have : ¬ (s.deferred_at ≠ eff) := fun h => hne (bne_iff_ne.mpr h)
      exact Classical.not_not.mp this
    exact ⟨rfl, rfl, fun _ => ⟨heq, rfl⟩, hcnt⟩

private theorem plan_row_result_live {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built')) :
    flags = 0#u8 ∨
      (flags = 1#u8 ∧ now.val ≤ after.now.val ∧ after.state ≠ .Closed ∧ SynSeated after) ∨
      flags = PLAN_AGAIN := by
  have chooseClock (current : conn.Conn B E) (clock : U64)
      (selected : (if now > current.now then ok now else ok current.now) = ok clock) :
      now.val ≤ clock.val := by
    split at selected
    · obtain rfl := ok_inj selected
      exact Nat.le_refl _
    · rename_i later
      obtain rfl := ok_inj selected
      exact Nat.le_of_not_gt later
  unfold plan_row at run
  obtain ⟨b, hb, run⟩ := bind_ok_inv run
  obtain ⟨selected, hsel, run⟩ := bind_ok_inv run
  have selectedSeated : SynSeated selected := by
    have hbv := ok_inj ((TcpLayerTopTimersEmitRow.syn_unsent_spec bR bM eR eM row).symm.trans hb)
    cases b with
    | true =>
      simp only [↓reduceIte] at hsel
      obtain ⟨_, _, seated, hSeatRun, _, _, _, _, _, hSeatEq⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec bR bM eR eM row key now
      rw [hSeatRun] at hsel
      obtain rfl := ok_inj hsel
      intro hd
      rw [hSeatEq] at hd
      have hs : conn.Isn.Seated = conn.Isn.Due := hd
      cases hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsel
      obtain rfl := ok_inj hsel
      intro hd hst heq
      exact (decide_eq_false_iff_not.mp hbv) ⟨hd, hst, heq⟩
  obtain ⟨plan, planned, run⟩ := bind_ok_inv run
  cases plan with
  | Nothing =>
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj run)
    exact Or.inl rfl
  | Held =>
    obtain ⟨_, _, finished⟩ := bind_ok_inv run
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
    exact Or.inl rfl
  | Segment plan =>
    dsimp only at run
    have selectedLive : selected.state ≠ .Closed := by
      intro hcl
      unfold output.Conn.plan at planned
      change selected.incarnation.state = .Closed at hcl
      simp only [hcl] at planned
      obtain ⟨o0, ho0, planned⟩ := bind_ok_inv planned
      unfold output.Conn.plan_ack at ho0
      simp [hcl] at ho0
      subst ho0
      unfold output.segment_or_nothing at planned
      cases ok_inj planned
    by_cases hasText : plan.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at run
      let restarted := selected
      have unchanged : restarted = selected := rfl
      rw [← unchanged] at run
      have restartedLive : restarted.state ≠ .Closed := selectedLive
      have restartedSeated : SynSeated restarted := selectedSeated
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
        have restartedLive : restarted.state ≠ .Closed := selectedLive
        have restartedSeated : SynSeated restarted := selectedSeated
      case' pos =>
        rw [ite_eq_left idleDue] at run
        obtain ⟨⟨again, restarted⟩, restartRun, run⟩ := bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have restartedLive : restarted.state ≠ .Closed := by
          unfold output.Conn.restart_after_idle at restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨⟨_, _⟩, _, restartRun⟩ := bind_ok_inv restartRun
          simp only [uncurry_apply_pair] at restartRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj restartRun)
          exact selectedLive
        have restartedSeated : SynSeated restarted := by
          unfold output.Conn.restart_after_idle at restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨⟨_, _⟩, _, restartRun⟩ := bind_ok_inv restartRun
          simp only [uncurry_apply_pair] at restartRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj restartRun)
          exact selectedSeated
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at run
        case' pos =>
          rw [ite_eq_left retry] at run
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj run)
          exact Or.inr (Or.inr rfl)
    all_goals
      have builtFacts (current : conn.Conn B E) (clock : U64)
          (live : current.state ≠ .Closed) (seated : SynSeated current)
          (clockOk : now.val ≤ clock.val) (chosen : output.Plan)
          (builtRun : (do
            let output ← output.Conn.build bR bM eR eM { current with now := clock } chosen
            match output with
            | none => ok (0#u8, { current with now := clock }, built)
            | some out => ok (1#u8, { current with now := clock }, out)) =
              ok (flags, after, built')) :
          flags = 0#u8 ∨
            (flags = 1#u8 ∧ now.val ≤ after.now.val ∧ after.state ≠ .Closed ∧ SynSeated after) ∨
            flags = PLAN_AGAIN := by
        obtain ⟨output, _, finished⟩ := bind_ok_inv builtRun
        cases output with
        | none =>
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
          exact Or.inl rfl
        | some output =>
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
          exact Or.inr (Or.inl ⟨rfl, clockOk, live, seated⟩)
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
          have checkedLive : checked.state ≠ .Closed := by
            cases allow with
            | false => rw [(denied rfl).2]; exact restartedLive
            | true => rw [(allowed rfl).1]; exact restartedLive
          have checkedSeated : SynSeated checked := by
            cases allow with
            | false => rw [(denied rfl).2]; exact restartedSeated
            | true => rw [(allowed rfl).1]; exact restartedSeated
          cases allow with
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨clock, time, finished⟩ := bind_ok_inv run
            exact builtFacts checked clock checkedLive checkedSeated
              (chooseClock checked clock time) plan finished
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨_, _, finished⟩ := bind_ok_inv run
            obtain ⟨timers, _, finished⟩ := bind_ok_inv finished
            obtain ⟨ack, _, finished⟩ := bind_ok_inv finished
            cases ack with
            | none =>
              obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
              exact Or.inl rfl
            | some ack =>
              obtain ⟨clock, time, finished⟩ := bind_ok_inv finished
              exact builtFacts { checked with incarnation.timers := timers } clock
                checkedLive checkedSeated (chooseClock checked clock time) ack finished
        · obtain ⟨clock, time, finished⟩ := bind_ok_inv run
          exact builtFacts restarted clock restartedLive restartedSeated (chooseClock restarted clock time) plan finished
      · obtain ⟨clock, time, finished⟩ := bind_ok_inv run
        exact builtFacts restarted clock restartedLive restartedSeated (chooseClock restarted clock time) plan finished

private theorem offer_after_tick_self1_local
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (eff : U64) (row row1 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (relisten b b1 : Bool) (self1 : Tcp M Bf Rn Rw Ow)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hself1 : (if relisten then do
        let (_, self2) ← Tcp.settle_listen mem
          { s with rows := back (some row1), reports_owed := b, advice_owed := b1, clock := eff } at_
        ok self2
      else ok { s with rows := back (some row1), reports_owed := b, advice_owed := b1, clock := eff })
      = ok self1) :
    self1.clock = eff ∧ self1.owed_len = s.owed_len ∧ self1.deferred_mask = s.deferred_mask ∧
    self1.deferred_at = s.deferred_at ∧ self1.turn = s.turn ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count self1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows at_ = ok (some r) := by
  obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut row1
  have hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) at_ =
      ok (some row1) := by rw [hread1 at_]; simp
  split at hself1
  · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
    simp only [uncurry_apply_pair] at hself1
    obtain rfl := ok_inj hself1
    obtain ⟨hs2, hc2, hrest2, hat2⟩ := settle_listen_facts mem hRows _ _ at_ _ hset
    rw [hs2]
    refine ⟨rfl, rfl, rfl, rfl, rfl, by rw [hc2]; exact hc1, fun j hj => ?_, ?_⟩
    · rw [hrest2 j hj]
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) j = _
      rw [hread1 j]; simp [hj]
    · rcases hat2 with hsame | ⟨r0, r1, _, _, hr1⟩
      · exact ⟨row1, by rw [hsame]; exact hat⟩
      · exact ⟨r1, hr1⟩
  · obtain rfl := ok_inj hself1
    refine ⟨rfl, rfl, rfl, rfl, rfl, hc1, fun j hj => ?_, row1, hat⟩
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) j = _
    rw [hread1 j]; simp [hj]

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

private theorem offerTail_row_deferred_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (some len, s1)) :
    s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        s1.clock = effNow s now ∧
        s1.deferred_mask = s.deferred_mask ∧
        s1.deferred_at = s.deferred_at ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
          c.state ≠ .Closed ∧
          (effNow s now).val ≤ c.now.val ∧ SynSeated c) := by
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
      have time : (if TcpLayerStepClock.clockAt now > s.clock then ok (TcpLayerStepClock.clockAt now, TcpLayerStepClock.clockAt now) else ok (s.clock, s.clock)) =
          ok (effNow s now, effNow s now) := by
        unfold effNow; split <;> rfl
      rw [time, bind_ok] at h; simp only [uncurry_apply_pair] at h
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
        have ready (code : U8) (cand : conn.Conn Bf Rn)
            (result : code = 0#u8 ∨
              (code = 1#u8 ∧ (effNow s now).val ≤ cand.now.val ∧ cand.state ≠ .Closed ∧
                SynSeated cand) ∨
              code = PLAN_AGAIN)
            (sent : code = 1#u8) :
            (effNow s now).val ≤ cand.now.val ∧ cand.state ≠ .Closed ∧ SynSeated cand := by
          subst code
          rcases result with empty | ⟨_, clock, live, seated⟩ | retry
          · exact False.elim ((by decide : (1#u8 : U8) ≠ 0#u8) empty)
          · exact ⟨clock, live, seated⟩
          · exact False.elim ((by unfold PLAN_AGAIN; decide : (1#u8 : U8) ≠ PLAN_AGAIN) retry)
        have hsel : (effNow s now).val ≤ selected.now.val ∧ selected.state ≠ .Closed ∧
            SynSeated selected := by
          change offerReplanLocal mem s (effNow s now) c b3 res = ok (b4, selected, flags) at replanned
          unfold offerReplanLocal at replanned
          split at replanned
          · obtain ⟨⟨code, cand, packet⟩, second, result⟩ := bind_ok_inv replanned
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj result)
            exact ready flags selected
              (plan_row_result_live
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                c selected s.key b3 packet (effNow s now) flags second)
              hfl1
          · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj replanned)
            exact ready res c
              (plan_row_result_live
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                { row with owes := true, reset := r } c s.key s.built b3 (effNow s now) res planned)
              hfl1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨_, hread1⟩ := hRows.2.1 s.rows at_ row back hmut selected
        refine Or.inr ⟨rfl, rfl, rfl, rfl, selected, ?_, hsel.2.1, hsel.1, hsel.2.2⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some selected)) at_ = ok (some selected)
        rw [hread1 at_]; simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, _, h4, _⟩ := offer_reset_facts mem hRows _ s1 at_ now (some len) h
      exact Or.inl (h4 len rfl)

private theorem offer_after_tick_row_deferred_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (len : Usize)
    (heff : eff = effNow s now)
    (hpres : ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r))
    (h : Tcp.offer_after_tick mem s at_ (TcpLayerStepClock.clockAt now) eff = ok (some len, s1)) :
    s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        s1.clock = effNow s now ∧
        s1.deferred_mask = s.deferred_mask ∧
        s1.deferred_at = s.deferred_at ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
          c.state ≠ .Closed ∧
          (effNow s now).val ≤ c.now.val ∧ SynSeated c) := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  obtain ⟨r, hr⟩ := hpres
  rw [hr] at hrow0; obtain rfl := ok_inj hrow0
  obtain ⟨⟨⟨reported, advised, relisten⟩, row1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨t, b⟩, ht, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have htb : t = back0 (some row1) := by
    split at ht <;> exact (Prod.mk.inj (ok_inj ht)).1.symm
  subst htb
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
  obtain ⟨hclk1, -, hdm1, hda1, -, -, -, r1, hr1⟩ :=
    offer_after_tick_self1_local mem hRows s at_ eff r row1 back0 relisten b b1 self1 hmut0 hself1
  obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 self1.rows at_
  rw [hmut1, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr1] at hrow1; obtain rfl := ok_inj hrow1
  have heff1 : effNow self1 now = effNow s now :=
    effNow_of_clock_eq_effNow s self1 now (hclk1.trans heff)
  rcases offerTail_row_deferred_facts mem hRows self1 s1 at_ now len r1 back1 hmut1 h with
    hres | ⟨hprep, hclk2, hdm2, hda2, c, hc, hlive, hnow, hseat⟩
  · exact Or.inl hres
  · rw [heff1] at hclk2 hnow
    exact Or.inr ⟨hprep, hclk2, hdm2.trans hdm1, hda2.trans hda1, c, hc, hlive, hnow, hseat⟩

private theorem offer_row_deferred_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s1)) :
    s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        s1.clock = effNow s now ∧
        s1.deferred_mask = s.deferred_mask ∧
        s1.deferred_at = s.deferred_at ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
          c.state ≠ .Closed ∧
          (effNow s now).val ≤ c.now.val ∧ SynSeated c) := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heff_eq : eff = effNow s now := by
        apply UScalar.eq_of_val_eq
        rw [effNow_val]
        split at heff
        · rename_i hlt; obtain rfl := ok_inj heff; have : (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now; omega
        · rename_i hlt; obtain rfl := ok_inj heff; have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now; omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        have hpres : ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row
            (back0 (some row)) at_ = ok (some r) := ⟨row, by rw [hread0 at_]; simp⟩
        exact offer_after_tick_row_deferred_facts mem hRows
          { s with rows := back0 (some row) } s1 at_ now eff len heff_eq hpres h
      · simp only [hle, ↓reduceIte] at h
        exact offerTail_row_deferred_facts mem hRows s s1 at_ now len row back0 hmut0 h
    · simp only [hwf, ↓reduceIte] at h
      exact offerTail_row_deferred_facts mem hRows s s1 at_ now len row back0 hmut0 h

private theorem choose_rows_cold_loop_row_deferred_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      (0 < count.val → at_.val < count.val) →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      ∀ ridx len, o = some (ridx, len) →
        ridx.val < count.val ∧
        s1.clock = effNow s now ∧
        s1.deferred_mask = s.deferred_mask ∧
        s1.deferred_at = s.deferred_at ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
          c.state ≠ .Closed ∧
          (effNow s now).val ≤ c.now.val ∧ SynSeated c := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o _ _ hloop ridx len ho
    rw [Tcp.choose_rows_cold_loop] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨hnone, _⟩ := Prod.mk.inj (ok_inj hloop)
    rw [← hnone] at ho; cases ho
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hat hloop ridx len ho
    rw [Tcp.choose_rows_cold_loop] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      have hat_lt : at_.val < count.val := hat (by omega)
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | none =>
        obtain ⟨hclk1, hclk2, _, hdm2, hda2, _, _, _, _⟩ :=
          offer_none_facts mem hRows s s2 at_ now hoff
        have heff2 : effNow s2 now = effNow s now :=
          effNow_of_clock_between s s2 now hclk1 hclk2
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        split at hloop
        · obtain ⟨hridx_lt, hclk3, hdm3, hda3, c, hc, hlive, hnow, hseat⟩ :=
            ih s2 s1 now count 0#usize seen1 o (by omega) (fun h => h) hloop ridx len ho
          rw [heff2] at hclk3 hnow
          exact ⟨hridx_lt, hclk3, hdm3.trans hdm2, hda3.trans hda2, c, hc, hlive, hnow, hseat⟩
        · rename_i hne_cnt
          have hat1_ne : at1.val ≠ count.val := fun he => hne_cnt (UScalar.eq_of_val_eq he)
          obtain ⟨hridx_lt, hclk3, hdm3, hda3, c, hc, hlive, hnow, hseat⟩ :=
            ih s2 s1 now count at1 seen1 o (by omega) (fun _ => by omega) hloop ridx len ho
          rw [heff2] at hclk3 hnow
          exact ⟨hridx_lt, hclk3, hdm3.trans hdm2, hda3.trans hda2, c, hc, hlive, hnow, hseat⟩
      | some len0 =>
        rcases offer_row_deferred_facts mem hRows s s2 at_ now len0 hoff with
          hres | ⟨hprep, hclk2, hdm2, hda2, c, hc, hlive, hnow, hseat⟩
        · simp only [hres] at hloop
          obtain ⟨hnone, _⟩ := Prod.mk.inj (ok_inj hloop)
          rw [← hnone] at ho; cases ho
        · simp only [hprep] at hloop
          obtain ⟨hsome, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hsome.trans ho))
          exact ⟨hat_lt, hclk2, hdm2, hda2, c, hc, hlive, hnow, hseat⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨hnone, _⟩ := Prod.mk.inj (ok_inj hloop)
      rw [← hnone] at ho; cases ho

private theorem choose_len_loop0_row_deferred_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option Usize),
      count.val - seen.val ≤ fuel →
      (0 < count.val → at_.val < count.val) →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      ∀ ridx, s1.prepared = Prepared.Row ridx →
        ridx.val < count.val ∧
        s1.clock = effNow s now ∧
        s1.deferred_mask = s.deferred_mask ∧
        s1.deferred_at = s.deferred_at ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
          c.state ≠ .Closed ∧
          (effNow s now).val ≤ c.now.val ∧ SynSeated c := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o _ _ hloop ridx hprep
    rw [Tcp.choose_len_loop0] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    cases hprep
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hat hloop ridx hprep
    rw [Tcp.choose_len_loop0] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      have hat_lt : at_.val < count.val := hat (by omega)
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | some len0 =>
        obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj hloop)
        subst hs_eq
        rcases offer_row_deferred_facts mem hRows s s2 at_ now len0 hoff with
          hres | ⟨hpr, hclk2, hdm2, hda2, c, hc, hlive, hnow, hseat⟩
        · rw [hprep] at hres; cases hres
        · rw [hprep] at hpr; obtain rfl := Prepared.Row.inj hpr
          exact ⟨hat_lt, hclk2, hdm2, hda2, c, hc, hlive, hnow, hseat⟩
      | none =>
        obtain ⟨hclk1, hclk2, _, hdm2, hda2, _, _, _, _⟩ :=
          offer_none_facts mem hRows s s2 at_ now hoff
        have heff2 : effNow s2 now = effNow s now :=
          effNow_of_clock_between s s2 now hclk1 hclk2
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        split at hloop
        · obtain ⟨hridx_lt, hclk3, hdm3, hda3, c, hc, hlive, hnow, hseat⟩ :=
            ih s2 s1 now count 0#usize seen1 o (by omega) (fun h => h) hloop ridx hprep
          rw [heff2] at hclk3 hnow
          exact ⟨hridx_lt, hclk3, hdm3.trans hdm2, hda3.trans hda2, c, hc, hlive, hnow, hseat⟩
        · rename_i hne_cnt
          have hat1_ne : at1.val ≠ count.val := fun he => hne_cnt (UScalar.eq_of_val_eq he)
          obtain ⟨hridx_lt, hclk3, hdm3, hda3, c, hc, hlive, hnow, hseat⟩ :=
            ih s2 s1 now count at1 seen1 o (by omega) (fun _ => by omega) hloop ridx hprep
          rw [heff2] at hclk3 hnow
          exact ⟨hridx_lt, hclk3, hdm3.trans hdm2, hda3.trans hda2, c, hc, hlive, hnow, hseat⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      cases hprep

private theorem choose_len_row_deferred_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (o : Option Usize) (count ridx : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hcl : Tcp.choose_len mem s now = ok (o, s1))
    (hprep : s1.prepared = Prepared.Row ridx) :
    ridx.val < count.val ∧
    s1.clock = effNow s now ∧
    (s1.deferred_mask ≠ 0#u8 → s1.deferred_at = effNow s now) ∧
    ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
      c.state ≠ .Closed ∧
      (effNow s now).val ≤ c.now.val ∧ SynSeated c := by
  unfold Tcp.choose_len at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have hst_owed : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_fields : s2.clock = effNow s now ∧ s2.owed_len = s.owed_len ∧
        (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = effNow s now) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok count := by
      by_cases hdm : ((stepped s now).deferred_mask != 0#u8) = true
      · simp only [hdm, ↓reduceIte] at hs2
        obtain ⟨h1, h2, h3, h4⟩ := maybe_clear_deferred_fields_local mem hRows (stepped s now) s2
          (effNow s now) count (by rw [hst_rows]; exact hcnt) hs2
        exact ⟨h1.trans (stepped_clock s now), h2.trans hst_owed, fun hn => (h3 hn).1, h4⟩
      · have hdm_f : ((stepped s now).deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
        simp only [hdm_f, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain rfl := ok_inj hs2
        have hdm0 : (stepped s now).deferred_mask = 0#u8 := by
          have : ¬ ((stepped s now).deferred_mask ≠ 0#u8) := fun h => hdm (bne_iff_ne.mpr h)
          exact Classical.not_not.mp this
        exact ⟨stepped_clock s now, hst_owed, fun hn => absurd hdm0 hn, by rw [hst_rows]; exact hcnt⟩
    obtain ⟨hs2_clk, _, hs2_da, hs2_cnt⟩ := hs2_fields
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
          obtain ⟨hridx_lt, hclk3, hdm3, hda3, c, hc, hlive, hnow, hseat⟩ :=
            choose_rows_cold_loop_row_deferred_facts mem hRows count.val s2 s3
              (effNow s now) count at0 0#usize (some p) (by simp) hat0_lt
              (by
                have hlt := TcpLayerStepClock.effNow_lt_far s now hfar
                have hmax : U64.max = 18446744073709551615 := U64.max_eq
                have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
                rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hcold) p.1 p.2 rfl
          have heff_s2 : effNow s2 (effNow s now) = effNow s now :=
            effNow_self_of_clock_eq s2 (effNow s now) hs2_clk
          rw [heff_s2] at hclk3 hnow
          exact ⟨hridx_lt, hclk3, fun hne => hda3.trans (hs2_da (hdm3 ▸ hne)), c, hc, hlive, hnow, hseat⟩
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
      obtain ⟨hridx_lt, hclk3, hdm3, hda3, c, hc, hlive, hnow, hseat⟩ :=
        choose_len_loop0_row_deferred_facts mem hRows count.val s2 s1 now count at0 0#usize o
          (by simp) hat0_lt hcl ridx hprep
      have heff_s2 : effNow s2 now = effNow s now :=
        effNow_of_clock_eq_effNow s s2 now hs2_clk
      rw [heff_s2] at hclk3 hnow
      exact ⟨hridx_lt, hclk3, fun hne => hda3.trans (hs2_da (hdm3 ▸ hne)), c, hc, hlive, hnow, hseat⟩
  · have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok] at hcl
    have hdm0 : s.deferred_mask = 0#u8 := by
      have h2 : (s.deferred_mask != 0#u8) = false := (Bool.or_eq_false_iff.mp hcond_f).2
      have : ¬ (s.deferred_mask ≠ 0#u8) := fun h => by rw [bne_iff_ne.mpr h] at h2; cases h2
      exact Classical.not_not.mp this
    obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
    have hat0_lt : 0 < count.val → at0.val < count.val := by
      intro hpos
      split at hat0
      · rename_i hlt; obtain rfl := ok_inj hat0; exact hlt
      · obtain rfl := ok_inj hat0; exact hpos
    rw [choose_len_loop1_eq_loop0 mem s now count at0 0#usize] at hcl
    obtain ⟨hridx_lt, hclk1, hdm1, _, c, hc, hlive, hnow, hseat⟩ :=
      choose_len_loop0_row_deferred_facts mem hRows count.val s s1 now count at0 0#usize o
        (by simp) hat0_lt hcl ridx hprep
    exact ⟨hridx_lt, hclk1, fun hne => absurd (hdm1.trans hdm0) hne, c, hc, hlive, hnow, hseat⟩

end Helpers

section Main

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- When `Layer.prepare` returns `ok (some hd, s')` with `s'.prepared = .Row at_`,
`s'` satisfies the slot, liveness, clock, and deferral preconditions of
`TcpLayerTopTimersReset.deferred_row_rel`. -/
theorem prepare_row_deferred_facts
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {at_ : Usize}
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_) :
    (s'.deferred_mask ≠ 0#u8 → s'.deferred_at = effNow s' now) ∧
    ∃ c, SlotSome mem s' at_ c ∧
      c.state ≠ .Closed ∧
      (effNow s' now).val ≤ c.now.val ∧ SynSeated c := by
  obtain ⟨_, _, hRows, _, _⟩ := rel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at prep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at prep
  obtain ⟨⟨o, s1⟩, hcl, prep⟩ := bind_ok_inv prep; simp only [uncurry_apply_pair] at prep
  obtain ⟨_, hcnt1, _, _⟩ := choose_len_facts mem laws.rows s s1 now o count hcnt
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
        obtain ⟨hridx_lt, hclk1, hda1, c, hc, hlive, hnow, hseat⟩ :=
          choose_len_row_deferred_facts mem laws.rows s s1 now (some len) count ridx hcnt
            rel.clock_inv.clock_lt_far hcl hp
        have heff1 : effNow s1 now = effNow s now :=
          effNow_of_clock_eq_effNow s s1 now hclk1
        rw [heff1]
        exact ⟨hda1, c, ⟨count, hcnt1, hridx_lt, hc⟩, hlive, hnow, hseat⟩

/-- Discharges the `timerRowDeferred` hypothesis of
`TcpLayerTopAssemblyDischarges.prepareStep_live` and
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`. -/
theorem timerRowDeferred_live
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key s' (l ++ es) h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
      TcpTopRel mem laws config key s'' (l ++ es ++ es') h ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro m r
  obtain ⟨hdef_at, row, hslot, hlive, hclk_le, _⟩ := prepare_row_deferred_facts rel prep selected
  obtain ⟨heffc, htw⟩ := TcpLayerTopTimersRowTwLive.prepare_row_tw_live rel prep selected
  obtain ⟨s'', es', hdef, hRel'', hAt, hOn, _, _, _⟩ :=
    TcpLayerTopTimersReset.deferred_row_rel now at_ row rel' selected hslot hlive hclk_le hdef_at
      (by rw [heffc]; exact htw row hslot)
  exact ⟨s'', es', hdef, hRel'', hAt, hOn⟩

end Main

#print axioms prepare_row_deferred_facts
#print axioms timerRowDeferred_live

end TcpLayerTopTimersRowDeferred
