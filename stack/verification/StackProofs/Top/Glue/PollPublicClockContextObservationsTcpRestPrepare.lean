import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpRestOps

/-! # A resting TCP host offers no segment

`prepare` on a resting host walks its rows, finds none that may send, and leaves
the host at rest. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : memory.Memory TM B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A row with an empty plan whose sequence numbers are in order has no SYN left to seat. -/
private theorem resting_row_seated {row : conn.Conn B G}
    (plan : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Nothing)
    (order : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived →
      row.incarnation.send.iss.val ≤ row.incarnation.send.next.val ∧
      row.incarnation.send.next.val ≤ row.incarnation.send.max.val) :
    user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false := by
  have initial (state : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) :
      row.incarnation.send.max ≠ row.incarnation.send.iss := by
    intro eq
    have := order state
    have : row.incarnation.send.max.val = row.incarnation.send.iss.val := congrArg UScalar.val eq
    exact TcpLayerTopTimersProgress.plan_nothing_not_initial_syn mem row plan state (UScalar.eq_of_val_eq (by
      change row.incarnation.send.next.val = row.incarnation.send.iss.val
      omega))
  unfold user.Conn.syn_unsent
  cases isn : row.incarnation.isn <;> cases state : row.incarnation.state <;> simp [initial, state]

/-- Offering one row of a resting host answers nothing and leaves the host at rest. -/
private theorem offer_resting (law : RowsLawful rowOps) {host : Tcp TM B G C O} {count index : Usize} {now : U64}
    (idle : TcpHostIdle mem host) (countRead : (rowOps).count host.rows = ok count)
    (inRange : index.val < count.val) (low : now.val < seq.FAR.val / 2) :
    ∃ next, Tcp.offer mem host index now = ok (none, next) ∧ TcpHostIdle mem next ∧
      (rowOps).count next.rows = ok count := by
  obtain ⟨o, back, read, borrowed⟩ := law.1 host.rows index
  rw [TcpEffect.Tcp.offer_eq, borrowed, Std.bind_ok]
  simp only [uncurry_apply_pair]
  cases o with
  | none =>
    rw [law.2.2.2 host.rows index back borrowed]
    exact ⟨_, rfl, idle, countRead⟩
  | some row =>
    obtain ⟨rest, _⟩ := idle.rest.rows count index row countRead inRange read
    have order := idle.sound.order index row read
    obtain ⟨countBack, readBack⟩ := law.2.1 host.rows index row back borrowed row
    have agree : RowsAgree rowOps host.rows (back (some row)) := by
      refine ⟨countBack.symm, fun i => ?_⟩
      rw [readBack i]
      split
      · rename_i eq; rw [eq]; exact read
      · rfl
    have kept : TcpHostIdle mem { host with rows := back (some row) } :=
      idle.of_rows mem (.of_agree mem agree) rfl rfl id id idle.sound.clock
    let clock : U64 := if now > host.clock then now else host.clock
    have clockVal : clock.val = max now.val host.clock.val := by
      dsimp only [clock]
      split
      · rename_i gt; have : host.clock.val < now.val := gt; omega
      · rename_i le; have : ¬ host.clock.val < now.val := le; omega
    obtain ⟨high, below⟩ := tcp_clock_step low (.inr clockVal) idle.sound.clock
    -- no tick: the row's deadline is the no-deadline value and the clock is below it
    have early : ¬ row.incarnation.timers.wake ≤ (if now < host.clock then host.clock else now) := by
      intro le
      rw [rest.wake] at le
      have le : seq.FAR.val ≤ (if now < host.clock then host.clock else now).val := le
      have := idle.sound.clock
      split at le <;> omega
    have tail : ∃ next, (if row.owes then do
          let (r, b1) ←
            match row.reset with
            | conn.Reset.None => ok (conn.Reset.None, true)
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
          if b1 then
            let (i, eff1) ← if now > host.clock then ok (now, now) else ok (host.clock, host.clock)
            let (planned, row1, b2) ←
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                { row with reset := r } host.key host.built eff1
            let (b3, row2, planned1) ←
              if planned = PLAN_AGAIN then do
                let (planned2, row3, b4) ←
                  plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row1
                    host.key b2 eff1
                ok (b4, row3, planned2)
              else ok (b2, row1, planned)
            if planned1 != 1#u8 then
              ok (none, { host with rows := back (some row2), built := b3, clock := i })
            else
              let i1 ← output.Built.length b3
              ok (some i1, { host with
                rows := back (some row2), prepared := Prepared.Row index, built := b3, clock := i })
          else Tcp.offer_reset mem { host with rows := back (some { row with reset := r }) } index now
        else ok (none, { host with rows := back (some row) }) : Result (Option Usize × Tcp TM B G C O)) =
          ok (none, next) ∧ TcpHostIdle mem next ∧ (rowOps).count next.rows = ok count := by
      by_cases owes : row.owes = true
      · obtain ⟨reset, plan⟩ := rest.owes owes
        have same : { row with reset := conn.Reset.None } = row := by rw [← reset]
        have pair : (if now > host.clock then ok (now, now) else ok (host.clock, host.clock) : Result (U64 × U64)) =
            ok (clock, clock) := by
          dsimp only [clock]; split <;> rfl
        obtain ⟨time, -, planned⟩ := TcpLayerTopTimersProgress.plan_row_nothing_spec mem row host.key host.built
          clock (resting_row_seated plan order) plan
        have again : ¬ (0#u8 : U8) = PLAN_AGAIN := by unfold PLAN_AGAIN; decide
        obtain ⟨countNext, readNext⟩ := law.2.1 host.rows index row back borrowed { row with owes := false, now := time }
        refine ⟨{ host with rows := back (some { row with owes := false, now := time }), built := host.built, clock := clock }, ?_, ?_,
          countNext.trans countRead⟩
        · rw [ite_eq_left owes, reset]
          simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte, same, pair, planned, again]
          rw [ite_eq_left (by decide), reset]
        · refine idle.of_rows mem ⟨countNext, fun i next readRow => ?_⟩ rfl rfl id high below
          change (rowOps).row (back _) i = _ at readRow
          rw [readNext i] at readRow
          split at readRow
          · rename_i eq; subst eq
            cases Library.ok_inj readRow
            exact ⟨row, read, .settled time⟩
          · exact ⟨next, readRow, .same⟩
      · exact ⟨_, by rw [ite_eq_right owes], kept, countBack.trans countRead⟩
    dsimp only
    by_cases active : TcpLayerTier1.offerWakeActive row = true
    · rw [ite_eq_left active]
      have eff : (if now < host.clock then ok host.clock else ok now : Result U64) =
          ok (if now < host.clock then host.clock else now) := by split <;> rfl
      rw [eff, Std.bind_ok, ite_eq_right early]
      exact tail
    · rw [ite_eq_right active]
      exact tail

private theorem walk0_resting (law : RowsLawful rowOps) (now : U64) (low : now.val < seq.FAR.val / 2) (count start : Usize)
    (startLt : start.val < count.val) :
    ∀ (left : Nat) (host : Tcp TM B G C O) (cursor : Usize), cursor.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start cursor = left → TcpHostIdle mem host →
      (rowOps).count host.rows = ok count →
      ∃ next, TcpEffect.Tcp.chooseLenWalk₀ mem now host count start cursor = ok (none, next) ∧
        TcpHostIdle mem next := by
  intro left
  induction left with
  | zero =>
    intro host cursor inRange rem _ _
    have := TcpEffect.Tcp.chooseLenRem_pos startLt inRange
    omega
  | succ left ih =>
    intro host cursor inRange rem idle countRead
    obtain ⟨mid, offered, midIdle, midCount⟩ := offer_resting law idle countRead inRange low
    obtain ⟨at1, added, at1Val⟩ := Library.ok_of_spec
      (Usize.add_spec (x := cursor) (y := 1#usize) (by have := count.hmax; scalar_tac))
    let next : Usize := if at1 = count then 0#usize else at1
    have nextEq : (if at1 = count then ok 0#usize else ok at1) = ok next := by
      dsimp only [next]; split <;> rfl
    obtain ⟨nextLt, _, _, remNext, _⟩ :=
      TcpEffect.Tcp.chooseLenStep_next startLt inRange (by simpa using at1Val) nextEq
    rw [TcpEffect.Tcp.choose_len_loop0_eq mem now host count start cursor startLt inRange, offered, Std.bind_ok]
    simp only [uncurry_apply_pair, added, Std.bind_ok, nextEq]
    by_cases done : next = start
    · rw [ite_eq_left done]
      exact ⟨_, rfl, midIdle.same rfl rfl rfl rfl rfl⟩
    · rw [ite_eq_right done]
      exact ih mid next nextLt (by have := remNext done; omega) midIdle midCount

private theorem walk1_resting (law : RowsLawful rowOps) (now : U64) (low : now.val < seq.FAR.val / 2) (count start : Usize)
    (startLt : start.val < count.val) :
    ∀ (left : Nat) (host : Tcp TM B G C O) (cursor : Usize), cursor.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start cursor = left → TcpHostIdle mem host →
      (rowOps).count host.rows = ok count →
      ∃ next, TcpEffect.Tcp.chooseLenWalk₁ mem now host count start cursor = ok (none, next) ∧
        TcpHostIdle mem next := by
  intro left
  induction left with
  | zero =>
    intro host cursor inRange rem _ _
    have := TcpEffect.Tcp.chooseLenRem_pos startLt inRange
    omega
  | succ left ih =>
    intro host cursor inRange rem idle countRead
    obtain ⟨mid, offered, midIdle, midCount⟩ := offer_resting law idle countRead inRange low
    obtain ⟨at1, added, at1Val⟩ := Library.ok_of_spec
      (Usize.add_spec (x := cursor) (y := 1#usize) (by have := count.hmax; scalar_tac))
    let next : Usize := if at1 = count then 0#usize else at1
    have nextEq : (if at1 = count then ok 0#usize else ok at1) = ok next := by
      dsimp only [next]; split <;> rfl
    obtain ⟨nextLt, _, _, remNext, _⟩ :=
      TcpEffect.Tcp.chooseLenStep_next startLt inRange (by simpa using at1Val) nextEq
    rw [TcpEffect.Tcp.choose_len_loop1_eq mem now host count start cursor startLt inRange, offered, Std.bind_ok]
    simp only [uncurry_apply_pair, added, Std.bind_ok, nextEq]
    by_cases done : next = start
    · rw [ite_eq_left done]
      exact ⟨_, rfl, midIdle.same rfl rfl rfl rfl rfl⟩
    · rw [ite_eq_right done]
      exact ih mid next nextLt (by have := remNext done; omega) midIdle midCount

/-- `prepare` on a resting host answers no segment and leaves it at rest. -/
theorem TcpHostIdle.prepare (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64} {answer}
    (idle : TcpHostIdle mem host) (low : now.val < seq.FAR.val / 2)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host now = ok (answer, next)) :
    answer = none ∧ TcpHostIdle mem next := by
  obtain ⟨count, countRead⟩ := idle.sound.counted
  have nowLow : (TcpLayerStepClock.clockAt now).val = now.val := by
    rw [TcpLayerStepClock.clockAt_val, call_time_low low]
  have clockLow : (TcpLayerStepClock.clockAt now).val < seq.FAR.val / 2 := by omega
  have chosen : ∃ out, Tcp.choose_len mem host now = ok (none, out) ∧ TcpHostIdle mem out := by
    have owed : ¬ host.owed_len > 0#usize := by rw [idle.rest.owed]; exact lt_irrefl _
    rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, Std.bind_ok]
    by_cases mask : host.deferred_mask = 0#u8
    · rw [ite_eq_right (by simp [owed, mask]), countRead, Std.bind_ok]
      by_cases some : count > 0#usize
      · rw [ite_eq_left some]
        have startEq : (if host.turn < count then ok host.turn else ok 0#usize : Result Usize) =
            ok (if host.turn < count then host.turn else 0#usize) := by split <;> rfl
        have startLt := TcpEffect.Tcp.chooseLenStart_lt some startEq
        rw [startEq, Std.bind_ok]
        exact walk1_resting law _ clockLow count _ startLt _ host _ startLt rfl idle countRead
      · rw [ite_eq_right some]
        exact ⟨_, rfl, idle.same rfl rfl rfl rfl rfl⟩
    · rw [ite_eq_left (by simp [mask])]
      obtain ⟨eff, stepped, effVal, _, _⟩ :=
        TcpLayerStepClock.step_clock_spec mem host (TcpLayerStepClock.clockAt now)
      rw [call_time_low clockLow] at effVal
      obtain ⟨high, below⟩ := tcp_clock_step clockLow (.inl effVal) idle.sound.clock
      have steppedIdle : TcpHostIdle mem { host with clock := eff } :=
        idle.of_rows mem (.refl mem _) rfl rfl id high below
      rw [stepped, Std.bind_ok]
      simp only [uncurry_apply_pair]
      rw [ite_eq_left (by simp [mask]), TcpEffect.Tcp.maybe_clear_deferred_eq]
      have walk {mid : Tcp TM B G C O} (midIdle : TcpHostIdle mem mid) (midCount : (rowOps).count mid.rows = ok count) :
          ∃ out, (if mid.owed_len > 0#usize then do
              let i ← lift (mid.deferred_mask &&& DEFERRED_OWED)
              if i != 0#u8 then do
                let (o, self3) ← Tcp.choose_rows_cold mem mid eff
                match o with
                | none =>
                  let i1 ← seq.FAR - 1#u64
                  if eff < i1 then ok (none, { self3 with prepared := Prepared.Nothing })
                  else
                    let s ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self3.owed
                    let o1 ← Slice.index_usize s self3.owed_start
                    let i2 ← Owed.wire_len o1
                    ok (some i2, { self3 with prepared := Prepared.Reset })
                | some p =>
                  let (at_, len) := p
                  ok (some len, { self3 with prepared := Prepared.Row at_ })
              else
                let s ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref mid.owed
                let o ← Slice.index_usize s mid.owed_start
                let i1 ← Owed.wire_len o
                ok (some i1, { mid with prepared := Prepared.Reset })
            else do
              let count ← (rowOps).count mid.rows
              if count > 0#usize then
                let start ← if mid.turn < count then ok mid.turn else ok 0#usize
                TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) mid count start start
              else ok (none, { mid with prepared := Prepared.Nothing }) :
              Result (Option Usize × Tcp TM B G C O)) = ok (none, out) ∧ TcpHostIdle mem out := by
        have owed : ¬ mid.owed_len > 0#usize := by rw [midIdle.rest.owed]; exact lt_irrefl _
        rw [ite_eq_right owed, midCount, Std.bind_ok]
        by_cases some : count > 0#usize
        · rw [ite_eq_left some]
          have startEq : (if mid.turn < count then ok mid.turn else ok 0#usize : Result Usize) =
              ok (if mid.turn < count then mid.turn else 0#usize) := by split <;> rfl
          have startLt := TcpEffect.Tcp.chooseLenStart_lt some startEq
          rw [startEq, Std.bind_ok]
          exact walk0_resting law _ clockLow count _ startLt _ mid _ startLt rfl midIdle midCount
        · rw [ite_eq_right some]
          exact ⟨_, rfl, midIdle.same rfl rfl rfl rfl rfl⟩
      split
      · obtain ⟨rows, cleared, countEq, _⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem law
          { host with clock := eff } (fun _ => ⟨count, countRead⟩)
        rw [cleared, Std.bind_ok]
        exact walk (steppedIdle.clear_deferred law countRead cleared).1 (countEq.trans countRead)
      · rw [Std.bind_ok]
        exact walk steppedIdle countRead
  obtain ⟨out, ran, outIdle⟩ := chosen
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  rw [ran, Std.bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨rfl, outIdle⟩

#print axioms TcpHostIdle.prepare

end StackGlue.Poll
