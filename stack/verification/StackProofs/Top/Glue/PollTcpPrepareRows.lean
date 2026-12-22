import StackProofs.Top.Glue.PollTcpOfferRows
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.ClearDeferredLoop
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.StepClock

/-! The active TCP prepare uses the visible rows and keeps the actual
writeback from each table. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem clear_deferred_loop_rows (law : Machines.Storage.RowsLawful rowOps)
    {count index : Usize} {rows written : C}
    (run : TcpEffect.ClearDeferredLoopRun tcp count index rows written) :
    ∀ {other}, RowsAgree rowOps rows other →
      ∃ out, TcpEffect.ClearDeferredLoopRun tcp count index other out ∧
        RowsAgree rowOps written out := by
  induction run with
  | done past =>
    intro other same
    exact ⟨other, .done past, same⟩
  | step below read added _ ih =>
    intro other same
    cases read with
    | @read value put borrowed =>
      obtain ⟨slot, putLeft, putOther, readLeft, readOther, back⟩ := same.borrow law _
      cases Library.ok_inj (borrowed.symm.trans readLeft)
      have agree : RowsAgree rowOps (put (value.map TcpEffect.clearDeferredRow))
          (putOther (value.map TcpEffect.clearDeferredRow)) := by
        cases value with
        | none => exact back
        | some row => exact back (TcpEffect.clearDeferredRow row)
      obtain ⟨out, rest, sameOut⟩ := ih agree
      exact ⟨out, .step below (.read readOther) added rest, sameOut⟩

private theorem clear_deferred_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    (run : Tcp.clear_deferred tcp host = ok next) :
    ∃ written, Tcp.clear_deferred tcp { host with rows := other } =
      ok { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  simp only [TcpEffect.Tcp.clear_deferred_eq, lift, Std.bind_ok] at run ⊢
  by_cases marked : ((host.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
  · rw [ite_eq_left marked] at run ⊢
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    obtain ⟨written, scanned, run⟩ := Library.bind_ok_inv run
    obtain ⟨out, loop, sameOut⟩ := clear_deferred_loop_rows law
      ((TcpEffect.clear_deferred_loop_effect tcp count 0#usize _ _).1 scanned) same
    have scanOther := (TcpEffect.clear_deferred_loop_effect tcp count 0#usize _ _).2 loop
    cases Library.ok_inj run
    exact ⟨out, by simp only [← same.count, counted, scanOther, Std.bind_ok], sameOut⟩
  · rw [ite_eq_right marked] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

/-- The native unblocking call clears the same deferrals in row-agreeing tables. -/
theorem tcp_unblocked_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked tcp host = ok next) :
    ∃ written, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      tcp { host with rows := other } = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run ⊢
  by_cases blocked : (host.deferred_mask != 0#u8) = true
  · rw [ite_eq_left blocked] at run ⊢
    exact clear_deferred_rows law same run
  · rw [ite_eq_right blocked] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

/-- Clearing deferred output at a new tick preserves row agreement. -/
theorem tcp_maybe_clear_deferred_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other) {now : U64}
    (run : Tcp.maybe_clear_deferred tcp host now = ok next) :
    ∃ written, Tcp.maybe_clear_deferred tcp { host with rows := other } now =
      ok { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run ⊢
  by_cases advanced : (host.deferred_at != now) = true
  · rw [ite_eq_left advanced] at run ⊢
    exact clear_deferred_rows law same run
  · rw [ite_eq_right advanced] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

private def hotWalk (first : Bool) (tcp : memory.Memory M B G C O) (now : U64)
    (host : Host) (count start cursor : Usize) : Result (Option Usize × Host) :=
  if first then TcpEffect.Tcp.chooseLenWalk₀ tcp now host count start cursor
  else TcpEffect.Tcp.chooseLenWalk₁ tcp now host count start cursor

private theorem hotWalk_eq (first : Bool) (now : U64) (host : Host)
    {count start cursor : Usize} (starts : start.val < count.val) (inside : cursor.val < count.val) :
    hotWalk first tcp now host count start cursor = (do
      let (chosen, next) ← Tcp.offer tcp host cursor now
      match chosen with
      | none =>
        let i ← cursor + 1#usize
        let cursor' ← if i = count then ok 0#usize else ok i
        if cursor' = start then ok (none, { next with prepared := .Nothing })
        else hotWalk first tcp now next count start cursor'
      | some _ => ok (chosen, next)) := by
  cases first
  · exact TcpEffect.Tcp.choose_len_loop1_eq tcp now host count start cursor starts inside
  · exact TcpEffect.Tcp.choose_len_loop0_eq tcp now host count start cursor starts inside

private theorem tcp_hot_walk_rows (law : Machines.Storage.RowsLawful rowOps)
    (first : Bool) {now : U64} {count start cursor : Usize} {host next : Host} {other : C}
    {length : Option Usize} (starts : start.val < count.val) (inside : cursor.val < count.val)
    (same : RowsAgree rowOps host.rows other)
    (run : hotWalk first tcp now host count start cursor = ok (length, next)) :
    ∃ written, hotWalk first tcp now { host with rows := other } count start cursor =
      ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  generalize distance : TcpEffect.Tcp.chooseLenRem count start cursor = n
  induction n using Nat.strong_induction_on generalizing cursor host other with
  | _ n ih =>
  subst n
  rw [hotWalk_eq first now host starts inside] at run
  rw [hotWalk_eq first now _ starts inside]
  obtain ⟨⟨chosen, offered⟩, offer, run⟩ := Library.bind_ok_inv run
  obtain ⟨otherOffered, offeredOther, sameOffered⟩ := tcp_offer_rows law same offer
  rw [offeredOther, Std.bind_ok, uncurry_apply_pair]
  cases chosen with
  | some _ =>
    cases Library.ok_inj run
    exact ⟨otherOffered, rfl, sameOffered⟩
  | none =>
    obtain ⟨advanced, added, run⟩ := Library.bind_ok_inv run
    obtain ⟨cursor', wrapped, run⟩ := Library.bind_ok_inv run
    rw [added, Std.bind_ok, wrapped, Std.bind_ok]
    by_cases ended : cursor' = start
    · rw [ite_eq_left ended] at run ⊢
      cases Library.ok_inj run
      exact ⟨otherOffered, rfl, sameOffered⟩
    · rw [ite_eq_right ended] at run ⊢
      obtain ⟨nextIndex, nextRead, value⟩ := Loop.loopIndex_next cursor count inside
      have sameIndex : nextIndex = advanced := Library.ok_inj (nextRead.symm.trans added)
      rw [sameIndex] at value
      have step := TcpEffect.Tcp.chooseLenStep_next starts inside value wrapped
      have less : TcpEffect.Tcp.chooseLenRem count start cursor' <
          TcpEffect.Tcp.chooseLenRem count start cursor := by
        rw [step.2.2.2.1 ended]
        have positive := TcpEffect.Tcp.chooseLenRem_pos starts inside
        omega
      exact ih _ less step.1 sameOffered run rfl

private theorem cold_walk_rows (law : Machines.Storage.RowsLawful rowOps)
    {now : U64} {count index seen : Usize} {host next : Host} {other : C}
    {selected : Option (Usize × Usize)} (same : RowsAgree rowOps host.rows other)
    (run : Tcp.choose_rows_cold_loop tcp host now count index seen = ok (selected, next)) :
    ∃ written, Tcp.choose_rows_cold_loop tcp { host with rows := other } now count index seen =
      ok (selected, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  generalize distance : count.val - seen.val = n
  induction n using Nat.strong_induction_on generalizing seen index host other with
  | _ n ih =>
  subst n
  rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at run
  rw [TcpEffect.Tcp.choose_rows_cold_loop_eq]
  by_cases more : seen < count
  · rw [ite_eq_left more] at run ⊢
    have advance {state : Host} {otherRows : C} (rows : RowsAgree rowOps state.rows otherRows)
        (run : (do
          let seen' ← seen + 1#usize
          let index' ← index + 1#usize
          if index' = count then Tcp.choose_rows_cold_loop tcp state now count 0#usize seen'
          else Tcp.choose_rows_cold_loop tcp state now count index' seen') = ok (selected, next)) :
        ∃ written, (do
          let seen' ← seen + 1#usize
          let index' ← index + 1#usize
          if index' = count then
            Tcp.choose_rows_cold_loop tcp { state with rows := otherRows } now count 0#usize seen'
          else Tcp.choose_rows_cold_loop tcp { state with rows := otherRows } now count index' seen') =
          ok (selected, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
      obtain ⟨seen', counted, run⟩ := Library.bind_ok_inv run
      obtain ⟨index', stepped, run⟩ := Library.bind_ok_inv run
      simp only [counted, stepped, Std.bind_ok]
      obtain ⟨succ, inc, val⟩ := Loop.loopIndex_next seen count more
      have sameSeen : succ = seen' := Library.ok_inj (inc.symm.trans counted)
      rw [sameSeen] at val
      have less : count.val - seen'.val < count.val - seen.val := by
        change seen.val < count.val at more
        omega
      by_cases wraps : index' = count
      · rw [ite_eq_left wraps] at run ⊢
        exact ih _ less rows run rfl
      · rw [ite_eq_right wraps] at run ⊢
        exact ih _ less rows run rfl
    obtain ⟨⟨chosen, offered⟩, offeredCall, run⟩ := Library.bind_ok_inv run
    obtain ⟨out, offeredOther, sameOffered⟩ := tcp_offer_rows law same offeredCall
    rw [offeredOther, Std.bind_ok, uncurry_apply_pair]
    cases chosen with
    | none => exact advance sameOffered run
    | some len =>
      simp only [uncurry_apply_pair] at run
      dsimp only
      cases slot : offered.prepared with
      | Nothing =>
        rw [slot] at run
        try dsimp only
        cases Library.ok_inj run
        exact ⟨out, by simp only [slot], sameOffered⟩
      | Row row =>
        rw [slot] at run
        try dsimp only
        cases Library.ok_inj run
        exact ⟨out, by simp only [slot], sameOffered⟩
      | Reset =>
        rw [slot] at run
        try dsimp only
        obtain ⟨⟨second, offeredAgain⟩, again, run⟩ := Library.bind_ok_inv run
        obtain ⟨outAgain, againOther, sameAgain⟩ :=
          tcp_offer_rows law (host := { offered with prepared := .Nothing }) sameOffered again
        rw [againOther, Std.bind_ok, uncurry_apply_pair]
        cases second with
        | none => exact advance sameAgain run
        | some len =>
          simp only [uncurry_apply_pair] at run
          dsimp only
          cases slotAgain : offeredAgain.prepared with
          | Nothing =>
            rw [slotAgain] at run
            try dsimp only
            simpa only [slotAgain] using (advance (state := offeredAgain) sameAgain run)
          | Reset =>
            rw [slotAgain] at run
            try dsimp only
            exact advance (state := { offeredAgain with prepared := .Nothing }) sameAgain run
          | Row row =>
            rw [slotAgain] at run
            try dsimp only
            cases Library.ok_inj run
            exact ⟨outAgain, by simp only [slotAgain], sameAgain⟩
  · rw [ite_eq_right more] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

private theorem choose_rows_cold_rows (law : Machines.Storage.RowsLawful rowOps)
    {now : U64} {host next : Host} {other : C} {selected : Option (Usize × Usize)}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.choose_rows_cold tcp host now = ok (selected, next)) :
    ∃ written, Tcp.choose_rows_cold tcp { host with rows := other } now =
      ok (selected, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.choose_rows_cold_eq] at run ⊢
  obtain ⟨count, read, run⟩ := Library.bind_ok_inv run
  rw [← same.count, read, Std.bind_ok]
  obtain ⟨_, start, run⟩ := Library.bind_ok_inv run
  rw [start, Std.bind_ok]
  exact cold_walk_rows law same run

private theorem choose_row_walk_rows (law : Machines.Storage.RowsLawful rowOps)
    (first : Bool) {now : U64} {host next : Host} {other : C} {length : Option Usize}
    (same : RowsAgree rowOps host.rows other)
    (run : (do
      let count ← (rowOps).count host.rows
      if count > 0#usize then
        let start ← if host.turn < count then ok host.turn else ok 0#usize
        hotWalk first tcp now host count start start
      else ok (none, { host with prepared := .Nothing })) = ok (length, next)) :
    ∃ written, (do
      let count ← (rowOps).count other
      if count > 0#usize then
        let start ← if host.turn < count then ok host.turn else ok 0#usize
        hotWalk first tcp now { host with rows := other } count start start
      else ok (none, { host with rows := other, prepared := .Nothing })) =
      ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  obtain ⟨count, read, run⟩ := Library.bind_ok_inv run
  rw [← same.count, read, Std.bind_ok]
  by_cases nonempty : count > 0#usize
  · rw [ite_eq_left nonempty] at run ⊢
    obtain ⟨start, readStart, run⟩ := Library.bind_ok_inv run
    rw [readStart, Std.bind_ok]
    have inside := TcpEffect.Tcp.chooseLenStart_lt nonempty readStart
    exact tcp_hot_walk_rows law first inside inside same run
  · rw [ite_eq_right nonempty] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

private theorem ready_reset_rows {host next : Host} {other : C} {length : Option Usize}
    (same : RowsAgree rowOps host.rows other)
    (run : (do
      let ring ← tcp.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref host.owed
      let entry ← Slice.index_usize ring host.owed_start
      let size ← Owed.wire_len entry
      ok (some size, { host with prepared := .Reset })) = ok (length, next)) :
    ∃ written, (do
      let ring ← tcp.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref host.owed
      let entry ← Slice.index_usize ring host.owed_start
      let size ← Owed.wire_len entry
      ok (some size, ({ host with rows := other, prepared := .Reset } : Host))) =
      ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  obtain ⟨_, ring, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, entry, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, size, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨other, by simp only [ring, entry, size, Std.bind_ok], same⟩

private theorem choose_len_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64} {length : Option Usize}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.choose_len tcp host now = ok (length, next)) :
    ∃ written, Tcp.choose_len tcp { host with rows := other } now =
      ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.choose_len_eq] at run ⊢
  obtain ⟨now', readClock, run⟩ := Library.bind_ok_inv run
  rw [readClock, Std.bind_ok]
  by_cases owed : ((host.owed_len > 0#usize) || (host.deferred_mask != 0#u8)) = true
  · rw [ite_eq_left owed] at run ⊢
    let clock := TcpLayerStepClock.effNow host now'
    let stepped : Host := { host with clock }
    have clockOther : TcpLayerStepClock.effNow ({ host with rows := other } : Host) now' = clock := rfl
    simp only [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, clockOther,
      Std.bind_ok, uncurry_apply_pair] at run ⊢
    obtain ⟨ready, cleared, run⟩ := Library.bind_ok_inv run
    change (if stepped.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred tcp stepped clock
      else ok stepped) = ok ready at cleared
    obtain ⟨otherRows, clearedOther, sameReady⟩ : ∃ written,
        (if stepped.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred tcp { stepped with rows := other } clock
          else ok ({ stepped with rows := other } : Host)) = ok { ready with rows := written } ∧
        RowsAgree rowOps ready.rows written := by
      by_cases deferred : (stepped.deferred_mask != 0#u8) = true
      · rw [ite_eq_left deferred]
        rw [ite_eq_left deferred] at cleared
        exact tcp_maybe_clear_deferred_rows law (host := stepped) same cleared
      · rw [ite_eq_right deferred]
        rw [ite_eq_right deferred] at cleared
        have kept : stepped = ready := Library.ok_inj cleared
        exact ⟨other, by rw [kept], kept ▸ same⟩
    dsimp only [stepped] at clearedOther
    rw [clearedOther, Std.bind_ok]
    by_cases resets : ready.owed_len > 0#usize
    · rw [ite_eq_left resets] at run ⊢
      simp only [lift, Std.bind_ok] at run ⊢
      by_cases resetDeferred : ((ready.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true
      · rw [ite_eq_left resetDeferred] at run ⊢
        obtain ⟨⟨choice, selected⟩, chose, run⟩ := Library.bind_ok_inv run
        obtain ⟨picked, choseOther, sameSelected⟩ := choose_rows_cold_rows law sameReady chose
        rw [choseOther, Std.bind_ok, uncurry_apply_pair]
        cases choice with
        | some segment =>
          cases segment
          cases Library.ok_inj run
          exact ⟨picked, rfl, sameSelected⟩
        | none =>
          obtain ⟨limit, bound, run⟩ := Library.bind_ok_inv run
          rw [bound, Std.bind_ok]
          by_cases early : clock < limit
          · have timeBound : TcpLayerStepClock.effNow host now' < limit := early
            rw [ite_eq_left timeBound] at run
            rw [ite_eq_left early]
            cases Library.ok_inj run
            exact ⟨picked, rfl, sameSelected⟩
          · have timeBound : ¬ TcpLayerStepClock.effNow host now' < limit := early
            rw [ite_eq_right timeBound] at run
            rw [ite_eq_right early]
            exact ready_reset_rows (host := selected) sameSelected run
      · rw [ite_eq_right resetDeferred] at run ⊢
        exact ready_reset_rows (host := ready) sameReady run
    · rw [ite_eq_right resets] at run ⊢
      exact choose_row_walk_rows law true (host := ready) sameReady run
  · rw [ite_eq_right owed] at run ⊢
    exact choose_row_walk_rows law false (host := host) same run

/-- TCP prepare reads the same length, address and header fields from the
two tables, then returns each actual row writeback. -/
theorem tcp_prepare_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64}
    {offer : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare tcp host now =
      ok (offer, next)) :
    ∃ written, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      tcp { host with rows := other } now = ok (offer, { next with rows := written }) ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.layer_prepare_eq] at run ⊢
  obtain ⟨⟨length, chosen⟩, choose, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, choseOther, sameChosen⟩ := choose_len_rows law same choose
  rw [choseOther, Std.bind_ok, uncurry_apply_pair]
  cases length with
  | none =>
    cases Library.ok_inj run
    exact ⟨out, rfl, sameChosen⟩
  | some len =>
    simp only [uncurry_apply_pair] at run
    dsimp only
    cases prepared : chosen.prepared with
    | Nothing =>
      rw [prepared] at run
      try dsimp only
      cases Library.ok_inj run
      exact ⟨out, by simp only [prepared], sameChosen⟩
    | Reset =>
      rw [prepared] at run
      try dsimp only
      obtain ⟨_, ring, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, entry, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, address, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨out, by simp only [ring, entry, address, prepared, Std.bind_ok], sameChosen⟩
    | Row index =>
      rw [prepared] at run
      try dsimp only
      obtain ⟨cell, read, run⟩ := Library.bind_ok_inv run
      rw [← sameChosen.row index, read, Std.bind_ok]
      cases cell with
      | none =>
        cases Library.ok_inj run
        exact ⟨out, by simp only [prepared], sameChosen⟩
      | some row =>
        simp only [lift, Std.bind_ok] at run ⊢
        obtain ⟨⟨built, tos, hop⟩, planned, run⟩ := Library.bind_ok_inv run
        rw [planned, Std.bind_ok, uncurry_apply_pair]
        obtain ⟨_, address, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨out, by simp only [uncurry_apply_pair, address, Std.bind_ok], sameChosen⟩

#print axioms tcp_prepare_rows
#print axioms tcp_unblocked_rows
#print axioms tcp_maybe_clear_deferred_rows

end StackGlue.Poll
