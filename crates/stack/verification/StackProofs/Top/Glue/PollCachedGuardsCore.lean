import Library
import StorageLaws
import StackProofs.Top.Glue.PollPrepareQuiet
import StackProofs.Top.Glue.PollTurnDispatch
import TcpLayer.Top.Calls.QuietPrepare
import TcpLayer.Top.Wake.Reads
import FictionetStack.Groups.sockets_tcp_TcpSockets_egress_due
import FictionetStack.Groups.sockets_tcp_TcpSockets_rows
import FictionetStack.Groups.sockets_tcp_TcpSockets_mark_input
import FictionetLayerTcp.Groups.Tcp_single_row_idle_wake
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.Offer
import FictionetStack.Groups.sockets_tcp_TcpSockets_egress_done
import FictionetStack.Groups.sockets_tcp_TcpSockets_quiet_wake

/-! Core invariants and quiet-prepare proofs for cached TCP and UDP egress
guards (`due_at`, `udp_quiet`, `waiting`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Definitions

variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- Concrete reasons why a TCP host offers no frame at `now` when its
reservation is already empty. -/
def TcpQuietReason
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (host : fictionet_layer_tcp.Tcp TM B G C O) (now : U64) : Prop :=
  (∃ wake,
    fictionet_layer_tcp.Tcp.single_row_idle_wake mem host = ok wake ∧
    wake ≠ 0#u64 ∧ now < wake ∧ host.clock < wake) ∨
  (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok 0#usize ∧
    host.owed_len = 0#usize ∧ host.deferred_mask = 0#u8) ∨
  (∃ count,
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count ∧
    host.owed_len = 0#usize ∧ host.deferred_mask = 0#u8 ∧
    ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
      row.owes = false ∧ now < row.incarnation.timers.wake ∧
        host.clock < row.incarnation.timers.wake) ∨
  (host.deferred_mask ≠ 0#u8 ∧
    host.clock = host.deferred_at ∧
    TcpLayerStepClock.clockAt now ≤ host.clock ∧
    (host.owed_len > 0#usize →
      (host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_OWED) ≠ 0#u8 ∧
      host.clock.val < fictionet_layer_tcp.seq.FAR.val - 1) ∧
    ∃ count,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count ∧
      ∀ (i : Usize) row, i < count →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
        row.owes = false ∧ host.clock < row.incarnation.timers.wake)

/-- Raw source invariant for `TcpSockets.due_at`: either already due at `now`,
written by `single_row_idle_wake`, written by `quiet_wake` (`count ≤ 1`), or
backed by an all-quiet table whose wakes are at least `due_at`. This shape is
preserved unconditionally by `single_row_idle_wake`, `egress_done`, and
`mark_input`. -/
def TcpDueCacheRaw
    (tcp : sockets.TcpMemory TM TE B G C O)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) (now : U64) : Prop :=
  ts.due_at ≤ now ∨
  (fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst ts.host =
      ok ts.due_at ∧ ts.due_at ≠ 0#u64) ∨
  (∃ count,
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      ts.host.rows = ok count ∧
    count ≤ 1#usize ∧
    (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).wake ts.host = ok ts.due_at) ∨
  (ts.host.owed_len = 0#usize ∧ ts.host.deferred_mask = 0#u8 ∧
    ∃ count,
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        ts.host.rows = ok count ∧
      ∀ (i : Usize) row, i < count →
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          ts.host.rows i = ok (some row) →
        row.owes = false ∧ ts.due_at ≤ row.incarnation.timers.wake)

/-- Semantic soundness of `TcpSockets.due_at` at `now`: whenever `egress_due`
returns `false` (`now < due_at`), TCP has no reservation, its clock is at most
`now`, and a concrete quiet-prepare reason holds. -/
def TcpDueCacheOk
    (tcp : sockets.TcpMemory TM TE B G C O)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) (now : U64) : Prop :=
  ts.due_at ≤ now ∨
  (now < ts.due_at ∧
    ts.host.prepared = .Nothing ∧
    ts.host.clock ≤ now ∧
    TcpQuietReason tcp.fictionet_layer_tcpmemoryMemoryInst ts.host now)

/-- When no named UDP sockets exist, every table slot has an empty TX queue. -/
def UdpNoNamedEmpty
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∀ count,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      us.udp.rows = ok count →
    us.count = 0#usize →
    ∀ (i : Usize) sock, i < count →
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        us.udp.rows i = ok (some sock) →
      sock.tx.len = 0#usize

/-- Soundness of the cached `udp_quiet` flag set by `SocketSet.pull_transports`. -/
def UdpQuietCacheOk
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop :=
  ss.udp_quiet = true →
    ss.udp.udp.send_error = none ∧
    sockets.udp.UdpSockets.waiting udp ss.udp = ok false

end Definitions

section TcpQuietHelpers

variable {TM B G C O : Type}

private theorem clockAt_lt_of_lt {now wake : U64} (h : now < wake) :
    TcpLayerStepClock.clockAt now < wake := by
  change (TcpLayerStepClock.clockAt now).val < wake.val
  rw [TcpLayerStepClock.clockAt_val]
  exact Nat.lt_of_le_of_lt (TcpLayerStepClock.callTime_le now) h

/-- Borrowing and offering a single quiet (or empty) TCP slot returns `none`
and preserves `RowsAgree` on the table writeback. -/
private theorem tcp_offer_quiet_at_agree
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {host : fictionet_layer_tcp.Tcp TM B G C O} {index : Usize} {now : U64}
    (quiet : ∀ row,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows index = ok (some row) →
      row.owes = false ∧ now < row.incarnation.timers.wake ∧ host.clock < row.incarnation.timers.wake) :
    ∃ rows',
      fictionet_layer_tcp.Tcp.offer mem host index now = ok (none, { host with rows := rows' }) ∧
      RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows rows' := by
  obtain ⟨found, back, hRow, hMut⟩ := rowsLaw.1 host.rows index
  cases found with
  | none =>
    refine ⟨back none, ?_, ?_⟩
    · rw [TcpEffect.Tcp.offer_eq, hMut, Std.bind_ok]
      simp only [uncurry_apply_pair]
    · rw [rowsLaw.2.2.2 host.rows index back hMut]
      exact Machines.Storage.RowsAgree.refl _ _
  | some row =>
    obtain ⟨hOwes, hEarly, hHostEarly⟩ := quiet row hRow
    obtain ⟨hCountEq, hRowsEq⟩ := rowsLaw.2.1 host.rows index row back hMut row
    refine ⟨back (some row), ?_, ⟨hCountEq.symm, fun i => ?_⟩⟩
    · rw [TcpEffect.Tcp.offer_eq, hMut, Std.bind_ok]
      simp only [uncurry_apply_pair]
      by_cases active : TcpLayerTier1.offerWakeActive row = true
      · by_cases hostLater : now < host.clock
        · simp only [active, hostLater, ↓reduceIte, Std.bind_ok, not_le_of_gt hHostEarly,
            hOwes, Bool.false_eq_true]
        · simp only [active, hostLater, ↓reduceIte, Std.bind_ok, not_le_of_gt hEarly,
            hOwes, Bool.false_eq_true]
      · simp only [active, ↓reduceIte, hOwes, Bool.false_eq_true]
    · rw [hRowsEq i]
      by_cases hEq : i = index
      · subst hEq; simpa using hRow
      · simp [hEq]

private theorem choose_len_walk1_quiet_agree
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (now : U64) (count start : Usize) (hs : start.val < count.val) :
    ∀ (rem : Nat) (host : fictionet_layer_tcp.Tcp TM B G C O) (cursor : Usize),
      cursor.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start cursor = rem →
      (∀ (i : Usize) row, i < count →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
        row.owes = false ∧ now < row.incarnation.timers.wake ∧ host.clock < row.incarnation.timers.wake) →
      ∃ rows',
        TcpEffect.Tcp.chooseLenWalk₁ mem now host count start cursor =
          ok (none, { host with rows := rows', prepared := .Nothing }) ∧
        RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows rows' := by
  intro rem
  induction rem with
  | zero =>
    intro host cursor hc hrem _
    have hpos := TcpEffect.Tcp.chooseLenRem_pos hs hc
    omega
  | succ rem ih =>
    intro host cursor hc hrem quiet
    obtain ⟨rows1, hOffer, hAgree1⟩ := tcp_offer_quiet_at_agree mem rowsLaw (host := host)
      (index := cursor) (now := now) (fun row hRead => quiet cursor row hc hRead)
    have hFits : cursor.val + (1#usize : Usize).val ≤ Usize.max := by
      have := count.hmax; scalar_tac
    obtain ⟨at1, hAdd, hAt1Val⟩ := Library.ok_of_spec (Usize.add_spec hFits)
    let nextCursor : Usize := if at1 = count then 0#usize else at1
    have hNextEq : (if at1 = count then ok 0#usize else ok at1) = ok nextCursor := by
      dsimp only [nextCursor]; split <;> rfl
    obtain ⟨hNextLt, _, _, hRemNext, _⟩ :=
      TcpEffect.Tcp.chooseLenStep_next hs hc (by simpa using hAt1Val) hNextEq
    rw [TcpEffect.Tcp.choose_len_loop1_eq mem now host count start cursor hs hc,
      hOffer, Std.bind_ok]
    simp only [uncurry_apply_pair, hAdd, Std.bind_ok, hNextEq]
    by_cases hDone : nextCursor = start
    · rw [ite_eq_left hDone]
      exact ⟨rows1, rfl, hAgree1⟩
    · rw [ite_eq_right hDone]
      have hRemEq : TcpEffect.Tcp.chooseLenRem count start nextCursor = rem := by
        have hStep := hRemNext hDone
        omega
      have quiet1 : ∀ (i : Usize) row, i < count →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 i = ok (some row) →
          row.owes = false ∧ now < row.incarnation.timers.wake ∧ host.clock < row.incarnation.timers.wake := by
        intro i row hi hRead
        exact quiet i row hi ((hAgree1.row i).trans hRead)
      obtain ⟨rows2, hRest, hAgree2⟩ := ih { host with rows := rows1 } nextCursor hNextLt hRemEq quiet1
      exact ⟨rows2, hRest, hAgree1.trans hAgree2⟩

private theorem choose_len_walk0_quiet_agree
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (now : U64) (count start : Usize) (hs : start.val < count.val) :
    ∀ (rem : Nat) (host : fictionet_layer_tcp.Tcp TM B G C O) (cursor : Usize),
      cursor.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start cursor = rem →
      (∀ (i : Usize) row, i < count →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
        row.owes = false ∧ now < row.incarnation.timers.wake ∧ host.clock < row.incarnation.timers.wake) →
      ∃ rows',
        TcpEffect.Tcp.chooseLenWalk₀ mem now host count start cursor =
          ok (none, { host with rows := rows', prepared := .Nothing }) ∧
        RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows rows' := by
  intro rem
  induction rem with
  | zero =>
    intro host cursor hc hrem _
    have hpos := TcpEffect.Tcp.chooseLenRem_pos hs hc
    omega
  | succ rem ih =>
    intro host cursor hc hrem quiet
    obtain ⟨rows1, hOffer, hAgree1⟩ := tcp_offer_quiet_at_agree mem rowsLaw (host := host)
      (index := cursor) (now := now) (fun row hRead => quiet cursor row hc hRead)
    have hFits : cursor.val + (1#usize : Usize).val ≤ Usize.max := by
      have := count.hmax; scalar_tac
    obtain ⟨at1, hAdd, hAt1Val⟩ := Library.ok_of_spec (Usize.add_spec hFits)
    let nextCursor : Usize := if at1 = count then 0#usize else at1
    have hNextEq : (if at1 = count then ok 0#usize else ok at1) = ok nextCursor := by
      dsimp only [nextCursor]; split <;> rfl
    obtain ⟨hNextLt, _, _, hRemNext, _⟩ :=
      TcpEffect.Tcp.chooseLenStep_next hs hc (by simpa using hAt1Val) hNextEq
    rw [TcpEffect.Tcp.choose_len_loop0_eq mem now host count start cursor hs hc,
      hOffer, Std.bind_ok]
    simp only [uncurry_apply_pair, hAdd, Std.bind_ok, hNextEq]
    by_cases hDone : nextCursor = start
    · rw [ite_eq_left hDone]
      exact ⟨rows1, rfl, hAgree1⟩
    · rw [ite_eq_right hDone]
      have hRemEq : TcpEffect.Tcp.chooseLenRem count start nextCursor = rem := by
        have hStep := hRemNext hDone
        omega
      have quiet1 : ∀ (i : Usize) row, i < count →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 i = ok (some row) →
          row.owes = false ∧ now < row.incarnation.timers.wake ∧ host.clock < row.incarnation.timers.wake := by
        intro i row hi hRead
        exact quiet i row hi ((hAgree1.row i).trans hRead)
      obtain ⟨rows2, hRest, hAgree2⟩ := ih { host with rows := rows1 } nextCursor hNextLt hRemEq quiet1
      exact ⟨rows2, hRest, hAgree1.trans hAgree2⟩

private theorem choose_rows_cold_loop_quiet_agree
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (now : U64) (count : Usize) :
    ∀ (fuel : Nat) (host : fictionet_layer_tcp.Tcp TM B G C O) (atIdx seen : Usize),
      count.val - seen.val = fuel →
      (seen.val < count.val → atIdx.val < count.val) →
      (∀ (i : Usize) row, i < count →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
        row.owes = false ∧ now < row.incarnation.timers.wake ∧ host.clock < row.incarnation.timers.wake) →
      ∃ rows',
        fictionet_layer_tcp.Tcp.choose_rows_cold_loop mem host now count atIdx seen =
          ok (none, { host with rows := rows' }) ∧
        RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows rows' := by
  intro fuel
  induction fuel with
  | zero =>
    intro host atIdx seen hfuel _ _
    have hGe : ¬ (seen < count) := by scalar_tac
    refine ⟨host.rows, ?_, Machines.Storage.RowsAgree.refl _ _⟩
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq, ite_eq_right hGe]
  | succ fuel ih =>
    intro host atIdx seen hfuel hat quiet
    have hSeenLt : seen < count := by scalar_tac
    have hAtLt : atIdx.val < count.val := hat hSeenLt
    obtain ⟨rows1, hOffer, hAgree1⟩ := tcp_offer_quiet_at_agree mem rowsLaw (host := host)
      (index := atIdx) (now := now) (fun row hRead => quiet atIdx row hAtLt hRead)
    obtain ⟨seen1, hAddS, hSeen1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨at1, hAddA, hAt1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    have quiet1 : ∀ (i : Usize) row, i < count →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 i = ok (some row) →
        row.owes = false ∧ now < row.incarnation.timers.wake ∧ host.clock < row.incarnation.timers.wake := by
      intro i row hi hRead
      exact quiet i row hi ((hAgree1.row i).trans hRead)
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq, ite_eq_left hSeenLt, hOffer, Std.bind_ok]
    simp only [uncurry_apply_pair, hAddS, hAddA, Std.bind_ok]
    by_cases hWrap : at1 = count
    · rw [ite_eq_left hWrap]
      obtain ⟨rows2, hRest, hAgree2⟩ := ih { host with rows := rows1 } 0#usize seen1
        (by omega) (fun h => by scalar_tac) quiet1
      exact ⟨rows2, hRest, hAgree1.trans hAgree2⟩
    · rw [ite_eq_right hWrap]
      have hNe : at1.val ≠ count.val := fun h => hWrap (UScalar.eq_of_val_eq h)
      obtain ⟨rows2, hRest, hAgree2⟩ := ih { host with rows := rows1 } at1 seen1
        (by omega) (fun _ => by omega) quiet1
      exact ⟨rows2, hRest, hAgree1.trans hAgree2⟩

/-- With no owed packets or deferrals and every row quiet before its wake,
`Tcp.prepare` returns `none` on any row-agreeing table and preserves `RowsAgree`. -/
theorem tcp_prepare_all_quiet_rows_related
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {host : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {joinedRows : C} {count : Usize}
    (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows joinedRows)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (noReservation : host.prepared = .Nothing)
    (quiet : ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
      row.owes = false ∧ now < row.incarnation.timers.wake ∧ host.clock < row.incarnation.timers.wake) :
    ∃ writtenRows,
      (tcpLayer mem).prepare { host with rows := joinedRows } now =
        ok (none, { host with rows := writtenRows }) ∧
      RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows writtenRows := by
  let hHost : fictionet_layer_tcp.Tcp TM B G C O := { host with rows := joinedRows }
  have hCountJ : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count hHost.rows = ok count :=
    same.count.symm.trans countRead
  have hNoOwed : ¬ (0#usize > 0#usize) := lt_irrefl _
  by_cases hPos : count > 0#usize
  · let start : Usize := if host.turn < count then host.turn else 0#usize
    have hStartEq : (if host.turn < count then ok host.turn else ok 0#usize) = ok start := by
      dsimp only [start]; split <;> rfl
    have hStartLt : start.val < count.val := TcpEffect.Tcp.chooseLenStart_lt hPos hStartEq
    have hQuietJ : ∀ (i : Usize) row, i < count →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row joinedRows i = ok (some row) →
        row.owes = false ∧ TcpLayerStepClock.clockAt now < row.incarnation.timers.wake ∧
          host.clock < row.incarnation.timers.wake := by
      intro i row hi hRead
      obtain ⟨hO, hE, hHE⟩ := quiet i row hi ((same.row i).trans hRead)
      exact ⟨hO, clockAt_lt_of_lt hE, hHE⟩
    obtain ⟨rows', hWalk, hAgree⟩ := choose_len_walk1_quiet_agree mem rowsLaw
      (TcpLayerStepClock.clockAt now) count start hStartLt
      (TcpEffect.Tcp.chooseLenRem count start start)
      { host with rows := joinedRows, owed_len := 0#usize, deferred_mask := 0#u8 } start
      hStartLt rfl hQuietJ
    refine ⟨rows', ?_, same.trans hAgree⟩
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem hHost now = _
    unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, Std.bind_ok]
    simp only [hHost, owed, deferred, hNoOwed, decide_false, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hCountJ, hPos, hStartEq, Std.bind_ok, hWalk,
      uncurry_apply_pair]
    rw [noReservation]
  · refine ⟨joinedRows, ?_, same⟩
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem hHost now = _
    unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, Std.bind_ok]
    simp only [hHost, owed, deferred, hNoOwed, decide_false, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hCountJ, hPos, Std.bind_ok, uncurry_apply_pair, noReservation]

/-- Under an active deferral at the current clock with every row quiet before
its wake, `Tcp.prepare` returns `none` on any row-agreeing table and preserves
`RowsAgree`. -/
theorem tcp_prepare_deferred_quiet_related
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {host : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {joinedRows : C} {count : Usize}
    (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows joinedRows)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count)
    (deferred : host.deferred_mask ≠ 0#u8)
    (clockAtDef : host.clock = host.deferred_at)
    (clockReached : TcpLayerStepClock.clockAt now ≤ host.clock)
    (owedDeferred : host.owed_len > 0#usize →
      (host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_OWED) ≠ 0#u8 ∧
      host.clock.val < fictionet_layer_tcp.seq.FAR.val - 1)
    (noReservation : host.prepared = .Nothing)
    (quiet : ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
      row.owes = false ∧ host.clock < row.incarnation.timers.wake) :
    ∃ writtenRows,
      (tcpLayer mem).prepare { host with rows := joinedRows } now =
        ok (none, { host with rows := writtenRows }) ∧
      RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows writtenRows := by
  let hHost : fictionet_layer_tcp.Tcp TM B G C O := { host with rows := joinedRows }
  have hCountJ : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count hHost.rows = ok count :=
    same.count.symm.trans countRead
  have hDefBne : (host.deferred_mask != 0#u8) = true := by simpa using deferred
  have hCallLe : Machines.callTime (TcpLayerStepClock.clockAt now) ≤ hHost.clock.val := by
    rw [TcpLayerStepClock.callTime_clockAt, ← TcpLayerStepClock.clockAt_val]
    exact clockReached
  have hStep : fictionet_layer_tcp.Tcp.step_clock mem hHost (TcpLayerStepClock.clockAt now) =
      ok (host.clock, hHost) :=
    TcpLayerStepClock.step_clock_of_le mem hHost (TcpLayerStepClock.clockAt now) hCallLe
  have hClear : fictionet_layer_tcp.Tcp.maybe_clear_deferred mem hHost host.clock = ok hHost := by
    rw [TcpEffect.Tcp.maybe_clear_deferred_eq]
    simp [hHost, clockAtDef]
  by_cases hOwed : host.owed_len > 0#usize
  · obtain ⟨hMaskOwed, hClockLt⟩ := owedDeferred hOwed
    have hMaskBne : ((host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_OWED) != 0#u8) = true := by
      simpa using hMaskOwed
    let start : Usize := if host.turn < count then host.turn else 0#usize
    have hStartEq : (if host.turn < count then ok host.turn else ok 0#usize) = ok start := by
      dsimp only [start]; split <;> rfl
    have hStartBound : (0#usize : Usize).val < count.val → start.val < count.val := by
      intro h0
      dsimp only [start]
      split
      · assumption
      · exact h0
    have hQuietCold : ∀ (i : Usize) row, i < count →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row joinedRows i = ok (some row) →
        row.owes = false ∧ host.clock < row.incarnation.timers.wake ∧
          host.clock < row.incarnation.timers.wake := by
      intro i row hi hRead
      obtain ⟨hO, hW⟩ := quiet i row hi ((same.row i).trans hRead)
      exact ⟨hO, hW, hW⟩
    obtain ⟨rows', hCold, hAgree⟩ := choose_rows_cold_loop_quiet_agree mem rowsLaw host.clock count
      count.val hHost start 0#usize (by simp) hStartBound hQuietCold
    obtain ⟨far1, hSub, hFar1Val⟩ := Library.ok_of_spec
      (U64.sub_spec (x := fictionet_layer_tcp.seq.FAR) (y := 1#u64)
        (by rw [fictionet_layer_tcp.seq.FAR_val]; decide))
    have hEffLt : host.clock < far1 := by
      change host.clock.val < far1.val
      have h1 : (1#u64 : U64).val = 1 := rfl
      omega
    refine ⟨rows', ?_, same.trans hAgree⟩
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem hHost now = _
    unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, Std.bind_ok]
    simp only [hHost, hDefBne, Bool.or_true, ↓reduceIte, hStep, Std.bind_ok, uncurry_apply_pair,
      hClear, hOwed, lift, hMaskBne, TcpEffect.Tcp.choose_rows_cold_eq, hCountJ, hStartEq, hCold,
      hSub, hEffLt]
    have hEq :
        ({ host with rows := rows', prepared := .Nothing } :
          fictionet_layer_tcp.Tcp TM B G C O) = { host with rows := rows' } := by
      rw [← noReservation]
    exact congrArg (fun next => ok (none, next)) hEq
  · by_cases hPos : count > 0#usize
    · let start : Usize := if host.turn < count then host.turn else 0#usize
      have hStartEq : (if host.turn < count then ok host.turn else ok 0#usize) = ok start := by
        dsimp only [start]; split <;> rfl
      have hStartLt : start.val < count.val := TcpEffect.Tcp.chooseLenStart_lt hPos hStartEq
      have hQuiet0 : ∀ (i : Usize) row, i < count →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row joinedRows i = ok (some row) →
          row.owes = false ∧ TcpLayerStepClock.clockAt now < row.incarnation.timers.wake ∧
            host.clock < row.incarnation.timers.wake := by
        intro i row hi hRead
        obtain ⟨hO, hW⟩ := quiet i row hi ((same.row i).trans hRead)
        exact ⟨hO, lt_of_le_of_lt clockReached hW, hW⟩
      obtain ⟨rows', hWalk, hAgree⟩ := choose_len_walk0_quiet_agree mem rowsLaw
        (TcpLayerStepClock.clockAt now) count start hStartLt
        (TcpEffect.Tcp.chooseLenRem count start start) hHost start hStartLt rfl hQuiet0
      refine ⟨rows', ?_, same.trans hAgree⟩
      change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        mem hHost now = _
      unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, Std.bind_ok]
      simp only [hHost, hDefBne, Bool.or_true, ↓reduceIte, hStep, Std.bind_ok, uncurry_apply_pair,
        hClear, hOwed, hCountJ, hPos, hStartEq, hWalk]
      have hEq :
          ({ host with rows := rows', prepared := .Nothing } :
            fictionet_layer_tcp.Tcp TM B G C O) = { host with rows := rows' } := by
        rw [← noReservation]
      exact congrArg (fun next => ok (none, next)) hEq
    · refine ⟨joinedRows, ?_, same⟩
      change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        mem hHost now = _
      unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, Std.bind_ok]
      simp only [hHost, hDefBne, Bool.or_true, ↓reduceIte, hStep, Std.bind_ok, uncurry_apply_pair,
        hClear, hOwed, hCountJ, hPos]
      have hEq :
          ({ host with rows := joinedRows, prepared := .Nothing } :
            fictionet_layer_tcp.Tcp TM B G C O) = { host with rows := joinedRows } := by
        rw [← noReservation]
      exact congrArg (fun next => ok (none, next)) hEq

/-- Any `TcpQuietReason` discharges `Tcp.prepare = ok (none, _)` across a
row-agreeing table while preserving `RowsAgree`. -/
theorem tcp_quiet_reason_prepare_none_related
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {host : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {joinedRows : C}
    (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows joinedRows)
    (noReservation : host.prepared = .Nothing)
    (reason : TcpQuietReason mem host now) :
    ∃ writtenRows,
      (tcpLayer mem).prepare { host with rows := joinedRows } now =
        ok (none, { host with rows := writtenRows }) ∧
      RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows writtenRows := by
  rcases reason with
    ⟨wake, fast, nz, early, hostEarly⟩ |
    ⟨hEmpty, hOwed, hDef⟩ |
    ⟨count, hCount, hOwed, hDef, hQuiet⟩ |
    ⟨hDef, hClockDef, hClockLe, hOwedDef, count, hCount, hQuiet⟩
  · have fastJoined : fictionet_layer_tcp.Tcp.single_row_idle_wake mem
        { host with rows := joinedRows } = ok wake := by
      unfold fictionet_layer_tcp.Tcp.single_row_idle_wake at fast ⊢
      simpa only [← same.count, ← same.row] using fast
    obtain ⟨writtenRows, hPrep, hAgree⟩ := TcpTop.single_row_idle_wake_prepare_none mem rowsLaw
      { host with rows := joinedRows } now wake fastJoined nz early hostEarly
    refine ⟨writtenRows, ?_, same.trans hAgree⟩
    have hEq : ({ host with rows := writtenRows, prepared := .Nothing } :
        fictionet_layer_tcp.Tcp TM B G C O) = { host with rows := writtenRows } := by
      rw [← noReservation]
    exact hPrep.trans (congrArg (fun next => ok (none, next)) hEq)
  · refine ⟨joinedRows, ?_, same⟩
    exact tcp_prepare_empty mem (host := { host with rows := joinedRows })
      (same.count.symm.trans hEmpty) hOwed hDef noReservation
  · exact tcp_prepare_all_quiet_rows_related mem rowsLaw same hCount hOwed hDef noReservation hQuiet
  · exact tcp_prepare_deferred_quiet_related mem rowsLaw same hCount hDef hClockDef hClockLe
      hOwedDef noReservation hQuiet

end TcpQuietHelpers

#print axioms tcp_prepare_all_quiet_rows_related
#print axioms tcp_prepare_deferred_quiet_related
#print axioms tcp_quiet_reason_prepare_none_related

end StackGlue.Poll
