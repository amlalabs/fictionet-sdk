import StackProofs.Top.Glue.PollCachedGuardsCore
import StackProofs.Top.Glue.PollReceivePrepPull
import FictionetStack.Groups.sockets_tcp_TcpSockets_sweep_leaving_loop
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_wake
import FictionetLayerUdp.Groups.Udp_wake_deferred_loop
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Effect.Tcp.EarliestNearMaxLoop
import TcpLayer.Effect.Tcp.LayerWake

/-! Cache-write preservation (`single_row_idle_wake`, `egress_done`, `mark_input`,
`pull_transports`) and closing-sweep idle wake invariants (`settle_pending`,
`finish_egress_poll`, empty UDP tables). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section TcpCacheWrites

variable {TM TE B G C O : Type}

private theorem u64_le_far (x : U64) : x ≤ fictionet_layer_tcp.seq.FAR := by
  have := fictionet_layer_tcp.seq.FAR_val
  scalar_tac

private theorem zero_and_deferred_owed :
    (0#u8 &&& fictionet_layer_tcp.DEFERRED_OWED) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  simp

/-- Writing a nonzero `single_row_idle_wake` tick into `due_at` establishes
`TcpDueCacheRaw` unconditionally. -/
theorem tcp_due_cache_raw_of_single_row_idle_wake
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts : sockets.tcp.TcpSockets TM TE B G C O} {now tick : U64}
    (fast : fictionet_layer_tcp.Tcp.single_row_idle_wake
      tcp.fictionet_layer_tcpmemoryMemoryInst ts.host = ok tick)
    (nz : tick ≠ 0#u64) :
    TcpDueCacheRaw tcp { ts with due_at := tick } now :=
  .inr (.inl ⟨fast, nz⟩)

/-- `TcpSockets.egress_done` preserves `TcpDueCacheRaw` for every `sent : Bool`. -/
theorem tcp_due_cache_raw_of_egress_done
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts after : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {sent : Bool}
    (prior : TcpDueCacheRaw tcp ts now)
    (done : sockets.tcp.TcpSockets.egress_done tcp ts sent = ok after) :
    TcpDueCacheRaw tcp after now := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  by_cases hKeep : (sent || ts.input) = true
  · simp only [hKeep, ↓reduceIte, ok.injEq] at done
    subst after
    exact prior
  · simp only [hKeep, Bool.false_eq_true, ↓reduceIte] at done
    obtain ⟨tick, hQuiet, hRest⟩ := Library.bind_ok_inv done
    have hAfter : { ts with due_at := tick, input := false, touched := true } = after :=
      Library.ok_inj hRest
    subst hAfter
    unfold sockets.tcp.TcpSockets.quiet_wake sockets.tcp.TcpSockets.rows
      fictionet_layer_tcp.Tcp.memory at hQuiet
    simp only [Std.bind_ok] at hQuiet
    obtain ⟨count, hCount, hQuiet⟩ := Library.bind_ok_inv hQuiet
    by_cases hLe : count ≤ 1#usize
    · simp only [hLe, ↓reduceIte] at hQuiet
      exact .inr (.inr (.inl ⟨count, hCount, hLe, hQuiet⟩))
    · simp only [hLe, ↓reduceIte, ok.injEq] at hQuiet
      subst tick
      exact .inl (by scalar_tac)

/-- `TcpSockets.mark_input` resets `due_at` to `0`, satisfying both
`TcpDueCacheRaw` and `TcpDueCacheOk`. -/
theorem tcp_due_cache_ok_of_mark_input
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts after : sockets.tcp.TcpSockets TM TE B G C O} {now : U64}
    (marked : sockets.tcp.TcpSockets.mark_input tcp ts = ok after) :
    TcpDueCacheRaw tcp after now ∧ TcpDueCacheOk tcp after now := by
  unfold sockets.tcp.TcpSockets.mark_input at marked
  obtain rfl := Library.ok_inj marked
  have hZero : (0#u64 : U64) ≤ now := by scalar_tac
  exact ⟨.inl hZero, .inl hZero⟩

/-- Writing a nonzero `single_row_idle_wake` tick into `due_at` establishes
`TcpDueCacheOk` whenever the host has no reservation and its clock is at most
`now`. -/
theorem tcp_due_cache_ok_of_single_row_idle_wake
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts : sockets.tcp.TcpSockets TM TE B G C O} {now tick : U64}
    (fast : fictionet_layer_tcp.Tcp.single_row_idle_wake
      tcp.fictionet_layer_tcpmemoryMemoryInst ts.host = ok tick)
    (nz : tick ≠ 0#u64)
    (noReservation : ts.host.prepared = .Nothing)
    (clockLe : ts.host.clock ≤ now) :
    TcpDueCacheOk tcp { ts with due_at := tick } now := by
  by_cases hDue : tick ≤ now
  · exact .inl hDue
  · have hLt : now < tick := lt_of_not_ge hDue
    exact .inr ⟨hLt, noReservation, clockLe,
      .inl ⟨tick, fast, nz, hLt, lt_of_le_of_lt clockLe hLt⟩⟩

/-- An all-closed (all-quiet, `wake = FAR`) TCP table satisfies both
`TcpDueCacheRaw` and `TcpDueCacheOk` for any `due_at` (including `U64.MAX` from
`TcpSockets.new`). -/
theorem tcp_due_cache_ok_of_all_closed
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {count : Usize}
    (countRead : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      ts.host.rows = ok count)
    (owed : ts.host.owed_len = 0#usize) (deferred : ts.host.deferred_mask = 0#u8)
    (noReservation : ts.host.prepared = .Nothing) (clockLe : ts.host.clock ≤ now)
    (closed : ∀ (i : Usize) row, i < count →
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        ts.host.rows i = ok (some row) →
      row.owes = false ∧ row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR) :
    TcpDueCacheRaw tcp ts now ∧ TcpDueCacheOk tcp ts now := by
  have hLeFar : ts.due_at ≤ fictionet_layer_tcp.seq.FAR := u64_le_far ts.due_at
  refine ⟨.inr (.inr (.inr ⟨owed, deferred, count, countRead, fun i row hi hRead =>
    let ⟨hO, hW⟩ := closed i row hi hRead
    ⟨hO, hW ▸ hLeFar⟩⟩)), ?_⟩
  by_cases hDue : ts.due_at ≤ now
  · exact .inl hDue
  · have hLt : now < ts.due_at := lt_of_not_ge hDue
    refine .inr ⟨hLt, noReservation, clockLe, .inr (.inr (.inl ⟨count, countRead, owed, deferred, ?_⟩))⟩
    intro i row hi hRead
    obtain ⟨hO, hW⟩ := closed i row hi hRead
    have hWakeLt : now < row.incarnation.timers.wake := lt_of_lt_of_le hLt (hW ▸ hLeFar)
    exact ⟨hO, hWakeLt, lt_of_le_of_lt clockLe hWakeLt⟩

/-- When `quiet_wake` produces a nonzero wake on a single-row undeferred host
whose clock is below `FAR / 2` and whose row does not owe a packet, that wake
equals `single_row_idle_wake`. -/
theorem quiet_wake_single_row_to_idle_wake
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts : sockets.tcp.TcpSockets TM TE B G C O} {wake : U64}
    {row : fictionet_layer_tcp.conn.Conn B G}
    (quiet : sockets.tcp.TcpSockets.quiet_wake tcp ts = ok wake)
    (nz : wake ≠ 0#u64)
    (countOne : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      ts.host.rows = ok 1#usize)
    (readRow : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      ts.host.rows 0#usize = ok (some row))
    (deferred : ts.host.deferred_mask = 0#u8)
    (clockLow : ts.host.clock.val < fictionet_layer_tcp.seq.FAR.val / 2)
    (notOwes : row.owes = false) :
    fictionet_layer_tcp.Tcp.single_row_idle_wake
      tcp.fictionet_layer_tcpmemoryMemoryInst ts.host = ok wake := by
  unfold sockets.tcp.TcpSockets.quiet_wake sockets.tcp.TcpSockets.rows
    fictionet_layer_tcp.Tcp.memory at quiet
  have hLe1 : (1#usize : Usize) ≤ 1#usize := le_refl _
  simp only [Std.bind_ok, countOne, hLe1, ↓reduceIte] at quiet
  rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq] at quiet
  simp only [deferred, lift, Std.bind_ok] at quiet
  have hAnd0 := zero_and_deferred_owed
  have hOwedZero : ts.host.owed_len = 0#usize := by
    by_cases hPos : ts.host.owed_len > 0#usize
    · simp only [hAnd0, hPos, decide_true, Bool.and_self, ↓reduceIte, ok.injEq] at quiet
      exact (nz quiet.symm).elim
    · scalar_tac
  have hNotPos : ¬ (0#usize > 0#usize) := lt_irrefl _
  simp only [hAnd0, hOwedZero, hNotPos, decide_false, Bool.false_and, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, countOne, Std.bind_ok] at quiet
  rw [TcpEffect.Tcp.earliest_loop_eq] at quiet
  have hLt01 : (0#usize : Usize) < 1#usize := by decide
  obtain ⟨oneV, hAdd01, hOneVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have hOneEq : oneV = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
  subst hOneEq
  simp only [hLt01, ↓reduceIte, readRow, Std.bind_ok, notOwes, Bool.false_eq_true, hAdd01] at quiet
  have hRowWake : (if row.incarnation.timers.wake < fictionet_layer_tcp.seq.FAR
      then ok row.incarnation.timers.wake else ok fictionet_layer_tcp.seq.FAR : Result U64) =
      ok row.incarnation.timers.wake := by
    by_cases hLt : row.incarnation.timers.wake < fictionet_layer_tcp.seq.FAR
    · rw [ite_eq_left hLt]
    · rw [ite_eq_right hLt]
      have hLe := u64_le_far row.incarnation.timers.wake
      have hEq : row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR :=
        UScalar.eq_of_val_eq (by
          have : ¬ (row.incarnation.timers.wake.val < fictionet_layer_tcp.seq.FAR.val) := hLt
          change row.incarnation.timers.wake.val ≤ fictionet_layer_tcp.seq.FAR.val at hLe
          omega)
      rw [hEq]
  rw [hRowWake, Std.bind_ok, TcpEffect.Tcp.earliest_loop_eq] at quiet
  have hNotLt11 : ¬ ((1#usize : Usize) < 1#usize) := lt_irrefl _
  obtain ⟨half, hDiv, hHalfVal⟩ := Library.ok_of_spec
    (U64.div_spec (x := fictionet_layer_tcp.seq.FAR) (y := 2#u64) (by decide))
  have hHalfLt : ts.host.clock < half := by
    change ts.host.clock.val < half.val
    have h2 : (2#u64 : U64).val = 2 := rfl
    rw [h2] at hHalfVal
    omega
  have hNotGe : ¬ (ts.host.clock ≥ half) := not_le.mpr hHalfLt
  simp only [hNotLt11, ↓reduceIte, hDiv, Std.bind_ok, hNotGe, decide_false, Bool.and_false,
    Bool.false_eq_true, ok.injEq] at quiet
  unfold fictionet_layer_tcp.Tcp.single_row_idle_wake
  have hMask0 : (0#usize ||| UScalar.cast .Usize 0#u8) = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_or, UScalar.cast_val_eq]
    simp
  simp only [hOwedZero, deferred, lift, Std.bind_ok, hMask0, ↓reduceIte, countOne, hLe1,
    hDiv, hHalfLt, readRow, notOwes, Bool.false_eq_true, quiet]

/-- `TcpSockets.egress_done` preserves `TcpDueCacheOk` when the host has no
reservation, its clock is at most `now`, and any `quiet_wake` write occurs on an
undeferred table whose row (if present) does not owe a packet. -/
theorem tcp_due_cache_ok_of_egress_done
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts after : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {sent : Bool}
    (prior : TcpDueCacheOk tcp ts now)
    (done : sockets.tcp.TcpSockets.egress_done tcp ts sent = ok after)
    (noReservation : ts.host.prepared = .Nothing)
    (clockLe : ts.host.clock ≤ now)
    (quietNonDeferred : (sent || ts.input) = false →
      ts.host.deferred_mask = 0#u8 ∧
      ∀ row,
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          ts.host.rows 0#usize = ok (some row) →
        row.owes = false) :
    TcpDueCacheOk tcp after now := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  by_cases hKeep : (sent || ts.input) = true
  · simp only [hKeep, ↓reduceIte, ok.injEq] at done
    subst after
    exact prior
  · have hKeepFalse : (sent || ts.input) = false := by simpa using hKeep
    obtain ⟨hDef, hRowQuiet⟩ := quietNonDeferred hKeepFalse
    simp only [hKeep, Bool.false_eq_true, ↓reduceIte] at done
    obtain ⟨tick, hQuiet, hRest⟩ := Library.bind_ok_inv done
    have hAfter : { ts with due_at := tick, input := false, touched := true } = after :=
      Library.ok_inj hRest
    subst hAfter
    by_cases hDue : tick ≤ now
    · exact .inl hDue
    · have hLt : now < tick := lt_of_not_ge hDue
      have hNz : tick ≠ 0#u64 := by
        intro h0; subst h0; exact (not_lt_of_ge (show (0#u64 : U64) ≤ now by scalar_tac)) hLt
      unfold sockets.tcp.TcpSockets.quiet_wake sockets.tcp.TcpSockets.rows
        fictionet_layer_tcp.Tcp.memory at hQuiet
      simp only [Std.bind_ok] at hQuiet
      obtain ⟨count, hCount, hQuiet⟩ := Library.bind_ok_inv hQuiet
      by_cases hLe1 : count ≤ 1#usize
      · simp only [hLe1, ↓reduceIte] at hQuiet
        rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq] at hQuiet
        simp only [hDef, lift, Std.bind_ok] at hQuiet
        have hAnd0 := zero_and_deferred_owed
        have hOwedZero : ts.host.owed_len = 0#usize := by
          by_cases hPos : ts.host.owed_len > 0#usize
          · simp only [hAnd0, hPos, decide_true, Bool.and_self, ↓reduceIte, ok.injEq] at hQuiet
            exact (hNz hQuiet.symm).elim
          · scalar_tac
        by_cases hZero : count = 0#usize
        · subst hZero
          exact .inr ⟨hLt, noReservation, clockLe, .inr (.inl ⟨hCount, hOwedZero, hDef⟩)⟩
        · have hCountOne : count = 1#usize := by scalar_tac
          subst hCountOne
          have hNotPos : ¬ (0#usize > 0#usize) := lt_irrefl _
          simp only [hAnd0, hOwedZero, hNotPos, decide_false, Bool.false_and, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, hCount, Std.bind_ok] at hQuiet
          rw [TcpEffect.Tcp.earliest_loop_eq] at hQuiet
          have hLt01 : (0#usize : Usize) < 1#usize := by decide
          simp only [hLt01, ↓reduceIte] at hQuiet
          obtain ⟨o, hRead0, hQuiet⟩ := Library.bind_ok_inv hQuiet
          refine .inr ⟨hLt, noReservation, clockLe,
            .inr (.inr (.inl ⟨1#usize, hCount, hOwedZero, hDef, ?_⟩))⟩
          intro i row hi hRead
          have hi0 : i = 0#usize := by scalar_tac
          subst hi0
          have hSome : o = some row := Library.ok_inj (hRead0.symm.trans hRead)
          subst hSome
          have hNotOwes : row.owes = false := hRowQuiet row hRead
          obtain ⟨oneV, hAdd01, hOneVal⟩ := Library.ok_of_spec
            (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
          have hOneEq : oneV = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
          subst hOneEq
          simp only [hNotOwes, Bool.false_eq_true, ↓reduceIte, hAdd01, Std.bind_ok] at hQuiet
          have hRowWake : (if row.incarnation.timers.wake < fictionet_layer_tcp.seq.FAR
              then ok row.incarnation.timers.wake
              else ok fictionet_layer_tcp.seq.FAR : Result U64) =
              ok row.incarnation.timers.wake := by
            by_cases hLtF : row.incarnation.timers.wake < fictionet_layer_tcp.seq.FAR
            · rw [ite_eq_left hLtF]
            · rw [ite_eq_right hLtF]
              have hLe := u64_le_far row.incarnation.timers.wake
              have hEq : row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR :=
                UScalar.eq_of_val_eq (by
                  have : ¬ (row.incarnation.timers.wake.val < fictionet_layer_tcp.seq.FAR.val) := hLtF
                  change row.incarnation.timers.wake.val ≤ fictionet_layer_tcp.seq.FAR.val at hLe
                  omega)
              rw [hEq]
          rw [hRowWake, Std.bind_ok, TcpEffect.Tcp.earliest_loop_eq] at hQuiet
          have hNotLt11 : ¬ ((1#usize : Usize) < 1#usize) := lt_irrefl _
          obtain ⟨half, hDiv, _⟩ := Library.ok_of_spec
            (U64.div_spec (x := fictionet_layer_tcp.seq.FAR) (y := 2#u64) (by decide))
          simp only [hNotLt11, ↓reduceIte, hDiv, Std.bind_ok] at hQuiet
          have hTickLe : tick ≤ row.incarnation.timers.wake := by
            split at hQuiet
            · rename_i hCond
              have hWakeFar : row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                exact hCond.1
              rw [hWakeFar]
              exact u64_le_far tick
            · have hEq : row.incarnation.timers.wake = tick := Library.ok_inj hQuiet
              rw [hEq]
          have hEarly : now < row.incarnation.timers.wake := lt_of_lt_of_le hLt hTickLe
          exact ⟨hNotOwes, hEarly, lt_of_le_of_lt clockLe hEarly⟩
      · simp only [hLe1, ↓reduceIte, ok.injEq] at hQuiet
        exact (hNz hQuiet.symm).elim

end TcpCacheWrites

section UdpCacheAndPrepare

variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- `SocketSet.pull_transports` unconditionally establishes `UdpQuietCacheOk`. -/
theorem udp_quiet_cache_ok_of_pull_transports
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {now : U64}
    (pulled : sockets.upper.SocketSet.pull_transports tcp udp ss now = ok ss') :
    UdpQuietCacheOk udp ss' := by
  unfold sockets.upper.SocketSet.pull_transports at pulled
  obtain ⟨⟨b, ts⟩, _, pulled⟩ := Library.bind_ok_inv pulled
  simp only [uncurry_apply_pair] at pulled
  obtain ⟨ts1, _, pulled⟩ := Library.bind_ok_inv pulled
  by_cases hNone : core.option.Option.is_none ss.udp.udp.send_error = true
  · simp only [hNone, ↓reduceIte] at pulled
    obtain ⟨quiet, hQuiet, pulled⟩ := Library.bind_ok_inv pulled
    obtain ⟨b2, hWait, hQEq⟩ := Library.bind_ok_inv hQuiet
    have hQVal := Library.ok_inj hQEq
    subst quiet
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte, ok.injEq] at pulled
      subst ss'
      intro _
      cases hErr : ss.udp.udp.send_error with
      | none => exact ⟨rfl, hWait⟩
      | some _ => simp [core.option.Option.is_none, hErr] at hNone
    | true =>
      simp only [not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at pulled
      obtain ⟨us, _, hDone⟩ := Library.bind_ok_inv pulled
      have hEq := Library.ok_inj hDone
      subst ss'
      intro hTrue
      cases hTrue
  · simp only [hNone, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at pulled
    obtain ⟨us, _, hDone⟩ := Library.bind_ok_inv pulled
    have hEq := Library.ok_inj hDone
    subst ss'
    intro hTrue
    cases hTrue

/-- Discharge `Udp.prepare = ok (none, { u with chosen := Usize.MAX })` from
either a cached `udp_quiet` bit, a pending `send_error`, or `waiting = false`. -/
theorem udp_prepare_none_of_not_waits
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (rowsLaw : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {us : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64} {count : Usize}
    (countRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      us.udp.rows = ok count)
    (noNamedEmpty : UdpNoNamedEmpty udp us)
    (noClear : us.udp.deferred_at = core.num.U64.MAX ∨ us.udp.deferred_at = now)
    (notMay : us.udp.send_error.isSome = true ∨
      sockets.udp.UdpSockets.waiting udp us = ok false) :
    (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare us.udp now =
      ok (none, { us.udp with chosen := core.num.Usize.MAX }) :=
  udp_not_may_prepare_none udp rowsLaw us now count countRead (noNamedEmpty count countRead)
    noClear notMay

end UdpCacheAndPrepare

section ClosingWakeInvariants

variable {TM UM TE UE B G C O U P Rows Addr : Type}

private theorem earliest_near_max_loop_closed
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rows : C) (count : Usize)
    (closed : ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row) →
      row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen) :
    ∀ (fuel : Nat) (atIdx : Usize),
      count.val - atIdx.val = fuel →
      fictionet_layer_tcp.Tcp.earliest_near_max_loop mem rows count atIdx =
        ok fictionet_layer_tcp.seq.FAR := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx hfuel
    have hGe : ¬ (atIdx < count) := by scalar_tac
    rw [TcpEffect.Tcp.earliest_near_max_loop_eq, ite_eq_right hGe]
  | succ fuel ih =>
    intro atIdx hfuel
    have hLt : atIdx < count := by scalar_tac
    obtain ⟨o, _, hRead, _⟩ := rowsLaw.1 rows atIdx
    obtain ⟨at1, hAdd, hAt1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hRest := ih at1 (by omega)
    rw [TcpEffect.Tcp.earliest_near_max_loop_eq, ite_eq_left hLt, hRead, Std.bind_ok]
    cases o with
    | none =>
      simp only [hAdd, Std.bind_ok, hRest]
    | some row =>
      rcases closed atIdx row hLt hRead with hSt | hSt <;>
        cases hF : row.incarnation.send.fin <;>
        cases hI : row.incarnation.idle <;>
        simp [hSt, hF, hI, fictionet_layer_tcp.alive.Conn.idle_on, hAdd, hRest]

private theorem earliest_loop_closed
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (host : fictionet_layer_tcp.Tcp TM B G C O) (count : Usize)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count)
    (closed : ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
      row.owes = false ∧ row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR ∧
        (row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen)) :
    ∀ (fuel : Nat) (atIdx : Usize),
      count.val - atIdx.val = fuel →
      fictionet_layer_tcp.Tcp.earliest_loop mem host.rows host.owed host.owed_start
        host.owed_len host.key host.cookies host.cookie_sent_at host.cookie_ack_mtu
        host.generation host.turn host.prepared host.built host.reports_owed
        host.advice_owed host.too_big host.device_mtu host.deferred_mask
        host.deferred_at host.clock host.flows count fictionet_layer_tcp.seq.FAR atIdx =
      ok fictionet_layer_tcp.seq.FAR := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx hfuel
    have hGe : ¬ (atIdx < count) := by scalar_tac
    rw [TcpEffect.Tcp.earliest_loop_eq, ite_eq_right hGe]
    obtain ⟨half, hDiv, _⟩ := Library.ok_of_spec
      (U64.div_spec (x := fictionet_layer_tcp.seq.FAR) (y := 2#u64) (by decide))
    simp only [hDiv, Std.bind_ok]
    by_cases hNear : host.clock ≥ half
    · simp only [hNear, decide_true, Bool.and_self, ↓reduceIte]
      rw [TcpEffect.Tcp.earliest_near_max_eq, countRead, Std.bind_ok]
      exact earliest_near_max_loop_closed mem rowsLaw host.rows count
        (fun i row hi hRead => (closed i row hi hRead).2.2) count.val 0#usize (by simp)
    · simp only [hNear, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | succ fuel ih =>
    intro atIdx hfuel
    have hLt : atIdx < count := by scalar_tac
    obtain ⟨o, _, hRead, _⟩ := rowsLaw.1 host.rows atIdx
    obtain ⟨at1, hAdd, hAt1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hRest := ih at1 (by omega)
    rw [TcpEffect.Tcp.earliest_loop_eq, ite_eq_left hLt, hRead, Std.bind_ok]
    cases o with
    | none =>
      simp only [hAdd, Std.bind_ok, hRest]
    | some row =>
      obtain ⟨hNotOwes, hFar, _⟩ := closed atIdx row hLt hRead
      have hNotLt : ¬ (fictionet_layer_tcp.seq.FAR < fictionet_layer_tcp.seq.FAR) := lt_irrefl _
      simp only [hNotOwes, Bool.false_eq_true, ↓reduceIte, hFar, hNotLt, Std.bind_ok, hAdd, hRest]

/-- An undeferred TCP host with no owed resets whose rows are all closed or
listening with `owes = false` and `wake = FAR` has wake `U64.MAX`. -/
theorem tcp_wake_max_of_all_closed
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {host : fictionet_layer_tcp.Tcp TM B G C O} {count : Usize}
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (closed : ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
      row.owes = false ∧ row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR ∧
        (row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen)) :
    (tcpLayer mem).wake host = ok core.num.U64.MAX := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
    mem host = _
  rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
  have hAnd0 := zero_and_deferred_owed
  have hNotPos : ¬ (0#usize > 0#usize) := lt_irrefl _
  simp only [owed, deferred, lift, Std.bind_ok, hAnd0, hNotPos, decide_false, Bool.false_and,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, countRead]
  have hLoop := earliest_loop_closed mem rowsLaw host count countRead closed count.val 0#usize (by simp)
  simpa only [owed, deferred, fictionet_layer_tcp.seq.FAR_eq] using hLoop

/-- `TcpSockets.settle_pending` unconditionally establishes the `PollWake`
`tcpIdle` invariant: if the post-settle table has `count = 0` and
`pending = false`, then `Tcp.wake` is `U64.MAX`. -/
theorem tcp_settle_pending_idle_wake
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts ts' : sockets.tcp.TcpSockets TM TE B G C O}
    (settled : sockets.tcp.TcpSockets.settle_pending tcp ts = ok ts') :
    ts'.count = 0#usize → ts'.pending = false →
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      tcp.fictionet_layer_tcpmemoryMemoryInst ts'.host = ok core.num.U64.MAX := by
  intro hCount hPending
  unfold sockets.tcp.TcpSockets.settle_pending at settled
  obtain ⟨⟨_, self1⟩, _, settled⟩ := Library.bind_ok_inv settled
  simp only [uncurry_apply_pair] at settled
  obtain ⟨anyLeaving, _, settled⟩ := Library.bind_ok_inv settled
  cases anyLeaving with
  | true =>
    simp only [↓reduceIte, ok.injEq] at settled
    subst ts'
    cases hPending
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at settled
    by_cases hZero : self1.count = 0#usize
    · simp only [hZero, ↓reduceIte] at settled
      obtain ⟨w, hWake, hRest⟩ := Library.bind_ok_inv settled
      have hEq := Library.ok_inj hRest
      subst ts'
      have hMax : w = core.num.U64.MAX := by simpa using hPending
      rw [← hMax]
      exact hWake
    · simp only [hZero, ↓reduceIte, ok.injEq] at settled
      subst ts'
      exact (hZero hCount).elim

/-- `SocketSet.finish_egress_poll` establishes the `PollWake` `tcpIdle`
invariant: when `touched && pending`, `settle_pending` proves it
unconditionally; otherwise it inherits the pre-sweep idle invariant. -/
theorem tcp_finish_egress_poll_idle_wake
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (finished : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, ss'))
    (preIdle : (ss.tcp.touched = false ∨ ss.tcp.pending = false) →
      ss.tcp.count = 0#usize → ss.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok core.num.U64.MAX) :
    ss'.tcp.count = 0#usize → ss'.tcp.pending = false →
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      tcp.fictionet_layer_tcpmemoryMemoryInst ss'.tcp.host = ok core.num.U64.MAX := by
  unfold sockets.upper.SocketSet.finish_egress_poll at finished
  cases hTouched : ss.tcp.touched with
  | false =>
    simp only [hTouched, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at finished
    obtain ⟨_, rfl⟩ := finished
    exact preIdle (.inl hTouched)
  | true =>
    simp only [hTouched, ↓reduceIte] at finished
    obtain ⟨⟨epoch', room'⟩, _, finished⟩ := Library.bind_ok_inv finished
    simp only [uncurry_apply_pair] at finished
    cases hPend : ss.tcp.pending with
    | true =>
      simp only [hPend, ↓reduceIte] at finished
      obtain ⟨ts', hSettle, hRest⟩ := Library.bind_ok_inv finished
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRest)
      exact tcp_settle_pending_idle_wake tcp hSettle
    | false =>
      simp only [hPend, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at finished
      obtain ⟨_, rfl⟩ := finished
      intro hCount _
      exact preIdle (.inr hPend) hCount hPend

private theorem udp_wake_deferred_loop_empty
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (rows : Rows) (count : Usize)
    (empty : ∀ (i : Usize) sock, i < count →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) →
      sock.tx.len = 0#usize) :
    ∀ (fuel : Nat) (atIdx : Usize),
      count.val - atIdx.val = fuel →
      fictionet_layer_udp.Udp.wake_deferred_loop mem rows count false atIdx =
        ok core.num.U64.MAX := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx hfuel
    have hGe : ¬ (atIdx < count) := by scalar_tac
    rw [fictionet_layer_udp.Udp.wake_deferred_loop.eq_def, ite_eq_right hGe]
    simp
  | succ fuel ih =>
    intro atIdx hfuel
    have hLt : atIdx < count := by scalar_tac
    obtain ⟨o, _, hRead, _⟩ := rowsLaw.1 rows atIdx
    obtain ⟨at1, hAdd, hAt1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hRest := ih at1 (by omega)
    rw [fictionet_layer_udp.Udp.wake_deferred_loop.eq_def, ite_eq_left hLt, hRead, Std.bind_ok]
    cases o with
    | none =>
      simp only [hAdd, Std.bind_ok, hRest]
    | some sock =>
      have hZero : sock.tx.len = 0#usize := empty atIdx sock hLt hRead
      have hNotPos : ¬ (sock.tx.len > 0#usize) := by rw [hZero]; decide
      simp only [hNotPos, ↓reduceIte, hAdd, Std.bind_ok, hRest]

/-- When every UDP row has an empty TX queue, `Udp.wake` returns `U64.MAX`
regardless of `deferred_at`. -/
theorem udp_wake_max_of_empty_rows
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : fictionet_layer_udp.Udp UM U P Rows Addr} {count : Usize}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count)
    (empty : ∀ (i : Usize) sock, i < count →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
      sock.tx.len = 0#usize) :
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      mem u = ok core.num.U64.MAX := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
  by_cases hDef : (u.deferred_at != core.num.U64.MAX) = true
  · rw [ite_eq_left hDef]
    unfold fictionet_layer_udp.Udp.wake_deferred
    rw [countRead, Std.bind_ok]
    exact udp_wake_deferred_loop_empty mem rowsLaw u.rows count empty count.val 0#usize (by simp)
  · rw [ite_eq_right hDef]
    have readable : ∀ i, ∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok row := by
      intro i
      obtain ⟨row, _, hRead, _⟩ := rowsLaw.1 u.rows i
      exact ⟨row, hRead⟩
    let start := if u.turn < count then u.turn else 0#usize
    have startIndex : (0#usize : Usize).val < count.val →
        start.val = (start.val + (0#usize : Usize).val) % count.val := by
      intro nonempty
      have fits : start.val < count.val := by
        unfold start
        split
        · assumption
        · exact nonempty
      change start.val = (start.val + 0) % count.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt fits]
    obtain ⟨answer, scanned, facts⟩ := UdpLayerRfc.next_sender_loop_spec mem u.rows count start.val
      readable count.val start 0#usize rfl (Nat.zero_le _) startIndex
    have noneFound : answer = none := by
      cases answer with
      | none => rfl
      | some index =>
        obtain ⟨sock, hRead, queued⟩ := facts.queued
        exact (queued (empty index sock facts.below hRead)).elim
    have noSender : fictionet_layer_udp.Udp.next_sender mem u = ok none := by
      unfold fictionet_layer_udp.Udp.next_sender
      rw [countRead, Std.bind_ok]
      by_cases fits : u.turn < count <;>
        simpa only [fits, ↓reduceIte, Std.bind_ok, start, noneFound] using scanned
    rw [noSender, Std.bind_ok]

/-- Discharge the `PollWake` `udpIdle` invariant directly from `UdpNoNamedEmpty`. -/
theorem udp_idle_wake_of_no_named_empty
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (rowsLaw : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {us : sockets.udp.UdpSockets UM UE U P Rows Addr} {count : Usize}
    (countRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      us.udp.rows = ok count)
    (noNamedEmpty : UdpNoNamedEmpty udp us) :
    us.count = 0#usize →
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      udp.fictionet_layer_udpmemoryMemoryInst us.udp = ok core.num.U64.MAX :=
  fun hZero => udp_wake_max_of_empty_rows udp.fictionet_layer_udpmemoryMemoryInst rowsLaw
    countRead (noNamedEmpty count countRead hZero)

end ClosingWakeInvariants

#print axioms tcp_due_cache_raw_of_single_row_idle_wake
#print axioms tcp_due_cache_raw_of_egress_done
#print axioms tcp_due_cache_ok_of_mark_input
#print axioms tcp_due_cache_ok_of_single_row_idle_wake
#print axioms tcp_due_cache_ok_of_all_closed
#print axioms quiet_wake_single_row_to_idle_wake
#print axioms tcp_due_cache_ok_of_egress_done
#print axioms udp_quiet_cache_ok_of_pull_transports
#print axioms udp_prepare_none_of_not_waits
#print axioms tcp_wake_max_of_all_closed
#print axioms tcp_settle_pending_idle_wake
#print axioms tcp_finish_egress_poll_idle_wake
#print axioms udp_wake_max_of_empty_rows
#print axioms udp_idle_wake_of_no_named_empty

end StackGlue.Poll
