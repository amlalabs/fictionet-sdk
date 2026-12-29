import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.PathRetry.Empty
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Seat
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvHeld

/-! # A row whose owed SYN gets its number

`seated_row`: `seat_syn_iss` keeps the clauses of the row, of its slot and of its last record. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {deviceMtu : Aeneas.Std.U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- With nothing in flight the scoreboard is empty. -/
private theorem board_empty {row : conn.Conn Bf Rn} (board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (none_ : row.send.una = row.send.max) :
    TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len = [] := by
  obtain ⟨-, apart, within⟩ := board
  cases runs : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len with
  | nil => rfl
  | cons x xs =>
    have wide : x.1 < x.2 := by
      rw [runs] at apart
      cases xs with
      | nil => exact apart
      | cons _ _ => exact apart.1
    have ⟨low, high⟩ := within x (runs ▸ List.mem_cons_self ..)
    have same : row.incarnation.send.una.val = row.incarnation.send.max.val := congrArg UScalar.val none_
    omega

theorem seated_row {cs : List (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat} {row seated : conn.Conn Bf Rn}
    {micros : U64} {stale : Inc Msg → Nat → List (Option Bool)} {handed : Inc Msg → Bool} (clauses : RowClauses laws config key row)
    (wf : RowSlotWf deviceMtu laws config cs.getLast? l nm row) (records : LastRecords deviceMtu (runsLaw laws) row cs)
    (lastOk : ∀ inc, cs.getLast? = some inc →
      inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (stale inc) (handed inc))
    (unsent : TcpEffect.synUnsent row = true) (reopened : row.reopen.from_tw = true → row.opened = .Passive)
    (run : seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros row.now =
        ok seated) :
    RowClauses laws config key seated ∧ RowSlotWf deviceMtu laws config cs.getLast? l nm seated ∧
      LastRecords deviceMtu (runsLaw laws) seated cs := by
  obtain ⟨isDue, opening, maxIss⟩ := (TcpEffect.synUnsent_true _).mp unsent
  have four : HasFourTuple row.state := by rcases opening with e | e <;> rw [show row.state = _ from e] <;> trivial
  have unaIss : row.send.una = row.send.iss := (clauses.syn_una_iss_sync four).1 opening
  have bounds := wf.connected four
  obtain ⟨inc, last, matched, generation⟩ := bounds.matched
  have rowReads := (records.last inc last).2.1
  obtain ⟨clean, noHandoff, -, noReduction, -⟩ := rowReads.seat_reads opening maxIss isDue
  obtain ⟨_, _, _, trace⟩ := lastOk inc last
  have finUnsent := fin_unsent_of_seat matched opening maxIss trace.events_ok
  have sendRoom := TcpLayerTopTimersOfferRowInputs.send_buf_len_le_u64_sub_limit wf.send_ring
  obtain ⟨wire, start, _, ran, startIs, startLow, startHigh, -, -, shape⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros row.now
  obtain rfl := ok_inj (run.symm.trans ran)
  have startCycle : start.val < seq.CYCLE.val + seq.CYCLE.val := by
    have := seq.CYCLE_val
    have := wire.hBounds
    simp at this
    omega
  subst shape
  have seatedMatches := TcpLayerTopTimersOfferRow.rmi_seat_syn_iss (chosenAt := TcpEffect.isnTime row.now micros)
    matched trace.1 trace.events_ok opening unaIss maxIss startLow startHigh le_rfl clean noReduction sendRoom
    (fun taken => (rowReads.isn_due_passive taken maxIss isDue).elim id reopened) rfl
  refine ⟨?_, ?_, ?_⟩
  · refine { clauses with
      cold_mask_sound := ⟨fun tx => clauses.cold_mask_sound.1 ?_, fun rx => clauses.cold_mask_sound.2 ?_⟩
      iss_lt := by show start.val < _; omega
      syn_una_iss_sync := fun _ => ⟨fun _ => rfl, fun _ => opening.imp id Or.inl⟩
      ts_offset_sync := fun live => by
        dsimp only [conn.Conn.send_cold]
        cases row.incarnation.send_cold.urgent_active <;> exact clauses.ts_offset_sync live
      pre_sync_clean := ⟨clauses.pre_sync_clean.1, clauses.pre_sync_clean.2.1, fun synSent =>
        have ⟨fin, empty, _, shift, early⟩ := clauses.pre_sync_clean.2.2 synSent
        ⟨fin, empty, Nat.le_succ _, shift, early⟩⟩
      send_max_le_buf := fun _ => by unfold textStart; dsimp only; omega }
    · unfold coldTx at tx ⊢
      dsimp only [conn.Conn.send_cold] at tx ⊢
      cases active : row.incarnation.send_cold.urgent_active <;> simp_all
    · unfold coldRx at rx ⊢
      dsimp only [conn.Conn.send_cold] at rx ⊢
      cases active : row.incarnation.send_cold.urgent_active <;> simp_all
  · exact { wf with
      sack_board := ⟨wf.sack_board.1, wf.sack_board.apart, fun x inside =>
        nomatch board_empty wf.sack_board (unaIss.trans maxIss.symm) ▸ inside⟩
      flight := wf.flight.of_unsent maxIss _ _ _ _
      initial_none := fun _ => by
        have none_ := wf.initial_none (by rw [maxIss]; exact Nat.le_succ _)
        dsimp only [conn.Conn.send_cold] at none_ ⊢
        cases row.incarnation.send_cold.urgent_active <;> exact none_
      deferred_first := fun _ => rfl
      closed := fun closed => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four closed).elim
      listener := fun listens => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four listens).elim
      connected := fun _ => { bounds with
        iss_min := startLow
        iss_le_una := le_rfl
        una_le_next := le_rfl
        next_le_max := le_rfl
        max_lt_limit := by dsimp only [conn.Conn.send]; omega
        send_room := ⟨room_span_le _ (by dsimp only [conn.Conn.send]; omega),
          sendCeil_seat bounds.send_room.2 isDue bounds.iss_min unaIss startCycle rfl rfl rfl rfl rfl
            fun at_ sent => finUnsent at_ sent⟩
        congestion_wf := ⟨bounds.congestion_wf.1, startLow, Nat.lt_of_lt_of_le startHigh (Nat.sub_le _ _)⟩
        fin_sent := fun at_ sent => (finUnsent at_ sent).elim
        matched := ⟨inc, last, seatedMatches, generation⟩ } }
  · exact records.of_kept
      (fun other known kept => seat_syn_iss_rowRecords kept opening maxIss unaIss wf.sack_board noHandoff isDue le_rfl rfl
        finUnsent
        (Option.some.inj (last.symm.trans known) ▸ earliestOutstanding_none_of_unsent matched four maxIss))
      (retry := fun retry fourSeat inc last =>
        have before := wf.flight.beforeSyn maxIss
        (retry fourSeat inc last).seat rfl before.1 before.2 rfl fun at_ sent => finUnsent at_ sent)

end TcpLayerTopRowsInvPlusPrepare
