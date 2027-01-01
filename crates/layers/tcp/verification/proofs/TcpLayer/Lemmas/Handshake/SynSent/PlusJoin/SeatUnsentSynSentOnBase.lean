import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SlotInvSeatSynIssUnsentSynSent
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentUnsentIdleFar
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Seat
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvHeld
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Lemmas.PathRetry.Empty
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 2: Virtual seating on `base` and `arrive_row_with_mtu` for unsent bare `<SYN>` -/

variable {M Bf Rn Rw Ow : Type}

theorem seat_unsent_synSent_on_base
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {bytes : Slice U8}
    {net : fictionet_proto_tcp.segment.Network} {ce : Bool} {nativeClock : U64}
    (baseRel : TcpTopRel mem laws config key cookieKey deviceMtu base l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu base cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws base cs l)
    (due : DueInv deviceMtu mem laws base cs l)
    (slot : SlotSome mem base at_ row)
    (state : row.state = .SynSent)
    (maxIss : row.send.max = row.send.iss)
    (before : row.now.val ≤ nativeClock.val)
    (quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR))
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (hRed : row.isn = .Due → row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : row.isn = .Due → ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      lastReductionOffset inc.agreed (entries inc.log) = none)
    (clockAt : nativeClock.val ≤ base.clock.val) :
    ∃ baseSeated rowSeat,
      SeatedUnsentBase mem laws config key cookieKey deviceMtu base baseSeated cs l h at_ row rowSeat
        decoded sg bytes net ce nativeClock := by
  let stepped : conn.Conn Bf Rn := { row with now := nativeClock }
  have hwakeFalse : seq.reached stepped.incarnation.timers.wake nativeClock = ok false :=
    reached_false quietAtClock
  have hng : ¬ (nativeClock > nativeClock) := fun hlt => Nat.lt_irrefl _ hlt
  have hnowStep : stepped.now = nativeClock := rfl
  have hrow1Step : { stepped with now := nativeClock } = stepped := rfl
  cases hisn : row.incarnation.isn with
  | Seated =>
    have harrEq : ∀ (offer : Bool), arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped base.key base.micros decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce offer nativeClock deviceMtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift) := by
      intro offer
      have hunsent : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst stepped = ok false := by
        rw [TcpLayerTopHandshakeSynSentTake.syn_unsent_synSent_spec _ _ _ _ stepped state]
        simp [stepped, hisn]
      have hstInc : stepped.incarnation.state = .SynSent := state
      simp only [TcpEffect.arrive_row_with_mtu_eq]
      rw [hnowStep]
      simp only [hng, ↓reduceIte, bind_ok]
      rw [hwakeFalse, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hrow1Step]
      rw [hstInc]
      dsimp only
      rw [hunsent, bind_ok]
      simp only [TcpLayerHas.has_eq, bind_ok, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    exact ⟨base, row, {
      rel := baseRel, rows := rows, notBefore := notBefore, due := due, slot := slot,
      clock_eq := rfl, owed_eq := rfl, owed_start_eq := rfl, owed_len_eq := rfl, key_eq := rfl,
      turn_eq := rfl, reports_owed_eq := rfl, advice_owed_eq := rfl,
      deferred_mask_eq := rfl, deferred_at_eq := rfl, count_eq := rfl, other_eq := fun _ _ => rfl,
      state_eq := state, max_iss := maxIss,
      now_from := le_rfl, now_le := before, gen_eq := rfl, ends_eq := rfl, timers_eq := rfl, recv_eq := rfl,
      recv_cold_eq := rfl, agreed_eq := rfl, ecn_eq := rfl, retrans_eq := rfl, opened_eq := rfl,
      settings_eq := rfl, tos_eq := rfl, hop_eq := rfl, reports_eq := rfl,
      ts_bytes_eq := rfl, ts_bytes_at_eq := rfl, path_mss_eq := rfl, active_ts_offer_eq := rfl,
      rxRcvNxt_eq := rfl, rxRcvWnd_eq := rfl, rxRcvNxt_clk_eq := rfl, rxRcvWnd_clk_eq := rfl,
      send_mss_eq := fun _ _ hv => hv, arrive_row_eq := harrEq,
      records := fun _ old => old, isn_seated := hisn, fresh_iss := fun _ prior => prior hisn }⟩
  | Due =>
    obtain ⟨iss1, start, row2, hSeatRun, hStartEq, hStartLo, hStartHi, _, _, hRow2Eq⟩ :=
      TcpLayerTopTimersEmitRow.seat_syn_iss_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        stepped base.key base.micros nativeClock
    let rowSeat : conn.Conn Bf Rn :=
      { row with
        now := nativeClock,
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.isn_chosen_at := TcpEffect.isnTime nativeClock base.micros,
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold }
    have hRow2AsSeat : row2 = rowSeat := hRow2Eq
    have freshIss : row.reopen.from_tw = false →
        TcpLayerTopTimersEmitRow.FreshIssSelected base.key rowSeat ∧
          rowSeat.incarnation.isn_chosen_at.val / 1000 ≤ nativeClock.val := by
      intro fresh
      obtain ⟨selected, chosenAt⟩ := TcpLayerTopTimersEmitRow.freshIssSelected_of_seat
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (row := stepped) fresh hSeatRun
      rw [hRow2AsSeat] at selected chosenAt
      exact ⟨selected.frame rfl rfl rfl,
        chosenAt ▸ TcpEffect.isnTime_ms _ _⟩
    have ⟨cnt, hcnt, hlt, hread⟩ := slot
    obtain ⟨_, back, erow, emut⟩ := laws.rows.1 base.rows at_
    rw [hread] at erow
    obtain rfl := ok_inj erow
    obtain ⟨ecount, eread⟩ := laws.rows.2.1 base.rows at_ row back emut rowSeat
    let baseSeated : Tcp M Bf Rn Rw Ow := { base with rows := back (some rowSeat) }
    have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem base baseSeated at_ rowSeat :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
        key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
        count := ecount,
        other := fun j hj => by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some rowSeat)) j = _
          rw [eread, ite_eq_right hj]
        at_row := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some rowSeat)) at_ = _
          rw [eread, ite_eq_left rfl] }
    have four : HasFourTuple row.state := by rw [state]; trivial
    have hUnaIss : row.send.una = row.send.iss :=
      (rows.syn_una_iss_sync at_ row slot four).1 (Or.inl state)
    have hFinUnsent : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
      obtain ⟨inc0, hlast0, hm0, _⟩ := ((rows.slot_wf at_ row slot).connected four).matched
      obtain ⟨_, _, _, trace0⟩ :=
        (reads.1 _ hm0.in_names).2.2.2.2.2.2.2.2 inc0 (List.mem_of_getLast? hlast0)
      exact TcpLayerTopRowsInvPlusPrepare.fin_unsent_of_seat hm0 (Or.inl state) maxIss
        trace0.events_ok
    have hUrg : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val :=
      send_buf_len_le_u64_sub_limit (rows.slot_wf at_ row slot).send_wf
    have hRedVal : row.ecn.reduced_until.val < seq.CYCLE.val := hRed hisn
    obtain ⟨relS, rowsS, nbS, dueS⟩ :=
      TcpLayerTopTimersTickFrame.rel_of_slot_update_observed_unreopened baseRel reads rows notBefore due slot hup id id
        rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl (by simp [rowPendingReports, rowSeat]) id
        (fun inc hmem matched => by
          obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
          exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss matched trace.1
            trace.events_ok (Or.inl state) hUnaIss maxIss hStartLo hStartHi
            before hRedVal
            (hNoRed hisn inc (TcpLayerTopTimersOfferRow.last_of_matched reads matched hmem)) hUrg
            (fun hs => absurd (state.symm.trans hs) (fun h => conn.State.noConfusion h)) rfl)
        (fun inv => slotInv_seat_syn_iss_unsent_synSent (row := stepped) (seated := rowSeat)
          reads (TcpLayerTopTimersTickNow.slotInv_now_bump inv before clockAt) state maxIss hStartLo hStartHi hisn
          (by
            have hi : iss1.val < 4294967296 := by have := iss1.hBounds; simpa using this
            have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
            omega)
          hRedVal (hNoRed hisn) rfl
          (fun fresh => by
            obtain ⟨selected, before⟩ := freshIss fresh
            rw [baseRel.clock_inv.key_eq] at selected
            exact ⟨selected, Nat.le_trans before clockAt⟩))
        (fun _ past _ _ _ => past.frame rfl rfl rfl rfl (Or.imp_left fun flies => (Nat.lt_irrefl _ flies).elim)
          (probe := fun _ _ _ on => absurd (TcpEffect.probing_iff.mp on).2.2.1 (Nat.lt_irrefl _)))
        (.inl rfl)
    have slotS : SlotSome mem baseSeated at_ rowSeat :=
      ⟨cnt, ecount.trans hcnt, hlt, hup.at_row⟩
    have records : (row.isn = .Due → row.retrans.first_handoff = .None) →
        RecordsInv deviceMtu laws base cs → RecordsInv deviceMtu laws baseSeated cs := fun noHandoff old =>
      TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate old hup slot (fun _ _ => rfl)
        (fun last => by
          rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (at_ := at_) (row := row)
            (row' := rowSeat) rfl]
          exact last.of_kept (fun _ lastInc hr0 =>
            TcpLayerTopRowsInvPlusPrepare.seat_syn_iss_rowRecords (eff := nativeClock) (start := start)
              hr0 (Or.inl state) maxIss hUnaIss (rows.slot_wf at_ row slot).sack_board (noHandoff hisn) hisn before rfl hFinUnsent
              (TcpLayerTopRowsInvPlusPrepare.earliestOutstanding_none_of_unsent
                (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rows slot four
                  lastInc).2.2.2 four maxIss))
            (retry := fun retry fourSeat inc0 lastInc0 =>
              have before := ((rows.slot_wf at_ row slot).flight.beforeSyn maxIss)
              (retry fourSeat inc0 lastInc0).seat rfl before.1 before.2 rfl
                (fun at_ sent => hFinUnsent at_ sent)))
    have scEq : rowSeat.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        rowSeat.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
        rowSeat.send_cold.path_mss = row.send_cold.path_mss ∧
        rowSeat.send_cold.active_ts_offer = row.send_cold.active_ts_offer := by
      dsimp only [rowSeat, conn.Conn.send_cold]
      cases row.incarnation.send_cold.urgent_active <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have smssEq : ∀ b v,
        arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss b = ok v →
        arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst rowSeat decoded.options.mss b = ok v := by
      intro b v hv
      obtain ⟨vS, hvS⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        rowSeat decoded.options.mss b
      have valR := TcpLayerTier1.send_mss_for_val _ _ _ _ row decoded.options.mss b v hv
      have valS := TcpLayerTier1.send_mss_for_val _ _ _ _ rowSeat decoded.options.mss b vS hvS
      have offerEq : TcpLayerUser.connSynTimestampOffer rowSeat =
          TcpLayerUser.connSynTimestampOffer row := by
        unfold TcpLayerUser.connSynTimestampOffer
        have hactEq : rowSeat.incarnation.send_cold.active_ts_offer =
            row.incarnation.send_cold.active_ts_offer := scEq.2.2.2
        rw [hactEq]
      have eqVal : vS = v := UScalar.eq_of_val_eq (by
        rw [valS, valR]
        have hpEq : rowSeat.incarnation.send_cold.path_mss =
            row.incarnation.send_cold.path_mss := scEq.2.2.1
        rw [hpEq, offerEq])
      rwa [eqVal] at hvS
    have harrEq : ∀ (offer : Bool), arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst stepped base.key base.micros decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce offer nativeClock deviceMtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { rowSeat with now := nativeClock }
        decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
        rowSeat.agreed.receive_shift) := by
      intro offer
      have hunsent : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst stepped = ok true := by
        rw [TcpLayerTopHandshakeSynSentTake.syn_unsent_synSent_spec _ _ _ _ stepped state]
        have hm : stepped.send.max = stepped.send.iss := maxIss
        simp [stepped, hisn, hm]
      have hstInc : stepped.incarnation.state = .SynSent := state
      simp only [TcpEffect.arrive_row_with_mtu_eq]
      rw [hnowStep]
      simp only [hng, ↓reduceIte, bind_ok]
      rw [hwakeFalse, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hrow1Step]
      rw [hstInc]
      dsimp only
      rw [hunsent, bind_ok]
      simp only [TcpLayerHas.has_eq, bind_ok, noAck, noRst, synSet]
      rw [ite_eq_left (by decide), hSeatRun, bind_ok, hRow2AsSeat]
    exact ⟨baseSeated, rowSeat, {
      rel := relS, rows := rowsS, notBefore := nbS, due := dueS, slot := slotS,
      clock_eq := rfl, owed_eq := rfl, owed_start_eq := rfl, owed_len_eq := rfl, key_eq := rfl,
      turn_eq := rfl, reports_owed_eq := rfl, advice_owed_eq := rfl,
      deferred_mask_eq := rfl, deferred_at_eq := rfl, count_eq := ecount, other_eq := hup.other,
      state_eq := state, max_iss := rfl,
      now_from := before, now_le := le_rfl, gen_eq := rfl, ends_eq := rfl, timers_eq := rfl, recv_eq := rfl,
      recv_cold_eq := rfl, agreed_eq := rfl, ecn_eq := rfl, retrans_eq := rfl, opened_eq := rfl,
      settings_eq := rfl, tos_eq := rfl, hop_eq := rfl, reports_eq := rfl,
      ts_bytes_eq := scEq.1, ts_bytes_at_eq := scEq.2.1,
      path_mss_eq := scEq.2.2.1, active_ts_offer_eq := scEq.2.2.2,
      rxRcvNxt_eq := by simp [TcpLayerTopDataGeneralRx.rxRcvNxt, rowSeat, state],
      rxRcvWnd_eq := by simp [TcpLayerTopDataGeneralRx.rxRcvWnd, rowSeat, state],
      rxRcvNxt_clk_eq := by simp [TcpLayerTopDataGeneralRx.rxRcvNxt, rowSeat, state],
      rxRcvWnd_clk_eq := by simp [TcpLayerTopDataGeneralRx.rxRcvWnd, rowSeat, state],
      send_mss_eq := smssEq, arrive_row_eq := harrEq,
      records := records, isn_seated := rfl, fresh_iss := fun fresh _ => freshIss fresh }⟩

end TcpLayerTopHandshakeSynSentPlusJoin
