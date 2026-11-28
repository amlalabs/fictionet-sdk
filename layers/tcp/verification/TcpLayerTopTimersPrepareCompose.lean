import TcpLayerTopTimersOfferRowInputs
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersRowEmit
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersColdReset
import TcpLayerTopTimersFinished
import TcpLayerTopPhases
import TcpLayerTopDataUser

/-! # Phase 4 (`TcpLayerTopTimersPrepareCompose`): unified `PrepareStep` composition and `OfferRowResidual` audit

Composes all landed Phase 4 timer producers into drop-in `TcpLayerTopPhases.PrepareStep`
and `TcpLayerTopPhases.Phase4Timers` builders, and verifies the exact native behavior of
the 4 `OfferRowResidual` clauses from `TcpLayerTopTimersOfferRowInputs`:

1. **`prepareStep_of_live_inputs` / `phaseFourTimers_of_live_inputs`**:
   Wires:
   * `TcpLayerTopTimersProgressWrap.prepare_owed_reset_step` (queued unblocked reset)
   * `TcpLayerTopTimersProgressWrap.prepare_records_of_offers_at_prior` +
     `TcpLayerTopTimersOfferRow.offer_row_records_at_prior` +
     `TcpLayerTopTimersOfferRowInputs.offerRowInputs_of_residual` +
     `TcpLayerTopTimersOfferRowInputs.dueOffer_of_tick_inputs`
   * `TcpLayerTopTimersColdReset.timerResetColdFallback_live`
   * `TcpLayerTopTimersBurstHost.prepare_row_payload_bound`
   * `TcpLayerTopTimersRowEmit.timer_row_emit` with `RowEmitInputs`
   * `timerRowUnsent` (pending unsent-row producer)
   * `TcpLayerTopTimersRowDeferred.timerRowDeferred_live`
   * `TcpLayerTopTimersFinished.prepare_none_continuations`

2. **`prepareStep_of_plus_inputs` / `phaseFourTimers_of_plus_inputs`**:
   Uses `TcpLayerTopRowsInvPlus` (`RowsInvPlus`) +
   `TcpLayerTopTimersTickRecordInputs.timerTickRecordInputs_of_rowsInvPlus` to
   close `DueOfferReceipt` from `TickRecordResidual` + `TickDeferredReceipt`.

3. **Audit of the 4 `OfferRowResidual` clauses against `RowsInvPlus` + `NotBeforeInv` + `DueInv`:**
   * `rto_gap` (`owes = true` or `¬ HasFourTuple`): holds in reachable Rust when `HasFourTuple`
     (`output.rs::retransmit_timeout` re-arms `timers.retransmit`), but is not carried by
     `DueInv.unacked_rto_armed` (weakened to `RowReadyOrDeferred`) or `RowRecords`.
   * `seat_reduced`: holds in reachable Rust (`EcnState::OFF` keeps `reduced_until = 0`
     while `isn = .Due`), but is not bounded below `seq.CYCLE` by `RowMatchesInc.ecn_sync`
     or `RowsInv.slot_wf`.
   * `seat_urgent`: **native code counterexample (`send_written_urgent_zero_inactive`)** —
     calling `SEND` of `0` bytes with `urgent = true` on a fresh `SynSent` row (`isn = .Due`,
     `send_buffer.len = 0`) leaves `send_cold.urgent_active = false`, violating
     `OfferRowInputs.seatClean`'s `urgent_active = true` requirement at `off = 0`.
   * `denied_syn_next` (outside SYN-SENT): the native witness
     `check_retrans_r1_r2_denies_over_r2` shows `plan_row` clears `owes := false` (and
     `persist := FAR`) once R2 has elapsed past R1. In SYN-SENT with `send.next = iss`, and
     with `una = next < max` on a zero window, that state is reachable; `DueInv`'s
     `active_open_syn_due` and `zwp_armed` take it through the armed retransmit timer, so
     the residual no longer asks for it there.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (RowsInvPlus RecordsInv)
open TcpLayerTopTimersChosen (effNow)
open TcpLayerTopTimersOfferRow (DueOfferReceipt IdleRestartReceipt offer_row_records_at_prior)
open TcpLayerTopTimersOfferRowInputs (OfferRowResidual dueOffer_of_tick_inputs
  offerRowInputs_of_residual)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TickDeferredReceipt offer_due_records)
open TcpLayerTopTimersTickRecordInputs (TickRecordResidual timerTickRecordInputs_of_rowsInvPlus)
open TcpLayerTopTimersRowEmit (RowEmitInputs timer_row_emit)
open TcpLayerTopTimersRowDeferred (timerRowDeferred_live)
open TcpLayerTopTimersColdReset (timerResetColdFallback_live)
open TcpLayerTopTimersProgressWrap (prepare_owed_reset_step prepare_records_of_offers_at_prior)
open TcpLayerTopTimersBurstHost (prepare_some_spec prepare_row_payload_bound)
open TcpLayerTopTimersFinished (prepare_none_continuations)
open TcpLayerTopAssembly (Phase4Timers)
open TcpLayerTopPhases (PrepareStep phase_four_timers)
open TcpLayerScoreboard (ok_inj ok_of_spec)
open TcpLayerTopDataRing (ring_room_spec)
open TcpLayerTopDataUser (user_send_refusal_spec max64_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersPrepareCompose

section Compose

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Close `DueOfferReceipt` directly from `RowsInvPlus` (`plusRecords`),
`TickRecordResidual`, and `TickDeferredReceipt`. -/
theorem dueOffer_of_plus_inputs
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordResidual laws cs i row (effNow s now))
    (tickDeferred : TickDeferredReceipt laws config key) :
    DueOfferReceipt mem laws config key := by
  intro s cs l h i row back now rel reads rows notBefore due slot mutable hDue hDef
  have rowsPlus : RowsInvPlus mem laws config key s cs l := ⟨rows, plusRecords rel reads rows⟩
  have tickInputs := timerTickRecordInputs_of_rowsInvPlus now rel reads rowsPlus slot
    (tickResidual now rel slot)
  obtain ⟨ticked, planned, planBack, hCall, hSlot, hMut, hFrame, hRecords, hAtClk, hOnClk⟩ :=
    offer_due_records now rel reads rows notBefore due slot mutable hDue hDef tickInputs tickDeferred
  obtain ⟨esTick, hRel, hAtTick, _, cs', hReads', hRows', hNb', hDue', _, hOnTick⟩ := hRecords
  have hClock : ticked.clock = effNow s now := by
    simpa only using hFrame.clock
  exact ⟨ticked, planned, planBack, esTick, cs', hCall, hSlot, hMut, hClock,
    hRel, hReads', hRows', hNb', hDue', hAtTick, hOnTick, hAtClk, hOnClk⟩

private theorem prepareStep_of_dueOffer
    (dueOffer : DueOfferReceipt mem laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    PrepareStep mem laws config key := by
  intro s l h now rel
  by_cases hcase : s.owed_len.val > 0 ∧
      ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
        s.deferred_at ≠ effNow s now)
  · obtain ⟨o, s', es, run, _, kept, timed, rest, hnone⟩ :=
      prepare_owed_reset_step mem now rel hcase.1 hcase.2
    exact ⟨o, s', es, run, kept, timed, rest, hnone⟩
  · have hrem : s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = effNow s now) := by
      by_cases hemp : s.owed_len = 0#usize
      · exact Or.inl hemp
      · right
        have hpos : s.owed_len.val > 0 :=
          Nat.pos_of_ne_zero (fun z => hemp (UScalar.eq_of_val_eq z))
        by_cases hbit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact absurd ⟨hpos, Or.inl hbit⟩ hcase
        · refine ⟨hbit, ?_⟩
          by_contra hne
          exact hcase ⟨hpos, Or.inr hne⟩
    obtain ⟨_, _, rows, _, _⟩ := rel.witness
    obtain ⟨count, counted, _⟩ := rows.count_ok
    obtain ⟨o, s', es, run, kept, timed, onTime⟩ :=
      prepare_records_of_offers_at_prior mem now rel count counted
        (fun asked current prior i hAsked currRel priorAt _ => by
          obtain ⟨present, back, actual, write⟩ := laws.rows.1 current.rows i
          cases present with
          | none =>
            have offerNone : Tcp.offer mem current i asked = ok (none, current) := by
              unfold Tcp.offer
              rw [write, bind_ok]
              have hback := laws.rows.2.2.2 current.rows i back write
              simp [hback]
            refine ⟨none, current, [], offerNone, by simpa only [List.append_nil] using currRel, ?_, ?_⟩
            · intro _ hmem; cases hmem
            · intro hrec; simpa only [List.append_nil] using hrec
          | some row =>
            exact offer_row_records_at_prior mem now asked rel hAsked currRel priorAt actual
              dueOffer idleRestart (fun {_ _ _} now0 {_ _} rel0 slot0 =>
                offerRowInputs_of_residual mem now0 rel0 slot0 (offerResidual now0 rel0 slot0)))
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq
      subst o
      obtain ⟨_, hreset | ⟨at_, row, hrow, _, _⟩⟩ := prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          timerResetColdFallback_live now hd rel hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨prepare_row_payload_bound rel run hrow, trivial, onTime,
          timer_row_emit rowEmitInputs now hd at_ rel run hrow kept,
          timerRowUnsent now hd at_ rel run hrow kept,
          timerRowDeferred_live now hd at_ rel run hrow kept⟩
    · intro eq
      subst o
      exact prepare_none_continuations mem now rel run kept onTime

/-- Unified `PrepareStep` builder plugging all landed Phase 4 timer modules
(`prepare_owed_reset_step`, `prepare_records_of_offers_of_inputs`,
`timerResetColdFallback_live`, `timer_row_emit`, `timerRowDeferred_live`, and
`prepare_none_continuations`) together with `timerRowUnsent`. -/
theorem prepareStep_of_live_inputs
    (tickInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (tickDeferred : TickDeferredReceipt laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    PrepareStep mem laws config key :=
  prepareStep_of_dueOffer mem (dueOffer_of_tick_inputs mem tickInputs tickDeferred)
    idleRestart offerResidual rowEmitInputs timerRowUnsent

/-- Unified `Phase4Timers` instance powered by `prepareStep_of_live_inputs`. -/
theorem phaseFourTimers_of_live_inputs
    (tickInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (tickDeferred : TickDeferredReceipt laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    Phase4Timers mem laws config key :=
  phase_four_timers
    (prepareStep_of_live_inputs mem tickInputs tickDeferred idleRestart offerResidual
      rowEmitInputs timerRowUnsent)

/-- `RowsInvPlus`-powered `PrepareStep` replacing `TickRecordInputs` with
`TcpLayerTopTimersTickRecordInputs.timerTickRecordInputs_of_rowsInvPlus`. -/
theorem prepareStep_of_plus_inputs
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordResidual laws cs i row (effNow s now))
    (tickDeferred : TickDeferredReceipt laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    PrepareStep mem laws config key :=
  prepareStep_of_dueOffer mem (dueOffer_of_plus_inputs mem plusRecords tickResidual tickDeferred)
    idleRestart offerResidual rowEmitInputs timerRowUnsent

/-- Unified `Phase4Timers` instance powered by `prepareStep_of_plus_inputs`. -/
theorem phaseFourTimers_of_plus_inputs
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordResidual laws cs i row (effNow s now))
    (tickDeferred : TickDeferredReceipt laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    Phase4Timers mem laws config key :=
  phase_four_timers
    (prepareStep_of_plus_inputs mem plusRecords tickResidual tickDeferred idleRestart
      offerResidual rowEmitInputs timerRowUnsent)

end Compose

section NativeAuditWitnesses

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Native counterexample witness for `OfferRowResidual.seat_urgent`:
calling `SEND` of `0` bytes with `urgent = true` on a fresh `SynSent` row
(`send_buffer.len = 0#usize`, `isn = .Due`, `send.max = send.iss`) succeeds
and leaves `send_cold.urgent_active = false`, violating `OfferRowInputs.seatClean`'s
`urgent_active = true` requirement at `off = 0`. -/
theorem send_written_urgent_zero_inactive_frame
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn B E)
    (hRing : RingWf lwB row.send_buffer)
    (hEmpty : row.send_buffer.len = 0#usize)
    (hFin : row.incarnation.send.fin = .None)
    (hSynSent : row.state = .SynSent) :
    ∃ row', user.Conn.send_written_urgent bR bM eR eM row 0#usize true =
        ok (core.result.Result.Ok (), row') ∧
      row'.incarnation.isn = row.incarnation.isn ∧
      row'.incarnation.state = .SynSent ∧
      row'.incarnation.send = row.incarnation.send ∧
      row'.incarnation.send_cold.urgent_active = false ∧
      row'.send_buffer.len = 0#usize ∧ row'.incarnation.ecn = row.incarnation.ecn := by
  obtain ⟨o, href, hnone, _⟩ := user_send_refusal_spec row
  have href0 : user.Conn.send_refusal row = ok none := by
    rw [hnone.mpr ⟨hFin, Or.inl hSynSent⟩] at href
    exact href
  obtain ⟨rm, hrm, _⟩ := ring_room_spec lwB row.send_buffer hRing
  have hnotgt : ¬ (0#usize > rm) := by
    change ¬ rm.val < (0#usize).val
    have h0 : (0#usize).val = 0 := rfl
    omega
  have hcom : ring.Ring.commit bR bM row.send_buffer 0#usize =
      ok { row.send_buffer with len := 0#usize } := by
    unfold ring.Ring.commit
    rw [lwB.as_ref, bind_ok]
    dsimp only
    have hsub : Slice.len (lwB.view row.send_buffer.storage) - row.send_buffer.len =
        ok (Slice.len (lwB.view row.send_buffer.storage)) := by
      rw [hEmpty]
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len (lwB.view row.send_buffer.storage))
        (y := 0#usize) (Nat.zero_le _))
      rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq
      have h0 : (0#usize).val = 0 := rfl
      omega
    rw [hsub, bind_ok]
    have hadd : row.send_buffer.len + 0#usize = ok 0#usize := by
      rw [hEmpty]
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
      rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq
      have h0 : (0#usize).val = 0 := rfl
      omega
    by_cases hc : (0#usize : Usize) < Slice.len (lwB.view row.send_buffer.storage)
    · simp only [hc, ↓reduceIte, bind_ok]
      rw [hadd, bind_ok]
    · simp only [hc, ↓reduceIte, bind_ok]
      have hlen0 : Slice.len (lwB.view row.send_buffer.storage) = 0#usize := by
        apply UScalar.eq_of_val_eq
        change ¬ (0#usize).val < (Slice.len (lwB.view row.send_buffer.storage)).val at hc
        have h0 : (0#usize).val = 0 := rfl
        omega
      rw [hlen0, hadd, bind_ok]
  obtain ⟨ts, hts, _⟩ := max64_spec row.incarnation.send.una
    (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)
  let cand : conn.Conn B E :=
    { row with
      incarnation :=
        { row.incarnation with
          send_cold :=
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add ts (UScalar.cast .U64 0#usize),
              urgent_active := (0#usize > 0#usize) } },
      owes := true,
      send_buffer := { row.send_buffer with len := 0#usize } }
  obtain ⟨row', hmask, hrow'eq, _⟩ :=
    TcpLayerTopDataUser.refresh_cold_mask_spec bR bM eR eM cand
  refine ⟨row', ?_, by rw [hrow'eq], by rw [hrow'eq]; exact hSynSent, by rw [hrow'eq],
    ?_, by rw [hrow'eq], by rw [hrow'eq]⟩
  · unfold user.Conn.send_written_urgent
    rw [href0, bind_ok]
    dsimp only
    rw [hrm, bind_ok]
    simp only [hnotgt, ↓reduceIte, hcom, bind_ok, lift, hts]
    rw [hmask, bind_ok]
  · rw [hrow'eq]
    exact decide_eq_false (Nat.lt_irrefl _)

/-- A zero-byte urgent send leaves the SYN-SENT urgent flag clear. -/
theorem send_written_urgent_zero_inactive
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn B E)
    (hRing : RingWf lwB row.send_buffer)
    (hEmpty : row.send_buffer.len = 0#usize)
    (hFin : row.incarnation.send.fin = .None)
    (hSynSent : row.state = .SynSent) :
    ∃ row', user.Conn.send_written_urgent bR bM eR eM row 0#usize true =
        ok (core.result.Result.Ok (), row') ∧
      row'.incarnation.isn = row.incarnation.isn ∧
      row'.incarnation.state = .SynSent ∧
      row'.incarnation.send = row.incarnation.send ∧
      row'.incarnation.send_cold.urgent_active = false := by
  obtain ⟨row', run, isn, state, send, urgent, _, _⟩ :=
    send_written_urgent_zero_inactive_frame bR bM eR eM lwB row hRing hEmpty hFin hSynSent
  exact ⟨row', run, isn, state, send, urgent⟩

/-- Native witness for the denied-retransmission branch behind
`OfferRowResidual.denied_syn_next`: any row whose R1 threshold has been
exceeded and whose R2 duration has elapsed (`r2 ≤ now - since`) makes
`arrive.Conn.check_retrans_r1_r2` return `false`, letting `plan_row` clear
`owes := false` (and `persist := seq.FAR`) with `send.next = send.iss`
or `seq.FAR > clk + max 1000 rto`. -/
theorem check_retrans_r1_r2_denies_over_r2
    (row : conn.Conn B E) (now : U64)
    (notZwpAns : ¬ (row.incarnation.send.una ≠ row.incarnation.send.iss ∧
      row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes))
    (sinceFin : (if (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
        (row.incarnation.send.window == 0#u64)) = true
      then row.incarnation.retrans.probe_since else row.incarnation.retrans.una_since) ≠ seq.FAR)
    (r2Fin : (if decide (row.incarnation.send.una = row.incarnation.send.iss) = true
      then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms).val < seq.FAR.val)
    (r2Due : (if decide (row.incarnation.send.una = row.incarnation.send.iss) = true
      then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms).val ≤
      now.val - (if (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
          (row.incarnation.send.window == 0#u64)) = true
        then row.incarnation.retrans.probe_since else row.incarnation.retrans.una_since).val)
    (overR1 : conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val) :
    arrive.Conn.check_retrans_r1_r2 bR bM eR eM row now =
      ok (false, { row with incarnation.resend := conn.Resend.No }) := by
  obtain ⟨allow, row', hrun, hfalse, htrue⟩ :=
    TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec bR bM eR eM row now
  cases allow with
  | false =>
    obtain ⟨_, rfl⟩ := hfalse rfl
    exact hrun
  | true =>
    exfalso
    exact (htrue rfl).2 ⟨notZwpAns, sinceFin, r2Fin, r2Due, overR1⟩

end NativeAuditWitnesses

#print axioms dueOffer_of_plus_inputs
#print axioms prepareStep_of_live_inputs
#print axioms phaseFourTimers_of_live_inputs
#print axioms prepareStep_of_plus_inputs
#print axioms phaseFourTimers_of_plus_inputs
#print axioms send_written_urgent_zero_inactive
#print axioms check_retrans_r1_r2_denies_over_r2

end TcpLayerTopTimersPrepareCompose
