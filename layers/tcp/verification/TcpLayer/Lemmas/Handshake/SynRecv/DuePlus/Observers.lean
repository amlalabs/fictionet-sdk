import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen.Restore
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Handshake.SynRecv.Due
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Route
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Close
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Challenge.Wire
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step
import TcpLayer.Lemmas.Handshake.SynRecv.SynCheck
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.RestoreSlot
import TcpLayer.Lemmas.Row.Reads.Frame
/-! # `SYN-RECEIVED` due-tick arrival over the carried relation (`TcpLayerTopHandshakeSynRecvDuePlus`)

Carries `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`: `RowRecovery`,
`RowReads`, `RowPathCong`, `RowSackCong`, and `SavedEst`) across a due
`SYN-RECEIVED` timer tick (`Tcp.tick_row_for_take` during `arrive`) and wires
the resulting post-tick `TcpTopInvPlus` state directly into the `SYN-RECEIVED`
and restored-`TIME-WAIT` continuations:

1. **`tcpTopInvPlus_of_rowsEquiv` & `SYN-RECEIVED` observer discharges**:
   transfers `TcpTopInvPlus` across `TcpRowsEquiv` and discharges `CrossingOffers`,
   `hnc` (`RowReads.crossing_taken`), RFC 5961 `challengeCountSince`
   (`RowReads.challenge_sync`), `unsent_route`'s `hfresh` (`RowReads.unsent_wnd`
   + `RowReads.unsent_crossing`), and `twStay` (`TwStayOpen` from `RecordsInv`)
   directly from `RowsInvPlus` / `TcpTopInvPlus`.
2. **`rowRecords_synRecv_calm_tick` & `lastRecords_synRecv_calm_tick`**:
   carries `RowRecords` and `LastRecords` (`SavedEst`) across the calm-tick
   branch of `Conn::tick` on any `SYN-RECEIVED` row unconditionally.
3. **`rowRecords_synRecv_rto_backoff`**:
   carries `RowRecovery` (`RowRecovery.backoff`), `RowReads` (including
   `CrossingTaken`, `CrossingAwaited`, `AwaitedSyns`, `ReopenedSettled`,
   `FinAckOwed`, `AwaitedFresh`, and `SynRecvMaxLe` across `cwOpt`),
   `RowPathCong`, `RowSackCong`, and `ReopenKept` across an RTO backoff on a due
   sent `SYN-RECEIVED` row with zero `recovery ≠ .Fast` guard.
4. **`SavedTwRecords`, `savedTwRecords_of_reopen`, `rowRecords_restore_time_wait`,
   and `rowRecords_synRecv_ecn_release`**:
   carries `RowRecords` across an R2 return from a reopened `SYN-RECEIVED` row
   to its saved `TIME-WAIT` incarnation (`resumedNext prev inc`, using `SavedEst`
   for `RtoEst` and `SavedTw` for `SND.UNA = SND.MAX` and inactive Karn state),
   and across an unsent `SYN-RECEIVED` ECN timer-hold release (`TickEcnRelease`
   with `first_handoff = .None`).
5. **`synRecv_due_tick_plus` & `synRecv_unsent_due_tick_plus`**:
   upgrades `synRecv_arrival_due_tick` to preserve `RowsInvPlus` and
   `TcpTopInvPlus` across all six reachable branches of `Tcp.tick_row_for_take`
   on a due sent `SYN-RECEIVED` row (idle close, R2 return to `TIME-WAIT`,
   R2 passive return to `LISTEN`, R2 active abort, RTO backoff, and calm tick,
   discharging `SynRetryMatches` unconditionally from `RowsInvPlus`), and
   provides the companion carried tick dispatcher on due unsent `SYN-RECEIVED`
   rows (`send.max = send.iss`).
6. `TickRecordInputs` on sent `SYN-RECEIVED` rows come from `RowsInvPlus` alone
   (`tickRecordInputsCs_of_rowsInvPlus`).
7. **`SynRecvProcArmTakenPlus`, `SynRecvDuePlusInputs`,
   `arrive_synRecv_due_sent_plus`, `synRecv_due_arrive_plus`,
   `synRecv_unsent_route_plus`, and `connected_synRecv_plus`**:
   eliminates `twStay`, `hco`, `hnc`, `hchallenge`, `synRecvUnsentFresh`, and
   the global `RowReads` assumption via carried `TcpTopInvPlus`, while handing
   `TcpTopInvPlus` directly to the post-tick continuations.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeSynRecvDuePlusObservers`: TcpRowsEquiv transfer and the RowsInvPlus observer discharges in SYN-RECEIVED
- `TcpLayerTopHandshakeSynRecvDuePlusCalmTick`: RowRecords and LastRecords across a SYN-RECEIVED calm tick
- `TcpLayerTopHandshakeSynRecvDuePlusRtoBackoff`: RowRecords across a SYN-RECEIVED RTO backoff
- `TcpLayerTopHandshakeSynRecvDuePlusSavedTw`: SavedTwRecords: the R2 return to TIME-WAIT
- `TcpLayerTopHandshakeSynRecvDuePlusEcnRelease`: RowRecords across an unsent TickEcnRelease
- `TcpLayerTopHandshakeSynRecvDuePlusSentDue`: the six-branch sent SYN-RECEIVED due-tick dispatcher
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentSteps`: the unsent SYN-RECEIVED native ticks: quiet, ECN release, deferred retry
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentDue`: the unsent SYN-RECEIVED due-tick dispatcher
- `TcpLayerTopHandshakeSynRecvDuePlusArmTaken`: SynRecvProcArmTakenPlus and its discharge from the go step
- `TcpLayerTopHandshakeSynRecvDuePlusOutcomeTaken`: SYN-RECEIVED from a taken outcome
- `TcpLayerTopHandshakeSynRecvDuePlusInputs`: SynRecvDuePlusInputs and the selected due tick
- `TcpLayerTopHandshakeSynRecvDuePlusSelected`: arrive_synRecv_due_sent_plus and the due arrival
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentQuiet`: the unsent quiet route and calm arrival
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentArrive`: the unsent arrivals: deferred waiting, deferred R2, held future, paced, calm owed
- `TcpLayerTopHandshakeSynRecvDuePlusConnected`: connected_synRecv_plus
-/

/-! # TcpLayerTopHandshakeSynRecvDuePlus: TcpRowsEquiv transfer and the RowsInvPlus observer discharges in SYN-RECEIVED -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase

open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv

open TcpLayerTopHandshakeSynRecvDispatchProc

open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)

open TcpLayerTopHandshakeSynRecvDue

open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)

open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

open TcpLayerTopCloseArriveCommon

open TcpLayerTopCloseArriveUntaken hiding netSwap

open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)

open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)

open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)

open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

open TcpLayerTopRowRecovery (RowRecovery)

open TcpLayerTopRowReads (RowReads)

open TcpLayerTopRowPath (RowPathCong)

open TcpLayerTopRowSack (RowSackCong)

open TcpLayerTopRowsInvPlus

open TcpLayerTopRowsInvPlusSteps

open TcpLayerTopRowsInvPlusTimers

open TcpLayerTopRowsInvPlusReturns

open TcpLayerTopFrame

open TcpLayerTopTimersTickCloseLog (closeEv)

open TcpLayerTopTimersTickRtoCond

open TcpLayerTopTimersTickRtoRmiLog

open TcpLayerTopTimersTickRtoRmiQuiet

open TcpLayerTopTimersTickRtoShape

open TcpLayerTopTimersTickRtoOk

open TcpLayerTopTimersTickEcnShape (TickEcnRelease)

open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entries)

open TcpLayerArrive (ok_inj)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

/-! ## Section 1: `TcpRowsEquiv` transfer & `RowsInvPlus` observer discharges -/

/-- Transfer `TcpTopInvPlus` across `TcpRowsEquiv`. -/
theorem tcpTopInvPlus_of_rowsEquiv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (heq : TcpRowsEquiv mem s0 s)
    (H : TcpTopInvPlus mem laws config key s l h) :
    TcpTopInvPlus mem laws config key s0 l h := by
  have rel0 := tcpTopRel_of_rowsEquiv heq H.toRel
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  exact ⟨rel0.kept, rel0.clock_inv, rel0.host_queue,
    ⟨cs, reads, rowsInvPlus_of_rowsEquiv heq rowsPlus,
      notBeforeInv_of_rowsEquiv heq nb, dueInv_of_rowsEquiv heq due⟩,
    rel0.no_wire_close, rel0.no_rtt_cleared, rel0.open_first⟩

theorem slot_row_eq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

theorem has_flag (flags flag : U8) :
    arrive.has flags flag = ok ((flags &&& flag) != 0#u8) := by
  unfold arrive.has
  simp [lift]

theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.now = now := by
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

theorem idleKept_user_timeout_at {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hout : row.send.una.val < row.send.max.val)
    (hUtExact : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.user_timeout_at = row.user_timeout_at := by
  rcases hk with rfl | ⟨hon, r1, ka, ut, it, wt, hr1, rfl, _, hut, _⟩
  · rfl
  · apply UScalar.eq_of_val_eq
    change ut.val = row.user_timeout_at.val
    rw [hut, hUtExact hon]
    rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
      simp only [userTimeoutDeadline, hout, ↓reduceIte]

theorem r1Marked_now {B E : Type} {rowI rowR1 : conn.Conn B E} {now : U64}
    (hm : TcpLayerTopTimersTickReturnRun.R1Marked rowI rowR1 now) :
    rowR1.now = rowI.now := by
  by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit rowI now
  · rw [hm.1 h1]
  · rw [hm.2 h1]

theorem r1Marked_bound {B E : Type} {rowI rowR1 : conn.Conn B E} {now : U64}
    (hm : TcpLayerTopTimersTickReturnRun.R1Marked rowI rowR1 now) :
    rowR1.bound = rowI.bound := by
  by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit rowI now
  · rw [hm.1 h1]
  · rw [hm.2 h1]

theorem synRecv_idle_not_due_after {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row row1 : conn.Conn Bf Rn} {eff : U64}
    (nb' : NotBeforeInv mem laws s' cs' l')
    (slot' : SlotSome mem s' slot row1)
    (hsr1 : row1.state = .SynReceived)
    (hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff)
    (hut_eq : row1.user_timeout_at = row.user_timeout_at) :
    row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val := by
  obtain ⟨e1, _, e3, e4, -⟩ := nb'.idle_deadlines_exact slot row1 slot'
  have hut : row1.user_timeout_at = seq.FAR ∨ eff.val < row1.user_timeout_at.val := by
    rw [hut_eq]; exact far_or_gt_of_not_due hnoIdle.1
  cases hi : row1.idle with
  | Off =>
    have hka := (e3 hi).1
    have hutF := (e3 hi).2.1
    left
    apply UScalar.eq_of_val_eq
    rw [e1, hka, hutF, Nat.min_self]
  | On =>
    have hka : row1.keep_alive_at.val = seq.FAR.val := by
      rw [(e4 hi).1]; unfold keepAliveDeadline; simp [hsr1]
    rcases hut with hutF | hutGt
    · left
      apply UScalar.eq_of_val_eq
      rw [e1, hka, hutF, Nat.min_self]
    · right
      have hfar := TcpLayerTopTimersTickRow.u64_val_le_far row1.user_timeout_at
      rw [e1, hka, Nat.min_eq_right hfar]
      exact hutGt

theorem synRecv_stay_not_due_of_timers {Bf Rn : Type} {row1 : conn.Conn Bf Rn} {eff : U64}
    (hwake_eq : row1.timers.wake.val = min row1.timers.retransmit.val
      (min row1.timers.ack.val (min row1.timers.time_wait.val
        (min row1.timers.persist.val row1.timers.idle.val))))
    (hrto : row1.timers.retransmit = seq.FAR ∨ eff.val < row1.timers.retransmit.val)
    (hack : row1.timers.ack = seq.FAR ∨ eff.val < row1.timers.ack.val)
    (htw : row1.timers.time_wait = seq.FAR)
    (hpers : row1.timers.persist = seq.FAR ∨ eff.val < row1.timers.persist.val)
    (hidle : row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val) :
    ¬ (row1.timers.wake.val ≤ eff.val ∧ row1.timers.wake < seq.FAR) := by
  rintro ⟨hle, hlt⟩
  have hlt_val : row1.timers.wake.val < seq.FAR.val := hlt
  rw [hwake_eq, htw] at hle hlt_val
  rcases hrto with h1 | h1 <;> rcases hack with h2 | h2 <;>
    rcases hpers with h3 | h3 <;> rcases hidle with h4 | h4 <;>
    (try simp only [h1, h2, h3, h4] at hle hlt_val) <;> omega

/-- `CrossingOffers` on any `SYN-RECEIVED` row from `RowMatchesInc.crossing_offers`. -/
theorem synRecv_crossingOffers_of_match {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hsr : row.state = .SynReceived)
    (hm : RowMatchesInc lwB lwE l nm row inc) :
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto :=
  hm.crossing_offers (by rw [hsr]; trivial)

/-- Discharge `hnc` (`(peerSyns inc.proto).any (·.isSynAck) = true` when an initial SYN was sent
and `crossing ≠ .Awaited`) on a `SYN-RECEIVED` slot from `RowsInvPlus`. -/
theorem synRecv_crossingTaken_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hslot : SlotSome mem s slot row)
    (hsr : row.state = .SynReceived)
    (hawaited : row.incarnation.send_cold.crossing ≠ .Awaited)
    (hlast : (cs (slotRecordId slot row)).getLast? = some inc)
    (initial : (ourSyns inc.proto).any (·.isInitialSyn) = true) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  (rowsPlus.reads hslot hlast).crossing_taken hsr initial hawaited

/-- Discharge the 3-conjunct RFC 5961 challenge bound on a `SYN-RECEIVED` slot
from `RowsInvPlus` and `RowMatchesInc`. -/
theorem synRecv_challenge_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hslot : SlotSome mem s slot row)
    (hsr : row.state = .SynReceived)
    (hlast : (cs (slotRecordId slot row)).getLast? = some inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
      row.incarnation.challenge.window_ms.val :=
  TcpLayerTopChallengeWire.challengeTriple_of_rowReads config.receive_bytes key hm
    (rowsPlus.reads hslot hlast) (by rw [hsr]; trivial)

/-- Discharge `unsent_route`'s `hfresh` (`RCV.WND ≤ 65535` and `crossing ≠ .Awaited`)
from `RowsInvPlus` on any unsent `SYN-RECEIVED` slot. -/
theorem synRecv_unsent_fresh_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hslot : SlotSome mem s slot row)
    (hsr : row.state = .SynReceived)
    (hmax : row.send.max = row.send.iss) :
    row.recv.edge.val - row.recv.next.val ≤ 65535 ∧
      row.incarnation.send_cold.crossing ≠ .Awaited := by
  have four : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨inc, hlast, _, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus.1 hslot four
  have hr := rowsPlus.reads hslot hlast
  exact ⟨hr.unsent_wnd hsr hmax, hr.unsent_crossing hsr hmax⟩

/-- Discharge `unsent_route`'s `hfresh` directly from `TcpTopInvPlus`. -/
theorem synRecv_unsent_fresh_of_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h) :
    ∀ (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row →
      row.state = .SynReceived → row.send.max = row.send.iss →
      row.recv.edge.val - row.recv.next.val ≤ 65535 ∧
        row.incarnation.send_cold.crossing ≠ .Awaited := by
  obtain ⟨_, _, rowsPlus, _, _⟩ := H.witness
  exact fun at_ row hslot hsr hmax =>
    synRecv_unsent_fresh_of_rowsInvPlus rowsPlus hslot hsr hmax

/-- Discharge `TwStayOpen` on a post-tick live `TIME-WAIT` host directly from
`RecordsInv` (`RowReads.tw_probes_zero` and `RowReads.ecn_off_quiet`). -/
theorem twStay_of_recordsInv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs0 cs1 : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row c' : conn.Conn Bf Rn}
    {inc0 inc1 : Inc Msg} {rx : Rx} {clk : U64}
    (hrec : RecordsInv laws s cs0)
    (hlast0 : (cs0 (slotRecordId slot row)).getLast? = some inc0)
    (hact : ActiveRowInc mem laws s cs1 l slot row inc1)
    (htw : row.state = .TimeWait)
    (hstay : TcpLayerTopCloseArriveTwClassify.TwStayRel row c' clk inc1 rx) :
    TcpLayerTopCloseArriveTimeWait.TwStayOpen row c' inc1 rx := by
  have hr0 : RowReads row inc0 := ((hrec slot row hact.1).last inc0 hlast0).2.1
  have four : HasFourTuple row.state := by rw [htw]; trivial
  have quiet : row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false :=
    hr0.ecn_off_quiet four
  exact
    { probes_idle_off := fun _ _ => hr0.tw_probes_zero htw
      ce_ignored := fun unmarked _ echo =>
        TcpLayerTopCloseTwStay.ce_ignored_of_stay hact htw hstay quiet unmarked echo
      zero_window_ack := fun process outside _ => hstay.ack_owed_outside process outside
      ece_ecn_off := fun _ off => quiet off }

/-- Discharge `SynRecvDueInputs.twStay` directly from `TcpTopInvPlus`. -/
theorem twStay_of_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {current c' : conn.Conn Bf Rn}
    {cs1 : Nat → List (Inc Msg)} {inc1 : Inc Msg} {rx : Rx} {clk : U64}
    (H : TcpTopInvPlus mem laws config key after l' h)
    (hact : ActiveRowInc mem laws after cs1 l' slot current inc1)
    (htw : current.state = .TimeWait)
    (hstay : TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc1 rx) :
    TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc1 rx := by
  obtain ⟨cs0, _, rowsPlus0, _, _⟩ := H.witness
  have four : HasFourTuple current.state := by rw [htw]; trivial
  obtain ⟨inc0, hlast0, _, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus0.1 hact.1 four
  exact twStay_of_recordsInv rowsPlus0.2 hlast0 hact htw hstay

/-- Every `SYN-RECEIVED` row matched to `inc` has `established inc.agreed inc.proto = false`. -/
theorem synRecv_established_false {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (hsr : row.state = .SynReceived) :
    established inc.agreed inc.proto = false := by
  have hph := matched.phase_eq
  have hne := matched.not_ended
  unfold phase rowPhase at hph
  simp only [hne, hsr, Bool.false_eq_true, ↓reduceIte] at hph
  cases he : established inc.agreed inc.proto
  · rfl
  · rw [he] at hph; simp at hph

#print axioms tcpTopInvPlus_of_rowsEquiv

#print axioms synRecv_crossingOffers_of_match

#print axioms synRecv_crossingTaken_of_rowsInvPlus

#print axioms synRecv_challenge_of_rowsInvPlus

#print axioms synRecv_unsent_fresh_of_rowsInvPlus

#print axioms synRecv_unsent_fresh_of_plus

#print axioms twStay_of_recordsInv

#print axioms twStay_of_plus

#print axioms synRecv_established_false

end TcpLayerTopHandshakeSynRecvDuePlus
