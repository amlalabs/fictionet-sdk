import TcpLayerTopHandshakeSynRecvDue
import TcpLayerTopHandshakeSynRecvUnsentRoute
import TcpLayerTopHandshakeSynRecvCrossingStep
import TcpLayerTopHandshakeSynRecvKeepsAwaited
import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusReturns
import TcpLayerTopRowsInvPlusClose
import TcpLayerTopRowsInvPlusPrepare
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopChallengeWire
import TcpLayerTopHandshakeSynRecvGoStep
import TcpLayerTopHandshakeSynRecvSynCheck
import TcpLayerTopDataGeneralEnvTraceSyn
import TcpLayerTopHandshakeSynRecvEndNextRestoreSlot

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
6. **`SynRecvTickResidual` & `synRecvTickInputs_of_synRecv_residual`**:
   specializes `TickRecordInputs` on sent `SYN-RECEIVED` rows using `RowsInvPlus`,
   eliminating `zwp_probe_since_ne_far`, `deferred_probe_none`, `r2_guarded`,
   and the forward `deferred_syn_sync` implication automatically.
7. **`SynRecvProcArmTakenPlus`, `SynRecvDuePlusInputs`,
   `arrive_synRecv_due_sent_plus`, `synRecv_due_arrive_plus`,
   `synRecv_unsent_route_plus`, `connected_synRecv_plus`, and
   `connected_synRecv_plus_of_go`**:
   eliminates `twStay`, `hco`, `hnc`, `hchallenge`, `synRecvUnsentFresh`, and
   the global `RowReads` assumption via carried `TcpTopInvPlus`, while handing
   `TcpTopInvPlus` directly to the post-tick continuations.
-/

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
open TcpLayerTopTimersChosen (effNow stepped stepped_clock step_clock_eq)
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
    rel0.no_wire_close, rel0.open_first⟩

private theorem slot_row_eq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem has_flag (flags flag : U8) :
    arrive.has flags flag = ok ((flags &&& flag) != 0#u8) := by
  unfold arrive.has
  simp [lift]

private theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

private theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.now = now := by
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

private theorem idleKept_user_timeout_at {B E : Type} {row rowI : conn.Conn B E} {now : U64}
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

private theorem r1Marked_now {B E : Type} {rowI rowR1 : conn.Conn B E} {now : U64}
    (hm : TcpLayerTopTimersTickReturnRun.R1Marked rowI rowR1 now) :
    rowR1.now = rowI.now := by
  by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit rowI now
  · rw [hm.1 h1]
  · rw [hm.2 h1]

private theorem r1Marked_bound {B E : Type} {rowI rowR1 : conn.Conn B E} {now : U64}
    (hm : TcpLayerTopTimersTickReturnRun.R1Marked rowI rowR1 now) :
    rowR1.bound = rowI.bound := by
  by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit rowI now
  · rw [hm.1 h1]
  · rw [hm.2 h1]

private theorem runPre_of_slotInv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    TcpLayerTopTimersTickReturnRun.RunPre row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := hinv.slot_wf
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := a6
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

private theorem synRecv_idle_not_due_after {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row row1 : conn.Conn Bf Rn} {eff : U64}
    (nb' : NotBeforeInv mem laws s' cs' l')
    (slot' : SlotSome mem s' slot row1)
    (hsr1 : row1.state = .SynReceived)
    (hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff)
    (hut_eq : row1.user_timeout_at = row.user_timeout_at) :
    row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val := by
  obtain ⟨e1, _, e3, e4⟩ := nb'.idle_deadlines_exact slot row1 slot'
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

private theorem synRecv_stay_not_due_of_timers {Bf Rn : Type} {row1 : conn.Conn Bf Rn} {eff : U64}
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

/-- Discharge `hnc` (`(peerSyns inc.proto).any (·.isSynAck) = true` when `passiveOpen = false`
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
    (hpassive : passiveOpen inc.proto = false) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  (rowsPlus.reads hslot hlast).crossing_taken hsr hpassive hawaited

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

/-! ## Section 2: `RowRecords` and `LastRecords` across a `SYN-RECEIVED` calm tick -/

/-- Across the calm-tick branch of `Conn::tick` on a `SYN-RECEIVED` row, either
the delayed-ACK timer fires (`a' = true`, discharging `FinAckOwed` via
`finAckOwed_of_owed`) or it stays (`a' = row.ack_owed` and `at' = row.timers.ack`,
preserving `FinAckOwed` via `finAckOwed_of_same`), so `rowRecords_of_append_finAckOwed`
carries `RowRecords` unconditionally. -/
theorem rowRecords_synRecv_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords lwE row inc)
    (hsr : row.state = .SynReceived)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } }) :
    RowRecords lwE row1 inc := by
  have hstI : rowI.state = row.state := (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).1
  have hst1 : row1.state = .SynReceived := by
    have : row1.state = rowI.state := by rw [hrow1]
    exact this.trans (hstI.trans hsr)
  have hnss : row1.state ≠ .SynSent := by rw [hst1]; exact conn.State.noConfusion
  have hackI_owed : rowI.ack_owed = row.ack_owed := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hackI_timer : rowI.timers.ack = row.timers.ack := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hfinAck : TcpLayerTopRowReads.FinAckOwed row → TcpLayerTopRowReads.FinAckOwed row1 := by
    by_cases hdue_ack : rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
    · rw [ite_eq_left hdue_ack] at hack_s
      exact fun _ => TcpLayerTopRowReads.finAckOwed_of_owed (by rw [hrow1, hack_s.1])
    · rw [ite_eq_right hdue_ack] at hack_s
      have hrecvFin : row1.recv.fin = row.recv.fin := by
        rw [hrow1]
        rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
        · rfl
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
      exact fun hfo => TcpLayerTopRowReads.finAckOwed_of_same hfo (hst1.trans hsr.symm) hrecvFin
        (by rw [hrow1, hack_s.2, hackI_timer])
        (fun ho => by rw [hrow1, hack_s.1, hackI_owed]; exact ho)
  subst hrow1
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  all_goals try rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩
  all_goals apply rowRecords_of_append_finAckOwed (es := []) old
  all_goals first
    | rfl
    | exact SendColdKept.of_eq rfl
    | exact hle_now
    | exact fun st => absurd st hnss
    | exact hfinAck
    | exact id
    | simp

/-- `LastRecords` across the calm-tick branch of `Conn::tick` on a `SYN-RECEIVED` row
(preserving `SavedEst` via `ReopenKept.of_same`). -/
theorem lastRecords_synRecv_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : LastRecords lwE row L)
    (hsr : row.state = .SynReceived)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } }) :
    LastRecords lwE row1 L := by
  have hst : row1.state = row.state := by
    rw [hrow1]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).1
  have hreop : row1.reopen = row.reopen := by
    rw [hrow1]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have nowLe : row.now.val ≤ row1.now.val := by
    rw [hrow1]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · exact hle_now
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact hle_now
  exact old.of_kept (ReopenKept.of_same hst hreop (now := nowLe))
    (fun _ _ r => rowRecords_synRecv_calm_tick r hsr hle_now hk hack_s hrow1)

/-! ## Section 3: `RowRecords` across a `SYN-RECEIVED` RTO backoff -/

private theorem quiet_of_restKind {t : Nat} {e : Entry Msg}
    (h : RestKind t e) : TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

private theorem synAckHeadLog_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (old : TcpLayerTopRowSynUnacked.SynAckHeadLog a p) :
    TcpLayerTopRowSynUnacked.SynAckHeadLog a (cwOpt cr t p) := by
  cases cr with
  | false => exact old
  | true =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog a (p ++ [Event.cwndReduced t])
    exact TcpLayerTopRowSynUnacked.head_snoc_quiet rfl rfl (fun _ _ => nofun) old

private theorem effProbeAny_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event) :
    TcpLayerTopRowReads.effProbeAny a (cwOpt cr t p) = TcpLayerTopRowReads.effProbeAny a p := by
  cases cr with
  | false => rfl
  | true =>
    unfold cwOpt TcpLayerTopRowReads.effProbeAny
    have hw : withPrefix (p ++ [.cwndReduced t]) =
        withPrefix p ++ [(p, Event.cwndReduced t)] := by
      simpa [withPrefix, withPrefixAux] using
        TcpProtoSpec.Progress.withPrefixAux_append_list [] p [.cwndReduced t]
    rw [hw, List.any_append]
    simp

private theorem crossingAckSeen_cw (cr : Bool) (t : Nat) (p : List Event) :
    crossingAckSeen (cwOpt cr t p) = crossingAckSeen p := by
  cases cr with
  | false => rfl
  | true =>
    exact TcpProtoSpec.Progress.crossingAckSeen_quiet (quiet_cwndReduced t) p

private theorem rto_backoff_extra_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row rowI r2 row1 : conn.Conn Bf Rn} {a' : Bool} {at' pt' wt' : U64}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (hbr : TickRtoBackoff row clk)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := clk } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI clk)
    (hstep : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI clk = ok r2)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    row1.send_cold.path_mss = row.send_cold.path_mss ∧
      row1.send_cold.crossing = row.send_cold.crossing ∧
      row1.retrans.probe_seen = row.retrans.probe_seen ∧
      row1.incarnation.last_send = row.incarnation.last_send ∧
      row1.reopen = row.reopen := by
  have ⟨_, hwk, _, _, hlt, noR2⟩ := hbr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcl, hli, hfr⟩ := hinv.slot_wf
  have hft : HasFourTuple row.state := by
    have hwf : row.timers.wake ≠ seq.FAR := fun he => by
      have hlt_far := hwk.2; rw [he] at hlt_far; exact Nat.lt_irrefl _ hlt_far
    cases hs : row.state with
    | Closed => exact absurd (hcl hs).2.1 hwf
    | Listen => exact absurd (hli hs).1 hwf
    | _ => trivial
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨_, _, _, _, _, _, f7, _, _, f10, _, _, _, _, _, _, _, _, f19, f20, f21⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hI_eqs : rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send ∧
      rowI.reopen = row.reopen := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have hltI : rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact hlt
  have flight : rowI.send.max ≠ rowI.send.una := fun same => by
    rw [same] at hltI; exact Nat.lt_irrefl _ hltI
  have noR2AfterIdle : ¬ RtoR2Hit rowI clk := fun reached =>
    noR2 ((rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI clk (Nat.le_of_lt hltI) (by rw [f10]; exact a6)
    (by rw [f19]; exact a26.1) (by rw [f21]; exact hinv.rtt_min_floor.2)
    (by rw [f21]; exact a17) (by rw [f20]; exact a18)
    (by rw [f20]; exact a19) (by rw [f20]; exact a20)
  have rtoEq : r2 = rtoRow := ok_inj (hstep.symm.trans rtoRun)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterRto, _⟩ :=
    ((backoff noR2AfterIdle).resolve_left (fun waiting => flight waiting.1)).2
  dsimp only at afterRto
  rw [hrow1, rtoEq]
  by_cases advice : RtoR1Due rowI clk <;>
    unfold RtoR1Due at advice <;>
    dsimp only at advice <;>
    simp only [advice, ↓reduceIte] at afterRto <;>
    rw [afterRto] <;>
    exact ⟨congrArg (·.path_mss) hI_eqs.1, congrArg (·.crossing) hI_eqs.1,
      congrArg (·.probe_seen) f7, hI_eqs.2.1, hI_eqs.2.2⟩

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

/-- **`RowRecords` across an RTO backoff on a `SYN-RECEIVED` row** (unconditional:
supports both `ectEver = false` and `ectEver = true`, with zero `recovery ≠ .Fast`
premise). -/
theorem rowRecords_synRecv_rto_backoff {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row clk)
    (containsAfter :
      let es := rtoEntries inc row row1.congestion clk
      let after := Inc.appendOwn inc (es.map Ev.entry)
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row1.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) :
    let es := rtoEntries inc row row1.congestion clk
    RowRecords (runsLaw laws) row1 (Inc.appendOwn inc (es.map Ev.entry)) ∧
      ReopenKept row row1 := by
  dsimp only at containsAfter ⊢
  set es := rtoEntries inc row row1.congestion clk
  set afterInc := Inc.appendOwn inc (es.map Ev.entry)
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _⟩, hstep, _, _, _, hrow1,
    hkarn_false, _, _, _, huna_since, _, _, _, hack_mono, _, _, _,
    hecn, hcong, _, fields, _, hack_or_owed, keptParts⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  obtain ⟨hpath_mss, hcrossing, hprobe_seen, hlast_send, hreopen⟩ :=
    rto_backoff_extra_fields hinv hbr hk hstep hrow1
  have hstate : row1.state = row.state := keptParts .state (by decide)
  have hstSr : row1.state = .SynReceived := hstate.trans hsr
  have hiss : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
  have huna : row1.send.una = row.send.una := keptParts .sendUna (by decide)
  have hsmax : row1.send.max = row.send.max := keptParts .sendMax (by decide)
  have hunaEqIss : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have houtstanding : row.send.una.val < row.send.max.val := hbr.2.2.2.2.1
  have hnow_le : row.now.val ≤ row1.now.val := by
    rw [fields.clock_eq]; exact hinv.row_now_le
  have hentries : entries afterInc.log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : afterInc.agreed = inc.agreed := appendOwn_agreed _ _
  let cr : Bool := !rtoZwp row && ectEver inc.proto
  have hproto_cw : afterInc.proto = cwOpt cr clk.val inc.proto := by
    change proj (entries afterInc.log) = cwOpt cr clk.val (proj (entries inc.log))
    rw [hentries]
    exact proj_backoff (entries inc.log) clk.val (rtoCong inc row row1.congestion) cr
      (rtoR1Hit row clk) (rtoR1Report row clk)
  -- 1. `RowRecovery row1 afterInc`
  have hRec1 : RowRecovery row1 afterInc := by
    have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched hft (hpre.iss hft)
        hpre.una hpre.diff, ite_eq_left houtstanding]
    have hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val :=
      (matched.snd_sync hft hsent).2.2.1
    have hrec_max : row1.congestion.recover.val + 1 = row.send.max.val := by
      have h0 := hcong.2.2.1; omega
    have hcnt : row1.retrans.retransmissions.val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
          (UInt32.ofNat row.send.una.val)) U8.max := by
      rw [fields.counted_expiry]; exact retry.1
    let esRest : List (Entry Msg) := backoffRest clk.val (rtoCong inc row row1.congestion)
      cr (rtoR1Hit row clk) (rtoR1Report row clk)
    have hlog_cons : entries afterInc.log = entries inc.log ++ .timerExpired clk.val :: esRest := by
      rw [hentries]
      exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
    have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
      fun _ he => quiet_of_restKind (restKind_of_mem he)
    have htimeout : row1.congestion.recovery = .Timeout := by
      have h0 := hcong.2.2.2.1
      simp only [hunaEqIss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at h0
      exact h0
    have hlastText : TcpLayerTopRowRecovery.lastTextSendAt (entries afterInc.log) =
        TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) := by
      unfold TcpLayerTopRowRecovery.lastTextSendAt
      change ((txs afterInc.proto).filter (fun t => !t.seg.data.isEmpty)).getLast?.map (·.t) =
        ((txs inc.proto).filter (fun t => !t.seg.data.isEmpty)).getLast?.map (·.t)
      rw [hproto_cw, txs_cw]
    exact old.1.backoff (fun _ => hft) heo hnxt hiss huna hsmax hpre.diff hrec_max
      huna_since hcnt hagreed hlog_cons hquiet houtstanding htimeout
      (fun _ => TcpLayerTopRowRecovery.karnBefore_of_inactive hkarn_false)
      (fun oldEst _ => containsAfter (oldEst hft))
      (fun oldLs => TcpLayerTopRowRecovery.lastSendLe_of_same oldLs (fun _ => hft) hlast_send hlastText)
      (fun _ => TcpLayerTopRowRecovery.karnAfter_of_inactive hkarn_false)
  -- 2. `RowReads row1 afterInc`
  have hReads1 : RowReads row1 afterInc := by
    have hag : row1.agreed = row.agreed := keptParts .agreed (by decide)
    have hecn_eq : row1.agreed.ecn = row.agreed.ecn := congrArg (·.ecn) hag
    have hstamps_eq : row1.agreed.stamps = row.agreed.stamps := congrArg (·.stamps) hag
    have hece_eq : row1.ecn.ece_owed = row.ecn.ece_owed := hecn.1
    have hts : row1.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        row1.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at :=
      keptParts .sendColdTs (by decide)
    have hsent1 : row1.send.iss.val < row1.send.max.val := by rw [hiss, hsmax]; exact hsent
    have hnot_unsent : row1.state ≠ .SynReceived ∨ row1.send.max ≠ row1.send.iss :=
      Or.inr (fun he => by rw [he] at hsent1; exact Nat.lt_irrefl _ hsent1)
    obtain ⟨hwnd, hucross⟩ := TcpLayerTopRowReads.unsent_of_not hnot_unsent
    have hfinAck1 : TcpLayerTopRowReads.FinAckOwed row1 := by
      rcases hack_or_owed with hack_same | howed_true
      · exact TcpLayerTopRowReads.finAckOwed_of_same old.2.1.fin_ack_owed hstate
          (keptParts .recvFin (by decide)) hack_same hack_mono
      · exact TcpLayerTopRowReads.finAckOwed_of_owed howed_true
    exact
      { ka_off_probes := TcpLayerTopRowReads.kaOffProbes_of_same old.2.1.ka_off_probes hstate
          (keptParts .keepAliveMs (by decide)) (keptParts .probesUnanswered (by decide))
        tw_probes_zero := TcpLayerTopRowReads.twProbesZero_of_not_tw
          (by rw [hstSr]; exact fun h => nomatch h)
        ecn_off_quiet := fun _ hoff => by
          rw [hece_eq]
          exact old.2.1.ecn_off_quiet hft (hecn_eq ▸ hoff)
        ecn_may_mark := TcpLayerTopRowReads.ecnMayMark_of_mono old.2.1.ecn_may_mark hstate
          hecn_eq (TcpLayerTopRowReads.ecnMayMarkReady_of_same hstate hiss hsmax)
          (by rw [hproto_cw, ecnMayMark_cw]; exact id)
        tw_no_handoff := TcpLayerTopRowReads.twNoHandoff_of_not_tw
          (by rw [hstSr]; exact fun h => nomatch h)
        challenge_sync := by
          rw [hagreed, hentries]
          exact TcpLayerTopRowReads.challengeSync_of_append old.2.1.challenge_sync hstate
            hnow_le fields.challenge_eq
        syn_sent := TcpLayerTopRowReads.synSent_of_not_synSent
          (by rw [hstSr]; exact fun h => nomatch h)
        probe_sync := TcpLayerTopRowReads.probeSync_of_same old.2.1.probe_sync hstate
          hprobe_seen (keptParts .probeAnswered (by decide))
          (by rw [hagreed, hproto_cw, effProbeAny_cw])
        crossing_taken := TcpLayerTopRowReads.crossingTaken_of_same old.2.1.crossing_taken
          hstate hcrossing (by rw [hproto_cw, passiveOpen_cw])
          (by rw [hproto_cw, peerSyns_cw]; exact id)
        crossing_awaited := TcpLayerTopRowReads.crossingAwaited_of_same old.2.1.crossing_awaited
          hstate hcrossing (by rw [hproto_cw, passiveOpen_cw])
          (by rw [hproto_cw, peerSyns_cw, crossingAckSeen_cw]; exact id)
        unsent_wnd := hwnd
        unsent_crossing := hucross
        awaited_syns := TcpLayerTopRowReads.awaitedSyns_of_same old.2.1.awaited_syns
          hstate hcrossing (by rw [hproto_cw, passiveOpen_cw])
          (fun syns => ⟨TcpLayerTopRowReads.peerSynIrs_of_same syns.1
              (keptParts .recvIrs (by decide)) (by rw [hproto_cw, rxs_cw]),
            TcpLayerTopRowReads.ourSynIss_of_same syns.2 hiss hsmax
              (by rw [hproto_cw, txs_cw])⟩)
        reopened_settled := TcpLayerTopRowReads.reopenedSettled_of_same
          old.2.1.reopened_settled hstate (congrArg (·.from_tw) hreopen) hcrossing
        fin_ack_owed := hfinAck1
        awaited_fresh := TcpLayerTopRowReads.awaitedFresh_of_same old.2.1.awaited_fresh
          hstate hcrossing hstamps_eq (keptParts .offerTs (by decide))
          (keptParts .lastAckSent (by decide)) (keptParts .recvNext (by decide))
          (keptParts .recvIrs (by decide)) hts.1 hts.2 hnow_le
          (by rw [hproto_cw, passiveOpen_cw])
          (fun t => by rw [hproto_cw, bytesSent_cw])
          (by rw [hagreed, hproto_cw, tsState_cw])
          (by rw [hproto_cw, ourSyns_cw])
        synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_same old.2.1.synrecv_max
          hstate hiss hsmax
        awaited_open := TcpLayerTopRowReads.awaitedOpen_of_same old.2.1.awaited_open
          hstate hcrossing (congrArg (·.scaling) hag) (congrArg (·.send_shift) hag)
          (TcpLayerTopRowReads.awaitedLogOk_of_eq (by rw [hproto_cw, rxs_cw])
            (by rw [hproto_cw, txs_cw]))
        awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_same old.2.1.awaited_quiet
          hstate hcrossing (by rw [hproto_cw, passiveOpen_cw]) hece_eq
          (by unfold ectEver; rw [hproto_cw, txs_cw])
        syn_unseen := TcpLayerTopRowReads.synUnseen_of_same old.2.1.syn_unseen hstate hiss huna
          hprobe_seen
        synack_head := fun four ntw => by
          unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
          rw [hagreed, hproto_cw]
          exact synAckHeadLog_cw _ _ _ _ (old.2.1.synack_head (hstate ▸ four) (hstate ▸ ntw))
        shift_off := TcpLayerTopRowReads.shiftOff_of_agreed old.2.1.shift_off hstate hag
        closing_no_text := TcpLayerTopRowReads.closingNoText_of_not_closing
          (by rw [hstSr]; exact conn.State.noConfusion) }
  -- 3. `RowPathCong row1 afterInc`
  have hPath1 : RowPathCong row1 afterInc :=
    old.2.2.1.of_append (RowPathCong.same_state hstate)
      (congrArg (·.network) (keptParts .ends (by decide)))
      hpath_mss hcong.1 (congrArg (·.stamps) (keptParts .agreed (by decide)))
      hentries
      (fun e found t n => by
        rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          exact ⟨nofun, nofun⟩)
  -- 4. `RowSackCong (runsLaw laws) row1 afterInc`
  have hSack1 : RowSackCong (runsLaw laws) row1 afterInc :=
    RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
  exact ⟨⟨hRec1, hReads1, hPath1, hSack1⟩, ReopenKept.of_same hstate hreopen (now := hnow_le)⟩

/-! ## Section 4: `SavedTwRecords` (R2 return to `TIME-WAIT`) and unsent `TickEcnRelease` -/

/-- The pre-reopen `RowRecords` clauses of a saved `TIME-WAIT` incarnation `sv`
against `prev.log.dropLast` (the clauses not already recorded in `SavedTw` or
`SavedEst`, which supply `sv.state = .TimeWait`, `sv.send.una = sv.send.max`,
`sv.karn.active = false`, and `RtoEst`). -/
structure SavedTwRecords (sv : conn.Incarnation) (prev : Inc Msg) (nowVal : Nat) : Prop where
  probes_zero : sv.probes_unanswered = 0#u8
  no_handoff : sv.retrans.first_handoff = .None
  deferred_none : deferredRtoOrigin prev.agreed (entries prev.log.dropLast) = none
  ecn_off_quiet : sv.agreed.ecn = .Off → sv.ecn.ece_owed = false
  ecn_may_mark : sv.agreed.ecn = .On →
    TcpProtoSpec.ecnMayMark (proj (entries prev.log.dropLast)) = true
  challenge_window : sv.challenge.window_ms.val ≤ nowVal
  challenge_count : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
    sv.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
      (tcpLocalConfigOf rb k) prev.agreed (entries prev.log.dropLast) sv.challenge.window_ms.val
  probe_seen : sv.retrans.probe_seen = true ↔
    ((withPrefix (proj (entries prev.log.dropLast))).any fun pe => match pe.2 with
      | .sent x => isEffProbe prev.agreed pe.1 x.seg | _ => false) = true
  probe_answered : sv.probe_answered = conn.Answered.Yes → sv.retrans.probe_seen = true
  newreno_sync : sv.send.iss.val < sv.send.max.val →
    (∀ e, newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) = some e →
      e = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.send.una.val ≤ sv.congestion.recover.val + 1 ∧
      sv.congestion.recover.val + 1 ≤ sv.send.max.val) ∧
    (newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) = none →
      sv.congestion.recover.val + 1 < sv.send.una.val)
  limited_sync : established prev.agreed (proj (entries prev.log.dropLast)) = true →
    (lossEpisode prev.agreed (entries prev.log.dropLast)).1 = none →
    dupAcks prev.agreed (entries prev.log.dropLast) < 3 →
    limitedSent prev.agreed (entries prev.log.dropLast) ≤ sv.send_cold.limited_sent.val
  rto_sync : sv.send.iss.val < sv.send.max.val →
    ∀ rp, rtoRecoveryPoint prev.agreed (entries prev.log.dropLast) = some rp →
      rp = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.send.una.val ≤ sv.congestion.recover.val ∧
      sv.congestion.recover.val + 1 ≤ sv.send.max.val
  last_send_sync : ∀ t0,
    TcpLayerTopRowRecovery.lastTextSendAt (entries prev.log.dropLast) = some t0 →
    t0 ≤ sv.last_send.val
  shift_off : sv.agreed.scaling = .Off → sv.agreed.send_shift.val = 0

/-- Every field of `SavedTwRecords` holds at `TIME-WAIT` reopen (`prev = extendLast twInc e`,
`sv = tw.incarnation`, `tw.now.val ≤ nowVal`) directly from the `TIME-WAIT` row's `RowRecords`. -/
theorem savedTwRecords_of_reopen {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {tw : conn.Conn Bf Rn} {twInc : Inc Msg} {e : Ev Msg} {nowVal : Nat}
    (old : RowRecords lwE tw twInc)
    (htw : tw.state = .TimeWait)
    (hunaMax : tw.send.una = tw.send.max)
    (hnow : tw.now.val ≤ nowVal) :
    SavedTwRecords tw.incarnation (TcpLayerTopRecoverable.extendLast twInc e) nowVal := by
  have four : HasFourTuple tw.state := by rw [htw]; trivial
  have hdrop : (TcpLayerTopRecoverable.extendLast twInc e).log.dropLast = twInc.log :=
    extendLast_log_dropLast twInc e
  have hag : (TcpLayerTopRecoverable.extendLast twInc e).agreed = twInc.agreed := rfl
  have hno_hf : tw.retrans.first_handoff = .None := old.2.1.tw_no_handoff htw
  refine
    { probes_zero := old.2.1.tw_probes_zero htw
      no_handoff := hno_hf
      deferred_none := by rw [hag, hdrop]; exact (old.1.handoff_sync four hunaMax).2 hno_hf
      ecn_off_quiet := old.2.1.ecn_off_quiet four
      ecn_may_mark := by
        rw [hdrop]
        exact old.2.1.ecn_may_mark four (by rw [htw]; exact conn.State.noConfusion)
          (by intro syn; rw [htw] at syn; cases syn)
      challenge_window := Nat.le_trans (old.2.1.challenge_sync four).1 hnow
      challenge_count := fun rb k => by
        rw [hag, hdrop]; exact (old.2.1.challenge_sync four).2 rb k
      probe_seen := by
        change tw.retrans.probe_seen = true ↔
          ((withPrefix (proj (entries (TcpLayerTopRecoverable.extendLast twInc e).log.dropLast))).any
            fun pe => match pe.2 with
              | .sent x => isEffProbe (TcpLayerTopRecoverable.extendLast twInc e).agreed pe.1 x.seg
              | _ => false) = true
        rw [hag, hdrop]; exact (old.2.1.probe_sync four).1
      probe_answered := (old.2.1.probe_sync four).2
      newreno_sync := fun hlt => by rw [hag, hdrop]; exact old.1.newreno_sync four hlt
      limited_sync := fun hest hloss hdup => by
        rw [hag, hdrop] at hest hloss hdup ⊢
        exact old.1.limited_sync four hest hloss hdup
      rto_sync := fun hlt rp hrp => by
        rw [hag, hdrop] at hrp; exact old.1.rto_sync four hlt rp hrp
      last_send_sync := fun t0 ht0 => by
        rw [hdrop] at ht0; exact old.1.last_send_sync four t0 ht0
      shift_off := old.2.1.shift_off four (by rw [htw]; exact conn.State.noConfusion) }

/-- Derive `SavedTwRecords` directly from `HostReads` and `RowsInvPlus`:
the first 13 clauses come straight from `SavedEst.twRecords`, and `shift_off`
follows from `RowsInv.reopen_saved_sync` (`SavedTw`) and `AgreedOk` (RFC 7323 §2.2). -/
theorem savedTwRecords_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn)
    (sv : conn.Incarnation) (pre : List (Inc Msg)) (prev inc : Inc Msg)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hslot : SlotSome mem s slot row) (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true) (hsav : row.reopen.saved = some sv)
    (hcs : cs (slotRecordId slot row) = pre ++ [prev, inc]) :
    SavedTwRecords sv prev row.now.val := by
  have base : TcpLayerTopRowsInvPlus.SavedTwRecords sv prev row.now.val :=
    (hRowsPlus.2 slot row hslot).saved.twRecords hsr hftw hsav hcs
  refine
    { probes_zero := base.probes_zero
      no_handoff := base.no_handoff
      deferred_none := base.deferred_none
      ecn_off_quiet := base.ecn_off_quiet
      ecn_may_mark := base.ecn_may_mark
      challenge_window := base.challenge_window
      challenge_count := base.challenge_count
      probe_seen := base.probe_seen
      probe_answered := base.probe_answered
      newreno_sync := base.newreno_sync
      limited_sync := base.limited_sync
      rto_sync := base.rto_sync
      last_send_sync := base.last_send_sync
      shift_off := fun hoff => ?_ }
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hlast : (cs (slotRecordId slot row)).getLast? = some inc := by rw [hcs]; simp
  obtain ⟨_, _, _, hm⟩ :=
    TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last hRowsPlus.1 hslot hft hlast
  have hact : ActiveRowInc mem laws s cs l slot row inc :=
    ⟨hslot, by rw [hsr]; exact conn.State.noConfusion, hlast, hm⟩
  obtain ⟨_, hreop, sv0, pre0, prev0, hsv0, hcs0, hbody⟩ :=
    hRowsPlus.1.reopen_saved_sync slot row inc hact hftw
  obtain rfl := Option.some.inj (hsav.symm.trans hsv0)
  obtain ⟨_, hcons⟩ := List.append_inj' (hcs.symm.trans hcs0) rfl
  obtain rfl := (List.cons.inj hcons).1
  have hlk : Linked none ((pre ++ [prev, inc]).map Inc.toConn) := by
    have := (hR.1 (slotRecordId slot row) hm.in_names).2.1
    rw [hcs] at this
    exact this
  have hfol := TcpLayerTopHandshakeSynRecvEndNextRestoreSlot.linked_last_follows none pre prev inc hlk
  obtain ⟨y, _, my, hlastp, _⟩ : ∃ y z my, prev.log.getLast? = some (.entry (.received y my)) ∧
      inc.carried = reopenCarried prev.log z my := by
    have h3 := hfol.2.2
    rw [show inc.toConn.start = .reopened from hreop] at h3
    exact h3
  have hJ : proj (entries prev.log.dropLast) = prev.proto.dropLast :=
    TcpLayerTopHandshakeSynRecvResumed.proj_entries_dropLast_rx prev.log y my hlastp
  unfold TcpLayerTopTimersTickSlot.ReopenBody at hbody
  dsimp only at hbody
  obtain ⟨_, _, s3, _, _, _, _, _, _, s10, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, s44, _, _, s47, s48,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hphase, hsynAcked, _⟩ := hbody
  obtain ⟨net, -, het⟩ := s10
  have hvu : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      prev.agreed prev.proto.dropLast := by
    rw [← hJ]
    exact het.2.2.2.2.1
  have hsyns :=
    TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu s3 hphase
  have hps := TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized _ _ hphase
  have hhs : handshakeSeen prev.proto.dropLast = true := by
    unfold handshakeSeen
    rw [hps]
    cases h0 : ourSyns prev.proto.dropLast with
    | nil => exact absurd h0 hsyns
    | cons _ _ => rfl
  have hne_nil : prev.proto.dropLast ≠ [] := by
    intro h0; rw [h0] at hps; simp [peerSyn, rxs] at hps
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu hne_nil
  have hest : established prev.agreed prev.proto.dropLast = true := by
    unfold established; rw [hps, hsynAcked]; rfl
  have hshift := (TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled
    hAg hhs (s48 hest)).2.1
  have hnoWs : (peerSyns prev.proto.dropLast).any (fun s => !s.wsValues.isEmpty) = false := by
    cases hw : (peerSyns prev.proto.dropLast).any (fun s => !s.wsValues.isEmpty) with
    | false => rfl
    | true =>
      have hon := s47.mpr hw
      rw [hoff] at hon; cases hon
  have hwsFalse : windowScaleSeen prev.proto.dropLast = false := by
    unfold windowScaleSeen; rw [hnoWs, Bool.and_false]
  have hsnd0 : sndShiftNow prev.agreed prev.proto.dropLast = 0 := by
    unfold sndShiftNow; rw [hwsFalse, Bool.and_false]; rfl
  rw [← s44, ← hshift, hsnd0]

private theorem quiet_of_setting {e : Entry Msg} (hs : e.setting = true) :
    TcpLayerTopRowRecovery.Quiet e := by
  cases e with
  | user t c =>
    exact ⟨Or.inl (by cases c <;> simp_all [Entry.setting, UserCall.isSetting, Entry.event?]),
      fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  | _ => cases hs

private theorem saved_una_karn {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {row : conn.Conn Bf Rn} {inc prev : Inc Msg} {sv : conn.Incarnation}
    (hsv : SavedTw laws config key row inc prev sv) :
    sv.send.una = sv.send.max ∧ sv.karn.active = false := by
  refine ⟨?_, ?_⟩
  · have body := hsv
    unfold SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
    dsimp only at body
    repeat (first | exact body.1 | replace body := body.2)
  · have body := hsv
    unfold SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
    dsimp only at body
    repeat (first | exact body.1 | replace body := body.2)

/-- Restore `RowRecords` on the `TIME-WAIT` row `{ timeWaitRestoreRow rowR1 sv with
incarnation.cold_mask := mask, changed := true }` against `resumedNext prev inc`,
combining `SavedTw` (`SND.UNA = SND.MAX`, `karn.active = false`), `SavedEst`
(`rtoEst_of_saved`), and `SavedTwRecords`. -/
theorem rowRecords_restore_time_wait {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {row rowR1 row1 : conn.Conn Bf Rn} {L pre : List (Inc Msg)} {prev inc : Inc Msg}
    {sv : conn.Incarnation} {mask : U8}
    (savedTw : SavedTw laws config key row inc prev sv)
    (savedEst : SavedEst row L)
    (savedRec : SavedTwRecords sv prev row.now.val)
    (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hsv : row.reopen.saved = some sv)
    (hL : L = pre ++ [prev, inc])
    (hle_now : row.now.val ≤ rowR1.now.val)
    (hrow1 : row1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
      incarnation.cold_mask := mask, changed := true }) :
    RowRecords (runsLaw laws) row1 (resumedNext prev inc) := by
  obtain ⟨hunaMax, hkarnFalse⟩ := saved_una_karn savedTw
  let d := resumedNext prev inc
  let sfx := (entries inc.own).filter Entry.setting
  have hag : d.agreed = prev.agreed := rfl
  have hent : entries d.log = entries prev.log.dropLast ++ sfx := resumedNext_entries prev inc
  have hquiet : ∀ e ∈ sfx, TcpLayerTopRowRecovery.Quiet e :=
    fun _ hm => quiet_of_setting (List.mem_filter.mp hm).2
  have hproto : d.proto = proj (entries prev.log.dropLast) := by
    change proj (entries (resumeCarried prev.log inc.own ++ [])) = _
    rw [List.append_nil, resumeCarried_proj]
  have hnewreno_eq : newRenoRecoveryEnd d.agreed (entries d.log) =
      newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (newRenoRecoveryEnd prev.agreed)
      (TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_quiet prev.agreed) _ sfx hquiet
  have hloss_eq : lossEpisode d.agreed (entries d.log) =
      lossEpisode prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (lossEpisode prev.agreed)
      (TcpLayerTopRowRecovery.lossEpisode_snoc_quiet prev.agreed) _ sfx hquiet
  have hdup_eq : dupAcks d.agreed (entries d.log) =
      dupAcks prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (dupAcks prev.agreed)
      (TcpLayerTopRowRecovery.dupAcks_snoc_quiet prev.agreed) _ sfx hquiet
  have hlim_eq : limitedSent d.agreed (entries d.log) =
      limitedSent prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (limitedSent prev.agreed)
      (TcpLayerTopRowRecovery.limitedSent_snoc_quiet prev.agreed) _ sfx hquiet
  have hrto_eq : rtoRecoveryPoint d.agreed (entries d.log) =
      rtoRecoveryPoint prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (rtoRecoveryPoint prev.agreed)
      (TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_quiet prev.agreed) _ sfx hquiet
  have hdef_eq : deferredRtoOrigin d.agreed (entries d.log) =
      deferredRtoOrigin prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (deferredRtoOrigin prev.agreed)
      (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet prev.agreed) _ sfx hquiet
  have hlastText_eq : TcpLayerTopRowRecovery.lastTextSendAt (entries d.log) =
      TcpLayerTopRowRecovery.lastTextSendAt (entries prev.log.dropLast) := by
    unfold TcpLayerTopRowRecovery.lastTextSendAt
    change ((txs d.proto).filter (fun t => !t.seg.data.isEmpty)).getLast?.map (·.t) = _
    rw [hproto]
  have htw1 : row1.state = .TimeWait := by rw [hrow1]; rfl
  have hsend1 : row1.send = sv.send := by rw [hrow1]; rfl
  have hcong1 : row1.congestion = sv.congestion := by rw [hrow1]; rfl
  have hlim_sent1 : row1.send_cold.limited_sent = sv.send_cold.limited_sent := by rw [hrow1]; rfl
  have hhf1 : row1.retrans.first_handoff = sv.retrans.first_handoff := by rw [hrow1]; rfl
  have hkarn1 : row1.karn.active = false := by rw [hrow1]; exact hkarnFalse
  have hrtt1 : row1.rtt = sv.rtt := by rw [hrow1]; rfl
  have hls1 : row1.incarnation.last_send = sv.last_send := by rw [hrow1]; rfl
  have hprobes1 : row1.probes_unanswered = 0#u8 := by rw [hrow1]; exact savedRec.probes_zero
  have hag1 : row1.agreed = sv.agreed := by rw [hrow1]; rfl
  have hece1 : row1.ecn.ece_owed = sv.ecn.ece_owed := by rw [hrow1]; rfl
  have hpseen1 : row1.retrans.probe_seen = sv.retrans.probe_seen := by rw [hrow1]; rfl
  have hpans1 : row1.probe_answered = sv.probe_answered := by rw [hrow1]; rfl
  have hnow1 : row1.now = rowR1.now := by rw [hrow1]; rfl
  have hchal_win : row1.challenge.window_ms = sv.challenge.window_ms := by rw [hrow1]; rfl
  have hchal_le : row1.challenge.count.val ≤ sv.challenge.count.val := by
    rw [hrow1]
    show (if sv.challenge.count > rowR1.settings.challenge_limit
      then rowR1.settings.challenge_limit else sv.challenge.count).val ≤ sv.challenge.count.val
    by_cases hgt : sv.challenge.count > rowR1.settings.challenge_limit
    · have hlt : rowR1.settings.challenge_limit.val < sv.challenge.count.val := hgt
      simp only [hgt, ↓reduceIte]; omega
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
  have hsacked1 : row1.sacked.len = 0#usize := by rw [hrow1]; rfl
  have notSynRecv : row1.state ≠ .SynReceived := by
    rw [htw1]; exact conn.State.noConfusion
  obtain ⟨hwnd, hucross⟩ := TcpLayerTopRowReads.unsent_of_not (Or.inl notSynRecv)
  have hRec1 : RowRecovery row1 d :=
    { newreno_sync := fun _ hlt => by
        rw [hsend1] at hlt ⊢
        rw [hcong1, hnewreno_eq]
        exact savedRec.newreno_sync hlt
      limited_sync := fun _ hest hloss hdup => by
        rw [hag, hproto] at hest
        rw [hloss_eq] at hloss
        rw [hdup_eq] at hdup
        rw [hlim_eq, hlim_sent1]
        exact savedRec.limited_sync hest hloss hdup
      retrans_origin_sync := fun _ hout => by
        rw [hsend1, hunaMax] at hout; exact (Nat.lt_irrefl _ hout).elim
      rto_sync := fun _ hlt rp hrp => by
        rw [hsend1] at hlt ⊢
        rw [hcong1]
        rw [hrto_eq] at hrp
        exact savedRec.rto_sync hlt rp hrp
      handoff_sync := fun _ _ => by
        rw [hhf1, savedRec.no_handoff, hdef_eq]
        exact And.intro (fun h => nomatch h) (fun _ => savedRec.deferred_none)
      syn_resent_timeout := fun hss => by rw [htw1] at hss; cases hss
      karn_before := TcpLayerTopRowRecovery.karnBefore_of_inactive hkarn1
      rto_est_sync := rtoEst_of_saved (sv := sv) hrtt1 (savedEst.estimate hsr hftw hsv hL)
      last_send_sync := fun _ t0 ht0 => by
        rw [hlastText_eq] at ht0; rw [hls1]; exact savedRec.last_send_sync t0 ht0
      karn_after := TcpLayerTopRowRecovery.karnAfter_of_inactive hkarn1 }
  have hReads1 : RowReads row1 d :=
    { ka_off_probes := TcpLayerTopRowReads.kaOffProbes_of_zero hprobes1
      tw_probes_zero := TcpLayerTopRowReads.twProbesZero_of_zero hprobes1
      ecn_off_quiet := fun _ hoff => by
        rw [hece1]; exact savedRec.ecn_off_quiet (hag1 ▸ hoff)
      ecn_may_mark := fun _ _ _ hon => by
        rw [hproto]; exact savedRec.ecn_may_mark (hag1 ▸ hon)
      tw_no_handoff := fun _ => hhf1.trans savedRec.no_handoff
      challenge_sync := fun _ =>
        ⟨by rw [hchal_win, hnow1]; exact Nat.le_trans savedRec.challenge_window hle_now,
         fun rb k => by
           rw [hag, hent, hchal_win]
           exact Nat.le_trans hchal_le (Nat.le_trans (savedRec.challenge_count rb k)
             (TcpLayerTopDataRfcRx.challengeCountSince_le_append
               (tcpLocalConfigOf rb k) prev.agreed (entries prev.log.dropLast) sfx
               sv.challenge.window_ms.val))⟩
      syn_sent := TcpLayerTopRowReads.synSent_of_not_synSent
        (by rw [htw1]; exact conn.State.noConfusion)
      probe_sync := fun _ => by
        refine ⟨?_, ?_⟩
        · change row1.retrans.probe_seen = true ↔
            ((withPrefix d.proto).any fun pe => match pe.2 with
              | .sent x => isEffProbe d.agreed pe.1 x.seg | _ => false) = true
          rw [hpseen1, hag, hproto]; exact savedRec.probe_seen
        · rw [hpans1, hpseen1]; exact savedRec.probe_answered
      crossing_taken := TcpLayerTopRowReads.crossingTaken_of_not_synRecv notSynRecv
      crossing_awaited := TcpLayerTopRowReads.crossingAwaited_of_not_synRecv notSynRecv
      unsent_wnd := hwnd
      unsent_crossing := hucross
      awaited_syns := TcpLayerTopRowReads.awaitedSyns_of_not_synRecv notSynRecv
      reopened_settled := TcpLayerTopRowReads.reopenedSettled_of_not_synRecv notSynRecv
      fin_ack_owed := TcpLayerTopRowReads.finAckOwed_of_tw htw1
      awaited_fresh := TcpLayerTopRowReads.awaitedFresh_of_not_synRecv notSynRecv
      synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_not_synRecv notSynRecv
      awaited_open := TcpLayerTopRowReads.awaitedOpen_of_not_synRecv notSynRecv
      awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_not_synRecv notSynRecv
      syn_unseen := TcpLayerTopRowReads.synUnseen_of_tw htw1
      synack_head := TcpLayerTopRowReads.synackHead_of_tw htw1
      shift_off := fun _ _ off => by
        rw [hag1] at off ⊢
        exact savedRec.shift_off off
      closing_no_text := TcpLayerTopRowReads.closingNoText_of_not_closing
        (by rw [htw1]; exact conn.State.noConfusion) }
  exact ⟨hRec1, hReads1, RowPathCong.of_idle (fun _ => htw1),
    RowSackCong.of_empty (by rw [hsacked1]; rfl)⟩

/-- `RowRecords` across an ECN timer-hold release (`TickEcnRelease` with
`first_handoff = .None`) on an unsent `SYN-RECEIVED` row (`send.max = send.iss`). -/
theorem rowRecords_synRecv_ecn_release {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (hsr : row.state = .SynReceived)
    (hmaxIss : row.send.max = row.send.iss)
    (hbr : TickEcnRelease row clk)
    (hnoHf : row.retrans.first_handoff = .None)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1) :
    RowRecords (runsLaw laws) row1
      (TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired clk.val))) ∧
      ReopenKept row row1 := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired clk.val))
  have hag : inc'.agreed = inc.agreed := rfl
  have hent : entries inc'.log = entries inc.log ++ [.timerExpired clk.val] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.timerExpired clk.val)])) =
      entries (inc.carried ++ inc.own) ++ [.timerExpired clk.val]
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]; rfl
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hent]
    unfold proj
    rw [List.filterMap_append]
    simp [Entry.event?]
  obtain ⟨hft, rowI, r2, a', at', pt', wt', hk, hrcm, hack_s, _, _, hrow1⟩ :=
    TcpLayerTopTimersTickEcnShape.tick_ecn_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hnoHf hrun
  obtain ⟨mask, hrcm_spec, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowI with
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := { rowI.ecn with timer_hold := false } }
  have hr2 : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := { rowI.ecn with timer_hold := false } } :=
    ok_inj (hrcm.symm.trans hrcm_spec)
  have hle_now : row.now.val ≤ clk.val := hinv.row_now_le
  have hunaEqIss : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have hunaMax : row.send.una = row.send.max := hunaEqIss.trans hmaxIss.symm
  have hest_false : established inc.agreed inc.proto = false :=
    synRecv_established_false matched hsr
  have hstate : row1.state = row.state := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).1
  have hstSr : row1.state = .SynReceived := hstate.trans hsr
  have hsend : row1.send = row.send := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).2.2.2.2.2.2.2.2.2.1
  have hretrans : row1.retrans = row.retrans := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).2.2.2.2.2.2.1
  have hcong : row1.congestion = row.congestion := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrtt : row1.rtt = row.rtt := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hkarn : row1.karn = row.karn := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hsendCold : row1.send_cold = row.send_cold := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hagRow : row1.agreed = row.agreed := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hends : row1.ends = row.ends := by
    rw [hrow1, hr2]; exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).2.2.1
  have hka_ms : row1.keep_alive_ms = row.keep_alive_ms := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hprobes : row1.probes_unanswered = row.probes_unanswered := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hece : row1.ecn.ece_owed = row.ecn.ece_owed := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hchal : row1.challenge = row.challenge := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hpans : row1.probe_answered = row.probe_answered := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hls : row1.incarnation.last_send = row.incarnation.last_send := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hsacked : row1.sacked = row.sacked := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hrecv : row1.recv = row.recv := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hreopen : row1.reopen = row.reopen := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hlas : row1.last_ack_sent = row.last_ack_sent := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hset : row1.settings = row.settings := by
    rw [hrow1, hr2]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hnow1 : row1.now = clk := by
    rw [hrow1, hr2]; change rowI.now = clk; exact idleKept_now hk
  have hnow_le : row.now.val ≤ row1.now.val := by rw [hnow1]; exact hle_now
  have hfinAck1 : TcpLayerTopRowReads.FinAckOwed row1 := by
    by_cases hdue_ack : r2.timers.ack.val ≤ clk.val ∧ r2.timers.ack.val < seq.FAR.val
    · rw [ite_eq_left hdue_ack] at hack_s
      exact TcpLayerTopRowReads.finAckOwed_of_owed (by rw [hrow1, hack_s.1])
    · rw [ite_eq_right hdue_ack] at hack_s
      have hr2_ack : r2.timers.ack = row.timers.ack := by
        rw [hr2]
        rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
        · rfl
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
      have hr2_owed : r2.ack_owed = row.ack_owed := by
        rw [hr2]
        rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
        · rfl
        · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
      exact TcpLayerTopRowReads.finAckOwed_of_same old.2.1.fin_ack_owed hstate
        (congrArg (·.fin) hrecv) (by rw [hrow1, hack_s.2, hr2_ack])
        (fun ho => by rw [hrow1, hack_s.1, hr2_owed]; exact ho)
  have hRec1 : RowRecovery row1 inc' :=
    { newreno_sync := fun _ hlt => by
        rw [hsend, hmaxIss] at hlt; exact (Nat.lt_irrefl _ hlt).elim
      limited_sync := fun _ hest => by
        rw [hag, hproto, hest_false] at hest; cases hest
      retrans_origin_sync := fun _ hout => by
        rw [hsend, hunaMax] at hout; exact (Nat.lt_irrefl _ hout).elim
      rto_sync := fun _ hlt => by
        rw [hsend, hmaxIss] at hlt; exact (Nat.lt_irrefl _ hlt).elim
      handoff_sync := fun _ _ => by
        have hhf1 : row1.retrans.first_handoff = .None :=
          (congrArg (·.first_handoff) hretrans).trans hnoHf
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.1.handoff_sync hft hunaMax).2 hnoHf
        have hdef1 : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
          rw [hag, hent, deferredRtoOrigin_snoc_timer, hdef0]
        rw [hhf1]
        exact And.intro (fun h => nomatch h) (fun _ => hdef1)
      syn_resent_timeout := fun hss => by rw [hstSr] at hss; cases hss
      karn_before := TcpLayerTopRowRecovery.karnBefore_snoc old.1.karn_before
        (fun _ => hft) (congrArg (·.stamps) hagRow) hkarn (congrArg (·.una) hsend)
        (congrArg (·.max) hsend) hag hent (fun _ _ h => by cases h)
      rto_est_sync := TcpLayerTopRowRecovery.rtoEst_of_same old.1.rto_est_sync
        (fun _ => hft) hrtt
        (by rw [hag, hent, TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc _ _ _ _
              (fun _ _ h => by cases h) (fun _ h => by cases h)])
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_same old.1.last_send_sync
        (fun _ => hft) hls
        (by
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          change ((txs inc'.proto).filter (fun t => !t.seg.data.isEmpty)).getLast?.map (·.t) = _
          rw [hproto]; rfl)
      karn_after := TcpLayerTopRowRecovery.karnAfter_snoc old.1.karn_after
        (fun _ => hft) (congrArg (·.stamps) hagRow) hkarn (congrArg (·.una) hsend)
        (congrArg (·.max) hsend) hag hent (fun _ _ h => by cases h) }
  have hReads1 : RowReads row1 inc' :=
    old.2.1.of_same hstate hka_ms hprobes (congrArg (·.ecn) hagRow) hece
      (congrArg (·.first_handoff) hretrans) hnow_le hchal hag [.timerExpired clk.val] hent
      (TcpLayerTopRowReads.ecnMayMarkReady_of_same hstate (congrArg (·.iss) hsend) (congrArg (·.max) hsend))
      (by rw [hproto]; exact id)
      (fun _ hss => absurd hss (by rw [hstSr]; exact conn.State.noConfusion))
      (fun hold => TcpLayerTopRowReads.probeSync_of_same hold hstate
        (congrArg (·.probe_seen) hretrans) hpans
        (by unfold TcpLayerTopRowReads.effProbeAny; rw [hag, hproto]))
      (fun hold => TcpLayerTopRowReads.crossingTaken_of_same hold hstate
        (congrArg (·.crossing) hsendCold) (by rw [hproto]) (by rw [hproto]; exact id))
      (fun hold => TcpLayerTopRowReads.crossingAwaited_of_same hold hstate
        (congrArg (·.crossing) hsendCold) (by rw [hproto]) (by rw [hproto]; exact id))
      (fun hold => TcpLayerTopRowReads.unsentWnd_of_same hold hstate hsend
        (congrArg (·.next) hrecv) (congrArg (·.edge) hrecv))
      (fun hold => TcpLayerTopRowReads.unsentCrossing_of_same hold hstate hsend
        (congrArg (·.crossing) hsendCold))
      (fun hold => TcpLayerTopRowReads.awaitedSyns_of_same hold hstate
        (congrArg (·.crossing) hsendCold) (by rw [hproto])
        (fun syns => ⟨TcpLayerTopRowReads.peerSynIrs_of_same syns.1
            (congrArg (·.irs) hrecv) (by rw [hproto]),
          TcpLayerTopRowReads.ourSynIss_of_same syns.2 (congrArg (·.iss) hsend)
            (congrArg (·.max) hsend) (by rw [hproto])⟩))
      (fun hold => TcpLayerTopRowReads.reopenedSettled_of_same hold hstate
        (congrArg (·.from_tw) hreopen) (congrArg (·.crossing) hsendCold))
      (fun _ => hfinAck1)
      (fun hold => TcpLayerTopRowReads.awaitedFresh_of_same hold hstate
        (congrArg (·.crossing) hsendCold) (congrArg (·.stamps) hagRow)
        (by
          unfold TcpLayerUser.connSynTimestampOffer
          rw [hsendCold, show row1.offer_timestamps = row.offer_timestamps from
            congrArg (·.offer_timestamps) hset])
        hlas (congrArg (·.next) hrecv) (congrArg (·.irs) hrecv)
        (congrArg (·.ts_bytes) hsendCold) (congrArg (·.ts_bytes_at) hsendCold)
        hnow_le (by rw [hproto]) (fun _ => by rw [hproto])
        (by rw [hag, hproto]) (by rw [hproto]))
      (fun hold => TcpLayerTopRowReads.synRecvMaxLe_of_same hold hstate
        (congrArg (·.iss) hsend) (congrArg (·.max) hsend))
      (fun hold => TcpLayerTopRowReads.awaitedOpen_of_same hold hstate
        (congrArg (·.crossing) hsendCold) (congrArg (·.scaling) hagRow)
        (congrArg (·.send_shift) hagRow) (by rw [hproto]; exact id))
      (fun hold => TcpLayerTopRowReads.awaitedQuiet_of_same hold hstate
        (congrArg (·.crossing) hsendCold) (by rw [hproto]) hece (by rw [hproto]))
      (fun old => TcpLayerTopRowSynUnacked.unseen_of_same old hstate
        (congrArg (·.iss) hsend) (congrArg (·.una) hsend) (congrArg (·.probe_seen) hretrans))
      (fun old => TcpLayerTopRowSynUnacked.owedHead_of_log old hag hproto)
      (fun hold => TcpLayerTopRowReads.shiftOff_of_agreed hold hstate hagRow)
      (fun _ => TcpLayerTopRowReads.closingNoText_of_not_closing
        (by rw [hstSr]; exact conn.State.noConfusion))
  have hPath1 : RowPathCong row1 inc' :=
    old.2.2.1.of_same (RowPathCong.same_state hstate) (congrArg (·.network) hends)
      (congrArg (·.path_mss) hsendCold) (congrArg (·.mss) hcong) (congrArg (·.stamps) hagRow)
      (fun _ => by rw [hproto])
  have hsacked_empty : row1.sacked.len.val = 0 := by
    rw [hsacked]
    have hruns := hinv.slot_wf.2.2.2.2.2.2.1
    have hsro := TcpLayerSackInv.board_to_sliceRunsOk hruns.len_le hruns.apart hruns.within
    by_cases hpos : 0 < row.sacked.len.val
    · obtain ⟨hlo, hlt, hhi⟩ := hsro.bounds 0 hpos
      exact absurd (Nat.lt_of_le_of_lt hlo (Nat.lt_of_lt_of_le hlt hhi))
        (by rw [hunaMax]; exact Nat.lt_irrefl _)
    · omega
  have hSack1 : RowSackCong (runsLaw laws) row1 inc' :=
    RowSackCong.of_empty hsacked_empty
  exact ⟨⟨hRec1, hReads1, hPath1, hSack1⟩, ReopenKept.of_same hstate hreopen (now := hnow_le)⟩

/-! ## Section 5: Six-branch sent `SYN-RECEIVED` and unsent `SYN-RECEIVED` due-tick dispatchers over `TcpTopInvPlus` -/

/-- **Carried six-branch Phase 4 due-tick dispatch for sent `SYN-RECEIVED` rows:**
preserves `RowsInvPlus` (`RecordsInv`) and `TcpTopInvPlus` across all six reachable
branches of `Tcp.tick_row_for_take` on a clock-stepped host `s0` holding a sent
`SYN-RECEIVED` row with a due timer at `eff = s0.clock`. -/
theorem synRecv_due_tick_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row eff)
    (hsavedTwRec : row.reopen.from_tw = true → ∀ sv pre prev inc,
      row.reopen.saved = some sv →
      cs (slotRecordId slot row) = pre ++ [prev, inc] →
      SavedTwRecords sv prev row.now.val) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
      SynRecvDueTickOutcome row eff closed current := by
  subst hclk
  have hRows := hRowsPlus.1
  have hRec := hRowsPlus.2
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have houtstanding : row.send.una.val < row.send.max.val := by rw [hunaEq]; exact hsent
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hsr] at this; cases this
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  by_cases hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- Branch 1: idle / user-timeout close (`closed = true`).
    obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot (Or.inr ⟨⟨hwake.1, hwake.2⟩, hnotTw, hidle⟩) htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
    obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_timing
        hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnotTw hidle
    have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
      rw [hrow1Cl, hsr]; rfl
    have hcl_true : closed = true := by
      rw [(hdirect hnoLis).1, hrow1Cl]; rfl
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    subst hcl_true
    have hrec' : RecordsInv laws after cs' :=
      recordsInv_out_gone hRec hslot out
        (fun r hr => by rw [slot_row_eq hr currentSlot, hstClosed]; exact id) off
    have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
      ⟨kept.kept, kept.clock_inv, kept.host_queue,
        ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩
    exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
      ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hstClosed⟩
  · have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x)⟩
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hr2 : RtoR2Hit row s0.clock
      · have hretDue : TcpLayerTopTimersTickReturnRun.ReturnDue row s0.clock :=
          ⟨hsr, ⟨hwake.1, hwake.2⟩, hnoIdle, hret, houtstanding, hr2⟩
        have hsynRetry : TcpLayerTopTimersTickReturnListenStep.SynRetryMatches (cs := cs) slot row :=
          TcpLayerTopTimersTickRecordInputs.synRetryMatches_of_rowsInvPlus_flight
            hRowsPlus hslot hft houtstanding
        by_cases hsaved : row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true
        · -- Branch 2: R2 return to TIME-WAIT (keeps `.TimeWait` or closes immediately).
          obtain ⟨out, events, kept, atNow, _, _, cs', reads', rows', nb', due', off, lastTw, onTime'⟩ :=
            TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_of_run_with_timing_records
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hsaved⟩ hsynRetry htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
          have hp := fun hft' hsyn =>
            TcpLayerTopTimersTickReturnOut.syn_probe_not_answered hRel hslot hft' hsyn
          obtain ⟨_, _, _, _, _, hends, hstCases, hslot1, _, _, _⟩ :=
            TcpLayerTopTimersTickReturnTwRel.tick_return_tw_rel_with_timing
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hsaved⟩ htick hsynRetry hp
          obtain rfl := slot_row_eq hslot1 currentSlot
          rcases hstCases with htw | hcl
          · have hclosedF : closed = false := by
              cases closed with
              | false => rfl
              | true => have := closedIff.mp rfl; rw [htw] at this; cases this
            subst hclosedF
            obtain ⟨rowI, rowR1, self1, hk, hmark, hres, hclIfDue, hkeepIfNotDue⟩ :=
              TcpLayerTopTimersTickReturnRun.tick_return_tw_run
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                row row1 s0.clock hle_now hpre ⟨hretDue, hsaved⟩ hrun0
            have hnotTwSelf : ¬ TcpLayerTopTimersTickReturnRun.TwDue self1 s0.clock := by
              intro hdueSelf
              have hclRun := hclIfDue hdueSelf
              obtain ⟨_, r', _, hcl', hr', _, _, _, _⟩ :=
                TcpLayerTopTimersTickRow.close_row_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
              have hr1eq : row1 = r' := ok_inj (hclRun.symm.trans hcl')
              rw [hr1eq, hr'] at htw; cases htw
            have hrow1EqSelf : row1 = self1 := hkeepIfNotDue hnotTwSelf
            obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp hsaved.2
            have hpresR1 : rowR1.reopen.saved = some sv := by
              rw [TcpLayerTopTimersTickReturnRun.marked_restore_saved hk hmark]; exact hsv
            obtain ⟨mask, hactual, _⟩ :=
              TcpLayerTopTimersTickRto.restore_time_wait_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                rowR1 sv hpresR1
            have hselfEq : self1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
                incarnation.cold_mask := mask, changed := true } := ok_inj (hres.symm.trans hactual)
            have hrow1Eq : row1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
                incarnation.cold_mask := mask, changed := true } := hrow1EqSelf.trans hselfEq
            have hnowR1 : rowR1.now = s0.clock := by
              rw [r1Marked_now hmark, idleKept_now hk]
            have hnowEq : row1.now = s0.clock := by
              rw [hrow1Eq]; exact hnowR1
            have hrtoFar : row1.incarnation.timers.retransmit = seq.FAR := by
              rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE]
            have hutFar : row1.user_timeout_at = seq.FAR := by
              rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow]
            have hnotTwRow1 : ¬ TcpLayerTopTimersTickReturnRun.TwDue row1 s0.clock := by
              rw [hrow1EqSelf]; exact hnotTwSelf
            have hnotTwDue : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock = false := by
              by_contra hne
              have ht : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock = true := by
                cases h0 : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock <;> simp_all
              obtain ⟨hst', hcond⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row1 s0.clock).mp ht
              exact hnotTwRow1 ⟨hst', hcond.imp (fun f => ⟨f.2, f.1⟩) id⟩
            have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) :=
              fun hf => hnotTwRow1 ⟨htw, Or.inr hf⟩
            have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧
                row1.timers.wake.val < seq.FAR.val) := by
              intro hw
              have hwkEq : row1.timers.wake = row1.timers.time_wait := by
                rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow]
              rw [hwkEq] at hw
              exact hnotTwRow1 ⟨htw, Or.inl hw⟩
            have hrec' : RecordsInv laws after cs' := by
              refine recordsInv_out_tw hRec hslot out off lastTw ?_
              intro r pre prev inc hrSlot _ hL _ savedEst
              obtain rfl := slot_row_eq hrSlot currentSlot
              have hlastInc : (cs (slotRecordId slot row)).getLast? = some inc := by
                rw [hL]; simp
              obtain ⟨_, _, _, hm0⟩ :=
                TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last hRows hslot hft hlastInc
              have hact0 : ActiveRowInc mem laws s0 cs l slot row inc :=
                ⟨hslot, by rw [hsr]; exact conn.State.noConfusion, hlastInc, hm0⟩
              obtain ⟨_, _, sv0, pre0, prev0, hsv0, hcs0, hbody0⟩ :=
                hRows.reopen_saved_sync slot row inc hact0 hsaved.1
              obtain rfl := Option.some.inj (hsv.symm.trans hsv0)
              obtain ⟨_, hcons⟩ := List.append_inj' (hL.symm.trans hcs0) rfl
              obtain rfl := (List.cons.inj hcons).1
              exact rowRecords_restore_time_wait (mem := mem) (laws := laws) hbody0 savedEst
                (hsavedTwRec hsaved.1 sv pre prev inc hsv hL) hsr hsaved.1 hsv hL
                (by rw [hnowR1]; exact hle_now) hrow1Eq
            have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
              ⟨kept.kept, kept.clock_inv, kept.host_queue,
                ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩
            exact ⟨false, after, row1, events, cs', htick, frame, currentSlot, hplus', reads',
              ⟨rows', hrec'⟩, nb', due', atNow, onTime',
              .timeWait row1 htw hnowEq hnotTwDue hrtoFar hutFar hends hnotWake hnotFar⟩
          · have hclosedT : closed = true := closedIff.mpr hcl
            subst hclosedT
            have hrec' : RecordsInv laws after cs' :=
              recordsInv_out_gone hRec hslot out
                (fun r hr => by rw [slot_row_eq hr currentSlot, hcl]; exact id) off
            have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
              ⟨kept.kept, kept.clock_inv, kept.host_queue,
                ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩
            exact ⟨true, after, row1, events, cs', htick, frame, currentSlot, hplus', reads',
              ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed row1 hcl⟩
        · by_cases hpassive : row.opened = conn.Opened.Passive
          · -- Branch 3: R2 passive return to LISTEN (keeps `.Listen` or closes on conflict).
            obtain ⟨out, events, kept, atNow, _, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
              TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing
                hRel hR hRows hNB hDue rfl hslot ⟨hretDue, hsaved, hpassive⟩ hsynRetry htick
            obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
            have hp := fun hft' hsyn =>
              TcpLayerTopTimersTickReturnOut.syn_probe_not_answered hRel hslot hft' hsyn
            obtain ⟨_, _, _, _, _, hends, hstCases, cur', hslot', _, hkeep, _, _⟩ :=
              TcpLayerTopTimersTickReturnListenRel.tick_return_listen_rel_with_timing
                hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hsaved, hpassive⟩
                hsynRetry htick hp
            obtain rfl := (slot_row_eq hslot' currentSlot).symm
            cases hcl : closed with
            | true =>
              rw [hcl] at htick
              have hclSt := closedIff.mp hcl
              have hrec' : RecordsInv laws after cs' :=
                recordsInv_out_gone hRec hslot out
                  (fun r hr => by rw [slot_row_eq hr currentSlot, hclSt]; exact id) off
              have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
                ⟨kept.kept, kept.clock_inv, kept.host_queue,
                  ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩
              exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
                ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hclSt⟩
            | false =>
              rw [hcl] at htick
              have hcurEq : cur = row1 := hkeep hcl
              have hlis : cur.state = .Listen := by rw [hcurEq]; exact hstCases
              have hrec' : RecordsInv laws after cs' :=
                recordsInv_out_gone hRec hslot out
                  (fun r hr => by rw [slot_row_eq hr currentSlot, hlis]; exact id) off
              have hwakeFar : cur.timers.wake = seq.FAR :=
                ((rows'.slot_wf slot cur currentSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis).1
              have hnotTwRow : row.reopen.from_tw = false := by
                cases hf : row.reopen.from_tw with
                | false => rfl
                | true =>
                  exfalso
                  obtain ⟨inc, hlast, hrm, _⟩ :=
                    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
                  have hact : ActiveRowInc mem laws s0 cs l slot row inc :=
                    ⟨hslot, by rw [hsr]; exact conn.State.noConfusion, hlast, hrm⟩
                  obtain ⟨_, _, sv, _, _, hsv, _⟩ := hRows.reopen_saved_sync slot row inc hact hf
                  exact hsaved ⟨hf, by rw [hsv]; rfl⟩
              obtain ⟨rowI, rowR1, hk, hmark, hla⟩ :=
                TcpLayerTopTimersTickReturnRun.tick_return_listen_run
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row row1 s0.clock hle_now hpre ⟨hretDue, hsaved, hpassive⟩ hrun0
              obtain ⟨_, row', _, hla', hrow', _, _, _⟩ :=
                TcpLayerTopTimersTickRto.listen_again_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  rowR1
              have hr1eq : row1 = row' := ok_inj (hla.symm.trans hla')
              have hnowEq : cur.now = s0.clock := by
                rw [hcurEq, hr1eq, hrow']
                change rowR1.now = s0.clock
                rw [r1Marked_now hmark, idleKept_now hk]
              have hportEq : cur.ends.local_port = row.ends.local_port := by
                rw [hcurEq, hends]
              have hboundEq : cur.bound = row.bound := by
                rw [hcurEq, hr1eq, hrow']
                change rowR1.bound = row.bound
                rw [r1Marked_bound hmark]
                exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).2.2.2.1
              have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
                ⟨kept.kept, kept.clock_inv, kept.host_queue,
                  ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩
              exact ⟨false, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
                ⟨rows', hrec'⟩, nb', due', atNow, onTime',
                .listen cur hlis hnowEq hwakeFar hportEq hboundEq hpassive hnotTwRow⟩
          · -- Branch 4: R2 active abort (`closed = true`).
            have hnsr : ¬ (row.state = .SynReceived ∧
                ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
                  row.opened = conn.Opened.Passive)) := by
              rintro ⟨_, hsp⟩; exact hsp.elim hsaved hpassive
            obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
              TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                hR hRows hNB hDue hRel rfl hslot ⟨hwake.1, hwake.2⟩ hnoIdle hret houtstanding hr2
                (hinputs.2.1 hft houtstanding hr2).2 hnsr htick
            obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
            obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
              TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
                hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnoIdle
                hret houtstanding hr2 (hinputs.2.1 hft houtstanding hr2).2 hnsr
            have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
              rw [hrow1Cl, hsr]; rfl
            have hcl_true : closed = true := by
              rw [(hdirect hnoLis).1, hrow1Cl]; rfl
            have hstCl : cur.state = .Closed := closedIff.mp hcl_true
            subst hcl_true
            have hrec' : RecordsInv laws after cs' :=
              recordsInv_out_gone hRec hslot out
                (fun r hr => by rw [slot_row_eq hr currentSlot, hstCl]; exact id) off
            have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
              ⟨kept.kept, kept.clock_inv, kept.host_queue,
                ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩
            exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
              ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hstCl⟩
      · -- Branch 5: RTO backoff (stays `.SynReceived`).
        have hbranch : TickRtoBackoff row s0.clock :=
          ⟨hnotTw, ⟨hwake.1, hwake.2⟩, hnoIdle, hret, houtstanding, hr2⟩
        obtain ⟨inc, hlast, matched, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
        obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
        have hrange : TimerResentRange row inc := (hinputs.1 hbranch init inc hcs_last).1
        have hretry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row s0.clock :=
          (hinputs.1 hbranch init inc hcs_last).2
        let nm := slotRecordId slot row
        let es := rtoEntries inc row row1.congestion s0.clock
        let evs := es.map (closeEv nm inc.pair)
        let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
        let afterInc := Inc.appendOwn inc (es.map Ev.entry)
        let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
        let installed : Tcp M Bf Rn Rw Ow :=
          TcpLayerTopTimersTickTake.raiseFlags row1 { s0 with rows := back (some row1) }
        obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _, _, _, hut_r1, _⟩, _, hack_s, hpers_s, _,
          hrow1_tail, _, hrt_val, hrto_val, _, _, _, _, _, _, _, _, _, _, _, _, fields, _, _,
          keptParts⟩ :=
          tick_rto_shape
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            hinv rfl hbranch hrun0
        have hstate : row1.state = row.state := keptParts .state (by decide)
        have hstSr : row1.state = .SynReceived := hstate.trans hsr
        have hlive : row.state ≠ .Closed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft hft
        have hnamed : nm ∈ names (toHostLog l) := matched.in_names
        have hmember : inc ∈ cs nm := by rw [hcs_last]; simp
        have hvalid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
          (hR.1 nm hnamed).2.2.2.2.2.2.2.2 inc hmember
        have hsamples : RttSamplesOk inc.agreed (entries inc.log) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := hvalid
          exact sampleRule
        have holdTimes := hRel.clock_inv.host_time_le
        have htimed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnamed)
          (fun ev found ta eq => holdTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
          inc hmember
        have hresent := resent_by_timer_of_range matched hft (hpre.iss hft) houtstanding
          hpre.diff hrange
        have holdLast : LastRecords (runsLaw laws) row (cs (slotRecordId slot row)) :=
          hRec slot row hslot
        have holdRec : RowRecords (runsLaw laws) row inc := holdLast.last inc hlast
        have hest_false : established inc.agreed inc.proto = false :=
          synRecv_established_false matched hsr
        let cr : Bool := !rtoZwp row && ectEver inc.proto
        have hproto_cw : afterInc.proto = cwOpt cr s0.clock.val inc.proto := by
          change proj (entries afterInc.log) = cwOpt cr s0.clock.val (proj (entries inc.log))
          rw [appendOwn_entries, entries_map_entry]
          exact proj_backoff (entries inc.log) s0.clock.val (rtoCong inc row row1.congestion) cr
            (rtoR1Hit row s0.clock) (rtoR1Report row s0.clock)
        obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
          row_matches_backoff hinv matched hbranch hrun0 hsamples hvalid htimed hresent hretry
            (fun he => by rw [hest_false] at he; cases he)
            (fun he => by rw [hest_false] at he; cases he)
        have hhostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ evs)) records :=
          host_reads_backoff hR hnamed hcs_last holdTimes matched.not_ended validAfter
        have hactual : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock row1 := by
          simp only [TcpLayerTopTimersTickTake.TickRun, show (row.timers.wake.val ≤ s0.clock.val ∧
            row.timers.wake.val < seq.FAR.val) ∨ (s0.clock = seq.FAR ∧ row.incarnation.tw_at_far = true)
            from Or.inl ⟨hwake.1, hwake.2⟩, ↓reduceIte]
          exact hrun_bumped
        have hliveResult : TcpLayerTopTimersTickTake.stateClosed row.state = false := by
          rw [hsr]; rfl
        have hselectedTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (false, installed) := by
          rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s0 slot s0.clock row row1 back
            hmut hactual, hstate, TcpLayerTopTimersTickRelOut.backToListen_same]
          simp only [Bool.false_eq_true, ↓reduceIte, hliveResult, installed]
        obtain ⟨hcl_eq, hinsta_eq⟩ := Prod.mk.inj (ok_inj (htick.symm.trans hselectedTick))
        subst hcl_eq; subst hinsta_eq
        obtain ⟨_, hframe, currentSlot, reportFlags, adviceFlags, step⟩ :=
          slot_step_backoff hinv hslot hmut hcs_last hbranch hrun0 hselectedTick
        have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
        have goodSlot := slot_inv_backoff hinv hbranch hrun0 reportFlags adviceFlags step matchAfter
        obtain ⟨_, _, _, pending, _⟩ := hRel.host_queue.pending_reports_match
        obtain ⟨pendingAfter, reportsAfter⟩ := backoff_reports fields (pending slot row hslot)
        have facts : ∀ e ∈ es,
            let x := closeEv nm inc.pair e
            let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
            x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
            tag.ev.isOpen = false ∧ tag.ev.time = some s0.clock.val ∧
            ∀ owed, owedStep owed x = some owed := by
          intro e found
          change e ∈ rtoEntries inc row row1.congestion s0.clock at found
          rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        have quiet : ∀ x ∈ evs,
            x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
            ∀ owed, owedStep owed x = some owed := by
          intro x found
          obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
          obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
          exact ⟨a, b, c, d, time, owed⟩
        have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s0.clock.val := by
          intro x found
          obtain ⟨entry, member, rfl⟩ :=
            (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
          obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
          exact ⟨openCall, time⟩
        obtain ⟨hnewRec, hreopenKept⟩ :=
          rowRecords_synRecv_rto_backoff hinv matched holdRec hsr hsent hbranch hrun0
            hretry containsAfter
        have hrec_nm : records (slotRecordId slot row) = init ++ [afterInc] := step.cs'_nm
        have hlastRec1 : LastRecords (runsLaw laws) row1 (records (slotRecordId slot row1)) := by
          rw [recordId_of_generation fields.generation_eq, hrec_nm]
          have holdInit : LastRecords (runsLaw laws) row (init ++ [inc]) := by
            simpa only [hcs_last] using holdLast
          exact holdInit.of_snoc hreopenKept (fun _ => hnewRec)
        have hnotEndedAfter : TcpProtoSpec.ended afterInc.proto = false := by
          rw [hproto_cw, ended_cw]
          exact matched.not_ended
        have hallSynsAfter :
            TcpProtoSpec.crossingSyns afterInc.proto = false →
              (∀ s1 ∈ TcpProtoSpec.ourSyns afterInc.proto,
                ∀ s2 ∈ TcpProtoSpec.ourSyns afterInc.proto,
                  s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
              (∀ s1 ∈ TcpProtoSpec.peerSyns afterInc.proto,
                ∀ s2 ∈ TcpProtoSpec.peerSyns afterInc.proto,
                  s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
          rw [hproto_cw, crossingSyns_cw, ourSyns_cw, peerSyns_cw]
          exact hRows.all_syns_ws nm hnamed inc hmember
        have framed : TcpTopRel mem laws config key installed (l ++ evs) h ∧
            ∃ cs',
              HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                (toHostLog (l ++ evs)) cs' ∧
              RowsInv mem laws config key installed cs' (l ++ evs) ∧
              NotBeforeInv mem laws installed cs' (l ++ evs) ∧
              DueInv mem laws installed cs' (l ++ evs) ∧
              (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧ cs' = records := by
          refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
            (recordsFit := fun cs' => cs' = records) hRel hslot update
            TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
            fields.generation_eq (keptParts .ends (by decide)) (keptParts .bound (by decide))
            fields.reset_eq hlive (Or.inl hstate)
            (fun _ bit => ⟨hlive, fields.deferred_eq ▸ bit⟩)
            (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
            (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
              intro e found _
              rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                intro equal <;> cases equal))
            (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
            (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩)
            (fun x found => (quiet x found).2.2.2.2.1)
            (fun owed x found => (quiet x found).2.2.2.2.2 owed)
            reportsAfter pendingAfter hR hRows hNB hDue ?_
          intro _
          refine ⟨records, afterInc, hhostRead, step.cs'_other, ?_, ?_, ?_, hallSynsAfter,
            goodSlot, (fun impossible => (hlive (hstate.symm.trans impossible)).elim),
            (fun _ => matchAfter), rfl⟩
          · intro c found
            have installedLast : records (slotRecordId slot row) = init ++ [afterInc] := step.cs'_nm
            rw [installedLast] at found
            rw [hcs_last, List.dropLast_concat]
            rcases List.mem_append.1 found with present | final
            · exact Or.inl present
            · exact Or.inr (List.mem_singleton.1 final)
          · exact hRows.reopen_no_syn_data nm hnamed inc hmember
          · intro listening
            have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen
              afterInc.toConn listening
            change TcpProtoSpec.ended afterInc.proto = true at ended
            rw [hnotEndedAfter] at ended
            cases ended
        obtain ⟨kept, _, reads', rows', nb', due', off, rfl⟩ := framed
        have hrec' : RecordsInv laws installed records :=
          recordsInv_of_slotUpdate hRec update hslot off (fun _ => hlastRec1)
        have atNow : (tcpHostForm config.receive_bytes key).At s0.clock.val evs :=
          TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
        have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key).Own e :=
          fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
        have onTime' : OnTime (tcpHostForm config.receive_bytes key) l evs s0.clock.val s0.clock.val :=
          (onTime_backoff_of_step hRel hR hRows kept reads' rows' step update.clock hlive hstate
            hproto_cw atNow own
            (fun _ found _ _ same => by
              obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
              cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
        have hnowEq : row1.now = s0.clock := fields.clock_eq
        have hendsEq : row1.ends = row.ends := keptParts .ends (by decide)
        have hsent1 : row1.send.iss.val < row1.send.max.val := by
          have hissEq : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
          have hmaxEq : row1.send.max = row.send.max := keptParts .sendMax (by decide)
          rw [hissEq, hmaxEq]; exact hsent
        have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
          have hrto_lo : 1000 ≤ row.rtt.rto.val := hpre.rto_lo
          have hpos : 0 < row1.rtt.rto.val := by rw [hrto_val]; omega
          by_cases hltF : s0.clock.val + row1.rtt.rto.val < seq.FAR.val
          · right; rw [hrt_val, Nat.min_eq_left (Nat.le_of_lt hltF)]; omega
          · left; apply UScalar.eq_of_val_eq; rw [hrt_val, Nat.min_eq_right (Nat.le_of_not_lt hltF)]
        have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
          have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
          rw [h1]
          split at hack_s
          · exact Or.inl hack_s.2
          · rename_i hna
            rw [hack_s.2]
            exact far_or_gt_of_not_due hna
        have htwFar : row1.timers.time_wait = seq.FAR :=
          (nb'.time_wait_only slot row1 currentSlot (by rw [hstSr]; exact conn.State.noConfusion)).1
        have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
          have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
          have hr2st : r2.state = .SynReceived := by
            have : row1.state = r2.state := by rw [hrow1_tail]
            rw [← this, hstSr]
          rw [h1]
          split at hpers_s
          · exact Or.inl hpers_s
          · rename_i hnp
            rw [hpers_s]
            apply far_or_gt_of_not_due
            intro hdueP
            exact hnp ⟨hdueP, Or.inr (Or.inr (Or.inr hr2st))⟩
        have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
          rw [hut_r1]
          exact idleKept_user_timeout_at houtstanding
            (fun hon => (hinv.idle_deadlines_exact.2.2.2 hon).2) hk
        have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
          synRecv_idle_not_due_after nb' currentSlot hstSr hnoIdle hut_eq
        have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
          synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
            hrtoGt hackGt htwFar hpersGt hidleGt
        have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
          intro hf
          have htf : row1.incarnation.tw_at_far = false :=
            (nb'.time_wait_only slot row1 currentSlot (by rw [hstSr]; exact conn.State.noConfusion)).2
          rw [htf] at hf; cases hf.2
        have hplus' : TcpTopInvPlus mem laws config key installed (l ++ evs) h :=
          ⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨records, reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩
        exact ⟨false, installed, row1, evs, records, hselectedTick, hframe, currentSlot,
          hplus', reads', ⟨rows', hrec'⟩, nb', due', atNow, onTime',
          .synRecv row1 hstSr hnowEq hsent1 hendsEq hnotWake hnotFar⟩
    · -- Branch 6: Calm tick (stays `.SynReceived`, logs `[]`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        change TcpLayerTopTimersTickCalm.TickCalm row s0.clock
        exact ⟨hnotTw, fun _ => ⟨hnoIdle.1, hnoIdle.2, hret⟩⟩
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
      have hle_b : row.now.val ≤ (if s0.clock > row.now then s0.clock else row.now).val := by
        split
        · rename_i hg; have : row.now.val < s0.clock.val := hg; omega
        · exact le_refl _
      have hclkB : (if s0.clock > row.now then s0.clock else row.now).val ≤ s0.clock.val := by
        split
        · exact le_refl _
        · exact hle_now
      obtain ⟨_, hstEq, hgenEq, hendsEq, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm _ _ _ _
          (TcpLayerTopTimersTickNow.slotInv_now_bump hinv hle_b hclkB) hft rfl hcalm hrun_bumped
      have hcurEq : cur = row1 := by
        have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
          rw [hstEq]; unfold TcpLayerTopTimersTickTake.backToListen; cases row.state <;> rfl
        have hafterEq := (hdirect hnoLis).2
        obtain ⟨_, hrowsB⟩ := laws.rows.2.1 s0.rows slot row back hmut row1
        obtain ⟨_, _, _, hreadC⟩ := currentSlot
        rw [hafterEq] at hreadC
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) slot = ok (some cur) at hreadC
        rw [hrowsB slot, ite_eq_left rfl] at hreadC
        exact (Option.some.inj (ok_inj hreadC)).symm
      subst cur
      have hstSr : row1.state = .SynReceived := hstEq.trans hsr
      have hclosedF : closed = false := by
        cases closed with
        | false => rfl
        | true => have := closedIff.mp rfl; rw [hstSr] at this; cases this
      subst hclosedF
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec; rw [hnowB] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      have hr1eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1eq
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS ⟨⟨hwake.1, hwake.2⟩, hnotTw⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI; subst hrI
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      obtain ⟨f1, _, _, _, _, _, _, _, _, f10, _, _, _, _, f15, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [f15]; exact hret
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hrec' : RecordsInv laws after cs :=
        recordsInv_of_tickFrame hRec frame hslot currentSlot (fun _ _ => rfl)
          (fun old => by
            rw [recordId_of_generation hgenEq]
            exact lastRecords_synRecv_calm_tick old hsr hle_now hk hack_s hrow1_tail)
      have hnowEq : row1.now = s0.clock := by
        rw [hrow1_tail]; change rowI.now = s0.clock; exact idleKept_now hk
      have hsent1 : row1.send.iss.val < row1.send.max.val := by
        have hsendEq : row1.send = row.send := by rw [hrow1_tail]; exact f10
        rw [hsendEq]; exact hsent
      have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
        have hrtEq : row1.timers.retransmit = row.timers.retransmit := by rw [hrow1_tail]; exact f15
        rw [hrtEq]; exact far_or_gt_of_not_due hret
      have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
        have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
        rw [h1]
        split at hack_s
        · exact Or.inl hack_s.2
        · rename_i hna; rw [hack_s.2]; exact far_or_gt_of_not_due hna
      have htwFar : row1.timers.time_wait = seq.FAR :=
        (nb'.time_wait_only slot row1 currentSlot (by rw [hstSr]; exact conn.State.noConfusion)).1
      have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
        have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
        have hrIst : rowI.state = .SynReceived := f1.trans hsr
        rw [h1]
        split at hpers_s
        · exact Or.inl hpers_s
        · rename_i hnp; rw [hpers_s]
          exact far_or_gt_of_not_due (fun hdp => hnp ⟨hdp, Or.inr (Or.inr (Or.inr hrIst))⟩)
      have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
        rw [hrow1_tail]; change rowI.user_timeout_at = row.user_timeout_at
        exact idleKept_user_timeout_at houtstanding
          (fun hon => (hinv.idle_deadlines_exact.2.2.2 hon).2) hk
      have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
        synRecv_idle_not_due_after nb' currentSlot hstSr hnoIdle hut_eq
      have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
        synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
          hrtoGt hackGt htwFar hpersGt hidleGt
      have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
        intro hf
        have htf : row1.incarnation.tw_at_far = false :=
          (nb'.time_wait_only slot row1 currentSlot (by rw [hstSr]; exact conn.State.noConfusion)).2
        rw [htf] at hf; cases hf.2
      have hplus' : TcpTopInvPlus mem laws config key after (l ++ []) h := by
        simpa only [List.append_nil] using
          (⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨cs, hR, ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩ :
            TcpTopInvPlus mem laws config key after l h)
      exact ⟨false, after, row1, [], cs, htick, frame, currentSlot, hplus',
        by simpa only [List.append_nil] using hR,
        ⟨by simpa only [List.append_nil] using rows', hrec'⟩,
        by simpa only [List.append_nil] using nb',
        by simpa only [List.append_nil] using due',
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun hr => by simpa only [List.append_nil] using hr,
        .synRecv row1 hstSr hnowEq hsent1 hendsEq hnotWake hnotFar⟩

private theorem keepAlivesUnanswered_of_syn_not_acked (a : Agreed) (p : List Event)
    (hacked : (sndState a p).synAcked = false) :
    keepAlivesUnanswered a p = 0 := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p e ih =>
    have before : (sndState a p).synAcked = false := by
      cases h : (sndState a p).synAcked
      · rfl
      · rw [SendStream.sndState_synAcked_append a p [e] h] at hacked
        contradiction
    unfold keepAlivesUnanswered at ih ⊢
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, ih before]
    cases e <;> simp [keepAliveForm, before]

/-- An unsent SYN-RECEIVED row has no outstanding send or unanswered keep-alive. -/
theorem synRecv_unsent_idle_far {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (nb : NotBeforeInv mem laws s cs l) (atRow : SlotSome mem s slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (state : row.state = .SynReceived) (empty : row.send.una = row.send.max) :
    row.user_timeout_at = seq.FAR ∧ row.timers.idle = seq.FAR := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have hp : phase inc.agreed inc.proto = .synReceived := by
    simpa only [rowPhase, state] using matched.phase_eq
  have peer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr inc.agreed inc.proto hp
  have hacked := synRecv_established_false matched state
  unfold established at hacked
  simp only [peer, Bool.true_and] at hacked
  have probes := (matched.alive_sync four).1
  rw [keepAlivesUnanswered_of_syn_not_acked _ _ hacked] at probes
  have hut : row.user_timeout_at = seq.FAR := by
    by_contra timeout
    rcases (nb.user_timeout_valid slot row atRow timeout).2.2 with sends | unanswered
    · rw [empty] at sends
      exact (Nat.lt_irrefl _) sends
    · omega
  obtain ⟨idle, _, off, on⟩ := nb.idle_deadlines_exact slot row atRow
  have hka : row.keep_alive_at.val = seq.FAR.val := by
    cases status : row.idle
    · rw [(off status).1]
    · rw [(on status).1]
      simp [keepAliveDeadline, state]
  refine ⟨hut, UScalar.eq_of_val_eq ?_⟩
  rw [idle, hka, hut, Nat.min_self]

private theorem synRecv_unsent_after_quiet_native_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s0 l h)
    (rows : RowsInv mem laws config key s0 cs l)
    (nb : NotBeforeInv mem laws s0 cs l) (due : DueInv mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row)
    (state : row.state = .SynReceived) (unsent : row.send.max = row.send.iss)
    (wakeDue : row.timers.wake.val ≤ s0.clock.val ∧ row.timers.wake.val < seq.FAR.val)
    (fields : ∀ {current : conn.Conn Bf Rn},
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock = ok current →
      current.state = .SynReceived ∧ current.now = s0.clock ∧
      current.send = row.send ∧ current.ends = row.ends ∧
      ¬ (current.timers.retransmit.val ≤ s0.clock.val ∧
        current.timers.retransmit.val < seq.FAR.val) ∧
      ¬ (current.timers.ack.val ≤ s0.clock.val ∧ current.timers.ack.val < seq.FAR.val) ∧
      ¬ (current.timers.persist.val ≤ s0.clock.val ∧ current.timers.persist.val < seq.FAR.val))
    (tick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after))
    (out : TickRowOut mem laws config key s0 l h slot row s0.clock closed after)
    (rows' : RowsInv mem laws config key after cs' (l ++ events))
    (nb' : NotBeforeInv mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s0.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = s0.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ s0.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due selected
  obtain ⟨row1, back, _, _, run, read, tick', direct⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock inv selected
      (Or.inl wakeDue)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (tick.symm.trans tick'))
  obtain ⟨state', now', send', ends', noRto, noAck, noPersist⟩ :=
    fields run
  have keepsRow : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
    rw [state, state']
    rfl
  obtain ⟨answer, installed⟩ := direct keepsRow
  have keptOpen : closed = false := by rw [answer, state']; rfl
  obtain ⟨_, _, _, _, frame, _, current, occupied, _, _⟩ := out
  have eq : current = row1 := by
    obtain ⟨_, observed⟩ := laws.rows.2.1 s0.rows slot row back read row1
    obtain ⟨_, _, _, readCurrent⟩ := occupied
    rw [installed] at readCurrent
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) slot =
      ok (some current) at readCurrent
    rw [observed slot, ite_eq_left rfl] at readCurrent
    exact (Option.some.inj (ok_inj readCurrent)).symm
  subst current
  have four : HasFourTuple row.state := by rw [state]; trivial
  have four' : HasFourTuple row1.state := by rw [state']; trivial
  have noFlight : row1.send.una = row1.send.max := by
    rw [send', unsent]
    exact (inv.syn_una_iss_sync four).1 (.inr state)
  obtain ⟨_, _, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows' occupied four'
  have idle := (synRecv_unsent_idle_far nb' occupied matched state' noFlight).2
  obtain ⟨tw, far⟩ :=
    nb'.time_wait_only slot row1 occupied (by rw [state']; exact conn.State.noConfusion)
  have quiet := synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 occupied)
    (far_or_gt_of_not_due noRto) (far_or_gt_of_not_due noAck) tw
    (far_or_gt_of_not_due noPersist) (Or.inl idle)
  exact ⟨keptOpen, frame.clock, row1, occupied, state', now', send', ends', quiet, far⟩

/-- A selected pacing release before any retry keeps an unsent SYN-RECEIVED
row at the same tuple and leaves the arrival tick quiet. -/
theorem synRecv_unsent_after_ecn_release {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s0 l h)
    (rows : RowsInv mem laws config key s0 cs l)
    (nb : NotBeforeInv mem laws s0 cs l) (due : DueInv mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row)
    (state : row.state = .SynReceived) (unsent : row.send.max = row.send.iss)
    (release : TickEcnRelease row s0.clock)
    (noRetry : row.retrans.first_handoff = .None ∨
      (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row s0.clock))
    (tick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after))
    (out : TickRowOut mem laws config key s0 l h slot row s0.clock closed after)
    (rows' : RowsInv mem laws config key after cs' (l ++ events))
    (nb' : NotBeforeInv mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s0.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = s0.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ s0.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  refine synRecv_unsent_after_quiet_native_tick rel rows nb due selected state unsent
    release.2.1 ?_ tick out rows' nb'
  intro current run
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due selected
  exact TcpLayerTopTimersTickEcnShape.synRecv_ecn_release_quiet_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    inv rfl release state noRetry run

/-- A deferred SYN-RECEIVED retry below R2 keeps the same unsent selected row
and leaves no second tick due at the arrival clock. -/
theorem synRecv_unsent_after_deferred_retry {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s0 l h)
    (rows : RowsInv mem laws config key s0 cs l)
    (nb : NotBeforeInv mem laws s0 cs l) (due : DueInv mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row)
    (state : row.state = .SynReceived) (unsent : row.send.max = row.send.iss)
    (retry : TickDeferredDue row s0.clock ∨
      (TickHeldDeferred row s0.clock ∧ DeferredDeadlineDue row s0.clock))
    (notR2 : ¬ RtoR2Hit row s0.clock)
    (tick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after))
    (out : TickRowOut mem laws config key s0 l h slot row s0.clock closed after)
    (rows' : RowsInv mem laws config key after cs' (l ++ events))
    (nb' : NotBeforeInv mem laws after cs' (l ++ events)) :
    closed = false ∧ after.clock = s0.clock ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = s0.clock ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ s0.clock.val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false := by
  have wakeDue := retry.elim (fun unheld => unheld.2.1) (fun held => held.1.1.2.1)
  refine synRecv_unsent_after_quiet_native_tick rel rows nb due selected state unsent
    wakeDue ?_ tick out rows' nb'
  intro current run
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows nb due selected
  exact TcpLayerTopTimersTickDeferredReceipt.synRecv_deferred_retry_waiting_fields
    inv rfl state retry notR2 run

private theorem synRecv_unsent_deferred_retry_guard {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rows : RowsInv mem laws config key s cs l)
    (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) (maxIss : row.send.max = row.send.iss)
    (wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (expiry :
      (row.ecn.timer_hold = false ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∨
      (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        DeferredDeadlineDue row eff ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val))
    (noTimeout : ¬ (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val)) :
    TickDeferredDue row eff ∨ (TickHeldDeferred row eff ∧ DeferredDeadlineDue row eff) := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have empty : row.send.una = row.send.max :=
    ((rows.syn_una_iss_sync slot row selected four).1 (Or.inr state)).trans maxIss.symm
  have noFlight : ¬ row.send.una.val < row.send.max.val := by
    rw [empty]
    exact Nat.lt_irrefl _
  have noTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row eff := by
    intro tw
    exact conn.State.noConfusion (state.symm.trans tw.1)
  have noClose : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
    ⟨noTimeout, fun timeout => noFlight timeout.2.2.2.2.2.1⟩
  rcases expiry with ⟨unheld, reached⟩ | ⟨held, marker, actualDue, reached⟩
  · exact .inl ⟨noTw, ⟨wake.1, wake.2⟩, noClose, reached, noFlight, unheld⟩
  · have release : TickEcnRelease row eff :=
      ⟨noTw, ⟨wake.1, wake.2⟩, noTimeout, reached, noFlight, held⟩
    exact .inr ⟨⟨release, marker⟩, actualDue⟩

/-- The selected deferred retry receipts cover both expiry branches of an unsent
SYN-RECEIVED tick and retain the resulting records for the arrival. -/
theorem synRecv_unsent_deferred_retry_tick_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64} {closed : Bool}
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (nb : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (clock : s.clock = eff) (selected : SlotSome mem s slot row)
    (state : row.state = .SynReceived) (maxIss : row.send.max = row.send.iss)
    (wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (tick : Tcp.tick_row_for_take mem s slot eff = ok (closed, after))
    (expiry :
      (row.ecn.timer_hold = false ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∨
      (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        DeferredDeadlineDue row eff ∧
        row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val))
    (noTimeout : ¬ (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val)) :
    TickRowOut mem laws config key s l h slot row eff closed after ∧
      ∃ es cs',
        TcpTopInvPlus mem laws config key after (l ++ es) h ∧
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key after cs' (l ++ es) ∧
        NotBeforeInv mem laws after cs' (l ++ es) ∧ DueInv mem laws after cs' (l ++ es) ∧
        (tcpHostForm config.receive_bytes key).At eff.val es ∧
        OnTime (tcpHostForm config.receive_bytes key) l es eff.val eff.val := by
  subst eff
  have receipt : TickRowOut mem laws config key s l h slot row s.clock closed after ∧
      TcpLayerTopRowsInvPlusPrepare.TickRowRecordsPlus laws config key after cs l h
        (slotRecordId slot row) s.clock := by
    rcases synRecv_unsent_deferred_retry_guard rows.1 selected state maxIss wake expiry noTimeout with
      unheld | held
    · exact deferred.unheld s after cs l h slot row closed rel reads rows nb due selected unheld tick
    · exact deferred.heldExpiry s after cs l h slot row closed rel reads rows nb due selected held tick
  obtain ⟨out, es, kept, atTime, _, cs', reads', rows', nb', due', _, onTime⟩ := receipt
  exact ⟨out, es, cs',
    ⟨kept.kept, kept.clock_inv, kept.host_queue, ⟨cs', reads', rows', nb', due'⟩,
      kept.no_wire_close, kept.open_first⟩, reads', rows', nb', due', atTime, onTime⟩

/-- An unsent SYN-RECEIVED tick carries the selected records through
pacing release or a calm tick. The deferred retry provider handles a due
retransmission, including expiry of a held handoff. -/
theorem synRecv_unsent_due_tick_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hmaxIss : row.send.max = row.send.iss)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after))
    (hheldEce : row.ecn.timer_hold = true → row.retrans.first_handoff = .Deferred →
      (row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) →
      ¬ DeferredDeadlineDue row eff →
      ∀ inc, (cs (slotRecordId slot row)).getLast? = some inc →
        TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (hdefDue :
      ((row.ecn.timer_hold = false ∧
          row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∨
        (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
          DeferredDeadlineDue row eff ∧
          row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val)) →
      ¬ (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) →
      TickRowOut mem laws config key s0 l h slot row eff closed after ∧
        ∃ events cs',
          TcpTopInvPlus mem laws config key after (l ++ events) h ∧
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ events)) cs' ∧
          RowsInvPlus mem laws config key after cs' (l ++ events) ∧
          NotBeforeInv mem laws after cs' (l ++ events) ∧
          DueInv mem laws after cs' (l ++ events) ∧
          (tcpHostForm config.receive_bytes key).At eff.val events ∧
          OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val) :
    TickRowOut mem laws config key s0 l h slot row eff closed after ∧
      ∃ events cs',
        TcpTopInvPlus mem laws config key after (l ++ events) h ∧
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ events)) cs' ∧
        RowsInvPlus mem laws config key after cs' (l ++ events) ∧
        NotBeforeInv mem laws after cs' (l ++ events) ∧
        DueInv mem laws after cs' (l ++ events) ∧
        (tcpHostForm config.receive_bytes key).At eff.val events ∧
        OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
        (¬ (row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) →
          closed = false ∧ events = [] ∧ after.clock = eff ∧
          ∃ current, SlotSome mem after slot current ∧
            current.state = .SynReceived ∧ current.now = eff ∧
            current.send = row.send ∧ current.ends = row.ends ∧
            ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR) ∧
            current.incarnation.tw_at_far = false) ∧
        (TickHeldDeferred row eff ∧ ¬ DeferredDeadlineDue row eff → events = []) := by
  subst hclk
  have hRows := hRowsPlus.1
  have hRec := hRowsPlus.2
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have hunaMax : row.send.una = row.send.max := hunaEq.trans hmaxIss.symm
  have hnotOut : ¬ row.send.una.val < row.send.max.val := by rw [hunaMax]; exact Nat.lt_irrefl _
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hsr] at this; cases this
  obtain ⟨row1, back, closed0, after0, hrun0, hmut, htick0, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htick0))
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  have hnoUtFar : ¬ TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock :=
    fun hf => hnotOut hf.2.2.2.2.2.1
  obtain ⟨_, _, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  have idleFar := (synRecv_unsent_idle_far hNB hslot matched hsr hunaMax).1
  have hut : ¬ (row.user_timeout_at.val ≤ s0.clock.val ∧
      row.user_timeout_at.val < seq.FAR.val) := by
    rw [idleFar]
    exact fun due => (Nat.lt_irrefl _) due.2
  have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock := ⟨hut, hnoUtFar⟩
  by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
      row.timers.retransmit.val < seq.FAR.val
  · cases hhold : row.ecn.timer_hold with
    | false =>
      obtain ⟨out, events, records, hp, hr, hs, hn, hd, ha, ho⟩ :=
        hdefDue (Or.inl ⟨hhold, hret⟩) hut
      exact ⟨out, events, records, hp, hr, hs, hn, hd, ha, ho, fun no => (no hret).elim,
        fun branch => by
          have held := branch.1.1.2.2.2.2.2
          rw [hhold] at held
          cases held⟩
    | true =>
      have hecnBr : TickEcnRelease row s0.clock :=
        ⟨hnotTw, ⟨hwake.1, hwake.2⟩, hut, hret, hnotOut, hhold⟩
      cases hhf : row.retrans.first_handoff with
      | None =>
        -- 2. `TickEcnRelease` with `first_handoff = .None` (100% closed via `RowsInvPlus`).
        have hnoRto :=
          TcpLayerTopTimersTickRecordInputs.ecnRelease_no_rto_of_rowsInvPlus
            hRowsPlus hslot hecnBr hhf
        obtain ⟨out, events, kept, atNow, _, onTime', frame, cs', reads', rows', nb', due',
          off, gen, slot1, pre, inc, lastOld, cases⟩ :=
          TcpLayerTopTimersTickEcnRel.tick_row_out_ecn_release_with_last
            hRel hR hRows hNB hDue rfl hslot hmut hecnBr hhf hnoRto hrun_bumped htick
        have hlastInc : (cs (slotRecordId slot row)).getLast? = some inc := by
          rw [lastOld]; simp
        obtain ⟨_, _, _, hmInc⟩ :=
          TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last hRows hslot hft hlastInc
        obtain ⟨hnewRec, hreopKept⟩ := rowRecords_synRecv_ecn_release hinv hmInc
          ((hRec slot row hslot).last inc hlastInc) hsr hmaxIss hecnBr hhf hrun0
        have hrec' : RecordsInv laws after cs' := by
          refine recordsInv_of_tickFrame hRec frame hslot slot1 off ?_
          intro old
          rw [recordId_of_generation gen]
          rw [lastOld] at old
          rcases cases with ⟨htw, _⟩ | ⟨_, lastNew⟩
          · exact absurd htw (by rw [hsr]; exact conn.State.noConfusion)
          · rw [lastNew]
            exact old.of_snoc hreopKept (fun _ => hnewRec)
        have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
          ⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩
        exact ⟨out, events, cs', hplus', reads', ⟨rows', hrec'⟩, nb', due', atNow, onTime', fun no => (no hret).elim,
          fun branch => by
            have pending := branch.1.2
            rw [hhf] at pending
            cases pending⟩
      | Deferred =>
        by_cases hdd : DeferredDeadlineDue row s0.clock
        · obtain ⟨out, events, records, hp, hr, hs, hn, hd, ha, ho⟩ :=
            hdefDue (Or.inr ⟨hhold, hhf, hdd, hret⟩) hut
          exact ⟨out, events, records, hp, hr, hs, hn, hd, ha, ho, fun no => (no hret).elim,
            fun branch => (branch.2 hdd).elim⟩
        · -- 3. `heldFuture` (`TickHeldDeferred ∧ ¬ DeferredDeadlineDue`).
          have hheld : TickHeldDeferred row s0.clock := ⟨hecnBr, hhf⟩
          have hresSlot : ∀ inc, (cs (slotRecordId slot row)).getLast? = some inc →
              TcpLayerTopTimersTickHeldFuture.HeldFutureResidual row inc s0.clock :=
            fun inc hlast =>
              TcpLayerTopTimersTickHeldFuture.heldFutureResidual_of_rowReads
                (hRowsPlus.reads hslot hlast)
                (fun _ future => hheldEce hhold hhf hret future inc hlast)
          obtain ⟨out, kept, _, rows', nb', due', recStep, _, _, _⟩ :=
            TcpLayerTopTimersTickHeldFuture.tick_row_out_held_future_with_last
              hRel hR hRows hNB hDue rfl hslot hmut hheld hdd hresSlot hrun_bumped htick
          have hrec' : RecordsInv laws after cs := recStep hRec
          have hplus' : TcpTopInvPlus mem laws config key after (l ++ []) h := by
            simpa only [List.append_nil] using
              (⟨kept.kept, kept.clock_inv, kept.host_queue,
                ⟨cs, hR, ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩ :
                TcpTopInvPlus mem laws config key after l h)
          exact ⟨out, [], cs, hplus',
            by simpa only [List.append_nil] using hR,
            ⟨by simpa only [List.append_nil] using rows', hrec'⟩,
            by simpa only [List.append_nil] using nb',
            by simpa only [List.append_nil] using due',
            fun _ h0 => absurd h0 List.not_mem_nil,
            fun hr => by simpa only [List.append_nil] using hr,
            fun no => (no hret).elim, fun _ => rfl⟩
  · -- 4. Calm tick (`events = []`).
    have hcalm : TcpLayerTopTimersTickCalm.TickCalm
        { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
      change TcpLayerTopTimersTickCalm.TickCalm row s0.clock
      exact ⟨hnotTw, fun _ => ⟨hnoIdle.1, hnoIdle.2, hret⟩⟩
    obtain ⟨out, kept, rows', nb', due'⟩ :=
      TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
        hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
    have hle_b : row.now.val ≤ (if s0.clock > row.now then s0.clock else row.now).val := by
      split
      · rename_i hg; have : row.now.val < s0.clock.val := hg; omega
      · exact le_refl _
    have hclkB : (if s0.clock > row.now then s0.clock else row.now).val ≤ s0.clock.val := by
      split
      · exact le_refl _
      · exact hle_now
    obtain ⟨_, hstEq, hgenEq, hendsEq, _, _, _, _, _, _⟩ :=
      TcpLayerTopTimersTickCalm.slotInv_tick_calm _ _ _ _
        (TcpLayerTopTimersTickNow.slotInv_now_bump hinv hle_b hclkB) hft rfl hcalm hrun_bumped
    have hcurEq : cur = row1 := by
      have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
        rw [hstEq]; unfold TcpLayerTopTimersTickTake.backToListen; cases row.state <;> rfl
      have hafterEq := (hdirect hnoLis).2
      obtain ⟨_, hrowsB⟩ := laws.rows.2.1 s0.rows slot row back hmut row1
      obtain ⟨_, _, _, hreadC⟩ := currentSlot
      rw [hafterEq] at hreadC
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) slot = ok (some cur) at hreadC
      rw [hrowsB slot, ite_eq_left rfl] at hreadC
      exact (Option.some.inj (ok_inj hreadC)).symm
    subst cur
    have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
      split
      · rfl
      · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
    have hspec := TcpLayerTopTimersTickRto.output_tick_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
      hpre.rto_lo hpre.rto_hi hpre.idle_exact
    dsimp only at hspec; rw [hnowB] at hspec
    obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
    have hr1eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
    subst hr1eq
    obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS ⟨⟨hwake.1, hwake.2⟩, hnotTw⟩
    obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      s0.clock hpre.iss hpre.idle_exact hnoIdle
    have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
    have hclI : clI = false := (Prod.mk.inj hpairI).1
    have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
    subst hclI; subst hrI
    obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI s0.clock hpre.iss hpre.idle_exact hI'
    obtain ⟨f1, _, _, _, _, _, _, _, _, f10, _, _, _, _, f15, _, _, _, _, _, _⟩ :=
      TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
    obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1_tail⟩ := hcf rfl
    have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
        rowI.timers.retransmit.val < seq.FAR.val) := by rw [f15]; exact hret
    have hrow2Eq : row2 = rowI := by
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
    subst row2
    have hrec' : RecordsInv laws after cs :=
      recordsInv_of_tickFrame hRec frame hslot currentSlot (fun _ _ => rfl)
        (fun old => by
          rw [recordId_of_generation hgenEq]
          exact lastRecords_synRecv_calm_tick old hsr hle_now hk hack_s hrow1_tail)
    have state' : row1.state = .SynReceived := hstEq.trans hsr
    have closedFalse : closed = false := by
      cases closed with
      | false => rfl
      | true =>
        have impossible := closedIff.mp rfl
        rw [state'] at impossible
        cases impossible
    have now' : row1.now = s0.clock := by
      rw [hrow1_tail]
      change rowI.now = s0.clock
      exact idleKept_now hk
    have send' : row1.send = row.send := by rw [hrow1_tail]; exact f10
    have noRto : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
      have same : row1.timers.retransmit = row.timers.retransmit := by
        rw [hrow1_tail]
        exact f15
      rw [same]
      exact far_or_gt_of_not_due hret
    have noAck : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
      have tail : row1.timers.ack = at' := by rw [hrow1_tail]
      rw [tail]
      split at hack_s
      · exact Or.inl hack_s.2
      · rename_i no
        rw [hack_s.2]
        exact far_or_gt_of_not_due no
    have noPersist : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
      have tail : row1.timers.persist = pt' := by rw [hrow1_tail]
      have idleState : rowI.state = .SynReceived := f1.trans hsr
      rw [tail]
      split at hpers_s
      · exact Or.inl hpers_s
      · rename_i no
        rw [hpers_s]
        exact far_or_gt_of_not_due (fun due => no ⟨due, Or.inr (Or.inr (Or.inr idleState))⟩)
    have four' : HasFourTuple row1.state := by rw [state']; trivial
    obtain ⟨_, _, matched', _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows' currentSlot four'
    have userNoFlight : row1.send.una = row1.send.max := by rw [send', hunaMax]
    have idle' := (synRecv_unsent_idle_far nb' currentSlot matched' state' userNoFlight).2
    obtain ⟨tw', far'⟩ :=
      nb'.time_wait_only slot row1 currentSlot (by rw [state']; exact conn.State.noConfusion)
    have quiet := synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
      noRto noAck tw' noPersist (Or.inl idle')
    have hplus' : TcpTopInvPlus mem laws config key after (l ++ []) h := by
      simpa only [List.append_nil] using
        (⟨kept.kept, kept.clock_inv, kept.host_queue,
          ⟨cs, hR, ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.open_first⟩ :
          TcpTopInvPlus mem laws config key after l h)
    exact ⟨out, [], cs, hplus',
      by simpa only [List.append_nil] using hR,
      ⟨by simpa only [List.append_nil] using rows', hrec'⟩,
      by simpa only [List.append_nil] using nb',
      by simpa only [List.append_nil] using due',
      fun _ h0 => absurd h0 List.not_mem_nil,
      fun hr => by simpa only [List.append_nil] using hr,
      fun _ => ⟨closedFalse, rfl, frame.clock, row1, currentSlot, state',
        now', send', hendsEq, quiet, far'⟩, fun _ => rfl⟩

/-! ## Section 6: Specialized `TickRecordInputs` producers for sent `SYN-RECEIVED` rows -/

/-- Minimal `TickRecordInputs` residual on a sent `SYN-RECEIVED` row (`send.iss < send.max`):
because `SND.UNA = ISS` holds via `syn_una_iss_sync`, `rtoZwp row = false` and
`HasFourTuple row.state ∧ row.send.una < row.send.max` hold automatically,
discharging `zwp_probe_since_ne_far`, `deferred_probe_none`, `r2_guarded`,
and the forward `deferred_syn_sync` direction without extra assumptions. -/
structure SynRecvTickResidual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (_laws : TcpStorageLaws mem)
    (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn) (clk : U64) : Prop where
  resent_range : TickRtoBackoff row clk → ∀ init inc, cs (slotRecordId slot row) = init ++ [inc] →
    TimerResentRange row inc
  una_since_ne_far : TickRtoBackoff row clk → row.retrans.una_since ≠ seq.FAR
  deferred_syn_prefix : TickRtoBackoff row clk → ∀ init inc,
    cs (slotRecordId slot row) = init ++ [inc] →
    ∀ pre, pre <+: entries inc.log →
      earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true

/-- Construct `TickRecordInputsCs` on any sent `SYN-RECEIVED` slot from `RowsInvPlus`
and `SynRecvTickResidual`. -/
theorem synRecvTickInputs_of_synRecv_residual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (residual : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived → row.send.iss.val < row.send.max.val →
      SynRecvTickResidual laws cs slot row (effNow s now)) :
    ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived → row.send.iss.val < row.send.max.val →
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now) := by
  intro cs slot row hR hRowsPlus hslot hsr hsent
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hunaEq : row.send.una = row.send.iss :=
    (hRowsPlus.1.syn_una_iss_sync slot row hslot hft).1 (Or.inr hsr)
  have hzwpF : rtoZwp row = false := by simp [rtoZwp, rtoSyn, hunaEq]
  have res := residual cs slot row hR hRowsPlus hslot hsr hsent
  exact TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
    rel hR hRowsPlus hslot
    { resent_range := res.resent_range
      non_zwp_una_since_ne_far := fun hbr _ => res.una_since_ne_far hbr
      deferred_probe_sync := fun _ _ _ _ hz => by rw [hzwpF] at hz; cases hz
      deferred_syn_sync := fun hbr init inc hcs =>
        ⟨fun _ => hunaEq, fun _ => res.deferred_syn_prefix hbr init inc hcs⟩ }

/-- Construct `TickRecordInputsCs` on a `SYN-RECEIVED` slot from
`TcpLayerTopTimersTickRecordInputs.TickRecordCoreResidual` (matching
`TcpLayerTopHandshakeSynSentDuePlus.synSentTickInputs_of_residual`). -/
theorem synRecvTickInputs_of_residual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (residual : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived →
      TcpLayerTopTimersTickRecordInputs.TickRecordCoreResidual laws cs slot row (effNow s now)) :
    ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived → row.send.iss.val < row.send.max.val →
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now) :=
  fun cs slot row hR hRowsPlus hslot hsr _ =>
    TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
      rel hR hRowsPlus hslot (residual cs slot row hR hRowsPlus hslot hsr)

/-! ## Section 7: `SynRecvProcArmTakenPlus`, `SynRecvDuePlusInputs`, `arrive_synRecv_due_sent_plus`, `synRecv_due_arrive_plus`, `synRecv_unsent_route_plus`, and `connected_synRecv_plus` -/

/-- Carried (`TcpTopInvPlus` / `RowsInvPlus`) counterpart of `SynRecvProcArmTaken`
for the `Outcome.process` arm on a post-tick quiet `SYN-RECEIVED` row. -/
def SynRecvProcArmTakenPlus : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopInvPlus mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l →
    DueInv mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    segIn.facts.ce = ce →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false) →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c') →
    (ce' = true → ce = true) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c') →
    (rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs) →
    (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    (∀ ceHon q samp,
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp)) →
    (∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = sg.window.val * 2 ^ row.agreed.send_shift.val ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      (step ≠ .Go → reply = TcpLayerTopDataGeneralOpenBranch.stepReply step ∧
        c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None)) →
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))

/-- `TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn` is impossible: RFC 5961 SYN check
(`TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process`) forbids `.process`
for any non-RST segment with `SYN = true` in `.SynReceived`. -/
theorem synRecvGoStepSyn_discharge : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoStepSyn := by
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    _ _ _ _ _ _ _ hsr _ hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hflags hact _ _ hsyn
  have h4t : HasFourTuple row.state := by simp [HasFourTuple, hsr]
  have hph : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]
    simp [rowPhase, hsr]
  have htw : timeWait inc.agreed inc.proto = false := by
    rw [(hm.state_sync h4t).1]
    simp [hsr]
  exact False.elim
    ((TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_ne_process
      (tcpLocalConfigOf config.receive_bytes key) rfl inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival .process false [] none)
      hph htw (hact false [] none) hsyn hflags.1) rfl)

/-- `TcpLayerTopHandshakeSynRecvDue.SynRecvProcArmTaken` from `SynRecvGoStep`
(same proof as `TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go`, returning
`TakenArriveObl` directly). -/
theorem synRecvProcArmTaken_of_go
    (go : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep) :
    TcpLayerTopHandshakeSynRecvDue.SynRecvProcArmTaken := by
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr
    wr hrw hnot env hnc hopen hce' hgen hverd hflags hact hstep
  obtain ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hg⟩ := hstep
  by_cases hgoS : step = .Go
  · obtain rfl := hg hgoS
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go F hRel hR hRows hNB hDue hslot hsr hcs_nm
      hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hgen hverd
      hflags hact ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩ rfl
    have hft : HasFourTuple row.state := by rw [hsr]; trivial
    have harr := htake_arr _ _
      (TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen hout.not_listen)
    obtain ⟨_, hb, _, _, _, _⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F
        hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .process ceHon q samp
    obtain ⟨hR1, hAt, hOT⟩ :=
      TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (b := .Upward (.Transport proto dg))
        hRel hR hRows hNB hDue hslot hft hcs_nm hm hb hout
        (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
        F.owed F.owed_start F.owed_len F.key_eq F.turn
        (by
          show (c'.reports.pending || s2.reports_owed) =
            (s.reports_owed || row.reports.pending || c'.reports.pending)
          rw [F.reports_owed]
          cases hp : row.reports.pending with
          | false => cases c'.reports.pending <;> cases s.reports_owed <;> rfl
          | true =>
            cases hro : s.reports_owed with
            | true => cases c'.reports.pending <;> rfl
            | false =>
              have := hRel.host_queue.reports_owed_sound hro at_ row hslot
              rw [hp] at this; cases this)
        F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    exact ⟨_, _, harr, hR1, hAt, hOT⟩
  · have hn : row.now.val ≤ eff.val := by
      rw [F.eff_eq]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    exact absurd (TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go (mem := mem)
      { row with now := eff } hsr timedSlot sg sack sack_len w mw wl1 ack cm h2 h3 h9 h10) hgoS

/-- Lift `SynRecvProcArmTaken` into `SynRecvProcArmTakenPlus`. -/
theorem synRecvProcArmTakenPlus_of_taken (arm : SynRecvProcArmTaken) : SynRecvProcArmTakenPlus :=
  fun F H hR hRowsPlus => arm F H.toRel hR hRowsPlus.1

/-- Lift `SynRecvGoStep` into `SynRecvProcArmTakenPlus`. -/
theorem synRecvProcArmTakenPlus_of_go
    (go : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep) :
    SynRecvProcArmTakenPlus :=
  synRecvProcArmTakenPlus_of_taken (synRecvProcArmTaken_of_go go)

/-- Carried (`TcpTopInvPlus` / `RowsInvPlus`) counterpart of `synRecv_of_outcome_taken`,
discharging `hchallenge` unconditionally from `RowsInvPlus` and passing `TcpTopInvPlus`
and `RowsInvPlus` into `hprocTaken`. -/
theorem synRecv_of_outcome_taken_plus {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hseg_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hsegrel : SegRel sg seg)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c'))
    (hce' : ce' = true → ce = true)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c'))
    (hO : TcpLayerTopHandshakeSynRecvClassifyEnv.Outcome mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg sack sack_len reply)
    (hprocTaken : SynRecvProcArmTakenPlus) :
    TakenArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  have hRows := hRowsPlus.1
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have hchallenge := synRecv_challenge_of_rowsInvPlus hRowsPlus hslot hsr hlast hm
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnetI : network inc.pair = some (netSwap (netOf net)) := by
    rw [TcpLayerTopHandshakeSynRecvArmOtherRx.pair_of_front F hft hm]; exact hnet_pair _ _
  have hrecvAll : ∀ {x : Rx},
      RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x →
      ∀ net', network inc.pair = some net' →
        RecvOk net' (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro x hx net' hn'; rw [hnetI] at hn'; obtain rfl := Option.some.inj hn'; exact hx
  have hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood := by
    intro hs; rw [hret] at hs; cases hs
  have hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro hfull; cases wr with | false => exact hrw hfull | true => exact absurd ⟨hfull, rfl⟩ hnot
  cases hO with
  | nonProc act ceHon throttled hnone hact hrecv hrow hece hreply hwithheld hcross =>
    subst hnone
    have checkedThrottle := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } segIn.bytes (arrOf srcA dstA segIn seg).arrival act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hchallenge.1 hchallenge.2.1 hchallenge.2.2 (fun hs => (hwithheld hs).2.2)
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    have hle : row.now.val ≤ eff.val := by
      have := hRel.clock_inv.row_now_le at_ row hslot; rw [F.eff_eq]; omega
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        c' = TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm :=
      ⟨_, _, _, _, _, hrow.eq⟩
    have htk := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
      (by show row.state ≠ .Listen; rw [hsr]; exact conn.State.noConfusion)
    have harr := htake_arr _ _ htk
    obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg)
        F hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair act ceHon rs.queued none
    have hon_of : row.agreed.stamps = conn.Stamps.On → rxTsOn { row with now := eff } = true := by
      intro hst; show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    obtain ⟨hR1, hAt1, hOT1⟩ := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel
      (x := openRxWithThrottle { row with now := eff } eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act ceHon rs.queued none throttled)
      (m := segIn.ip)
      (s' := { ({ s2 with rows := back2 (some (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm)) } :
        Tcp M Bf Rn Rw Ow) with
          reports_owed := (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm).reports.pending || s2.reports_owed })
      hRel hR hRows hNB hDue hslot hft (by rw [hsr]; exact conn.State.noConfusion)
      (by rw [env.phase]; intro h0; cases h0) hcs_nm hm hact.symm hcross
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hxt hb hfits hretR hdisp checkedThrottle
      (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecv)
      (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
      F.owed F.owed_start F.owed_len F.key_eq F.turn
      (by
        show (row.reports.pending || s2.reports_owed) = s.reports_owed
        rw [F.reports_owed]
        cases hp : row.reports.pending with
        | false => rfl
        | true =>
          cases hro : s.reports_owed with
          | true => rfl
          | false =>
            have := hRel.host_queue.reports_owed_sound hro at_ row hslot
            rw [hp] at this; cases this)
      F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl hrow.challenge_le (by show eff.val ≤ s2.clock.val; rw [F.clock2])
      hle hrow.deferred hrow.cold hrow.owes_mono hrow.ack_mono
      (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2)
      (by
        intro hst tc htc
        have hT := tsState_snoc_open_stay inc.agreed inc.proto { row with now := eff }
          (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm) _
          (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
          env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _) (hon_of hst) tc htc
        have hts := hm.ts_sync hft hst
        obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 (by rw [hsr]; exact conn.State.noConfusion))
        have h6 := hts.2.2.2.2.2.2 tc0 htc0
        exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩)
      (by
        show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
        rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
        simp only [openRxWithThrottle, openRx]
        have hece' : ece = (row.ecn.ece_owed || ceHon) := hece
        have hbeq : (act == .process) = false := by simpa using hne
        cases ceHon with
        | true => simp [hece']
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
          rw [hece', Bool.or_false]
          exact (hm.ecn_sync hft).2.2.2.1)
    exact ⟨_, _, harr, hR1, hAt1, hOT1⟩
  | reset hnone hrecv _ _ _ _ hrow =>
    subst hnone
    obtain ⟨_, hcold, m, rs', hc', hm0, _, _⟩ := hrow
    subst hc'
    have hne_cl : row.state ≠ .Closed := by rw [hsr]; exact conn.State.noConfusion
    have hlive : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
    have hwf := hRows.slot_wf at_ row hslot
    have htk := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
      (by show conn.State.Closed ≠ .Listen; exact conn.State.noConfusion)
    have harr := htake_arr _ _ htk
    obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg)
        F hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .reset false rs.queued none
    obtain ⟨hR1, hAt1, hOT1⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_rel
      (x := openRx { row with now := eff } eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .reset false rs.queued none)
      (m := segIn.ip)
      (row' := TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow { row with now := eff } m rs')
      (s' := { ({ s2 with rows := back2 (some (TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow { row with now := eff } m rs')) } :
        Tcp M Bf Rn Rw Ow) with
          reports_owed := (TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow { row with now := eff } m rs').reports.pending || s2.reports_owed })
      hRel hR hRows hNB hDue hslot hft (by rw [hsr]; exact conn.State.noConfusion)
      (by rw [env.phase]; intro h0; cases h0) hcs_nm hm rfl
      hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, openRx])
      (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecv)
      (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
      F.owed F.owed_start F.owed_len F.key_eq F.turn rfl
      F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
      rfl rfl (by show (match row.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) = false; rw [hlive])
      rfl (fun h0 => hRel.host_queue.advice_owed_sound h0 at_ row hslot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      env.challenge_le rfl (Or.inr ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.1)
      (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.2.1)
      rfl rfl rfl rfl rfl rfl hm0 hcold
      (by show eff.val ≤ s2.clock.val; rw [F.clock2])
    exact ⟨_, _, harr, hR1, hAt1, hOT1⟩
  | toListenPassive hnone hrecv hpassive hnotw hrow =>
    subst hnone
    let x : Rx := openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .toListen false rs.queued none
    exact TcpLayerTopHandshakeSynRecvArmListen.arm_toListen_passive_taken
      (x := x) F hRel hR hRows hNB hDue hslot hsr
      (((hRowsPlus.2 at_ row hslot).last inc hlast).2.1.synrecv_max hsr)
      hpassive hnotw hcs_nm hm
      hbelow_eq hloc_eq hretRoute htake_arr hwr hopen rfl rfl rfl rfl
      (by simp [ChallengeArrivalOk, x, openRx]) (hrecvAll hrecv) hrow
  | toListenRestore hnone hrecv hreopen hrow =>
    subst hnone
    let x : Rx := openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .toListen false rs.queued none
    obtain ⟨hb, hfits, hretR, hdisp, hxt⟩ := TcpLayerTopHandshakeSynRecvArmListenBase.arm_inputs
      (x := x) F hR hRows hft hm hbelow_eq hloc_eq hretRoute rfl rfl rfl
    have hneClosed : row.state ≠ .Closed := by rw [hsr]; exact conn.State.noConfusion
    have active : ActiveRowInc mem laws s cs l at_ row inc :=
      ⟨hslot, hneClosed, by rw [hcs_nm]; simp, hm⟩
    obtain ⟨_, _, sv, _, _, present, _, saved⟩ :=
      TcpLayerTopHandshakeSynRecvEndNextResumed.savedTw_of_rowsInv hRows active hreopen
    have restoreWf : TcpLayerTopTimersTickSlot.SavedRestoreWf sv row.now.val := by
      have body := saved
      unfold TcpLayerTopHandshakeSynRecvEndNextResumed.SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
      dsimp only at body
      repeat (first | exact body | replace body := body.2)
    have noProbe : sv.keep_alive_owed = .No := restoreWf.probe_clear
    let timed := { row with now := eff }
    obtain ⟨mask, restore, hmask, refresh⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst timed sv present
    rw [restore] at hrow; obtain rfl := ok_inj hrow
    have hcold : ColdMaskSound (TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow timed sv mask) :=
      (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ refresh).2
    obtain ⟨presentStamp, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
    have hspec := (F.take_spec hsr false presentStamp ecr hmarks hwr).2 (fun h0 => by cases h0.2)
    let tos := (TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow timed sv mask).tos &&& 252#u8
    have hrm : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow timed sv mask) tos row.settings.hop_limit :=
      ⟨(fun h0 => by rcases h0 with h0 | h0 <;> cases h0),
        fun _ => ⟨TcpLayerTopHandshakeSynRecvArmRstItem.tx_tos_rst_spec _ _ _ _ _, rfl⟩⟩
    have htk := (hspec .None _ tos _ _ hopen hrm
      ⟨(fun h0 => by have h1 := h0.2; cases h1), fun _ => rfl⟩).1 rfl
    have hn : row.now.val ≤ eff.val :=
      Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [F.eff_eq]; exact Nat.le_max_right _ _)
    have hclk2 : s2.clock.val = max now.val s.clock.val := by rw [F.clock2]; exact F.eff_eq
    have hrep : (row.reports.pending || s2.reports_owed) = s.reports_owed :=
      TcpLayerTopHandshakeSynRecvArmListenBase.reports_back hRel.host_queue hslot _ F.reports_owed
    have htimes : ∀ pre prev, cs (slotRecordId at_ row) = pre ++ [prev, inc] →
        ∀ ev ∈ prev.proto, ev.time ≤ eff.val := by
      intro pre prev hcs ev hev
      have hprev : prev ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
      have hent := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR
        hRel.clock_inv.host_time_le hm.in_names prev hprev
      have hle := TcpLayerTopHandshakeSynRecvArmListenTimes.proj_time_le hent ev hev
      rw [F.eff_eq]; exact Nat.le_trans hle (Nat.le_max_right _ _)
    refine ⟨_, [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip],
      htake_arr _ _ htk, ?_⟩
    exact TcpLayerTopHandshakeSynRecvEndNextCases.arrive_toListen_restore_step_rel
      sv mask present hRel hR hRows hNB hDue hslot hsr hreopen hcs_nm hm rfl hxt hb hfits hretR hdisp
      (by simp [ChallengeArrivalOk, x, openRx]) (hrecvAll hrecv) hclk2 F.owed F.owed_start F.owed_len
      F.key_eq F.turn hrep F.advice_owed F.deferred_mask F.deferred_at (F.back_count _)
      (F.back_other _) eff hn (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) (F.back_at _) noProbe
      hmask (fun pre prev hcs => ⟨TcpLayerTopHandshakeSynRecvArmListenTimes.rxs_dropLast_time_le (htimes pre prev hcs),
        TcpLayerTopHandshakeSynRecvArmListenTimes.lastKeepAliveTime_dropLast_le (htimes pre prev hcs)⟩) hcold
  | replyRst hreply hrecv _ hrow hack hrst0 hrange hcross =>
    subst hreply; subst hrow
    have hflags := hsegrel.flags
    have hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hflags]; exact hrst0
    have hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hflags]; exact hack
    have hle2 : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length := by
      rw [F.owed_len, F.owed]; exact hRel.clock_inv.owed_len_le
    have hroom2 := TcpLayerTopHandshakeSynRecvArmRstRoom.room_of_replyRst laws s2 at_
      { row with now := eff } sg wr F.at2 hsr hrstF hackF hrange hrw hnot hle2
    have hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
      rw [F.owed_len, F.owed] at hroom2; exact hroom2
    have hclk := hRel.clock_inv
    have heff_le : s.clock.val ≤ eff.val := by rw [F.eff_eq]; exact Nat.le_max_right _ _
    have hn : row.now.val ≤ eff.val := Nat.le_trans (hclk.row_now_le at_ row hslot) heff_le
    have hpair : (arrOf srcA dstA segIn seg).pair = inc.pair := F.pair_eq.trans (hm.pair_eq hft)
    obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
    let c1' : conn.Conn Bf Rn := { row with now := eff, owes := row.ack_owed || row.owes }
    let s3 : Tcp M Bf Rn Rw Ow := { s2 with rows := back2 (some c1') }
    let s3' : Tcp M Bf Rn Rw Ow := { s3 with reports_owed := c1'.reports.pending || s3.reports_owed }
    obtain ⟨s4, howe, rowsEq, keyEq, turnEq, _, _, reportsEq, adviceEq, maskEq, atEq, startEq,
      hcap4, _, hsome4⟩ :=
      TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3'
        (by show 0 < ((owedLaw laws).view s2.owed).length; rw [F.owed]; exact hclk.owed_cap_pos)
        (by show ((owedLaw laws).view s2.owed).length ≤ Usize.max / 2; rw [F.owed]; exact hclk.owed_cap_ok)
        (by show s2.owed_start.val < ((owedLaw laws).view s2.owed).length; rw [F.owed, F.owed_start]; exact hclk.owed_start_lt)
        (by show s2.owed_len.val < ((owedLaw laws).view s2.owed).length; rw [F.owed, F.owed_len]; exact hroom)
        ends (.Reset sg.ack) (row.tos &&& 252#u8) row.hop_limit present
        (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
    obtain ⟨hlen4, hold4, item, hnew4, hie, hit, hih, hip, hiv, hiec, hiseq, hiack, hifl⟩ :=
      hsome4 (fun h0 => by cases h0)
    have hnot_full : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ false = true) :=
      fun h0 => by cases h0.2
    have hrw' : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
        Tcp.row_would_owe_reset mem s2 at_ sg = ok false := fun h0 => by
      exfalso; have h1 := congrArg UScalar.val h0; rw [Slice.len_val, F.owed, F.owed_len] at h1; omega
    have hmarksR : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c1' (row.tos &&& 252#u8) row.hop_limit := by
      have hst1 : c1'.incarnation.state = .SynReceived := hsr
      refine ⟨fun h0 => ?_, fun _ => ⟨TcpLayerTopHandshakeSynRecvArmRstItem.tx_tos_rst_spec _ _ _ _ c1', rfl⟩⟩
      rw [hst1] at h0; rcases h0 with h0 | h0 <;> cases h0
    have hsettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem s3 at_ { row with now := eff } c1' s3 :=
      ⟨fun h0 => absurd h0.2 (by show row.state ≠ .Listen; rw [hsr]; exact conn.State.noConfusion), fun _ => rfl⟩
    have htake := ((SynRecvFront.take_spec F hsr false present ecr hmarks hrw').2 hnot_full
      (.Reset sg.ack) c1' (row.tos &&& 252#u8) row.hop_limit s3 hopen hmarksR hsettle).2 s4
      (fun h0 => by cases h0) howe
    have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s4) :=
      TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s s4 now proto dg haddr hnet_of
        hbytes hsyns hce (by rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact htake) hunicast
    have h4clk : s4.clock = eff := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock howe).trans F.clock2
    have h4rep : s4.reports_owed = s.reports_owed := by
      rw [reportsEq]; show (row.reports.pending || s2.reports_owed) = s.reports_owed
      rw [F.reports_owed]
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false => have := hRel.host_queue.reports_owed_sound hro at_ row hslot; rw [hp] at this; cases this
    have hview : (owedLaw laws).view s3'.owed = (owedLaw laws).view s.owed := congrArg (owedLaw laws).view F.owed
    have hstart3 : s3'.owed_start = s.owed_start := F.owed_start
    have hlen3 : s3'.owed_len = s.owed_len := F.owed_len
    rw [hview, hstart3, hlen3] at hold4 hnew4
    rw [hview] at hcap4
    rw [hlen3] at hlen4
    let x : Rx := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      .replyRst false rs.queued none
    have hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now := F.clock_eq.symm
    have hb : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input segIn.ip)) := by
      rw [hbelow_eq, ← hpair, show x.input segIn.ip = segIn from
        TcpLayerTopHandshakeSynRecvArmOtherRx.input_arrOf _ _ _ _ _ _ _ _ _ _ F.source_eq]; rfl
    have hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
        x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
        segIn.ip.localAddress = inc.pair.localSocket.address := by rw [← hpair]; exact ⟨rfl, rfl, hloc_eq⟩
    have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) := by
      have hd := (F.dispatch cs hR hRows).1; rw [hpair] at hd; exact hd
    have hq : ∀ rs', receiveState inc.agreed inc.proto = some rs' → x.d.queued = rs'.queued := by
      intro rs' h0; rw [env.rcv] at h0; obtain rfl := Option.some.inj h0; rfl
    have hts : row.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < eff.val - row.recv_cold.ts_recent_at.val) ∧
          row.last_ack_sent.val ≤ row.recv.next.val ∧
          row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
      intro hon tc htc
      have hon' : rxTsOn { row with now := eff } = true := by
        show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hon]
      have hsync := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto
        { row with now := eff } { row with now := eff } x
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
        env.ts_some env.ts_sync rfl (by intro h0; cases h0) rfl rfl rfl (Nat.le_refl _) hon' tc htc
      obtain ⟨hsome, -, -, -, -, -, hall⟩ := hm.ts_sync hft hon
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hsome (by rw [hsr]; exact conn.State.noConfusion))
      obtain ⟨-, -, -, -, a5, a6⟩ := hall tc0 htc0
      exact ⟨hsync.1, hsync.2.1, hsync.2.2.1, hsync.2.2.2, a5, a6⟩
    have hece : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true := by
      have h0 : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
        rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
        simp only [show x.d.ceHonored = false from rfl, show (x.d.action == RxAction.process) = false from rfl,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [h0]; exact (hm.ecn_sync hft).2.2.2.1
    have htsv := TcpLayerTopHandshakeSynRecvArmRstItem.resetTsval_ok (c := c1')
      (t := (tcpHostForm config.receive_bytes key).clock l now)
      hRows hslot hm hft (by rw [hsr]; intro h0; cases h0) hnetI hfits.1 hfits.2.1 rfl rfl rfl
      F.clock_eq.symm
    have hitem := TcpLayerTopHandshakeSynRecvArmRstItem.owedItem_replyRst_ts item x segIn.ip
      ((tcpHostForm config.receive_bytes key).clock l now) present ecr
      (TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x]))
      hm hft hnetI (by rw [hie]; exact F.row_ends.symm) hit hih hip hiv hiec
      (by show seg.header.ack = UInt32.ofNat item.seq.val; rw [hseg_hdr, hiseq, F.sg_fields.2.1])
      hiack hifl hfits.1 hfits.2.1
    have hipf := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
      inc.pair.localSocket.address (entries inc.log ++ [.received x segIn.ip])
    obtain ⟨hrel4, hat4, hon4⟩ := TcpLayerTopHandshakeSynRecvRstArm.arrive_replyRst_synRecv_step_rel
      (s' := s4) (x := x) (m := segIn.ip)
      (stamp := TcpLayerTopHandshakeSynRecvArmRstItem.rstStamp present ecr)
      (more := TcpLayerTopHandshakeSynRecvArmRstItem.rstMore inc x segIn.ip)
      (item := item) (b := .Upward (.Transport proto dg))
      (tsval := UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c1').val)
      hRel hR hRows hNB hDue hslot hsr hcs_nm hm hnetI rfl hack
      (fun _ => htsv.1.imp id fun h0 => ⟨h0.1, h0.2 _⟩) (fun _ => htsv.2)
      hcross hq hxt hb hfits
      hretRoute hdispatch (by simp [x, ChallengeArrivalOk, openRx]) hrecv eff hn
      (Nat.le_of_eq (by rw [h4clk])) hts hece rfl hipf (by rw [h4clk]; exact F.eff_eq)
      (startEq.trans F.owed_start) hcap4 hlen4 hroom hold4 hnew4 hitem
      (keyEq.trans F.key_eq) (turnEq.trans F.turn) h4rep (adviceEq.trans F.advice_owed)
      (maskEq.trans F.deferred_mask) (atEq.trans F.deferred_at)
      (by rw [rowsEq]; exact F.back_count c1') (fun j hj => by rw [rowsEq]; exact F.back_other c1' j hj)
      (by rw [rowsEq]; exact F.back_at c1')
    exact ⟨s4, _, harr, hrel4, hat4, hon4⟩
  | process hverd hflags hact hstep _ hcross =>
    exact hprocTaken F H hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq
      hnet_pair htake_arr wr hrw hnot env hcross hopen hce' hgen hverd hflags hact hstep

/-- Named post-tick continuations for `arrive_synRecv_due_sent_plus` over
`TcpTopInvPlus` — eliminating `twStay`, `hco`, `hnc`, and `hchallenge` from
`SynRecvDueInputs`, and handing `TcpTopInvPlus` directly to the post-tick
continuations on `after`. -/
structure SynRecvDuePlusInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputsCs` for any due sent `SYN-RECEIVED` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynReceived → row.send.iss.val < row.send.max.val →
    TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now)
  /-- Pre-reopen `SavedTwRecords` for any reopened `SYN-RECEIVED` row (`reopen.from_tw = true`,
  satisfied at `TIME-WAIT` reopen by `savedTwRecords_of_reopen`). -/
  savedTwRecords : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn)
    (sv : conn.Incarnation) (pre : List (Inc Msg)) (prev inc : Inc Msg),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynReceived →
    row.reopen.from_tw = true → row.reopen.saved = some sv →
    cs (slotRecordId slot row) = pre ++ [prev, inc] →
    SavedTwRecords sv prev row.now.val
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked host `after`. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopInvPlus mem laws config key after l' h →
    0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now)
  /-- Non-reopen (`reopenTwScope = false`) live `TIME-WAIT` arrival on `after` (`0 < owed_len`
  and `RST = false`), receiving `TcpTopInvPlus` on `after` and the already-discharged
  `offer_timestamps` and `TwStayOpen` (`twStay_of_plus`) callbacks. -/
  twOrdinary : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
    {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
    TcpTopInvPlus mem laws config key after l' h →
    TargetsRow mem after b slot current hasFin →
    current.state = .TimeWait →
    TcpLayerTopCloseSpec.isTimeWaitDue current
      (if effNow s now > after.clock then effNow s now else after.clock) = false →
    ¬ (current.user_timeout_at.val < seq.FAR.val ∧
      current.user_timeout_at.val ≤
        (if effNow s now > after.clock then effNow s now else after.clock).val) →
    DestinationUnicast b →
    current.incarnation.timers.retransmit = seq.FAR →
    (∀ cs1 inc1, ActiveRowInc mem laws after cs1 l' slot current inc1 →
      current.settings.offer_timestamps =
        tsOfferSetting inc1.agreed (entries inc1.log) inc1.start.isReopened) →
    (∀ cs1 inc1 c' rx clk, ActiveRowInc mem laws after cs1 l' slot current inc1 →
      TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc1 rx →
      TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc1 rx) →
    (∀ decoded seg,
      (∃ proto dg src dst net bytes sy,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot)) →
      TcpLayerTopCloseArriveSpec.reopenTwScope current seg = false) →
    ArriveObl mem laws config key after l' h (effNow s now) b
  /-- Open `Outcome.process` arm (taken) for a ticked quiet `SYN-RECEIVED` row over `TcpTopInvPlus`. -/
  hprocTaken : SynRecvProcArmTakenPlus

/-- Adapter constructing `SynRecvDuePlusInputs.twOrdinary` from `arrive_phase3_timeWait`
using the already-discharged `TwStayOpen` (`twStay_of_plus`, zero `twStay` premise) and
`RowReads.challenge_sync` from `H_after : TcpTopInvPlus` (zero `twChallenge` premise). -/
theorem twOrdinary_of_twChallenge {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv} {now : U64} :
    ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      TcpTopInvPlus mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current
        (if effNow s now > after.clock then effNow s now else after.clock) = false →
      ¬ (current.user_timeout_at.val < seq.FAR.val ∧
        current.user_timeout_at.val ≤
          (if effNow s now > after.clock then effNow s now else after.clock).val) →
      DestinationUnicast b →
      current.incarnation.timers.retransmit = seq.FAR →
      (∀ cs1 inc1, ActiveRowInc mem laws after cs1 l' slot current inc1 →
        current.settings.offer_timestamps =
          tsOfferSetting inc1.agreed (entries inc1.log) inc1.start.isReopened) →
      (∀ cs1 inc1 c' rx clk, ActiveRowInc mem laws after cs1 l' slot current inc1 →
        TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc1 rx →
        TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc1 rx) →
      (∀ decoded seg,
        (∃ proto dg src dst net bytes sy,
          b = .Upward (.Transport proto dg) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
          network_of src dst = ok (some net) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
          arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
          syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
          Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
            ok (some slot)) →
        TcpLayerTopCloseArriveSpec.reopenTwScope current seg = false) →
      ArriveObl mem laws config key after l' h (effNow s now) b :=
  fun H_after htarg htw hnot_tw hnot_ut hunicast hrtoFar hoffer hstay hord =>
    let ⟨cs1, hR1, hRowsPlus1, hNb1, hDue1⟩ := H_after.witness
    have four : HasFourTuple _ := by rw [htw]; trivial
    TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait mem laws config key (effNow s now) _
      H_after.toRel htarg htw hnot_tw hnot_ut hunicast hrtoFar hoffer
      ⟨cs1, hR1, hRowsPlus1.1, hNb1, hDue1, fun _ hact =>
        ⟨hact.2.2.2.settings_reads.2.1, hact.2.2.2.settings_reads.2.2,
          ((hRowsPlus1.reads hact.1 hact.2.2.1).challenge_sync four).2 config.receive_bytes key⟩⟩
      hord hstay

private def SelectedSynRecvDueTick {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64)
    (condition : conn.Conn Bf Rn → Prop) : Prop :=
  ∀ {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l0 : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn},
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s slot row →
    TcpTopRel mem laws config key s0 l0 h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l0) cs →
    RowsInvPlus mem laws config key s0 cs l0 →
    NotBeforeInv mem laws s0 cs l0 → DueInv mem laws s0 cs l0 →
    s0.clock = effNow s now → SlotSome mem s0 slot row → row.state = .SynReceived →
    (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR) →
    condition row →
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopInvPlus mem laws config key after (l0 ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l0 ++ events)) cs' ∧
      RowsInvPlus mem laws config key after cs' (l0 ++ events) ∧
      NotBeforeInv mem laws after cs' (l0 ++ events) ∧
      DueInv mem laws after cs' (l0 ++ events) ∧
      (tcpHostForm config.receive_bytes key).At (effNow s now).val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l0 events (effNow s now).val
        (effNow s now).val ∧
      SynRecvDueTickOutcome row (effNow s now) closed current ∧
      (row.send.iss.val < row.send.max.val ∨
        (row.send.una = row.send.max ∧ row.retrans.first_handoff = .Deferred)) ∧
      (current.state = .SynReceived → SynRecvProcArmTakenPlus)

private theorem arrive_synRecv_due_selected_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now))
    (condition : conn.Conn Bf Rn → Prop)
    (tickSelected : SelectedSynRecvDueTick mem laws config key s l h now condition) :
    SynRecvRoute mem laws config key s l h now
      (fun row => condition row ∧
        row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨conditionRow, hwake_le, hwake_lt⟩
  have rel : TcpTopRel mem laws config key s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hsr]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max now.val s.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterPlus, afterReads, afterRowsPlus, afterNB, afterDue, atTick, onTimeTick, outcome, origin,
    procTaken⟩ :=
    tickSelected reads rowsPlus hslot s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0
      hsr ⟨by rw [heff_val]; exact hwake_le, hwake_lt⟩ conditionRow
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterPlus
  have hRel_after : TcpTopRel mem laws config key after (l ++ events) h := hPlus_after.toRel
  have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hR_after : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs' := by simpa only [events, List.append_assoc] using afterReads
  have hRowsPlus_after : RowsInvPlus mem laws config key after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRowsPlus
  have hRows_after : RowsInv mem laws config key after cs' (l ++ events) := hRowsPlus_after.1
  have hNB_after : NotBeforeInv mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterNB
  have hDue_after : DueInv mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterDue
  have hfour_s : HasFourTuple row.state := by rw [hsr]; trivial
  have hofferRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  have hcontrol (notReset : ((sg.flags &&& arrive.RST) != 0#u8) = false) :
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rcases origin with sent | ⟨empty, marker⟩
    · exact synRecv_sent_controlOnly (proto := proto) rel hslot hsr sent haddr hnet hbytes hdec hsg
        hfind notReset
    · obtain ⟨inc, last, matched, _⟩ :=
        TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot hfour_s
      have recovery := rowsPlus.recovery hslot last
      have position := (recovery.retryDeferred hfour_s empty marker).1
      exact synRecv_controlOnly_of_rto_or_ack (proto := proto) reads hslot hsr last matched
        haddr hnet hbytes hdec hsg hfind (.inl ⟨_, position⟩) notReset
  cases outcome with
  | closed _ hcl =>
    exact finish_synRecv_due_closed_case_of_control rel prepare hofferRead haddr hnet hbytes hdec hsg
      hsy ceRead hign hign_sg hunicast hsr hcontrol
      (by rw [heff_val]; exact Nat.le_max_left _ _)
      hs0_clk_eq hs0_owed hs0_owed_len s0Rows
      hfind_s0 hslot_s0 htick hframe hslot_after hcl hafter_clk heff_clk hRel_after hAt hOT hpublic
  | listen _ hlis _ _ hport hbound hpassive hnotTwRow =>
    have hfind_after := find_for_after_return_listen steppedReads s0Rows hRows_after hframe hslot_s0
      hsr hpassive hnotTwRow hslot_after hlis hport hbound hfind_s0
    exact finish_synRecv_due_listen_case_of_control rel prepare hofferRead haddr hnet hbytes hdec hsg
      hsy hign hign_sg hunicast hcontrol hs0_clk_eq hs0_owed hs0_owed_len hfind_s0
      htick hframe hfind_after hslot_after hlis hafter_clk heff_clk hRel_after hAt hOT hpublic
  | timeWait _ htw hnowEq hnotTwDue hrtoFar hutFar hends hnotWake hnotFar =>
    have hfour_tw : HasFourTuple current.state := by rw [htw]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_tw
      hends hfind_s0
    have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current
        ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind_after, hslot_after, rfl⟩
    have hnotEst : current.state ≠ .Established := by rw [htw]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [htw]; exact conn.State.noConfusion
    have hclk_if : (if effNow s now > after.clock then effNow s now else after.clock) =
        effNow s now := by
      rw [hafter_clk]; simp
    have hnot_tw_if : TcpLayerTopCloseSpec.isTimeWaitDue current
        (if effNow s now > after.clock then effNow s now else after.clock) = false := by
      rw [hclk_if]; exact hnotTwDue
    have hnot_ut_if : ¬ (current.user_timeout_at.val < seq.FAR.val ∧
        current.user_timeout_at.val ≤
          (if effNow s now > after.clock then effNow s now else after.clock).val) := by
      rw [hutFar]; intro h0; exact Nat.lt_irrefl _ h0.1
    have hunicast_b : DestinationUnicast (.Upward (.Transport proto dg)) := by
      intro p' d' s' d2' n' heq ha' hn'
      injection heq with hu; injection hu with hp hd; subst p'; subst d'
      rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
      rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
      exact hunicast
    have hoffer_after : ∀ cs1 inc1, ActiveRowInc mem laws after cs1 (l ++ events) slot current inc1 →
        current.settings.offer_timestamps =
          tsOfferSetting inc1.agreed (entries inc1.log) inc1.start.isReopened :=
      fun _ _ hact => hact.2.2.2.settings_reads.1
    have hstay_after : ∀ cs1 inc1 c' rx clk,
        ActiveRowInc mem laws after cs1 (l ++ events) slot current inc1 →
        TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc1 rx →
        TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc1 rx :=
      fun _ _ _ _ _ hact hstay => twStay_of_plus hPlus_after hact htw hstay
    by_cases hposRst : 0 < s.owed_len.val ∧ ((sg.flags &&& arrive.RST) != 0#u8) = false
    · have htwLive : ArriveObl mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) :=
        TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait_live mem laws config key (effNow s now)
          (.Upward (.Transport proto dg)) hRel_after htarg_after htw hnot_tw_if hnot_ut_if hunicast_b
          hrtoFar hoffer_after (prepareAfter hPlus_after)
          (fun hroom hzero =>
            TcpLayerTopCloseArriveTwNoRoom.arrive_phase3_timeWait_noRoom mem laws config key
              (effNow s now) (.Upward (.Transport proto dg)) hRel_after htarg_after htw hnot_tw_if
              hnot_ut_if hunicast_b hrtoFar hzero hroom hoffer_after)
          (fun hord =>
            twOrdinary_of_twChallenge (s := s) (now := now) hPlus_after htarg_after htw hnot_tw_if hnot_ut_if hunicast_b
              hrtoFar hoffer_after hstay_after hord)
      exact arriveObl_of_open_tick_owed_pos hposRst.1 prepare hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWake hnotFar hnowEq hRel_after
        hAt hOT hpublic
        (fun _ => hcontrol hposRst.2) htwLive
    · have hcond : after.owed_len.val = 0 ∨
          ∀ decoded' seg', TcpLayerTopCloseArriveReopen.ReopenInput mem after
            (.Upward (.Transport proto dg)) slot decoded' seg' →
            ((seg'.flags &&& arrive.RST) != 0#u8) = true := by
        by_cases hpos : 0 < s.owed_len.val
        · right
          have hrstT : ((sg.flags &&& arrive.RST) != 0#u8) = true := by
            cases h0 : ((sg.flags &&& arrive.RST) != 0#u8)
            · exact absurd ⟨hpos, h0⟩ hposRst
            · rfl
          rintro decoded' seg' ⟨proto', dg', src', dst', net', bytes', sy', heq, ha', hn', hb', hd', hs', _, _, _⟩
          injection heq with hu; injection hu with hp hd; subst proto'; subst dg'
          rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
          rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
          rw [hbytes] at hb'; obtain rfl := ok_inj hb'
          rw [hdec] at hd'; obtain rfl := core.result.Result.Ok.inj (ok_inj hd')
          rw [hsg] at hs'; obtain rfl := ok_inj hs'
          exact hrstT
        · left
          have hlen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
          rw [hlen]; omega
      have htaken : TakenArriveObl mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) :=
        TcpLayerTopCloseArriveTwNoRoom.arrive_phase3_timeWait_empty_or_rst_taken
          (effNow s now) (.Upward (.Transport proto dg)) hRel_after htarg_after htw hnot_tw_if
          hnot_ut_if hunicast_b hrtoFar hoffer_after hcond
          (fun hord => by
            obtain ⟨cs1, hR1, rows1, hNb1, hDue1⟩ := hPlus_after.witness
            exact TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait_taken mem laws config key
              (effNow s now) (.Upward (.Transport proto dg)) hRel_after htarg_after htw hnot_tw_if
              hnot_ut_if hunicast_b hrtoFar hoffer_after
              ⟨cs1, hR1, rows1.rows, hNb1, hDue1, fun _ hact =>
                ⟨hact.2.2.2.settings_reads.2.1, hact.2.2.2.settings_reads.2.2,
                  ((rows1.reads hact.1 hact.2.2.1).challenge_sync hfour_tw).2 config.receive_bytes key⟩⟩
              hord hstay_after)
      exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWake hnotFar hnowEq hRel_after hAt hOT hpublic htaken
  | synRecv _ hsr1 hnowEq hsent1 hends hnotWake hnotFar =>
    have hfour_sr1 : HasFourTuple current.state := by rw [hsr1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_sr1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hsr1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hsr1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hnotWakeMax : ¬ (current.timers.wake.val ≤ max (effNow s now).val after.clock.val ∧
        current.timers.wake < seq.FAR) := by rw [hafter_clk, Nat.max_self]; exact hnotWake
    let metadata : CallsBelow Msg → Prop
      | .host (.segment source _ item) =>
          item.facts.returnRoute = none ∧
          item.facts.sourceUnspecified = unspecifiedSource source ∧
          item.facts.ce =
            (if dg.packet.val.length < 2 then false
             else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
               ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
             else (((dg.packet.val.getD 1 0#u8).val % 4) == 3))
      | _ => True
    have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
      rw [← below]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
    have ceSpec := TcpLayerTopDataArrivePrep.ce_of_spec net dg
      (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net haddr hnet)
    have ceEq : input.facts.ce = ce := by rw [ceInput]; exact ok_inj (ceSpec.symm.trans ceRead)
    obtain ⟨eff', after0, after2, back2, sg', ends', F⟩ :=
      TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front (effNow s now) dg src dst net bytes sy ce
        input decoded wireSeg slot current hRel_after hnet hdec hsy hign hfind_after hslot_after hsr1
        hnotWakeMax hrec_raw hseg_hdr inputBytes sourceMatch (broadcast.trans hunicast) broadcast
        sourceValid pairNet
    have htake_arr_after : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        (if ce then Tcp.take_with_ce mem after net bytes sy true (effNow s now)
         else Tcp.take mem after net bytes sy (effNow s now)) = ok (r, s') →
        (tcpTakes mem).arrive after (effNow s now) (.Upward (.Transport proto dg)) = ok (.Done, s') := by
      intro r s' ht
      refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem after s'
        (effNow s now) proto dg haddr hnet hbytes hsy ceRead ?_ hunicast
      rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
    obtain ⟨inc', hgl', hm', -⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows_after hslot_after hfour_sr1
    obtain ⟨init', hcs_nm'⟩ := List.getLast?_eq_some_iff.mp hgl'
    have hwf' := (hRows_after.slot_wf slot current hslot_after).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour_sr1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      have hmax_lt := hwf'.2.2.2.2.1
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.2.2.1 hwf'.2.2.2.1
      omega
    obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem after2 slot sg' = ok wr := by
      obtain ⟨b, hb, _⟩ :=
        TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
          mem after2 slot { current with now := eff' } sg' F.at2 hsr1 huna'
      exact ⟨b, hb⟩
    have hrw : after2.owed_len = Slice.len ((owedLaw laws).view after2.owed) →
        Tcp.row_would_owe_reset mem after2 slot sg' = ok wr := fun _ => hwr_ok
    by_cases hU : after2.owed_len = Slice.len ((owedLaw laws).view after2.owed) ∧ wr = true
    · obtain ⟨hfull2, rfl⟩ := hU
      have hpos_s : 0 < s.owed_len.val := by
        have hlenEq : after2.owed_len = s.owed_len :=
          F.owed_len.trans (hframe.owed_len.trans hs0_owed_len)
        have howedEq : (owedLaw laws).view after2.owed = (owedLaw laws).view s.owed :=
          congrArg (owedLaw laws).view (F.owed.trans (hframe.owed.trans hs0_owed))
        have h1 := congrArg UScalar.val hfull2
        rw [Slice.len_val, hlenEq, howedEq] at h1
        rw [h1]; exact rel.clock_inv.owed_cap_pos
      have huntaken := TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel_after
        hslot_after hsr1 (prepareAfter hPlus_after) hfull2 hwr_ok hrec_raw hseg_hdr inputBytes
        below htake_arr_after
      have hnoRst' : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        have hflEq : sg'.flags = sg.flags := F.sg_fields.2.2.1.trans hsg_fl.symm
        rw [← hflEq]
        unfold Tcp.row_would_owe_reset at hwr_ok
        rw [F.at2, bind_ok] at hwr_ok
        dsimp only at hwr_ok
        rw [has_flag] at hwr_ok
        cases h0 : ((sg'.flags &&& arrive.RST) != 0#u8)
        · rfl
        · simp [h0] at hwr_ok
      exact arriveObl_of_open_tick_owed_pos hpos_s prepare hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
        hAt hOT hpublic
        (fun _ => hcontrol hnoRst') huntaken
    ·
      have hn' : current.now.val ≤ eff'.val := by
        rw [F.eff_eq]; exact Nat.le_trans (hRel_after.clock_inv.row_now_le slot current hslot_after)
          (Nat.le_max_right _ _)
      obtain ⟨rs', env'⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows_after hR_after
        hslot_after hsr1 hgl' hm' hsent1 (synRecv_crossingOffers_of_match hsr1 hm') eff' hn'
      have timedSlot' := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
        (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows_after hslot_after) hn'
      obtain ⟨reply', c'', hopen'⟩ :=
        TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
          { current with now := eff' } decoded sg' bytes ends' ce eff' hsr1 timedSlot'
          F.text_fit F.text_limit
      obtain ⟨hseq', hack', hflags', hwin', _, _, htext', hstamp'⟩ := F.sg_fields
      have hsegRel' := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg' bytes
        wireSeg (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
        hseq' hack' hflags' hwin' htext' hstamp' F.text_limit
      have hrecvR' : Received (netSwap (netOf net)) input.bytes
          (.accept (arrOf src dst input wireSeg).arrival.segment) := by
        rw [inputBytes]; exact received_swap _ _ _ hrec_raw
      have hdisc' : (discardsSyn (arrOf src dst input wireSeg).arrival ||
          ((arrOf src dst input wireSeg).arrival.segment.header.flags.syn &&
            (netSwap (netOf net)).localGroup)) = false := by
        rw [F.disc, Bool.false_or]
        have localUnicast := (Bool.or_eq_false_iff.mp hunicast).2
        rw [localUnicast, Bool.and_false]
      have htaken : TakenArriveObl mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) := by
        by_cases hawaited : current.incarnation.send_cold.crossing = .Awaited
        · obtain ⟨sack, sackLen, ce', run, hce'⟩ :=
            TcpLayerTopHandshakeSynRecvAwaited.arrive_open_with_awaited_run
              (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
              (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
              (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
              (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
              { current with now := eff' } decoded sg' bytes ends' ce eff' hsr1 hawaited
          have splitRun := hopen'
          rw [run] at splitRun
          obtain ⟨c1, general, final⟩ := TcpLayerTopHandshakeSynRecvAwaited.awaited_split splitRun
          have mark : ∀ x : Rx, x.arrival = (arrOf src dst input wireSeg).arrival →
              x.d.verdict = rxVerd { current with now := eff' } (arrOf src dst input wireSeg).arrival.segment →
              x.d.action = .replyAck → c1.ack_owed = true → crossingSynAck inc'.proto x = true →
              ({ current with now := eff' } : conn.Conn Bf Rn).send_cold.crossing = .Awaited ∧
              seq.wire current.recv.irs = ok sg'.seq ∧
              (∃ ack, seq.lift_seq current.send.iss sg'.ack = ok ack ∧
                current.send.iss < ack ∧ ack ≤ current.send.max) := by
            intro x hx _ _ _ cross
            cases passive : passiveOpen inc'.proto with
            | true =>
              rw [TcpLayerTopHandshakeSynRecvEndNextArrive.crossingSynAck_false_of_passiveOpen
                _ _ passive] at cross
              cases cross
            | false =>
              have hxseg : SegRel sg' x.seg := by
                show SegRel sg' x.arrival.segment
                rw [hx]; exact hsegRel'
              obtain ⟨peer, own⟩ :=
                (hRowsPlus_after.reads hslot_after hgl').awaited_syns hsr1 passive hawaited
              have unaIss := congrArg UScalar.val env'.una_iss
              have issUna := env'.send_iss_una
              have unaNext := env'.send_una_nxt
              have nextMax := env'.send_nxt_max
              have span := env'.send_span
              obtain ⟨irs, covering⟩ :=
                TcpLayerTopHandshakeSynRecvAwaitedAgree.native_tests_of_crossingSynAck
                  { current with now := eff' } inc'.proto sg' x hxseg cross (by omega)
                  env'.send_max_lim (by omega) peer own
              exact ⟨hawaited, irs, covering⟩
          rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
              (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env' eff'.val input.bytes
              (arrOf src dst input wireSeg).arrival hsegRel' rfl hrecvR' hdisc' hsent1
              mark general with ⟨classified, _⟩ | crossing
          · have noReopen : current.reopen.from_tw = true →
                current.incarnation.send_cold.crossing ≠ .Awaited :=
              (hRowsPlus_after.reads hslot_after hgl').reopened_settled hsr1
            have unmarked : c1.incarnation.send_cold.crossing ≠ .Arrived :=
              TcpLayerTopHandshakeSynRecvAwaited.outcome_unmarked
                (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
                (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
                (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
                (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
                (rb := config.receive_bytes) (key := key) (net := netSwap (netOf net))
                (c := { current with now := eff' }) (c1 := c1)
                (a := inc'.agreed) (p := inc'.proto) (rs := rs') (t := eff'.val)
                (bts := input.bytes) (arv := (arrOf src dst input wireSeg).arrival)
                (sg := sg') (bytes := bytes) (sack := sack) (sack_len := sackLen)
                (ce := ce') (reply := reply') hsegRel' hsr1 hawaited noReopen
                TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited general classified
            have rowEq := TcpLayerTopHandshakeSynRecvAwaited.unmarked_final final unmarked
            rw [rowEq] at hopen'
            exact synRecv_of_outcome_taken_plus F hPlus_after hR_after hRowsPlus_after hNB_after
              hDue_after hslot_after hsr1 hcs_nm' hm' haddr hnet hbytes hsy ceRead ceEq hunicast
              (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr_after
              wr hrw hU env' hsegRel' hopen' hce' general classified (procTaken hsr1)
          · exact TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingTaken
              F hRel_after hR_after hRows_after hNB_after hDue_after hslot_after hsr1
              hcs_nm' hm' (hRowsPlus_after.reads hslot_after hgl')
              haddr hnet hbytes hsy ceRead ceEq hunicast (by rw [hseg_hdr]) inputLocal
              returnRoute below pairNet htake_arr_after wr hrw hU env' hsegRel'
              (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
              hopen' hce' general crossing final
              ⟨hm'.settings_reads.2.1, hm'.settings_reads.2.2,
                ((hRowsPlus_after.reads hslot_after hgl').challenge_sync hfour_sr1).2
                  config.receive_bytes key⟩
        ·
          obtain ⟨sack, sackLen, ce', hgen_eq, hce'⟩ :=
            TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              { current with now := eff' } decoded sg' bytes ends' ce eff' hsr1 hawaited
          have hgen' : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { current with now := eff' } sg' bytes sack sackLen ce' = ok (reply', c'') := by
            rw [← hgen_eq]; exact hopen'
          have ordinary : ∀ y : Rx, y.arrival = (arrOf src dst input wireSeg).arrival →
              crossingSynAck inc'.proto y = false := by
            intro y _
            cases passive : passiveOpen inc'.proto with
            | true =>
              exact TcpLayerTopHandshakeSynRecvEndNextArrive.crossingSynAck_false_of_passiveOpen
                _ _ passive
            | false =>
              rw [TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns,
                synRecv_crossingTaken_of_rowsInvPlus hRowsPlus_after hslot_after hsr1 hawaited hgl' passive]
              simp
          rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
              (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env' eff'.val input.bytes
              (arrOf src dst input wireSeg).arrival hsegRel' rfl hrecvR' hdisc' hsent1
              (fun y hy _ _ _ cross => absurd cross (by rw [ordinary y hy]; decide)) hgen' with
              ⟨classified, _⟩ | crossing
          ·
            exact synRecv_of_outcome_taken_plus F hPlus_after hR_after hRowsPlus_after hNB_after
              hDue_after hslot_after hsr1 hcs_nm' hm' haddr hnet hbytes hsy ceRead ceEq hunicast
              (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr_after
              wr hrw hU env' hsegRel' hopen' hce' hgen' classified (procTaken hsr1)
          · exact (hawaited crossing.awaited).elim
      exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken

/-- **Main theorem (sent `<SYN,ACK>`, carried `TcpTopInvPlus`):** a decoded unicast
transport segment arriving for a `SYN-RECEIVED` row whose `<SYN,ACK>` has already
been sent and whose timer is due at `max now s.clock` satisfies `ArriveObl`,
carrying `TcpTopInvPlus` across all six branches of `Tcp.tick_row_for_take` and
discharging `twStay`, `hco`, `hnc`, and `hchallenge` directly from `TcpTopInvPlus`. -/
theorem arrive_synRecv_due_sent_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (inputs : SynRecvDuePlusInputs mem laws config key s l h now) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.iss.val < row.send.max.val ∧
        row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) := by
  refine arrive_synRecv_due_selected_plus H prepare inputs.prepareAfter
    (fun row => row.send.iss.val < row.send.max.val) ?_
  intro s0 cs l0 slot row reads rowsPlus selected rel steppedReads steppedRows nb due clock
    steppedSlot state wake sent
  have tickInputs := inputs.tickInputs cs slot row reads rowsPlus selected state sent
  have saved := fun opened sv pre prev inc stored log =>
    inputs.savedTwRecords cs slot row sv pre prev inc reads rowsPlus selected state opened stored log
  obtain ⟨closed, after, current, events, cs', tick, frame, occupied, afterInv, afterReads, afterRows,
    afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synRecv_due_tick_plus rel steppedReads steppedRows nb due clock steppedSlot state sent wake
      tickInputs saved
  exact ⟨closed, after, current, events, cs', tick, frame, occupied, afterInv, afterReads, afterRows,
    afterNB, afterDue, atTick, onTimeTick, outcome, .inl sent, fun _ => inputs.hprocTaken⟩

/-- **Full due `SYN-RECEIVED` arrival dispatcher over `TcpTopInvPlus`:**
matches `connected_synRecv_of_routes`'s `due` parameter verbatim, dispatching
unsent rows (`send.max ≤ send.iss`) to `unsent` and sent due rows to
`arrive_synRecv_due_sent_plus`. -/
theorem synRecv_due_arrive_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (inputs : SynRecvDuePlusInputs mem laws config key s l h now) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr hwake
  by_cases hsent : row.send.iss.val < row.send.max.val
  · exact arrive_synRecv_due_sent_plus H prepare inputs proto dg src dst net bytes decoded sy
      slot row haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr ⟨hsent, hwake⟩
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hsr ⟨Nat.le_of_not_gt hsent, hwake⟩

/-- A quiet arrival carries a taken receipt or evidence of a full reset queue. -/
private theorem synRecv_unsent_quiet_selected {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived →
    (row.send.max.val ≤ row.send.iss.val ∧
      ¬ (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)) →
    (TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key s l h now (.Upward (.Transport proto dg)) ∨
      (0 < s.owed_len.val ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true ∧
       ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state ⟨unsent, wake⟩
  have hRel := H.toRel
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [state]; trivial
  have hwf := (hRows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hmax : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have h1 := hwf.2.1; have h2 := hwf.2.2.1; have h3 := hwf.2.2.2.1; omega
  obtain ⟨hwnd, pending⟩ := synRecv_unsent_fresh_of_rowsInvPlus hRowsPlus selected state hmax
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (addresses.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (network.symm.trans netRead))
  obtain rfl := ok_inj (datagram.symm.trans dataRead)
  obtain rfl := ok_inj (syns.symm.trans synsRead)
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) =>
        item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source ∧
        item.facts.ce =
          (if dg.packet.val.length < 2 then false
           else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
             ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
           else (((dg.packet.val.getD 1 0#u8).val % 4) == 3))
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← below]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
  have ceSpec := TcpLayerTopDataArrivePrep.ce_of_spec net dg
    (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net addresses network)
  have ceEq : input.facts.ce = ce := by rw [ceInput]; exact ok_inj (ceSpec.symm.trans ceRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg decode
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ decode)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ :=
    TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg src dst net bytes sy ce input
      decoded wireSeg slot row hRel network decode syns ignore find selected state wake hrec_raw
      hseg_hdr inputBytes sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
       else Tcp.take mem s net bytes sy now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem s s' now
      proto dg addresses network datagram syns ceRead ?_ unicast
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  obtain ⟨inc, hgl, hm, -⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows selected hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
    have hmax_lt := hwf.2.2.2.2.1
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    omega
  obtain ⟨wr, hwr_ok, resetFlags⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
      mem s2 slot { row with now := eff } sg F.at2 state huna
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 slot sg = ok wr := fun _ => hwr_ok
  by_cases hU : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true
  · obtain ⟨hfull, rfl⟩ := hU
    have positive : 0 < s.owed_len.val := by
      have len := congrArg UScalar.val hfull
      rw [Slice.len_val, F.owed_len, F.owed] at len
      rw [len]
      exact hRel.clock_inv.owed_cap_pos
    obtain ⟨notReset, ack⟩ := resetFlags rfl
    refine Or.inr ⟨positive, ?_, ?_, ?_⟩
    · rw [← F.sg_fields.2.2.1]; exact notReset
    · rw [← F.sg_fields.2.2.1]; exact ack
    · exact TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel selected state
        prepare hfull hwr_ok hrec_raw hseg_hdr inputBytes below htake_arr
  · have hn : row.now.val ≤ eff.val := by
      rw [F.eff_eq]
      exact Nat.le_trans (hRel.clock_inv.row_now_le slot row selected) (Nat.le_max_right _ _)
    obtain ⟨rs, uenv⟩ := TcpLayerTopHandshakeSynRecvUnsentEnv.unsentEnv_of_slot hRows hR
      selected state hgl hm unsent hwnd eff
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows selected) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ends ce eff state timedSlot F.text_fit F.text_limit
    obtain ⟨sack, sackLen, ce', hgen_eq, _⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded sg bytes ends ce eff state pending
    have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
          ok (reply, c') := by rw [← hgen_eq]; exact hopen
    obtain ⟨hseq, hack, hflags, hwin, _, _, htext, hstamp⟩ := F.sg_fields
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes wireSeg
      (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec decode).2
      hseq hack hflags hwin htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) input.bytes
        (.accept (arrOf src dst input wireSeg).arrival.segment) := by
      rw [inputBytes]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf src dst input wireSeg).arrival ||
        ((arrOf src dst input wireSeg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp unicast).2
      rw [localUnicast, Bool.and_false]
    have hO := TcpLayerTopHandshakeSynRecvUnsentClassify.classify_unsent config.receive_bytes key
      (netSwap (netOf net)) uenv eff.val input.bytes (arrOf src dst input wireSeg).arrival
      hseg rfl hrecvR hdisc hgen
    exact TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_of_outcome_selected F hRel hR hRows hNB hDue
      selected state (congrArg UScalar.val hmax).le hcs_nm hm addresses network datagram syns ceRead unicast
      (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr wr hrw hU uenv
      prepare hrec_raw inputBytes hseg hopen hO
      (synRecv_challenge_of_rowsInvPlus hRowsPlus selected state hgl hm)

/-- The arrival route for an unsent SYN-RECEIVED row with no due wake. -/
theorem synRecv_unsent_quiet_route_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        ¬ (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state quiet
  exact (synRecv_unsent_quiet_selected H prepare proto dg src dst net bytes decoded sy slot row
    addresses network datagram decode unicast syns ignore find selected state quiet).elim
    TcpLayerTopCloseArriveCommon.TimeWaitTaken.toArriveObl (fun offered => offered.2.2.2)

/-- **Unsent `SYN-RECEIVED` route over `TcpTopInvPlus`:** upgrades
`TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_route` to `TcpTopInvPlus`,
discharging BOTH `hfresh` (`RowReads.unsent_wnd` + `RowReads.unsent_crossing`)
and `hchallenge` (`RowReads.challenge_sync`) unconditionally from `TcpTopInvPlus`. -/
theorem synRecv_unsent_route_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (due : SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state unsent
  by_cases wake : row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR
  · exact due proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state wake
  · exact synRecv_unsent_quiet_route_plus H prepare proto dg src dst net bytes decoded sy
      slot row addresses network datagram decode unicast syns ignore find selected state ⟨unsent, wake⟩

/-- An unsent SYN-RECEIVED row remains selected after an event-free timer tick. -/
private theorem arrive_synRecv_unsent_quiet_tick_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (condition : conn.Conn Bf Rn → Prop)
    (quietTick : ∀ {s0 after : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)}
      {cs : Nat → List (Inc Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool},
      TcpTopRel mem laws config key s0 l0 h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs →
      RowsInvPlus mem laws config key s0 cs l0 →
      NotBeforeInv mem laws s0 cs l0 → DueInv mem laws s0 cs l0 →
      s0.clock = effNow s now → SlotSome mem s0 slot row → row.state = .SynReceived →
      row.send.max = row.send.iss →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR) →
      Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (closed, after) →
      condition row →
      TickRowOut mem laws config key s0 l0 h slot row (effNow s now) closed after ∧
      ∃ events, TcpTopInvPlus mem laws config key after (l0 ++ events) h ∧
      (tcpHostForm config.receive_bytes key).At (effNow s now).val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l0 events (effNow s now).val (effNow s now).val ∧
      closed = false ∧ after.clock = effNow s now ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = effNow s now ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        condition row) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨unsent, hwake, conditionRow⟩
  have rel : TcpTopRel mem laws config key s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hsr]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max now.val s.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) := by
    unfold Tcp.step_clock; simp [hs0_clk_eq]
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have four : HasFourTuple row.state := by rw [hsr]; trivial
  have maxIss : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have wf := (s0Rows.slot_wf slot row hslot_s0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
    have hi := wf.2.1
    have hu := wf.2.2.1
    have hn := wf.2.2.2.1
    omega
  have wake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR := by
    rw [heff_val]
    exact hwake
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs s0Rel.clock_inv s0Rel.host_queue
    s0Rows s0NB s0Due hslot_s0
  obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 (effNow s now) inv hslot_s0
      (Or.inl ⟨wake.1, wake.2⟩)
  obtain ⟨out, events, afterInv, atTick, onTimeTick, rfl, clockAfter, current,
    selected, state, rowClock, send, ends, quiet, noFar⟩ :=
    quietTick s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hsr maxIss wake tick
      conditionRow
  obtain ⟨_, _, afterRows, _, _⟩ := afterInv.witness
  have findAfter := find_for_after_same_ends afterRows.1 hslot_s0 four selected
    (show HasFourTuple current.state from by rw [state]; trivial) ends hfind_s0
  have prepareAfter : 0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now) :=
    fun positive => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      (effNow s now) afterInv.toRel positive (prepareTotal (effNow s now) afterInv)
  have quietArrival := synRecv_unsent_quiet_selected afterInv prepareAfter
    proto dg src dst net bytes decoded sy slot current haddr hnet hbytes hdec
    hunicast hsy hign findAfter selected state
    ⟨by rw [send]; exact unsent, by rw [clockAfter, Nat.max_self]; exact quiet⟩
  have atAll : (tcpHostForm config.receive_bytes key).At (effNow s now).val
      (clockEvents ++ events) := by
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact (atClock event earlier time recorded).trans clockTimeS.symm
    · exact atTick event later time recorded
  have onTimeAll : OnTime (tcpHostForm config.receive_bytes key) l
      (clockEvents ++ events) (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)
  have afterRel : TcpTopRel mem laws config key after (l ++ (clockEvents ++ events)) h := by
    simpa only [List.append_assoc] using afterInv.toRel
  rcases quietArrival with taken | ⟨positive, notReset, ack, offered⟩
  · exact arriveObl_of_open_tick_taken hs0_clk clockAfter heff_clk
      haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
      hfind_s0 tick findAfter selected (by rw [state]; exact conn.State.noConfusion)
      (by rw [state]; exact conn.State.noConfusion) (fun due => quiet ⟨due.1, due.2⟩)
      (fun far => by rw [noFar] at far; cases far.2) rowClock afterRel atAll onTimeAll hpublic (by
        simpa only [List.append_assoc, TakenArriveObl, TcpLayerTopCloseArriveCommon.TimeWaitTaken] using taken)
  · obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := id out
    have owed : 0 < s.owed_len.val := by
      rwa [frame.owed_len.trans hs0_owed_len] at positive
    have nativeAck : ((sg.flags &&& arrive.ACK) != 0#u8) = true := by
      apply ok_inj
      rw [← TcpLayerTopCloseArriveSpec.arrive_has_spec, TcpLayerArrive.has_ack, hsg_fl, ack]
    have nativeNotReset : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
      apply ok_inj
      rw [← TcpLayerTopCloseArriveSpec.arrive_has_spec, TcpLayerArrive.has_rst, hsg_fl, notReset]
    have control := synRecv_controlOnly_of_sent_or_ack (proto := proto) rel hslot hsr
      haddr hnet hbytes hdec hsg hfind (Or.inr nativeAck) nativeNotReset
    exact arriveObl_of_open_tick_owed_pos owed prepare hs0_clk clockAfter heff_clk
      haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
      hfind_s0 tick findAfter selected (by rw [state]; exact conn.State.noConfusion)
      (by rw [state]; exact conn.State.noConfusion) (fun due => quiet ⟨due.1, due.2⟩)
      (fun far => by rw [noFar] at far; cases far.2) rowClock afterRel atAll onTimeAll hpublic
      (fun _ => control) (by simpa only [List.append_assoc] using offered)

/-- A due calm tick on the selected unsent SYN-RECEIVED row followed by the arrival.
The existing reset queue provides prepare progress if the arrival is refused. -/
theorem arrive_synRecv_unsent_calm_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ (row.timers.retransmit.val ≤ max now.val s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val)) := by
  have clock : (effNow s now).val = max now.val s.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s now
  refine arrive_synRecv_unsent_quiet_tick_plus H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick noRetry
  have noRto : ¬ (row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val) := by rwa [clock]
  obtain ⟨out, events, _, afterInv, _, _, _, _, atTick, onTimeTick, calm, _⟩ :=
    synRecv_unsent_due_tick_plus rel reads rows nb due clock0 selected state maxIss wake tick
      (fun _ _ reached => (noRto reached).elim)
      (fun deferred _ => by
        rcases deferred with ⟨_, reached⟩ | ⟨_, _, _, reached⟩ <;> exact (noRto reached).elim)
  obtain ⟨closedFalse, _, stays⟩ := calm noRto
  exact ⟨out, events, afterInv, atTick, onTimeTick, closedFalse, stays⟩

private theorem synRecv_unsent_release_of_due {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rel : TcpTopRel mem laws config key s0 l h)
    (rows : RowsInv mem laws config key s0 cs l)
    (nb : NotBeforeInv mem laws s0 cs l) (due : DueInv mem laws s0 cs l)
    (selected : SlotSome mem s0 slot row) (state : row.state = .SynReceived)
    (maxIss : row.send.max = row.send.iss)
    (wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (retry : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (hold : row.ecn.timer_hold = true) : TickEcnRelease row eff := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have slotInv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows nb due selected
  have noFlight : row.send.una = row.send.max :=
    ((slotInv.syn_una_iss_sync four).1 (.inr state)).trans maxIss.symm
  obtain ⟨_, _, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  have idleFar := (synRecv_unsent_idle_far nb selected matched state noFlight).1
  refine ⟨?_, ⟨wake.1, wake.2⟩, ?_, ?_, ?_, hold⟩
  · intro tw
    rw [state] at tw
    exact conn.State.noConfusion tw.1
  · rw [idleFar]
    exact fun timeout => (Nat.lt_irrefl _) timeout.2
  · exact retry
  · rw [noFlight]
    exact Nat.lt_irrefl _

/-- The SYN retry reaches R2 exactly when the selected row already has at least
three retries and its SYN retry origin is at least 180 seconds old. -/
theorem synRecv_r2_hit_iff {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rows : RowsInv mem laws config key s cs l)
    (selected : SlotSome mem s slot row) (state : row.state = .SynReceived) :
    RtoR2Hit row eff ↔
      3 ≤ row.retrans.retransmissions.val ∧ row.retrans.una_since.val + 180000 ≤ eff.val := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  have unaIss := (rows.syn_una_iss_sync slot row selected four).1 (.inr state)
  have limit := rows.retrans_limits_wf slot row selected
  have finiteLimit : (180000#u64).val < seq.FAR.val := by
    rw [TcpLayerTopTimersTickRow.seq_FAR_nat]
    change 180000 < 18446744073709551615
    omega
  have threshold : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
  have nowBound := TcpLayerTopTimersTickRow.u64_val_le_far eff
  have count (finite : row.retrans.una_since.val < seq.FAR.val) :
      (TcpLayerTopTimersTickRto.rtoExpiryCount row).val =
        min 255 (row.retrans.retransmissions.val + 1) := by
    rw [TcpLayerTopTimersTickRto.rtoExpiryCount_of_eligible row
      (by simpa [unaIss] using finite) (by simp [unaIss])]
    have cap : UScalar.max UScalarTy.U8 = 255 :=
      UScalar.max_UScalarTy_U8_eq.trans U8.max_eq
    have one : (1#u8).val = 1 := rfl
    rw [core.num.U8.saturating_add_val_eq, cap, one]
  unfold RtoR2Hit
  simp only [unaIss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, limit, threshold, finiteLimit, true_and, ne_self_iff_false, false_and,
    not_false_eq_true, and_true]
  change (row.retrans.una_since.val < seq.FAR.val ∧
      3 < (TcpLayerTopTimersTickRto.rtoExpiryCount row).val ∧
      180000 ≤ eff.val - row.retrans.una_since.val) ↔ _
  constructor
  · rintro ⟨finite, retry, elapsed⟩
    rw [count finite] at retry
    omega
  · rintro ⟨retry, elapsed⟩
    have finite : row.retrans.una_since.val < seq.FAR.val := by omega
    exact ⟨finite, by rw [count finite]; omega, by omega⟩

private theorem synRecv_deferred_expiry_of_reached {Bf Rn : Type}
    {row : conn.Conn Bf Rn} {eff : U64}
    (reached : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (notPacingOnly : ¬ (row.ecn.timer_hold = true ∧
      (row.retrans.first_handoff = .None ∨
        (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row eff)))) :
    (row.ecn.timer_hold = false ∧
      row.timers.retransmit.val ≤ eff.val ∧
      row.timers.retransmit.val < seq.FAR.val) ∨
    (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
      DeferredDeadlineDue row eff ∧
      row.timers.retransmit.val ≤ eff.val ∧
      row.timers.retransmit.val < seq.FAR.val) := by
  by_cases hold : row.ecn.timer_hold = true
  · cases marker : row.retrans.first_handoff with
    | None => exact (notPacingOnly ⟨hold, .inl marker⟩).elim
    | Deferred => exact .inr ⟨hold, rfl, Classical.byContradiction (fun future =>
        notPacingOnly ⟨hold, .inr ⟨marker, future⟩⟩), reached⟩
  · exact .inl ⟨Bool.eq_false_iff.mpr hold, reached⟩

private theorem synRecv_unsent_user_timeout_far {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key s cs l) (nb : NotBeforeInv mem laws s cs l)
    (selected : SlotSome mem s slot row) (state : row.state = .SynReceived)
    (empty : row.send.una = row.send.max) : row.user_timeout_at = seq.FAR := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows selected four
  exact (synRecv_unsent_idle_far nb selected matched state empty).1

/-- A due deferred retry below R2 keeps the selected unsent row and then
takes or offers the arrival using its actual reset queue. -/
theorem arrive_synRecv_unsent_deferred_waiting_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max now.val s.clock.val ∧
          row.timers.retransmit.val < seq.FAR) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row (effNow s now)))) ∧
        ¬ (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.una_since.val + 180000 ≤ max now.val s.clock.val)) := by
  have clock : (effNow s now).val = max now.val s.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s now
  refine arrive_synRecv_unsent_quiet_tick_plus H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick
    ⟨retry, notPacingOnly, belowR2⟩
  have reached : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val := by rwa [clock]
  have expiry := synRecv_deferred_expiry_of_reached reached notPacingOnly
  have four : HasFourTuple row.state := by rw [state]; trivial
  have empty : row.send.una = row.send.max :=
    ((rows.1.syn_una_iss_sync slot row selected four).1 (.inr state)).trans maxIss.symm
  have noTimeout : ¬ (row.user_timeout_at.val ≤ (effNow s now).val ∧
      row.user_timeout_at.val < seq.FAR.val) := by
    rw [synRecv_unsent_user_timeout_far rows.1 nb selected state empty]
    exact fun timeout => (Nat.lt_irrefl _) timeout.2
  have guard := synRecv_unsent_deferred_retry_guard rows.1 selected state maxIss wake expiry noTimeout
  have notR2 : ¬ RtoR2Hit row (effNow s now) := fun hit =>
    belowR2 (by rw [← clock]; exact (synRecv_r2_hit_iff rows.1 selected state).mp hit)
  obtain ⟨out, events, _, afterInv, _, afterRows, afterNb, _, atTick, onTimeTick⟩ :=
    synRecv_unsent_deferred_retry_tick_plus deferred rel reads rows nb due clock0
      selected state maxIss wake tick expiry noTimeout
  have stays := synRecv_unsent_after_deferred_retry rel rows.1 nb due selected state maxIss
    (by rw [clock0]; exact guard) (by rw [clock0]; exact notR2)
    (by rw [clock0]; exact tick) (by rw [clock0]; exact out) afterRows.1 afterNb
  rw [clock0] at stays
  exact ⟨out, events, afterInv, atTick, onTimeTick, stays⟩

private theorem synRecv_due_outcome_of_deferred_r2 {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    {after : Tcp M Bf Rn Rw Ow} {slot : Usize} {row : conn.Conn Bf Rn}
    {clock : U64} {closed : Bool}
    (installed : TcpLayerTopTimersTickDeferredReceipt.DeferredR2Installed mem after slot row
      clock closed) :
    ∃ current, SlotSome mem after slot current ∧ SynRecvDueTickOutcome row clock closed current ∧
      (current.state = .SynReceived → SynRecvProcArmTakenPlus) := by
  cases installed with
  | closed selected state =>
    exact ⟨_, selected, .closed _ state, fun stay => conn.State.noConfusion (state.symm.trans stay)⟩
  | listen selected state now wake port bound passive ordinary =>
    exact ⟨_, selected, .listen _ state now wake port bound passive ordinary,
      fun stay => conn.State.noConfusion (state.symm.trans stay)⟩
  | timeWait selected state now quietTw retry timeout ends quietWake quietFar =>
    exact ⟨_, selected, .timeWait _ state now quietTw retry timeout ends quietWake quietFar,
      fun stay => conn.State.noConfusion (state.symm.trans stay)⟩

/-- A due unsent SYN-RECEIVED retry at R2 uses the actual installed row for the
arrival's second lookup. A deferred origin in the old selected log justifies
control-only handling when the existing reset queue leaves the arrival offered. -/
theorem arrive_synRecv_unsent_deferred_r2_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key
      TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key
      (fun row clock => TickHeldDeferred row clock ∧ DeferredDeadlineDue row clock)) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max now.val s.clock.val ∧
          row.timers.retransmit.val < seq.FAR) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row (effNow s now)))) ∧
        3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.una_since.val + 180000 ≤ max now.val s.clock.val) := by
  have effVal : (effNow s now).val = max now.val s.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s now
  have prepareAfter {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
      (kept : TcpTopInvPlus mem laws config key after l' h) (positive : 0 < after.owed_len.val) :
      OwesPrepare (tcpTakes mem) after (effNow s now) :=
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      (effNow s now) kept.toRel positive (prepareTotal (effNow s now) kept)
  have driver := arrive_synRecv_due_selected_plus H prepare prepareAfter
    (fun row => row.send.max.val ≤ row.send.iss.val ∧
      (row.timers.retransmit.val ≤ max now.val s.clock.val ∧
        row.timers.retransmit.val < seq.FAR) ∧
      ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
        (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row (effNow s now)))) ∧
      3 ≤ row.retrans.retransmissions.val ∧
        row.retrans.una_since.val + 180000 ≤ max now.val s.clock.val)
  refine fun proto dg src dst net bytes decoded sy slot row addresses network datagram decode
    unicast syns ignore find selected state ⟨unsent, wake, reached, notPacingOnly, threshold⟩ =>
    driver ?_ proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state ⟨⟨unsent, reached, notPacingOnly, threshold⟩, wake⟩
  intro s0 cs l0 slot row _ _ _ rel reads rows nb due clock selected state wake
    ⟨unsent, reached, notPacingOnly, threshold⟩
  have reached' : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val := by rwa [effVal]
  have expiry := synRecv_deferred_expiry_of_reached reached' notPacingOnly
  have four : HasFourTuple row.state := by rw [state]; trivial
  have maxIss : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have wf := (rows.1.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
    have iss := wf.2.1
    have next := wf.2.2.1
    have max := wf.2.2.2.1
    omega
  have empty : row.send.una = row.send.max :=
    ((rows.1.syn_una_iss_sync slot row selected four).1 (.inr state)).trans maxIss.symm
  have noTimeout : ¬ (row.user_timeout_at.val ≤ (effNow s now).val ∧
      row.user_timeout_at.val < seq.FAR.val) := by
    rw [synRecv_unsent_user_timeout_far rows.1 nb selected state empty]
    exact fun timeout => (Nat.lt_irrefl _) timeout.2
  have guard := synRecv_unsent_deferred_retry_guard rows.1 selected state maxIss wake expiry noTimeout
  have hit := (synRecv_r2_hit_iff (eff := effNow s now) rows.1 selected state).mpr
    (by rwa [effVal])
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows.1 nb due
    selected
  obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 (effNow s now) inv selected
      (.inl ⟨wake.1, wake.2⟩)
  have nativeTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after) := by
    rwa [clock]
  have result : TickRowOut mem laws config key s0 l0 h slot row s0.clock closed after ∧
      TcpLayerTopRowsInvPlusPrepare.TickRowRecordsPlus laws config key after cs l0 h
        (slotRecordId slot row) s0.clock ∧
      TcpLayerTopTimersTickDeferredReceipt.DeferredR2Installed mem after slot row s0.clock closed ∧
      row.retrans.first_handoff = .Deferred := by
    rw [← clock] at guard hit
    have receipt := guard.elim
      (fun branch => unheld s0 after cs l0 h slot row closed rel reads rows nb due
        selected branch nativeTick)
      (fun branch => heldExpiry s0 after cs l0 h slot row closed rel reads rows nb due
        selected branch nativeTick)
    exact ⟨receipt.1, receipt.2.1, receipt.2.2.1 hit, receipt.2.2.2⟩
  obtain ⟨out, keep, installed, marker⟩ := result
  obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := out
  rw [clock] at installed
  obtain ⟨current, occupied, outcome, proc⟩ := synRecv_due_outcome_of_deferred_r2 installed
  obtain ⟨events, kept, atTick, _, cs', afterReads, afterPlus, afterNB, afterDue, _, timed⟩ := keep
  have afterInv : TcpTopInvPlus mem laws config key after (l0 ++ events) h :=
    ⟨kept.kept, kept.clock_inv, kept.host_queue,
      ⟨cs', afterReads, afterPlus, afterNB, afterDue⟩, kept.no_wire_close, kept.open_first⟩
  rw [clock] at atTick timed
  exact ⟨closed, after, current, events, cs', tick, frame, occupied, afterInv, afterReads,
    afterPlus, afterNB, afterDue, atTick, timed, outcome, .inr ⟨empty, marker⟩, proc⟩

/-- An unsent SYN-RECEIVED arrival after the pacing hold releases before the retained retry. -/
theorem arrive_synRecv_unsent_held_future_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (noUnansweredEce : ∀ {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l0 : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} (clock : U64),
      TcpTopRel mem laws config key s0 l0 h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs →
      RowsInvPlus mem laws config key s0 cs l0 → SlotSome mem s0 i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TickHeldDeferred row (effNow s0 clock) → ¬ DeferredDeadlineDue row (effNow s0 clock) →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max now.val s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
        ¬ DeferredDeadlineDue row (effNow s now)) := by
  have clock : (effNow s now).val = max now.val s.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s now
  refine arrive_synRecv_unsent_quiet_tick_plus H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick
    ⟨retry, hold, handoff, future⟩
  have release := synRecv_unsent_release_of_due rel rows.1 nb due selected state maxIss wake
    (by rwa [clock]) hold
  have held : TickHeldDeferred row (effNow s now) := ⟨release, handoff⟩
  have effective : effNow s0 (effNow s now) = effNow s now := by
    change (if effNow s now > s0.clock then effNow s now else s0.clock) = effNow s now
    simp only [clock0, ite_self]
  obtain ⟨out, events, _, afterInv, _, afterRows, afterNb, _, atTick, onTimeTick, _, _⟩ :=
    synRecv_unsent_due_tick_plus rel reads rows nb due clock0 selected state maxIss wake tick
      (fun _ _ _ _ inc last =>
        noUnansweredEce (effNow s now) rel reads rows selected last
          (by rw [effective]; exact held) (by rw [effective]; exact future))
      (fun deferred _ => by
        rcases deferred with ⟨unheld, _⟩ | ⟨_, _, expired, _⟩
        · rw [hold] at unheld
          cases unheld
        · exact (future expired).elim)
  have stays := synRecv_unsent_after_ecn_release rel rows.1 nb due selected state maxIss
    (by rw [clock0]; exact release)
    (.inr ⟨handoff, by rw [clock0]; exact future⟩)
    (by rw [clock0]; exact tick) (by rw [clock0]; exact out) afterRows.1 afterNb
  rw [clock0] at stays
  exact ⟨out, events, afterInv, atTick, onTimeTick, stays⟩

/-- An unsent SYN-RECEIVED arrival after the pacing hold releases with no retained handoff. -/
theorem arrive_synRecv_unsent_paced_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max now.val s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .None) := by
  have clock : (effNow s now).val = max now.val s.clock.val :=
    TcpLayerTopTimersChosen.effNow_val s now
  refine arrive_synRecv_unsent_quiet_tick_plus H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick
    ⟨retry, hold, handoff⟩
  have release := synRecv_unsent_release_of_due rel rows.1 nb due selected state maxIss wake
    (by rwa [clock]) hold
  obtain ⟨out, events, _, afterInv, _, afterRows, afterNb, _, atTick, onTimeTick, _, _⟩ :=
    synRecv_unsent_due_tick_plus rel reads rows nb due clock0 selected state maxIss wake tick
      (fun _ deferred _ _ _ _ => by rw [handoff] at deferred; cases deferred)
      (fun deferred _ => by
        rcases deferred with ⟨unheld, _⟩ | ⟨_, retained, _, _⟩
        · rw [hold] at unheld
          cases unheld
        · rw [handoff] at retained
          cases retained)
  have stays := synRecv_unsent_after_ecn_release rel rows.1 nb due selected state maxIss
    (by rw [clock0]; exact release) (.inl handoff)
    (by rw [clock0]; exact tick) (by rw [clock0]; exact out) afterRows.1 afterNb
  rw [clock0] at stays
  exact ⟨out, events, afterInv, atTick, onTimeTick, stays⟩

/-- A due calm tick on the selected unsent SYN-RECEIVED row followed by the arrival.
The existing reset queue provides prepare progress if the arrival is refused. -/
theorem arrive_synRecv_unsent_calm_owed_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (owed : 0 < s.owed_len.val)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ (row.timers.retransmit.val ≤ max now.val s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val)) :=
  arrive_synRecv_unsent_calm_plus H (fun _ => prepare owed) prepareTotal

/-- **Full `SYN-RECEIVED` Phase 1 arrival over `TcpTopInvPlus`:** wires
`connected_synRecv_of_routes_of_tcpTopInvPlus`, `synRecv_unsent_route_plus`,
`synRecv_due_arrive_plus`, and `synRecv_crossingOffers_of_match` — eliminating
`rowReads`, `synRecvUnsentFresh`, `twStay`, `hco`, `hnc`, and `SYN-RECEIVED`
`hchallenge` completely. -/
theorem connected_synRecv_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsentDue : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (dueInputs : SynRecvDuePlusInputs mem laws config key s l h now)
    (awaited : SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (hproc : SynRecvProcArm) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hdue := synRecv_due_arrive_plus H prepare unsentDue dueInputs
  exact TcpLayerTopChallengeWire.connected_synRecv_of_routes_of_tcpTopInvPlus H prepare
    (synRecv_unsent_route_plus H prepare hdue)
    hdue
    awaited
    (fun _ _ _ hsr _ _ _ _ _ hm => synRecv_crossingOffers_of_match hsr hm)
    hproc

/-- **Drop-in `TcpTopInvPlus` replacement for
`TcpLayerTopAssemblyDischarges.connected_synRecv_live_of_rowReads`:**
wires `SynRecvGoInputs` (`synRecvGoStep_of` + `synRecvGoStepSyn_discharge`)
and `PrepareTotal` directly into `connected_synRecv_plus`, eliminating the
global `rowReads` assumption and `synRecvDueTwStay`. -/
theorem connected_synRecv_plus_of_go {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived → row.send.iss.val < row.send.max.val →
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now))
    (savedTwRecords : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn)
      (sv : conn.Incarnation) (pre : List (Inc Msg)) (prev inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived →
      row.reopen.from_tw = true → row.reopen.saved = some sv →
      cs (slotRecordId slot row) = pre ++ [prev, inc] →
      SavedTwRecords sv prev row.now.val)
    (synRecvUnsentDue : SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (synRecvAwaited : SynRecvRoute mem laws config key s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (synRecvDueTwOrdinary : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      TcpTopInvPlus mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current
        (if effNow s now > after.clock then effNow s now else after.clock) = false →
      ¬ (current.user_timeout_at.val < seq.FAR.val ∧
        current.user_timeout_at.val ≤
          (if effNow s now > after.clock then effNow s now else after.clock).val) →
      DestinationUnicast b →
      current.incarnation.timers.retransmit = seq.FAR →
      (∀ cs1 inc1, ActiveRowInc mem laws after cs1 l' slot current inc1 →
        current.settings.offer_timestamps =
          tsOfferSetting inc1.agreed (entries inc1.log) inc1.start.isReopened) →
      (∀ cs1 inc1 c' rx clk, ActiveRowInc mem laws after cs1 l' slot current inc1 →
        TcpLayerTopCloseArriveTwClassify.TwStayRel current c' clk inc1 rx →
        TcpLayerTopCloseArriveTimeWait.TwStayOpen current c' inc1 rx) →
      (∀ decoded seg,
        (∃ proto dg src dst net bytes sy,
          b = .Upward (.Transport proto dg) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
          network_of src dst = ok (some net) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
          arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
          syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
          Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
            ok (some slot)) →
        TcpLayerTopCloseArriveSpec.reopenTwScope current seg = false) →
      ArriveObl mem laws config key after l' h (effNow s now) b)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now H.toRel pos (prepareTotal now H)
  have hgo : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep :=
    TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of synRecvGoInputs
      synRecvGoStepSyn_discharge
  exact connected_synRecv_plus H hprep synRecvUnsentDue
    { tickInputs := tickInputs
      savedTwRecords := savedTwRecords
      prepareAfter := fun H_after pos =>
        TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
          (effNow s now) H_after.toRel pos (prepareTotal (effNow s now) H_after)
      twOrdinary := synRecvDueTwOrdinary
      hprocTaken := synRecvProcArmTakenPlus_of_go hgo }
    synRecvAwaited
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go hgo)

#print axioms tcpTopInvPlus_of_rowsEquiv
#print axioms synRecv_crossingOffers_of_match
#print axioms synRecv_crossingTaken_of_rowsInvPlus
#print axioms synRecv_challenge_of_rowsInvPlus
#print axioms synRecv_unsent_fresh_of_rowsInvPlus
#print axioms synRecv_unsent_fresh_of_plus
#print axioms twStay_of_recordsInv
#print axioms twStay_of_plus
#print axioms rowRecords_synRecv_calm_tick
#print axioms lastRecords_synRecv_calm_tick
#print axioms synRecv_established_false
#print axioms rowRecords_synRecv_rto_backoff
#print axioms savedTwRecords_of_reopen
#print axioms savedTwRecords_of_rowsInvPlus
#print axioms rowRecords_restore_time_wait
#print axioms rowRecords_synRecv_ecn_release
#print axioms synRecv_due_tick_plus
#print axioms synRecv_unsent_idle_far
#print axioms synRecv_unsent_after_ecn_release
#print axioms synRecv_unsent_after_deferred_retry
#print axioms synRecv_unsent_deferred_retry_tick_plus
#print axioms synRecv_r2_hit_iff
#print axioms arrive_synRecv_unsent_deferred_waiting_plus
#print axioms arrive_synRecv_unsent_deferred_r2_plus
#print axioms synRecv_unsent_due_tick_plus
#print axioms synRecvTickInputs_of_synRecv_residual
#print axioms synRecvTickInputs_of_residual
#print axioms synRecvGoStepSyn_discharge
#print axioms synRecvProcArmTaken_of_go
#print axioms synRecvProcArmTakenPlus_of_taken
#print axioms synRecvProcArmTakenPlus_of_go
#print axioms synRecv_of_outcome_taken_plus
#print axioms twOrdinary_of_twChallenge
#print axioms arrive_synRecv_due_sent_plus
#print axioms synRecv_due_arrive_plus
#print axioms synRecv_unsent_quiet_route_plus
#print axioms synRecv_unsent_route_plus
#print axioms connected_synRecv_plus
#print axioms connected_synRecv_plus_of_go

end TcpLayerTopHandshakeSynRecvDuePlus
