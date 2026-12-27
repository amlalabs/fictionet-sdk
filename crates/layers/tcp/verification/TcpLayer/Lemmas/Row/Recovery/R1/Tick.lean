import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rto
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-!
# The R1 facts of a row across the native retransmission timeout

`R1Row.rto` reads `R1Row.backoff`'s burst facts off the native timeout: the entries it logs
(`rtoEntries`: negative advice when `rtoR1Hit`, the report when `rtoR1Report`), its count
(`rtoExpiryCount`) against the spec's count after the expiry, and its `r1_advised` mark. An
expiry the native does not count (probe clock off, or probes answered) had no count before
(`R1Clock`), so it reaches no R1.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerTopTimersTickRtoCond (rtoR1Hit rtoR1Report rtoEntries rtoR1Hit_iff rtoSince rtoZwp
  rtoSyn rtoCong)
open TcpLayerTopTimersTickRtoShape (RtoR1Due rtoProbe)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowRecovery

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- An expiry the native does not count keeps the count. -/
theorem rtoExpiryCount_of_stopped (row : conn.Conn Bf Rn) (acked : row.send.una ≠ row.send.iss)
    (zero : row.send.window = 0#u64)
    (stopped : row.retrans.probe_since = seq.FAR ∨ row.probe_answered = .Yes) :
    rtoExpiryCount row = row.retrans.retransmissions := by
  unfold rtoExpiryCount
  rcases stopped with far | yes
  · simp [acked, zero, far, UScalar.lt_equiv]
  · have yes' : row.incarnation.probe_answered = .Yes := yes
    simp [acked, zero, yes']

/-- R1 is hit natively once the count after the expiry reaches three with the probes
unanswered. -/
theorem rtoR1Hit_of_count (row : conn.Conn Bf Rn) (now : U64) (clock : R1Clock row)
    (four : HasFourTuple row.state)
    (running : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred)
    (finite : row.retrans.retry_since.val < seq.FAR.val)
    (cnt : 3 ≤ (rtoExpiryCount row).val)
    (unanswered : ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.probe_answered = conn.Answered.Yes)) :
    rtoR1Hit row now = true := by
  rw [rtoR1Hit_iff]
  have hR1 : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  refine ⟨?_, by rw [hR1]; exact cnt, unanswered⟩
  by_cases acked : row.send.una = row.send.iss
  · have e : rtoSince row = row.retrans.retry_since := by
      simp [rtoSince, rtoZwp, rtoSyn, acked]
    rw [e]; exact finite
  · by_cases zero : row.send.window = 0#u64
    · have ne : row.retrans.probe_since ≠ seq.FAR := by
        intro far
        have c0 := clock four running acked zero (Or.inl far)
        rw [rtoExpiryCount_of_stopped row acked zero (Or.inl far)] at cnt
        omega
      have e : rtoSince row = row.retrans.probe_since := by
        simp [rtoSince, rtoZwp, rtoSyn, acked, zero]
      rw [e]
      exact (TcpLayerTopTimersTickDeferredReceipt.u64_lt_far_iff _).mpr ne
    · have e : rtoSince row = row.retrans.retry_since := by
        simp [rtoSince, rtoZwp, rtoSyn, acked, zero]
      rw [e]; exact finite

/-- **The R1 facts across a retransmission timeout** of a running stall whose backoff logs
`backoffTail` with the R1 advice bit `na` (R1 hit natively) and report bit `rep` (hit, not yet
reported in the stall, reports on). -/
theorem R1Row.rto_with {l : List (CallsEv Msg)} {nm : Nat} {r row : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {now : U64} {cong : Option CongestionVars} {cr na rep : Bool}
    (h : R1Row r inc) (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (notTw : r.state ≠ .TimeWait)
    (four' : HasFourTuple row.state → HasFourTuple r.state)
    (running : r.send.una.val < r.send.max.val ∨ r.retrans.first_handoff = .Deferred)
    (hpos : earliestRtoPosition inc.agreed (entries inc.log) = some (r1Pos r))
    (finite : r.retrans.retry_since.val < seq.FAR.val)
    (una : row.send.una = r.send.una) (iss : row.send.iss = r.send.iss)
    (window : row.send.window = r.send.window)
    (answered : row.probe_answered = r.probe_answered)
    (probeSince : row.retrans.probe_since = r.retrans.probe_since)
    (settings : row.settings.reports = r.settings.reports)
    (count' : row.retrans.retransmissions = rtoExpiryCount r)
    (count : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (r1Pos r)) U8.max)
    (advised : row.retrans.r1_advised = true ↔ r.retrans.r1_advised = true ∨ RtoR1Due r now)
    (guard' : (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
      row.send.una.val ≤ row.congestion.recover.val ∧ row.congestion.recovery ≠ .Fast)
    (agreed : inc'.agreed = inc.agreed)
    (ent : entries inc'.log =
      entries inc.log ++ .timerExpired now.val :: backoffTail now.val cong cr na rep)
    (hna : na = rtoR1Hit r now)
    (hrep : rtoR1Hit r now = true → r.retrans.r1_advised = false → r.settings.reports = .On →
      rep = true) :
    R1Row row inc' := by
  have max255 : (U8.max : Nat) = 255 := by scalar_tac
  have hR1 : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  have switch := hrm.settings_sync.2.2.2.2.2.2.1
  have answeredIff := (hrm.alive_sync four).2.2.1 notTw
  have stopsCount : (r.send.una ≠ r.send.iss ∧ r.send.window = 0#u64 ∧
      r.probe_answered = conn.Answered.Yes) →
      ¬ 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (r1Pos r) := by
    intro z cnt
    have c0 := h.clock four running z.1 z.2.1 (Or.inr z.2.2)
    rw [rtoExpiryCount_of_stopped r z.1 z.2.1 (Or.inr z.2.2)] at count
    omega
  have hitOf : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (r1Pos r) →
      ¬ (r.send.una ≠ r.send.iss ∧ r.send.window = 0#u64 ∧
        r.probe_answered = conn.Answered.Yes) → rtoR1Hit r now = true :=
    fun cnt un => rtoR1Hit_of_count r now h.clock four running finite (by omega) un
  have reportOf : rtoR1Hit r now = true → r.retrans.r1_advised ≠ true →
      r.settings.reports = .On →
      ∃ t', Entry.report t' .excessiveRetransmission ∈
        backoffTail now.val cong cr na rep := by
    intro hit fresh on'
    have fresh' : r.retrans.r1_advised = false := Bool.eq_false_iff.mpr fresh
    have rep' : rep = true := hrep hit fresh' on'
    exact ⟨now.val, by simp [backoffTail, rep']⟩
  refine h.backoff four' una agreed ent (backoffTail_quiet _ _ _ _ _) hpos running
    (fun _ run' _ => guard' run') ?_ ?_ ?_ ?_ ?_ ?_
  · intro f run' acked zero stopped
    rw [una, iss] at acked
    rw [window] at zero
    rw [probeSince, answered] at stopped
    rw [count', rtoExpiryCount_of_stopped r acked zero stopped]
    exact h.clock four running acked zero stopped
  · intro cnt pa
    have hit := hitOf cnt (fun z => by
      have yes := answeredIff.mp ⟨z.2.1, z.2.2⟩
      rw [pa] at yes
      cases yes)
    exact ⟨now.val, by simp [backoffTail, hna, hit]⟩
  · intro on
    rw [on] at switch
    cases hs : r.settings.reports <;> simp [hs] at switch ⊢
  · intro on
    rw [← settings]; exact on
  · intro cnt on
    by_cases old : r.retrans.r1_advised = true
    · exact Or.inl old
    · exact Or.inr (reportOf (hitOf cnt (fun z => stopsCount z cnt)) old on)
  · intro adv on
    by_cases old : r.retrans.r1_advised = true
    · exact Or.inl old
    · have due := (advised.mp adv).resolve_left old
      have hit : rtoR1Hit r now = true := (rtoR1Hit_iff r now).mpr due
      have cnt : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
          (r1Pos r) := by
        have := due.2.1
        omega
      exact Or.inr ⟨cnt, reportOf hit old on⟩

/-- **The R1 facts across the native retransmission timeout** of a running stall. -/
theorem R1Row.rto {l : List (CallsEv Msg)} {nm : Nat} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {c' : congestion.Congestion}
    (h : R1Row r inc) (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (notTw : r.state ≠ .TimeWait)
    (four' : HasFourTuple row.state → HasFourTuple r.state)
    (running : r.send.una.val < r.send.max.val ∨ r.retrans.first_handoff = .Deferred)
    (hpos : earliestRtoPosition inc.agreed (entries inc.log) = some (r1Pos r))
    (finite : r.retrans.retry_since.val < seq.FAR.val)
    (una : row.send.una = r.send.una) (iss : row.send.iss = r.send.iss)
    (window : row.send.window = r.send.window)
    (answered : row.probe_answered = r.probe_answered)
    (probeSince : row.retrans.probe_since = r.retrans.probe_since)
    (settings : row.settings.reports = r.settings.reports)
    (count' : row.retrans.retransmissions = rtoExpiryCount r)
    (count : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (r1Pos r)) U8.max)
    (advised : row.retrans.r1_advised = true ↔ r.retrans.r1_advised = true ∨ RtoR1Due r now)
    (guard' : (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
      row.send.una.val ≤ row.congestion.recover.val ∧ row.congestion.recovery ≠ .Fast) :
    R1Row row (Inc.appendOwn inc ((rtoEntries inc r c' now).map Ev.entry)) := by
  have ent : entries (Inc.appendOwn inc ((rtoEntries inc r c' now).map Ev.entry)).log =
      entries inc.log ++ .timerExpired now.val ::
        backoffTail now.val (rtoCong inc r c') (!rtoProbe r && ectEver inc.proto)
          (rtoR1Hit r now) (rtoR1Report r now) := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
    show _ ++ rtoBackoffEntries _ _ _ _ _ = _
    rw [backoff_shape]
  exact h.rto_with hrm four notTw four' running hpos finite una iss window answered probeSince
    settings count' count advised guard' rfl ent rfl
    (fun hit fresh on' => by simp [rtoR1Report, hit, fresh, on'])

/-- **The R1 facts across the tick's retransmission backoff** with data outstanding
(`TickRtoBackoff`), from the slot's invariant and the backoff's count. -/
theorem R1Row.tick_rto {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {clk : U64} {ro ao : Bool}
    {slot : Usize} {row row1 : conn.Conn Bf Rn} {inc : Inc Msg} {lcfg : LocalConfig}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecovery row inc)
    (hbr : TcpLayerTopTimersTickRtoShape.TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : TcpLayerTopTimersTickRtoOk.BackoffRetry lcfg inc row clk) :
    R1Row row1 (Inc.appendOwn inc ((rtoEntries inc row row1.congestion clk).map Ev.entry)) := by
  obtain ⟨backoffValues, backoffRun⟩ :=
    TcpLayerTopTimersTickRtoShape.tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  have four := backoffRun.four_tuple
  have probeSince := backoffRun.effects.probe_since
  have advised := backoffRun.effects.r1_advised
  have hcong := backoffRun.effects.congestion
  have fields := backoffRun.effects.host
  have kept := backoffRun.effects.preserved
  have flight : row.send.una.val < row.send.max.val := hbr.outstanding
  have timer := hbr.retransmit_due
  have notTw : row.state ≠ .TimeWait := fun tw => by
    rw [matched.tw_una_max tw] at flight
    exact Nat.lt_irrefl _ flight
  have una : row1.send.una = row.send.una := kept .sendUna (by decide)
  have finite : row.retrans.retry_since.val < seq.FAR.val := by
    apply (TcpLayerTopTimersTickDeferredReceipt.u64_lt_far_iff _).mpr
    intro far
    have stopped := old.una_since_far four (Or.inl flight) far
    rw [stopped] at timer
    exact Nat.lt_irrefl _ timer.2
  refine old.r1.rto matched four notTw (fun _ => four) (Or.inl flight)
    (old.retrans_origin_sync four flight).1 finite una (kept .sendIss (by decide))
    (kept .sendWindow (by decide)) (kept .probeAnswered (by decide)) probeSince
    (kept .reportsEnabled (by decide)) fields.counted_expiry retry.1 advised (fun _ => ?_)
  have recover := hcong.2.2.1
  rw [una]
  exact ⟨by omega, hcong.not_fast⟩

#print axioms R1Row.tick_rto
#print axioms R1Row.rto

end TcpLayerTopRowRecovery
