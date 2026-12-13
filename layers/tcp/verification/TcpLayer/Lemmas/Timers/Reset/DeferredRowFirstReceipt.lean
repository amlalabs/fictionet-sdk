import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset.DeferredRowRel
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersDeferred (rmi_with deferred_bit_iff u8_bne_zero_iff)
open TcpLayerTopTimersChosen (deferRow deferred_chosen_reset deferred_chosen_row)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock clockAt clockAt_val)
open TcpLayerTopRecoverable (onTime_of_rel_same_host ackDeferredBelow_append_right)
open TcpLayerTopTimersTickReads (extendMany extendMany_log)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Deferred

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The selected first lower callback writes its row and records the same
retry position, clock and count in the last host incarnation. -/
theorem deferred_row_first_receipt {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} {pre : List (Inc Msg)} (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc)
    (last : cs (slotRecordId at_ row) = pre ++ [inc])
    (selected : s.prepared = .Row at_)
    (four : HasFourTuple row.state)
    (issUna : row.send.iss.val ≤ row.send.una.val)
    (preparedClock : (effNow s now).val ≤ row.now.val)
    (sameClock : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (hdtw : TcpLayerTopInv.DeferredTwLive (effNow s now) row)
    (ready : TcpLayerTopTimersChosen.canArmDeferredFirst row s.built.plan = true)
    (fresh : deferredRtoOrigin inc.agreed (entries inc.log) = none) :
    let tick := effNow s now
    let nm := slotRecordId at_ row
    let y := UInt32.ofNat s.built.plan.seq.val
    let syn := decide (row.send.una = row.send.iss)
    let entry : Entry Msg := .lowerDeferred tick.val y syn
    let afterHistory := entries inc.log ++ [entry]
    let callback : CallsEv Msg := .deferred tick.val nm
    let event := TcpLayerTopTimersChosen.firstDeferredEvent at_ row s.built.plan tick
    let afterLog := l ++ [callback, event]
    ∃ s' armed,
      (tcpTakes mem).LayerInst.deferred s now = ok s' ∧
      SlotSome mem s' at_ (deferRow armed) ∧ s'.clock = tick ∧
      Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading afterLog h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog afterLog)
        (TcpLayerTopTimersTickReads.csAppend cs nm pre inc [.entry entry]) (tcpCookieTags cookieKey) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed afterHistory inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
      earliestRtoPosition inc.agreed afterHistory = some (UInt32.ofNat armed.send.una.val) ∧
      ordinaryRtoStallSince inc.agreed afterHistory y = some armed.retrans.retry_since.val ∧
      armed.retrans.retransmissions.val = min (retransmissionTimeouts inc.agreed afterHistory y) U8.max := by
  dsimp only
  obtain ⟨slot, live, lastSelected, matched⟩ := active
  let tick := effNow s now
  let nm := slotRecordId at_ row
  let callback : CallsEv Msg := .deferred tick.val nm
  let mid := l ++ [callback]
  let y := UInt32.ofNat s.built.plan.seq.val
  let syn := decide (row.send.una = row.send.iss)
  let entry : Entry Msg := .lowerDeferred tick.val y syn
  obtain ⟨s', es, run, retained, _, _, log, nowEq, armed, arm, written⟩ :=
    deferred_row_rel now at_ row rel selected slot live preparedClock sameClock hdtw
  subst es
  change s'.clock = tick at nowEq
  have sameHost : toHostLog mid = toHostLog l := by
    unfold mid
    rw [toHostLog_append]
    exact List.append_nil _
  have retained' : TcpTopRel mem laws config key cookieKey deviceMtu s' mid h := retained
  have names : nm ∈ names (toHostLog mid) := by rw [sameHost]; exact matched.in_names
  have reads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog mid) cs (tcpCookieTags cookieKey) := by rw [sameHost]; exact reads
  have calls : ∀ ev ∈ mid, ∀ t, ev.time = some t → t ≤ tick.val := by
    rw [← nowEq]
    exact calls_time_le_clock retained'.clock_inv
  have host : ∀ ev ∈ toHostLog mid, ∀ t, ev.time = some t → t ≤ tick.val := by
    rw [← nowEq]
    exact retained'.clock_inv.host_time_le
  have logged := TcpLayerTopRecoverable.entries_time_le_of_hostReads reads' host names inc
    (List.mem_of_getLast? lastSelected)
  have guards := ready
  simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at guards
  have flight : row.send.max = row.send.una := by tauto
  have empty : earliestOutstanding inc.agreed inc.proto = none := by
    rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna
      (by rw [flight]) (by rw [flight]; simp), flight, ite_eq_right (Nat.lt_irrefl _)]
  obtain ⟨kept, record, pending, _⟩ :=
    TcpLayerTopTimersTickReads.kept_append_firstDeferred retained'.kept reads' names last
      tick.val y syn calls host logged matched.not_ended matched.no_pending_obl empty fresh
      (by obtain ⟨_, _, rows, _, _⟩ := retained'.witness; exact rows.handOffs_complete)
  have sameEvent : TcpLayerTopTimersChosen.firstDeferredEvent at_ row s.built.plan (effNow s now) =
      .host (.conn nm ⟨some inc.pair, none, .entry entry⟩) := by
    unfold TcpLayerTopTimersChosen.firstDeferredEvent
    rw [← matched.pair_eq four]
  have history : entries (extendMany inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [extendMany_log, TcpLayerTopDataRfc.entries_snoc_entry]
  change NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries (extendMany inc [.entry entry]).log) inc.start.isReopened
    ((extendMany inc [.entry entry]).own.any Ev.isRebuilt) at pending
  rw [history] at pending
  obtain ⟨position, clock, count, _⟩ :=
    TcpLayerTopTimersRtoRfc.arm_deferred_first_trace_count _ _ _ _ row armed s.built.plan tick
      inc.agreed (entries inc.log) ready arm empty fresh
  have send := (TcpLayerTopTimersChosen.arm_deferred_first_send_frame _ _ _ _ row armed
    s.built.plan tick arm).1
  have synKept : decide (armed.incarnation.send.una = armed.incarnation.send.iss) = syn := by
    rw [send]
  simp only [synKept] at position clock count
  refine ⟨s', armed, run, written, nowEq, ?_, ?_, (by exact_flag pending), position, clock, count⟩
  · rw [sameEvent]
    simpa only [mid, callback, List.append_assoc, List.cons_append, List.nil_append] using kept
  · rw [sameEvent]
    simpa only [mid, callback, List.append_assoc, List.cons_append, List.nil_append] using record

end Deferred
end TcpLayerTopTimersReset
