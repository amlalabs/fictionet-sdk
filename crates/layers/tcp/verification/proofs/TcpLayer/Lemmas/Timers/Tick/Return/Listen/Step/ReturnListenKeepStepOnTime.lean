import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.Row.ExpiryAfterSend
import TcpLayer.Lemmas.Timers.Tick.Row.Unexpired
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.EndNextStepListenCm
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Data.General.Go.React.Cong.NoPending
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Frame.Re.RelOfSlotReincarnateWithRecords
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Events
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnate
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Return.Rfc
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame)
open TcpLayerTopTimersTickReads (tickTag)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickReturnListenStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! # Phase 4 (`TcpLayerTopTimersTickReturnListenStep`): an R2 return to LISTEN keeps `TcpTopRel`

RFC 9293 section 3.10.7.4: a passively opened SYN-RECEIVED connection whose SYN,ACK went
unacknowledged until R2 returns to LISTEN. `Conn::tick` puts the row back in LISTEN
(`listen_again` of the row with the R1 marks, `listenRow`), and the row stays in LISTEN
beside any other listener on the port. The record's log
ends with the R1 negative advice, the R1 report when fresh, the expiry and the deletion
`toListenTimeout`; its next log is `listenAfter inc`.

`return_listen_keep_step`: the host with the LISTEN row written back and the report and advice
flags raised keeps `TcpTopRel` with the log grown by those events (Frame D,
`TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate`), all at the host clock and all the
host's own.

`listen_record`: the record's last log, the LISTEN log it carries back, and the log the
return ends.

SYN transmission chronology is derived from the row relation. The R1 marks' cold mask is taken with its soundness for the LISTEN row (`hcold`), which `retransmit_timeout`'s
COLD_RX mark gives.
-/

/-- The row an R2 return leaves in LISTEN: `passive_back_to_listen` of `rowI`
with the R1 marks. -/
abbrev listenOf (rowI : conn.Conn Bf Rn) (rs : conn.ReopenState) (cm : U8) : conn.Conn Bf Rn :=
  listenRow { (clearLimitedTransmit rowI) with
    incarnation.retrans := { rowI.retrans with
      retransmissions := rtoExpiryCount rowI, r1_advised := true, negative_advice_owed := true },
    reports := TcpLayerPassiveBackToListen.abandonedReports (r1Reports rowI)
      (UScalar.cast .U64 rowI.send_buffer.len),
    incarnation.cold_mask := cm } rs

/-- The abandoned-SEND total reported on a passive R2 return to LISTEN, when
SEND had octets queued. -/
def passiveReturnAbandon (row : conn.Conn Bf Rn) : Option Nat :=
  if 0 < row.send_buffer.len.val then
    some (core.num.U64.saturating_add row.reports.abandoned
      (UScalar.cast .U64 row.send_buffer.len)).val
  else none

/-- The call events of an R2 return (TIME-WAIT restore) of the row `row` in slot `at_` at `now`. -/
abbrev retEvs (at_ : Usize) (row : conn.Conn Bf Rn) (now : U64) (fresh : Bool) :
    List (CallsEv Msg) :=
  (retAll now.val fresh).map (closeEv (slotRecordId at_ row) (endsToPair row.ends))

/-- The call events of a passive R2 return to LISTEN of `row` in slot `at_` at `now`. -/
abbrev retListenEvs (at_ : Usize) (row : conn.Conn Bf Rn) (now : U64) (fresh : Bool) :
    List (CallsEv Msg) :=
  (TcpLayerTopTimersTickReturnEnded.retListenAll now.val fresh (passiveReturnAbandon row)).map
    (closeEv (slotRecordId at_ row) (endsToPair row.ends))

/-- The timeout names the same record that the passive timer returns to LISTEN. -/
theorem retListenEvs_timeout {Bf Rn : Type} (at_ : Usize) (row : conn.Conn Bf Rn) (now : U64) (fresh : Bool) :
    ∃ tag, CallsEv.host (.conn (slotRecordId at_ row) tag) ∈ retListenEvs at_ row now fresh ∧
      tag.ev = .entry (.wire (.closed now.val .toListenTimeout)) := by
  refine ⟨tickTag (endsToPair row.ends) (closedTL now.val), List.mem_map.mpr ⟨closedTL now.val, ?_, rfl⟩, rfl⟩
  simp [TcpLayerTopTimersTickReturnEnded.retListenAll, retAll]

/-- The selected SYN retry's native clock and saturated count agree with
the current incarnation before processing the due expiry. -/
def SynRetryMatches {cs : Nat → List (Inc Msg)} (at_ : Usize) (row : conn.Conn Bf Rn) : Prop :=
  ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
    let position := UInt32.ofNat row.send.una.val
    let history := entries inc.log
    ordinaryRtoStallSince inc.agreed history position = some row.retrans.retry_since.val ∧
    row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed history position) U8.max ∧
    (row.state = .SynReceived → row.send.max.val ≤ row.send.iss.val + 1)

/-- Append any abandoned-SEND report after the R2 return-to-LISTEN close entry. -/
theorem return_listen_trace_with_abandoned {config : RowPlaces} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network} {t : Nat} {fresh : Bool}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (hst : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (htimes : ∀ e ∈ entries inc.log, e.time ≤ t)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (htr' : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log ++ retAll t fresh) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ retAll t fresh) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
      tcpEndpointConfig inc.agreed
      (entries inc.log ++ TcpLayerTopTimersTickReturnEnded.retListenAll t fresh (passiveReturnAbandon row))
      inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ TcpLayerTopTimersTickReturnEnded.retListenAll t fresh (passiveReturnAbandon row))
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  let before := entries inc.log ++ retAll t fresh
  by_cases pos : 0 < row.send_buffer.len.val
  · let amt := core.num.U64.saturating_add row.reports.abandoned
      (UScalar.cast .U64 row.send_buffer.len)
    have hab : passiveReturnAbandon row = some amt.val := by
      simp [passiveReturnAbandon, pos, amt]
    have htrEq : entries inc.log ++ TcpLayerTopTimersTickReturnEnded.retListenAll t fresh
        (passiveReturnAbandon row) = before ++ [.report t (.abandoned amt.val)] := by
      simp [TcpLayerTopTimersTickReturnEnded.retListenAll, hab, before, List.append_assoc]
    have hlen : before.length = (entries inc.log).length + (retEntries t fresh).length + 1 := by
      simp [before, retAll, Nat.add_assoc]
    let j := (entries inc.log).length + (retEntries t fresh).length
    have hatClose : before[j]? = some (.wire (.closed t .toListenTimeout)) := by
      have h1 : before = (entries inc.log ++ retEntries t fresh) ++ [closedTL t] := by
        simp [before, retAll, List.append_assoc]
      rw [h1, List.getElem?_append_right (by simp [j])]
      simp [j, closedTL]
    have hinResp : inResponse (before ++ [.report t (.abandoned amt.val)]) j before.length = true := by
      rw [hlen]
      exact inResponse_next _ _
    have htake : before.take j = entries inc.log ++ retEntries t fresh := by
      have h1 : before = (entries inc.log ++ retEntries t fresh) ++ [closedTL t] := by
        simp [before, retAll, List.append_assoc]
      rw [h1, List.take_append_of_le_length (by simp [j])]
      simp [j]
    have hqueue : queued inc.agreed (before.take j) = row.send_buffer.len.val := by
      rw [htake, TcpLayerTopHandshakeSynRecvEndNextListenSlot.queued_append_nonSend inc.agreed
        (entries inc.log) (retEntries t fresh) (by
          intro e he
          cases fresh <;> simp [retEntries] at he <;>
            rcases he with rfl | rfl | rfl <;>
            exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)]
      exact TcpLayerTopHandshakeSynRecvEndNextListenSlot.queued_of_synRecvMax hm hst sendMax
    have htimeBefore : ∀ e ∈ before, e.time ≤ t := by
      intro e he
      rcases List.mem_append.mp he with old | extra
      · exact htimes e old
      · exact Nat.le_of_eq (TcpLayerTopTimersTickCloseLog.closeEntry_time
          (retAll_close t fresh e extra))
    have hlastNot : ∀ i, i + 1 = before.length →
        (∀ x m, before[i]? ≠ some (.received x m)) ∧
        (∀ tc cc, before[i]? = some (.wire (.closed tc cc)) →
          cc ≠ .finished ∧ cc ≠ .timeWaitDone ∧ cc ≠ .timeout) ∧
        (∀ ti ie, before[i]? ≠ some (.icmp ti ie)) ∧
        (∀ te, before[i]? ≠ some (.timerExpired te)) := by
      intro i hi
      have hiEq : i = j := by omega
      subst hiEq
      rw [hatClose]
      exact ⟨fun _ _ h => (by cases h),
        fun _ _ h => (by cases h; exact ⟨by decide, by decide, by decide⟩),
        fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    rw [htrEq]
    exact ⟨TcpLayerTopHandshakeSynRecvEndNextListenSlot.endpointTrace_abandoned_wire_report
      t amt.val j .toListenTimeout (Or.inr rfl) hatClose hinResp
      (hqueue.symm ▸ pos)
      (hqueue.symm ▸ TcpLayerTopHandshakeSynRecvEndNextListenSlot.abandoned_total_covers_queue row)
      htimeBefore hlastNot htr' hno',
      TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction
        (e := .report t (.abandoned amt.val)) hno' rfl⟩
  · have hab : passiveReturnAbandon row = none := by simp [passiveReturnAbandon, pos]
    have htrEq : entries inc.log ++ TcpLayerTopTimersTickReturnEnded.retListenAll t fresh
        (passiveReturnAbandon row) = before := by
      simp [TcpLayerTopTimersTickReturnEnded.retListenAll, hab, before]
    rw [htrEq]
    exact ⟨htr', hno'⟩

/-- **The record of a passive SYN-RECEIVED row at its R2 return.** Its last log `inc`, the
LISTEN log it carries back, and the log the return ends (`Inc.Ok`, `ClosedIncOk` after the
tick, `IncFacts`), whichever reports the R1 marks raise. -/
theorem listen_record {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64}
    {ro ao : Bool} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hold : SlotInv laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu cs l clk ro ao at_ row)
    (hclk : clk = now)
    (hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = now.val)
    (hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val)
    (onlyLogged : OnlyLogged (toHostLog l))
    (hst : row.state = .SynReceived)
    (hback : TcpLayerReturnsToListen.returnsToListen row = true)
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    ∃ pre inc net,
      cs (slotRecordId at_ row) = pre ++ [inc] ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc ∧
      network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) ∧
      inc.start ≠ .reopened ∧
      listens (listenCarried inc.agreed inc.log) = true ∧
      proj (entries (listenCarried inc.agreed inc.log)) = [] ∧
      awaitsAt (slotRecordId at_ row) (toHostLog l) =
        some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ ∧
      phase inc.agreed inc.proto ≠ .start ∧
      ∀ fresh,
        (TcpLayerTopTimersTickReturnEnded.endIncListen inc now.val fresh (passiveReturnAbandon row)).Ok
          (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
          (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
          (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) ∧
        ClosedIncOk config key cookieKey deviceMtu (l ++ retListenEvs at_ row now fresh) (slotRecordId at_ row)
          (TcpLayerTopTimersTickReturnEnded.endIncListen inc now.val fresh (passiveReturnAbandon row)) ∧
        TcpLayerTopTimersTickFrameRe.IncFacts
          (TcpLayerTopTimersTickReturnEnded.endIncListen inc now.val fresh (passiveReturnAbandon row)) := by
  set nm := slotRecordId at_ row with hnm_def
  have hop : row.opened = conn.Opened.Passive :=
    ((TcpLayerReturnsToListen.returnsToListen_iff row).mp hback).1
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hle : row.now.val ≤ now.val := by rw [← hclk]; exact hold.row_now_le
  have hF := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, b6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b22, _, _, _, _, _,
    _, b29, inc, hlast, hm, _⟩ := hF hft
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨net, hnet, _, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  have hlc := hm.syn_recv_listen_carried hst hop
  dsimp only at hlc
  obtain ⟨hnreop, hlistens, _, hprojlc, haw_l, _, _⟩ := hlc
  have huna_iss : row.send.una = row.send.iss := (hold.syn_una_iss_sync hft).1 (Or.inr hst)
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [hm.phase_eq]; simp [rowPhase, hst]
  have hntw : row.state ≠ conn.State.TimeWait := by rw [hst]; exact fun h0 => by cases h0
  have o1 := TcpLayerTopTimersTickReturnRfc.unanswered_of_syn hm hft hntw
  have o4 := TcpLayerTopTimersTickReturnRfc.ece_ok_of_retransmit_due now hm hft hntw hrt
  have hlimit := hold.retrans_limits_wf
  obtain ⟨logicalClock, preCount, synRecvMax⟩ := retry inc hlast
  have sendMax : row.send.max.val ≤ row.send.iss.val + 1 := synRecvMax hst
  have hiss : row.send.iss.val ≤ row.send.una.val := Nat.le_of_eq (congrArg UScalar.val huna_iss.symm)
  have owns := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hm hft hiss (Nat.le_of_lt hmax) (span_of_room b6)
  rw [ite_eq_left hmax] at owns
  have oldest : earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) := by
    change earliestOutstanding inc.agreed (proj (entries inc.log)) = _ at owns
    simp [earliestRtoPosition, owns]
  have finite : row.retrans.retry_since.val < seq.FAR.val := by
    simpa only [huna_iss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hr2.1
  have count := TcpLayerTopTimersRtoRfc.syn_r2_count_at_selected_expiry
    row inc.agreed (entries inc.log) now.val huna_iss
    ((TcpLayerTopTimersTickReturnRfc.synAcked_iff hm hst huna_iss hmax).mpr huna_iss)
    finite oldest logicalClock preCount hr2.2.1
  have relisten := relistens_of_passive_row hm hst
    (TcpLayerTopNoWireClose.no_wire_close_of_hostReads hR onlyLogged hnm hmem) hback
  have unacked : (sndState inc.agreed (proj (entries inc.log))).synAcked = false :=
    (TcpLayerTopTimersTickReturnRfc.synAcked_iff hm hst huna_iss hmax).mpr huna_iss
  have waits : TcpLayerTopTimersTickRow.WaitsAgree row inc :=
    ⟨fun _ => ⟨oldest, .inl (by
      rw [TcpEffect.undeliveredSince_of_syn huna_iss, ← logicalClock]
      simp [rtoStallSince, zeroWindowRegime, unacked]), preCount⟩,
      fun idle => absurd (.inl hmax) idle, fun _ => by
        rw [TcpLayerTopTimersUserTimeout.windowWaits_false_of_outstanding owns,
          TcpEffect.probing_of_una_le_iss (Nat.le_of_eq (congrArg UScalar.val huna_iss))],
      fun armed _ _ due => ⟨TcpLayerTopTimersTickRow.expiryAfterSend_of_row hm hft (Nat.le_of_eq
        (congrArg UScalar.val huna_iss.symm)) hmax.le (span_of_room b6) armed due,
        fun _ _ acked => (nomatch unacked.symm.trans acked)⟩⟩
  have hut_false := TcpLayerTopTimersTickRow.unexpired_at_retransmit hold hm hft hntw waits
    (TcpLayerTopNoWireClose.no_wire_close_of_hostReads hR onlyLogged hnm hmem) hno.1 hno.2.1 hrt
  refine ⟨pre, inc, net, hcs, hm, hnet, htr0, hnreop, hlistens, hprojlc, haw_l, hph,
    fun fresh => ?_⟩
  obtain ⟨htr', hno', _, _⟩ := TcpLayerTopTimersTickReturnRfc.return_entries_rfc now fresh
    hm hst relisten huna_iss hmax (span_of_room b6)
    hlimit o1 hut_false o4 (waits.expiry (fun far => hrt.2.ne (congrArg UScalar.val far)) _ htimes hrt.1)
    logicalClock count hr2 htr0 htimes
  have htrAb := return_listen_trace_with_abandoned hm hst sendMax htimes htr' hno'
  exact TcpLayerTopTimersTickReturnEnded.ended_record_listen (config := config)
    (p := endsToPair row.ends) hR hnm hcs (hRows.reopen_no_syn_data _ hnm)
    (hRows.listen_start_clean _ hnm) (hRows.all_syns_ws _ hnm inc hmem) hm.not_ended hlat hhost_t
    hnet htrAb.1 htrAb.2
    (fun _ => TcpLayerTopTimersTickReturnListenLog.startClean_endIncListen inc now.val fresh
      (passiveReturnAbandon row) hph hprojlc)

/-- **An R2 return to LISTEN.** -/
theorem return_listen_keep_step_onTime {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {rs : conn.ReopenState} {cm : U8}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdueBefore : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hback : TcpLayerReturnsToListen.returnsToListen row = true)
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hrs : rs.from_tw = false)
    (hcold : ColdMaskSound (listenOf rowI rs cm))
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val) :
    (TcpTopRel mem laws config key cookieKey deviceMtu
        (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) })
        (l ++ retListenEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val (retListenEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retListenEvs at_ row now (r1Fresh rowI), TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      ∃ cs',
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ retListenEvs at_ row now (r1Fresh rowI))) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retListenEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv deviceMtu mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retListenEvs at_ row now (r1Fresh rowI)) ∧
      DueInv deviceMtu mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retListenEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (retListenEvs at_ row now (r1Fresh rowI)) now.val now.val := by
  obtain ⟨kao, kaf, ackOwed, ackAt, idleDeadlines, -, rfl⟩ := idleKept_eq hk
  rcases idleDeadlines with ⟨ka, ut, it, wt⟩
  set nm := slotRecordId at_ row with hnm_def
  set p := endsToPair row.ends with hp_def
  set t := now.val with ht_def
  set rI : conn.Conn Bf Rn := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn) with
    incarnation.keep_alive_owed := kao, incarnation.keep_alive_from := kaf,
    incarnation.ack_owed := ackOwed,
    incarnation.timers := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn).timers with ack := ackAt, idle := it, wake := wt },
    incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } with hrI_def
  set fresh := r1Fresh rI with hfresh_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hop : row.opened = conn.Opened.Passive :=
    ((TcpLayerReturnsToListen.returnsToListen_iff row).mp hback).1
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = t := by rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := by
    rw [ht_def, ← hnow]; exact hci.host_time_le
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hci.row_now_le at_ row hslot
  have hup := slotUpdate_raise (laws := laws) (row1 := listenOf rI rs cm) hmut
  have hE := TcpLayerTopTimersTickReturnEnded.retListenAll_close t fresh (passiveReturnAbandon row)
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := nm) (p := p) hE
  -- the queued reports
  obtain ⟨prs0, hprs0, hnd0, hp2, hmatch0⟩ := hRel.host_queue.pending_reports_match
  have hpend := TcpLayerTopTimersTickReturnEvents.pending_r1_abandoned
    (A := rI) (B := listenOf rI rs cm) rfl (hp2 at_ row hslot)
  have hretPrs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ retListenEvs at_ row now fresh) = some prs' ∧
        prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports (listenOf rI rs cm))) := by
    intro prs hprs hnd hmem
    obtain rfl : prs = prs0 := Option.some.inj (hprs.symm.trans hprs0)
    exact TcpLayerTopTimersTickReturnEvents.retListenEvs_prs (row0 := rI)
      (row1 := listenOf rI rs cm) (t := t) rfl prs hprs hnd
      (TcpLayerTopCloseReports.noDupSlot_of_pending_match hnd0 hmatch0) hmem
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdueBefore hslot
  obtain ⟨pre, inc, net, hcs, hm, hnet, htr0, hnreop, hlistens, hprojlc, haw_l, hph, hend⟩ :=
    listen_record hR hRows hold hnow hlat hhost_t hRel.only_logged hst hback hmax retry hr2
      hno hrt
  obtain ⟨hokE, hclE, hfE⟩ := hend fresh
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hF := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b21, _⟩ := hF hft
  -- the LISTEN log
  have hv0 := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _ htr0.2.2.2.2.1
  have hloc := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hm hst hop net (entries inc.log)
    (List.Sublist.refl _) (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace htr0)
  have hokN := TcpLayerTopTimersTickReturnListenLog.incOk_listenAfter
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net hm hst hop hnet rfl hv0 hloc
  have hfN := TcpLayerTopTimersTickReturnListenLog.incFacts_listenAfter hm hst hop
  have hprotoN : (listenAfter inc).proto = [] := by
    show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
    rw [List.append_nil]; exact hprojlc
  let endedRecord := TcpLayerTopTimersTickReturnEnded.endIncListen inc t fresh (passiveReturnAbandon row)
  have hre0 : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 (pre ++ [inc]) := by
    have h0 := (hR.1 nm hnm).2.2.2.1
    rw [hcs] at h0; exact h0
  have hre := TcpLayerTopHandshakeSynRecvEndNextListenSlot.incReopens_end_next inc
    endedRecord (listenAfter inc) pre hre0 (hm.syn_recv_not_resumed hst)
    rfl (by simp [listenAfter]) (fun _ _ h0 => absurd h0 hnreop)
  let Esplit : List (Entry Msg) := match passiveReturnAbandon row with
    | none => retEntries t fresh
    | some _ => retAll t fresh
  let lastEntry : Entry Msg := match passiveReturnAbandon row with
    | none => closedTL t
    | some n => .report t (.abandoned n)
  have splitEq : Esplit ++ [lastEntry] =
      TcpLayerTopTimersTickReturnEnded.retListenAll t fresh (passiveReturnAbandon row) := by
    cases hab : passiveReturnAbandon row <;>
      simp [Esplit, lastEntry, hab, TcpLayerTopTimersTickReturnEnded.retListenAll, retAll]
  have endSplitEq : TcpLayerTopTimersTickReturnReads.endIncWith inc Esplit lastEntry = endedRecord := by
    unfold TcpLayerTopTimersTickReturnReads.endIncWith endedRecord
      TcpLayerTopTimersTickReturnEnded.endIncListen
    rw [splitEq]
  have ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉
      TcpLayerTopTimersTickReturnEnded.retListenAll t fresh (passiveReturnAbandon row) := by
    apply TcpLayerTopTimersTickCloseLog.no_handoff_of_close_projection
      (t := t) (cause := .toListenTimeout) _ (by decide)
    cases fresh <;> cases passiveReturnAbandon row <;> rfl
  -- the step adds no connection record
  have htcb : ∀ q, q ∈ (stateOf (pre ++ [TcpLayerTopTimersTickReturnReads.endIncWith inc Esplit lastEntry, listenAfter inc])
      (TcpLayerTopRecoverable.total pre + inc.own.length + Esplit.length + 1)
      (awaitsAt nm (toHostLog l))).tcbs →
      q ∈ (stateOf (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length)
        (awaitsAt nm (toHostLog l))).tcbs := by
    intro q hq
    exfalso
    have cur := TcpLayerTopTimersTickShared.current_reincarnate_new
      (TcpLayerTopTimersTickReads.extendMany inc (Esplit.map Ev.entry)) (listenAfter inc)
      (.entry lastEntry) pre
    have endEq : TcpLayerTopTimersTickReturnReads.endIncWith inc Esplit lastEntry =
        TcpLayerTopRecoverable.extendLast
          (TcpLayerTopTimersTickReads.extendMany inc (Esplit.map Ev.entry)) (.entry lastEntry) := by
      simp [TcpLayerTopTimersTickReturnReads.endIncWith, TcpLayerTopTimersTickReads.extendMany,
        TcpLayerTopRecoverable.extendLast, List.append_assoc]
    rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, ← endEq,
      ← Nat.add_assoc (TcpLayerTopRecoverable.total pre) inc.own.length Esplit.length] at cur
    unfold stateOf at hq
    rw [cur] at hq
    dsimp only at hq
    have hp0 : proj (entries (listenAfter inc).carried) = [] := hprojlc
    have hl0 : listens (listenAfter inc).carried = true := hlistens
    have he0 : ended ([] : List Event) = false := rfl
    have hph0 : phase (listenAfter inc).agreed [] = .start := rfl
    rw [hp0, he0, hph0, hl0] at hq
    cases haw0 : awaitsAt nm (toHostLog l) <;> simp [haw0] at hq
  have hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l ++ ((TcpLayerTopTimersTickReturnEnded.retListenAll t fresh
        (passiveReturnAbandon row)).map (TcpLayerTopTimersTickReads.tickTag p)).map (HostEv.conn nm))
      (csEnd cs nm pre endedRecord [listenAfter inc]) (tcpCookieTags cookieKey) := by
    have quietAll : ∀ e ∈ Esplit ++ [lastEntry], TcpLayerTopTimersTickReads.QuietEntry e := by
      intro e he
      rw [splitEq] at he
      rcases List.mem_append.mp he with old | extra
      · rcases List.mem_append.mp old with preE | cl
        · exact TcpLayerTopTimersTickReturnEnded.retEntries_quiet t fresh e preE
        · rw [List.mem_singleton] at cl; subst e; trivial
      · cases hAb : passiveReturnAbandon row with
        | none => simp [hAb] at extra
        | some n => simp [hAb] at extra; subst e; trivial
    have timeAll : ∀ e ∈ Esplit ++ [lastEntry], e.time = t := by
      intro e he
      rw [splitEq] at he
      exact TcpLayerTopTimersTickCloseLog.closeEntry_time (hE e he)
    have built := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate_quiet
      (c_new := listenAfter inc) hR hnm hcs (hm.pair_eq hft) Esplit lastEntry hhost_t timeAll
      quietAll rfl rfl (by rw [hprotoN]; rfl)
      (endSplitEq.symm ▸ TcpLayerTopTimersTickReturnListenLog.follows_listenAfter_listen _ inc t fresh
        (passiveReturnAbandon row) hph)
      (fun _ => rfl) htcb hRows.handOffs_complete
      (by rw [splitEq]; exact ordinary)
      (by rw [endSplitEq]; exact hokE) hokN (endSplitEq.symm ▸ hre)
    simpa only [splitEq, endSplitEq] using built
  -- the LISTEN row matches the LISTEN log
  have hmI := TcpLayerTopTimersTickCalmIdle.rmi_idle_kept
    (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
    rfl (fun _ => Nat.le_trans b21 hle)
        (fun off => (hold.idle_deadlines_exact.2.2.1 off).1)
        (fun on => (hold.idle_deadlines_exact.2.2.2.1 on).1) hk
  have hnames' : nm ∈ names (toHostLog (l ++ retListenEvs at_ row now fresh)) := by
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ hnm
  have hawait' : awaitsAt nm (toHostLog (l ++ retListenEvs at_ row now fresh)) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
    rw [toHostLog_append, hhost, awaitsAt_append_conns nm nm _ _ hxopen]
    exact haw_l
  have hmR := TcpLayerTopTimersTickReturnListenLog.listenRow_r1_match hmI hst hop
    rs cm
    hnames' hawait' (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net rfl hv0 hloc
  have hlastN : (csEnd cs nm pre endedRecord [listenAfter inc] nm).getLast? =
      some (listenAfter inc) := by
    simp [csEnd]
  let records := csEnd cs nm pre endedRecord [listenAfter inc]
  let suffix := retListenEvs at_ row now fresh
  have endProto : endedRecord.proto = inc.proto ++ [.closed t .toListenTimeout] :=
    TcpLayerTopTimersTickReturnEnded.proto_endIncListen inc t fresh (passiveReturnAbandon row)
  have framed := (TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records
      (cs' := records) (ie := endedRecord) (cn := listenAfter inc)
    (unanswered := (TcpLayerTopTimersTickCloseLog.closeEvs_resets fun e member =>
      TcpLayerTopTimersTickCloseLog.closeEntry_unanswered (hE e member)).unanswered)
    (paws := have used := hRows.paws_used.of_last hnm hcs; ⟨used, used⟩)
    (sends := ⟨by
        rw [endProto]
        exact (hRows.sends_covered.of_last hnm hcs).append_quiet (es := [.closed t .toListenTimeout]),
      by rw [hprotoN]; exact TcpProtoSpec.HostCalls.SendsCover.nil⟩)
    (firsts := ⟨by
        rw [endProto]
        exact (hRows.first_values.of_last hnm hcs).sends,
      by rw [hprotoN]; exact .nil⟩)
    (timer := .of_no_text (by cases fresh <;> cases passiveReturnAbandon row <;> rfl) hft
      (by cases fresh <;> cases passiveReturnAbandon row <;> rfl))
      (hdtw := fun _ _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb) hRel hR hRows hnb hdueBefore hslot hup raiseFlags_ro
    raiseFlags_ao rfl rfl rfl rfl hst (Or.inl rfl)
    (fun _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb)
    hhost (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged_of_close hE)
    hxopen (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
    hretPrs hpend (by
      apply TcpLayerTopTimersTickFrameRe.ReincarnationHistory.of_extension
        (events := (TcpLayerTopTimersTickReturnEnded.retListenAll t fresh
          (passiveReturnAbandon row)).map Ev.entry) (rest := [listenAfter inc]) hR hnm hcs
      · simp [records, csEnd, endedRecord, TcpLayerTopTimersTickReturnEnded.endIncListen]
      · intro n hn
        simp [records, csEnd, hn]
      · have ne : TcpLayerTopTimersTickReturnEnded.retListenAll t fresh (passiveReturnAbandon row) ≠ [] := by
          rw [← splitEq]
          simp
        simpa using ne
      · exact hclE.1
      · intro n x u member
        rw [hhost] at member
        obtain ⟨tag, htag, eq⟩ := List.mem_map.mp member
        obtain ⟨rfl, rfl⟩ := HostEv.conn.inj eq
        obtain ⟨entry, present, rfl⟩ := List.mem_map.mp htag
        intro e
        have eq : entry = .wire (.closed u .handOff) := Ev.entry.inj e
        exact ordinary u (eq ▸ present)) (by
    refine ⟨?_, fun n hn => by
      change (if n = nm then _ else cs n) = cs n
      exact ite_eq_right hn, ?_,
      hfE, hfN, ?_, hclE, fun _ => hmR, fun h0 => by cases h0⟩
    · rw [toHostLog_append, hhost]; exact hR'
    · intro c hc
      have hc' : c ∈ pre ++ [endedRecord, listenAfter inc] := by
        simpa [records, endedRecord, csEnd, hnm_def] using hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with hc | rfl | rfl
      · left; rw [hcs, List.dropLast_concat]; exact hc
      · right; left; rfl
      · right; right; rfl
    · exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow
        (X := { (clearLimitedTransmit rI) with
          incarnation.retrans := { rI.retrans with
            retransmissions := rtoExpiryCount rI, r1_advised := true, negative_advice_owed := true },
          reports := TcpLayerPassiveBackToListen.abandonedReports (r1Reports rI)
            (UScalar.cast .U64 rI.send_buffer.len),
          incarnation.cold_mask := cm }) hold hst hrs rfl rfl
        ((TcpLayerPassiveBackToListen.abandonedReports_kept _ _).1.trans
          (TcpLayerTopTimersTickReturnRows.r1Reports_close _)) rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl (by show now.val ≤ s.clock.val; rw [hnow])
        (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
        (fun h0 => by simp [raiseFlags, listenOf, listenRow] at h0) hcold
        hlastN hmR
    ))
  have postReads := framed.2.1
  have postRows := framed.2.2.1
  have otherRecords := framed.2.2.2.2.2
  have namesKept : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
    intro n named
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
    rcases named with old | added
    · exact old
    · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added
      exact hm.in_names
  have temporal : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l suffix t t := by
    intro recoverable
    have clockBound : s.clock.val ≤ t := by rw [hnow]
    obtain ⟨oldDeadlines, _, oldFresh⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
        hRel.clock_inv hR hRows clockBound recoverable
    have oldMember : inc ∈ cs nm := by rw [hcs]; simp
    have oldActive : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := by
      refine ⟨hslot, ?_, ?_, hm⟩
      · rw [hst]; intro impossible; cases impossible
      · rw [hcs]; simp
    have timedEnded : AckDeadlinesOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto := by
      change AckDeadlinesOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto
      rw [endProto]
      apply TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t
        (oldDeadlines nm hm.in_names inc oldMember) (oldFresh at_ row inc oldActive)
      · intro e member rx eq
        obtain rfl := List.mem_singleton.mp member
        cases eq
      · intro e member
        obtain rfl := List.mem_singleton.mp member
        rfl
      · simp
      · rw [← endProto]; exact hclE.1
    have emptyTimed : AckDeadlinesOkCalls (l ++ suffix) nm (listenAfter inc).agreed (listenAfter inc).proto ∧
        FinishedAckOkCalls (l ++ suffix) nm (listenAfter inc).agreed (listenAfter inc).proto := by
      rw [hprotoN]
      exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
    refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hR hRows framed.1.clock_inv framed.1.host_queue postReads postRows
      (fun e member => List.mem_append_left _ member) hlat.le ?_ ?_ ?_
      framed.1.kept.allowed.2.2.2.2.1
      framed.1.kept.allowed.2.2.2.2.2.2
    · rw [← framed.1.clock_inv.clock_eq]
      exact clockBound
    · intro j actual current active
      rcases (slot_cases hup hslot j actual).mp active.1 with ⟨rfl, rfl⟩ | ⟨other, _⟩
      · right
        have empty := (active.2.2.2.listen_sync rfl).2.2.1
        rw [empty]
        exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
      · left
        have different : slotRecordId j actual ≠ nm :=
          fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
        exact ⟨otherRecords _ different, namesKept _ active.2.2.2.in_names⟩
    · intro n named current member notOwned
      have ended := (postRows.closed_inc_ended n named current member notOwned).1
      have oldNotOwned : ¬ ActiveRowOwns deviceMtu mem laws s l n current := by
        rintro ⟨j, actual, _, _, _, matched⟩
        rw [matched.not_ended] at ended
        cases ended
      by_cases same : n = nm
      · subst n
        have casesCurrent : current ∈ pre ++ [endedRecord, listenAfter inc] := by
          simpa only [records, csEnd, ↓reduceIte] using member
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at casesCurrent
        rcases casesCurrent with old | rfl | rfl
        · left
          refine ⟨hm.in_names, ?_, oldNotOwned⟩
          rw [hcs]; exact List.mem_append_left _ old
        · exact Or.inr timedEnded
        · exact Or.inr emptyTimed
      · left
        refine ⟨namesKept n named, ?_, oldNotOwned⟩
        rw [← otherRecords n same]
        exact member
  exact ⟨⟨framed.1, TcpLayerTopTimersTickShared.at_of_time_list _ htime,
    (timerMade_of_closeEvs fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩), records, framed.2⟩, temporal⟩

#print axioms return_listen_keep_step_onTime

end
end TcpLayerTopTimersTickReturnListenStep
