import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Timers.UserTimeoutMask
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Wf
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue)
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # TcpLayerTopHandshakeArriveListenSyn: the complete ArriveObl for LISTEN + SYN to SYN-RECEIVED -/

/-! ## Part 5: Complete `ArriveObl` for `Listen + SYN → SynReceived` -/

variable {M Bf Rn Rw Ow : Type}

/-- The timer clauses for the slot holding an accepted SYN. -/
theorem changedNotBefore_accept_syn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {slot : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {fromTimeWait : Bool}
    (state : row.state = .SynReceived) (timers : AcceptedSynTimers row fromTimeWait) :
    ChangedNotBefore deviceMtu mem laws s cs l slot row inc := by
  obtain ⟨retransmit, persist, timeWait, _, idle, keepAlive, userTimeout, keepAliveOwed,
    twAtFar, _, keepAliveDeadline, userTimeoutDeadline, rttFloor, rttConfig, wake⟩ := timers
  exact
    { rto_floor := fun _ armed => absurd retransmit armed
      persist_floor := fun _ armed => absurd persist armed
      persist_at_una := fun _ armed => (armed persist).elim
      time_wait_exact := fun _ tw => by rw [state] at tw; cases tw
      time_wait_only := fun _ => ⟨timeWait, twAtFar⟩
      user_timeout_valid := fun armed => absurd userTimeout armed
      idle_positive_and_eligible := fun armed => absurd idle armed
      idle_deadlines_exact :=
        ⟨by rw [idle, keepAlive, userTimeout]; simp,
          fun _ => keepAliveOwed,
          fun _ => ⟨keepAlive, userTimeout, keepAliveOwed⟩,
          fun _ => ⟨by rw [keepAlive]; exact keepAliveDeadline.symm,
            by rw [userTimeout]; exact userTimeoutDeadline.symm⟩,
          KaOwedDue.of_no keepAliveOwed⟩
      rtt_min_floor := ⟨rttFloor, rttConfig⟩
      timers_wake_eq := wake }

/-- A fresh accepted SYN has no outstanding transmission or delayed ACK. -/
theorem changedDue_accept_syn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {slot : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {rx : Rx}
    (state : row.state = .SynReceived) (owes : row.owes = true) (reset : row.reset = .None)
    (proto : inc.proto = [.received rx]) (noAck : needsAck inc.agreed [] rx = false)
    (flight : row.send.una = row.send.max) (stamped : row.send_cold.ts_bytes_at = 0#u64) :
    ChangedDue deviceMtu mem laws s cs l slot row inc := by
  have ready : RowReadyOrDeferred row := Or.inl owes
  exact
    { owed_conn_replies := fun _ _ => Or.inl ready
      active_open_syn_due := fun _ _ _ => Or.inl ready
      ack_deadline_armed := fun idx received _ entry needs _ => by
        rw [proto] at entry
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at entry
          subst entry
          simp only [List.take_zero] at needs
          rw [noAck] at needs
          cases needs
        | succ _ => simp at entry
      unacked_rto_armed := fun _ _ outstanding => by
        rw [proto] at outstanding
        simp [earliestOutstanding, sndState, SndState.init, withPrefix, withPrefixAux, sndStep] at outstanding
      unacked_retransmit_armed := fun _ outstanding => by
        rw [flight] at outstanding
        exact absurd outstanding (Nat.lt_irrefl _)
      zwp_armed := fun _ _ _ _ => ⟨fun _ => Or.inl ready, fun _ => Or.inl ready⟩
      window_waits := fun active => .of_opening active.2.2.2 (.inr (.inr state))
      fin_queued_progress := fun _ _ => Or.inl ready
      fin_queued_ready := fun _ _ _ _ _ => .inl ready
      text_kept := fun _ => .of_ready ready
      resend_kept := fun _ => .of_idle flight
        (TcpLayerLetGo.answered_of_idle (by
          rw [proto]; simp [earliestOutstanding, sndState, SndState.init, withPrefix, withPrefixAux, sndStep]))
        fun _ => by rw [stamped]; exact Nat.zero_le _
      unsent_progress := fun _ _ _ _ _ => Or.inl ready
      pending_reset_tracked := fun pending => absurd reset pending }

/-- The listener's timer and due clauses after recording the donor floor and
refreshing the native cold mask. -/
theorem changedTiming_finish_listener_handoff {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {slot : Usize}
    {accepted recipient : conn.Conn Bf Rn} {inc : Inc Msg} {rx : Rx} {previousMax : U64}
    (state : accepted.state = .SynReceived) (timers : AcceptedSynTimers accepted)
    (owes : accepted.owes = true) (reset : accepted.reset = .None)
    (proto : inc.proto = [.received rx]) (noAck : needsAck inc.agreed [] rx = false)
    (flight : accepted.send.una = accepted.send.max) (stamped : accepted.send_cold.ts_bytes_at = 0#u64)
    (refreshed : conn.Conn.refresh_cold_mask
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with reopen := { from_tw := true, prev_max := previousMax } } = ok recipient) :
    ChangedNotBefore deviceMtu mem laws s cs l slot recipient inc ∧ ChangedDue deviceMtu mem laws s cs l slot recipient inc := by
  obtain ⟨mask, run, mark⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { accepted with reopen := { from_tw := true, prev_max := previousMax } }
  rw [refreshed] at run
  rw [ok_inj run]
  obtain ⟨retransmit, persist, timeWait, ack, idle, keepAlive, userTimeout, keepAliveOwed,
    twAtFar, _, keepAliveDeadline, userTimeoutDeadline, rttFloor, rttConfig, wake⟩ := timers
  exact ⟨changedNotBefore_accept_syn (fromTimeWait := true) state
      ⟨retransmit, persist, timeWait, ack, idle, keepAlive, userTimeout, keepAliveOwed,
        twAtFar, rfl, keepAliveDeadline,
        (TcpLayerTopInv.userTimeoutDeadline_mask accepted (mask := mask) mark).trans userTimeoutDeadline, rttFloor, rttConfig, wake⟩,
    changedDue_accept_syn state owes reset proto noAck flight stamped⟩

theorem listen_syn_not_before {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s2 : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {he : HostEv Msg}
    {at_ : Usize} {finalRow : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (clock : s.clock.val ≤ s2.clock.val)
    (hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0))
    (hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hr'_st : finalRow.state = .SynReceived)
    (hnb_row' : AcceptedSynTimers finalRow) : NotBeforeInv deviceMtu mem laws s2 cs' (l ++ [.host he]) := by
  have selected : ChangedNotBefore deviceMtu mem laws s2 cs' (l ++ [.host he]) at_ finalRow inc' :=
    changedNotBefore_accept_syn hr'_st hnb_row'
  exact
    { rto_floor := fun j rj c0 ha hrt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact selected.rto_floor ha hrt
        · exact hnb.rto_floor j rj c0 ha0 hrt
      persist_floor := fun j rj c0 ha hpt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact selected.persist_floor ha hpt
        · exact hnb.persist_floor j rj c0 ha0 hpt
      persist_at_una := fun j rj c0 ha hpt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact selected.persist_at_una ha hpt
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono clock hpt
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact selected.time_wait_exact ha htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact selected.time_wait_only hne
        · exact hnb.time_wait_only j rj hs_old hne
      user_timeout_valid := fun j rj hsj hut => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact selected.user_timeout_valid hut
        · exact hnb.user_timeout_valid j rj hs_old hut
      idle_positive_and_eligible := fun j rj hsj hid => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact selected.idle_positive_and_eligible hid
        · exact hnb.idle_positive_and_eligible j rj hs_old hid
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact selected.idle_deadlines_exact
        · exact hnb.idle_deadlines_exact j rj hs_old
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact selected.rtt_min_floor
        · exact hnb.rtt_min_floor j rj hs_old
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact selected.timers_wake_eq
        · exact hnb.timers_wake_eq j rj hs_old }

theorem dueInv_after_listen_syn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s2 : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {he : HostEv Msg}
    {at_ : Usize} {finalRow : conn.Conn Bf Rn} {inc' : Inc Msg} {rx : Rx}
    {eff : U64}
    (hdue : DueInv deviceMtu mem laws s cs l)
    (hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨
        (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0))
    (hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hr'_st : finalRow.state = .SynReceived) (hr'_owes : finalRow.owes = true)
    (hr'_rst : finalRow.reset = conn.Reset.None)
    (_noPending : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt))
    (hproto' : inc'.proto = [.received rx])
    (noAck : needsAck inc'.agreed [] rx = false)
    (finalClock : s2.clock = eff) (hclk_le : s.clock.val ≤ eff.val)
    (_finalReports : s2.reports_owed = s.reports_owed)
    (finalFlight : finalRow.send.una = finalRow.send.max) (stamped : finalRow.send_cold.ts_bytes_at = 0#u64) :
    DueInv deviceMtu mem laws s2 cs' (l ++ [.host he]) := by
  have selected : ChangedDue deviceMtu mem laws s2 cs' (l ++ [.host he]) at_ finalRow inc' :=
    changedDue_accept_syn hr'_st hr'_owes hr'_rst hproto' noAck finalFlight stamped
  refine TcpLayerTopFrameHostDue.due_after_slots (by rw [finalClock]; exact hclk_le)
    (fun _ h => List.mem_append_left _ h) hdue ?_ ?_
  · intro j rj c0 ha
    rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
    · exact Or.inl selected
    · exact Or.inr ha0
  · intro j rj hs
    rcases (hslot2_cases j rj).mp hs with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
    · exact Or.inl ⟨inc', selected⟩
    · exact Or.inr hs_old

/-- The selected listener's native acceptance and the exact record replacement. -/
def ListenSynAcceptFacts (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (s s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (at_ : Usize) (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  ∃ (row' : conn.Conn Bf Rn) (sg : arrive.Seg) (ends : conn.Ends) (eff : U64) (tsOff : U32)
    (init : List (Inc Msg)) (inc inc' : Inc Msg) (rx : Rx) (more : RecvMore),
    user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
      deviceMtu = ok row' ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' tsOff } }) ∧
    cs (slotRecordId at_ row) = init ++ [inc] ∧
    cs' (slotRecordId at_ row) = init ++ [inc'] ∧
    (∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n) ∧
    (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n ∨ cs' n = []) ∧
    (∀ e ∈ entries inc.log, ListenEntryOk row.bound e) ∧
    inc.proto = [] ∧ entries inc'.log = entries inc.log ++ [.received rx more] ∧
    inc'.proto = [.received rx] ∧
    (row.now.val ≤ eff.val ∧ row'.now = eff) ∧
    row'.agreed.send_mss ≠ 0#u64

/-- The taken listener arrival carries the exact post-step witness for the
selected record update. -/
def ListenSynAcceptResult (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) (at_ : Usize) (row : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ s' es cs', (tcpTakes mem).arrive s now b = ok (.Done, s') ∧
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ .below b :: answer .Done) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    (HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es)) ∧
    ListenSynAcceptFacts deviceMtu mem s s' cs cs' l at_ row decoded

/-- `ListenSynAcceptResult` at the reached state `s'`, without the run that reaches it:
the step's events, its relation and its exact post-step witness. -/
def ListenSynAcceptAt (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) (at_ : Usize) (row : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ es cs', TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ .below b :: answer .Done) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    (HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es)) ∧
    ListenSynAcceptFacts deviceMtu mem s s' cs cs' l at_ row decoded

end TcpLayerTopHandshakeArriveListenSyn
