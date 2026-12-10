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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Send.Endpoint.EndpointTraceUntimedAndNoPendingSnocSent
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

variable {cookieKey : Option TcpCookieKey}

section Section4B_UnsentRel

variable {cookieKey : Option TcpCookieKey}
open TcpLayerTopFrame
open TcpLayerTopFrameHost
open TcpLayerTopFrameHostRows
open TcpLayerTopFrameHostDue
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-! # TcpLayerTopTimersRowUnsent: UnsentSentCond and TcpTopRel kept by an unsent row (one module: they share the net notation's match) -/

variable {M Bf Rn Rw Ow : Type}

/-- Remaining per-segment RFC, endpoint-trace, and send-touched frame obligations for
a prepared row dropped at `Layer.unsent` (including `congRec_new_tim` /
`cwndRed_new_tim` inside `SentEndpointObl` and the general `plan_row` -> `SendOk` /
`ChangedRows` / `ChangedNotBefore` / `ChangedDue` bridge). -/
structure UnsentSentCond (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (init : List (Inc Msg))
    (l es : List (CallsEv Msg)) (now : U64) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (inc : Inc Msg) (out' : Slice U8) (seg : TcpProtoSpec.Segment) (tos : U8) (hop : Option U8)
    (f : Nr) : Type where
  tx : TcpProtoSpec.Tx
  more : TcpProtoSpec.SendMore
  t_eq : tx.t = (TcpLayerStepClock.effNow s' now).val
  bytes_eq : tx.bytes = ⟪out'.val⟫
  seg_eq : tx.seg = seg
  ect_eq : tx.ect = ((tos.val % 4 == 2) || (tos.val % 4 == 1))
  df_eq : tx.dontFragment = true
  ds_eq : more.diffserv = tos.val / 4
  ttl_eq : ∀ v, hop = some v → v.val = more.ttl
  ports_eq : tx.seg.header.srcPort = UInt16.ofNat row.ends.local_port.val ∧
    tx.seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val
  no_rst : tx.seg.header.flags.rst = false
  send_ok : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    TcpProtoSpec.SendOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto tx
  valid_extra : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    (∀ cap, (tcpLocalConfigOf config.receive_bytes key).maxSndWndCap = some cap →
      (TcpProtoSpec.sndState inc.agreed (inc.proto ++ [.sent tx])).maxWnd ≤ cap ∧
        cap ≤ 65535 * 2 ^ TcpProtoSpec.maxShift) ∧
    (inc.agreed.tsOk = true → (TcpProtoSpec.txs (inc.proto ++ [.sent tx])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TcpProtoSpec.TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
        (TcpProtoSpec.bytesSent (inc.proto ++ [.sent tx])) TcpProtoSpec.mslMs) ∧
    (!(TcpProtoSpec.ourSyns (inc.proto ++ [.sent tx])).isEmpty = true →
      TcpProtoSpec.IsnClockOk (tcpLocalConfigOf config.receive_bytes key).isnClock 0 ∧
        TcpProtoSpec.IsnKeyedOk (tcpLocalConfigOf config.receive_bytes)) ∧
    (TcpProtoSpec.bareAck inc.agreed inc.proto tx.seg = true →
      TcpProtoSpec.windowUpdate inc.agreed inc.proto tx.seg = false →
      0 < (TcpProtoSpec.ackAllowance inc.agreed inc.proto).1) ∧
    TcpProtoSpec.AgreedOk net.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      (inc.proto ++ [.sent tx]) inc.agreed ∧
    ¬ (TcpProtoSpec.lastAck inc.agreed inc.proto = true ∧
        TcpProtoSpec.ourFinAcked inc.agreed inc.proto = true) ∧
    ¬ (TcpProtoSpec.timeWait inc.agreed inc.proto = true ∧
        TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs ≤ tx.t)
  sent_obl : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    TcpLayerTopTimersSendEndpoint.SentEndpointObl net (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (TcpProtoSpec.entries inc.log) tx more inc.start.isReopened
  timestamp_ok : tx.seg.isSynAck = true →
    (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = false →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc.proto = some syn →
      (!tx.seg.tsValues.isEmpty) =
        (match (TcpProtoSpec.txs inc.proto).find? (fun tx0 => tx0.seg.isSynAck) with
        | some first => !first.seg.tsValues.isEmpty
        | none => TcpProtoSpec.passiveSynOffer inc.agreed (TcpProtoSpec.entries inc.log)
            inc.start.isReopened && !syn.tsValues.isEmpty)
  reopen_ok : TcpProtoSpec.HostForm.IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
    (init ++ [TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]])
  changed_rows :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedRows mem laws config key cookieKey s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  changed_nb :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedNotBefore mem laws s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  changed_due :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedDue mem laws s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  ack_deadlines_live :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
    ∀ idx r, inc2.proto[idx]? = some (.received r) →
      TcpProtoSpec.needsAck inc2.agreed (inc2.proto.take idx) r = true →
      r.t + TcpProtoSpec.ackDelayMs ≤ s''.clock.val →
      (∃ k tx0, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx0) ∧
        tx0.t < r.t + TcpProtoSpec.ackDelayMs ∧
        TcpProtoSpec.acksRx inc2.agreed (inc2.proto.take idx) r tx0 = true) ∨
      TcpProtoSpec.HostCalls.AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r

variable {M Bf Rn Rw Ow : Type}

theorem unsent_on_time [noCookie : NoCookieKey cookieKey] {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    (now : U64) (at_ : Usize) {row row' : conn.Conn Bf Rn}
    {cs cs' : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    {ev : CallsEv Msg} {tq : Nat}
    (hclk_le : s'.clock.val ≤ (TcpLayerStepClock.effNow s' now).val)
    (hclk_eq_form : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now =
      (TcpLayerStepClock.effNow s' now).val)
    (hclk'' : s''.clock = TcpLayerStepClock.effNow s' now)
    (hci' : ClockInv mem laws config.receive_bytes key cookieKey s' (l ++ es))
    (hreads' : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRows' : RowsInv mem laws config key cookieKey s' cs (l ++ es))
    (hci2 : ClockInv mem laws config.receive_bytes key cookieKey s'' (l ++ es ++ [ev]))
    (hq2 : HostQueueInv mem laws s'' (l ++ es ++ [ev]))
    (hreads2 : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es ++ [ev])) cs' (tcpCookieTags cookieKey))
    (hRows2 : RowsInv mem laws config key cookieKey s'' cs' (l ++ es ++ [ev]))
    (hslot_step : TcpLayerTopFrameHost.SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] tq at_ row row' init inc inc2)
    (hslot' : SlotSome mem s'' at_ row')
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc)
    (hmatch2_ex : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es ++ [ev]) (slotRecordId at_ row) row' inc2)
    (hrow'_gen : row'.generation = row.generation)
    (hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state)
    (hlive : HasFourTuple row.state)
    (hack_dl : TcpProtoSpec.HostCalls.AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
      ∀ idx r, inc2.proto[idx]? = some (.received r) →
        TcpProtoSpec.needsAck inc2.agreed (inc2.proto.take idx) r = true →
        r.t + TcpProtoSpec.ackDelayMs ≤ s''.clock.val →
        (∃ k tx0, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx0) ∧
          tx0.t < r.t + TcpProtoSpec.ackDelayMs ∧
          TcpProtoSpec.acksRx inc2.agreed (inc2.proto.take idx) r tx0 = true) ∨
        TcpProtoSpec.HostCalls.AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r)
    (hicmp2 : TcpProtoSpec.HostCalls.UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (l ++ es ++ [ev]) (tcpCookieTags cookieKey)) :
    OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro hrec
  have hlat2 : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).latest (l ++ es ++ [ev]) =
      (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ es) now := by
    rw [← hci2.clock_eq, hclk'', hclk_eq_form]
  have hsub : ∀ z ∈ l ++ es, z ∈ l ++ es ++ [ev] := fun _ hz => List.mem_append_left _ hz
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step hrec hci' hreads' hRows' hci2 hq2 hreads2 hRows2
    hsub (by rw [← hci'.clock_eq, hclk_eq_form]; exact hclk_le) (by rw [hlat2]) ?_ ?_ hicmp2
  · intro i r0 inc0 hact_i
    rcases TcpLayerTopFrameHost.active_after hslot_step hRows' i r0 inc0 hact_i with
      ⟨hi_eq, hr0_eq, rfl⟩ | ⟨hne_i, hact0⟩
    · right
      have hsid : slotRecordId i r0 = slotRecordId at_ row := by
        rw [hi_eq, hr0_eq]; unfold slotRecordId; rw [hrow'_gen]
      rw [hsid]
      refine ⟨hack_dl.1, fun idx r hidx hneeds hdue => ?_⟩
      rw [hclk_eq_form, ← hclk''] at hdue
      exact hack_dl.2 idx r hidx hneeds hdue
    · left
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
        hslot_step.cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hne_i)
      exact ⟨hcs_eq, hact0.2.2.2.in_names⟩
  · intro nm0 hnm0 inc0 hinc0 hn_act
    have hnm_l : nm0 ∈ names (toHostLog (l ++ es)) :=
      (TcpLayerTopFrameHost.names_after hslot_step nm0).mp hnm0
    rcases TcpLayerTopFrameHost.mem_cs' hslot_step hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨hne_nm, hold⟩
    · left
      have hno_l : ¬ ActiveRowOwns mem laws s' (l ++ es) (slotRecordId at_ row) inc0 := by
        rintro ⟨_, _, _, _, _, hm0⟩
        have hlk := (hreads'.1 _ hmatch0.in_names).2.1
        rw [hcs_nm] at hlk
        have hend := TcpLayerTopDataRelOnTime.linked_init_ended hlk inc0 hp
        rw [hm0.not_ended] at hend; cases hend
      exact ⟨hnm_l, TcpLayerTopFrameHost.mem_init hslot_step hp, hno_l⟩
    · exfalso
      apply hn_act
      have hft' : HasFourTuple row'.state := hrow'_ft.mpr hlive
      have hne' : row'.state ≠ .Closed := fun hc => by simp [HasFourTuple, hc] at hft'
      have hrec_id : slotRecordId at_ row' = slotRecordId at_ row := by
        unfold slotRecordId; rw [hrow'_gen]
      exact ⟨at_, row', hslot', hne', hrec_id, hmatch2_ex⟩
    · left
      have hno_l : ¬ ActiveRowOwns mem laws s' (l ++ es) nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        rcases TcpLayerTopFrameHost.slot_before hslot_step i r0 hs with ⟨rfl, rfl⟩ | ⟨hi, hs'⟩
        · exact hne_nm hnm_i.symm
        · subst hnm_i
          exact hn_act ⟨i, r0, hs', hne0, rfl,
            TcpLayerTopFrameHost.match_other hslot_step i r0 inc0 hi hm0⟩
      exact ⟨hnm_l, hold, hno_l⟩

theorem unsent_sent_endpoint {Message Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (inc : Inc Message) (tx : Tx) (more : SendMore)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (endpoint : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt))
    (noPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (entryTime : ∀ entry ∈ entries inc.log, entry.time ≤ tx.t)
    (noReset : tx.seg.header.flags.rst = false)
    (notEnded : ended inc.proto = false) (noAbort : (entries inc.log).any Entry.abortCall = false)
    (valid : ValidTraceUntimed cfgOf secret net 0 inc.agreed
      (proj (entries inc.log ++ [.sent tx more])))
    (sent : TcpLayerTopTimersSendEndpoint.SentEndpointObl net (cfgOf secret)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more inc.start.isReopened)
    (timestamp : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun first => first.seg.isSynAck) with
          | some first => !first.seg.tsValues.isEmpty
          | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
              !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true) :
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.sent tx more]) inc.start.isReopened staleOffer handedOff (inc.own.any Ev.isRebuilt) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.sent tx more]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  exact TcpLayerTopTimersSendEndpoint.endpointTraceUntimed_and_noPending_snoc_sent
    cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
    tx more endpoint (by exact_flag noPending) entryTime (fun h => by rw [noReset] at h; cases h)
    notEnded noAbort valid (sent.handed handedOff)
    (fun hsyn hpassive => timestamp hsyn (by
      change (ourSyns (proj (entries inc.log))).any (·.isInitialSyn) = false
      simpa using hpassive)) opened

private theorem ecn_hold_clock_after_sent {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row after : conn.Conn B E} {built : output.Built} {beforeClock now : U64}
    (hsent : output.Conn.sent iR iM eR eM row built now = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (fourBefore : HasFourTuple row.state)
    (lower : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (prior : EcnHoldClock row beforeClock) (clockMono : beforeClock.val ≤ now.val) :
    EcnHoldClock after now := by
  intro _ live held far
  have liveBefore : row.state ≠ .TimeWait := by
    intro waiting
    change row.incarnation.state = .TimeWait at waiting
    rcases hcore.state_step with same | ⟨transition, _⟩ | ⟨transition, _⟩ | ⟨transition, _⟩
    · exact live (same.trans waiting)
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
  obtain ⟨_, _, timer, _, _⟩ := TcpLayerTopTimersBurstSent.sent_retransmit_timer
    _ _ _ _ now row after built lower hsent
  rcases timer with retained | allocated
  · exact (prior fourBefore liveBefore
      (hcore.ecn_hold_eq.symm.trans held) (retained.symm.trans far)).trans clockMono
  · change after.timers.retransmit.val = min (now.val + min row.rtt.rto.val seq.FAR.val)
      U64.max at allocated
    rw [far] at allocated
    apply rto_clock_near_max cap
    omega

theorem unsent_row_hold_clocks
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize} {l : List (CallsEv Msg)}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {now : U64} {row after row' : conn.Conn Bf Rn}
    (hslot : SlotSome mem s' at_ row) (hslot' : SlotSome mem s'' at_ row')
    (four : HasFourTuple row.state) (lower : 1000 ≤ row.rtt.rto.val)
    (hRows' : RowsInv mem laws config key cookieKey s' cs l)
    (hci' : ClockInv mem laws config.receive_bytes key cookieKey s' l)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerStepClock.effNow s' now) = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (hrow'_eq : row' = unsentAfterSent (planOccupies s'.built.plan) after)
    (hs_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (hclk_le : s'.clock.val ≤ (TcpLayerStepClock.effNow s' now).val) :
    ∀ j rj, SlotSome mem s'' j rj → EcnHoldClock rj (TcpLayerStepClock.effNow s' now) := by
  intro j rj hsj
  by_cases hje : j = at_
  · subst j
    obtain ⟨_, _, _, hsj_row⟩ := hsj
    obtain ⟨_, _, _, hslot'_row⟩ := hslot'
    rw [hslot'_row] at hsj_row
    obtain rfl := Option.some.inj (ok_inj hsj_row)
    rw [hrow'_eq]
    change EcnHoldClock after (TcpLayerStepClock.effNow s' now)
    have hwf := (hRows'.slot_wf at_ row hslot).connected four
    have cap := hwf.rto_max
    exact ecn_hold_clock_after_sent hsent hcore four lower cap
      (hci'.row_ecn_hold_clock at_ row hslot) hclk_le
  · have hsj' : SlotSome mem s' j rj := by
      obtain ⟨c, hc, hb, hr⟩ := hsj
      exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hje).symm.trans hr⟩
    exact (hci'.row_ecn_hold_clock j rj hsj').clock_mono hclk_le

theorem unsent_row_fresh_isn
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize} {l : List (CallsEv Msg)}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {now : U64} {row after row' : conn.Conn Bf Rn}
    (hslot : SlotSome mem s' at_ row) (hslot' : SlotSome mem s'' at_ row')
    (four : HasFourTuple row.state) (_lower : 1000 ≤ row.rtt.rto.val)
    (hRows' : RowsInv mem laws config key cookieKey s' cs l)
    (hci' : ClockInv mem laws config.receive_bytes key cookieKey s' l)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerStepClock.effNow s' now) = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (hrow'_eq : row' = unsentAfterSent (planOccupies s'.built.plan) after)
    (hs_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (hclk_le : s'.clock.val ≤ (TcpLayerStepClock.effNow s' now).val) :
    ∀ j rj, SlotSome mem s'' j rj → FreshIsnClock key rj (TcpLayerStepClock.effNow s' now) := by
  intro j rj hsj
  by_cases hje : j = at_
  · subst j
    obtain ⟨_, _, _, hsj_row⟩ := hsj
    obtain ⟨_, _, _, hslot'_row⟩ := hslot'
    rw [hslot'_row] at hsj_row
    obtain rfl := Option.some.inj (ok_inj hsj_row)
    rw [hrow'_eq]
    obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ _ row after s'.built hsent
    have issMax : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := by
      have a := ((hRows'.slot_wf at_ row hslot).connected four).iss_le_una
      have b := ((hRows'.slot_wf at_ row hslot).connected four).una_le_next
      have c := ((hRows'.slot_wf at_ row hslot).connected four).next_le_max
      change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at a
      change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at b
      change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at c
      omega
    have maxLe : row.incarnation.send.max.val ≤ (unsentAfterSent (planOccupies s'.built.plan) after).incarnation.send.max.val := by
      change row.incarnation.send.max.val ≤ after.incarnation.send.max.val
      rw [cursor.max_val]; exact Nat.le_max_right _ _
    exact TcpLayerTopTimersRowEmit.SentCorePreserved.freshIsnClock
      (show TcpLayerTopTimersRowEmit.SentCorePreserved row (unsentAfterSent (planOccupies s'.built.plan) after) from
        hcore.trans { TcpLayerTopTimersRowEmit.SentCorePreserved.refl after with }) maxLe issMax
      (hci'.row_fresh_isn at_ row hslot) hclk_le
  · have hsj' : SlotSome mem s' j rj := by
      obtain ⟨c, hc, hb, hr⟩ := hsj
      exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hje).symm.trans hr⟩
    exact (hci'.row_fresh_isn j rj hsj').clock_mono hclk_le

end Section4B_UnsentRel
end TcpLayerTopTimersRowUnsent
