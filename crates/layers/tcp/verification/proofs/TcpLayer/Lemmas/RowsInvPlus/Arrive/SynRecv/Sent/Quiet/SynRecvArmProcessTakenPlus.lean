import TcpLayer.Effect.Arrive.OpenGeneralWaiter
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.QuietWaits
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
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Host.HandoffIssued
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Flight
import TcpLayer.Lemmas.PathRetry.Unacked
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Host
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.ProcGo.AcceptAckSynAckedGo
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.SynRecvResetStepPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralGo
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenQuietWaits clears_waits_of_write waitedRow_marker)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

/-! # Carried SYN-RECEIVED arrival, SYN,ACK sent, no timer due, no crossing awaited

Route 14 of `TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus`
(plans/proof-shapes/matched-ack-row-recovery.md, rounds 20 and 21), over the carried relation (`TakenArriveOblPlus`).

* `synRecv_arm_process_taken_plus`: the `process` arm, by the host step `arrive_process_step_records_of_out`. The processed row's records
  come from the records premise (`goRecords`), and the processed row is
  not SYN-RECEIVED (`synRecv_go_send`: SND.UNA moved past ISS, while a SYN-RECEIVED row
  has SND.UNA = ISS, `ProcRowOk.syn_una_iss_sync`), so `ReopenKept` holds.
-/

/-- **The records of the processed SYN-RECEIVED row.** The premises of
`TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep`; given the `ProcOut` its producer
returns, the processed row meets `RowRecords` against the record's new last incarnation
(as `TcpLayerTopRowsInvPlusArriveOpenData.OpenGoRowRecords` for an open row). -/
def GoRowRecords (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns traffic segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    NotBeforeInv deviceMtu mem laws s cs l →
    DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    segIn.facts.ce = (TcpEffect.ceOf traffic) →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now deviceMtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false) →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes (TcpEffect.ceOf traffic)
          (TcpEffect.rowSynOffer row sg) =
        ok (reply, c') →
    -- The run as the classifier read it: `arrive_open_general_with` with the decoded SACK
    -- blocks and the CE bit it honors (`arrive_open_with_synReceived_spec`).
    (ce' = true → TcpEffect.ceOf traffic = true) →
    (row.incarnation.agreed.ecn = .On → ce' = (TcpEffect.ceOf traffic)) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c') →
    -- `Outcome.process` on the row after its clock step.
    (rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs) →
    (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    (∀ ceHon q samp,
      ActionOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp)) →
    (∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then sg.window.val
        else sg.window.val * 2 ^ row.agreed.send_shift.val) ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      step = .Go) →
    reply = .None →
    -- the segment as the row reads it
    TcpLayerTopDataGeneralRxBridge.SegRel sg seg →
    ∀ (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (rest : List (CallsEv Msg))
      (inc' : Inc Msg) (urg : Option Nat),
    ProcOut mem laws config key cookieKey deviceMtu
      ({ ({ s2 with rows := back2 (some (TcpEffect.waitedRow c')) } : Tcp M Bf Rn Rw Ow) with
        reports_owed := c'.reports.pending || s2.reports_owed })
      cs l ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ row c' init inc
      (TcpLayerOldSyn.processedRx { row with now := eff } eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival ceHon q samp) segIn.ip rest inc' urg →
    RowRecords deviceMtu (runsLaw laws) c' inc'

/-! ## The processed ACK -/

variable {M Bf Rn Rw Ow : Type}

/-- **Carried `process` arm** (see the module comment). The premises are
`TcpLayerTopHandshakeSynRecvDuePlus.SynRecvProcArmTakenPlus`'s, with `go` the native
run and `goRecords` the processed row's records. -/
theorem synRecv_arm_process_taken_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (go : (TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep cookieKey deviceMtu))
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns traffic segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hce_eq : segIn.facts.ce = (TcpEffect.ceOf traffic))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now deviceMtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hnc : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes (TcpEffect.ceOf traffic)
          (TcpEffect.rowSynOffer row sg) =
        ok (reply, c'))
    (hce' : ce' = true → TcpEffect.ceOf traffic = true)
    (hceOn : row.incarnation.agreed.ecn = .On → ce' = (TcpEffect.ceOf traffic))
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c'))
    (hverd : rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs)
    (hflags : seg.header.flags.rst = false ∧ seg.header.flags.ack = true)
    (hact : ∀ ceHon q samp,
      ActionOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp))
    (hstep : ∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then sg.window.val
        else sg.window.val * 2 ^ row.agreed.send_shift.val) ∧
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
      (step = .Go → reply = .None))
    (hseg : SegRel sg seg)
    -- The processed row's records.
    (goRecords : (GoRowRecords cookieKey deviceMtu)) :
    TakenQuietWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  have hRows := hRowsPlus.rows
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hn : row.now.val ≤ eff.val := by
    rw [F.eff_eq]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
  have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
    (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
  obtain ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hg⟩ := hstep
  by_cases hgoS : step = .Go
  case neg =>
    exact absurd (TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go (mem := mem)
      { row with now := eff } hsr timedSlot sg sack sack_len w mw wl1 ack cm h2 h3 h9 h10) hgoS
  obtain rfl := hg hgoS
  obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm
    hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hceOn hgen hverd
    hflags hact ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩ rfl
    hseg
  -- The processed row is not SYN-RECEIVED: SND.UNA moved past ISS (`synRecv_go_send`).
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have readsR := hRowsPlus.reads hslot hlastR
  have hm1 := TcpLayerTopTimersTickRfc.rmi_now_bump hm hn
  have hmem : inc ∈ cs (slotRecordId at_ row) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨_, _, _, htrL⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hrfin : ({ row with now := eff } : conn.Conn Bf Rn).recv.fin = false :=
    TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws)
      htrL.events_ok hm1 hsr env.phase
  have hnoKept : ¬ TcpLayerArrive.KeptFin ({ row with now := eff } : conn.Conn Bf Rn) :=
    TcpLayerTopRowReads.noKeptFin_of_far ((readsR.syn_recv_fresh hsr).early_far)
  have past : TcpLayerOldSyn.PastSyn ({ row with now := eff } : conn.Conn Bf Rn) sg seg :=
    TcpLayerOldSyn.pastSyn_of_process (config.receive_bytes (slotRecordId at_ row)) key hm1 env hrfin hseg hflags.1
      (hact false [] none)
  have hgv : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict ({ row with now := eff } : conn.Conn Bf Rn)
      seg := by
    cases hv : rxVerd ({ row with now := eff } : conn.Conn Bf Rn) seg with
    | accept => exact Or.inl hv
    | outsideWindow =>
      exact Or.inr ⟨hv, TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk
        (config.receive_bytes (slotRecordId at_ row)) key (Or.inr env.phase) env.time_wait eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival false [] none (hact false [] none) hv hflags.1
        (past.no_syn (rxInWin_of_outside hv)) hflags.2⟩
    | rejectSendAck => exact absurd hv hverd.1
    | dropMissingTs => exact absurd hv hverd.2
  obtain ⟨c2a, hgoA, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoHost.synRecv_ack_go
      (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot sack sack_len h1 h2 h3 h4
  have hwfR := hRows.slot_wf at_ row hslot
  have hroomR := (hwfR.connected hft).window_storage
  have hlo : 4294967296 ≤ row.recv.next.val := by
    have hc := env.recv_cycle
    have hi := env.recv_irs_nxt
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    change seq.CYCLE.val ≤ row.recv.irs.val at hc
    change row.recv.irs.val ≤ row.recv.next.val at hi
    omega
  have kept := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) (c' := c') hsr timedSlot hlo
    env.recv_win hwfR.early_runs hroomR
    (TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm1.early_above_next hft))
    hseg hflags.1 past hflags.2 (fun _ => env.fin) hgv hrfin hnoKept F.text_fit hgoA hgen
  have notWaiting : c'.state ≠ .FinWait2 := by
    intro waiting
    obtain ⟨_, sent⟩ := kept.fw2_sent waiting
    rcases env.fin with none | queued
    · exact conn.Fin.noConfusion (none.symm.trans sent)
    · exact conn.Fin.noConfusion (queued.symm.trans sent)
  -- The path retry: our SYN was not acknowledged before (SND.UNA = ISS, SND.MAX at most
  -- ISS + 1), so the table is empty and idle (`RowPathRetry.bare_of_unacked`), the ACK stage's
  -- `Flight::acknowledge` on it returns it unchanged (`acknowledge_idle`), and the receive tail
  -- keeps it (`synRecv_go_flight_post`). The processed row's SND.UNA is past ISS and its SND.MAX is
  -- the old one, so no position from SND.UNA to SND.MAX is left to be outstanding.
  have hretry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) c' (init ++ [inc']) := by
    intro retry
    have wfF := hwfR.flight
    have unaIss : row.send.una.val = row.send.iss.val :=
      congrArg UScalar.val (show row.send.una = row.send.iss from env.una_iss)
    have una : row.send.una.val ≤ row.send.iss.val := le_of_eq unaIss
    have synMax : row.send.max.val ≤ row.send.iss.val + 1 := readsR.synrecv_max hsr
    obtain ⟨-, idle, -⟩ := (retry.last hft).bare_of_unacked wfF una synMax
    obtain ⟨⟨ackF, pendingF, ackRun⟩, -⟩ :=
      TcpLayerTopHandshakeSynRecvGoFlight.synRecv_go_flight_post
        (c := ({ row with now := eff } : conn.Conn Bf Rn)) (c' := c') hsr timedSlot hlo
        env.recv_win hwfR.early_runs hroomR
        (TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm1.early_above_next hft))
        hseg hflags.1 past hflags.2 hgv hrfin hnoKept F.text_fit hgoA hgen
    have same := TcpLayerTopHandshakeSynRecvGoFlight.acknowledge_idle
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row.flight ackF idle
    have tracked : c'.flight = row.flight :=
      (Prod.mk.inj (TcpLayerArrive.ok_inj (ackRun.symm.trans same))).2
    have maxKept : c'.send.max.val = row.send.max.val := congrArg UScalar.val kept.max
    have unaPast : row.send.una.val < c'.send.una.val := kept.una_gt
    exact TcpLayerPathRetry.RowRetry.of_unacked wfF hft una synMax tracked
      (fun _ at' sent _ => by
        have recorded : c'.send.fin = .Sent at' := sent
        rw [kept.fin] at recorded
        rcases env.fin with none | queued
        · exact conn.Fin.noConfusion (none.symm.trans recorded)
        · exact conn.Fin.noConfusion (queued.symm.trans recorded))
      (fun _ _ pos low high => by omega) retry
  obtain ⟨sfT, htkT, hobsT⟩ := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
  have harr := htake_arr _ _ htkT
  obtain ⟨_, hb, _, _, _, _⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F
      hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .process ceHon q samp
  obtain ⟨hR1, hAt, hOT, hstepRec⟩ :=
    TcpLayerTopRowsInvPlusProc.arrive_process_step_records_of_out (b := .Upward (.Transport proto dg))
      (x := TcpLayerOldSyn.processedRx { row with now := eff } eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival ceHon q samp) (hs'_gen := F.generation) (hs'_ck := F.cookies2)
        (hs'_dev := F.device_mtu2)
      (handoffIssued := Or.inr fun _ =>
        TcpLayerTopDataGeneralProcHost.iss_issued_of_synReceived_ack hRows hslot hsr hm h2 h3)
      hRel hR hRows hNB hDue hslot hft hcs_nm hm hb hout
      (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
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
      (fun _ => ⟨goRecords F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq
        hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hceOn hgen hverd hflags hact
        ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩ rfl hseg
        ceHon q samp rest inc' urg hout, fun _ _ waiting => (notWaiting waiting).elim⟩)
      hretry
  have marker (live : c'.incarnation.state ≠ .Closed) : c'.incarnation.wait_v6 = row.incarnation.wait_v6 := by
    rcases TcpEffect.arrive_open_general_with_syn_received_marker hgen hsr with equal | listening | closed
    · exact equal
    · change c'.state = .Listen at listening
      rcases kept.state with (state | state | state) | ⟨_, state | state⟩ <;>
        exact conn.State.noConfusion (state.symm.trans listening)
    · exact (live closed).elim
  exact ⟨_, _, harr, (TcpLayerFlow.tcpTopInvPlus_of_flowsObs hobsT (TcpTopInvPlus.of_step hR1 hstepRec hRowsPlus.2)), hAt, hOT,
    clears_waits_of_write hslot ((hobsT.2.2 at_).trans (F.back_at _))
      (fun j ne => (hobsT.2.2 j).trans (F.back_other _ j ne)) (waitedRow_marker marker)⟩

#print axioms synRecv_arm_process_taken_plus
end TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet
