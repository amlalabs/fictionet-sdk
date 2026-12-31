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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Quiet.SynRecvArmProcessTakenPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The records of the processed SYN-RECEIVED row (route 1)

`goRowRecords`: `TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.GoRowRecords`. RFC 9293 section 3.10.7.4,
fifth check, SYN-RECEIVED: an ACK with SND.UNA < SEG.ACK =< SND.NXT moves the row to
ESTABLISHED (or FIN-WAIT-1 after a CLOSE, CLOSE-WAIT or CLOSING with the peer's FIN). Before
it SND.UNA = ISS and SND.MAX = ISS + 1, so after it SND.UNA = SND.MAX: nothing is outstanding.

* The record keeps its `Agreed` (`ProcOut.agreed`: the peer's SYN is processed).
* `RowPathCong`, `RowSackCong`: `TcpLayerTopRowsInvPlusArriveSynRecvRowRecords`.
* `RowRecovery`: NewReno, Limited Transmit, the RTO origin and RecoveryPoint across an ACK of
  new data (`TcpLayerTopRowRecoveryAck.adv_syncs`); the rest is empty with nothing outstanding.
* `RowReads`: the clauses of the states the row can reach.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralGo
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvGoRows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The premises of `GoRowRecords`, concluding the loss-recovery record. -/
def GoRowRecovery (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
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
    TcpLayerTopRowRecovery.RowRecovery c' inc'

/-- The premises of `GoRowRecords`, concluding the row reads. -/
def GoRowReads (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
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
    TcpLayerTopRowReads.RowReads deviceMtu c' inc'

/-- A record in the SYN-RECEIVED phase has processed the peer's SYN. -/
theorem peerSyn_of_synReceived {a : Agreed} {p : List Event} (h : phase a p = .synReceived) :
    (peerSyn p).isSome = true := by
  unfold phase at h
  cases hps : (peerSyn p).isSome
  · simp [hps] at h
    split at h
    · simp_all
    · split at h <;> cases h
  · rfl

/-- **The records of the processed SYN-RECEIVED row** (see the module comment), from the
loss-recovery record and the row reads. -/
theorem goRowRecords_of (recovery : (GoRowRecovery cookieKey deviceMtu)) (reads : (GoRowReads cookieKey deviceMtu)) :
    (TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.GoRowRecords cookieKey deviceMtu) := by
  unfold TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.GoRowRecords
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc hret hce_eq hbelow hnet_pair htake
    wr hrw hnot env hnc hopen hce'1 hceOn hgen hverd hflags hact hstep hreply hseg
    ceHon q samp rest inc' urg hout
  have hag : inc'.agreed = inc.agreed := hout.agreed (peerSyn_of_synReceived env.phase)
  exact ⟨recovery F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc hret hce_eq hbelow
      hnet_pair htake wr hrw hnot env hnc hopen hce'1 hceOn hgen hverd hflags hact hstep hreply
      hseg ceHon q samp rest inc' urg hout,
    reads F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc hret hce_eq hbelow
      hnet_pair htake wr hrw hnot env hnc hopen hce'1 hceOn hgen hverd hflags hact hstep hreply
      hseg ceHon q samp rest inc' urg hout,
    TcpLayerTopRowsInvPlusArriveSynRecvRowRecords.synRecvGo_rowPathCong F hRel hR hRowsPlus hslot
      hsr hcs_nm hm env hgen hverd hflags hact hstep hseg hout,
    TcpLayerTopRowsInvPlusArriveSynRecvRowRecords.synRecvGo_rowSackCong F hRel hR hRowsPlus hslot
      hsr hcs_nm hm env hgen hverd hflags hact hstep hseg hout hag⟩

end TcpLayerTopRowsInvPlusArriveSynRecvGoRows
