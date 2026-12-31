import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Event.Trace
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Acks
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.RecvOkCrossing
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Log
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopAgreedSameBase (Same)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeSynRecvCrossingArm (crossingDecision)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome crossingMarked)
open TcpLayerTopHandshakeSynRecvClassifyEnv (SynRecvEnv)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvCrossingAgreed

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section native

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## What `crossing_syn_ack` does to the agreement -/

/-- `crossing_syn_ack` on a row marked `Arrived` keeps Timestamps and Window Scale as the
peer's initial SYN decided them (arrive.rs `crossing_syn_ack`). -/
theorem crossing_syn_ack_agreed (c c' : conn.Conn B E) (sg : arrive.Seg)
    (arrived : c.incarnation.send_cold.crossing = .Arrived)
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM c sg = ok c') :
    c'.agreed.stamps = c.agreed.stamps ∧ c'.agreed.send_shift = c.agreed.send_shift ∧
      c'.agreed.receive_shift = c.agreed.receive_shift ∧ c'.agreed.scaling = c.agreed.scaling := by
  obtain ⟨syn, ece, cwr, -, -, -, refresh⟩ :=
    TcpEffect.crossing_syn_ack_settled iR iM eR eM arrived h
  obtain ⟨ha, -, -, -⟩ :=
    TcpLayerTopHandshakeSynRecvCrossingArm.crossingSettled_ecn c syn ece cwr
  obtain ⟨e, -, -⟩ := TcpLayerTopHandshakeSynRecvCrossingArm.refresh_frame iR iM eR eM _ _ refresh
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((congrArg (fun r : conn.Conn B E => r.incarnation.agreed.stamps) e).trans rfl).trans
      ((congrArg (·.stamps) ha).trans rfl)
  · exact ((congrArg (fun r : conn.Conn B E => r.incarnation.agreed.send_shift) e).trans rfl).trans
      ((congrArg (·.send_shift) ha).trans rfl)
  · exact ((congrArg (fun r : conn.Conn B E => r.incarnation.agreed.receive_shift) e).trans rfl).trans
      ((congrArg (·.receive_shift) ha).trans rfl)
  · exact ((congrArg (fun r : conn.Conn B E => r.incarnation.agreed.scaling) e).trans rfl).trans
      ((congrArg (·.scaling) ha).trans rfl)

#print axioms crossing_syn_ack_agreed

end native

/-! ## The `Agreed` of the final row -/

/-- The `Agreed` the final row holds: SendMSS and the PAWS policy of the
record, the window shifts and Snd.TS.OK of the row `crossing_syn_ack`
leaves. -/
def crossingAgreed {B E : Type} (a : Agreed) (c' : conn.Conn B E) : Agreed :=
  { a with
    rcvShift := c'.agreed.receive_shift.val
    sndShift := c'.agreed.send_shift.val
    tsOk := match c'.agreed.stamps with | .On => true | .Off => false }

variable {M Bf Rn Rw Ow : Type}

/-- `SynRecvCrossingLog` from the host's reading of the new log: the SYN
option agreement of the non-crossing case is vacuous (the SYNs crossed), and
the record's ACK deadlines (RFC 9293 section 3.8.6.3, MUST-40) carry over from
`Recoverable` before the step to the log read under `a'`, which reads every
prefix the ACK rules look at as the record's `Agreed` does. -/
theorem crossing_log {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {a' : Agreed}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hcl : row.state ≠ .Closed)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hne : x.d.action ≠ .process) (hc : crossingSyns inc.proto = true)
    (hsame : Same inc.agreed a' inc.proto)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m]))
      (Function.update cs (slotRecordId at_ row)
        (init ++ [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m])) (tcpCookieTags cookieKey)) :
    TcpLayerTopHandshakeSynRecvCrossingArm.SynRecvCrossingLog mem config key cookieKey deviceMtu l now cs
      (slotRecordId at_ row) init inc x m (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
  refine ⟨hreads, ?_, ?_⟩
  · intro h0
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne, hc] at h0
    cases h0
  · intro hrec
    have ht : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    obtain ⟨hdl, -, -⟩ := TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
      hrel.clock_inv hR hRows ht hrec
    have hmem : inc ∈ cs (slotRecordId at_ row) := by
      rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines hrel hR hRows hslot hcl hcs_nm hm hrec
    obtain ⟨h1, h2⟩ := TcpLayerTopDataGeneralGo.ackDeadlines_snoc_rx_at_t
      (es := [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      (hdl _ hm.in_names inc hmem) hfresh hxt
    have hS := take_same x hsame
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    exact ⟨ackDeadlines_same hS h1, fresh_same hS h2⟩

#print axioms crossing_log

/-- The crossing SYN,ACK step's reading of the record's log, under
`a' := crossingAgreed inc.agreed c'` (the `Agreed` of the final row): the
marked SYN,ACK is the log's crossing SYN,ACK; `a'` reads the log before it as
the record's `Agreed` does; `AgreedOk` of `a'` holds at every prefix of that
log and after the arrival; and the decision meets `RecvOk` under `a'`. Named
inputs: `AwaitedLog row inc.proto` and that a row without window scaling has
send shift 0. -/
theorem crossing_agreed_parts {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row c1 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {eff : U64} {rs : ReceiveState} {sg : arrive.Seg} {arv : Arrival} {reply : arrive.Reply}
    {net : Network} {bts : Bytes}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnet : network inc.pair = some net)
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg arv reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg = ok c')
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (aw : AwaitedLog row inc.proto)
    (hsshift : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0) :
    crossingSynAck inc.proto (crossingDecision { row with now := eff } eff.val bts arv rs.queued) = true ∧
    Same inc.agreed (crossingAgreed inc.agreed c') inc.proto ∧
    (crossingAgreed inc.agreed c').tsOk = inc.agreed.tsOk ∧
    (∀ pe ∈ withPrefix inc.proto,
      AgreedOk net.version (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).rcvShiftWanted (pe.1 ++ [pe.2])
        (crossingAgreed inc.agreed c')) ∧
    AgreedOk net.version (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).rcvShiftWanted
      (inc.proto ++ [.received (crossingDecision { row with now := eff } eff.val bts arv rs.queued)])
      (crossingAgreed inc.agreed c') ∧
    RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) (crossingAgreed inc.agreed c') inc.proto
      (crossingDecision { row with now := eff } eff.val bts arv rs.queued) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hns : row.state ≠ .SynSent := by rw [hsr]; intro h0; cases h0
  obtain ⟨-, hrcv, hsnd, hts0, -, hest⟩ := hm.agreed_sync hft hns
  have hscal := (hm.agreed_scaling_sync hft hns).1
  have hrshift := hRows.receive_shift_sync at_ row hslot hft
  have hunset := unsettled_of_awaited aw
  have hestF : established inc.agreed inc.proto = false := by
    cases he : established inc.agreed inc.proto
    · rfl
    · have := hest he aw.crossed; rw [hunset] at this; cases this
  obtain ⟨hoursWs, hstampsOn⟩ := hm.crossing_offers hft hestF aw.crossed hunset
  have hag0 := agreedOk_prefixes_of_hostReads hR hm.in_names (by rw [hcs_nm]; simp) hnet
  have hne : inc.proto ≠ [] := by
    intro h0
    have hc := aw.crossed
    rw [h0] at hc
    simp [crossingSyns, rxs] at hc
  have hagP := agreedOk_of_prefixes hne hag0
  -- The final row.
  have e1 := crossing.row.eq
  have hArr : c1.incarnation.send_cold.crossing = .Arrived :=
    (congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold.crossing) e1).trans rfl
  have hagr1 : c1.agreed = row.agreed := (congrArg (fun r : conn.Conn Bf Rn => r.agreed) e1).trans rfl
  have hoff1 : TcpLayerUser.connSynTimestampOffer c1 = TcpLayerUser.connSynTimestampOffer row :=
    (congrArg TcpLayerUser.connSynTimestampOffer e1).trans rfl
  obtain ⟨hSt, hSS, hRS, -⟩ := crossing_syn_ack_agreed _ _ _ _ c1 c' sg hArr hfin
  rw [hagr1] at hSt hSS hRS
  -- The SYN,ACK's options.
  obtain ⟨mSyn, mAck⟩ := synAck_of_mask sg.flags crossing.flags
  have hsa : arv.segment.isSynAck = true := by
    unfold Segment.isSynAck; rw [hseg.flags, mSyn, mAck]; rfl
  have hsyn : arv.segment.header.flags.syn = true := by rw [hseg.flags]; exact mSyn
  have hiso : sg.stamps.isSome = !arv.segment.tsValues.isEmpty := by
    have h := hseg.stamps
    cases hs : sg.stamps with
    | none =>
      rw [hs] at h
      rw [List.head?_eq_none_iff.mp h.symm]
      rfl
    | some pr =>
      rw [hs] at h
      cases ht : arv.segment.tsValues with
      | nil => rw [ht] at h; cases h
      | cons _ _ => rfl
  have hTS : (crossingAgreed inc.agreed c').tsOk = inc.agreed.tsOk := by
    have e0 : (crossingAgreed inc.agreed c').tsOk =
        (match c'.agreed.stamps with | .On => true | .Off => false) := rfl
    rw [e0, hts0, hSt]
    cases row.agreed.stamps <;> rfl
  have hon : inc.agreed.tsOk = true → (peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
      (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true := by
    rw [hts0]
    cases hr : row.agreed.stamps with
    | Off => intro h0; cases h0
    | On => intro _; exact hstampsOn hr
  have hwsOn : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true →
      (crossingAgreed inc.agreed c').rcvShift = inc.agreed.rcvShift ∧
        (crossingAgreed inc.agreed c').sndShift = inc.agreed.sndShift := fun _ =>
    ⟨(congrArg UScalar.val hRS).trans hrcv.symm, (congrArg UScalar.val hSS).trans hsnd.symm⟩
  have hoff : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = false →
      row.agreed.scaling = .Off := by
    intro hW
    cases hsc : row.agreed.scaling with
    | Off => rfl
    | On => rw [any_of_peerWsOffered (hscal.mp hsc)] at hW; cases hW
  have hwsOff : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = false →
      (crossingAgreed inc.agreed c').rcvShift = 0 ∧ (crossingAgreed inc.agreed c').sndShift = 0 := by
    intro hW
    have hOff := hoff hW
    refine ⟨?_, ?_⟩
    · show c'.agreed.receive_shift.val = 0
      rw [hRS, hrshift, hsr, hOff]
    · show c'.agreed.send_shift.val = 0
      rw [hSS]; exact hsshift hOff
  have hsame : Same inc.agreed (crossingAgreed inc.agreed c') inc.proto :=
    same_crossing (p := inc.proto) rfl rfl hTS hwsOn
  -- The marked SYN,ACK is the log's crossing SYN,ACK.
  have hiu := env.send_iss_una
  have hun := env.send_una_nxt
  have hnm := env.send_nxt_max
  have hsp := env.send_span
  have hui := congrArg UScalar.val env.una_iss
  obtain ⟨hfinSeq, hacked⟩ := synReceived_facts env.phase
  have hcsa : crossingSynAck inc.proto
      (crossingDecision { row with now := eff } eff.val bts arv rs.queued) = true :=
    crossingSynAck_of_awaited { row with now := eff } inc.proto sg _ (aw.now eff) hseg hsa crossing.rst
      crossing.peer crossing.covers (by omega) env.send_max_lim (by omega) crossing.checks.1
      crossing.checks.2 rfl hfinSeq hacked
  have hpo : passiveOpen inc.proto = false := aw.active
  have hans : rxVerd { row with now := eff } arv.segment = .outsideWindow ∨
      rxInWin { row with now := eff } arv.segment = true := by
    rcases crossing.answered with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hact := actionOk_crossing (net := net) (config.receive_bytes (slotRecordId at_ row)) key env eff.val bts arv crossing.rst hsyn hpo
    crossing.checks.1 crossing.checks.2 hans
  have hrecvA := recvOk_crossing net (config.receive_bytes (slotRecordId at_ row)) key env eff.val bts arv hrecv rfl hdisc
    (isHandshakeSyn_of_crossing hcsa crossing.rst) crossing.checks.2 hact
  refine ⟨hcsa, hsame, hTS,
    agreedOk_prefixes_crossing aw.proc_initial aw.ours_first aw.no_synack hsame hag0,
    agreedOk_snoc_crossing hagP hcsa (by show RxAction.replyAck ≠ .process; decide) aw.crossed rfl hoursWs
      (by exact hsa) hTS hon hwsOn aw.no_synack hwsOff,
    TcpLayerTopAgreedSameEventTrace.recvOk_agreed_of_noSample net _ inc.agreed _ hsame rfl hrecvA⟩

#print axioms crossing_agreed_parts

/-- `SynRecvCrossingLog` of the marked arm, from the arm's premises, under
`a' := crossingAgreed inc.agreed c'`, with the marked SYN,ACK the log's
crossing SYN,ACK and `Same inc.agreed a' inc.proto`. Named inputs: the
awaited row's log (`AwaitedLog`), a row without window scaling has send shift
0, and an awaited row was not reopened from TIME-WAIT. -/
theorem crossing_step_log {mem : memory.Memory M Bf Rn Rw Ow}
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
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    (F : TcpLayerTopHandshakeSynRecvFront.SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes
      syns traffic segIn decoded seg at_ row eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)))
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg seg)
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg
      (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg = ok c')
    (aw : AwaitedLog row inc.proto)
    (hsshift : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0) :
    crossingSynAck inc.proto
        (crossingDecision { row with now := eff } eff.val segIn.bytes
          (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued) = true ∧
      Same inc.agreed (crossingAgreed inc.agreed c') inc.proto ∧
      TcpLayerTopHandshakeSynRecvCrossingArm.SynRecvCrossingLog mem config key cookieKey deviceMtu l now cs
        (slotRecordId at_ row) init inc
        (crossingDecision { row with now := eff } eff.val segIn.bytes
          (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued) segIn.ip
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc (crossingAgreed inc.agreed c')
          (crossingDecision { row with now := eff } eff.val segIn.bytes
            (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued) segIn.ip) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hcl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
  have hclk := hRel.clock_inv
  have hnow_le_t : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    rw [hclk.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  -- The decision's host-side facts.
  obtain ⟨hxt0, -, hfits, hretR, hdisp, hnet⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows
      hft hm hloc_eq hret hbelow_eq hnet_pair .replyAck false rs.queued none
  have hxt : (crossingDecision { row with now := eff } eff.val segIn.bytes
      (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).t =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := hxt0
  have hfits' : (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).seg.header.dstPort =
        inc.pair.localSocket.port ∧
      (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).seg.header.srcPort =
        inc.pair.remoteSocket.port ∧
      segIn.ip.localAddress = inc.pair.localSocket.address := hfits
  have hpair : (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).pair = inc.pair :=
    F.pair_eq.trans (hm.pair_eq hft)
  have hrecv : Received (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)) segIn.bytes
      (.accept (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival.segment) := by
    obtain ⟨n, hn, hrc⟩ := F.accepted
    rw [hpair, hnet] at hn
    obtain rfl := Option.some.inj hn
    exact hrc
  have hdisc : (discardsSyn (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival ||
      ((TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup)) = false := by
    rw [F.disc, Bool.false_or]
    have localUnicast := (Bool.or_eq_false_iff.mp hunicast).2
    rw [localUnicast, Bool.and_false]
  obtain ⟨hcsa, hsame, hTS, hag, hagNew, hrecvA⟩ := crossing_agreed_parts hR hRows hslot hsr hcs_nm hm hnet env
    hseg crossing hfin hrecv hdisc aw hsshift
  -- The log facts of the row match.
  have hinc_mem : inc ∈ cs (slotRecordId at_ row) := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, -, htr0⟩ := (hR.1 _ hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj hnet0
  have hss := hm.state_sync hft
  have htw : timeWait inc.agreed inc.proto = false := by rw [hss.1, hsr]
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    rw [hss.2.2.1, hss.2.2.2, hsr]; simp
  have hph : phase inc.agreed inc.proto ≠ .start := by rw [env.phase]; intro h0; cases h0
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.iss_le_una
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.una_le_next hwf0.next_le_max
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := (span_of_room hwf0.send_room)
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hm.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnil := (hm.unsent_syn_no_syns hft heq_im).1
      have hc := aw.crossed
      unfold crossingSyns at hc
      rw [hnil] at hc
      cases hc
  have hfromTw : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw
    · rfl
    · have hact : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
        ⟨hslot, hcl, by rw [hcs_nm]; simp, hm⟩
      have hp := env.passive.mpr (hRows.reopen_saved_sync at_ row inc hact hf).2.1
      rw [aw.active] at hp
      cases hp
  have hreo : inc.start ≠ .reopened := by
    intro h0
    have := hm.syn_recv_reopened hsr h0
    rw [hfromTw] at this; cases this
  -- The times of the log before the arrival.
  have htime_host : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te →
      te ≤ (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).t :=
    fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t)
  have htime_tr : ∀ y ∈ entries inc.log, y.time ≤
      (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).t := by
    intro y hy
    have h1' := TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hclk.host_time_le hm.in_names
      inc hinc_mem y hy
    rw [hxt]; exact Nat.le_trans h1' hnow_le_t
  have htime_p : ∀ last, inc.proto.getLast? = some last → last.time ≤
      (crossingDecision { row with now := eff } eff.val segIn.bytes
        (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued).t := by
    intro last hl
    have h1' := TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hclk.host_time_le hm.in_names
      inc hinc_mem last (List.mem_of_getLast? hl)
    rw [hxt]; exact Nat.le_trans h1' hnow_le_t
  -- The ports of the log with the arrival.
  have hports : ConnectionPortsOk (inc.proto ++ [.received (crossingDecision { row with now := eff } eff.val
      segIn.bytes (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued)]) := by
    have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hm.in_names inc hinc_mem
    unfold ConnectionPortsOk; dsimp only
    have hall : ∀ q ∈ (inc.proto ++ [Event.received (crossingDecision { row with now := eff } eff.val
        segIn.bytes (TcpLayerTopHandshakeSynRecvFront.arrOf srcA dstA segIn seg).arrival rs.queued)]).filterMap
        (fun (e : Event) => match e with
          | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
          | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
          | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
      intro q hq
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
      rcases List.mem_append.mp he with he | he
      · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
        cases en with
        | sent s n =>
          simp [Entry.event?] at hev; subst hev
          simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.1 s n hen; rw [← hfe, h1.1, h1.2.1]
        | received r m0 =>
          simp [Entry.event?] at hev; subst hev
          simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.2 r m0 hen; rw [← hfe, h1.1, h1.2.1]
        | wire w =>
          simp [Entry.event?] at hev; subst hev
          have hsh := htr0.1 (.wire w) hen
          cases w <;> simp at hsh hfe
        | user _ uc =>
          cases uc <;> simp [Entry.event?] at hev
          subst hev; simp at hfe
        | _ => simp [Entry.event?] at hev
      · simp only [List.mem_singleton] at he; subst he
        simp only [Option.some.injEq] at hfe
        rw [← hfe, hfits'.1, hfits'.2.1]
    intro a ha b hb; rw [hall a ha, hall b hb]
  have hlocal : segIn.ip.localAddress =
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localAddress := by
    rw [hfits.2.2]
    unfold network at hnet
    cases hla0 : inc.pair.localSocket.address <;> cases hra0 : inc.pair.remoteSocket.address <;>
      simp [hla0, hra0] at hnet
    · rw [← hnet]; rfl
    · rw [← hnet]; rfl
  have hreads := TcpLayerTopHandshakeSynRecvCrossingLog.synRecvCrossing_hostReads (m := segIn.ip)
    (hts_eq := hTS)
    (crossingAgreed inc.agreed c') hR hm.in_names hcs_nm hnet hreo (hm.syn_recv_not_resumed hsr) hsame hag
    hagNew hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hla htw hph hm.no_abort_call
    hm.no_pending_obl hflt hrecvA (challengeArrivalOk_crossing _ _ _ _ _ _ _ _ _) htime_host htime_tr
    htime_p hports hlocal hretR (by show RxAction.replyAck ≠ .process; decide)
    ⟨by show RxAction.replyAck ≠ .toListen; decide, by show RxAction.replyAck ≠ .reopen; decide⟩ hfits' hRows.handOffs_complete hdisp
  have hc := aw.crossed
  exact ⟨hcsa, hsame, crossing_log hRel hR hRows hslot hcl hcs_nm hm hxt
    (by show RxAction.replyAck ≠ .process; decide) hc hsame hreads⟩

#print axioms crossing_step_log

end TcpLayerTopHandshakeSynRecvCrossingAgreed
