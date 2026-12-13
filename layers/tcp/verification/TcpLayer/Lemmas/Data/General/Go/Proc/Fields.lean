import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.DataKept
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Slice.Arm
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Fields of the advancing ACK's processed row (`TcpLayerTopDataGeneralGoProcFields`)

Two of the `RowMatchesInc` fields `TcpLayerTopDataGeneralGoAdvReact.goStep_adv`
leaves to its caller, for the ESTABLISHED row the run leaves, whatever the
congestion state, the ECN agreement and the reaction entries:

* `adv_kept_fin_backed`: `kept_fin_backed`. The segment carries no FIN and
  the text stage keeps the right edge of the receive window while RCV.NXT
  only moves up, so no FIN is kept after the run when none was kept before
  (`TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame`);
  the field is then vacuous.
* `adv_owed_sync`: `owed_sync`. The processed receive owes nothing new
  (RFC 9293 section 3.10.7.4, `ended_and_owed_snoc_process_open`), its
  reaction entries add only `cwndReduced` events, which owe nothing
  (`owedReplies_cwnd`), and the run keeps `ack_owed` (`go_slice_arm`) and,
  without text, RCV.NXT (`go_slice_ecn_tail`). With text, RCV.NXT moves forward
  inside the offered window, whose edge the run keeps, so each owed ACK stays at
  or below it in 32-bit serial order (`owedWindow_after_receive`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoProcFields

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## `kept_fin_backed` -/

section Kept

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGo (goStep_slice_recv)
open TcpLayerSackInv (boardOf RunsInv)

variable {M Bf Rn Rw Ow : Type}

/-- **`RowMatchesInc.kept_fin_backed` of the advancing ACK's row**: the run of
`GoStep`'s ESTABLISHED slice before the peer's FIN on `TailGeometry` leaves a
kept FIN only with its backing run (the text stage's frame,
`goStep_slice_recv_tail`), so the field holds of the row it leaves against
any log. -/
theorem adv_kept_fin_backed {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (l' : List (CallsEv Msg)) (nm' : Nat) (inc' : Inc Msg) :
    Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  obtain ⟨_, text, _, stage, _, textFacts, tailIn, tailOut⟩ :=
    TcpLayerTopDataGeneralGo.goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce
      hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  obtain ⟨_, _, _, _, _, _, _, frame⟩ := textFacts
  obtain ⟨shape, _, _, backed, -⟩ := frame
  have stateText : TcpLayerTopDataGeneralGoTakesText.AckMove c.state text.state := by
    rw [shape]
    exact stage.2.2.2.1
  have rowEq := TcpLayerTopDataGeneralGo.tail_any_frame tailIn tailOut
  intro _ present
  rw [rowEq] at present ⊢
  exact backed present

#print axioms adv_kept_fin_backed

/-- **`RowMatchesInc.early_fin_below_edge` of the advancing ACK's row**: the text stage
keeps the FIN marker or clears it (`TextStageFrame`) and keeps the right window edge. -/
theorem adv_early_fin_below_edge {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (l' : List (CallsEv Msg)) (nm' : Nat) (inc' : Inc Msg) :
    Fld.early_fin_below_edge.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  obtain ⟨_, text, _, stage, _, textFacts, tailIn, tailOut⟩ :=
    TcpLayerTopDataGeneralGo.goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce
      hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  obtain ⟨_, _, _, _, _, _, _, frame⟩ := textFacts
  obtain ⟨shape, _, _, _, mark6⟩ := frame
  have stateText : TcpLayerTopDataGeneralGoTakesText.AckMove c.state text.state := by
    rw [shape]
    exact stage.2.2.2.1
  have rowEq := TcpLayerTopDataGeneralGo.tail_any_frame tailIn tailOut
  have hft : HasFourTuple c.state := by rcases hest.1 with e | e <;> rw [e] <;> trivial
  intro _ hrf
  obtain ⟨s_recv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s_fin, -⟩ := stage
  have e6 : text.recv.edge = c.recv.edge := by
    rw [shape]; dsimp only; rw [s_recv]
  have f6 : text.recv.fin = c.recv.fin := by
    rw [shape]; dsimp only; rw [s_recv]
  rw [rowEq] at hrf ⊢
  change text.recv.fin = false at hrf
  change text.recv_cold.early_fin = seq.FAR ∨
    (text.state ≠ .SynSent ∧ text.recv_cold.early_fin.val < text.recv.edge.val)
  rw [f6] at hrf
  rcases mark6 with (m | m) | m
  · rw [m, s_fin]
    rcases hmatch0.early_fin_below_edge hft hrf with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(stateText.takesText hest.takesText).ne_synSent, (by rw [e6]; exact h)⟩
  · exact Or.inl m
  · exact Or.inr ⟨(stateText.takesText hest.takesText).ne_synSent, m⟩

#print axioms adv_early_fin_below_edge

end Kept

/-! ## `owed_sync` -/

section Owed

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerSackInv (RunsInv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`RowMatchesInc.owed_sync` of the advancing ACK's row**, for the record's
new log `inc.log ++ .received x m :: es` with any reaction entries `es`
(RTT samples, urgent reports, congestion steps, `cwndReduced`, loss
detections): the processed receive and its reaction owe nothing new, the run
keeps `ack_owed`, and without text it keeps RCV.NXT. An ESTABLISHED row with
SND.UNA past ISS owes no SYN-ACK (SND.NXT is at least SND.UNA, `hun_nx`).
With text, RCV.NXT moves up to at most the offered edge, which the run keeps. -/
theorem adv_owed_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hun_nx : c.send.una.val ≤ c.send.next.val)
    -- an owed <SYN,ACK> heads the log, before our FIN (`RowReads.synack_head`)
    (hhead : TcpLayerTopRowSynUnacked.SynAckOwedHead inc)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hact : x.d.action = .process) (hxv : x.d.verdict = rxVerd c x.seg)
    (hxn : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.owed_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; unfold rowPhase; rcases hest.1 with he | he <;> rw [he]
  -- accepted, the owed replies are kept; outside the window an ACK of RCV.NXT is owed
  have howedAll : ∀ r ∈ TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x]),
      r ∈ TcpProtoSpec.owedReplies inc.agreed inc.proto ∨
        (rxInWin c x.seg = false ∧ r = .ack x.d.rcvNxt) := by
    rcases hverd with hacc | ⟨hout, -⟩
    · obtain ⟨-, -, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact (hxv.trans hacc) hphase hm.not_ended
      intro r hr
      rw [a4] at hr
      exact Or.inl hr
    · obtain ⟨-, -, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact (hxv.trans hout) hphase hm.not_ended
      intro r hr
      rw [a4, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr ⟨rxInWin_of_outside hout, hr⟩
  obtain ⟨-, -, -, ⟨hmono, hcap, hedge'⟩, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm
    hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  have harm : c.ack_owed = true → c'.ack_owed = true :=
    (TcpLayerTopDataGeneralGo.go_slice_arm lwB lwE env hm hwf hruns hroom
      hle hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes).2.2.1
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  dsimp only [Fld.holds]
  intro _ r hr
  have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  rw [hagrI, TcpLayerTopDataGeneralGoAckObs.proto_procInc,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws] at hr
  rcases howedAll r hr with hr | ⟨hout, rfl⟩
  swap
  · -- outside the window: the run owes the ACK, and the zero window keeps RCV.NXT
    have hao := (TcpLayerTopDataGeneralGo.go_slice_untaken_owed lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd
      hbytes hout).1
    have hw0 : rxRcvWnd c = 0 := by
      rcases hverd with hacc | ⟨-, -, hw0, -⟩
      · rw [rxInWin_of_accept hacc] at hout; cases hout
      · exact hw0
    unfold rxRcvWnd at hw0
    have hnext : c'.recv.next = c.recv.next := UScalar.eq_of_val_eq (by omega)
    refine Or.inl ⟨_, rfl, hao, ?_, ?_⟩
    · rw [hxn, hnext]; unfold le32; simp
    · rw [hxn, hnext, hedge']
      simp [hw0]
  rcases hm.owed_sync hft r hr with ⟨n, rfl, ha, -, hedge32⟩ | ⟨rfl, ha, hsendA⟩ | ⟨rfl, hn⟩
  · refine Or.inl ⟨n, rfl, harm ha, ?_⟩
    rw [hedge']
    exact TcpLayerTopInv.owedWindow_after_receive n hedge32 hmono hcap
  · exact Or.inr (Or.inl ⟨rfl, harm ha,
      TcpLayerTopDataGeneralGoAckDataKept.go_slice_ackData_kept lwB lwE env hm hwf hruns hroom hle
        hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
        hsendA⟩)
  · -- an owed <SYN,ACK> is before our FIN (`hhead`), so the synchronized log is established and
    -- our SYN acknowledged (`snd_sync`): ISS < SND.UNA <= SND.NXT
    exfalso
    have hnx := congrArg UScalar.val hn
    have hnone := hhead.before_fin hr
    have hest : established inc.agreed inc.proto = true := by
      have h0 := hphase
      unfold phase at h0
      rw [hnone] at h0
      cases he : established inc.agreed inc.proto
      · rw [he] at h0
        simp only [Option.isSome_none, Bool.and_false, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte] at h0
        split at h0 <;> try cases h0
        split at h0 <;> cases h0
      · rfl
    have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
    unfold established at hest
    rw [hsa] at hest
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hest
    have := env.iss_le_una
    omega

#print axioms adv_owed_sync

end Owed

end TcpLayerTopDataGeneralGoProcFields
