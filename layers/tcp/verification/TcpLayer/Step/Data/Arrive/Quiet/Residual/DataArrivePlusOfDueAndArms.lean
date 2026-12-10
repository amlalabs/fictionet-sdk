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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Arrive.Quiet.ArriveOpenTotalOfSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.DataQuietOpenStepPlus
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvRtoHold
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Stay.RecvOctetsSnocUntaken
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk CrossingAckCompatible burstEs tailEs advRest
  go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction adv_ece_no_eceCut_congestion)
open TcpLayerTopDataGeneralGoSameAckFields
  (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row ece_bit open_fields
   quietReaction_time)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact
  (QuietReact quietReact_reaction quietReact_react quietReaction_quiet lossSuffix_quiet
   react_kept react_frame procInc_cons_split reads_kept same_ack_procRowOk_react
   QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataGeneralGoAckInputs (old_ack_deadlines)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataArriveQuiet (DataQuietGoStep DataQuietGoInputs arrivalClock_eq_effNow
  effNow_route_eq una_ne_iss_of_not_finWait1 fin_bit_u8_false_of_nat flags_fin_false_of_u8
  arrive_open_with_open_data_reduce_and_total dataQuietEst_live)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuietResidual

variable {cookieKey : Option TcpCookieKey}

section DischargedSubObligations

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- On an `Established` pre-FIN `.accept` quiet same-ACK arrival without `eceCut` and outside
fast recovery (`c.congestion.recovery ≠ .Fast`), `c'.congestion.cwnd = c.congestion.cwnd`,
`c'.congestion.ssthresh = c.congestion.ssthresh`, `c'.ecn.reduced_until = c.ecn.reduced_until`,
and `quietReaction c c' t (decide (eceCut c sg)) = []`. -/
theorem same_ack_no_eceCut_not_fast_quietReaction_nil {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} (t : Nat)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hncut : ¬ eceCut c sg)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → ¬ SameAckFirst c sg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnf : c.congestion.recovery ≠ .Fast) :
    quietReaction c c' t (decide (eceCut c sg)) = [] := by
  obtain ⟨view, -, -, sameTimer, est2, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hgeometry hfin (Or.inl hverd) hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hgeometry hfin (Or.inl hverd) hbytes
  exact same_ack_no_eceCut_not_fast_quietReaction_nil_tail (x := x) lwB lwE t env hseg hgo (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hnoadv vsend vcong tagr tecn sameTimer
    (est2.eq_of_ne (by rw [hest]; intro e; cases e)) hncut hquiet hkept hnf

/-- If `peerAckWindow a p = some (u, 0)` on a SYN-acknowledged protocol trace, then
`(sndState a p).effWnd = 0` and `zeroWindowRegime a p = true`. -/
theorem zeroWindowRegime_of_peerAckWindow_zero (a : Agreed) (p : List Event) (u : UInt32)
    (hsa : (sndState a p).synAcked = true)
    (hpw : peerAckWindow a p = some (u, 0)) :
    zeroWindowRegime a p = true := by
  unfold peerAckWindow at hpw
  cases hw : (sndState a p).wnd with
  | none => rw [hw] at hpw; cases hpw
  | some w =>
    rw [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpw
    have heff : (sndState a p).effWnd = 0 := by
      have := TcpLayerTopTimersRtoRfc.sndState_effWnd_le_wnd a p w hw
      omega
    unfold zeroWindowRegime adoptedZero effectiveWindow
    dsimp only
    rw [hsa, hw]
    simp [heff]

/-- Appending reaction entries preserves the same stall through the end of the log. -/
theorem sameStall_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (k : Nat) (y : UInt32) (hes : ∀ e ∈ es, ReactEntry e)
    (h : sameStall a tr y k tr.length) : sameStall a (tr ++ es) y k (tr ++ es).length :=
  TcpLayerTopTimersTickRtoRmiLog.sameStall_append a tr es y k
    (fun e he => react_nonTxRx (hes e he)) h

/-- Appending a same-ACK `.received` entry outside zero-window regime preserves `sameStall`. -/
theorem sameStall_snoc_received (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (k : Nat) (y : UInt32)
    (h : sameStall a tr y k tr.length)
    (huna : (sndState a (proj tr)).una = y)
    (huna' : (sndState a (proj tr ++ [.received x])).una = y)
    (hout' : outstanding (sndState a (proj tr ++ [.received x])) y = true)
    (hzw : zeroWindowRegime a (proj tr) = false)
    (hzw' : zeroWindowRegime a (proj tr ++ [.received x]) = false) :
    sameStall a (tr ++ [Entry.received x m]) y k (tr ++ [Entry.received x m]).length := by
  obtain ⟨hk, h1, h2⟩ := h
  have hlen : (tr ++ [Entry.received x m]).length = tr.length + 1 := by simp
  have hpost : proj ((tr ++ [Entry.received x m]).take (tr ++ [Entry.received x m]).length) =
      proj tr ++ [.received x] := by
    rw [List.take_length, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
  refine ⟨Nat.lt_trans hk (by simp), fun l hkl hle => ?_, fun l r m' hkl hlt hget hack hact => ?_⟩
  · rw [hpost]
    by_cases hlt : l ≤ tr.length
    · rw [List.take_append_of_le_length hlt]
      simpa only [List.take_length, huna, huna'] using h1 l hkl hlt
    · have heq : l = (tr ++ [Entry.received x m]).length := by omega
      rw [heq, hpost]
      exact ⟨hout', rfl⟩
  · by_cases hlt' : l < tr.length
    · rw [List.getElem?_append_left hlt'] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt'),
        List.take_append_of_le_length hlt']
      exact h2 l r m' hkl hlt' hget hack hact
    · have heq : l = tr.length := by simp at hlt; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] at hget
      cases hget
      have htake0 : (tr ++ [Entry.received x m]).take tr.length = tr := by
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have htake1 : (tr ++ [Entry.received x m]).take (tr.length + 1) =
          tr ++ [Entry.received x m] := by simp
      rw [htake0, htake1, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
      exact ⟨hzw, hzw'⟩

/-! ### Universal `other_go` Discharges (`.outsideWindow`, `CloseWait`, `CrossingAckCompatible`, Host Fields) -/

/-- `ReceiveQueueOk` holds whenever `x.d.queued = []` (`receiveQueueOk_nil`) or the segment is
untaken (`x.taken = false ∧ x.d.queued = rs.queued`, `receiveQueueOk_untaken`). -/
theorem receiveQueueOk_of_untaken_or_nil
    (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hrs : receiveState a p = some rs)
    (h : x.d.queued = [] ∨ (x.taken = false ∧ x.d.queued = rs.queued)) :
    ReceiveQueueOk a p x := by
  rcases h with hnil | ⟨htk, hq⟩
  · exact TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil a p x hnil
  · exact TcpLayerTopDataGeneralGoTextStay.receiveQueueOk_untaken a p x rs htk hrs hq

/-- On any `IsOpenDataState` row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`),
`rs0.finDone = c.recv.fin` and `(peerFinSeq inc.agreed inc.proto).isSome = c.recv.fin`
(`RowMatchesInc.rcv_sync`). -/
theorem open_data_peerFinSeq_isSome_eq_recv_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState}
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0) :
    rs0.finDone = c.recv.fin ∧ (peerFinSeq inc.agreed inc.proto).isSome = c.recv.fin := by
  obtain ⟨rs, hrs, _, hfd, _, hpf, _⟩ :=
    hmatch0.rcv_sync (open_data_has_four_tuple hst) (open_data_state_ne hst).2.2.2.2
  rw [env.rcv] at hrs
  obtain rfl := Option.some.inj hrs
  exact ⟨hfd, hpf⟩

/-- On any `IsOpenDataState` row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`),
`ourFinAcked inc.agreed inc.proto = (match c.state with | .FinWait2 => true | _ => false)`
(`RowMatchesInc.state_sync`). -/
theorem open_data_ourFinAcked_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc) :
    ourFinAcked inc.agreed inc.proto =
      (match c.state with | .FinWait2 => true | _ => false) := by
  have h := (hmatch0.state_sync (open_data_has_four_tuple hst)).2.2.2
  cases h0 : c.state <;> rw [h0] at hst h <;> first | exact h | cases hst

end DischargedSubObligations

section Producers

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Direct `TcpTopInvPlus` discharge of `dataQuietEst`** from the proved arms. -/
theorem dataQuietEst_plus_of_arms [noCookie : NoCookieKey cookieKey] (keptJoin : (OtherGoKeptJoinStep cookieKey)) (closeWait : (OtherGoCloseWaitStep cookieKey))
    (sackEntry : (OtherGoEstSackEntryStep cookieKey)) (zeroWindow : (OtherGoEstZeroWindowStep cookieKey))
    (finWaitSame : (OtherGoFinWaitSameStep cookieKey))
    (estCut : (OtherGoEstAdvCutStep cookieKey)) (quietCut : (OtherGoEstQuietCutStep cookieKey))
    (takesTextQuiet : (OtherGoTakesTextQuietStep cookieKey))
    (estEntry : (OtherGoEstAdvEntryStep cookieKey))
    (finWait1Adv : (OtherGoFinWait1AdvStep cookieKey))
    (fw1IssQuiet : (OtherGoFw1IssQuietStep cookieKey)) (fw1IssAdv : (OtherGoFw1IssAdvStep cookieKey))
    (fw1FinAckedMark : (OtherGoFw1FinAckedMarkStep cookieKey))
    (finWaitKept : (OtherGoKeptJoinFw1QuietStep cookieKey))
    (finWait2Kept : (OtherGoKeptJoinFw2Step cookieKey)) (finWaitIss : (OtherGoKeptJoinFw1IssStep cookieKey))
    (estJoinGeom : EstJoinGeomCase) (fw1JoinGeom : Fw1JoinGeomCase) (fw2JoinGeom : Fw2JoinGeomCase)
    (fw1IssJoinGeom : Fw1IssJoinGeomCase) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key cookieKey s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        DestinationUnicast b →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        TcpTopInvPlus mem laws config key cookieKey base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro _ l h now b _ proto dg src dst net bytes sy ce base effective at_ row _ _ _
    hb ha hn hd huni hsy hce relPlus hclk htarg hst hnotDue
  have hopen : IsOpenDataState row.state := by simp [IsOpenDataState, hst]
  exact dataQuiet_open_step_plus now effective b proto dg src dst net bytes sy ce at_ row
    hb ha hn hd huni hsy hce relPlus hclk htarg hopen hnotDue
    (dataQuietGoPlusStep_of_arms keptJoin closeWait sackEntry zeroWindow finWaitSame estCut quietCut
      takesTextQuiet estEntry finWait1Adv fw1IssQuiet fw1IssAdv fw1FinAckedMark finWaitKept finWait2Kept finWaitIss estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom)

/-- **Direct `TcpTopInvPlus` discharge of `dataQuietOther`** (`FinWait1`, `FinWait2`,
`CloseWait`) from the proved arms. -/
theorem dataQuietOther_plus_of_arms [noCookie : NoCookieKey cookieKey] (keptJoin : (OtherGoKeptJoinStep cookieKey)) (closeWait : (OtherGoCloseWaitStep cookieKey))
    (sackEntry : (OtherGoEstSackEntryStep cookieKey)) (zeroWindow : (OtherGoEstZeroWindowStep cookieKey))
    (finWaitSame : (OtherGoFinWaitSameStep cookieKey))
    (estCut : (OtherGoEstAdvCutStep cookieKey)) (quietCut : (OtherGoEstQuietCutStep cookieKey))
    (takesTextQuiet : (OtherGoTakesTextQuietStep cookieKey))
    (estEntry : (OtherGoEstAdvEntryStep cookieKey))
    (finWait1Adv : (OtherGoFinWait1AdvStep cookieKey))
    (fw1IssQuiet : (OtherGoFw1IssQuietStep cookieKey)) (fw1IssAdv : (OtherGoFw1IssAdvStep cookieKey))
    (fw1FinAckedMark : (OtherGoFw1FinAckedMarkStep cookieKey))
    (finWaitKept : (OtherGoKeptJoinFw1QuietStep cookieKey))
    (finWait2Kept : (OtherGoKeptJoinFw2Step cookieKey)) (finWaitIss : (OtherGoKeptJoinFw1IssStep cookieKey))
    (estJoinGeom : EstJoinGeomCase) (fw1JoinGeom : Fw1JoinGeomCase) (fw2JoinGeom : Fw2JoinGeomCase)
    (fw1IssJoinGeom : Fw1IssJoinGeomCase) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key cookieKey s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        DestinationUnicast b →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        TcpTopInvPlus mem laws config key cookieKey base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro _ l h now b _ proto dg src dst net bytes sy ce base effective at_ row _ _ _
    hb ha hn hd huni hsy hce relPlus hclk htarg hst hnotDue
  have hopen : IsOpenDataState row.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  exact dataQuiet_open_step_plus now effective b proto dg src dst net bytes sy ce at_ row
    hb ha hn hd huni hsy hce relPlus hclk htarg hopen hnotDue
    (dataQuietGoPlusStep_of_arms keptJoin closeWait sackEntry zeroWindow finWaitSame estCut quietCut
      takesTextQuiet estEntry finWait1Adv fw1IssQuiet fw1IssAdv fw1FinAckedMark finWaitKept finWait2Kept finWaitIss estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom)

/-- **End-to-end `DataArrivePlus` producer over `TcpTopInvPlus`** from `dataDuePlus` and
the proved arms. -/
theorem dataArrive_plus_of_due_and_arms [noCookie : NoCookieKey cookieKey]
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key cookieKey s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key cookieKey s l h now b)
    (keptJoin : (OtherGoKeptJoinStep cookieKey))
    (closeWait : (OtherGoCloseWaitStep cookieKey)) (sackEntry : (OtherGoEstSackEntryStep cookieKey))
    (zeroWindow : (OtherGoEstZeroWindowStep cookieKey))
    (finWaitSame : (OtherGoFinWaitSameStep cookieKey))
    (estCut : (OtherGoEstAdvCutStep cookieKey)) (quietCut : (OtherGoEstQuietCutStep cookieKey))
    (takesTextQuiet : (OtherGoTakesTextQuietStep cookieKey))
    (estEntry : (OtherGoEstAdvEntryStep cookieKey))
    (finWait1Adv : (OtherGoFinWait1AdvStep cookieKey))
    (fw1IssQuiet : (OtherGoFw1IssQuietStep cookieKey)) (fw1IssAdv : (OtherGoFw1IssAdvStep cookieKey))
    (fw1FinAckedMark : (OtherGoFw1FinAckedMarkStep cookieKey))
    (finWaitKept : (OtherGoKeptJoinFw1QuietStep cookieKey))
    (finWait2Kept : (OtherGoKeptJoinFw2Step cookieKey)) (finWaitIss : (OtherGoKeptJoinFw1IssStep cookieKey))
    (estJoinGeom : EstJoinGeomCase) (fw1JoinGeom : Fw1JoinGeomCase) (fw2JoinGeom : Fw2JoinGeomCase)
    (fw1IssJoinGeom : Fw1IssJoinGeomCase) :
    DataArrivePlus mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro s l h now b relPlus phase
  obtain ⟨at_, row, htarg, hopen⟩ := phase
  by_cases hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val
  · exact dataDuePlus now b relPlus at_ row htarg hopen hdue
  · refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast relPlus.toRel htarg ?_
    intro proto dg src dst net bytes sy ce base effective _ _ _ hb ha hn hd unicast
      hsy hce hroute _ hclk htarg'
    have huni : DestinationUnicast b := by
      intro p' dg' s' d' n' hb' ha' hn'
      have hdg : dg' = dg := by
        have heq := hb'.symm.trans hb
        cases heq
        rfl
      subst hdg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (ha'.symm.trans ha))
      obtain rfl := Option.some.inj (Result.ok_injective (hn'.symm.trans hn))
      exact unicast
    have hnotDueB : ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧
        row.timers.wake.val < seq.FAR.val) := by
      rw [effNow_route_eq mem s base now effective ce hroute]
      exact hdue
    have relPlusB : TcpTopInvPlus mem laws config key none base
        (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now)]))
        h := by
      cases ce with
      | true =>
        simp only [↓reduceIte, List.append_nil] at hroute ⊢
        rw [hroute.1]; exact relPlus
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hroute ⊢
        obtain ⟨relClk, _, _⟩ := tcpTopInvPlus_clock_step now relPlus
        exact tcpTopInvPlus_of_obsEq hroute.1 relClk
    exact dataQuiet_open_step_plus now effective b proto dg src dst net bytes sy ce at_ row
      hb ha hn hd huni hsy hce relPlusB hclk htarg' hopen hnotDueB
      (dataQuietGoPlusStep_of_arms keptJoin closeWait sackEntry zeroWindow finWaitSame estCut quietCut
      takesTextQuiet estEntry finWait1Adv fw1IssQuiet fw1IssAdv fw1FinAckedMark finWaitKept finWait2Kept finWaitIss estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom)

end Producers

#print axioms same_ack_no_eceCut_not_fast_quietReaction_nil
#print axioms zeroWindowRegime_of_peerAckWindow_zero
#print axioms sameStall_append_quiet
#print axioms sameStall_snoc_received
#print axioms rxVerd_accept_or_outsideWindow
#print axioms outsideWindow_zeroWindow_of_actionOk
#print axioms open_go_checksPass
#print axioms receiveQueueOk_of_untaken_or_nil
#print axioms open_data_peerFinSeq_isSome_eq_recv_fin
#print axioms open_data_ourFinAcked_eq
#print axioms dataQuietEst_plus_of_arms
#print axioms dataQuietOther_plus_of_arms
#print axioms dataArrive_plus_of_due_and_arms

end TcpLayerTopDataArriveQuietResidual
