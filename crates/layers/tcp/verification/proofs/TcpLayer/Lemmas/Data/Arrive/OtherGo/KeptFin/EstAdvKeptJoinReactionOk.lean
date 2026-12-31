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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Entry
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.KeptJoin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RecvFields
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Host.KeptJoin
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Frame
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietResidual (KeptJoinSlice OtherGoKeptStepOf KeptFinStepOk)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_una_ne_iss_of_not_finWait1
  peerFin_bare_snd_sync peerFin_go_acks_new peerFin_crossingAckCompatible_of_not_finWait1
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! # Text that reaches a retained FIN on an ESTABLISHED row (`TcpLayerTopDataArriveOtherGoKeptFin`)

RFC 9293 section 3.10.7.4. An ESTABLISHED row holding the peer's FIN above
RCV.NXT (`TcpLayerArrive.KeptFin`, kept in the early runs) takes that FIN
once the text before it arrives (eighth check: "If the FIN bit is set ...
signal the user 'connection closing' ... enter the CLOSE-WAIT state"; the
native receive path takes the stored FIN when the in-order text reaches its
backing run). The segment itself carries no FIN.

`otherGoKeptJoinAdv` proves the `KeptJoinSlice`
arm of `dataQuietGoPlusStep_of_arms` (advancing ACK without SACK entry
or ECN-Echo cut, URG clear, outside fast recovery, Reno or CUBIC without
growth past slow start), through
`TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk`:

* `est_adv_kept_join_reaction_ok`: the receive's `AdvReactionOk`;
* `peerFin_est_kept_adv_procRowOk`: `ProcRowOk` of the CLOSE-WAIT row, the
  processed decision with no queued position (the FIN's run was the last
  held run, so the early runs are empty), modelled on
  `TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_procRowOk`
  with the text stage `TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`
  and the receive refinement
  `TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row`.
-/

/-- The ESTABLISHED step of a `KeptJoinCase` arm without its ACK class and its URG bit:
a retained FIN (`KeptFin`), an acceptable segment whose in-order text reaches the FIN's
backing run. -/
abbrev KeptJoinText (laws : TcpStorageLaws mem) (c : conn.Conn Bf Rn) (arv : Arrival)
    (sg : arrive.Seg) : Prop :=
  c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
    ∃ position textPosition : U64,
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      textPosition.val ≤ c.recv.next.val ∧
      c.recv.next.val - textPosition.val < sg.text.val ∧
      ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
            (c.recv.edge.val - c.recv.next.val))
            (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val)

theorem keptJoinText_of_slice {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    {ack : U64} (h : KeptJoinSlice laws c c2 c' arv sg ack) : KeptJoinText laws c arv sg :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

theorem keptJoinText_of_quiet
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64}
    (h : TcpLayerTopDataArriveQuietResidual.KeptJoinQuietSlice laws c c2 c' arv sg ack) :
    KeptJoinText laws c arv sg :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

theorem keptJoinText_of_urg
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64}
    (h : TcpLayerTopDataArriveQuietResidual.KeptJoinUrgSlice laws c c2 c' arv sg ack) :
    KeptJoinText laws c arv sg :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

/-- **The receive tail of a `KeptJoinSlice` step** (`heard`, the Timestamps
and ECN steps, `arrive_text` taking the retained FIN, the final `owes`):
it keeps the congestion state and the send side the ACK check left, and the
row ends in CLOSE-WAIT (`TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`
for the text stage). -/
theorem kept_join_tail_keep
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hslice : KeptJoinText laws c arv sg) :
    c'.congestion = c2.congestion ∧ c'.send = c2.send ∧ c'.state = .CloseWait := by
  obtain ⟨hest, hkept, hverd, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have hedge := (hwf.connected hft).edge_lt_limit
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  obtain ⟨sent, congested, closed⟩ :=
    TcpLayerTopDataGeneralGoHost.go_kept_join_send_cong (bufLaw laws) (runsLaw laws) env hwf.recv_ring
      hwf.early_runs hedge' hseg hrst hsyn hack hgo hrun hest
      (hRows.est_recv_fin at_ c hslot hest) hkept
      (TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept
        hseg hsyn env.next_lim lifted textLifted inOrder newText (by
        have hroomK := (hwf.connected hft).window_storage
        exact hroomK)
        (Nat.lt_of_le_of_lt hseg.text_le (by omega)))
      hverd hbytes lifted textLifted inOrder newText reaches
  exact ⟨congested, sent, closed⟩

/-- **`AdvReactionOk` of a `KeptJoinSlice` receive**: the ACK stage's
congestion reaction (in fast recovery, `adv_fast_reaction_ok_any`; outside it,
Reno or CUBIC without growth past slow start; no SACK entry, no ECN-Echo cut), as
`TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any` for the tails
that keep the row ESTABLISHED; the text stage that takes the retained FIN
keeps the congestion state the ACK stage left. -/
theorem est_adv_kept_join_reaction_ok
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinSlice laws c c2 c' arv sg ack) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf (runsLaw laws) c sg.stamps ack tv))
        m (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt) := by
  obtain ⟨tailCong, tailSend, tailState⟩ :=
    kept_join_tail_keep hRows hslot hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes (keptJoinText_of_slice hslice)
  obtain ⟨hest, -, hverd, -, hadv, -⟩ := hslice
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  by_cases hent : advEntered c c2 ack
  · -- the SACK entry: the pre-entry record, no `cwndReduced` (`adv_entry_reaction_ok_any`)
    intro q optUrg
    obtain ⟨hcg, hcr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
      (t := c.now.val)).2.2.1 hent
    rw [hcg hadv, hcr]
    have hiu : c.send.iss.val < c.send.una.val := by
      have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
      by_contra hge
      have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
    exact TcpLayerTopCloseArriveClosingGoEntry.adv_entry_reaction_ok_any (ceHon := ce && ecnOn c)
      (q := q) (optUrg := optUrg) (bts := bts) (m := m) hrel hR hRows hslot hcs_nm hmatch0 hrec env
      hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailSend hiu hlift hadv htv hent
  have hno_ent := hent
  obtain ⟨hcg, hcr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
    (t := c.now.val)).2.1 hadv hno_ent
  rw [hcg, hcr]
  by_cases hf : c.congestion.recovery = .Fast
  · intro q optUrg
    rw [decide_eq_false (TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf)]
    exact (TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hf hno_ent)
  by_cases hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
  · exact TcpLayerTopDataArriveOtherGoEceCut.est_adv_cut_reaction_ok hrel hR hRows hslot hcs_nm
      hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo hrun
      (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest)
      (hRows.est_recv_fin at_ c hslot hest) tailCong tailSend (by rw [tailState]; trivial) hfin
      (Or.inl hverd) hbytes hlift hadv htv hf hno_ent hcut
  intro q optUrg
  rw [decide_eq_false hcut]
  exact (TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hf hno_ent hcut)

/-- The receive's text step adds one to the unacknowledged count, saturating at 255. -/
theorem sat_unack_bounds (x : U8) :
    x.val ≤ (core.num.U8.saturating_add x 1#u8).val ∧
      (core.num.U8.saturating_add x 1#u8).val ≤ x.val + 1 := by
  have cap : UScalar.max UScalarTy.U8 = 255 :=
    UScalar.max_UScalarTy_U8_eq.trans U8.max_eq
  have one : (1#u8).val = 1 := rfl
  have hb : x.val ≤ 255 := by scalar_tac
  rw [core.num.U8.saturating_add_val_eq, cap, one]
  omega

theorem sat_unack_pos (x : U8) : 0 < (core.num.U8.saturating_add x 1#u8).val := by
  have cap : UScalar.max UScalarTy.U8 = 255 :=
    UScalar.max_UScalarTy_U8_eq.trans U8.max_eq
  have one : (1#u8).val = 1 := rfl
  rw [core.num.U8.saturating_add_val_eq, cap, one]
  omega

/-- A segment without URG makes `note_urgent` signal nothing. -/
theorem urgentNotify_of_no_urg {c : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    (hseg : SegRel sg arv.segment) (hurg : arv.segment.header.flags.urg = false) :
    TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false := by
  have h0 : (sg.flags &&& arrive.URG) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
      (by rw [← hseg.flags]; exact hurg)
  simp [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, h0]

/-- **The row a `KeptJoinSlice` receive leaves** (step a of
`peerFin_est_kept_adv_procRowOk`): the receive tail (`heard`, the Timestamps
and ECN steps, `arrive_text` taking the retained FIN, the final `owes`) keeps
every field of `FinTailKeep` the ACK check left, and the row is CLOSE-WAIT
with the FIN taken, RCV.NXT one past the FIN, the early runs cleared, the
window edge, IRS, reports and clock kept, the ACK owed, the unacknowledged
count stepped by the text (`text_taken`, saturating), and the ring holding
the octets through the FIN (`BackedFinReceiveBytes`). -/
theorem kept_join_step
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hslice : KeptJoinText laws c arv sg) :
    TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c' ∧
    c'.state = .CloseWait ∧ c'.ack_owed = true ∧ c'.recv.fin = true ∧
    c'.recv.next.val = c.recv_cold.early_fin.val + 1 ∧ c'.early.len = 0#usize ∧
    c'.recv.edge = c.recv.edge ∧ c'.recv.irs = c.recv.irs ∧
    ((TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
      c'.reports =
        { c.reports with
            urgent := true
            urgent_remaining := c'.reports.urgent_remaining
            pending := true } ∧
      c'.reports.urgent_remaining.val =
        max c.recv.urgent.val
          (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
          (c.recv.next.val - c.recv_buffer.len.val)) ∧
    (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false → c'.reports = c.reports)) ∧
    c'.now = c.now ∧
    c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 ∧
    ∃ (position textPosition : U64) (beforeFin : conn.Conn Bf Rn),
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes (bufLaw laws) (runsLaw laws) c
        beforeFin sg bytes textPosition ∧
      c'.recv_buffer = beforeFin.recv_buffer ∧
      ((runsLaw laws).view c'.early.rows).length = ((runsLaw laws).view c.early.rows).length := by
  obtain ⟨hest, hkept, hverd, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have hedge := (hwf.connected hft).edge_lt_limit
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin0 :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept hseg hsyn
      env.next_lim lifted textLifted inOrder newText (by
        have hroomK := (hwf.connected hft).window_storage
        exact hroomK)
        (Nat.lt_of_le_of_lt hseg.text_le (by omega))
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sack_len ce _ c' c2
      hrun hr' hpass hsyn' hack' hgo
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hin : rxInWin c arv.segment = true := by
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment
      · rfl
      · simp [rxVerd, h0] at hverd
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hrej, h0] at hverd
    · rfl
  have hA : isAcc = true := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  obtain ⟨ackL, hliftL, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage :=
    TcpLayerTopCloseArrivePeerFin.open_data_ack_go_fields hopen
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hliftL hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hnow2 := ackStage.clock_kept
  have hrep2 := ackStage.reports_kept
  have hc2est : c2.state = .Established := by rw [hest] at hst2; exact hst2
  obtain ⟨hc5shape, hc5rc, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a (fun h => hc5b (fun hc => h hA hc))
  obtain ⟨hkeep, -⟩ := TcpLayerTopDataGeneralGo.go_stage_rx (bufLaw laws) (runsLaw laws) env (Or.inl hest)
    hgo (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, stageSig, -, h5st, -, -, -, -, stageRep, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, -⟩ := hkeep
  obtain ⟨closed, consumed, next6, empty6, edge6, irs6, owed6, -, -, -, -, -, beforeFin, received,
    ring6, afterFin, finish, atFin, shapeBefore, _, _, shape6, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin (bufLaw laws) (runsLaw laws)
      h5recv ((h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest) stageRing stageRuns stageFin
      (TcpLayerTopDataGeneralGo.go_stage_mask (bufLaw laws) (runsLaw laws) env hgo hc3 (hc4a hA)
        (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf.recv_ring hwf.early_runs hedge' hrfin hkept lifted textLifted inOrder newText hfin0
      hbytes reaches hc6
  obtain ⟨-, -, hncl⟩ := htail hA
  obtain ⟨_u, -, hc'eq⟩ := hncl (by rw [closed]; intro h; cases h)
  obtain ⟨_u, uRun, uShape, uSame, bfShape, bfRows⟩ := shapeBefore
  rw [uShape] at bfShape
  have bfNext : beforeFin.recv.next.val < seq.LIMIT.val := by
    rw [atFin]; exact Nat.lt_trans hkept.2 hedge'
  have bfFin : beforeFin.recv.fin = false :=
    (congrArg (fun x : conn.Conn Bf Rn => x.recv.fin) bfShape).trans
      (by change c5.recv.fin = false; rw [h5recv]; exact hrfin)
  have bfState : beforeFin.state = .Established :=
    (congrArg (fun x : conn.Conn Bf Rn => x.state) bfShape).trans (by change c5.state = _; exact (h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest)
  obtain ⟨af, afRun, -, afSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    beforeFin bfNext
  rw [finish] at afRun
  obtain rfl := TcpLayerArrive.ok_inj afRun
  obtain ⟨_, _, _, _, _, hestF, -⟩ := afSpec bfFin
  obtain ⟨hoff, hon⟩ := hestF bfState
  have hia2' : c'.incarnation.recv_cold.invalid_ack_at = c2.incarnation.recv_cold.invalid_ack_at := by
    have hns5 : c5.incarnation.state ≠ .SynReceived := by
      change c5.state ≠ .SynReceived
      rw [(h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest]; exact nofun
    have h65 := TcpEffect.arrive_text_invalid_ack_at _ _ _ _ hns5 hc6
    have h52 : c5.incarnation.recv_cold.invalid_ack_at = c2.incarnation.recv_cold.invalid_ack_at :=
      congrArg (fun rc => rc.invalid_ack_at) hc5rc
    rw [hc'eq]
    exact h65.trans h52
  have frame : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c' ∧
      c'.reports = _u.reports ∧ c'.now = c2.now ∧
      c'.recv.unacknowledged = core.num.U8.saturating_add c2.recv.unacknowledged 1#u8 ∧
      c'.early.rows = beforeFin.early.rows := by
    cases hid : beforeFin.idle with
    | Off =>
      have htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c' := by
        constructor <;> first | exact hia2' | (rw [hc'eq, shape6, hoff hid, bfShape, hc5shape])
      refine ⟨htk, ?_, ?_, ?_, ?_⟩ <;> (rw [hc'eq, shape6, hoff hid, bfShape, hc5shape])
    | On =>
      obtain ⟨_idl, _w, e, -⟩ := hon hid
      have htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c' := by
        constructor <;> first | exact hia2' | (rw [hc'eq, shape6, e, bfShape, hc5shape])
      refine ⟨htk, ?_, ?_, ?_, ?_⟩ <;> (rw [hc'eq, shape6, e, bfShape, hc5shape])
  obtain ⟨keep, reports', now', unack', rows'⟩ := frame
  have reportsU : (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
        c'.reports =
          { c.reports with
              urgent := true
              urgent_remaining := c'.reports.urgent_remaining
              pending := true } ∧
        c'.reports.urgent_remaining.val =
          max c.recv.urgent.val
            (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
            (c.recv.next.val - c.recv_buffer.len.val)) ∧
      (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false → c'.reports = c.reports) := by
    rw [reports']
    by_cases hu : ((sg.flags &&& arrive.URG) != 0#u8) = true
    · simp only [hu, ↓reduceIte] at uRun
      have hcap : c5.recv_buffer.len.val ≤ Usize.max / 2 := by
        rw [stageRing]; have := hwf.recv_ring.1; have := hwf.recv_ring.2.1; omega
      have hbase : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
      obtain ⟨u1, hu1, -, -, -, -, hN1, hN2⟩ :=
        TcpLayerTopDataRunsMem.arrive_note_urgent_exact_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 sg c5.recv.next hcap hbase
      rw [hu1] at uRun
      obtain rfl := TcpLayerArrive.ok_inj uRun
      have hn : (decide (c5.recv.next.val - (c5.recv_buffer.len.val + (if c5.recv.fin then 1 else 0)) <
              TcpLayerAcceptable.lifted c5.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) &&
            ((!c5.recv_cold.urgent_signaled) ||
              decide (c5.recv.urgent.val <
                TcpLayerAcceptable.lifted c5.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)))) =
          TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg := by
        simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, hu, h5recv, stageRing, stageSig,
          hrfin, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨fun ht => ?_, fun hf => ?_⟩
      · obtain ⟨e1, e2⟩ := hN1 (hn.trans ht)
        refine ⟨by rw [e1, stageRep], ?_⟩
        rw [e2, h5recv, stageRing, hrfin]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · rw [hN2 (hn.trans hf), stageRep]
    · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte] at uRun
      obtain rfl := TcpLayerArrive.ok_inj uRun
      have hu' : ((sg.flags &&& arrive.URG) != 0#u8) = false := Bool.eq_false_iff.mpr hu
      have hf : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false := by
        simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, hu', Bool.false_and]
      exact ⟨fun ht => (by rw [hf] at ht; cases ht), fun _ => stageRep⟩
  refine ⟨keep, by rw [hc'eq]; exact closed, by rw [hc'eq]; exact owed6,
    by rw [hc'eq]; exact consumed, by rw [hc'eq]; exact next6, by rw [hc'eq]; exact empty6,
    by rw [hc'eq]; exact edge6, by rw [hc'eq]; exact irs6, reportsU,
    now'.trans hnow2, by rw [unack', hrecv2]; exact (sat_unack_bounds _).1,
    by rw [unack', hrecv2]; exact (sat_unack_bounds _).2,
    position, textPosition, beforeFin, lifted, textLifted, received,
    by rw [hc'eq]; exact ring6, ?_⟩
  rw [rows', bfRows]

/-- **`StateSyncAt` of the CLOSE-WAIT row** (item 2): the receive completes the
retained FIN (`TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row`), no
close was requested on the ESTABLISHED row and our FIN is not queued, so the log
after the receive is in CLOSE-WAIT. -/
theorem kept_join_state_sync
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (_hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (_hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (_hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (_hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (_hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (_hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinText laws c arv sg)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    let samp := sampOf (runsLaw laws) c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state := by
  intro _ x
  have hest : c.state = .Established := hslice.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨-, hcw_st, -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hof : ourFinSeq inc.proto = none := (hmatch0.fin_sent_iff hft).2 (Or.inl hfin_none)
  have hact_row : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen).1, by rw [hcs_nm]; simp,
      hmatch0⟩
  have hncr : ∀ t, Event.closeRequested t ∉ inc.proto :=
    TcpLayerTopRecoverable.established_no_close_requested hRows hR hact_row hest hrel
  obtain ⟨tw1, cl1, la1, fa1⟩ :=
    TcpLayerTopCloseArriveRfc.arrive_fin_to_closeWait inc.agreed inc.proto x hof hncr
  rw [hcw_st]
  exact ⟨tw1, cl1, la1, fa1⟩

/-- **`ts_sync` of the CLOSE-WAIT row** (item 4): the receive tail keeps the
Timestamps state `note_timestamp` left (`ts_recent`, `recv_cold.ts_recent_at`). -/
theorem kept_join_ts_sync
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (_hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (_hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (_hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (_hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (_hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (_hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (_hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (_hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (samp : Option UInt32) (es : List (Entry Msg)) (rest : List (CallsEv Msg))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hslice : KeptJoinText laws c arv sg)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' := by
  intro _ _ _
  have hest : c.state = .Established := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨htk, hcw_st, -, -, hnext', -, hedge', -, -, hnow', -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  have hnext_ge : c.recv.next.val ≤ c'.recv.next.val := by
    rw [hnext']; exact Nat.le_succ_of_le hkept.1
  have hnss' : c'.state ≠ .SynSent := by rw [hcw_st]; intro h0; cases h0
  -- The text stage keeps the Timestamps receive state: it ends in CLOSE-WAIT, not
  -- TIME-WAIT (`TcpLayerTopDataGeneralGo.arrive_text_ts_at`).
  refine peerFin_ts_sync hRows hslot hopen hmatch0 env hseg hrst hsyn hack hverd hpass hgo
    hrun htk hnow' hedge' hnext_ge hnss' ?_ (ce && ecnOn c) [] samp hes
  intro _ c4 c5 c6 _ _ hc6 h54a h54b h54c hc'eq
  rcases TcpLayerTopDataGeneralGo.arrive_text_ts_at mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst hc6 with (htw | hcl) | ⟨hat, hrec6, hlas⟩
  · have htw' : c'.state = .TimeWait := by rw [hc'eq]; exact htw
    rw [hcw_st] at htw'; cases htw'
  · have hcl' : c'.state = .Closed := by rw [hc'eq]; exact hcl
    rw [hcw_st] at hcl'; cases hcl'
  · rw [hc'eq]
    exact ⟨hrec6.trans h54a, hlas.trans h54b, hat.trans h54c⟩

/-- **The receive ring of the CLOSE-WAIT row** (item 5): `BackedFinReceiveBytes`
keeps the storage and writes the octets up to the FIN, so the shift and capacity
carry and the window to the old edge fits the free room. -/
theorem kept_join_ring
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (_hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (_hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (_hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (_hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (_hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (_hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (_hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (_hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (_hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinText laws c arv sg)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
        tcpShiftFor (config.places (slotRecordId at_ c)).receive_bytes.val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      ((bufLaw laws).view c'.recv_buffer.storage).length = (config.places (slotRecordId at_ c)).receive_bytes.val ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val := by
  obtain ⟨-, -, -, -, hnext', -, hedge', -, -, -, -, -, _, _, beforeFin, -, -, hb, hring, -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  obtain ⟨hwf', hlen, -, hblen, -⟩ := hb
  have hft : HasFourTuple c.state := by rw [hslice.1]; trivial
  have w_rc := (hRows.slot_wf at_ c hslot).recv_storage
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_room,
    -⟩ := w_four hft
  refine ⟨by rw [hring, hlen]; exact hRows.rx_shift_eq at_ c hslot, by rw [hring]; exact hwf',
    by rw [hring, hlen]; exact w_rc, ?_⟩
  rw [hring, hlen, hedge', hnext']
  have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hslice.2.1.1
  have : c.recv_cold.early_fin.val < c.recv.edge.val := hslice.2.1.2
  omega

#print axioms kept_join_step
end TcpLayerTopDataArriveOtherGoKeptFin
