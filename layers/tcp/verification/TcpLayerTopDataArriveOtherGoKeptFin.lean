import TcpLayerTopStreamClosedPeerFin
import TcpLayerTopCloseArriveClosingGoSyn
import TcpLayerTopCloseArriveClosingGoTiming
import TcpLayerTopCloseArrivePeerFinResidualTimers
import TcpLayerTopCloseArrivePeerFinResidualRowMatch
import TcpLayerTopCloseArrivePeerFinResidualEcn
import TcpLayerTopCloseArrivePeerFinResidualBareFields
import TcpLayerTopCloseArrivePeerFinResidualAdvAck
import TcpLayerTopCloseArrivePeerFinResidualLeafFields
import TcpLayerTopDataGeneralGoHostKeptJoin
import TcpLayerTopDataArriveOtherGoEceCut
import TcpLayerTopCloseArriveClosingGoEntry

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
open TcpLayerTopRowsInvPlus (RowRecords)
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

namespace TcpLayerTopDataArriveOtherGoKeptFin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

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
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  obtain ⟨sent, congested, closed⟩ :=
    TcpLayerTopDataGeneralGoHost.go_kept_join_send_cong (bufLaw laws) (runsLaw laws) env hwf.1
      hwf.2.2.2.2.2.2.2.1 hedge' hseg hrst hsyn hack hgo hrun hest
      (hRows.est_recv_fin at_ c hslot hest) hkept
      (TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept
        hseg hsyn env.next_lim lifted textLifted inOrder newText (by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          hroomK, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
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
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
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
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) := by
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
      hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailSend hiu hlift hadv htv hent
  have hno_ent := hent
  obtain ⟨hcg, hcr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
    (t := c.now.val)).2.1 hadv hno_ent
  rw [hcg, hcr]
  by_cases hf : c.congestion.recovery = .Fast
  · intro q optUrg
    rw [decide_eq_false (TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.2.1 hft hf)]
    exact (TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hf hno_ent)
  by_cases hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
  · exact TcpLayerTopDataArriveOtherGoEceCut.est_adv_cut_reaction_ok hrel hR hRows hslot hcs_nm
      hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun
      (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest)
      (hRows.est_recv_fin at_ c hslot hest) tailCong tailSend (by rw [tailState]; trivial) hfin
      (Or.inl hverd) hbytes hlift hadv htv hf hno_ent hcut
  intro q optUrg
  rw [decide_eq_false hcut]
  exact (TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hf hno_ent hcut)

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

private theorem sat_unack_pos (x : U8) : 0 < (core.num.U8.saturating_add x 1#u8).val := by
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
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin0 :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept hseg hsyn
      env.next_lim lifted textLifted inOrder newText (by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          hroomK, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        exact hroomK)
        (Nat.lt_of_le_of_lt hseg.text_le (by omega))
  obtain ⟨hm, hpass⟩ :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hrst hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sack_len ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hin : rxInWin c arv.segment = true := by
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment
      · rfl
      · simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment
      · rfl
      · simp [rxVerd, hmiss, h0] at hverd
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hA : isAcc = true := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  obtain ⟨ackL, hliftL, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, _, _, _, _, hnow2, hrep2⟩ :=
    TcpLayerTopCloseArrivePeerFin.open_data_ack_go_fields hopen
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hliftL ⟨hlo, hhi⟩ hgo
  have hc2est : c2.state = .Established := by rw [hest] at hst2; exact hst2
  obtain ⟨hc5shape, -⟩ :=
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
      hwf.1 hwf.2.2.2.2.2.2.2.1 hedge' hrfin hkept lifted textLifted inOrder newText hfin0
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
  have frame : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c' ∧
      c'.reports = _u.reports ∧ c'.now = c2.now ∧
      c'.recv.unacknowledged = core.num.U8.saturating_add c2.recv.unacknowledged 1#u8 ∧
      c'.early.rows = beforeFin.early.rows := by
    rw [hc'eq, shape6]
    cases hid : beforeFin.idle with
    | Off =>
      rw [hoff hid, bfShape, hc5shape]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl⟩
    | On =>
      obtain ⟨_idl, _w, e, -⟩ := hon hid
      rw [e, bfShape, hc5shape]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl⟩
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
        rw [stageRing]; have := hwf.1.1; have := hwf.1.2.1; omega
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

/-- **Timers and host fields of the row a `KeptJoinSlice` receive leaves** (item 1),
the kept analog of `TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers`
on ESTABLISHED: the ACK stage's timers (`peerFin_ack_stage_timers`), the text stage
(`text_taken` may arm the delayed-ACK timer, so the ACK deadline is the old one or the
row has unacknowledged octets) and `arrive_fin`'s ESTABLISHED shapes (idle Off kept,
idle On rearmed). Also the generation, `owes` (the ACK is owed), the probe count with
keep-alive off and the outstanding mark. -/
theorem kept_join_timers
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (_hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (_hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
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
    (_hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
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
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let cv : CongestionVars :=
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt none (some cv) false ++ ([] : List (Entry Msg))
    let rest := advRest (slotRecordId at_ c) x.t optRtt none (some cv) false []
    let _l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let _inc' := procInc inc (Entry.received x m :: es)
    ColdMaskSound c' ∧ c'.owes = true ∧ c'.generation = c.generation ∧
    c'.timers.retransmit = c2.timers.retransmit ∧
    (c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val) ∧
    c'.timers.persist = c2.timers.persist ∧
    c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c') ∧
      KaOwedDue c') ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.probe_answered = c2.probe_answered ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) ∧
    c'.outstanding_since = c2.outstanding_since := by
  intro _ _ _ _ _ _ _ _
  obtain ⟨hest, hkept, hverd, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o_kam, o_utm, o_iff, -, -, -⟩ := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge, -, -, -, -, o_kaf, -, -, o_lh,
    -, -, -, -, -, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin0 :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept hseg hsyn
      env.next_lim lifted textLifted inOrder newText (by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          hroomK, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        exact hroomK)
        (Nat.lt_of_le_of_lt hseg.text_le (by omega))
  obtain ⟨hm, hpass⟩ :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hrst hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sack_len ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hin : rxInWin c arv.segment = true := by
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment
      · rfl
      · simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment
      · rfl
      · simp [rxVerd, hmiss, h0] at hverd
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hA : isAcc = true := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  obtain ⟨ackL, hliftL, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, -, hrecv2, -, -, -, -, -, -⟩ :=
    TcpLayerTopCloseArrivePeerFin.open_data_ack_go_fields hopen
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hliftL ⟨hlo, hhi⟩ hgo
  -- The ACK stage (`arrive_ack_with`) on the timers, the clock and the idle state.
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨-, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, htw2, htwf2, -, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo
      (fun h0 => by rw [hest] at h0; cases h0) (fun h0 => by rw [hest] at h0; cases h0) hclk_le
  have hackfs : c2.generation = c.generation ∧ c2.nagle = c.nagle ∧ c2.opened = c.opened ∧
      c2.tos = c.tos ∧ c2.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
      by_contra hn; cases (hout' (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn2, -, -, -, -, -, hop2,
      -, -, -, -, -, -, -, -, -, hgen2, htos2, hhop2, -⟩ := hin2' hr
    exact ⟨hgen2, hn2, hop2, htos2, hhop2⟩
  -- `heard`, the Timestamps and ECN steps (`c5`).
  obtain ⟨hc5shape, _, _, h5rt, -, h5tw, h5pers, h5wake, _, _, h5off, h5on, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a (fun h0 => hc5b (fun hc => h0 hA hc))
  have hidle5 : c5.idle = c.idle := by rw [hc5shape]; exact hidle2
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      cases hs : c3.agreed.stamps with
      | Off => rw [hc4b (fun _ => hs)]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4a hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [hc5b hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  -- The text stage takes the retained FIN (`go_text_stage_joins_retained_fin`).
  obtain ⟨hkeep, -⟩ := TcpLayerTopDataGeneralGo.go_stage_rx (bufLaw laws) (runsLaw laws) env (Or.inl hest)
    hgo (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, -⟩ := hkeep
  obtain ⟨closed, -, -, -, -, -, owed6, -, -, -, -, -, beforeFin, -, -, afterFin, finish, atFin,
    shapeBefore, _, tm, shape6, tmRt, tmTw, tmP, tmI, tmWake⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin (bufLaw laws) (runsLaw laws)
      h5recv ((h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest) stageRing stageRuns stageFin
      (TcpLayerTopDataGeneralGo.go_stage_mask (bufLaw laws) (runsLaw laws) env hgo hc3 (hc4a hA)
        (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf.1 hwf.2.2.2.2.2.2.2.1 hedge' hrfin hkept lifted textLifted inOrder newText hfin0
      hbytes reaches hc6
  obtain ⟨-, -, hncl⟩ := htail hA
  obtain ⟨_u, -, hc'eq⟩ := hncl (by rw [closed]; intro h0; cases h0)
  obtain ⟨_u, -, uShape, -, bfShape, -⟩ := shapeBefore
  rw [uShape] at bfShape
  have bfNext : beforeFin.recv.next.val < seq.LIMIT.val := by
    rw [atFin]; exact Nat.lt_trans hkept.2 hedge'
  have bfFin : beforeFin.recv.fin = false :=
    (congrArg (fun x : conn.Conn Bf Rn => x.recv.fin) bfShape).trans
      (by change c5.recv.fin = false; rw [h5recv]; exact hrfin)
  have bfState : beforeFin.state = .Established :=
    (congrArg (fun x : conn.Conn Bf Rn => x.state) bfShape).trans (by change c5.state = _; exact (h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest)
  have hidB : beforeFin.idle = c5.idle :=
    (congrArg (fun x : conn.Conn Bf Rn => x.idle) bfShape).trans rfl
  -- `arrive_fin` on ESTABLISHED: CLOSE-WAIT, idle Off kept, idle On rearmed.
  obtain ⟨af, afRun, -, afSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    beforeFin bfNext
  rw [finish] at afRun
  have hafe : afterFin = af := TcpLayerArrive.ok_inj afRun
  obtain ⟨_, _, _, _, hcms1, hestF, -⟩ := afSpec bfFin
  obtain ⟨hoff, hon⟩ := hestF bfState
  -- The fields of `c'` the tail leaves as `c5` had them.
  have hk : c'.now = c5.now ∧ c'.idle = c5.idle ∧ c'.keep_alive_ms = c5.keep_alive_ms ∧
      c'.user_timeout_ms = c5.user_timeout_ms ∧ c'.keep_alive_owed = c5.keep_alive_owed ∧
      c'.keep_alive_from = c5.keep_alive_from ∧ c'.last_heard = c5.last_heard ∧
      c'.probes_unanswered = c5.probes_unanswered ∧ c'.rtt = c5.rtt ∧ c'.retrans = c5.retrans ∧
      c'.outstanding_since = c5.outstanding_since ∧ c'.reopen = c5.reopen ∧ c'.send = c5.send ∧
      c'.agreed = c5.agreed ∧ c'.ack_delay_ms = c5.ack_delay_ms ∧ c'.challenge = c5.challenge ∧
      c'.tx_base_sum = c5.tx_base_sum ∧ c'.tx_max_len = c5.tx_max_len ∧ c'.nagle = c5.nagle ∧
      c'.opened = c5.opened ∧ c'.tos = c5.tos ∧ c'.hop_limit = c5.hop_limit ∧
      c'.probe_answered = c5.probe_answered ∧ c'.generation = c5.generation ∧
      c'.incarnation.tw_at_far = c5.incarnation.tw_at_far ∧ c'.timers = tm := by
    rw [hc'eq, shape6]
    cases hid : beforeFin.idle with
    | Off =>
      rw [hafe, hoff hid, bfShape]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | On =>
      obtain ⟨_, _, e, -⟩ := hon hid
      rw [hafe, e, bfShape]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k_now, k_idle, k_kam, k_utm, k_kao, k_kaf, k_lh, k_pr, k_rtt, k_retrans, k_os, k_reopen,
    k_send, k_agreed, k_ad, k_ch, k_sum, k_len, k_nag, k_op, k_tos, k_hop, k_pa, k_gen, k_twf,
    k_tm⟩ := hk
  have hnow' : c'.now = c.now := by rw [k_now, hc5shape]; exact hnow2
  have hidle' : c'.idle = c.idle := by rw [k_idle]; exact hidle5
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by rw [k_kam, hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by rw [k_utm, hc5shape]; exact hutm2
  have hrtt' : c'.rtt = c2.rtt := by rw [k_rtt, hc5shape]
  have hretrans' : c'.retrans = c2.retrans := by rw [k_retrans, hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by rw [k_os, hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by rw [k_reopen, hc5shape]
  have hsend' : c'.send = c2.send := by rw [k_send, hc5shape]
  have hagr' : c'.agreed = c2.agreed := by rw [k_agreed, hc5shape]
  have had' : c'.ack_delay_ms = c2.ack_delay_ms := by rw [k_ad, hc5shape]
  have hch' : c'.challenge = c2.challenge := by rw [k_ch, hc5shape]
  have hsum' : c'.tx_base_sum = c2.tx_base_sum := by rw [k_sum, hc5shape]
  have hlen' : c'.tx_max_len = c2.tx_max_len := by rw [k_len, hc5shape]
  have hpa' : c'.probe_answered = c2.probe_answered := by rw [k_pa, hc5shape]
  have hgen' : c'.generation = c.generation := by rw [k_gen, hc5shape]; exact hackfs.1
  have hnag' : c'.nagle = c.nagle := by rw [k_nag, hc5shape]; exact hackfs.2.1
  have hop' : c'.opened = c.opened := by rw [k_op, hc5shape]; exact hackfs.2.2.1
  have htos' : c'.tos = c.tos := by rw [k_tos, hc5shape]; exact hackfs.2.2.2.1
  have hhop' : c'.hop_limit = c.hop_limit := by rw [k_hop, hc5shape]; exact hackfs.2.2.2.2
  have htwf' : c'.incarnation.tw_at_far = false := by rw [k_twf, hc5shape]; exact htwf2
  have hst' : c'.state = .CloseWait := by rw [hc'eq]; exact closed
  have hft' : HasFourTuple c'.state := by rw [hst']; trivial
  have howes' : c'.owes = true := by rw [hc'eq]; simp [TcpLayerTopDataGeneralGo.tailOwes, owed6]
  -- The timers: `arrive_fin` keeps retransmit / TIME-WAIT / persist, the text stage too.
  have haf : afterFin.timers.retransmit = c5.timers.retransmit ∧
      afterFin.timers.time_wait = c5.timers.time_wait ∧
      afterFin.timers.persist = c5.timers.persist := by
    cases hid : beforeFin.idle with
    | Off => rw [hafe, hoff hid, bfShape]; exact ⟨rfl, rfl, rfl⟩
    | On => obtain ⟨_, _, e, -⟩ := hon hid; rw [hafe, e, bfShape]; exact ⟨rfl, rfl, rfl⟩
  have hrt' : c'.timers.retransmit = c2.timers.retransmit := by
    rw [k_tm, tmRt, haf.1]; exact h5rt
  have hpers' : c'.timers.persist = c2.timers.persist := by
    rw [k_tm, tmP, haf.2.2]; exact h5pers
  have htw' : c'.timers.time_wait = seq.FAR := by
    rw [k_tm, tmTw, haf.2.1]; exact h5tw.trans htw2
  have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) := by
    rw [k_tm]
    rcases tmWake with hw | htmEq
    · exact hw
    · rw [htmEq, hafe]
      cases hid : beforeFin.idle with
      | Off =>
        rw [hoff hid, bfShape]
        change c5.timers.wake.val = min c5.timers.retransmit.val
          (min c5.timers.ack.val (min c5.timers.time_wait.val
            (min c5.timers.persist.val c5.timers.idle.val)))
        rcases h5wake with hw | hw
        · exact hw
        · rw [hw]
          rcases hwake2 with hw2 | hw2
          · exact hw2
          · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot
      | On =>
        obtain ⟨_, _, e, _, hw⟩ := hon hid
        rw [e]
        exact hw
  -- The cold mask: `arrive_fin`'s row with the state moved ESTABLISHED -> CLOSE-WAIT.
  have hs1 : beforeFin.incarnation.state = .Established := bfState
  have hcms' : ColdMaskSound c' := by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · cases hid : beforeFin.idle with
      | Off =>
        rw [hc'eq, shape6, hafe, hoff hid] at hx ⊢
        apply hcms1.1
        unfold coldTx
        simp only [hs1]
        exact hx
      | On =>
        obtain ⟨_, _, e, -⟩ := hon hid
        rw [hc'eq, shape6, hafe, e] at hx ⊢
        apply hcms1.1
        unfold coldTx
        simp only [hs1]
        exact hx
    · cases hid : beforeFin.idle with
      | Off => rw [hc'eq, shape6, hafe, hoff hid] at hx ⊢; exact hcms1.2 hx
      | On =>
        obtain ⟨_, _, e, -⟩ := hon hid
        rw [hc'eq, shape6, hafe, e] at hx ⊢; exact hcms1.2 hx
  -- Keep-alive state, idle Off and idle On.
  have hkao_no_all : c.idle = .Off → c'.keep_alive_owed = .No := by
    intro hoff0
    obtain ⟨-, -, -, e_kao, -, -, -⟩ := h5off (hidle2.trans hoff0)
    obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    rw [k_kao, e_kao, hkao2]; exact (d_off hoff0).2.2
  have hkao_on_all : c.idle = .On →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c.now ∧ c'.last_heard = c.now ∧
      c'.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨e_kao, e_kaf, e_lh, _⟩ := h5on (hidle2.trans hon0)
      (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
      (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hon0; cases hon0)
      hisu2 (by rw [hnow2]; exact hos2)
    exact ⟨by rw [k_kao]; exact e_kao, by rw [k_kaf, e_kaf]; exact hnow2,
      by rw [k_lh, e_lh]; exact hnow2, by rw [k_pr]; exact hpr5_on hon0⟩
  have hkao_tw : c'.keep_alive_owed = .No := by
    cases hid0 : c.idle with
    | Off => exact hkao_no_all hid0
    | On => exact (hkao_on_all hid0).1
  have hkaf_le' : c'.keep_alive_from.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e_kaf, -, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', k_kaf, e_kaf, hkaf2]; exact o_kaf
    | On => rw [(hkao_on_all hid0).2.1, hnow']
  have hlh_le' : c'.last_heard.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, -, e_lh, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', k_lh, e_lh, hlh2]; exact o_lh
    | On => rw [(hkao_on_all hid0).2.2.1, hnow']
  have hOff : c.idle = .Off →
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧ c'.timers.idle = seq.FAR := by
    intro hoff0
    have hid : beforeFin.idle = .Off := hidB.trans (hidle5.trans hoff0)
    obtain ⟨e_tm, e_ka, e_ut, -, -, -, -⟩ := h5off (hidle2.trans hoff0)
    obtain ⟨w1, w2, w3⟩ := hidleOff2 hoff0
    have hti : c'.timers.idle = c5.timers.idle := by
      rw [k_tm, tmI, hafe, hoff hid, bfShape]
    refine ⟨?_, ?_, by rw [hti, e_tm]; exact w1⟩
    · rw [hc'eq, shape6, hafe, hoff hid, bfShape]; exact e_ka.trans w2
    · rw [hc'eq, shape6, hafe, hoff hid, bfShape]; exact e_ut.trans w3
  have hclOn : c.idle = .On → TcpLayerTopDataGeneralGo.IdleClauses c' := by
    intro hon0
    have hid : beforeFin.idle = .On := hidB.trans (hidle5.trans hon0)
    have hkOn : c'.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c' ∧
        c'.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c' ∧
        afterFin.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val := by
      obtain ⟨_, _, e, hidl, -⟩ := hon hid
      rw [hc'eq, shape6, hafe, e]
      exact ⟨rfl, rfl, hidl⟩
    obtain ⟨e_kao, e_kaf, _, e_pr0⟩ := hkao_on_all hon0
    exact idleClauses_of_rearm c' (hidle'.trans hon0) hft' (by rw [hkam']; exact o_kam)
      (by rw [hutm']; exact o_utm) e_kao e_pr0 (e_kaf.trans hnow'.symm)
      (by rw [hos', hnow']; exact hos2) (by rw [hsend']; exact hisu2) hkOn.1 hkOn.2.1
      (by rw [k_tm, tmI]; exact hkOn.2.2)
  refine ⟨hcms', howes', hgen', hrt',
    Or.inr (by rw [hc'eq, shape6]; exact sat_unack_pos _),
    hpers', htw', htwf',
    by rw [hrt', hnow', hrtt']; exact hrto2,
    by rw [hpers', hnow']; exact hpersF2,
    by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
    ?_, ?_, ?_, hwake',
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hkaf_le', by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hlh_le',
    by rw [hretrans', hnow']; exact hps2,
    hidle', had', hch', hsum', hlen', hnag', hop', htos', hhop', hkam', hutm',
    fun hon => by
      have hon0 : c.idle = .On := by rw [← hidle']; exact hon
      obtain ⟨_, hkaf, hlh, hpr0⟩ := hkao_on_all hon0
      exact ⟨hpr0, hlh, hkaf⟩,
    hpa',
    fun hoff0 => by
      obtain ⟨-, -, -, -, -, -, e_pr⟩ := h5off (hidle2.trans hoff0)
      rw [k_pr, e_pr]; exact hpr2,
    hos'⟩
  · intro h0
    cases hid0 : c.idle with
    | Off => exact absurd (hOff hid0).2.1 h0
    | On => exact (hclOn hid0).ut_valid h0
  · intro h0
    cases hid0 : c.idle with
    | Off => exact absurd (hOff hid0).2.2 h0
    | On => exact (hclOn hid0).idle_pos h0
  · cases hid0 : c.idle with
    | Off =>
      obtain ⟨ka', ut', idl'⟩ := hOff hid0
      exact ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => hkao_tw,
        fun _ => ⟨ka', ut', hkao_tw⟩, (fun hon => by rw [hidle', hid0] at hon; cases hon),
        KaOwedDue.of_no hkao_tw⟩
    | On =>
      exact ⟨(hclOn hid0).idle_min, fun _ => hkao_tw,
        (fun hoff => by rw [hidle', hid0] at hoff; cases hoff),
        fun _ => ⟨(hclOn hid0).ka_exact, (hclOn hid0).ut_exact⟩, KaOwedDue.of_no hkao_tw⟩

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
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (_hNB : NotBeforeInv mem laws s cs l)
    (_hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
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
    (_hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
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
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now) :
    let samp := sampOf c sg.stamps ack tv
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
  have hact_row : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen).1, by rw [hcs_nm]; simp,
      hmatch0⟩
  have hncr : ∀ t, Event.closeRequested t ∉ inc.proto :=
    TcpLayerTopRecoverable.established_no_close_requested hRows hR hact_row hest hrel
  obtain ⟨tw1, cl1, la1, fa1⟩ :=
    TcpLayerTopCloseArriveRfc.arrive_fin_to_closeWait inc.agreed inc.proto x hof hncr
  rw [hcw_st]
  exact ⟨tw1, cl1, la1, fa1⟩

/-- **The receive fields of the CLOSE-WAIT row** (item 3): the processed decision's
queue (none left: the FIN's run was the last held run), `rcv_sync`, the ring and
early-run bytes from `TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row`,
and `early_above_next` and `kept_fin_backed` (no early runs, the FIN taken). -/
theorem kept_join_recv
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (_hrel : TcpTopRel mem laws config key s l h)
    (_hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (_hNB : NotBeforeInv mem laws s cs l)
    (_hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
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
    (_hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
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
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let inc' := procInc inc (Entry.received x m :: es)
    ReceiveQueueOk inc.agreed inc.proto x ∧
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' := by
  intro x _ inc'
  have hest : c.state = .Established := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  obtain ⟨-, -, -, hrfin', hnext', hearly0, hedge', hirs', -, -, -, -, position, textPosition,
    beforeFin, lifted, textLifted, hb, hring, -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hestL : established inc.agreed inc.proto = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked env hmatch0 hft hiu
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have noSynBit : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
      (by rw [← hfl]; exact hsyn)
  obtain ⟨p0, run0, value0⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [lifted] at run0
  rw [← TcpLayerArrive.ok_inj run0] at value0
  have hpos : textPosition.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val := by
    rw [noSynBit] at textLifted
    change position + 0#u64 = ok textPosition at textLifted
    obtain ⟨sum, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := position) (y := 0#u64) (by
        have zero : (0#u64).val = 0 := rfl
        rw [zero, Nat.add_zero]
        scalar_tac))
    rw [textLifted] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    have zero : (0#u64).val = 0 := rfl
    rw [value, zero, Nat.add_zero]
    exact value0
  have hruns := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.1
  obtain ⟨hq, h1, h2, h3⟩ := TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row
    (bufLaw laws) (runsLaw laws) (bts := bts) env hmatch0 hest (Bool.or_eq_true_iff.mpr (Or.inl hestL)) hseg hdata hsyn (by
      obtain ⟨-, k0, -, p0', t0', l0', tl0', i0', n0', -⟩ := hslice
      exact TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.spec hfin k0 hseg hB2 noSynBit l0' tl0' i0' n0') hverd
    hrfin hkept hpos hruns hrfin' hnext' hb hring hearly0 hedge' hirs' (ce && ecnOn c) samp
  have hnr : ∀ e ∈ es, ∀ y m', e ≠ .received y m' := by
    intro e he y m' heq
    rcases hes e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] at heq <;> cases heq
  obtain ⟨r1, r2, r3⟩ := TcpLayerTopDataGeneralGoTextRecv.rx_payload_procInc (c6 := c') (c' := c')
    (m := m) (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he)) hnr rfl rfl rfl rfl h1 h2 h3
  refine ⟨hq, fun _ _ => r1, fun _ _ => r2, fun _ _ => r3, ?_, ?_⟩
  · intro _ k hk
    rw [hearly0] at hk; simp at hk
  · intro _ h
    unfold keptPeerFin at h; rw [hrfin'] at h; simp at h

/-- **`ts_sync` of the CLOSE-WAIT row** (item 4): the receive tail keeps the
Timestamps state `note_timestamp` left (`ts_recent`, `recv_cold.ts_recent_at`). -/
theorem kept_join_ts_sync
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (_hrel : TcpTopRel mem laws config key s l h)
    (_hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (_hNB : NotBeforeInv mem laws s cs l)
    (_hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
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
    (_hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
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
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' := by
  intro _ _ _
  have hest : c.state = .Established := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  obtain ⟨hm, hpass⟩ :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hrst hverd
  obtain ⟨htk, hcw_st, -, -, hnext', -, hedge', -, -, hnow', -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  have hnext_ge : c.recv.next.val ≤ c'.recv.next.val := by
    rw [hnext']; exact Nat.le_succ_of_le hkept.1
  have hnss' : c'.state ≠ .SynSent := by rw [hcw_st]; intro h0; cases h0
  -- The text stage keeps the Timestamps receive state: it ends in CLOSE-WAIT, not
  -- TIME-WAIT (`TcpLayerTopDataGeneralGo.arrive_text_ts_at`).
  refine peerFin_ts_sync hRows hslot hopen hmatch0 env hseg hrst hsyn hack hverd hm hpass hgo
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
    (_hrel : TcpTopRel mem laws config key s l h)
    (_hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (_hNB : NotBeforeInv mem laws s cs l)
    (_hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (_hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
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
    (_hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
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
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now) :
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
        tcpShiftFor config.receive_bytes.val ∧
      RingWf (bufLaw laws) c'.recv_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      c'.recv.edge.val - c'.recv.next.val ≤
        ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val := by
  obtain ⟨-, -, -, -, hnext', -, hedge', -, -, -, -, -, _, _, beforeFin, -, -, hb, hring, -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  obtain ⟨hwf', hlen, -, hblen, -⟩ := hb
  have hft : HasFourTuple c.state := by rw [hslice.1]; trivial
  obtain ⟨-, -, w_rc, -, -, -, -, -, -, -, -, -, -, -, -, w_four⟩ := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_room,
    -⟩ := w_four hft
  refine ⟨by rw [hring, hlen]; exact hRows.rx_shift_eq at_ c hslot, by rw [hring]; exact hwf',
    by rw [hring, hlen]; exact w_rc, ?_⟩
  rw [hring, hlen, hedge', hnext']
  have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hslice.2.1.1
  have : c.recv_cold.early_fin.val < c.recv.edge.val := hslice.2.1.2
  omega

/-- **`ProcRowOk` of the CLOSE-WAIT row after a `KeptJoinSlice` receive**: the
processed decision with no queued position, its burst the RTT sample (if
any) and the congestion record, no further reaction. Modelled on
`TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_procRowOk`; the
peer's FIN comes from the retained FIN (`TcpLayerTopInv.kept_fin_backed`),
not from the segment, and the text before it is written to the ring. Also
returns the new state and the kept reports, which the `ProcOut` wrapper
reads. -/
theorem peerFin_est_kept_adv_procRowOk
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinText laws c arv sg)
    (hcls : c.send.una.val < ack.val)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hurg_ok : ∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv))]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv))]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv))
      m (rttOf c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
      (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
          (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val)) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let es := burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val
    let rest := advRest (slotRecordId at_ c) x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg)
      (pinReaction c c2 c' ack sg c.now.val)
    c'.state = .CloseWait ∧
    ProcRowOk mem laws config key s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  intro samp optRtt x u es rest
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have hest : c.state = .Established := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hadv : c.send.una.val < ack.val := hcls
  have hpins := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val))
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
    rw [hrr] at h; cases h
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ackL, hliftL, -, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hliftL
    rw [TcpLayerArrive.ok_inj hliftL]; exact hhi
  obtain ⟨hm, hpass⟩ :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hrst hverd
  obtain ⟨htk, hcw_st, hack_owed', hrfin', hnext', hearly0, hedge', hirs', hrepU, hnow',
    hun_lo, hun_hi, -, -, -, -, -, -, -, hrows'⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  have hclose : c'.reports.close = c.reports.close := by
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hrepU.2 hn]
    · rw [(hrepU.1 hn).1]
  obtain ⟨hcms', howes', hgen, hrt_k, hackt_k, -, htw_k, htwf_k, hrto_fl, hpers_fl,
    hpers_w, hut_v, hidle_pos, hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi,
    hkaf, hus, hos, hlh, hps, hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos',
    hhop', hkam', hutm', hon_pr, hpa_eq, hpr_off_eq, hout_since⟩ := kept_join_timers hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk
  have hst_sync := kept_join_state_sync hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk
  have hesE : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t optRtt u (pinCong c c2 c' ack)
      (pinCwndRed c c2 ack sg) (rs := pinReaction c c2 c' ack sg c.now.val)
      (fun e he => (hpins.1 e he).1.1)
  obtain ⟨hrq, hrecv'⟩ := kept_join_recv hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv samp es rest hesE hslice hclk
  have hts' := kept_join_ts_sync hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv samp es rest hesE hslice hclk
  have hring' := kept_join_ring hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hpr_off := peerFin_hpr_off hRows hslot hft hrec
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hpins.1 e he).1
  let es2 : List (Entry Msg) :=
    TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
    TcpLayerTopDataProcBurst.optEntry (pinCong c c2 c' ack) (Entry.congestion x.t) ++
    TcpLayerTopDataProcBurst.optCwnd (pinCwndRed c c2 ack sg) x.t ++ pinReaction c c2 c' ack sg c.now.val
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
    simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
  have hes2_eq : es2 = burstEs x.t none u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val := by
    simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
  have hes2_react : ∀ e ∈ es2, ReactEntry e := by
    rw [hes2_eq]; exact TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t none u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (fun e he => (hrs e he).1)
  have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
    rw [hes2_eq]; exact burstEs_nortt (fun e he => (hpins.1 e he).2)
  have hes : ∀ e ∈ es, ReactEntry e := hesE
  have hntw' : c'.state ≠ .TimeWait := by rw [hcw_st]; intro h; cases h
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun _ hs => by
    rw [hfin_none] at hs; cases hs
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
  obtain ⟨huna2, hurg2, r_rt, r_lt, r_uact, r_probe, -⟩ :=
    peerFin_est_adv_ack_stage env (Or.inl (by simp [hfin_none])) hlift hadv hack_le hgo
  have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
  obtain ⟨-, -, -, -, -, -, -, -, hagr2, -, hobs⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback (row := c2)
      (bufLaw laws) (runsLaw laws) env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hgo hlift hadv rfl
  obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) ∧
        TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg.stamps ack c'.rtt env.rtt_valid := by
      rw [htk.rtt]; exact (hobs hiu).2
    rw [hes_split]
    refine And.imp id (fun h _ => h) ?_
    exact (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
      (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
      hmatch0 hft hestL hready hes2_react hes2_nortt observed htv
      (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
      (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
  have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
    · have hoffc : c.agreed.stamps = .Off := by rw [← hagr2, ← htk.agreed]; exact hcl.1
      have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hkeptK := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len ack env.cold env.send_buf env.sacked
        env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight c2 (Or.inl hest) hiu hadv hack_le hlift hgo
      have hcov : c.karn.seq.val ≤ ack.val := by
        by_contra hlt
        have h1 : c'.karn.active = true := by
          rw [htk.karn]; exact hkeptK hoffc hcl.2.2 (by omega)
        rw [hcl.2.1] at h1; cases h1
      have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
        intro ev hev te hte
        have h1 := hrel.clock_inv.host_time_le ev hev te hte
        have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
          rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
        rw [hnow]; omega
      have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
        TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
          (by rw [hcs_nm]; simp)
      obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
      have hsent : c.karn.sent_at.val ≤ c.now.val := by
        rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
      have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps) hadv
        htv tv htv
      simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent, and_self,
        ↓reduceIte, Option.map_some] at hsome
      obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
      exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
        hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
        (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
    · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
        (bufLaw laws) (runsLaw laws) hmatch0 hft (hobs hiu).1 htk.karn (by rw [huna_eq])
        (Nat.le_of_lt hadv) g_max (by rw [htk.agreed, hagr2])
        (fun h1 h2 => by
          cases h3 : c.karn.active
          · rfl
          · exact absurd ⟨h1, h2, h3⟩ hcl)
        hes
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      (Or.inl hest) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := (hsnd (by rw [hcw_st]; trivial) (by rw [g_iss, g_max]; exact hiss_max)).2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
      huna_eq] at h1
    exact h1
  have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
      (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync htr0 hmatch0 hft
      (Or.inl hfin_none) env.iss_le_una env.una_le_max env.flight_le
      (hRows.send_max_le_buf at_ c hslot hft) hiu hadv hack_le huna_rx hes g_iss
      (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
  have hretrans' : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hlt_m : ack.val < c.send.max.val
    · obtain ⟨hru, hrr1, hros⟩ := r_lt hlt_m
      have hmoved : ((sndState inc.agreed inc.proto).una !=
          (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
        have h1 : acksNew inc.agreed inc.proto x = true := by
          rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg hack
            hgo hlift]
          exact decide_eq_true hadv
        unfold acksNew at h1
        rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
        simp only [bne_iff_ne, ne_eq]
        intro heq; rw [heq] at h1; omega
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd hmoved
        (by rw [g_iss, huna_eq]; omega)
        (by rw [g_max, huna_eq]; have := env.flight_le; omega)
        hntw' hack rfl
        (by rw [htk.retrans, hru]; rfl)
        (by rw [htk.retrans]; exact hrr1)
        (fun hon => by
          have hon0 : c.idle = .On := by rw [← hidle']; exact hon
          rw [hout_since, htk.retrans, hru]; exact hros hon0)
        (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
    · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
  have hstill : ∀ z, outstanding (sndState inc.agreed
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
      outstanding (sndState inc.agreed inc.proto) z = true := by
    intro z hz
    rw [proto_procInc] at hz
    have hws' : CwndOnly (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
      rw [← hes_split]; exact cwndOnly_proj hes
    rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
    have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
          (sndState inc.agreed inc.proto).iss ∧
        (sndState inc.agreed (inc.proto ++ [.received x])).nxt = (sndState inc.agreed inc.proto).nxt :=
      ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
          (by rw [hss0.1]; rfl)).2.1,
       (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
          (by rw [hss0.1]; rfl)).2.2⟩
    unfold outstanding at hz ⊢
    obtain ⟨his, hin⟩ := Bool.and_eq_true_iff.mp hz
    rw [hss_r.1] at his
    rw [hss_r.2, huna_rx, hss0.2.2.1] at hin
    rw [hss0.2.1, hss0.2.2.1]
    exact Bool.and_eq_true_iff.mpr ⟨his, inRange32_shrinks_of_adv z hadv hack_le env.flight_le hin⟩
  have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rw [hes_split]
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hestL hready hes2_react
      hes2_nortt (hmatch0.last_send_rto hft hestL) hstill
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hrto_le : (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
        (entries (procInc inc (.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
      ≤ (c'.rtt.rto.val : Rat) := by
      rw [← hes_split]; exact (hrto' (by rw [hcw_st]; trivial)).1
    have hlastRto : optRtt = none → c'.send.una.val < c'.send.max.val → ∀ t0 r0,
        lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) (UInt32.ofNat c'.send.una.val) =
          some (t0, r0) →
        r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
      intro _ hlt t0 r0 hls
      have hout0 : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c'.send.una.val) = true := by
        unfold outstanding
        rw [hss0.2.1, hss0.2.2.1, huna_eq]
        rw [huna_eq, g_max] at hlt
        exact Bool.and_eq_true_iff.mpr ⟨by rw [hss0.1]; rfl,
          inRange32_of_lt_of_le hadv hlt env.flight_le⟩
      exact hmatch0.last_send_rto hft hestL _ t0 r0 hout0 hls
    have htimer_disj : c'.timers.retransmit = seq.FAR ∨
        (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤
          c'.timers.retransmit.val ∨
        c'.send.una = c'.send.max := by
      have hrtt_eq : c'.rtt = c2.rtt := htk.rtt
      rcases r_rt with h1 | h2 | hfull
      · exact Or.inl (hrt_k.trans h1)
      · exact Or.inr (Or.inl (by
          rw [hrt_k]; simpa [TcpLayerTopCloseSpec.connRtoU64, hrtt_eq] using h2))
      · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
    rw [hes_split]
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL hready hes2_react
      hes2_nortt htime hrto_le hlastRto htimer_disj
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  have hzwp : (c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true := by
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      have := congrArg UScalar.val g_iss; omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw' hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw'
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩) (fun _ => hzwp)
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft
      (fun h => by
        obtain ⟨-, -, o_un, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
      (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
      hedge'
  have hsamp_ok := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv).1 bts (ce && ecnOn c) []
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift ⟨by omega, hack_le⟩ hgo
  have hc2est : c2.state = .Established := by rw [hest] at hst2; exact hst2
  have hc2tw : c2.state ≠ .TimeWait := by rw [hc2est]; intro h0; cases h0
  have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
  have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hm hpass hgo hrun
    (by rw [hrecv2]; exact env.next_lim) hfromtw2
  have hes_eq : ¬ advEntered c c2 ack → es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
      [Entry.congestion x.t cv] ++
      TcpLayerTopDataProcBurst.optCwnd
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
    intro hno_ent
    obtain ⟨hcg, hcr, hpr⟩ := hpins.2.1 hadv hno_ent
    show burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val = _
    rw [hcg, hcr, hpr]
    exact burstEs_some_eq _ _ _ _ _
  have hsaved := TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft
    hestL
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
      (hrto' (by rw [hcw_st]; trivial)).1
    rw [procInc_entries] at hrto0
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    by_cases hent : advEntered c c2 ack
    · obtain ⟨hcg, hcr, hpr⟩ := hpins.2.2.1 hent
      have heq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
            TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
          (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
            Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩ ::
            TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) x.t) := by
        show burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
          pinReaction c c2 c' ack sg c.now.val = _
        rw [hcg hadv, hcr, hpr, burstEs_exit_eq]
        rfl
      rw [heq] at hrto0
      rw [heq]
      exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
        (hfiniss := hrec.2.1.fin_past_iss)
        (hfinmax := TcpLayerTopCloseArrivePeerFinResidual.open_fin_lt_max hR hRows hslot hcs_nm hmatch0
          hrec.2.1.recv_fin_state env.state)
        env hmatch0 (Or.inl hest) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt htail
        (fun _ => hrt_k) (Or.inl hiu) rfl rfl rfl hlift hadv huna_rx hrb.ecn_off_quiet hrto0 hent
        (by rw [hcw_st]; intro h0; cases h0) hsaved
    have hno_ent := hent
    rw [hes_eq hno_ent] at hrto0
    rw [hes_eq hno_ent]
    exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
      (hfiniss := hrec.2.1.fin_past_iss)
      (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
      (hfinmax := TcpLayerTopCloseArrivePeerFinResidual.open_fin_lt_max hR hRows hslot hcs_nm hmatch0
        hrec.2.1.recv_fin_state env.state)
      env hmatch0 (Or.inl hest) hseg hsyn hgo (fun _ => hc2tw) htk.agreed htk.send htk.rtt htail
      (fun _ => hrt_k) (Or.inl hiu) rfl rfl rfl hlift hadv huna_rx hrb.ecn_off_quiet
      hrb.ecn_may_mark hrto0 hno_ent (by rw [hcw_st]; intro h0; cases h0)
  have hcong0 : ¬ advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
        [Entry.congestion x.t cv]))) := by
    intro hno_ent
    obtain ⟨tailCong, tailSend, -⟩ :=
      kept_join_tail_keep hRows hslot hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
    by_cases hf : c.congestion.recovery = .Fast
    · have quietF : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
        intro h2
        by_contra hgt
        exact hno_ent ⟨h2, fun h0 => hgt h0.2⟩
      have hvalid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
      exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_fast (bufLaw laws)
        (runsLaw laws) (x := x) (m := m) env hmatch0 hseg hack hgo hft
        (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) tailSend tailCong
        htk.ends htk.send_cold htk.agreed htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl
        hlift hadv huna_rx hf quietF
        (TcpLayerTopTimersTickRtoOk.saved_flight_from_log hmatch0 hvalid hft hestL hf)
    have hnf : c.congestion.recovery ≠ .Fast := hf
    have quiet : c2.congestion.recovery ≠ .Fast := by
      intro h2
      by_cases hq : c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val
      · exact hnf hq.1
      · exact hno_ent ⟨h2, hq⟩
    by_cases hE : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
    · exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_ece (bufLaw laws)
        (runsLaw laws) (x := x) (m := m) env hmatch0 hseg hack hgo hft
        (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) tailSend tailCong
        htk.ends (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq htk.send_cold) htk.agreed
        htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl hlift hadv huna_rx hnf hE.1 hE.2
        quiet
    · refine TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_cc (bufLaw laws)
        (runsLaw laws) (x := x) (m := m) env hmatch0 hseg hack hgo hft
        (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) tailSend tailCong
        htk.ends (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq htk.send_cold) htk.agreed
        htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl hlift hadv huna_rx hnf ?_ quiet
      cases hk : c.agreed.ecn
      · exact Or.inl rfl
      · right
        cases h2 : x.seg.header.flags.ece
        · rfl
        · exact absurd ⟨hk, h2⟩ hE
  have hcong' : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hent : advEntered c c2 ack
    · obtain ⟨hcg, hcr, hpr⟩ := hpins.2.2.1 hent
      show Fld.cong_sync.holds _ _ _ _ _ (procInc inc (Entry.received x m ::
        (burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
          pinReaction c c2 c' ack sg c.now.val)))
      rw [hcg hadv, hcr, hpr]
      exact (peerFin_est_bare_adv_cong_sync_any (m := m) (t := x.t) (optRtt := optRtt)
        (reduced := pinEntryRed c c2 sg) (bts := bts) (ceHon := ce && ecnOn c) (samp := samp)
        (q := []) (optUrg := u) hR hcs_nm hmatch0 hrec env (Or.inl hest) hiu hseg hsyn hack hgo
        hlift hadv htk.send htk.congestion htk.send_cold htk.agreed htk.ends htk.has_rx_ack_window
        htk.last_rx_ack_window (by rw [hcw_st]; trivial)).2 hent
    by_cases hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · rw [hes_eq hent, decide_eq_true hcut,
        show (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
            [Entry.congestion x.t cv] ++ TcpLayerTopDataProcBurst.optCwnd true x.t) :
              List (Entry Msg)) =
          (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
            [Entry.congestion x.t cv])) ++ [Entry.wire (.cwndReduced x.t)] by
          simp [TcpLayerTopDataProcBurst.optCwnd]]
      exact TcpLayerTopCloseArrivePeerFinResidual.cong_sync_snoc_cwndReduced (hcong0 hent)
    · rw [hes_eq hent, decide_eq_false hcut,
        show TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++ [Entry.congestion x.t cv] ++
            TcpLayerTopDataProcBurst.optCwnd false x.t =
          TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++ [Entry.congestion x.t cv] by
          simp [TcpLayerTopDataProcBurst.optCwnd]]
      exact hcong0 hent
  have hmatch' := peerFin_rowMatchesInc (hsc := by
      -- `stream_closed`: the pinned reaction of an advancing ACK (`sc_pin_adv`)
      dsimp only
      have hntwK : c.state ≠ .TimeWait := by rw [hest]; intro h0; cases h0
      have hnsrK : c.state ≠ .SynReceived := by rw [hest]; intro h0; cases h0
      refine TcpLayerTopStreamClosedPeerFin.sc_pin_adv env hmatch0 hrec.2.1 hft hntwK hnsrK hestL
        hiu ?_ hgo hlift hadv hack_le ?_ htk.congestion
        (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0
          hft hestL hF) _ _ _
      · exact hseg
      · rw [peerFin_go_acks_new (mem := mem) (laws := laws) env
          (by rw [(hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)).1]; rfl) hseg
          hack hgo hlift]
        exact decide_eq_true hadv) (r := r_evs) (hrecv_move := ⟨by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega, hedge'⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hact hgo htk
    ce hce (fun h _ hon => hce_back h hon) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hest]; intro h; cases h) hmatch0 env (hmatch0.crossing_offers hft))
    hurg_ok hurg_new
    hreact hrs hstep (Or.inl hcw_st) hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set
    g_has g_lastw hnag' hop' htos' hhop' hkam' hutm' ⟨hun_lo, hun_hi⟩
    (fun _ => hackt_k) (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun hcl => by rw [hcw_st] at hcl; cases hcl)
    (fun hui' => by
      exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ hon => by
      by_cases hent : advEntered c c2 ack
      · -- the SACK entry ends the CUBIC epoch
        exfalso
        have hep := TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_entry_epoch hR hcs_nm hmatch0
          env (Or.inl hest) hiu hgo hlift hadv hent
        rw [htk.cc, hep] at hon
        cases hon
      · obtain ⟨-, -, hpr⟩ := hpins.2.1 hadv hent
        rw [hpr]
        exact TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (fun hui _ => absurd (congrArg UScalar.val hui) (by omega))
  have hearly_cap : config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length := by
    have w_rc := (hRows.slot_wf at_ c hslot).2.2.2.2.1
    rw [hrows']; exact w_rc
  have hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) :=
    ⟨by rw [hearly0]; exact Nat.zero_le _,
      by simp [TcpLayerSackInv.boardOf, hearly0, TcpProtoSpec.SackRecovery.Apart],
      fun _ hx => by simp [TcpLayerSackInv.boardOf, hearly0] at hx⟩
  refine ⟨hcw_st, ?_, hrtoEst'⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    (Or.inl hcw_st) hack_owed' howes' hcms' hclose hring' hearly_cap hearly_runs hirs' hedge'
    (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
    (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by
        exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w (fun htw => absurd htw hntw')
    (fun _ => ⟨htw_k, htwf_k⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le hnow' hrhi
      (fun _ => by
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_k))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le howes'
      (fun _ => by
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_k))

/-- **The `KeptJoinSlice` arm of `other_go`**: the `ProcOut` of a `KeptJoinSlice` receive,
from `est_adv_kept_join_reaction_ok`, `peerFin_est_kept_adv_procRowOk` and
`TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk`: no
queued position (`receiveQueueOk_nil`), no urgent report (URG clear), the
reports kept, no further reaction (`no_further_reactions`). -/
theorem otherGoKeptJoinAdv_kept : OtherGoKeptStepOf @KeptJoinSlice (fun _ _ => KeptFinStepOk) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hslice
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift hsack hclk _ _ _ _ _ _ _ _ _ _ _ _
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hest : c.state = .Established := hslice.1
  have hurg : arv.segment.header.flags.urg = false := hslice.2.2.2.1
  have hreact := est_adv_kept_join_reaction_ok (bts := bts) (m := m) (tv := tv)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack (hfin) hnet hdst hsrc hrr
    hgo hrun hbytes hlift htv hslice
  -- `ReactionStep`: the pinned witnesses (`peerFin_est_bare_adv_reaction_step`)
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  have hfinN : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  obtain ⟨tailCong, tailSend, tailState⟩ :=
    kept_join_tail_keep hRows hslot hmatch0 env hseg hrst hsyn hack (hfin) hgo hrun hbytes
      (keptJoinText_of_slice hslice)
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest]))
    hcs_nm hmatch0 hrec hnet hsyn
  have hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
            (sampOf c sg.stamps ack tv)) m ::
          burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (pinCong c c2 c' ack)
            (pinCwndRed c c2 ack sg))
        (pinReaction c c2 c' ack sg c.now.val) := fun q optUrg =>
    peerFin_est_bare_adv_reaction_step (optRtt := rttOf c sg.stamps ack tv) (q := q)
      (optUrg := optUrg) hR hcs_nm hmatch0 hrec env (Or.inl hest) hiu hseg hsyn hack hgo hlift
      hslice.2.2.2.2.1 hack_le tailSend tailCong (by rw [tailState]; trivial) hrep hsack
      (fun at' h0 => by rw [hfinN] at h0; cases h0) htime
      (by simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv) none none q)
  have hu0 : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport
    rw [urgentNotify_of_no_urg hseg hurg]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, hrepU, -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack (hfin) hgo hrun hbytes (keptJoinText_of_slice hslice)
  have hrep' : c'.reports = c.reports := hrepU.2 (urgentNotify_of_no_urg hseg hurg)
  obtain ⟨hcw', hok, hestR⟩ := peerFin_est_kept_adv_procRowOk (s' := s') hrel hR hRows hNB hDue
    hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
    hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv (keptJoinText_of_slice hslice)
    hslice.2.2.2.2.1 hclk
    (fun n hn => by rw [hu0] at hn; cases hn)
    (fun _ _ uOff hu _ _ => by
      rw [TcpLayerTopCloseArrivePeerFinInputs.rxUrgentOffset_none_of_no_urg _ _ _ hurg] at hu; cases hu)
    (hreact [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
    (hstep [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
  simp only [hu0] at hok hestR
  exact ⟨ce && ecnOn c, [], sampOf c sg.stamps ack tv, _, _, none,
    TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk (hloss :=
      TcpLayerTopCloseArrivePeerFinResidual.pinReaction_loss_una c c2 c' ack sg c.now.val) [] none
      (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (pinReaction c c2 c' ack sg c.now.val)
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      (fun _ h0 => by cases h0)
      (by
        intro _ _ _ uOff hu
        rw [TcpLayerTopCloseArrivePeerFinInputs.rxUrgentOffset_none_of_no_urg _ _ _ hurg] at hu
        cases hu)
      (hreact [] none)
      (fun e he => ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
        (t := c.now.val)).1 e he).1) (hstep [] none)
      (fun _ => by unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩)
      (fun _ h0 => by cases h0) hok (by rw [hcw']; trivial) hestR⟩

#print axioms kept_join_step
#print axioms otherGoKeptJoinAdv_kept

end TcpLayerTopDataArriveOtherGoKeptFin
