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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.DataKept
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Slice.Arm
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopDataGeneralGoSameAckFields: owed_sync on the same-ACK slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## `owed_sync` on the same-ACK slice -/

section Owed

open TcpLayerTopFrame (Fld)

open TcpLayerTopDataGeneralGoLog (procInc)


open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj)

open TcpLayerSackInv (RunsInv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `RowMatchesInc.owed_sync` of the processed row on the same-ACK slice, for
the record's new log `inc.log ++ .received x m :: es` with a quiet reaction
`es`: the processed receive and its reaction owe nothing new
(`ended_and_owed_snoc_process_open`), the run keeps `ack_owed`
(`go_slice_arm`), SND.NXT and ISS, and without text it keeps RCV.NXT
(`go_slice_ecn_tail`). With text, RCV.NXT moves forward inside the offered
window, whose edge the run keeps, so an owed ACK stays at or below it
(`owedWindow_after_receive`). -/
theorem same_ack_owed_sync_slice (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {es : List (Entry Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hact : x.d.action = .process) (hxv : x.d.verdict = rxVerd c x.seg)
    (hxn : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hes : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e) :
    Fld.owed_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; unfold rowPhase; rcases hest with e | e | e <;> rw [e]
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
  obtain ⟨-, -, harm, -⟩ := TcpLayerTopDataGeneralGo.go_slice_arm lwB lwE env hm hwf hruns hroom
    hle hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨-, -, -, ⟨hmono, hcap, hedge'⟩, -⟩ := go_slice_ecn_tail lwB lwE env hm hwf hruns hroom
    hle hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  -- SND.NXT and ISS: the ACK check on a segment that advances no data keeps them
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom
      hle hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -⟩ := view
  obtain ⟨position, lifted, unadvanced, _⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ position.val ∧
      position.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  have inRangeFacts := inside range
  have iss2 := inRangeFacts.iss_kept
  have next2 := inRangeFacts.next_after
  simp only [Nat.not_lt.mpr unadvanced, ↓reduceIte] at next2
  dsimp only [Fld.holds]
  intro _ r hr
  have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  rw [hagrI, TcpLayerTopDataGeneralGoAckObs.proto_procInc,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _
      (cwndOnly_proj hes)] at hr
  rcases howedAll r hr with hr | ⟨hout, rfl⟩
  swap
  · -- outside the window: the run owes the ACK, and the zero window keeps RCV.NXT
    have hao := (TcpLayerTopDataGeneralGo.go_slice_untaken_owed lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hout).1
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
        hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hsendA⟩)
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rw [vsend, next2, iss2]; exact hn

#print axioms same_ack_owed_sync_slice

end Owed

end TcpLayerTopDataGeneralGoSameAckFields
