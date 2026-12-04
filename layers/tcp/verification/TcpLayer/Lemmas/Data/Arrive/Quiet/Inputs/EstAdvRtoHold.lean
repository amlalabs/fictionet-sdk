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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Alive.HeardOff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceCut)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact quietReact_reaction quietReact_react
  quietReaction_quiet lossSuffix_quiet react_kept react_frame procInc_cons_split reads_kept
  QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords SavedEst LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

set_option autoImplicit false

namespace TcpLayerTopDataArriveQuietInputs

variable {M Bf Rn Rw Ow : Type}

/-- Advancing the host clock to `max now s.clock` with `.clockTick` preserves
`TcpTopInvPlus`. -/
theorem tcpTopInvPlus_clock_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopInvPlus mem laws config key s l h) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let sClk := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
    TcpTopInvPlus mem laws config key sClk (l ++ [.clockTick t]) h ∧
      r.At t [.clockTick t] ∧ OnTime r l [.clockTick t] t t := by
  intro r t sClk
  obtain ⟨cs, hR, hRows, hNb, hDue, hRec⟩ := hRel.witness_records
  obtain ⟨relC, atC, onC, hRC, hRowsC, hNbC, hDueC⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now []
      (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs])
      hRel.toRel hR hRows hNb hDue
  have relC' : TcpTopRel mem laws config key sClk (l ++ [.clockTick t]) h := by
    simpa only [List.append_nil, TcpLayerStepClock.stepped] using relC
  have hRecC : RecordsInv laws sClk cs := by
    dsimp only [sClk]
    split <;> exact hRec
  exact ⟨⟨relC'.kept, relC'.clock_inv, relC'.host_queue,
    ⟨cs, hRC, ⟨hRowsC, hRecC⟩, hNbC, hDueC⟩, relC'.no_wire_close, relC'.no_rtt_cleared, relC'.open_first⟩, atC, onC⟩

section EstablishedDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 3: Unconditional `w_karn_covered`, `w_rto_hold`, and `Fld.alive_sync` -/

/-- **`w_karn_covered` for `goStep_adv`**: an active Karn marker with Timestamps off
that is cleared on the processed `Established` row was covered by `ack`. -/
theorem est_adv_karn_covered {c c2 c' : conn.Conn Bf Rn}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hwf : RingWf (bufLaw laws) c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val +
          (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val) :
    c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
    (bufLaw laws) (runsLaw laws) c sg sack sack_len ack env.cold env.send_buf env.sacked
    env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
    (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
    env.cong env.rtt_valid env.rtt_bounded hflight c2 hest.takesText.openEnvState hiu hadv hack_le hlift hgo
  obtain ⟨-, -, -, -, -, hkarn_eq, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd
      hbytes
  obtain ⟨tagr, -, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws) (runsLaw laws)
      env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd
      hbytes
  intro hoff' hact' hact0
  have hoff0 : c.agreed.stamps = .Off := by
    obtain ⟨_, _, _, hstep', hlift', hout, hin, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hstep'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      by_contra hn; cases (hout (by omega)).1
    have hagr2 : c2.agreed = c.agreed :=
      TcpLayerTopCloseArriveAckSyncSpec.AckInRange.agreed_eq _ _ _ _ (hin hrng)
    rw [tagr, hagr2] at hoff'
    exact hoff'
  by_contra hlt
  have hlt' : ack.val < c.karn.seq.val := by omega
  have hc2 := hkept hoff0 hact0 hlt'
  rw [hkarn_eq, hc2] at hact'
  cases hact'

/-- `arrive_ack_with` on an `Established` advancing ACK preserves `ecn.timer_hold = true`
unconditionally (even without a clock-margin premise). -/
private theorem est_arrive_ack_with_hold_kept {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hcms : ColdMaskSound c) (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hmlim : c.send.max.val < seq.LIMIT.val)
    (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c seg) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hhold : c.ecn.timer_hold = true) :
    c2.ecn.timer_hold = true := by
  have hlim : c.send.una.val < seq.LIMIT.val := by omega
  obtain ⟨low, lowRun, lowVal⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una
    c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by change ¬ ack.val < low.val; omega
    have above : ¬ ack > c.send.max := by change ¬ c.send.max.val < ack.val; omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩; rw [same] at hiu; exact Nat.lt_irrefl _ hiu
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low hlift lowRun inside notSynReceived
  rw [wrapper notInitial] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨_, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨_, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases read : c.incarnation.state <;> rw [read] at stateRun <;>
      first
        | exact False.elim (hest.takesText.ne_timeWait read)
        | exact (TcpLayerArrive.ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, _⟩, hs1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;>
      exact (Prod.mk.inj (TcpLayerArrive.ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, _⟩, h1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.ecn = c.ecn ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.send.iss = c.send.iss ∧
      self1.rtt = c.rtt ∧ self1.rtt_config = c.rtt_config ∧ self1.cc = c.cc ∧
      self1.state = c.state ∧ self1.send_buffer = c.send_buffer ∧ ColdMaskSound self1 ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val := by
    split at h1
    · obtain ⟨⟨_, _⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨_, _, _, _, hrun, hinv, -, -, hsound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsound, hinv⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms, hsacked⟩
  obtain ⟨e1ecn, e1cong, e1una, e1max, e1iss, e1rtt, e1cfg, e1cc, e1st, e1buf, e1cms, e1runs⟩ :=
    hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hee1 : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;>
      exact (Prod.mk.inj (TcpLayerArrive.ok_inj he)).1.symm
  subst hee1
  obtain ⟨b3, hb3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at hb3
  obtain rfl := (TcpLayerArrive.ok_inj hb3).symm
  obtain ⟨self2, h2, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  rw [hs1eta] at h2
  have hwf1 : CongestionWf self1.congestion self1.cc.cubic := by rw [e1cong, e1cc]; exact hwfc
  have hself2 : self2.send = self1.send ∧ self2.sacked = self1.sacked ∧
      self2.send_buffer = self1.send_buffer ∧ self2.rtt = self1.rtt ∧
      self2.rtt_config = self1.rtt_config ∧ self2.state = self1.state ∧
      ColdMaskSound self2 ∧ CongestionWf self2.congestion self2.cc.cubic ∧
      self2.ecn.timer_hold = true := by
    by_cases hb : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true
    · simp only [hb, ↓reduceIte] at h2
      obtain ⟨-, ho2, -⟩ := TcpLayerTopCloseArriveAckSpec.handle_ece_hold h2
      obtain ⟨_, _, _, _, _, hrun, hwf', -, hsnd, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsnd e1cms, hwf', ho2 (by rw [e1ecn]; exact hhold)⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, e1cms, hwf1, by rw [e1ecn]; exact hhold⟩
  obtain ⟨f1, f2, f3, f5, f6, f7, f8, f9, fhold⟩ := hself2
  obtain ⟨self3, h3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = c.incarnation.send.una from
        (congrArg conn.Sending.una f1).trans e1una,
      show self2.incarnation.send.max = c.incarnation.send.max from
        (congrArg conn.Sending.max f1).trans e1max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte] at h3
  have hu2 : self2.incarnation.send.una.val = c.send.una.val :=
    congrArg UScalar.val ((congrArg conn.Sending.una f1).trans e1una)
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨d1, -, -⟩ := TcpLayerTopDataGeneralGoAdvEcn.advance_una_inner_hold lwB lwE h3 f8
    (by rw [f3, e1buf]; exact hsend_buf) (by rw [f2, f1]; exact e1runs)
    (by rw [f1, e1iss]; exact hiss_lo) (by rw [f1, e1iss]; omega)
    (by rw [f1, e1iss, e1una]; exact Nat.le_of_lt hiu) (by rw [f1, e1una]; exact hadv)
    (by rw [f1, e1max]; exact hle) (by rw [f1, e1max]; omega) f9
    (by rw [f6, e1cfg]; exact hvalid) (by rw [f5, e1rtt]; exact hbound)
    (by omega)
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have hst3 : self3.state = c.state := advanceFrame.2.1.trans (f7.trans e1st)
  obtain ⟨entered, entryRun, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e9 : entered.ecn.timer_hold = self3.ecn.timer_hold ∧ entered.state = self3.state := by
    split at entryRun
    · split at entryRun
      · split at entryRun
        · exact ⟨TcpLayerTopDataGeneralGoAdvEcn.enter_sack_recovery_hold entryRun,
            (TcpLayerTopDataGeneralGoAdvEcn.enter_sack_recovery_tk entryRun).2⟩
        · rw [← TcpLayerArrive.ok_inj entryRun]
          exact ⟨rfl, rfl⟩
      · rw [← TcpLayerArrive.ok_inj entryRun]
        exact ⟨rfl, rfl⟩
    · rw [← TcpLayerArrive.ok_inj entryRun]
      exact ⟨rfl, rfl⟩
  have hrest : TcpLayerTopDataGeneralGoAdvEcn.TailKeep entered c2 := by
    have enteredState : entered.state = c.state := e9.2.trans hst3
    obtain ⟨self4, h4, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
    have s4 : self4.state = c.state := by
      split at h4
      · obtain ⟨_, _, h4⟩ := TcpLayerArrive.bind_ok_inv h4
        exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1.trans enteredState
      · rw [← TcpLayerArrive.ok_inj h4]; exact enteredState
    have e4 : TcpLayerTopDataGeneralGoAdvEcn.TailKeep entered self4 := by
      split at h4
      · obtain ⟨_, _, h4⟩ := TcpLayerArrive.bind_ok_inv h4
        have k := TcpLayerTopDataGeneralGoAdvEcn.take_window_tk h4
        exact ⟨k.1, k.2.1, k.2.2⟩
      · rw [← TcpLayerArrive.ok_inj h4]
        exact TcpLayerTopDataGeneralGoAdvEcn.TailKeep.refl _
    obtain ⟨self5, h5, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
    have e5 : TcpLayerTopDataGeneralGoAdvEcn.TailKeep self4 self5 := by
      split at h5
      · exact TcpLayerTopDataGeneralGoAdvEcn.zwp_acked_tk h5
      · rw [← TcpLayerArrive.ok_inj h5]
        exact TcpLayerTopDataGeneralGoAdvEcn.TailKeep.refl _
    obtain ⟨_, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
    have e6 : TcpLayerTopDataGeneralGoAdvEcn.TailKeep self5 self6 ∧ self6.state = self5.state := by
      split at h6
      · obtain ⟨_, _, hrun, -⟩ :=
          TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← TcpLayerArrive.ok_inj h6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · rw [← TcpLayerArrive.ok_inj h6]
        exact ⟨TcpLayerTopDataGeneralGoAdvEcn.TailKeep.refl _, rfl⟩
    have s5 : self5.state = c.state := by
      split at h5
      · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1.trans s4
      · rw [← TcpLayerArrive.ok_inj h5]; exact s4
    exact ((e4.trans e5).trans e6.1).trans
      (TcpLayerTopDataGeneralGoAdvEcn.after_ack_tailKeep hgo
        (by rw [e6.2, s5]; exact hest.ne_closing) (by rw [e6.2, s5]; exact hest.ne_lastAck))
  have hk1 : c2.ecn.timer_hold = self3.ecn.timer_hold := by rw [hrest.1]; exact e9.1
  rw [hk1, d1]
  exact fhold

/-- **`w_rto_hold` for `goStep_adv`**, proved unconditionally (no clock-margin needed)
from `arrive_ack_with_full_held_deadline`, `est_arrive_ack_with_hold_kept`, and
`go_slice_rto_range`. -/
theorem est_adv_rto_hold {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val)
    (hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val) :
    ack = c.send.max → c.ecn.timer_hold = true →
      c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val := by
  intro full hold _ _
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hold2 : c2.ecn.timer_hold = true :=
    est_arrive_ack_with_hold_kept (bufLaw laws) (runsLaw laws) env.cold env.send_buf env.sacked
      env.iss_lo env.max_lim env.cong env.rtt_valid env.rtt_bounded env.flight_le hest hiu hgo
      hlift hadv hrange.2 hold
  have hdl := (TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv (bufLaw laws) (runsLaw laws) env
    hgo ⟨hest.1, hest.kept⟩ hlift hrange (fun _ => hiu)).2.1 hadv full (Or.inr hold2)
  obtain ⟨_, _, _, hstep', hlift', -, hin, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have a_now : c2.now = c.now :=
    TcpLayerTopCloseArriveAckSyncSpec.AckInRange.now_eq _ _ _ _ (hin hrange)
  obtain ⟨-, t_rtt, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hm hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin
      hgeometry hfin hverd hbytes
  have rtoRange := TcpLayerTopDataGeneralGoHost.go_slice_rto_range (bufLaw laws) (runsLaw laws)
    env hm hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin
    hgeometry hfin hverd hbytes hiu (hNB.rtt_min_floor at_ c hslot).2 o_rlo o_rhi
  have lo : 1000 ≤ c2.rtt.rto.val := by rw [← t_rtt]; exact rtoRange.1
  refine ⟨c.now.val, Nat.le_refl _, ?_⟩
  rw [a_now, core.num.U64.saturating_add_val_eq,
    TcpLayerTopDataGeneralGo.connRtoU64_val_far] at hdl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  rw [hmax] at hdl
  rw [hfar] at hdl ⊢
  omega

/-- Receive-tail keep-alive and zero-window probe readback on an `Established` pre-FIN
`.accept` `.Go` slice (`heard` + `note_timestamp` + ECN + `arrive_text` + `owes`):
extracts `probes_unanswered`, `probe_answered`, `last_heard`, `keep_alive_from`, `idle`,
`send`, and `state` unconditionally via `IdleView`. -/
theorem est_tail_alive_fields {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.state = c2.state ∧ c'.idle = c2.idle ∧ c'.send = c2.send ∧
      c'.probe_answered = c2.probe_answered ∧
      (c2.idle = .Off → c'.probes_unanswered = c2.probes_unanswered) ∧
      (c2.idle = .On →
        c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c2.now ∧ c'.keep_alive_from = c2.now) := by
  open TcpLayerTopDataGeneralGo in
  open TcpLayerTopDataGeneralOpenBranch in
  open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec in
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hm', hpass, hAcc⟩ := go_checks_any lwB lwE env hseg hrst hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = rxInWin c arv.segment := hAcc L W isAcc hL hW hacc
  obtain ⟨hkeep, -, -, -, -, -, h52⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  have h2recv : c2.recv = c.recv :=
    TcpLayerTopCloseArriveAckSyncSpec.AckInRange.recv_eq _ _ _ _ (hin2 hrange)
  obtain ⟨c3', hc3', hc3eq, -, -, -, -, -⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3base : c3.idle = c2.idle ∧ c3.send = c2.send ∧ c3.probe_answered = c2.probe_answered := by
    rw [hc3eq]; exact ⟨rfl, rfl, rfl⟩
  have v34 : IdleView c3 c4 := by
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hnext : c3.recv.next.val < seq.LIMIT.val := by
        rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim
      obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg hnext
      rw [hc4n] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none =>
        intro hform; rw [hform]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some q0 =>
        rcases q0 with ⟨_, _⟩
        rintro ⟨_, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have v45 : IdleView c4 c5 := by
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨-, h54e⟩
    · obtain ⟨_, hm5, _, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [h54e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  obtain ⟨shape, -, -, -, -, -, -, rt, -, -, idle6, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      ((TcpLayerTopDataGeneralGo.go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
      hwf hruns hroom hle hedge hrfin hsyn0
      (TcpLayerTopDataGeneralGo.fin0_any hseg hfin (TcpLayerTopDataGeneralGo.go_tail_recv htail htailZ))
      hbytes hgeometry hc6
  have h6st : c6.state = c2.state := by rw [shape]; exact h52
  have v56 : IdleView c5 c6 := by
    rw [shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, idle6, rt, rfl, rfl, rfl, rfl⟩
  obtain ⟨ao, ow, rfl⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } := by
    have hcl6 : c6.state ≠ .Closed := by rcases (h5st.trans_eq (h6st.trans h52.symm)).takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
    cases hin : rxInWin c arv.segment
    · exact ⟨true, true, ((htailZ (hA.trans hin)).2.1 hcl6)⟩
    · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl6
      exact ⟨c6.ack_owed, c6.owes || tailOwes c6 u, hc'⟩
  have v : IdleView c3 { c6 with incarnation.ack_owed := ao, owes := ow } :=
    ((v34.trans v45).trans v56).trans
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
  refine ⟨h6st, v.idle.trans h3base.1, v.send.trans h3base.2.1,
    v.probe_answered.trans h3base.2.2, fun hoff => ?_, fun hon => ?_⟩
  · have hc32 : c3 = { c2 with incarnation.last_keep_alive := seq.FAR } := by
      have h := hc3
      unfold alive.Conn.heard at h
      rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
      simp only [hoff, Bool.false_eq_true, ↓reduceIte] at h
      rw [TcpLayerAliveHeardOff.off_branch] at h
      exact (TcpLayerArrive.ok_inj h).symm
    rw [v.probes_unanswered, hc32]
  · let heardRow : conn.Conn B E :=
      { c2 with incarnation := {
          c2.incarnation with
          keep_alive_owed := .No
          probes_unanswered := 0#u8
          last_heard := c2.now
          keep_alive_from := c2.now, last_keep_alive := seq.FAR } }
    have hheard : alive.Conn.heard iR iM eR eM c2 c2.now =
        alive.Conn.arm_idle iR iM eR eM heardRow := by
      unfold alive.Conn.heard
      rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok]
      simp only [hon, ↓reduceIte, heardRow]
    have h := hc3
    rw [hheard] at h
    obtain ⟨_, _, harm, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM heardRow
    rw [harm] at h
    obtain rfl := (TcpLayerArrive.ok_inj h).symm
    exact ⟨v.probes_unanswered, v.last_heard, v.keep_alive_from⟩

end EstablishedDischarges

#print axioms tcpTopInvPlus_clock_step
#print axioms est_adv_karn_covered
#print axioms est_adv_rto_hold
#print axioms est_tail_alive_fields
end TcpLayerTopDataArriveQuietInputs
