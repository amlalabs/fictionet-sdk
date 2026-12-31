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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.PeerFin.AckDataKept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RecvFields
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopCloseArrivePeerFinResidual: CLOSE-WAIT duplicate FIN: owed sync, Timestamps and probes, ProcRowOk -/

/-- **Unconditional `owed_sync`** on any `CloseWait` duplicate `<FIN>`, accepted or let through by
the zero-window allowance (which owes one more reply, the ACK of RCV.NXT, RFC 9293 section 3.8.6.1):
`c'.ack_owed = true`, `c'.recv.next = c.recv.next`, and `c.send.iss < c.send.una ≤ c.send.next`
rules out `.synAck`; an owed `.ackData` keeps its send facts through the ACK check and the tail
(`peerFin_ackData_kept`). -/
theorem peerFin_closeWait_dup_owed_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hiu : c.send.iss.val < c.send.una.val)
    (hun : c.send.una.val ≤ c.send.next.val)
    (hact : x.d.action = .process)
    (hverd : x.d.verdict = .accept ∨ x.d.verdict = .outsideWindow)
    (hrn : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwin : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hack_owed' : c'.ack_owed = true) (hnext' : c'.recv.next = c.recv.next)
    (hedge' : c'.recv.edge = c.recv.edge) :
    Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  intro _ r hr
  have hws := cwndOnly_proj hes
  change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
  rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws] at hr
  -- An owed reply of the old log, or (zero-window allowance) the ACK of RCV.NXT it adds.
  have hr0 : r ∈ owedReplies inc.agreed inc.proto ∨ r = .ack (UInt32.ofNat c.recv.next.val) := by
    rcases hverd with hv | hv
    · obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x hact hv env.phase hmatch0.not_ended
      rw [howed] at hr
      exact Or.inl hr
    · obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact hv env.phase hmatch0.not_ended
      rw [howed, List.mem_append] at hr
      refine hr.imp_right fun added => ?_
      cases held : x.replyWithheld
      · rw [held] at added
        exact (List.mem_singleton.mp added).trans (by rw [hrn])
      · rw [held] at added
        cases added
  rcases hr0 with hr | rfl
  · rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, hle, hle2⟩ | ⟨rfl, _, hsendA⟩ | ⟨rfl, hsyn⟩
    · exact Or.inl ⟨n, rfl, hack_owed', by rw [hnext']; exact hle, by rw [hnext', hedge']; exact hle2⟩
    · exact Or.inr (Or.inl ⟨rfl, hack_owed',
      TcpLayerTopCloseArrivePeerFinAckDataKept.peerFin_ackData_kept (bufLaw laws) (runsLaw laws)
        env hgo htk hsendA⟩)
    · exfalso; have := congrArg UScalar.val hsyn; omega
  · exact Or.inl ⟨_, rfl, hack_owed', by rw [hnext']; simp [le32],
      by rw [hnext', hedge']; exact TcpLayerTopInv.owedWindow_self _ _ hrwin⟩

/-- Helper: on any `CloseWait` duplicate `<FIN>` (`c.recv.fin = true`, accepted or let through by
the zero-window allowance),
discharges BOTH `Fld.ts_sync` AND `c.idle = .Off → c'.probes_unanswered = c.probes_unanswered`. -/
theorem peerFin_closeWait_dup_ts_and_probes {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htk : FinTailKeep c2 c')
    (hnow' : c'.now = c.now) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val)
    (hnss' : c'.state ≠ .SynSent)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerHas.has_eq] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hfl]; exact hfin)
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', st', c2', hst', -, hout', hin2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
  have inRangeFacts := hin2' (TcpEffect.AckInside.of_out hout' (by intro h; cases h))
  have hidle2 := inRangeFacts.idle_kept
  have hpr2 := inRangeFacts.probes_unanswered_kept
  have hkeep_text : ∀ c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state → c5.recv = c.recv →
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 →
      c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at ∧
      c6.probes_unanswered = c5.probes_unanswered ∧ c6.state = c5.state := by
    intro c5 c6 hs5 hr5 htxt
    have h1 := arrive_text_closeWait_fin
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
      (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
      c5 sg bytes (hs5.trans hcw2) (by rw [hr5]; exact hrfin) hfin_u8 (by rw [hr5]; exact env.next_lim)
    rw [h1] at htxt
    have hc6eq := (TcpLayerArrive.ok_inj htxt).symm
    rw [hc6eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  constructor
  · rcases hverd with hverd | hverd
    · refine peerFin_ts_sync hRows hslot hopen hmatch0 env hseg hrst hsyn hack hverd hpass hgo
        hrun htk hnow' hedge' hnext_ge hnss' ?_ ceHon q samp hes
      intro _ c4b c5b c6b hs5 hr5 hc6b h54a h54b h54c hc'eqb
      have hk := hkeep_text c5b c6b hs5 hr5 hc6b
      rw [hc'eqb]
      exact ⟨hk.1.trans h54a, hk.2.1.trans h54b, hk.2.2.1.trans h54c⟩
    · -- The zero-window allowance: processed, not taken (RFC 7323 section 4.3 records nothing).
      refine peerFin_ts_sync_outside hopen hmatch0 env hseg hrst hsyn hack hverd hpass hgo
        hrun htk hnow' hedge' hnext_ge ?_ ceHon q samp hes
      intro c5b c6b hs5 hr5 hc6b
      have hk := hkeep_text c5b c6b hs5 hr5 hc6b
      exact ⟨hk.1, hk.2.1, hk.2.2.1, by rw [hk.2.2.2.2, hs5, hcw2]; intro h; cases h⟩
  · intro hoff0
    obtain ⟨_, _, isAcc, c3a, c4a, c5a, c6a, -, -, -, hc3a, hc4aa, hc4ba, hc5aa, hc5ba, hc6a, htaila⟩ :=
      aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hpass hsyn' hack' hgo
    obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim)
      hc3a hc4aa hc4ba hc5aa hc5ba
    have hk6 := hkeep_text c5a c6a (by rw [hc5shape]) (by rw [hc5shape]; exact hrecv2) hc6a
    obtain ⟨_, hc'eq, -⟩ := htaila (by rw [hk6.2.2.2.2, hc5shape, hcw2]; intro h; cases h)
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3a] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4a.probes_unanswered = c3a.probes_unanswered := by
      by_cases hAS : isAcc = true ∧ c3a.agreed.stamps = .On
      · obtain ⟨hA, hs⟩ := hAS
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3a sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4aa hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
      · rw [hc4ba (fun hA => by cases hs : c3a.agreed.stamps; rfl; exact absurd ⟨hA, hs⟩ hAS)]
    have h5pr : c5a.probes_unanswered = c4a.probes_unanswered := by
      by_cases hce : isAcc = true ∧ ce = true ∧ c4a.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4a with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4a sg with ece_owed := true } }
        rw [hc5aa hce.1 hce.2.1 hce.2.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : isAcc = true → ce = true → c4a.agreed.ecn = .Off := fun hA hc => by
          cases he : c4a.agreed.ecn; rfl; exact absurd ⟨hA, hc, he⟩ hce
        rw [hc5ba hoff]
    have hc'pr : c'.probes_unanswered = c6a.probes_unanswered := by rw [hc'eq]
    rw [hc'pr, hk6.2.2.2.1, h5pr, h4pr,
      (alive_heard_probes_unanswered (mem := mem) hc3a).2 (hidle2.trans hoff0), hpr2]

end PerSlice

#print axioms peerFin_closeWait_dup_owed_sync

end TcpLayerTopCloseArrivePeerFinResidual
