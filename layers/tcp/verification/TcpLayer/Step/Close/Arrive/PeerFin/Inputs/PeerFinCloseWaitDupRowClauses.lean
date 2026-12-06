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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataGeneralGoSameAckCong
  (ColdKeep quietReaction same_ack_quiet_cong same_ack_round_cold same_ack_cong_sync_quiet)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed DecodedArrival)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_sync_state open_data_open_with_state open_data_ack_go_fields
  open_data_ack_always_go take_general_open_ticked take_general_open_ticked_closed arrivalClock_val
  fin_bit_u8_of_nat flags_fin_of_u8 peer_fin_returns peer_fin_acks_new)
open TcpLayerTopCloseArrivePeerFinGoRow (peerFin_go_row_fields)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder bare_fin_in_order)
open TcpLayerTopCloseArriveFinTake (finTail_fin)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus
  (RowRecords RecordsInv TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinInputs

section Universal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `dupAcks` across an incoming `<FIN>` resets to `0` on advancing ACK and stays
unchanged otherwise. -/
theorem peerFin_dupAcks_update {M' : Type} (a : Agreed) (tr : List (Entry M'))
    (x : Rx) (m : RecvMore) (hfin : x.seg.header.flags.fin = true) :
    dupAcks a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then 0 else dupAcks a tr :=
  TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_received_fin a tr x m hfin

end Universal

section ConcreteFin

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Helper: when `rxVerd c seg = .accept`, `arrive.acceptable` returns `true`. -/
private theorem isAcc_true_of_accept {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {seg : Segment} {L W : U64} {isAcc : Bool}
    (env : OpenEnv lwB lwE c a p rs) (hseg : SegRel sg seg) (hverd : rxVerd c seg = .accept)
    (hL : arrive.segment_length sg = ok L)
    (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
    (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc) :
    isAcc = true := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hin : rxInWin c seg = true := rxInWin_of_accept hverd
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
    hWv hacc]
  exact hin

variable {M Bf Rn Rw Ow : Type}

/-- Discharged structural, row, and `DueInv` readiness clauses of `ProcRowOk` for a
`CloseWait` duplicate `<FIN>` (`c.state = .CloseWait`, `c.recv.fin = true`, `rxVerd = .accept`). -/
theorem peerFin_closeWait_dup_row_clauses
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (_hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c')) :
    c'.state = .CloseWait ∧ c'.ack_owed = true ∧ c'.owes = true ∧
    (c'.state ≠ .Closed → c'.reset = conn.Reset.None) ∧
    (c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None) ∧
    (c'.state = .Established → c'.send.fin = .None) ∧
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val ∧
    c'.retrans.r2_syn_ms = 180000#u64 ∧
    (HasFourTuple c'.state →
      ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
      (c'.send.una = c'.send.iss →
        c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨ c'.state = .Closing)) ∧
    (HasFourTuple c'.state →
      let net := match c'.ends.network with
        | .V4 l0 r0 => TcpProtoSpec.Network.ipv4 l0.bv r0.bv
        | .V6 l0 r0 => TcpProtoSpec.Network.ipv6 l0.bv r0.bv
      c'.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
          (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296) ∧
    (HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0)) ∧
    ((c'.state = .Closed → c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧ c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.early.len = 0#usize)) ∧
    (1000 ≤ c'.rtt_config.minimum.val ∧
      c'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    (c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
    (c'.reopen.from_tw = false) ∧
    (TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] → RowReadyOrDeferred c') ∧
    (c'.state = .SynSent → c'.send.next = c'.send.iss → RowReadyOrDeferred c') ∧
    (∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
      0 < c'.send_buffer.len.val →
      (c'.send.una = c'.send.next →
        RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
          seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) ∧
      (c'.send.una.val < c'.send.next.val →
        RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)) ∧
    (c'.send.fin = conn.Fin.Queued →
      RowReadyOrDeferred c' ∨ c'.send.una.val < c'.send.max.val ∨
      TcpLayerTopInv.QueuedOutputTimer c' s'.clock) ∧
    (c'.send.fin = conn.Fin.Queued → c'.send.una = c'.send.max → c'.send_buffer.len = 0#usize →
      RowReadyOrDeferred c') ∧
    (HasFourTuple c'.state → c'.state ≠ .SynSent → 0 < c'.send_buffer.len.val →
      c'.send.una = c'.send.max →
      RowReadyOrDeferred c' ∨ TcpLayerTopInv.QueuedOutputTimer c' s'.clock) ∧
    (c'.reset ≠ conn.Reset.None → c'.owes = true) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hncl : c.state ≠ .Closed := (open_data_state_ne hopen).1
  obtain ⟨hcw', -, hrep', hbuf', -, htk, -, hends', -, -, -, -, -, -, -, -, -, hacc_owes⟩ :=
    peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0 env offers hcw hrfin hseg hrst hsyn
      hack hfin hm hpass hgo hrun none
  obtain ⟨hack', howes'⟩ := hacc_owes
  have hready : RowReadyOrDeferred c' := Or.inl howes'
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  have inRangeFacts := hin2 hrange
  have hcfg2 := inRangeFacts.rtt_config_kept
  have hiss2 := inRangeFacts.iss_kept
  have huna2 := inRangeFacts.una_after
  have hagr2 := inRangeFacts.agreed_kept
  have hreset2 := inRangeFacts.reset_kept
  have hr2s2 := inRangeFacts.r2_syn_ms_kept
  have htso2 := inRangeFacts.ts_bytes_offset_kept
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  have hfin_not_sent : ∀ at', c.send.fin ≠ .Sent at' := by
    intro at' hsent
    have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
    obtain ⟨-, -, -, -, -, hpf, -⟩ := hmatch0.rcv_sync hft hnss
    have hpf' : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    have hof' : (ourFinSeq inc.proto).isSome = true := by
      rw [(hmatch0.fin_sent_iff hft).1 at' hsent]; rfl
    have hss := hmatch0.state_sync hft
    rw [hcw] at hss
    cases ha : activeClose inc.agreed inc.proto with
    | false =>
      have hla : lastAck inc.agreed inc.proto = true := by
        unfold lastAck; simp [ha, hof', hpf']
      rw [hla] at hss; cases hss.2.2.1
    | true =>
      have hcl : closing inc.agreed inc.proto = true := by
        unfold closing; simp [ha, hpf', hss.2.2.2]
      rw [hcl] at hss; cases hss.2.1
  have hc2r : c2 = r := by
    have hfa : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = false := by
      cases hsf : c.send.fin with
      | None => rfl
      | Queued => rfl
      | Sent at' => exact absurd hsf (hfin_not_sent at')
    exact (r_after.1 hfa).2
  have hfrom_tw : c'.reopen.from_tw = false := by
    rw [htk.reopen, hc2r]
    by_cases hadv : c.send.una.val < ack.val
    · exact (r_adv hadv).2.2.1
    · rw [(r_same hadv).2.1]
      cases hf : c.reopen.from_tw with
      | false => rfl
      | true =>
        obtain ⟨inc0, hlast0, hm0, -⟩ := ((hRows.slot_wf at_ c hslot).connected hft).matched
        have hsr := (hRows.reopen_saved_sync at_ c inc0 ⟨hslot, hncl, hlast0, hm0⟩ hf).1
        rw [hcw] at hsr; cases hsr
  have hne_iss : c.send.una ≠ c.send.iss :=
    peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hcw]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  refine ⟨hcw', hack', howes',
    fun _ => by rw [htk.reset, hreset2]; exact hRows.live_no_reset at_ c hslot hncl,
    fun _ => by rw [hrep']; exact hRows.live_no_close_report at_ c hslot hncl,
    (fun h => by rw [hcw'] at h; cases h),
    by rw [hbuf']; exact hRows.rx_shift_eq at_ c hslot,
    by rw [htk.retrans, hr2s2]; exact hRows.retrans_limits_wf at_ c hslot,
    fun _ => ⟨(fun h => by rw [hcw'] at h; rcases h with h | h <;> cases h), fun h => by
      exfalso
      have hval := congrArg UScalar.val h
      rw [htk.send, huna2, hiss2] at hval
      split at hval <;> omega⟩,
    fun _ => by
      have old := hRows.ts_offset_sync at_ c hslot hft
      have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by rw [htk.send_cold]; exact htso2
      simp only [ets, hends']
      exact old,
    fun _ => by
      have old := hRows.receive_shift_sync at_ c hslot hft
      rw [htk.agreed, hagr2, hcw']
      rw [hcw] at old
      cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old),
    ⟨(fun h => by rw [hcw'] at h; cases h), (fun h => by rw [hcw'] at h; cases h),
      (fun h => by rw [hcw'] at h; cases h)⟩,
    by rw [htk.rtt_config, hcfg2]; exact hNB.rtt_min_floor at_ c hslot,
    (fun h => by rw [hcw'] at h; cases h),
    hfrom_tw,
    fun _ => hready,
    (fun h => by rw [hcw'] at h; cases h),
    fun _ _ _ => ⟨fun _ => Or.inl hready, fun _ => Or.inl hready⟩,
    fun _ => Or.inl hready,
    fun _ _ _ => hready,
    fun _ _ _ _ => Or.inl hready,
    fun _ => howes'⟩

end ConcreteFin

#print axioms peerFin_dupAcks_update
#print axioms peerFin_closeWait_dup_row_clauses
end TcpLayerTopCloseArrivePeerFinInputs
