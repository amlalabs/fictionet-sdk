import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail.Fields
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Entry
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Queue
import TcpLayer.Lemmas.Data.General.Go.Adv.SackStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Data.General.Go.React.Cong.RecordBounds
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry.Step
/-! # TcpLayerTopCloseArrivePeerFinResidual: Fld.cong_sync and ReactionStep on a bare ESTABLISHED FIN -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section PerSlice
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem peerFin_u32_val_lt (x : U32) : x.val < 4294967296 := by
  have := x.hBounds; scalar_tac

/-- **Whether a non-advancing peer `<FIN>` takes the pinned SACK entry** (`advEntered`). On
`SEG.ACK ≤ SND.UNA` the ACK check enters SACK recovery only at SEG.ACK = SND.UNA from outside
fast recovery (`same_ack_congestion`'s entry disjunct, `SackEntryCong`); a `<FIN>` is no
duplicate the duplicate stage counts, so that stage keeps the recovery state. A row already in
fast recovery has SND.UNA at most `recover` (`FastUnaLe`: a full ACK ends fast recovery, RFC 6582
section 3.2 step 3), so the ACK cannot pass `recover`. Hence `advEntered` holds exactly when the
ACK check changed the recovery state, and then SEG.ACK = SND.UNA. -/
theorem peerFin_nonAdv_entered {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfu : TcpLayerTopRowReads.FastUnaLe c)
    (hfin : ((sg.flags &&& arrive.FIN) != 0#u8) = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hle : ack.val ≤ c.send.una.val) :
    (TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      c2.congestion.recovery ≠ c.congestion.recovery ∧ ack = c.send.una) ∧
    (¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      c2.congestion.recovery = c.congestion.recovery) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = sg.window) := by
    intro h; rw [hfin] at h; exact Bool.noConfusion h.2.1
  obtain ⟨cg, c3, hframe, -, -, hnod, hentry, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      env.state hgo hlift hle
  have hc3 : c3.recovery = c.congestion.recovery :=
    (congrArg congestion.Congestion.recovery (hnod (fun _ _ => hnodup_cond)).1).trans hframe.2.2.1
  rcases hentry with ⟨same, -⟩ | ⟨r3, hua, pre, sec, -⟩
  · have hk : c2.congestion.recovery = c.congestion.recovery := by rw [same]; exact hc3
    refine ⟨fun hE => ?_, fun _ => hk⟩
    have hcF : c.congestion.recovery = .Fast := hk.symm.trans hE.1
    exact absurd ⟨hcF, Nat.le_trans hle (hfu hft hcF)⟩ hE.2
  · obtain ⟨enone, -, -, -, efast, -⟩ := id sec
    have hcN : c.congestion.recovery = .None := by rw [← hc3, ← pre.2.2.2.1]; exact enone
    refine ⟨fun _ => ⟨(by rw [efast, hcN]; intro h; cases h), hua⟩, fun hn => absurd ⟨efast, ?_⟩ hn⟩
    rintro ⟨h, -⟩
    rw [hcN] at h
    cases h

section AdvCongAny

open TcpLayerTopDataGeneralGoAdvCong (headEs headEs_quiet3)

open TcpLayerTopDataGeneralGoAdvCongCc
  (LossKeep adv_open_congestion_cc adv_ece_congestion adv_cong_sync_open_cc
   adv_cong_sync_quiet adv_prev_loss_proc cc_ack_of
   PartialAck FullAck adv_fast_congestion adv_cong_sync_partial adv_cong_sync_full
   adv_prev_loss_partial adv_prev_loss_full
   advEntered entryReaction adv_entry_row adv_cong_sync_entry
   adv_prev_loss_finish adv_prev_loss)

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

open TcpLayerTopDataArriveQuietInputs (est_adv_saved_loss_flight)

/-! ### `Fld.cong_sync` on an advancing peer-`<FIN>` ACK, in every open-data state -/

/-- **A trailing `cwndReduced` keeps `Fld.cong_sync`** (the ECN-Echo cut, RFC 3168 section
6.1.2, which the burst of an advancing ACK appends after its congestion record): the entry is no
congestion record, restart, loss, timeout, send or receive, so the congestion state in force,
the duplicate-ACK count, fast recovery, the loss episode and its rounds, the post-RTO recovery
point, the received segments and the congestion history all read the same before and after it,
and `established` ignores the protocol event it adds. -/
theorem cong_sync_snoc_cwndReduced {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)} {t : Nat}
    (h : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l nm row (procInc inc es)) :
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' row
      (procInc inc (es ++ [Entry.wire (.cwndReduced t)])) := by
  dsimp only [Fld.holds] at h ⊢
  set tr := entries inc.log ++ es with htr
  have hlog : entries (procInc inc (es ++ [Entry.wire (.cwndReduced t)])).log =
      tr ++ [Entry.wire (.cwndReduced t)] := by
    rw [procInc_entries, htr, List.append_assoc]
  have hlog0 : entries (procInc inc es).log = tr := procInc_entries _ _
  have hproto : (procInc inc (es ++ [Entry.wire (.cwndReduced t)])).proto =
      (procInc inc es).proto ++ [.cwndReduced t] := by
    show proj (entries _) = proj (entries _) ++ _
    rw [hlog, hlog0, TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_cwndReduced]
  have hag : (procInc inc (es ++ [Entry.wire (.cwndReduced t)])).agreed = inc.agreed := rfl
  have hag0 : (procInc inc es).agreed = inc.agreed := rfl
  intro hft hest
  have hest0 : established inc.agreed (procInc inc es).proto = true := by
    rw [hproto, hag, TcpLayerTopCloseArriveClosingGoTiming.established_snoc_other _ _ _
      (fun _ h => by cases h) (fun _ h => by cases h)] at hest
    exact hest
  have old := h hft (by rw [hag0]; exact hest0)
  rw [hlog0, hag0] at old
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩ := old
  have hnosend : ∀ e ∈ ([Entry.wire (.cwndReduced t)] : List (Entry Msg)), ∀ s n, e ≠ .sent s n := by
    intro e he s n hs
    rw [List.mem_singleton] at he
    subst he
    cases hs
  have hcN : congestionNow (tr ++ [Entry.wire (.cwndReduced t)]) = congestionNow tr :=
    TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
  have hdup : dupAcks inc.agreed (tr ++ [Entry.wire (.cwndReduced t)]) = dupAcks inc.agreed tr :=
    TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_reaction _ _ _ (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))
  have hinR : inRecovery inc.agreed (tr ++ [Entry.wire (.cwndReduced t)]) = inRecovery inc.agreed tr :=
    TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction _ _ _ (Or.inr (Or.inr ⟨t, rfl⟩))
  have hlE : lossEpisode inc.agreed (tr ++ [Entry.wire (.cwndReduced t)]) = lossEpisode inc.agreed tr :=
    TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_reaction _ _ _ (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))
  have hrto : rtoRecoveryPoint inc.agreed (tr ++ [Entry.wire (.cwndReduced t)]) =
      rtoRecoveryPoint inc.agreed tr :=
    TcpLayerTopDataGeneralGoSameAckCong.rtoRecoveryPoint_snoc_congCwnd _ _ _ (Or.inr (Or.inl ⟨t, rfl⟩))
  have hrxs : rxs ((procInc inc es).proto ++ [.cwndReduced t]) = rxs (procInc inc es).proto := by
    rw [TcpLayerTopDataRfcRx.rxs_append]; simp [rxs, Event.rx?]
  rw [hlog, hag, hproto, hcN, hdup, hinR, hlE, hrto, hrxs]
  refine ⟨o1, o2, o3, o4, o5, o6, o7, fun ep hep => ?_, o9, o10, o11, ?_⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := o8 ep hep
    exact ⟨e1, e2, e3, e4, e5, fun hpos => ⟨(e6 hpos).1, (e6 hpos).2.append hnosend⟩,
      e7.append hnosend (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩
  · obtain ⟨prev, avoid, rep⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [hlog, hag, hlE]
      rw [hlog0, hag0] at prev
      exact prev
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hlog, hag]
      rw [hlog0, hag0] at avoid
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      have hi' : i < tr.length := by
        by_contra hn
        rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
        exact hnosend _ (List.mem_of_getElem? hget) s n rfl
      rw [List.getElem?_append_left hi'] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      have hlen : (tr ++ [Entry.wire (.cwndReduced t)]).length = tr.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      rw [hlen]
      refine TcpLayerTopDataGeneralGoSameAckCong.avoid_step hy2 (Or.inl rfl) ?_ ?_
        (avoid i s n hi' hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay))
      · refine TcpLayerTopDataGeneralGoSameAckCong.sum_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_)
        · rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
        · obtain rfl : k = tr.length := by omega
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          cases congestionNow _ <;> rfl
      · unfold maxSmssInRange
        rw [hlen]
        exact TcpLayerTopDataGeneralGoSameAckCong.foldl_max_range_add _ _ _ _ _ _
          (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · refine rowRepairHistory_append (inc := procInc inc es) [Entry.wire (.cwndReduced t)] rep
        (by rw [hlog, hlog0]) rfl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _)
        (Nat.le_refl _) id (fun j x m hj => ?_) (fun j t' cv pc hj => ?_)
      · rcases j with _ | j <;> simp at hj
      · rcases j with _ | j <;> simp at hj

/-- **Full advancing-ACK `Fld.cong_sync` on a bare peer `<FIN>` in any open-data state**
(ESTABLISHED, CLOSE-WAIT, FIN-WAIT-1, FIN-WAIT-2 past our SYN, `c.send.una.val < ack.val`), for
any receive tail that keeps the ACK check's send and congestion state (`FinTailKeep c2 c'`):
across ALL four advancing-ACK congestion paths — ordinary outside recovery without ECE
(`adv_open_congestion_cc` + `adv_cong_sync_open_cc`), outside recovery with ECN+ECE
(`adv_ece_congestion` + `adv_cong_sync_quiet`), partial/full ACK in fast recovery
(`adv_fast_congestion` + `adv_cong_sync_partial` / `adv_cong_sync_full`), and SACK recovery
entry `advEntered` (`adv_entry_row` + `adv_cong_sync_entry` with `entryReaction`, the episode's
segment budget from `adv_entry_budget` over the record's `FlightCover`); `hsaved` from
`est_adv_saved_loss_flight`, SND.UNA after the arrival from `go_snd_sync_open`. -/
theorem peerFin_est_bare_adv_cong_sync_any
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {t : Nat} {optRtt : Option Nat} {reduced : Bool} {ceHon : Bool}
    {samp : Option UInt32} {q : List UInt32} {optUrg : Option Nat}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htkS : c'.send = c2.send) (htkC : c'.congestion = c2.congestion)
    (htkCold : c'.send_cold = c2.send_cold) (htkA : c'.agreed = c2.agreed) (htkE : c'.ends = c2.ends)
    (htkW : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (htkL : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hft' : HasFourTuple c'.state) :
    let x := openRx c c.now.val bts arv .process ceHon q samp
    (¬ advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])))) ∧
    (advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (burstEs t optRtt optUrg (exitCong c2) false ++
          entryReaction c' t reduced)))) := by
  intro x
  have hft : HasFourTuple c.state := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> trivial)
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hnsr : c.state ≠ .SynReceived := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h')
  have hntw : c.state ≠ .TimeWait := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h')
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (outside (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside hrange
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [htkS, una2']
  have hmx : c'.send.max = c.send.max := by rw [htkS, max2]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [htkS, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hopen
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hsnd1 := go_snd_sync_open (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hft
    hntw (Or.inl hiu) hshift hseg hsyn hack rfl rfl hgo htkS hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hua] at h1
    exact h1
  have huna'' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by rw [hua]; exact huna'
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hwin : c'.has_rx_ack_window = true := by rw [htkW, has2]
  have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
    rw [htkL, last2]
    change sg.window.val = arv.segment.header.window.toNat
    rw [hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  have hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 :=
    est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  have hfl_lt : c.send.max.val - c.send.una.val < 2147483648 := by have := env.flight_le; omega
  have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  constructor
  · intro hno_ent
    by_cases hF : c.congestion.recovery = .Fast
    · have hquiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
        intro hF2
        by_contra hgt
        exact hno_ent ⟨hF2, fun h => by omega⟩
      have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
        have := env.max_lim; have := hsaved hF
        have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
        omega
      obtain ⟨part, full, round⟩ := adv_fast_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        hnsr hntw hiu hgo hlift hadv
        hrange.2 hF env.cold hsum hquiet
      by_cases hp : ack.val ≤ c.congestion.recover.val
      · have pa := PartialAck.view_right (part hp) htkC htkCold
        have k := pa.2.2.2.2.2.2.1
        refine adv_cong_sync_partial hmatch0 hft hestL rfl hack hnew hF pa
          (by rw [htkCold]; exact round hp) (by rw [hua]; exact hadv)
          (by rw [hua]; exact hp) huna'' hmx (by rw [htkA, agr2])
          (by rw [htkE, ends2]) ?_ hwin hlastw hfl_lt
        exact adv_prev_loss_partial hmatch0 hft hestL hF hnew (by rw [hua]; exact hadv)
          (by rw [hua]; exact hp) huna'' hfl_lt k.2.2.2.2.1 k.2.2.2.2.2
      · have hgt : c.congestion.recover.val < ack.val := by omega
        have fa : FullAck c c' c'.send.una := by
          rw [hua]; exact FullAck.view_right (full hgt) htkC htkCold
        refine adv_cong_sync_full hmatch0 hft hestL rfl hack hnew hF fa (by rw [hua]; exact hgt)
          huna'' (by rw [hua]; exact hrange.2) hmx (by rw [htkA, agr2])
          (by rw [htkE, ends2]) ?_ hwin hlastw hfl_lt
        exact adv_prev_loss_full hmatch0 hft hestL hF (hsaved hF) hnew env.snd_nxt fa
          (by rw [hua]; exact hgt) (by rw [hua]; exact hrange.2) huna'' env.flight_le
    · have hquiet : c2.congestion.recovery ≠ .Fast := fun hF2 => hno_ent ⟨hF2, fun h => hF h.1⟩
      by_cases hece_on : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
      · obtain ⟨ce_cg, frame, -, round, hc2, hk2⟩ := adv_ece_congestion
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
          hnsr hntw env.next_lim
          env.send_shift hgo hlift hadv hrange.2 hF hece_on.1 (by rw [← hseg.flags]; exact hece_on.2)
          hquiet
        have hk' : LossKeep c c' c'.send.una c.send.max := by
          have k := LossKeep.cold_right hk2 (ColdKeep.of_eq htkCold)
          rwa [show ack = c'.send.una by rw [hua]] at k
        have hcg' : c'.congestion = { ce_cg with duplicate_acks := 0#u64, recovery := .None } :=
          htkC.trans hc2
        have hprevL := adv_prev_loss_proc (l := l) (nm := slotRecordId at_ c) (m := m) (t := t)
          (optRtt := optRtt) (optUrg := optUrg)
          (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
          hmatch0 hft hestL hF hnew env.snd_nxt (by rw [hua]; exact hadv)
          (by rw [hua]; exact hrange.2) (by rw [hua]; exact huna') hfl_lt hk'
        exact adv_cong_sync_quiet hmatch0 hft hestL rfl hack hnew hF
          (by rw [hcg']; exact frame.1) (by rw [hcg']) (by rw [hcg']; exact frame.2.1)
          (by rw [htkC]; exact hquiet) (by rw [hcg']; exact frame.2.2.2.2.2.1)
          (Or.inr (by rw [hcg']; exact frame.2.2.2.2.1)) (by rw [hcg']; exact round)
          (by rw [hua]; exact hadv) (by rw [hua]; exact huna') (by rw [hua]; exact hrange.2)
          hmx (by rw [htkA, agr2]) (by rw [htkE, ends2]) hprevL hwin hlastw hfl_lt
          hntw
      · have hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false := by
          cases he : c.agreed.ecn with
          | Off => exact Or.inl rfl
          | On =>
            cases hf : x.seg.header.flags.ece with
            | false => exact Or.inr rfl
            | true => exact absurd ⟨he, hf⟩ hece_on
        obtain ⟨bytes', cg, hcg, hc2, hk2, -, _⟩ := adv_open_congestion_cc
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong.1
          hnsr hntw env.next_lim
          env.send_shift hgo hlift hadv hrange.2 hF
          (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold hquiet
        have hk' : LossKeep c c' c'.send.una c.send.max := by
          have k := LossKeep.cold_right hk2 (ColdKeep.of_eq htkCold)
          rwa [show ack = c'.send.una by rw [hua]] at k
        exact adv_cong_sync_open_cc hmatch0 hft hestL rfl hack hnew hF env.snd_nxt
          (by rw [htkC, hc2]; exact cc_ack_of hcg) (by rw [htkC]; exact hquiet)
          (by rw [hua]; exact hadv) (by rw [hua]; exact huna') (by rw [hua]; exact hrange.2)
          hmx (by rw [htkA, agr2]) (by rw [htkE, ends2]) hk' hwin hlastw hfl_lt
          hntw
  · intro hent
    have hsum : c.congestion.recovery = .Fast →
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      intro hF
      have := env.max_lim; have := hsaved hF
      have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
      omega
    obtain ⟨r0, r1, r2, -, r4, r5, r6, r7, r8, -, -, -⟩ := adv_entry_row
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      hnsr hntw hiu env.next_lim env.send_shift
      hgo hlift hadv hrange.2 env.cold hsum hent
    obtain ⟨-, -, -, -, -, o6, o7, o8, o9, -, -, o12⟩ := hmatch0.cong_sync hft hestL
    have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
      rw [(hmatch0.snd_sync hft (by have := env.una_le_max; have := env.iss_le_una; omega)).1]; rfl
    -- the receive ends any RTO recovery point: it covers `recover`
    have hrto1 : rtoRecoveryPoint inc.agreed (entries inc.log ++ [Entry.received x m]) = none := by
      have hrp : rtoRecoveryPoint inc.agreed (entries inc.log ++ [Entry.received x m]) =
          (match rtoRecoveryPoint inc.agreed (entries inc.log) with
          | none => none
          | some rp => if (acksNew inc.agreed (proj (entries inc.log)) x &&
              le32 rp (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).una) = true
              then none else rtoRecoveryPoint inc.agreed (entries inc.log)) := by
        unfold rtoRecoveryPoint
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      rw [hrp]
      cases hr : rtoRecoveryPoint inc.agreed (entries inc.log) with
      | none => rfl
      | some rp =>
        have hR := (o9.2 rp hr).1
        have hun := o9.1 (by rw [hr]; simp)
        have hle32 : le32 rp (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).una =
            true := by
          have hp : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
            rw [TcpLayerTopDataRfc.proj_append]; rfl
          rw [hp, huna', hR]
          exact TcpLayerTopDataGeneralGoAdvCongCc.le32_ofNat_of_le _ _ r5 (by have := env.flight_le; omega)
        dsimp only
        simp only [show proj (entries inc.log) = inc.proto from rfl, hnew, hle32, Bool.and_self,
          ↓reduceIte]
    -- the row just before the entry, as `c'` with the pre-entry congestion and cold state
    have mkX : ∀ bE : conn.Conn Bf Rn, ∃ x' : conn.Conn Bf Rn,
        x'.congestion = bE.congestion ∧ x'.send_cold = bE.send_cold ∧ x'.send = c'.send ∧
          x'.agreed = c'.agreed ∧ x'.ends = c'.ends ∧ x'.state = c'.state ∧
          x'.has_rx_ack_window = c'.has_rx_ack_window ∧
          x'.last_rx_ack_window = c'.last_rx_ack_window := fun bE =>
      ⟨{ c' with incarnation.congestion := bE.congestion, incarnation.send_cold := bE.send_cold },
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- the entry's step from the pre-entry row (`entry_cong_sync_step`)
    have finish : ∀ bE x' : conn.Conn Bf Rn,
        x'.congestion = bE.congestion → x'.send_cold = bE.send_cold → x'.send = c'.send →
        x'.agreed = c'.agreed → x'.ends = c'.ends → x'.state = c'.state →
        x'.has_rx_ack_window = c'.has_rx_ack_window →
        x'.last_rx_ack_window = c'.last_rx_ack_window →
        Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' x'
          (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
            [Entry.congestion t ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
              x'.congestion.mss.val⟩]))) →
        bE.congestion.recovery = .None → bE.congestion.duplicate_acks = 0#u64 →
        c2.congestion.mss = bE.congestion.mss →
        c2.congestion.round_end = bE.congestion.round_end →
        c2.send_cold.prev_loss_start = bE.send_cold.prev_loss_start →
        c2.send_cold.prev_loss_end = bE.send_cold.prev_loss_end →
        c2.recovery_exit = some ⟨bE.congestion.cwnd, bE.congestion.ssthresh, bE.congestion.mss⟩ →
        Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
          (procInc inc (Entry.received x m :: (burstEs t optRtt optUrg (exitCong c2) false ++
            entryReaction c' t reduced))) := by
      intro bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre hrecX hdupX e1 e3 e9 e10 eX
      set hs1 : List (Entry Msg) := headEs t optRtt optUrg ++
        [Entry.congestion t ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
          x'.congestion.mss.val⟩] with hs1d
      have hex : exitCong c2 = some ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val,
          x'.congestion.mss.val⟩ := by
        unfold exitCong; rw [eX, hxc]; rfl
      have hlog : procInc inc (Entry.received x m :: (burstEs t optRtt optUrg (exitCong c2) false ++
            entryReaction c' t reduced)) =
          procInc (procInc inc (Entry.received x m :: hs1)) (entryReaction c' t reduced) := by
        rw [hex, hs1d]
        simp [TcpLayerTopDataGeneralGoLog.procInc, burstEs, headEs, TcpLayerTopDataProcBurst.optEntry,
          TcpLayerTopDataProcBurst.optCwnd]
      rw [hlog]
      have hneu1 : ∀ e ∈ hs1, TcpLayerTopDataGeneralGoAdvCong.Neutral e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
        · rw [List.mem_singleton] at he
          exact (show TcpLayerTopDataGeneralGoAdvCong.Quiet3 e from Or.inr (Or.inr ⟨_, _, he⟩)).neutral
      have hprojH1 : proj hs1 = [] := by
        unfold proj
        apply List.filterMap_eq_nil_iff.mpr
        intro e he
        rcases List.mem_append.mp he with he | he
        · rcases (headEs_quiet3 t optRtt optUrg e he).1 with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ |
            ⟨t, c, rfl⟩ <;> rfl
        · rw [List.mem_singleton] at he; subst he; rfl
      have hpro : (procInc inc (Entry.received x m :: hs1)).proto = inc.proto ++ [.received x] := by
        rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojH1, List.append_nil]
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hxmax : x'.send.max = c.send.max := by rw [hxs, hmx]
      refine TcpLayerTopDataGeneralGoAdvCongCc.entry_cong_sync_step hpre (by rw [hxst]; exact hft')
        ?_ (by rw [hxc]; exact hrecX) (by rw [hxc]; exact hdupX) ?_ ?_ ?_ ?_ ?_ ?_
        (by rw [hxs]) (by rw [hxs]) (by rw [hxa]) (by rw [hxe]) ?_ ?_ (by rw [htkC]; exact r0) ?_ ?_ ?_ ?_ ?_ ?_
        (by rw [hxw]) (by rw [hxl]) ?_
      · rw [hpro]
        exact TcpLayerTopHandshakeTickTrace.established_mono _ _ _ hestL
      · show rtoRecoveryPoint inc.agreed _ = none
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries,
          show entries inc.log ++ Entry.received x m :: hs1 =
            (entries inc.log ++ [Entry.received x m]) ++ hs1 by simp,
          TcpLayerTopDataGeneralGoAdvCong.rtoRecoveryPoint_append_neutral _ _ _ hneu1, hrto1]
      · rw [hpro, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).2, hxmax]
        exact env.snd_nxt
      · rw [hpro, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).1]
        exact hiss
      · rw [hpro, hxuna]; exact huna'
      · rw [hxuna, hxmax]; exact r6
      · rw [hxuna, hxmax]; have := env.flight_le; omega
      · rw [htkC, hxc]; exact e1
      · rw [htkC]; exact r2
      · rw [htkC, r4, hxmax]
      · rw [htkC, hxc]; exact e3
      · rw [htkCold, r7, hxmax, hxuna]
      · rw [htkCold]; exact r8
      · rw [htkCold, hxk]; exact e9
      · rw [htkCold, hxk]; exact e10
      · have hb := TcpLayerTopDataArriveQuietResidual.adv_entry_budget (rest := hs1) (m := m) (bufLaw laws)
          (runsLaw laws) env hmatch0 hrec.1.flight_cover hft hnsr hntw hiu hgo hlift hadv hsaved
          huna' hprojH1 htkCold hent
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
        exact hb
    by_cases hF : c.congestion.recovery = .Fast
    · -- a full ACK ends fast recovery (R1: the exit values), then the entry
      have hgt : c.congestion.recover.val < ack.val := by
        by_contra h
        exact hent.2 ⟨hF, by omega⟩
      obtain ⟨ece, bE, d, -, full, -, xuna, xmax, -, -, tail, branch, -, xfin⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
          hnsr hntw hiu hgo hlift hadv hrange.2 hF env.cold (hsum hF)
      obtain ⟨f1, f2, f3, f4, f5, -, -, f8, f9, -⟩ := full hgt
      obtain ⟨e1, -, e3, -, -, -, -, -, e9, e10, -, eX, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.entry_core (by rw [f3]; exact env.cong.1) f1 f4 xuna xmax
          hadv tail hent.1 branch xfin.1
      obtain ⟨x', hxc, hxk, hxs, hxa, hxe, hxst, hxw, hxl⟩ := mkX bE
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hfa : TcpLayerTopDataGeneralGoAdvCongCc.FullAck c x' x'.send.una := by
        rw [hxuna]; exact TcpLayerTopDataGeneralGoAdvCongCc.FullAck.view_right (full hgt) hxc hxk
      obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp
        (by rcases o6.mp hF with h | h
            · exact o7 h
            · exact h : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
      obtain ⟨g1, g2, g3, -⟩ := o8 ep hep
      have hpre := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_full (l' := l') (nm' := nm') (m := m)
        (t := t) (optRtt := optRtt) (optUrg := optUrg) hmatch0 hft hestL rfl hack hnew hF hfa
        (by rw [hxuna]; exact hgt) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htkA, agr2]) (by rw [hxe, htkE, ends2])
        (TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss_finish (m := m)
          (rs := headEs t optRtt optUrg ++ [Entry.congestion t ⟨x'.congestion.cwnd.val,
            x'.congestion.ssthresh.val, x'.congestion.mss.val⟩]) hep g1 g2 (hsaved hF) g3
          (by rw [hxuna]; exact hgt) hnew env.snd_nxt (by rw [hxuna]; exact hrange.2)
          (by rw [hxuna]; exact huna') env.flight_le (by rw [hxk, hxuna]; exact f8)
          (by rw [hxk, hxuna]; exact f9)
          (fun e he => by
            rcases List.mem_append.mp he with he | he
            · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
            · rw [List.mem_singleton] at he
              exact (show TcpLayerTopDataGeneralGoAdvCong.Quiet3 e from
                Or.inr (Or.inr ⟨_, _, he⟩)).neutral)
          (by rw [TcpLayerTopDataGeneralGoLog.procInc_entries]; simp) rfl)
        (by rw [hxw]; exact hwin) (by rw [hxl]; exact hlastw) hfl_lt
      exact finish bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre f1 f4 e1 e3 e9 e10 (eX rfl)
    by_cases hece_on : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
    · -- ECN-Echo: the cut values, then the entry
      obtain ⟨ce, bE, d, frame, -, round, xcong, xcold, xuna, xmax, -, -, tail, branch, -, xfin, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
          hnsr hntw env.next_lim env.send_shift hgo hlift hadv hrange.2 hF hece_on.1
          (by rw [← hseg.flags]; exact hece_on.2)
      obtain ⟨e1, -, e3, -, -, -, -, -, e9, e10, -, eX, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.entry_core
          (by rw [xcong]; show ce.mss.val ≤ 65535; rw [frame.1]; exact env.cong.1)
          (by rw [xcong]) (by rw [xcong]) xuna xmax hadv tail hent.1 branch xfin
      obtain ⟨x', hxc, hxk, hxs, hxa, hxe, hxst, hxw, hxl⟩ := mkX bE
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hk' : TcpLayerTopDataGeneralGoAdvCongCc.LossKeep c x' x'.send.una c.send.max := by
        have k := TcpLayerTopDataGeneralGoAdvCongCc.LossKeep.cold_right xcold
          (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq hxk)
        rwa [← hxuna] at k
      have hprevL := TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss_proc (l := l)
        (nm := slotRecordId at_ c) (m := m) (t := t) (optRtt := optRtt) (optUrg := optUrg)
        (cv := ⟨x'.congestion.cwnd.val, x'.congestion.ssthresh.val, x'.congestion.mss.val⟩)
        hmatch0 hft hestL hF hnew env.snd_nxt (by rw [hxuna]; exact hadv)
        (by rw [hxuna]; exact hrange.2) (by rw [hxuna]; exact huna') hfl_lt hk'
      have hpre := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_quiet (l' := l') (nm' := nm') (m := m)
        hmatch0 hft hestL rfl hack hnew hF
        (by rw [hxc, xcong]; exact frame.1) (by rw [hxc, xcong]) (by rw [hxc, xcong]; exact frame.2.1)
        (by rw [hxc, xcong]; intro h; cases h) (by rw [hxc, xcong]; exact frame.2.2.2.2.2.1)
        (Or.inr (by rw [hxc, xcong]; exact frame.2.2.2.2.1)) (by rw [hxc, xcong]; exact round)
        (by rw [hxuna]; exact hadv) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htkA, agr2]) (by rw [hxe, htkE, ends2]) hprevL
        (by rw [hxw]; exact hwin) (by rw [hxl]; exact hlastw) hfl_lt hntw
      exact finish bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre (by rw [xcong]) (by rw [xcong])
        e1 e3 e9 e10 (eX rfl)
    · -- the ACK check's own values (`open_ack` or CUBIC's new ACK), then the entry
      have hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false := by
        cases he : c.agreed.ecn with
        | Off => exact Or.inl rfl
        | On =>
          cases hf : x.seg.header.flags.ece with
          | false => exact Or.inr rfl
          | true => exact absurd ⟨he, hf⟩ hece_on
      obtain ⟨_, cg, bE, d, step, xcong, xcold, -, xuna, xmax, -, -, tail, branch, -, -, -, -, xfin⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong.1
          hnsr hntw env.next_lim env.send_shift hgo hlift hadv hrange.2 hF
          (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold
      have shape : cg.recovery = .None ∧ cg.duplicate_acks = 0#u64 ∧ cg.mss = c.congestion.mss := by
        rcases step with hopen | ⟨-, hshape⟩
        · obtain ⟨heq, -, -, -⟩ := TcpLayerTopDataGeneralGoAdvCong.open_ack_step hopen
          refine ⟨by rw [heq], by rw [heq], by rw [heq]⟩
        · exact ⟨by rw [hshape.1], by rw [hshape.1], by rw [hshape.1]⟩
      obtain ⟨e1, -, e3, -, -, -, -, -, e9, e10, -, eX, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.entry_core (by rw [xcong, shape.2.2]; exact env.cong.1)
          (by rw [xcong]; exact shape.1) (by rw [xcong]; exact shape.2.1) xuna xmax hadv tail hent.1
          branch xfin
      obtain ⟨x', hxc, hxk, hxs, hxa, hxe, hxst, hxw, hxl⟩ := mkX bE
      have hxuna : x'.send.una = ack := by rw [hxs, hua]
      have hk' : TcpLayerTopDataGeneralGoAdvCongCc.LossKeep c x' x'.send.una c.send.max := by
        have k := TcpLayerTopDataGeneralGoAdvCongCc.LossKeep.cold_right xcold
          (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq hxk)
        rwa [← hxuna] at k
      have hpre := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_open_cc (l' := l') (nm' := nm') (m := m)
        (t := t) (optRtt := optRtt) (optUrg := optUrg)
        hmatch0 hft hestL rfl hack hnew hF env.snd_nxt
        (by rw [hxc, xcong]; exact TcpLayerTopDataGeneralGoAdvCongCc.cc_ack_of step)
        (by rw [hxc, xcong, shape.1]; intro h; cases h)
        (by rw [hxuna]; exact hadv) (by rw [hxuna]; exact huna') (by rw [hxuna]; exact hrange.2)
        (by rw [hxs, hmx]) (by rw [hxa, htkA, agr2]) (by rw [hxe, htkE, ends2]) hk'
        (by rw [hxw]; exact hwin) (by rw [hxl]; exact hlastw) hfl_lt hntw
      exact finish bE x' hxc hxk hxs hxa hxe hxst hxw hxl hpre (by rw [xcong]; exact shape.1)
        (by rw [xcong]; exact shape.2.1) e1 e3 e9 e10 (eX rfl)

/-- **`Fld.cong_sync` on an advancing peer-`<FIN>` ACK at the pinned witnesses** (`pinCong`,
`pinCwndRed`, `pinReaction`): with the SACK entry, the entry's reaction after the RTT sample
(`peerFin_est_bare_adv_cong_sync_any`, its second half); without it, the congestion record of the
row's values, and `cwndReduced` after it on the ECN-Echo cut (`cong_sync_snoc_cwndReduced`). -/
theorem peerFin_adv_cong_sync_pinned
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {optRtt : Option Nat} {ceHon : Bool} {samp : Option UInt32}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    (hft' : HasFourTuple c'.state) (optUrg : Option Nat) :
    let x := openRx c c.now.val bts arv .process ceHon [] samp
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (burstEs x.t optRtt optUrg (pinCong c c2 c' ack)
        (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val))) := by
  intro x
  have hany := peerFin_est_bare_adv_cong_sync_any (l' := l') (nm' := nm') (m := m)
    (t := c.now.val) (optRtt := optRtt) (reduced := pinEntryRed c c2 sg) (bts := bts)
    (ceHon := ceHon) (samp := samp) (q := []) (optUrg := optUrg)
    hR hcs_nm hmatch0 hrec env (open_data_state6 hopen) hiu hseg hsyn hack hgo hlift hadv htk.send
    htk.congestion htk.send_cold htk.agreed htk.ends htk.has_rx_ack_window htk.last_rx_ack_window hft'
  by_cases hent : advEntered c c2 ack
  · obtain ⟨hc, hr, hrs⟩ :=
      (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.1 hent
    rw [hc hadv, hr, hrs]
    exact hany.2 hent
  · obtain ⟨hc, hr, hrs⟩ :=
      (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.1 hadv hent
    rw [hc, hr, hrs, burstEs_some_eq]
    cases decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)
    · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil]
      exact hany.1 hent
    · rw [TcpLayerTopDataProcBurst.optCwnd_true]
      have h := cong_sync_snoc_cwndReduced (l' := l') (nm' := nm') (t := c.now.val) (hany.1 hent)
      rw [List.cons_append] at h
      exact h

end AdvCongAny

/-- **`Fld.cong_sync` on a bare peer `<FIN>` at an ACK that does not advance**, in any open-data
state past our SYN (`hiu`), for any receive tail that keeps the ACK check's send and congestion
state (`FinTailKeep c2 c'`), for the record's new log with the pinned reaction (`pinReaction`):
when the ACK check takes the SACK entry (`advEntered`, so the recovery state changed and
SEG.ACK = SND.UNA: `peerFin_nonAdv_entered`) the entry's loss suffix (`same_ack_entry_cong_sync`:
a `<FIN>` is no duplicate either side counts); otherwise the quiet reaction with the recovery
state kept (`peerFin_est_bare_same_ack_cong_sync`). -/
theorem peerFin_est_bare_nonAdv_cong_sync
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {ceHon : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hnadv : ¬ c.send.una.val < ack.val) (optUrg : Option Nat) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (burstEs x.t none optUrg none false ++
        pinReaction c c2 c' ack sg c.now.val))) := by
  intro x
  have hle : ack.val ≤ c.send.una.val := Nat.not_lt.mp hnadv
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
  obtain ⟨hE, hNE⟩ := peerFin_nonAdv_entered env hrec.2.1.fast_una_le hfin_u8 hgo hlift hle
  rw [burstEs_urg_eq]
  by_cases hadv : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · -- The SACK entry: its loss suffix.
    obtain ⟨hentered, hua⟩ := hE hadv
    obtain ⟨una2, max2, ends2, agr2, has2, last2⟩ :=
      peerFin_nonAdv_ack_row (mem := mem) (laws := laws) env hgo hlift hle
    have huna : c'.send.una = c.send.una := by rw [htk.send, una2]
    rw [((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
      (t := c.now.val)).2.2.1 hadv).2.2]
    have hrl : TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg) =
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (pinEntryRed c c2 sg) := by
      unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataGeneralGoReact.lossSuffix
      rw [huna, TcpLayerTopDataProcBurst.optEntry_some]
      rfl
    rw [hrl]
    have hak : x.seg.header.ack = UInt32.ofNat c.send.una.val := by
      have hge : 4294967296 ≤ c.send.una.val := by
        rw [← show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; rfl]
        exact Nat.le_trans env.iss_lo env.iss_le_una
      have hlt : c.send.una.val < 2 ^ 62 := by
        rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
        exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      obtain ⟨ack', lifted', value⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hlt)
      have hsame : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans hlift)
      rw [hsame, hua] at value
      have hb : sg.ack.val < 4294967296 := peerFin_u32_val_lt sg.ack
      change arv.segment.header.ack = _
      rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb]
      exact (TcpLayerAcceptable.at_next _ _ hge hb).mp value.symm
    have hnodup : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
      intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
    exact TcpLayerTopDataGeneralGoSameAckEntry.same_ack_entry_cong_sync (bufLaw laws) (runsLaw laws)
      (ur := TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      env hmatch0 hrec.1 hiu hgo hseg rfl hack hak
      (fun h => hnodup ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
      (iff_of_false (by rw [peerFin_isDuplicateAck_false inc.agreed inc.proto x hfin]; decide)
        hnodup) hentered huna
      (by rw [htk.send, max2]) (by rw [htk.agreed, agr2]) (by rw [htk.ends, ends2])
      htk.congestion htk.send_cold (by rw [htk.has_rx_ack_window, has2])
      (by
        rw [htk.last_rx_ack_window, last2]
        change sg.window.val = arv.segment.header.window.toNat
        rw [hseg.window, UInt16.toNat_ofNat']
        have hb : sg.window.val < 65536 := sg.window.hBounds
        exact (Nat.mod_eq_of_lt hb).symm)
      (optEntry_urgent x.t optUrg)
  · -- No SACK entry: the quiet reaction, the recovery state kept.
    have hq : pinReaction c c2 c' ack sg c.now.val =
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
      unfold pinReaction; rw [ite_eq_right hadv, ite_eq_right hnadv]
    rw [hq]
    exact peerFin_est_bare_same_ack_cong_sync hmatch0 env hiu hseg hack hfin hgo htk hlift hle
      (hNE hadv) _ _ (optEntry_urgent x.t optUrg)

/-- **`Fld.cong_sync` of a bare peer `<FIN>` at the pinned witnesses, advancing or not**, in any
open-data state past our SYN, for any receive tail that keeps the ACK check's send and
congestion state: the RTT sample and the arrival's sample are the run's (`rttOf`, `sampOf`, none
on an ACK that does not advance); advancing, `peerFin_adv_cong_sync_pinned`; not advancing,
`peerFin_est_bare_nonAdv_cong_sync`. -/
theorem peerFin_cong_sync_pinned
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {nm' : Nat}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {tv : U32} {ceHon : Bool}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htk : TcpLayerTopCloseArrivePeerFinInputs.FinTailKeep c2 c')
    (hft' : HasFourTuple c'.state) (optUrg : Option Nat) :
    let x := openRx c c.now.val bts arv .process ceHon [] (sampOf c sg.stamps ack tv)
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (burstEs x.t (rttOf c sg.stamps ack tv) optUrg
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val))) := by
  intro x
  by_cases hadv : c.send.una.val < ack.val
  · exact peerFin_adv_cong_sync_pinned (l' := l') (nm' := nm') (m := m) (bts := bts)
      (ceHon := ceHon) hR hcs_nm hmatch0 hrec env hopen hiu hseg hsyn hack hgo hlift hadv htk hft'
      optUrg
  · have hsn : sampOf c sg.stamps ack tv = none := by simp [sampOf, hadv]
    have hrn : rttOf c sg.stamps ack tv = none := by simp [rttOf, hadv]
    obtain ⟨hpc, hpr⟩ :=
      (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
    show Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon []
        (sampOf c sg.stamps ack tv)) m :: (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++ pinReaction c c2 c' ack sg c.now.val)))
    rw [hsn, hrn, hpc, hpr]
    exact peerFin_est_bare_nonAdv_cong_sync (l' := l') (nm' := nm') (m := m) (bts := bts)
      (ceHon := ceHon) hmatch0 hrec env hiu hseg hack hfin hgo htk hlift hadv optUrg

#print axioms cong_sync_snoc_cwndReduced

#print axioms peerFin_est_bare_adv_cong_sync_any

#print axioms peerFin_adv_cong_sync_pinned

#print axioms peerFin_cong_sync_pinned

/-- **`ReactionStep` of an advancing ACK on a bare peer `<FIN>` in any open-data state**
(RFC 6675 section 5, RFC 5681 section 3.2): with no SACK entry the reaction list is empty
(`pin_facts`, `reactionStep_nil`); when the ACK check enters SACK recovery (`advEntered`), the
burst carries the pre-entry record and the reaction is the entry's loss reaction
(`adv_sack_entry_step`), SND.UNA after the arrival from `go_snd_sync_open`, the tail keeping the
ACK check's send and congestion state (`FinTailKeep`). -/
theorem peerFin_est_bare_adv_reaction_step
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ds : fictionet_proto_tcp.segment.Summary}
    {ack : U64} {optRtt : Option Nat} {ceHon : Bool} {samp : Option UInt32}
    {q : List UInt32} {optUrg : Option Nat}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hle : ack.val ≤ c.send.max.val)
    (htkS : c'.send = c2.send) (htkC : c'.congestion = c2.congestion)
    (hft' : HasFourTuple c'.state)
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sackLen = ds.sack_len) ∨
      (sackLen = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (hfin : ∀ at' : U64, c.send.fin = .Sent at' → at'.val + 1 = c.send.max.val)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val)
    (hsmssCap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m])) :
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
        burstEs c.now.val optRtt optUrg (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val) := by
  by_cases hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  swap
  · rw [((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
      (t := c.now.val)).2.1 hadv hE).2.1, ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack)
      (sg := sg) (t := c.now.val)).2.1 hadv hE).2.2]
    exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
  obtain ⟨hcg, hcr, hpr⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
    (t := c.now.val)).2.2.1 hE
  rw [hcg hadv, hcr, hpr]
  have hft : HasFourTuple c.state := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> trivial)
  have hntw : c.state ≠ .TimeWait := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h')
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  have hgo' := hgo
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, una2, max2, -⟩ := inside ⟨by omega, hle⟩
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [htkS, una2']
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [htkS, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hopen
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hsnd1 := go_snd_sync_open (m := m) (x := openRx c c.now.val bts arv .process ceHon q samp)
    (bufLaw laws) (runsLaw laws) env hmatch0 hft hntw (Or.inl hiu) hshift hseg hsyn hack rfl rfl
    hgo' htkS hft' hc'im
  have huna' : (sndState inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)])).una =
      UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc _ m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hua] at h1
    exact h1
  exact TcpLayerTopDataGeneralGoAdvSackStep.adv_sack_entry_step config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (x := openRx c c.now.val bts arv .process ceHon q samp) (m := m)
    (t := c.now.val) (optRtt := optRtt) (optUrg := optUrg) (reduced := pinEntryRed c c2 sg)
    env hmatch0 hiu hgo' rfl hack hlift hadv hle
    (TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL) hE
    hrec.2.2.2 hrep hsackArg huna' hfin hua htkC htime (Nat.le_refl _) hsmssCap

#print axioms peerFin_est_bare_adv_reaction_step

/-- Our FIN unsent (or only queued): the receive leaves the log outside LAST-ACK and TIME-WAIT
(`ourFinSeq` stays none, `fin_sent_iff`). -/
theorem peerFin_close_flags_of_fin_unsent {l : List (CallsEv Msg)} {nm : Nat}
    {c : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc) (hft : HasFourTuple c.state)
    (hfin : c.send.fin = .None ∨ c.send.fin = .Queued) :
    lastAck inc.agreed (inc.proto ++ [.received x]) = false ∧
      timeWait inc.agreed (inc.proto ++ [.received x]) = false := by
  have hof : ourFinSeq (inc.proto ++ [Event.received x]) = none := by
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received]
    exact (hm.fin_sent_iff hft).2 hfin
  exact ⟨by simp [lastAck, hof], by simp [timeWait, ourFinAcked, hof]⟩

/-- An ACK lifted at most to SND.UNA does not advance it on the wire (`lt32` on the segment's
ACK field). -/
theorem peerFin_noadv_of_le {c : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hle : ack.val ≤ c.send.una.val) :
    lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false := by
  have limit : c.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
    exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨lifted, run, value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack limit)
  rw [hlift] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  rw [value] at hle
  rw [hseg.ack, TcpLayerArrive.lt32_nat, decide_eq_false_iff_not]
  simp only [TcpLayerArrive.ofNat32]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hle
  split at hle <;> omega

/-- **`ReactionStep` of an ACK that does not advance on a peer `<FIN>` in any open-data state**
past our SYN (RFC 5681 section 3.2, RFC 6675 section 5, RFC 3168 section 6.1.2), with an
optional urgent report: when the ACK check takes the SACK entry (`advEntered`, then SEG.ACK =
SND.UNA: `peerFin_nonAdv_entered`) the entry's loss reaction (`same_ack_sack_entry_step`; a
`<FIN>` is no duplicate ACK); otherwise the quiet reaction: nothing when cwnd, ssthresh and
`reduced_until` are kept, else the processed row's congestion record and, on an ECN-Echo cut,
`cwndReduced` (`same_ack_record_step`, the cut justified by the receive itself: `eceCut_facts`,
a window not yet reduced from `sentNew_le_of_trace`). The tail keeps the ACK check's send and
congestion state (`FinTailKeep`). `hclose`: on a cut, the receive leaves the log outside LAST-ACK
(the cut may come on the way into TIME-WAIT: `eventOk_cwndReduced_of_rx`). -/
theorem peerFin_nonAdv_reaction_step
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ds : fictionet_proto_tcp.segment.Summary}
    {ack : U64} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32} {optUrg : Option Nat}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hfw2 : c.state = .FinWait2 → c.send.una = c.send.max)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (htkS : c'.send = c2.send) (htkC : c'.congestion = c2.congestion)
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sackLen = ds.sack_len) ∨
      (sackLen = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val)
    (hsmssCap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m]))
    (hclose : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      lastAck inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)]) = false) :
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
        burstEs c.now.val none optUrg none false)
      (pinReaction c c2 c' ack sg c.now.val) := by
  have hle : ack.val ≤ c.send.una.val := Nat.not_lt.mp hnadv
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hism : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
  have hb : burstEs c.now.val none optUrg none false =
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) c.now.val (.urgent n)) := by
    cases optUrg <;> rfl
  rw [hb]
  obtain ⟨hE, hNE⟩ := peerFin_nonAdv_entered env hrec.2.1.fast_una_le hfin_u8 hgo hlift hle
  obtain ⟨una2, max2, ends2, agr2, has2, last2⟩ :=
    peerFin_nonAdv_ack_row (mem := mem) (laws := laws) env hgo hlift hle
  have huna : c'.send.una = c.send.una := by rw [htkS, una2]
  by_cases hadv : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · -- The SACK entry: its loss reaction.
    obtain ⟨hentered, hua⟩ := hE hadv
    rw [((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
      (t := c.now.val)).2.2.1 hadv).2.2]
    have hrl : TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg) =
        TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val (pinEntryRed c c2 sg) := by
      unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataGeneralGoReact.lossSuffix
      rw [huna, htkC, TcpLayerTopDataProcBurst.optEntry_some]
      rfl
    rw [hrl]
    have hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val := by
      have hge : 4294967296 ≤ c.send.una.val := by
        rw [← show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; rfl]
        exact Nat.le_trans env.iss_lo env.iss_le_una
      have hlt : c.send.una.val < 2 ^ 62 := by
        rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
        exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      obtain ⟨ack', lifted', value⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hlt)
      have hsame : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans hlift)
      rw [hsame, hua] at value
      have hb : sg.ack.val < 4294967296 := peerFin_u32_val_lt sg.ack
      rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb]
      exact (TcpLayerAcceptable.at_next _ _ hge hb).mp value.symm
    exact TcpLayerTopDataGeneralGoReactCong.same_ack_sack_entry_step config.receive_bytes key net
      (bufLaw laws) (runsLaw laws) (x := openRx c c.now.val bts arv .process ceHon q samp) (m := m)
      env hmatch0 hiu hfw2 hgo hseg rfl hack hsyn hak
      (fun hf => absurd (hfin.symm.trans hf) (by decide)) hentered htime (pinEntryRed c c2 sg) optUrg
      hrec.2.2.2 hrep hsackArg hsmssCap (hrec.1.rtoStrict hft hism) (hrec.1.newrenoNone hft hism)
  · -- No SACK entry: the quiet reaction.
    have hkept := hNE hadv
    have hq : pinReaction c c2 c' ack sg c.now.val =
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
      unfold pinReaction
      rw [ite_eq_right_of_eq_false _ _ (eq_false hadv), ite_eq_right_of_eq_false _ _ (eq_false hnadv)]
    rw [hq]
    by_cases hu : c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧ c'.ecn.reduced_until = c.ecn.reduced_until
    · have hnil : TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) = [] := by
        unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
        exact ite_eq_left_of_eq_true _ _ (eq_true hu)
      rw [hnil]
      exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
    · have hcons : TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) =
          Entry.congestion c.now.val
            ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ ::
          TcpLayerTopDataProcBurst.optCwnd
            (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) c.now.val := by
        unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
        rw [ite_eq_right_of_eq_false _ _ (eq_false hu), htkC]
      rw [hcons]
      let x := openRx c c.now.val bts arv .process ceHon q samp
      have hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false :=
        peerFin_noadv_of_le env hseg hlift hle
      have hns : c.state ≠ .SynSent := by
        rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
      have hnsr : c.state ≠ .SynReceived := by
        rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
      refine TcpLayerTopDataGeneralGoReactCong.same_ack_record_step config.receive_bytes key net
        (bufLaw laws) (runsLaw laws) (x := x) (m := m) (optUrg := optUrg) env hmatch0 hiu hgo hseg
        rfl hack hsyn hnoadv (fun _ hf => absurd (hfin.symm.trans hf) (by decide)) hkept htime
        (fun hdup => by
          rw [peerFin_isDuplicateAck_false inc.agreed inc.proto x hfin] at hdup; cases hdup)
        ?_ hsmssCap
      intro hr
      have hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := of_decide_eq_true hr
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net', -, -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      have hsent := TcpLayerTopReducedWindowCut.sentNew_le_of_trace htr hmatch0 hft hism
        env.una_le_max env.flight_le
      obtain ⟨hece, hmay, hred⟩ := TcpLayerTopEceCutReaction.eceCut_facts hmatch0 hrec.2.1 hft hns
        (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hnsr) rfl rfl rfl hsent hseg hcut
      have hla := hclose hcut
      have hpr : proj (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))) =
          inc.proto ++ [.received x] := by
        have hsplit : entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)) =
            (entries inc.log ++ [Entry.received x m]) ++
              TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)) := by
          simp
        rw [hsplit, (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix inc.agreed
          (entries inc.log ++ [Entry.received x m]) x.t optUrg).1,
          TcpLayerTopDataRfcRx.proj_snoc_received]
        rfl
      have hended : ended (inc.proto ++ [.received x]) = false := by
        rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hmatch0.not_ended]; rfl
      have hawait : awaitingRstClose (inc.proto ++ [.received x]) = false := by
        rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx]; rfl
      have habort : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false :=
        TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _
      dsimp only
      rw [hpr]
      have hassoc : (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))) ++
            [Entry.congestion x.t
              ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩] =
          entries inc.log ++ (Entry.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)) ++
              [Entry.congestion x.t
                ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩])) := by
        simp
      refine ⟨hended, hawait, habort, fun h => absurd (hla.symm.trans h) Bool.false_ne_true, Or.inr ⟨inc.proto, x, rfl, rfl⟩, (entries inc.log).length, ?_, ?_,
        Or.inr (Or.inr (Or.inr ⟨x, m, ?_, rfl, hece, ?_, ?_⟩))⟩
      · rw [hassoc]; simp
      · intro k hk hk2 t' heq
        rw [hassoc] at heq
        obtain ⟨d, rfl⟩ : ∃ d, k = (entries inc.log).length + 1 + d :=
          ⟨k - (entries inc.log).length - 1, by omega⟩
        rw [List.getElem?_append_right (by omega),
          show (entries inc.log).length + 1 + d - (entries inc.log).length = d + 1 by omega,
          List.getElem?_cons_succ] at heq
        have hmem := List.mem_of_getElem? heq
        cases optUrg <;> simp [TcpLayerTopDataProcBurst.optEntry] at hmem
      · rw [hassoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
      · rw [hassoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hmay
      · rw [hassoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hred

#print axioms peerFin_nonAdv_reaction_step

/-- **`ReactionStep` of a peer `<FIN>` at the pinned witnesses, advancing or not**, in any
open-data state past our SYN, with any queue and optional urgent report: advancing,
`peerFin_est_bare_adv_reaction_step`; not advancing (no RTT sample, no congestion record, no
`cwndReduced` in the burst: `pin_facts`), `peerFin_nonAdv_reaction_step`. -/
theorem peerFin_reaction_step_pinned
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ds : fictionet_proto_tcp.segment.Summary}
    {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32} {optUrg : Option Nat}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : IsOpenDataState c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hfw2 : c.state = .FinWait2 → c.send.una = c.send.max)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hhi : ack.val ≤ c.send.max.val)
    (htkS : c'.send = c2.send) (htkC : c'.congestion = c2.congestion)
    (hft' : HasFourTuple c'.state)
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sackLen = ds.sack_len) ∨
      (sackLen = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (hourFin : ∀ at' : U64, c.send.fin = .Sent at' → at'.val + 1 = c.send.max.val)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val)
    (hsmssCap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)) m]))
    (hclose : ¬ c.send.una.val < ack.val → TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      lastAck inc.agreed (inc.proto ++
        [.received (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv))]) = false) :
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)) m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val) := by
  by_cases hadv : c.send.una.val < ack.val
  · exact peerFin_est_bare_adv_reaction_step hR hcs_nm hmatch0 hrec env (open_data_state6 hopen) hiu
      hseg hsyn hack hgo hlift hadv hhi htkS htkC hft' hrep hsackArg hourFin htime hsmssCap
  · have hrn : rttOf c sg.stamps ack tv = none := by simp [rttOf, hadv]
    obtain ⟨hpc, hpr⟩ :=
      (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
    rw [hrn, hpc, hpr]
    exact peerFin_nonAdv_reaction_step hR hcs_nm hmatch0 hrec env hopen hiu hfw2 hseg hsyn hack hfin
      hgo hlift hadv htkS htkC hrep hsackArg htime hsmssCap (hclose hadv)

#print axioms peerFin_reaction_step_pinned

end PerSlice

end TcpLayerTopCloseArrivePeerFinResidual
