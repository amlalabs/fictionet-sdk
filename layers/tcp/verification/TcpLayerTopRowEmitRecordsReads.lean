import TcpLayerTopRowEmitRecordsRecoveryB
import TcpLayerTopHandshakeSynSentCrossingArrive

/-! # TcpLayerTopRowEmitRecordsReads: `RowReads` of the changed row across a row emit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery KarnBefore KarnAfter RtoEst LastSendLe
  DeferredOriginRowInv UnaSinceFar FlightCover ResentSync)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

section Emit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The SYN/FIN-mask FIN bit of a plan's flags is bit 0. -/
theorem finMask_testBit (f : U8) :
    (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = f.val.testBit 0 := by
  have h1 : ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN).val =
      if f.val.testBit 0 then 1 else 0 := by
    rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
    have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
    have hf : (arrive.FIN : U8).val = 1 := by simp [arrive.FIN]
    rw [hs, hf]
    have : f.val &&& 3 &&& 1 = f.val &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      have h1b : (1 : Nat).testBit k = decide (k = 0) := by
        cases k with
        | zero => rfl
        | succ k =>
          have hlt : 1 < 2 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
            omega
          rw [Nat.testBit_lt_two_pow hlt]; simp
      have h30 : (3 : Nat).testBit 0 = true := rfl
      rw [h1b]; cases h : decide (k = 0) with
      | false => simp [h]
      | true => have hk : k = 0 := of_decide_eq_true h; subst hk; simp [h30]
    rw [show (2 : Nat) ||| 1 = 3 from rfl, this]
    have h1p : (1 : Nat) = 2 ^ 0 := rfl
    rw [h1p, Nat.and_two_pow]; cases f.val.testBit 0 <;> simp
  cases hb : f.val.testBit 0 with
  | true => rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1; cases h1
  | false => rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1

/-- A TOS byte with its two ECN bits clear carries no ECT codepoint. -/
theorem tos_and_252_mod4 (x : U8) : (x &&& 252#u8).val % 4 = 0 := by
  rw [UScalar.val_and]
  show (x.val &&& 252) % 2 ^ 2 = 0
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.land_assoc]
  have h0 : (252 : Nat) &&& (2 ^ 2 - 1) = 0 := by decide
  rw [h0, Nat.and_zero]

theorem tos_and3_mod4 (x : U8) (h : (x &&& 3#u8) = 0#u8) : x.val % 4 = 0 := by
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and] at hv
  have h3 : (3#u8 : U8).val = 2 ^ 2 - 1 := rfl
  rw [h3, Nat.and_two_pow_sub_one_eq_mod] at hv
  exact hv

theorem emit_reads_after (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads row inc) :
    RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hcore := C.hcore
  have hpost := C.hpost
  have hcur := C.hcur
  have hft : HasFourTuple row.state := C.hfour
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, hiss_una, huna_next, hnext_max, _⟩ := hwf
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hiss_una
  have hunx : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := huna_next
  have hnxm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hnext_max
  obtain ⟨_, _, hrst_bit, hack_bit⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq hft) C.hwr C.hencs
  have htx := C.htx
  have hmore := C.hmore
  subst htx hmore
  have hsyn_b := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  have hfin_b := finMask_testBit s'.built.plan.flags
  -- the state moves only on a FIN (`SentPost.state_eq`)
  have hst_nofin : s'.built.plan.flags.val.testBit 0 = false → row'.state = row.state := by
    intro hf
    have e := hpost.state_eq
    rw [hfin_b, hf] at e
    exact e
  have hsynsent_back : row'.state = .SynSent → row.state = .SynSent := by
    intro h'
    change row'.incarnation.state = .SynSent at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hsr_back : row'.state = .SynReceived → row.state = .SynReceived := by
    intro h'
    change row'.incarnation.state = .SynReceived at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have htw_back : row'.state = .TimeWait → row.state = .TimeWait := by
    intro h'
    change row'.incarnation.state = .TimeWait at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hclosing_back : row'.state = .Closing → row.state = .Closing := by
    intro h'
    change row'.incarnation.state = .Closing at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hfour_back : HasFourTuple row'.state → HasFourTuple row.state := hcore.hasFourTuple_iff.mp
  have hcong : row'.congestion = row.congestion := hpost.congestion_eq
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hiss' : row'.send.iss = row.send.iss := hcore.send_iss_eq
  have hag' : row'.agreed = row.agreed := hcore.agreed_eq
  have hmax_le : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hcur.max_val]; omega
  have hplan_sr : row.state = .SynReceived → s'.built.plan.text = 0#u64 ∧
      ((((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        s'.built.plan.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
        (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false) := by
    intro hsr
    refine ⟨hflags.synRecv_no_text hsr, fun hs => ?_⟩
    rw [hsyn_b] at hs
    obtain ⟨hseq, _, hf0⟩ := hflags.syn_at_iss hs
    have hnext : row.incarnation.send.next = row.incarnation.send.iss := by
      rcases hflags.syn_only_at_unacked hs with e | e
      · have hsr' : row.incarnation.state = .SynReceived := hsr
        rw [hsr'] at e; cases e
      · exact e
    exact ⟨hseq, hnext, by rw [hfin_b]; exact hf0⟩
  have hleaves : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      row'.incarnation.state ≠ .SynReceived := by
    intro hfb hsr'
    have e := hpost.state_eq
    rw [hfb] at e
    have hsr0 : row.incarnation.state = .SynReceived := hsr_back hsr'
    simp only [↓reduceIte, hsr0] at e
    rw [hsr'] at e; cases e
  -- the log's events are lawful (`HostReads`)
  have hinc_mem : inc ∈ cs (slotRecordId at_ row) := by rw [C.hcs_nm]; simp
  obtain ⟨net0, _, _, htr0⟩ := (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hEvs := htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have hsr_rfin : row.state = .SynReceived → row.recv.fin = false := fun h0 =>
    TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws) hEvs C.hrm0 h0
      (by rw [C.hrm0.phase_eq]; simp [rowPhase, h0])
  have hmax_lt := C.ready.max_lt
  have hno_init : row.state = .SynReceived → seg.isInitialSyn = false := by
    intro hsr
    show (seg.header.flags.syn && !seg.header.flags.ack) = false
    rw [C.hsyn, hack_bit]
    cases hb : s'.built.plan.flags.val.testBit 1
    · rfl
    · have hf := hflags.syn_flags hb
      have hsr' : row.incarnation.state = .SynReceived := hsr
      rw [hsr'] at hf
      simp only at hf
      have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
      have ha : (arrive.ACK : U8).val = 16 := by simp [arrive.ACK]
      rw [hf, UScalar.val_or, hs, ha]; decide
  refine TcpLayerTopTimersRowEmitActive.rowReads_after_emit_of_core (pl := s'.built.plan) (end1 := end1)
    (hrr0 := h) (hcore := hcore) (hcur := hcur)
    (hiss_le_max := by omega)
    (hno_init_syn_in_synRecv := hno_init)
    (htx_no_ect_synRecv := ?htx_no_ect_synRecv)
    (hka_off := ?hka_off)
    (htw_pr := ?htw_pr)
    (hece_eq := hpost.ecn_ece_eq)
    (hecn_mark := ?hecn_mark)
    (htw_ho := ?htw_ho)
    (hchal := ?hchal)
    (hsyn_sent := ?hsyn_sent)
    (hprobe_sync := ?hprobe_sync)
    (hcrossing_eq := hcore.send_cold_crossing_eq)
    (hunsent_wnd := ?hunsent_wnd)
    (hawaited_our := ?hawaited_our)
    (hreopen_from_tw_sr := ?hreopen_from_tw_sr)
    (hfin_ack := ?hfin_ack)
    (hawaited_fresh := ?hawaited_fresh)
    (hsynrecv_max := ?hsynrecv_max)
    (hsyn_unseen := ?hsyn_unseen)
    (hfour_back := hfour_back)
    (htw_back := fun hn htw0 => hn (by
      change row'.incarnation.state = .TimeWait
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans htw0
      all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1)))
    (hshift_off := ?hshift_off)
    (hclosing_no_text := ?hclosing_no_text)
    (hrecv_fin_state := ?hrecv_fin_state)
    (hfin_past_iss := ?hfin_past_iss)
    (hfast_una_le := ?hfast_una_le)
    (hcwnd_le := ?hcwnd_le)
    (hfast_recover_lt_ru := ?hfast_recover_lt_ru)
    (hiss_guard := ?hiss_guard)
    (hsst := ?hsst)
    (hmss_pos := ?hmss_pos)
    (hrst := by rw [hrst_bit]; exact hflags.no_rst)
    (hseat := ?hseat)
    (hcong_keep := ?hcong_keep)
    (hfw1_keep := ?hfw1_keep)
    (hrto := ?hrto)
    (hsyn_bit := C.hsyn)
    (hplan_sr := hplan_sr)
    (hseq_le := C.ready.plan_facts.seq_le_max)
    (hleaves := hleaves)
  case htx_no_ect_synRecv =>
    intro hsr
    obtain ⟨s0, now0, hp⟩ := C.hprepare
    obtain ⟨tos, htos, heq⟩ := TcpLayerTopTimersRowEmitResidual.prepare_row_tx_tos now0 hd at_ row
      C.hRowsP.1 hp C.hselected C.hslot
    have hrfc := TcpLayerSackEcn.tx_tos_ecn_rfc _ _ _ _ row _ _ _ tos htos
    have hmod : tos.val % 4 = 0 := by
      cases hecn : row.incarnation.agreed.ecn with
      | Off => rw [hrfc.1 hecn]; exact tos_and_252_mod4 _
      | On =>
        apply tos_and3_mod4
        apply (hrfc.2 hecn).2.2
        intro ⟨hpos, _⟩
        rw [hflags.synRecv_no_text hsr] at hpos
        exact absurd hpos (Nat.lt_irrefl 0)
    show ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)) = false
    rw [heq, hmod]; rfl
  case hka_off =>
    -- a keep-alive goes only when one is owed (`PlanFacts.ka_exact`), never with
    -- keep-alives off (`NotBeforeInv.idle_deadlines_exact`)
    intro hf' hka'
    have hka : row.keep_alive_ms = seq.FAR := by
      have e : row'.settings = row.settings := hcore.settings_eq
      change row'.settings.keep_alive_ms = seq.FAR at hka'
      rw [e] at hka'; exact hka'
    have hold := h.ka_off_probes hft hka
    change row'.incarnation.probes_unanswered = 0#u8
    rw [hpost.probes_unanswered_eq]
    cases hidle : row.incarnation.idle with
    | Off => exact hold
    | On =>
      dsimp only
      split
      · rename_i hshape
        exfalso
        have howed := (C.ready.plan_facts.ka_exact hshape.1 hshape.2.1 hshape.2.2).1
        have hno := (C.hNB.idle_deadlines_exact at_ row C.hslot).2.1 hka
        change row.incarnation.keep_alive_owed = conn.KeepAlive.No at hno
        rw [hno] at howed; cases howed
      · exact hold
  case htw_pr =>
    intro htw'
    have htw0 := htw_back htw'
    have hold := h.tw_probes_zero htw0
    change row'.incarnation.probes_unanswered = 0#u8
    rw [hpost.probes_unanswered_eq]
    cases hidle : row.incarnation.idle with
    | Off => exact hold
    | On =>
      dsimp only
      split
      · rename_i hshape
        exact absurd htw0 (C.ready.plan_facts.ka_exact hshape.1 hshape.2.1 hshape.2.2).2
      · exact hold
  case hecn_mark => sorry
  case htw_ho =>
    intro htw
    rcases hpost.first_handoff_cleared_or_kept with e | e
    · exact e
    · exact e.trans (h.tw_no_handoff (htw_back htw))
  case hchal =>
    intro hf'
    obtain ⟨window, count⟩ := h.challenge_sync (hfour_back hf')
    have hch : row'.challenge = row.challenge := hcore.challenge_eq
    have hnow : row'.now = row.now := hcore.now_eq
    rw [hch, hnow]
    exact ⟨window, fun rb k => Nat.le_trans (count rb k)
      (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ _ _)⟩
  case hsyn_sent =>
    -- a SYN-SENT row sends its SYN alone, at ISS (`PlanFlagFacts.synSent_only`, `syn_flags`)
    intro hss'
    have hss := hsynsent_back hss'
    have hss0 : row.incarnation.state = .SynSent := hss
    obtain ⟨htext0, _, hsb⟩ := hflags.synSent_only hss0
    have hfl : s'.built.plan.flags = arrive.SYN := by
      have e := hflags.syn_flags hsb
      rw [hss0] at e; exact e
    obtain ⟨hseq_iss, _, hf0⟩ := hflags.syn_at_iss hsb
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b]; exact hsb
    have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      rw [hfin_b]; exact hf0
    have hz : (0#u64 : U64).val = 0 := rfl
    have hev := hcur.end_val
    rw [hsm, hfm, htext0] at hev
    simp only [↓reduceIte, Bool.false_eq_true] at hev
    rw [hz] at hev
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq_iss
    have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
      congrArg UScalar.val hcore.send_iss_eq
    have hseglen : seg.segLen = 1 := by
      unfold Segment.segLen
      rw [C.hdlen, C.hsyn, C.hfin, hsb, ← hfin_b, hfm, htext0, hz]
      rfl
    have hlen : seg.segLen ≤ row'.send.max.val - row'.send.iss.val := by
      rw [hseglen]
      show 1 ≤ row'.incarnation.send.max.val - row'.incarnation.send.iss.val
      omega
    have hinit : seg.isInitialSyn = true := by
      show (seg.header.flags.syn && !seg.header.flags.ack) = true
      rw [C.hsyn, hack_bit, hsb, hfl]; unfold arrive.SYN; decide
    have hseqI : seg.header.seq = UInt32.ofNat row.send.iss.val := by
      rw [C.hseq, hseq_iss]
    -- the log's SYNs: none before the first, and every one an initial SYN (no segment taken)
    have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss C.hrm0
    have noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto :=
      TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none hEvs noPeer
    refine TcpLayerTopRowsInvPlusSynEmit.synSentFresh_after_sent_syn _ _ _ _ h.syn_sent hcore C.hsent
      (by rw [hfl]; unfold arrive.SYN; decide) (by rw [hfl]; unfold arrive.SYN arrive.ACK; decide) htext0
      (by rw [hrst_bit]; exact hflags.no_rst)
      (List.eq_nil_of_length_eq_zero (by rw [C.hdlen, htext0]; rfl))
      (by omega) ?ourSyn
      (fun e => by
        show row'.incarnation.congestion.recover = row'.incarnation.send.iss
        rw [hcore.send_iss_eq, show row'.incarnation.congestion = row.incarnation.congestion from hcong]
        exact e)
      (fun old hlt' => ?handoff) hss'
    case ourSyn =>
      intro old
      cases hos : ourSyns inc.proto with
      | nil =>
        have noSyn : ∀ u ∈ txs inc.proto, u.seg.isSyn = false := by
          intro u hu
          have h1 := List.filter_eq_nil_iff.mp hos u.seg (List.mem_map.mpr ⟨u, hu, rfl⟩)
          simpa using h1
        exact TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_firstSyn noSyn hinit
          (by show seg.header.seq = _; rw [hseqI, hiss']) hlen
      | cons s0 rest =>
        have hall := TcpLayerTopHandshakeSynSentCrossingArrive.ourSyns_initial_of_noProc _ _ _ _
          hEvs noProc
        have first : ∃ o, (txs inc.proto).find? (·.seg.isInitialSyn) = some o := by
          cases hf : (txs inc.proto).find? (·.seg.isInitialSyn) with
          | some o => exact ⟨o, rfl⟩
          | none =>
            exfalso
            have hmem : s0 ∈ ourSyns inc.proto := by rw [hos]; exact List.mem_cons_self ..
            have hi0 := hall s0 hmem
            unfold ourSyns at hmem
            obtain ⟨hmap, _⟩ := List.mem_filter.mp hmem
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
            have := List.find?_eq_none.mp hf u hu
            exact this hi0
        exact TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_resent old first hiss' hmax_le
          (fun _ _ => hlen)
    case handoff =>
      by_cases hlt : row.send.iss.val < row.send.max.val
      · rcases hpost.first_handoff_cleared_or_kept with e | e
        · exact e
        · exact e.trans (old hlt)
      · have hidle : row.incarnation.send.una = row.incarnation.send.max :=
          UScalar.eq_of_val_eq (by change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hlt; omega)
        exact sent_handoff_cleared _ _ _ _ s'.clock row row' s'.built C.hsent hidle
          (Or.inr (by rw [hfl]; unfold arrive.SYN arrive.FIN; decide))
          (by
            have := congrArg UScalar.val hidle
            change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hlt
            omega)
  case hprobe_sync => sorry
  case hunsent_wnd =>
    -- a SYN-RECEIVED row whose SYN,ACK has not gone sends it (`unsent_syn`), which
    -- moves SND.MAX past ISS
    intro hsr' hmi'
    exfalso
    have hsr := hsr_back hsr'
    have hm1 : row'.incarnation.send.max.val = row'.incarnation.send.iss.val := congrArg UScalar.val hmi'
    have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
      congrArg UScalar.val hcore.send_iss_eq
    have hml : row.incarnation.send.max.val ≤ row'.incarnation.send.max.val := hmax_le
    have hmi0 : row.incarnation.send.max = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    have hni0 : row.incarnation.send.next = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    have hntw : row.incarnation.state ≠ .TimeWait := by
      have hsr2 : row.incarnation.state = .SynReceived := hsr
      rw [hsr2]; intro e; cases e
    have hsb := C.ready.unsent_syn hni0 hmi0 hntw
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b]; exact hsb
    obtain ⟨htext, hshape⟩ := hplan_sr hsr
    obtain ⟨hseq, _, hf0⟩ := hshape hsm
    have hev := hcur.end_val
    rw [hsm, hf0, htext] at hev
    simp only [↓reduceIte] at hev
    have hz : (0#u64 : U64).val = 0 := rfl
    rw [hz] at hev
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq
    omega
  case hawaited_our =>
    intro hsr' _ _ hold
    have hsr := hsr_back hsr'
    refine TcpLayerTopRowReadsAwaited.ourSynIss_snoc_synAck hold hiss' hmax_le (hno_init hsr) ?_
    intro hs _
    have hseglen : seg.segLen = s'.built.plan.text.val +
        (if ((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if ((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) := by
      unfold Segment.segLen
      rw [C.hdlen, C.hsyn, C.hfin, hsyn_b, hfin_b]
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b, ← C.hsyn]; exact hs
    have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      cases hf : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
      · rfl
      · exact absurd hsr' (hleaves hf)
    obtain ⟨htext, hshape⟩ := hplan_sr hsr
    obtain ⟨hseq, _, _⟩ := hshape hsm
    have hev := hcur.end_val
    rw [hsm, hfm, htext] at hev
    rw [hseglen, hsm, hfm, htext]
    simp only [↓reduceIte] at hev ⊢
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq
    show (0#u64 : U64).val + 1 + 0 ≤ row'.incarnation.send.max.val - row'.incarnation.send.iss.val
    rw [hcore.send_iss_eq]
    have hz : (0#u64 : U64).val = 0 := rfl
    rw [hz] at hev ⊢
    omega
  case hreopen_from_tw_sr =>
    intro hsr'
    have hsr0 := hsr_back hsr'
    have hre := hpost.reopen_eq
    cases hb : s'.built.plan.flags.val.testBit 0
    · rw [hfin_b, hb] at hre
      simp only [Bool.false_eq_true, ↓reduceIte] at hre
      rw [hre]
    · exfalso
      have e := hpost.state_eq
      rw [hfin_b, hb] at e
      have hsr0' : row.incarnation.state = .SynReceived := hsr0
      simp only [↓reduceIte, hsr0'] at e
      have : row'.incarnation.state = .SynReceived := hsr'
      rw [this] at e; cases e
  case hfin_ack =>
    intro hf' hntw' hrfin hrun
    by_cases hackf : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact absurd (hpost.ack_set hackf).2.2.1 hrun
    · have hz : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp hackf
      obtain ⟨howed, _, htimer, _, _⟩ := hpost.ack_clear hz
      have hfin_eq : row'.recv.fin = row.recv.fin := hcore.recv_fin_eq
      have : row.ack_owed = true :=
        h.fin_ack_owed (hfour_back hf') (fun e => hntw' (by
          rcases hcore.state_step with e' | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
          · exact e'.trans e
          all_goals (have e2 : row.incarnation.state = .TimeWait := e; rw [e2] at e1; cases e1)))
          (hfin_eq ▸ hrfin) (htimer ▸ hrun)
      show row'.incarnation.ack_owed = true
      rw [howed]; exact this
  case hawaited_fresh =>
    -- a SYN-RECEIVED row sends no text: the send keeps the timestamp byte count and its clock
    -- (`sent_noText_fields`), adds no data octet and no timestamp state, and an ACK it carries
    -- acknowledges RCV.NXT
    intro hsr' hpo' haw' hst' hoff'
    have hsr := hsr_back hsr'
    rw [TcpLayerTopRowsInvPlusSynEmit.appendOwn_sent_proto] at hpo' ⊢
    have hpo : passiveOpen inc.proto = false := by
      unfold passiveOpen at hpo' ⊢
      rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent] at hpo'
      exact hpo'
    have haw : row.incarnation.send_cold.crossing = .Awaited := by
      rw [← hcore.send_cold_crossing_eq]; exact haw'
    have hst : row.agreed.stamps = .Off := by
      change row'.incarnation.agreed.stamps = _ at hst'
      rw [hcore.agreed_eq] at hst'; exact hst'
    have hoff : TcpLayerUser.connSynTimestampOffer row = true := by
      have e1 : row'.send_cold.active_ts_offer = row.send_cold.active_ts_offer :=
        hcore.send_cold_active_ts_offer_eq
      have e2 : row'.settings = row.settings := hcore.settings_eq
      unfold TcpLayerUser.connSynTimestampOffer at hoff' ⊢
      rw [e1] at hoff'
      rw [show row'.offer_timestamps = row.offer_timestamps from congrArg conn.Settings.offer_timestamps e2]
        at hoff'
      exact hoff'
    obtain ⟨hlas, hnext, hbytes, hts, hat, htsS, hours⟩ := h.awaited_fresh hsr hpo haw hst hoff
    have hpl0 := (h.syn_recv_fresh hsr).prev_loss_zero
    have ht0 := hflags.synRecv_no_text hsr
    have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent ht0 hpl0
    have hrn : row'.incarnation.recv.next = row.incarnation.recv.next := hcore.recv_next_eq
    have hirs : row'.incarnation.recv.irs = row.incarnation.recv.irs := hcore.recv_irs_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show row'.incarnation.last_ack_sent = row'.incarnation.recv.next
      by_cases hackf : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
      · rw [(hpost.ack_set hackf).2.1, hrn]
      · have hz := Classical.not_not.mp hackf
        rw [(hpost.ack_clear hz).2.1, hrn]; exact hlas
    · show row'.incarnation.recv.next.val = row'.incarnation.recv.irs.val + 1
      rw [hrn, hirs]; exact hnext
    · exact TcpLayerTopRowsInvPlusSynEmit.bytesSent_snoc_sent_zero
        (List.eq_nil_of_length_eq_zero (by rw [C.hdlen, ht0]; rfl)) hbytes
    · show row'.incarnation.send_cold.ts_bytes.val < _
      rw [nt.2.2.2.1]; exact hts
    · show row'.incarnation.send_cold.ts_bytes_at.val ≤ row'.now.val
      rw [nt.2.2.2.2.1, show row'.now = row.now from hcore.now_eq]; exact hat
    · show tsState inc.agreed _ = none
      rw [TcpLayerTopTimersSendRfc.tsState_snoc_sent, htsS]; rfl
    · rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append, hours]; simp
  case hsynrecv_max =>
    intro hsr'
    have hsr := hsr_back hsr'
    exact TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent h.synrecv_max hcur hcore
      (hplan_sr hsr).1 (fun hs => ((hplan_sr hsr).2 hs).1) C.ready.plan_facts.seq_le_max hleaves hsr'
  case hsyn_unseen =>
    -- while the SYN is unacknowledged no text goes, and a send without text marks no probe
    intro hntw' hf' hu'
    have hu : row.send.una = row.send.iss := by rw [← huna', ← hiss']; exact hu'
    have hntw0 : row.state ≠ .TimeWait := fun htw0 => hntw' (by
      change row'.incarnation.state = .TimeWait
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans htw0
      all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1))
    have old := h.syn_unseen hntw0 hft hu
    have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
      intro hl
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h0 : (0#u64 : U64).val = 0 := rfl
      have hpos : 0 < s'.built.plan.text.val := by omega
      obtain ⟨_, h2, _⟩ := C.hspan hpos
      have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
      omega
    have hz : s'.built.plan.text = 0#u64 ∧ row.send_cold.prev_loss_end = 0#u64 := by
      rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
      · exact ⟨(hflags.synSent_only e).1, (h.syn_sent e).prev_loss_zero⟩
      · exact ⟨hflags.synRecv_no_text e, (h.syn_recv_fresh e).prev_loss_zero⟩
      · exact ⟨text0 (C.hrm0.syn_unacked_no_text hft hu e),
          (h.fw1_syn_cong (Or.inl e) hu).1.prev_loss_zero⟩
      · exact ⟨text0 (h.closing_no_text e hu), (h.fw1_syn_cong (Or.inr e) hu).1.prev_loss_zero⟩
    have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent hz.1 hz.2
    show row'.incarnation.retrans.probe_seen = false
    rw [nt.1]; exact old
  case hshift_off =>
    intro hf' hns' hoff'
    have hag := hag'
    have hns : row.state ≠ .SynSent := fun e => hns' (by
      rcases hcore.state_step with e' | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e'.trans e
      all_goals (have e2 : row.incarnation.state = .SynSent := e; rw [e2] at e1; cases e1))
    show row'.incarnation.agreed.send_shift.val = 0
    rw [show row'.incarnation.agreed = row.incarnation.agreed from hag]
    exact h.shift_off (hfour_back hf') hns (by
      have : row'.incarnation.agreed.scaling = .Off := hoff'
      rw [show row'.incarnation.agreed = row.incarnation.agreed from hag] at this; exact this)
  case hclosing_no_text =>
    intro hcl hu
    have hlen : row'.send_buffer.len = row.send_buffer.len := by rw [hcore.send_buffer_eq]
    rw [hlen]
    exact h.closing_no_text (hclosing_back hcl) (by rw [← huna', ← hiss']; exact hu)
  case hrecv_fin_state =>
    have hfin_eq : row'.recv.fin = row.recv.fin := hcore.recv_fin_eq
    refine ⟨fun hcw' => ?_, fun hfw' => ?_⟩
    · have hcw : row.state = .CloseWait := by
        change row'.incarnation.state = .CloseWait at hcw'
        rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
        · exact e.symm.trans hcw'
        all_goals (rw [e] at hcw'; cases hcw')
      rw [hfin_eq]; exact h.recv_fin_state.1 hcw
    · rw [hfin_eq]
      change row'.incarnation.state = .FinWait1 at hfw'
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e⟩
      · exact h.recv_fin_state.2 (e.symm.trans hfw')
      · exact hsr_rfin e1
      · exact C.hRowsP.1.est_recv_fin at_ row C.hslot e1
      · rw [e] at hfw'; cases hfw'
  case hfin_past_iss =>
    intro hf' at' hs'
    have hfe := hpost.fin_eq
    cases hb : s'.built.plan.flags.val.testBit 0
    · rw [hfin_b, hb] at hfe
      simp only [Bool.false_eq_true, ↓reduceIte] at hfe
      have hs0 : row.send.fin = conn.Fin.Sent at' := by
        change row'.incarnation.send.fin = _ at hs'; rw [hfe] at hs'; exact hs'
      obtain ⟨h1, h2⟩ := h.fin_past_iss hft at' hs0
      rw [hiss']
      exact ⟨h1, Nat.lt_of_lt_of_le h2 hmax_le⟩
    · rw [hfin_b, hb] at hfe
      simp only [↓reduceIte] at hfe
      have hs2 : row'.incarnation.send.fin = conn.Fin.Sent at' := hs'
      rw [hfe] at hs2
      have hat := conn.Fin.Sent.inj hs2
      subst hat
      have hsq := C.ready.plan_facts.seq_le_max
      have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      change row.incarnation.send.max.val < seq.LIMIT.val at hmax_lt
      have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
        have := end1.hBounds
        have hev := hcur.end_val
        have : end1.val < 2 ^ 64 := end1.hBounds
        split_ifs at hev <;> omega
      have hval : (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)) : U64).val =
          s'.built.plan.seq.val + s'.built.plan.text.val := by
        change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt64
      rw [hval]
      have hmax' : end1.val ≤ row'.send.max.val := by
        show end1.val ≤ row'.incarnation.send.max.val
        rw [hcur.max_val]; omega
      have hev := hcur.end_val
      rw [hfin_b, hb] at hev
      simp only [↓reduceIte] at hev
      refine ⟨?_, by omega⟩
      rw [hiss']
      obtain ⟨hnone, _, huna_seq, _, _⟩ := C.hfinOk hb
      cases hf0 : row.incarnation.send.fin with
      | None => exact absurd hf0 hnone
      | Queued =>
        obtain ⟨hseq, hne⟩ := hflags.fin_queued_at_next hb hf0
        have hne' : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
          fun e => hne (UScalar.eq_of_val_eq e)
        have := congrArg UScalar.val hseq
        show row.incarnation.send.iss.val < _
        omega
      | Sent at0 =>
        rcases hflags.fin_sent_fresh hb at0 hf0 with e | ⟨hseq, hne⟩
        · have h1 : row.incarnation.send.iss.val < at0.val := (h.fin_past_iss hft at0 hf0).1
          show row.incarnation.send.iss.val < _
          omega
        · have hne' : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
            fun e => hne (UScalar.eq_of_val_eq e)
          have := congrArg UScalar.val hseq
          show row.incarnation.send.iss.val < _
          omega
  case hfast_una_le =>
    intro hf' hfast
    rw [hcong] at hfast ⊢; rw [huna']
    exact h.fast_una_le (hfour_back hf') hfast
  case hcwnd_le =>
    intro hf'
    rw [hcong]
    exact h.cwnd_le_largest (hfour_back hf')
  case hfast_recover_lt_ru =>
    intro hf' hon hfast
    rw [hcong] at hfast ⊢
    have hru : row'.ecn.reduced_until = row.ecn.reduced_until := hpost.ecn_reduced_eq
    rw [hru]
    exact h.fast_recover_lt_ru (hfour_back hf') (by rw [← hag']; exact hon) hfast
  case hiss_guard => sorry
  case hsst =>
    intro hss hr hu
    rw [hcong] at hr ⊢
    exact h.syn_sent_timeout (hsynsent_back hss) hr (by rw [← huna', ← hiss']; exact hu)
  case hmss_pos =>
    intro hf'
    rw [hcong]
    exact h.mss_pos (hfour_back hf')
  case hseat =>
    intro st' hm' due'
    exfalso
    apply C.ready.syn_seated
    have hiss_max : row.send.iss.val ≤ row.send.max.val := by
      show row.incarnation.send.iss.val ≤ row.incarnation.send.max.val; omega
    refine ⟨?_, ?_, ?_⟩
    · have : row'.incarnation.isn = row.incarnation.isn := hcore.isn_eq
      rw [← this]; exact due'
    · rcases st' with e | e
      · exact Or.inl (hsynsent_back e)
      · exact Or.inr (hsr_back e)
    · apply UScalar.eq_of_val_eq
      have h1 : row'.send.max.val = row'.send.iss.val := congrArg UScalar.val hm'
      have h2 : row'.send.iss = row.send.iss := hiss'
      rw [h2] at h1
      show row.incarnation.send.max.val = row.incarnation.send.iss.val
      have := hmax_le
      change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val at this
      change row'.incarnation.send.max.val = row.incarnation.send.iss.val at h1
      omega
  case hcong_keep =>
    -- a SYN-RECEIVED row sends no text; with no previous loss end (`SynRecvFresh`) the send
    -- keeps it (`sent_noText_fields`)
    intro hsr'
    have hsr := hsr_back hsr'
    have hpl0 := (h.syn_recv_fresh hsr).prev_loss_zero
    have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent
      (hflags.synRecv_no_text hsr) hpl0
    exact ⟨by rw [hcong], nt.2.2.2.2.2, by rw [hcong]⟩
  case hfw1_keep =>
    -- a FIN-WAIT-1 or CLOSING row at SND.UNA = ISS was FIN-WAIT-1, CLOSING or SYN-RECEIVED
    -- (`RowsInv.syn_una_iss_sync`; SYN-SENT sends no FIN); no text goes before the SYN is
    -- acknowledged, so the congestion state and the zero previous loss end stay
    intro hfw' hu'
    have hu : row.send.una = row.send.iss := by rw [← huna', ← hiss']; exact hu'
    have hstate : row.state = .FinWait1 ∨ row.state = .Closing ∨ row.state = .SynReceived := by
      rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
      · exfalso
        have e0 : row.incarnation.state = .SynSent := e
        have hst := hst_nofin (hflags.synSent_only e0).2.1
        have : row'.incarnation.state = .SynSent := hst.trans e0
        rcases hfw' with f | f <;>
          (change row'.incarnation.state = _ at f; rw [this] at f; cases f)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    have hns : row.incarnation.state ≠ .SynSent := by
      rcases hstate with e | e | e <;> (change row.incarnation.state = _ at e; rw [e]; intro c; cases c)
    have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
      intro hl
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h0 : (0#u64 : U64).val = 0 := rfl
      have hpos : 0 < s'.built.plan.text.val := by omega
      obtain ⟨_, h2, _⟩ := C.hspan hpos
      have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
      omega
    have hz : s'.built.plan.text = 0#u64 ∧ row.send_cold.prev_loss_end = 0#u64 := by
      rcases hstate with e | e | e
      · exact ⟨text0 (C.hrm0.syn_unacked_no_text hft hu e),
          (h.fw1_syn_cong (Or.inl e) hu).1.prev_loss_zero⟩
      · exact ⟨text0 (h.closing_no_text e hu), (h.fw1_syn_cong (Or.inr e) hu).1.prev_loss_zero⟩
      · exact ⟨hflags.synRecv_no_text e, (h.syn_recv_fresh e).prev_loss_zero⟩
    have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent hz.1 hz.2
    have hack4 := hflags.ack_unless_synSent hns
    have hsyn_next : s'.built.plan.flags.val.testBit 1 = true →
        row.incarnation.send.next = row.incarnation.send.iss := fun hb =>
      (hflags.syn_only_at_unacked hb).resolve_left hns
    refine ⟨hstate, hu, hcong, nt.2.2.2.2.2, ?_, ?_, ?_⟩
    · show (seg.header.flags.syn && !seg.header.flags.ack) = false
      rw [hack_bit, hack4]; simp
    · intro hs
      exact hsyn_next (by rw [← C.hsyn]; exact hs)
    · intro hn'
      have hnv : row'.incarnation.send.next.val = row'.incarnation.send.iss.val := congrArg UScalar.val hn'
      have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
        congrArg UScalar.val hcore.send_iss_eq
      have hnx := hcur.next_val
      have hnle : row.incarnation.send.next.val ≤ row'.incarnation.send.next.val := by
        rw [hnx]; split <;> omega
      have hn0 : row.incarnation.send.next = row.incarnation.send.iss :=
        UScalar.eq_of_val_eq (by omega)
      refine ⟨hn0, ?_⟩
      show seg.header.flags.syn = false
      rw [C.hsyn]
      cases hb : s'.built.plan.flags.val.testBit 1
      · rfl
      · exfalso
        obtain ⟨hseq, htx0, hf0⟩ := hflags.syn_at_iss hb
        have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
          rw [hsyn_b]; exact hb
        have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
          rw [hfin_b]; exact hf0
        have hz0 : (0#u64 : U64).val = 0 := rfl
        have hev := hcur.end_val
        rw [hsm, hfm, htx0] at hev
        simp only [↓reduceIte, Bool.false_eq_true] at hev
        rw [hz0] at hev
        have hsv := congrArg UScalar.val hseq
        have hne : end1 ≠ s'.built.plan.seq := fun e => by
          have := congrArg UScalar.val e; omega
        simp only [hne, ↓reduceIte] at hnx
        omega
  case hrto =>
    intro hf' hhold' hflight'
    have hhold : row.ecn.timer_hold = false := by
      have e : row'.ecn.timer_hold = row.ecn.timer_hold := hpost.ecn_hold_kept
      rw [← e]; exact hhold'
    have hu : row'.send.una.val = row.send.una.val := by rw [huna']
    have owed : (0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∨
        row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 row.rtt.rto.val := by
      by_cases hfl : row.send.una.val < row.send.max.val
      · rcases h.rto_armed hft hhold hfl with a | a
        · exact Or.inr (Or.inl a)
        · right; right; rw [← C.hnow]; exact a
      · left
        apply hcur.end_ne.mp
        intro heq
        have hm := hcur.max_val
        rw [heq] at hm
        have hsq := C.ready.plan_facts.seq_le_max
        change row'.incarnation.send.una.val < row'.incarnation.send.max.val at hflight'
        change ¬ row.incarnation.send.una.val < row.incarnation.send.max.val at hfl
        change row'.incarnation.send.una.val = row.incarnation.send.una.val at hu
        omega
    obtain ⟨_, _, hrtt, hres⟩ := TcpLayerTopTimersBurstSent.sent_retransmit_armed _ _ _ _ s'.clock row row'
      s'.built C.ready.rto_ge owed C.hsent
    have hnow' : row'.now = s'.clock := hcore.now_eq.trans C.hnow
    rcases hres with a | a | ⟨hh, _⟩
    · exact Or.inl a
    · right; rw [hnow']; exact a
    · rw [hhold] at hh; cases hh

end Emit

end TcpLayerTopRowEmitRecords
