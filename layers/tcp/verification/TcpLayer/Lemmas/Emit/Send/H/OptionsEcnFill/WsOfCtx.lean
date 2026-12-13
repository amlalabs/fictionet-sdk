import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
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
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.H.OptionsEcnFill.EcnSetupOfCtx
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Row.EmitRecords.Unsent
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Tos
import TcpLayer.Lemmas.TsSynAckPrefix
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendHOptionsEcnFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

section Ctx

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

theorem newData_iff (pos : 0 < s'.built.plan.text.val) :
    newData inc.agreed inc.proto seg = true ↔
      row.send.max.val < min (s'.built.plan.seq.val + s'.built.plan.text.val) seq.FAR.val := by
  have sl := C.ready.plan_facts.seq_le_max
  change s'.built.plan.seq.val ≤ row.send.max.val at sl
  have maxFar : row.send.max.val < seq.FAR.val :=
    Nat.lt_trans C.ready.max_lt (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  rw [TcpLayerTopTimersRowEmitActive.newData_iff_newOctets_pos, newCount C]
  omega

end Ctx

section Clauses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-- RFC 3168 sections 6.1.1, 6.1.5, 6.1.6: ECT only on new, non-probe data of a connection
that may mark. -/
theorem ect_of_ctx :
    (emitTx s' row inc hd out' seg).ect = true →
      keepAliveForm (sndState inc.agreed inc.proto) (emitTx s' row inc hd out' seg).seg = false ∧
        (emitTx s' row inc hd out' seg).seg.header.flags.syn = false ∧
          (emitTx s' row inc hd out' seg).seg.data ≠ [] ∧
            (∀ i < List.length (emitTx s' row inc hd out' seg).seg.data,
                sentBefore inc.agreed inc.proto ((emitTx s' row inc hd out' seg).seg.firstDataSeq + UInt32.ofNat i) =
                  false) ∧
              isProbe inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = false ∧
                ecnMayMark inc.proto = true := by
  dsimp only [emitTx]
  intro hect
  obtain ⟨s0, now0, prep⟩ := C.hprep
  obtain ⟨tos, tosRun, tosEq⟩ :=
    TcpLayerTopTimersRowEmitResidual.prepare_row_tx_tos now0 hd at_ row C.hRows prep C.hsel C.hslot
  rw [tosEq] at hect
  have h2 := TcpLayerTopTimersRowEmitActive.tx_tos_ect_zero_of_ect _ _ _ _ row _ _ _ tos tosRun hect
  obtain ⟨hecn_on, hno_sr, ht_pos, hseq_ge, hwin_pos⟩ :=
    (TcpLayerTopTimersRowEmitActive.tx_tos_ect_iff _ _ _ _ row _ _ _ tos tosRun).mp h2
  have hsyn_f : s'.built.plan.flags.val.testBit 1 = false := by
    have hv := congrArg UScalar.val hno_sr
    rw [UScalar.val_and, UScalar.val_or] at hv
    have hsr : (arrive.SYN : U8).val ||| (arrive.RST : U8).val = 6 := by simp [arrive.SYN_eq, arrive.RST_eq]
    have h0v : (0#u8 : U8).val = 0 := rfl
    rw [hsr, h0v] at hv
    have htb := congrArg (fun n => Nat.testBit n 1) hv
    simp only [Nat.testBit_and] at htb
    have h6 : (6 : Nat).testBit 1 = true := by decide
    have h0 : (0 : Nat).testBit 1 = false := by decide
    rw [h6, Bool.and_true, h0] at htb
    exact htb
  have hnsyn : seg.header.flags.syn = false := C.hsyn.trans hsyn_f
  have sl := C.ready.plan_facts.seq_le_max
  have hcount := newCount C
  have hnew : newData inc.agreed inc.proto seg = true := by
    rw [TcpLayerTopTimersRowEmitActive.newData_iff_newOctets_pos, hcount]
    change row.send.max.val ≤ s'.built.plan.seq.val at hseq_ge
    omega
  have hka : keepAliveForm (sndState inc.agreed inc.proto) seg = false := by
    unfold newData at hnew
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnew
    exact hnew.1.2
  have hfds : seg.firstDataSeq = UInt32.ofNat s'.built.plan.seq.val := by
    unfold Segment.firstDataSeq; rw [C.hseq, hnsyn]; simp
  refine ⟨hka, hnsyn, nonempty C ht_pos, ?_, ?_, ?_⟩
  · intro i hi
    rw [C.hdlen] at hi
    have hadd : seg.firstDataSeq + UInt32.ofNat i = UInt32.ofNat (s'.built.plan.seq.val + i) := by
      rw [hfds]; apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      exact (Nat.add_mod _ _ _).symm
    have hts := textStart_le C ht_pos
    have hb := (C.hspan ht_pos).2.1
    have hu := iss_lt_una C ht_pos
    have fl := flight C
    have tl := text_le C
    change row.send.max.val ≤ s'.built.plan.seq.val at hseq_ge
    change s'.built.plan.seq.val ≤ row.send.max.val at sl
    change s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.send.una.val + row.send_buffer.len.val at hb
    rw [hadd, C.hrm0.sent_before C.hft (s'.built.plan.seq.val + i) (by omega)
      (by unfold textStart; omega)]
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  · apply Bool.eq_false_iff.mpr
    intro hp
    have h0 := (probe_iff C ht_pos).mp hp
    change 0 < row.send.window.val at hwin_pos
    omega
  · have hnss : row.state ≠ .SynSent := by
      intro h
      rw [(C.hff.synSent_only h).1] at ht_pos
      exact absurd ht_pos (by decide)
    have hnsr : row.state ≠ .SynReceived := by
      intro h
      rw [C.hff.synRecv_no_text h] at ht_pos
      exact absurd ht_pos (by decide)
    exact C.hreads.ecn_may_mark C.hft hnss
      (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hnsr) hecn_on

/-- RFC 3168 section 6.1.6: no CWR on a window probe. -/
theorem cwrProbe_of_ctx :
    (emitTx s' row inc hd out' seg).seg.header.flags.cwr = true →
      isProbe inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = false := by
  dsimp only [emitTx]
  intro hcwr_t
  obtain ⟨_, _, _, _, _, _, hcwr, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (TcpLayerTopEmitSendPlanNoHigh.high_bits C).1 (TcpLayerTopEmitSendPlanNoHigh.high_bits C).2.1 (TcpLayerTopEmitSendPlanNoHigh.high_bits C).2.2 C.hwr C.hencs
  rw [hcwr] at hcwr_t
  cases hs : s'.built.plan.flags.val.testBit 1 with
  | true =>
    have ht0 : s'.built.plan.text.val = 0 := by
      rw [(C.hff.syn_at_iss hs).2.1]; rfl
    have hnil : seg.data = [] := List.eq_nil_of_length_eq_zero (C.hdlen.trans ht0)
    unfold isProbe
    simp [hnil]
  | false =>
    rw [hs] at hcwr_t
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcwr_t
    have ht_pos := hcwr_t.1.1.2
    have hwin_pos := hcwr_t.2
    apply Bool.eq_false_iff.mpr
    intro hp
    have h0 := (probe_iff C ht_pos).mp hp
    change 0 < row.send.window.val at hwin_pos
    omega

/-- RFC 3168 section 6.1.2: CWR on the first new data after a reduction. -/
theorem cwrPending_of_ctx :
    ectEver inc.proto = true →
      cwrPending inc.agreed inc.proto = true →
        (emitTx s' row inc hd out' seg).seg.header.flags.syn = false →
          newData inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = true →
            isProbe inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = false →
              (emitTx s' row inc hd out' seg).seg.header.flags.cwr = true := by
  dsimp only [emitTx]
  intro hect_ev hcwr_p hnsyn hnew hnp
  obtain ⟨_, _, _, _, _, _, hcwr, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (TcpLayerTopEmitSendPlanNoHigh.high_bits C).1 (TcpLayerTopEmitSendPlanNoHigh.high_bits C).2.1 (TcpLayerTopEmitSendPlanNoHigh.high_bits C).2.2 C.hwr C.hencs
  obtain ⟨hect0, _, _, _, hcwr1, _, _⟩ := C.hrm0.ecn_sync C.hft
  have hon : row.agreed.ecn = .On := hect0 hect_ev
  have hcwr_ow : row.ecn.cwr_owed = true := hcwr1 hcwr_p
  have ht_pos : 0 < s'.built.plan.text.val := by
    by_contra h0
    have hd0 : seg.data.length = 0 := by rw [C.hdlen]; omega
    unfold newData at hnew; rw [hd0] at hnew; simp at hnew
  have hwin_pos : 0 < row.send.window.val := by
    by_contra h0
    have hp := (probe_iff C ht_pos).mpr (by omega)
    rw [hp] at hnp; cases hnp
  have hgt_max := (newData_iff C ht_pos).mp hnew
  have hsyn_f : s'.built.plan.flags.val.testBit 1 = false := C.hsyn.symm.trans hnsyn
  rw [hcwr, hsyn_f]
  have hon' : row.incarnation.agreed.ecn = .On := hon
  have hcwr_ow' : row.incarnation.ecn.cwr_owed = true := hcwr_ow
  simp [hon', hcwr_ow', ht_pos, hgt_max, hwin_pos, TcpLayerTopTimersRowEmitActive.ecnIsOn]

end Clauses

section Ws

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-- RFC 7323 section 2.2: Window Scale only on a SYN, on a `<SYN,ACK>` only answering the
peer's initial SYN that offered it, carrying the local shift. -/
theorem ws_of_ctx :
    ∀ c ∈ (emitTx s' row inc hd out' seg).seg.wsValues,
      (emitTx s' row inc hd out' seg).seg.header.flags.syn = true ∧
        ((emitTx s' row inc hd out' seg).seg.header.flags.ack = true →
            (peerInitialSynHas inc.proto fun o => !o.wsValues.isEmpty) = true) ∧
          c = (tcpLocalConfigOf config.receive_bytes deviceMtu key).rcvShiftWanted ∧
            (tcpLocalConfigOf config.receive_bytes deviceMtu key).rcvShiftWanted ≤ maxShift := by
  dsimp only [emitTx]
  intro c hc
  obtain ⟨_, hws, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (TcpLayerTopEmitSendPlanNoHigh.high_bits C).1 (TcpLayerTopEmitSendPlanNoHigh.high_bits C).2.1 (TcpLayerTopEmitSendPlanNoHigh.high_bits C).2.2 C.hwr C.hencs
  rw [hws] at hc
  cases hcond : (s'.built.plan.flags.val.testBit 1 && (!s'.built.plan.flags.val.testBit 4 ||
      TcpLayerTopTimersRowEmitActive.scalingIsOn row.incarnation.agreed.scaling)) with
  | false => rw [hcond] at hc; simp at hc
  | true =>
    rw [hcond] at hc; simp only [↓reduceIte, List.mem_singleton] at hc; subst hc
    obtain ⟨hs, hrest⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hshift := C.hRows.receive_shift_sync at_ row C.hslot C.hft
    have hle := shift_le C
    -- outside SYN-SENT the SYN is a `<SYN,ACK>` and carries Window Scale only with scaling on
    have synAck (hns : row.incarnation.state ≠ .SynSent) :
        s'.built.plan.flags.val.testBit 4 = true ∧ row.incarnation.agreed.scaling = .On := by
      have hfl := C.hff.syn_flags hs
      have hflags : s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
        rw [hfl]; cases h0 : row.incarnation.state <;> simp_all
      have ha : s'.built.plan.flags.val.testBit 4 = true := by
        rw [hflags, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      rw [ha] at hrest
      simp only [Bool.not_true, Bool.false_or] at hrest
      refine ⟨ha, ?_⟩
      cases hsc : row.incarnation.agreed.scaling with
      | On => rfl
      | Off => rw [hsc] at hrest; simp [TcpLayerTopTimersRowEmitActive.scalingIsOn] at hrest
    have hval : row.incarnation.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val := by
      change row.agreed.receive_shift.val = _
      rw [hshift]
      by_cases hss : row.incarnation.state = .SynSent
      · change (match row.incarnation.state, row.incarnation.agreed.scaling with
          | .SynSent, _ => tcpShiftFor config.receive_bytes.val
          | _, .On => tcpShiftFor config.receive_bytes.val
          | _, .Off => 0) = _
        rw [hss]
      · have hon := (synAck hss).2
        change (match row.incarnation.state, row.incarnation.agreed.scaling with
          | .SynSent, _ => tcpShiftFor config.receive_bytes.val
          | _, .On => tcpShiftFor config.receive_bytes.val
          | _, .Off => 0) = _
        rw [hon]
        cases row.incarnation.state <;> rfl
    refine ⟨C.hsyn.trans hs, ?_, hval, ?_⟩
    · intro hack
      have ha : s'.built.plan.flags.val.testBit 4 = true := C.hack_bit.symm.trans hack
      have hns : row.incarnation.state ≠ .SynSent := by
        intro h0
        have hfl := C.hff.syn_flags hs
        rw [h0] at hfl
        rw [hfl] at ha
        revert ha; rewrite [arrive.SYN_eq]; decide
      have hon := (synAck hns).2
      have hwo := (C.hrm0.agreed_scaling_sync C.hft hns).1.mp hon
      unfold peerInitialSynHas
      cases hpi : peerInitialSyn inc.proto with
      | some s0 =>
        simp only
        rwa [TcpLayerTopPeerWsOffered.peerWsOffered_of_peerInitialSyn hpi] at hwo
      | none =>
        exfalso
        -- crossing SYNs have a processed initial SYN of the peer
        have hcross : crossingSyns inc.proto = false := by
          cases hc : crossingSyns inc.proto
          · rfl
          · obtain ⟨s0, hs0⟩ := TcpLayerTopPeerWsOffered.peerInitialSyn_of_crossing hc
            rw [hpi] at hs0
            cases hs0
        -- our SYN is unacknowledged: a SYN goes at SND.NXT = ISS outside SYN-SENT
        have hnext : row.incarnation.send.next = row.incarnation.send.iss :=
          (C.hff.syn_only_at_unacked hs).resolve_left hns
        have hune := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
        have hiu := C.ready.iss_una
        have huna : row.send.una = row.send.iss := by
          apply UScalar.eq_of_val_eq
          have hv := congrArg UScalar.val hnext
          change row.send.next.val = row.send.iss.val at hv
          omega
        obtain ⟨net0, -, -, het0⟩ :=
          (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
            (by rw [C.hcs_nm]; simp)
        have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net0 0
            inc.agreed inc.proto := het0.2.2.2.2.1
        have hEvs : ∀ pe ∈ withPrefix inc.proto,
            EventOk net0 (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed pe := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := hvalid
          exact hevok
        by_cases hnil : ourSyns inc.proto = []
        · -- no SYN of ours yet: SYN-RECEIVED, whose only peer SYN is the peer's initial SYN,
          -- and there is none
          have hnsync : phase inc.agreed inc.proto ≠ .synchronized := fun h =>
            TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvalid
              C.hrm0.not_ended h hnil
          have hphS : phase inc.agreed inc.proto = .synReceived := by
            have hph := C.hrm0.phase_eq
            rw [hph] at hnsync ⊢
            have hft := C.hft
            unfold rowPhase at hnsync ⊢
            cases hst : row.state <;> simp only [hst] at hnsync hft hns ⊢ <;>
              simp_all [HasFourTuple]
          have hfin := TcpLayerTopRowEmitRecords.ourFinSeq_none_of_phase_synReceived hphS
          rw [TcpLayerTopRowEmitRecords.peerSyns_unsent hEvs hnil hfin, hpi] at hwo
          cases hwo
        · -- every SYN of ours is a SYN,ACK carrying Window Scale, scaling being on
          -- (`syn_unacked_syn_acks`); the first one met the send rule on its prefix, which then
          -- held the peer's initial SYN
          obtain ⟨s1, hs1⟩ := List.exists_mem_of_ne_nil _ hnil
          obtain ⟨hsa1, hws1⟩ := C.hrm0.syn_unacked_syn_acks C.hft huna hns hcross s1 hs1
          have hne1 : s1.wsValues ≠ [] := by
            intro hnil1
            have hoff := hon.symm.trans (hws1.mp (by rw [hnil1]; rfl))
            cases hoff
          obtain ⟨l0, r0, x, hsplit, hxs⟩ := TcpLayerTopTsSynAckPrefix.sent_of_mem_ourSyns hs1
          have hmem : (l0, Event.sent x) ∈ withPrefix inc.proto := by
            rw [hsplit]; exact TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid l0 r0 _
          have hok : SendOk net0 (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed l0 x :=
            (hEvs _ hmem).2.2.2.2.2.2
          obtain ⟨-, hrules, -⟩ := hok
          obtain ⟨-, -, -, -, -, -, -, -, hwsR, -⟩ := hrules
          obtain ⟨c1, hc1⟩ := List.exists_mem_of_ne_nil _ hne1
          have hack1 : x.seg.header.flags.ack = true := by
            rw [hxs]; unfold Segment.isSynAck at hsa1; exact ((Bool.and_eq_true _ _).mp hsa1).2
          have hpre := (hwsR c1 (by rw [hxs]; exact hc1)).2.1 hack1
          have hall := TcpLayerTopTsSynAckPrefix.peerInitialSynHas_append (q := Event.sent x :: r0) hpre
          rw [← hsplit] at hall
          unfold peerInitialSynHas at hall
          rw [hpi] at hall
          cases hall
    · change tcpShiftFor config.receive_bytes.val ≤ 14
      rw [← hval]
      exact hle

end Ws
end TcpLayerTopEmitSendHOptionsEcnFill
