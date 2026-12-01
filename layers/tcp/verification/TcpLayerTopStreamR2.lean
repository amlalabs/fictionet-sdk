import TcpLayerTopStreamResendGate
import TcpLayerTopRowEmitRecordsRecoveryOrigin
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickRtoCond
import TcpLayerTopDataArriveRfcCoreEndpoint

/-! # TcpLayerTopStreamR2: R2 is not reached at a stream send

A stream send of SND.UNA with data outstanding passed `check_retrans_r1_r2` at the prepared clock
(`TcpLayerTopStreamResendGate.prepare_resend_gate`), which is the send's time. Read through the
row's records (the R1 count `RowRecovery.retrans_origin_sync`, the stall and probe clocks
`RowMatchesInc.retrans_sync`, the answered probe `RowMatchesInc.alive_sync`, the thresholds
`thresholds_of_row`), the gate says R2 is not reached (RFC 9293 section 3.8.3 (c)) or the
zero-window probes were answered (section 3.8.6.1). Every other outstanding position has no R1
count (`retransmissionTimeouts_of_no_position`), so its R2 is not reached either. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_agreed)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowEmitRecords
open TcpLayerTopStreamResendGate (R2Blocked ResendGate prepare_resend_gate)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamR2

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The R2 thresholds of this host are R1's three timeouts plus an elapsed time. -/
theorem r2_shape (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) (r2 : Threshold)
    (settings : ∃ o, r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) = o ∧
      ∀ t, o = some t → ∃ ms, t = .timeoutsAndElapsed 4 ms)
    (h : (thresholds tcpEndpointConfig a tr y).2 = some r2) :
    ∃ ms, r2 = .timeoutsAndElapsed 4 ms := by
  obtain ⟨o, ho, hshape⟩ := settings
  unfold thresholds at h
  dsimp only at h
  split at h
  · simp only [tcpEndpointConfig, r2AboveR1, Option.some.injEq] at h
    exact ⟨180000, h.symm⟩
  · rw [ho] at h
    exact hshape r2 h

/-- No R1 count, no R2. -/
theorem reached_r2_of_count (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) (now ms : Nat)
    (h : retransmissionTimeouts a tr y < 4) :
    reached a tr y now (.timeoutsAndElapsed 4 ms) = false := by
  simp only [reached, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
  exact Or.inl h

/-- The emit's flight bound after the send (`post_slot`). -/
private theorem emit_flight_bound'
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hf' : HasFourTuple row'.state) :
    row'.incarnation.send.max.val - row'.incarnation.send.una.val ≤ 1073741826 := by
  have hrm' := C.hrm'
  have hb := C.hbase
  have htx := C.htx
  have hmore := C.hmore
  subst htx hmore
  have cr := (hb.post_slot hrm').1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w_ft⟩ := cr.slot_wf
  exact (span_of_room (w_ft hf').2.2.2.2.2.1)

/-- **`EmitStreamOblResidual.r2_new` at the emit.** `stallFar`: a stall whose clock is the
clock's last value has no timeout counted (every write of `retry_since := now` also sets
`retransmissions := 0`, and no timer armed at that clock can fire). -/
theorem emit_r2_new
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc)
    (stallFar : row.send.una.val < row.send.max.val → row.retrans.retry_since = seq.FAR →
      row.retrans.retransmissions.val ≤ 3) :
    let a := inc.agreed
    let tr := entries inc.log
    let x := tx
    ∀ y, occupies x.seg y = true →
      outstanding (sndState a (proj tr)) y = true →
      ∀ r2, (thresholds tcpEndpointConfig a tr y).2 = some r2 →
        (match r2 with
         | .count n => (effectiveTransmissions a tr y).1 < n
         | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ =>
            reached a tr y x.t r2 = false) ∨
        probesAnswered a (proj tr) = true := by
  intro a tr x y hocc hout r2 hr2
  change occupies tx.seg y = true at hocc
  have hproto : proj (entries inc.log) = inc.proto := rfl
  have hrm := C.hrm0
  have four := C.hfour
  obtain ⟨issUna, hun, hnm, _, _⟩ := emit_send_wf C
  have hset := hrm.settings_sync.2.2.1
  obtain ⟨ms, rfl⟩ := r2_shape a tr y r2
    ⟨_, hset, fun t ht => by
      split at ht
      · cases ht
      · exact ⟨_, (Option.some.inj ht).symm⟩⟩ hr2
  simp only
  -- nothing outstanding: no position to check
  by_cases hlt : row.send.una.val < row.send.max.val
  swap
  · exfalso
    have heq : row.send.una.val = row.send.max.val := by dsimp only [conn.Conn.send] at *; omega
    by_cases hissMax : row.send.iss.val < row.send.max.val
    · obtain ⟨_, hsuna, hsnxt, _⟩ := hrm.snd_sync four hissMax
      change outstanding (sndState inc.agreed inc.proto) y = true at hout
      unfold outstanding at hout
      rw [hsuna, hsnxt, heq] at hout
      simp [TcpLayerAcceptable.inRange32_eq] at hout
    · have hmi : row.send.max.val = row.send.iss.val := by dsimp only [conn.Conn.send] at *; omega
      have hnone := TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hrm.unsent_syn_no_syns four hmi).1
      change outstanding (sndState inc.agreed inc.proto) y = true at hout
      unfold outstanding at hout
      rw [hnone] at hout
      simp at hout
  have noTw : row.state ≠ .TimeWait := fun tw => by
    rw [hrm.tw_una_max tw] at hlt; exact Nat.lt_irrefl _ hlt
  obtain ⟨hearly, hclock, hcount⟩ := h.retrans_origin_sync four hlt
  by_cases hy : y = UInt32.ofNat row.send.una.val
  swap
  · left
    apply reached_r2_of_count
    rw [retransmissionTimeouts_of_no_position _ _ _ (by rw [hearly]; exact fun e => hy (Option.some.inj e).symm)]
    decide
  subst hy
  -- the send occupies SND.UNA: it starts there, below SND.MAX, and passed the gate
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hseglen := emit_segLen C
  have hoccP : ¬ end1 = s'.built.plan.seq := by
    intro e
    have : tx.seg.segLen = 0 := by have := congrArg UScalar.val e; omega
    unfold occupies at hocc
    rw [this] at hocc
    simp [TcpLayerAcceptable.inRange32_eq] at hocc
  have occ' : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := C.hcur.end_ne.mp hoccP
  obtain ⟨_, _, una_next, next_max, _⟩ :=
    (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
  have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
    C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ'
  have hf' : HasFourTuple row'.state := by
    change HasFourTuple row'.incarnation.state
    rcases C.hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · rw [e]; exact four
    all_goals (rw [e]; trivial)
  have hflight := emit_flight_bound' C hf'
  have hmax' := C.hcur.max_val
  have hu' : row'.send.una = row.send.una := C.hcur.una
  have hu'v : row'.incarnation.send.una.val = row.incarnation.send.una.val := congrArg UScalar.val hu'
  have seqLt : s'.built.plan.seq.val < row.send.max.val := by
    have hseqv := C.hseq
    rw [← htxseg] at hseqv
    unfold occupies at hocc
    rw [hseqv, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at hocc
    simp only [UInt32.toNat_ofNat'] at hocc
    rw [hmax'] at hflight
    rw [hu'v] at hflight
    have hm1 := le_max_left end1.val row.incarnation.send.max.val
    have hseqle : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
    dsimp only [conn.Conn.send] at *
    omega
  obtain ⟨s0, now0, hp⟩ := C.hprepare
  have gate := prepare_resend_gate laws now0 hd at_ row hp C.hselected C.hslot seqLt occ'
  -- the row's readings
  have hsynIff := TcpLayerTopTimersTickRtoCond.synAcked_false_iff hrm four issUna hlt
  have hr2s := C.hRowsP.1.retrans_limits_wf at_ row C.hslot
  have hth := TcpLayerTopTimersRtoRfc.thresholds_of_row hrm four issUna hlt hr2s hsynIff
  dsimp only at hth
  rw [hth] at hr2
  simp only at hr2
  have hans := (hrm.alive_sync four).2.2 noTw
  have hzwr := TcpLayerTopTimersTickRecordInputs.zeroWindowRegime_eq_rtoZwp hrm four noTw issUna hlt
  have hprobe := (hrm.retrans_sync four hlt).2.2.1
  by_cases hanswered : row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes
  · exact Or.inr (by rw [hproto]; exact hans.mp hanswered)
  left
  have hxt : x.t = s'.clock.val := by show tx.t = _; rw [C.htx]
  rw [hxt]
  by_contra hreach
  rw [Bool.not_eq_false] at hreach
  apply gate
  simp only [reached, Bool.and_eq_true, decide_eq_true_eq] at hreach
  obtain ⟨hcnt4, hany⟩ := hreach
  obtain ⟨f, hf, hfle⟩ : ∃ f, rtoStallSince inc.agreed (entries inc.log)
      (UInt32.ofNat row.send.una.val) = some f ∧ f + ms ≤ s'.clock.val := by
    change (rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).any
      (fun f => decide (f + ms ≤ s'.clock.val)) = true at hany
    cases hg : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) with
    | none => rw [hg] at hany; cases hany
    | some f => rw [hg] at hany; exact ⟨f, rfl, by simpa using hany⟩
  have hR1 : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
  have hcountv : 3 < row.retrans.retransmissions.val := by
    change row.incarnation.retrans.retransmissions.val = _ at hcount
    change 3 < row.incarnation.retrans.retransmissions.val
    rw [hcount]
    have : U8.max = 255 := by scalar_tac
    rw [this]
    change 4 ≤ retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) at hcnt4
    omega
  have hFAR := TcpLayerTopTimersTickRow.seq_FAR_nat
  -- the threshold's time
  have hbound (v : U64) : v.val ≤ seq.FAR.val := by
    rw [hFAR]; have := v.hBounds; dsimp only [UScalar.max, UScalarTy.numBits] at this; omega
  unfold rtoStallSince at hf
  rw [hproto, hzwr] at hf
  unfold R2Blocked
  dsimp only
  by_cases hsyn : row.incarnation.send.una = row.incarnation.send.iss
  · -- the SYN: no zero-window regime
    have hz : TcpLayerTopTimersTickRtoCond.rtoZwp row = false := by
      simp [TcpLayerTopTimersTickRtoCond.rtoZwp, TcpLayerTopTimersTickRtoCond.rtoSyn, hsyn]
    rw [hz] at hf
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    change ordinaryRtoStallSince inc.agreed (entries inc.log) _ = _ at hf
    rw [hclock] at hf
    obtain rfl := Option.some.inj hf
    simp only [hsyn, decide_true, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true] at hr2 ⊢
    have hne : row.incarnation.retrans.retry_since ≠ seq.FAR := fun e =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hcountv (stallFar hlt e))
    split at hr2
    · cases hr2
    · rename_i hr2ne
      obtain rfl : ms = row.incarnation.retrans.r2_syn_ms.val := by
        injection hr2 with e; injection e with _ e; exact e.symm
      refine ⟨fun h => h.1 rfl, hne, ?_, ?_, by rw [hR1]; exact hcountv⟩
      rotate_left
      · dsimp only [conn.Conn.send, conn.Conn.retrans] at *; omega
      have := hbound row.incarnation.retrans.r2_syn_ms
      have hv : row.incarnation.retrans.r2_syn_ms.val ≠ seq.FAR.val := fun e => hr2ne (UScalar.eq_of_val_eq e)
      omega
  · have hr2' : (if row.settings.r2_ms = seq.FAR then none
        else some (Threshold.timeoutsAndElapsed 4 row.settings.r2_ms.val)) =
        some (Threshold.timeoutsAndElapsed 4 ms) := by
      have hd : decide (row.incarnation.send.una = row.incarnation.send.iss) = false := by simp [hsyn]
      rw [hd] at hr2
      simpa only [Bool.false_eq_true, ↓reduceIte] using hr2
    simp only [hsyn, decide_false, ↓reduceIte, Bool.not_false, Bool.true_and]
    by_cases hr2ne : row.settings.r2_ms = seq.FAR
    · simp only [hr2ne, ↓reduceIte] at hr2'; cases hr2'
    simp only [hr2ne, ↓reduceIte] at hr2'
    obtain rfl : ms = row.settings.r2_ms.val := by
      injection hr2' with e; injection e with _ e; exact e.symm
    have hr2lt : row.settings.r2_ms.val < seq.FAR.val := by
      have := hbound row.settings.r2_ms
      have hv : row.settings.r2_ms.val ≠ seq.FAR.val := fun e => hr2ne (UScalar.eq_of_val_eq e)
      omega
    by_cases hw : row.incarnation.send.window = 0#u64
    · have hz : TcpLayerTopTimersTickRtoCond.rtoZwp row = true := by
        simp [TcpLayerTopTimersTickRtoCond.rtoZwp, TcpLayerTopTimersTickRtoCond.rtoSyn, hsyn, hw]
      rw [hz] at hf
      simp only [↓reduceIte] at hf
      rw [hprobe hw] at hf
      simp only [hw, beq_self_eq_true, ↓reduceIte]
      split at hf
      · cases hf
      rename_i hpne
      obtain rfl := Option.some.inj hf
      refine ⟨fun h => hanswered ⟨hw, h.2.2⟩, hpne, hr2lt, ?_, by rw [hR1]; exact hcountv⟩
      dsimp only [conn.Conn.send, conn.Conn.retrans] at *
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have hz : TcpLayerTopTimersTickRtoCond.rtoZwp row = false := by
        simp [TcpLayerTopTimersTickRtoCond.rtoZwp, TcpLayerTopTimersTickRtoCond.rtoSyn, hsyn, hw]
      rw [hz] at hf
      simp only [Bool.false_eq_true, ↓reduceIte] at hf
      change ordinaryRtoStallSince inc.agreed (entries inc.log) _ = _ at hf
      rw [hclock] at hf
      obtain rfl := Option.some.inj hf
      have hne : row.incarnation.retrans.retry_since ≠ seq.FAR := fun e =>
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hcountv (stallFar hlt e))
      have hwb : (row.incarnation.send.window == 0#u64) = false := by simp [hw]
      simp only [hwb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => hw h.2.1, hne, hr2lt, ?_, by rw [hR1]; exact hcountv⟩
      dsimp only [conn.Conn.send, conn.Conn.retrans] at *
      omega

#print axioms emit_r2_new

end TcpLayerTopStreamR2
