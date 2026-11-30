import TcpLayerTopRowEmitRecordsReads

/-! # TcpLayerTopRowEmitRecordsRecoveryA: `newreno_sync` and `flight_cover` of the changed row across a row emit

`RowRecovery.newreno_sync` and `RowRecovery.flight_cover` of the row a `Layer.emit` changed, against its log with the send
appended, from the old row's records and the facts of the emit (`EmitRecCtx`), through the send
frames of `TcpLayerTopRowRecovery` (`newreno_sync_sent`, `flightCover_sent`, `flightCover_of`), with the native fact
that `Conn::sent` raises `largest_flight_segment` to the segment's text (`sent_largest`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery FlightCover)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

/-- `x` and `x - 1` differ in `UInt32`. -/
private theorem ofNat_ne_sub_one' (m : Nat) :
    (UInt32.ofNat m == UInt32.ofNat m - 1) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  have h2 := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at h2
  simp only [UInt32.toNat_ofNat'] at h2
  have : (1 : UInt32).toNat = 1 := rfl
  rw [this] at h2
  omega

/-! ## `Conn::sent` and `largest_flight_segment`

`Conn::sent` (output.rs) raises `largest_flight_segment` to a segment's text in its retry
block (`max64`) and writes it nowhere else: `resent`, `sent_cold` and the steps after the
retry block keep it. -/

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-- The cold tail of `Conn::sent_cold` keeps `largest_flight_segment`. -/
private theorem coldTail_largest (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    row'.incarnation.send_cold.largest_flight_segment =
      row.incarnation.send_cold.largest_flight_segment := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  have k1 : self1.incarnation.send_cold = row.incarnation.send_cold := by
    split at h1
    · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at h1
      obtain rfl := ok_inj h1
      split
      · rfl
      · dsimp only
        split <;> rfl
    · obtain rfl := ok_inj h1; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have k2 : self2.incarnation.send_cold = self1.incarnation.send_cold := by
    split at h2
    · obtain ⟨hrow, _⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ _ h2
      rw [hrow]
    · obtain rfl := ok_inj h2; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨sc, hsc, h⟩ := bind_ok_inv h
  have k3 : sc.largest_flight_segment = self2.incarnation.send_cold.largest_flight_segment := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain rfl := ok_inj hsc; rfl
    · obtain rfl := ok_inj hsc; rfl
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨sc1, hsc1, h⟩ := bind_ok_inv h
  have k4 : sc1.largest_flight_segment = sc.largest_flight_segment := by
    split at hsc1
    · obtain rfl := ok_inj hsc1; rfl
    · obtain rfl := ok_inj hsc1; rfl
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have k5 : row'.incarnation.send_cold.largest_flight_segment = sc1.largest_flight_segment := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  rw [k5, k4, k3, k2, k1]

/-- `Conn::sent_cold` keeps `largest_flight_segment`. -/
private theorem sentCold_largest (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    row'.incarnation.send_cold.largest_flight_segment =
      row.incarnation.send_cold.largest_flight_segment := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · have k := coldTail_largest iR iM eR eM _ _ _ _ _ _ h
      exact k
  · have k := coldTail_largest iR iM eR eM _ _ _ _ _ _ h
    exact k

/-- The retry block of `Conn::sent` raises `largest_flight_segment` to the text. -/
private theorem tup_largest (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    (tupToConn tup).incarnation.send_cold.largest_flight_segment.val =
      if 0 < plan.text.val then
        max self5.incarnation.send_cold.largest_flight_segment.val plan.text.val
      else self5.incarnation.send_cold.largest_flight_segment.val := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have htup2_c : (tupToConn tup2).incarnation.send_cold.largest_flight_segment.val =
        if 0 < plan.text.val then
          max self5.incarnation.send_cold.largest_flight_segment.val plan.text.val
        else self5.incarnation.send_cold.largest_flight_segment.val := by as_aux_lemma =>
      split at htup2
      · rename_i hpos
        have hpos' : 0 < plan.text.val := by
          simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hpos
        obtain ⟨largest, hlg, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        have hs6 : self6_t.incarnation.send_cold.largest_flight_segment = largest := by
          split at hs6_t
          · exact sentCold_largest iR iM eR eM _ _ _ _ _ _ hs6_t
          · obtain rfl := ok_inj hs6_t; rfl
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        rw [hs6, ite_eq_left_of_eq_true _ _ (eq_true hpos')]
        exact TcpLayerSegmentOut.max64_val _ _ _ hlg
      · rename_i hnpos
        have hnpos' : ¬ 0 < plan.text.val := by
          simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hnpos
        obtain rfl := ok_inj htup2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnpos')]
        dsimp only [tupToConn]
    have hcold : (tupToConn tup).incarnation.send_cold =
        (tupToConn tup2).incarnation.send_cold := by as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
    rw [hcold]
    exact htup2_c
  · rename_i hno
    have hnpos : ¬ 0 < plan.text.val := fun hp =>
      hno (by simp [TcpLayerTopTimersTickRow.uscalar_gt_iff, hp])
    obtain rfl := ok_inj run
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnpos)]
    dsimp only [tupToConn]

/-- The steps of `Conn::sent` after the retry block keep `largest_flight_segment`. -/
private theorem after_tuple_largest (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.send_cold.largest_flight_segment =
      before.incarnation.send_cold.largest_flight_segment := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.send_cold.largest_flight_segment =
      before.incarnation.send_cold.largest_flight_segment := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact sentCold_largest iR iM eR eM _ _ _ _ _ _ coldRun
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; rfl
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.send_cold = coldRow.incarnation.send_cold := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentCold : sent.incarnation.send_cold = coldRow.incarnation.send_cold := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentCold]
  exact coldKept

/-- **`Conn::sent` and `largest_flight_segment`**: it does not fall, and a segment with text
leaves it at least that text. -/
theorem sent_largest (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    old.incarnation.send_cold.largest_flight_segment.val ≤
        sent.incarnation.send_cold.largest_flight_segment.val ∧
      (0 < built.plan.text.val →
        built.plan.text.val ≤ sent.incarnation.send_cold.largest_flight_segment.val) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder cold1
  have cold5 : self5.incarnation.send_cold = self1.incarnation.send_cold := by
    rw [shape5, shape4, shape3, shape2]
  have tupL := tup_largest iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1
    tuple tupleRun
  have afterL := after_tuple_largest iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  rw [cold5, cold1.1] at tupL
  rw [afterL, tupL]
  split_ifs with hpos
  · exact ⟨Nat.le_max_left _ _, fun _ => Nat.le_max_right _ _⟩
  · exact ⟨Nat.le_refl _, fun h => absurd h hpos⟩

end Native

section Emit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The end of the emitted segment's sequence space from its SYN and FIN bits. -/
theorem emit_end_val (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    end1.val = s'.built.plan.seq.val + s'.built.plan.text.val +
      (if s'.built.plan.flags.val.testBit 1 then 1 else 0) +
      (if s'.built.plan.flags.val.testBit 0 then 1 else 0) := by
  have hev := C.hcur.end_val
  rw [TcpLayerTopTimersRowEmitActive.synMask_testBit, finMask_testBit] at hev
  exact hev

/-- The emitted segment's sequence space is the plan's: from SND of the plan up to `end1`. -/
theorem emit_segLen (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    tx.seg.segLen + s'.built.plan.seq.val = end1.val := by
  have htxseg : tx.seg = seg := by rw [C.htx]
  rw [emit_end_val C, htxseg]
  unfold Segment.segLen
  rw [C.hdlen, C.hsyn, C.hfin]
  split_ifs <;> omega

/-- The SND fields of the old row its slot invariant bounds. -/
theorem emit_send_wf (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.next.val ∧
      row.send.next.val ≤ row.send.max.val ∧ row.send.max.val < seq.LIMIT.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ :=
    (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The old row's reads. -/
theorem emit_old_reads (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    RowReads row inc :=
  C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)

/-- A row whose SYN is unacknowledged is in SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 or CLOSING. -/
theorem emit_syn_unacked_state (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hui : row.send.una = row.send.iss) :
    row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
      row.state = .Closing :=
  (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).2 hui

/-- **NewReno's `recover` on a row whose SYN has not gone** (SND.MAX = ISS): it is the ISS.
SYN-SENT has it (`SynSentFresh.recover_iss`), a seated SYN-RECEIVED row too (`SynRecvCong.recover_unsent`); a FIN-WAIT-1 or CLOSING row has sent its FIN, so
SND.MAX is past ISS. -/
theorem emit_recover_unsent (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hmi : row.send.max = row.send.iss) :
    row.congestion.recover = row.send.iss := by
  have hR := emit_old_reads C
  obtain ⟨hiu, hun, hnm, _, _⟩ := emit_send_wf C
  have hmiv : row.send.max.val = row.send.iss.val := congrArg (·.val) hmi
  have hui : row.send.una = row.send.iss := by
    apply UScalar.eq_of_val_eq
    change row.incarnation.send.una.val = row.incarnation.send.iss.val
    change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmiv
    change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
    have : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
    ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  rcases emit_syn_unacked_state C hui with st | st | st | st
  · exact (hR.syn_sent st).recover_iss
  · exact (hR.syn_recv_fresh st).recover_unsent hmi (fun hd => C.ready.syn_seated ⟨hd, Or.inr st, hmi⟩)
  all_goals
    exfalso
    have hcl : row.state = .FinWait1 ∨ row.state = .Closing := by
      first | exact Or.inl st | exact Or.inr st
    have hne : row.send.fin ≠ conn.Fin.None := by
      rcases hcl with e | e
      · exact C.hrm0.fin_in_closing (Or.inl e)
      · exact C.hrm0.fin_in_closing (Or.inr (Or.inr (Or.inl e)))
    have hnq : row.send.fin ≠ conn.Fin.Queued := C.hrm0.syn_unacked_fin_sent C.hfour hui hcl
    cases hf : row.send.fin with
    | None => exact hne hf
    | Queued => exact hnq hf
    | Sent at0 =>
      have := hR.fin_past_iss C.hfour at0 hf
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)

theorem emit_newreno_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
          (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val) ∧
      (newRenoRecoveryEnd (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
          (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ .sent tx more :: [] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hcong : row'.congestion = row.congestion := C.hpost.congestion_eq
  have hm := C.hcur.max_val
  obtain ⟨hiu, hun, hnm, _, _⟩ := emit_send_wf C
  have hum : row.send.una.val ≤ row.send.max.val := C.ready.una_max
  have hmax_ge : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hm]; exact Nat.le_max_right _ _
  have hend := emit_end_val C
  -- the SYN bit and its facts when our SYN has not gone
  have unsentFacts : row.send.max.val = row.send.iss.val →
      s'.built.plan.flags.val.testBit 1 = true := by
    intro hmi
    have hnx : row.send.next = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.next.val = row.incarnation.send.iss.val
      have : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
      change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at hnm
      change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmi
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have hmx : row.send.max = row.send.iss := UScalar.eq_of_val_eq hmi
    have hui : row.send.una = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.una.val = row.incarnation.send.iss.val
      change row.incarnation.send.max.val = row.incarnation.send.iss.val at hmi
      change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
      change row.incarnation.send.una.val ≤ row.incarnation.send.max.val at hum
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have ntw : row.state ≠ .TimeWait := by
      rcases emit_syn_unacked_state C hui with st | st | st | st <;> rw [st] <;> (intro e; cases e)
    exact C.ready.unsent_syn hnx hmx ntw
  apply TcpLayerTopRowRecovery.newreno_sync_sent (x := tx) (m := more) (es := []) h
    (fun _ => C.hfour) (fun _ => hu) (fun _ => hmax_ge)
    (fun _ => congrArg congestion.Congestion.recover hcong)
  · -- `pre`
    by_cases hlt : row.send.iss.val < row.send.max.val
    · exact Or.inl hlt
    · right
      have hmi : row.send.max.val = row.send.iss.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      obtain ⟨hnil, _⟩ := C.hrm0.unsent_syn_no_syns C.hfour hmi
      refine ⟨TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _ hnil, ?_⟩
      have hb := unsentFacts hmi
      rw [htxseg]
      unfold Segment.isSyn
      rw [C.hsyn, hb]
  · -- `firstSyn`
    intro hnone hsynx
    have hmi : row.send.max.val = row.send.iss.val := by
      by_contra hne
      have hlt : row.send.iss.val < row.send.max.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      obtain ⟨hi, _⟩ := C.hrm0.snd_sync C.hfour hlt
      change (sndState inc.agreed inc.proto).iss = none at hnone
      rw [hi] at hnone
      cases hnone
    have hb1 := unsentFacts hmi
    obtain ⟨hseqI, htext0, hb0⟩ := C.hplan.1.syn_at_iss hb1
    have hrec : row'.congestion.recover = row.send.iss := by
      rw [hcong]; exact emit_recover_unsent C (UScalar.eq_of_val_eq hmi)
    have hseqv : s'.built.plan.seq.val = row.send.iss.val := congrArg (·.val) hseqI
    have htextv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
    rw [hb1, hb0] at hend
    simp only [↓reduceIte, Bool.false_eq_true] at hend
    have hrv : row'.congestion.recover.val = row.send.iss.val := congrArg (·.val) hrec
    have hmax' : row'.send.max.val = max end1.val row.send.max.val := hm
    refine ⟨?_, ?_, ?_⟩
    · rw [htxseg, C.hseq, hrv, hseqv, UInt32.ofNat_add]
      rfl
    · rw [hrv, hu]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    · rw [hrv, hmax']; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  · rfl
  · rw [hent]
  · intro e he; cases he

/-! ## `flight_cover` -/

/-- A FIN already sent goes again at the same position: an emit keeps `Fin.Sent`. -/
theorem emit_fin_kept (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (p : U64) (hp : row.send.fin = .Sent p) : row'.send.fin = .Sent p := by
  have hfe := C.hpost.fin_eq
  rw [finMask_testBit] at hfe
  cases hb : s'.built.plan.flags.val.testBit 0
  · rw [hb] at hfe
    simp only [Bool.false_eq_true, ↓reduceIte] at hfe
    change row'.incarnation.send.fin = _
    rw [hfe]; exact hp
  · rw [hb] at hfe
    simp only [↓reduceIte] at hfe
    change row'.incarnation.send.fin = _
    rw [hfe]
    obtain ⟨hiu, hun, hnm, hlim, _⟩ := emit_send_wf C
    have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
    obtain ⟨_, hb1, huseq, hulen, htlen⟩ := C.hfinOk hb
    -- the position the FIN goes at
    have hpos : s'.built.plan.seq.val + s'.built.plan.text.val = p.val := by
      rcases hflags.fin_sent_fresh hb p hp with e | ⟨hsn, hne⟩
      · exact e
      · have hsnv : s'.built.plan.seq.val = row.send.next.val := congrArg (·.val) hsn
        have hnev : row.send.next.val ≠ row.send.iss.val := fun e => hne (UScalar.eq_of_val_eq e)
        rcases hflags.fin_sent_at_ge hb p hp with e | hnp
        · exact e
        · have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
          have hfa := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp
          have hge : row.send.una.val ≤ p.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
          have hat := hfa.1 hge
          unfold textStart at hat
          by_cases hacked : row.send.iss.val + 1 ≤ row.send.una.val
          · have hat' : p.val = row.send.una.val + row.send_buffer.len.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            by_cases tp : 0 < s'.built.plan.text.val
            · have := htlen tp; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
          · have hui : row.send.una = row.send.iss := by
              apply UScalar.eq_of_val_eq
              change row.incarnation.send.una.val = row.incarnation.send.iss.val
              change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
              change ¬ (row.incarnation.send.iss.val + 1 ≤ row.incarnation.send.una.val) at hacked
              ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            have hlen0 : row.send_buffer.len.val = 0 := by
              rcases emit_syn_unacked_state C hui with st | st | st | st
              · exact absurd hb (by rw [(hflags.synSent_only st).2.1]; decide)
              · rw [hflags.synRecv_fin_empty st hb]; rfl
              · rw [C.hrm0.syn_unacked_no_text C.hfour hui st]; rfl
              · rw [(emit_old_reads C).closing_no_text st hui]; rfl
            by_cases tp : 0 < s'.built.plan.text.val
            · have := htlen tp; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    apply congrArg conn.Fin.Sent
    apply UScalar.eq_of_val_eq
    have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
      rw [hpos]; exact p.hBounds
    change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = p.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hpos]

/-- `Conn::sent` does not lower `largest_flight_segment` and raises it to the segment's text. -/
theorem emit_largest (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    row.send_cold.largest_flight_segment.val ≤ row'.send_cold.largest_flight_segment.val ∧
      (0 < s'.built.plan.text.val →
        s'.built.plan.text.val ≤ row'.send_cold.largest_flight_segment.val) :=
  sent_largest _ _ _ _ s'.clock row row' s'.built C.hsent

/-- An emit that occupies sequence space is a stream send (no RST, no keep-alive). -/
theorem emit_stream (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (occ : ¬ end1 = s'.built.plan.seq) :
    streamSend inc.agreed (proj (entries inc.log)) tx.seg = true := by
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hend := emit_end_val C
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hoccv : end1.val ≠ s'.built.plan.seq.val := fun e => occ (UScalar.eq_of_val_eq e)
  obtain ⟨hiu, hun, hnm, hlim, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  -- a stream send: no RST, no keep-alive
  obtain ⟨_, _, hrst_bit, _⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq C.hfour) C.hwr C.hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hflags.no_rst
  unfold streamSend
  rw [htxseg, hno_rst]
  have kaf : keepAliveForm (sndState inc.agreed (proj (entries inc.log))) seg = false := by
    unfold keepAliveForm
    cases hs : seg.header.flags.syn
    · cases hf : seg.header.flags.fin
      · have hb1 : s'.built.plan.flags.val.testBit 1 = false := by rw [← C.hsyn, hs]
        have hb0 : s'.built.plan.flags.val.testBit 0 = false := by rw [← C.hfin, hf]
        rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have tpos : 0 < s'.built.plan.text.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        obtain ⟨hspan_u, _, _⟩ := C.hspan tpos
        have issLt : row.send.iss.val < row.send.max.val :=
          TcpLayerTopTimersRowEmitResidual.prepared_text_has_iss C.ready tpos
        obtain ⟨_, huna0, hnxt0, _⟩ := C.hrm0.snd_sync C.hfour issLt
        have hlast : (((sndState inc.agreed (proj (entries inc.log))).una ==
            (sndState inc.agreed (proj (entries inc.log))).nxt) &&
            (seg.header.seq == (sndState inc.agreed (proj (entries inc.log))).nxt - 1)) =
            false := by
          show (((sndState inc.agreed inc.proto).una == (sndState inc.agreed inc.proto).nxt) &&
            (seg.header.seq == (sndState inc.agreed inc.proto).nxt - 1)) = false
          rw [huna0, hnxt0, C.hseq]
          by_cases hsm : s'.built.plan.seq.val = row.send.max.val
          · rw [hsm, ofNat_ne_sub_one']; simp
          · have hne : (UInt32.ofNat row.send.una.val == UInt32.ofNat row.send.max.val) =
                false := by
              apply beq_eq_false_iff_ne.mpr
              intro e
              have e2 := congrArg UInt32.toNat e
              simp only [UInt32.toNat_ofNat'] at e2
              have hp : (2 : Nat) ^ 32 = 4294967296 := rfl
              rw [hp] at e2
              ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            rw [hne]; simp
        cases hb : ((sndState inc.agreed (proj (entries inc.log))).una ==
            (sndState inc.agreed (proj (entries inc.log))).nxt)
        · simp [hb]
        · have hh : (seg.header.seq == (sndState inc.agreed (proj (entries inc.log))).nxt - 1) =
              false := by
            rw [hb] at hlast; simpa using hlast
          simp [hh]
      · simp
    · simp
  rw [kaf]; rfl


theorem emit_flight_cover (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    FlightCover row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hm := C.hcur.max_val
  obtain ⟨hiu, hun, hnm, hlim, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  obtain ⟨hlg, htl⟩ := emit_largest C
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  by_cases occ : end1 = s'.built.plan.seq
  · -- no sequence space: SND.MAX stays
    have hev : end1.val = s'.built.plan.seq.val := congrArg (·.val) occ
    refine TcpLayerTopRowRecovery.flightCover_of h.flight_cover (fun _ => C.hfour) hiss
      (Nat.le_of_eq (congrArg (·.val) hu.symm)) ?_ (emit_fin_kept C) hlg rfl ⟨_, hent⟩
    show row'.incarnation.send.max.val ≤ row.incarnation.send.max.val
    rw [hm]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  · have hoccv : end1.val ≠ s'.built.plan.seq.val := fun e => occ (UScalar.eq_of_val_eq e)
    have hseg_ge : s'.built.plan.seq.val ≤ end1.val := by rw [hend]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have hstream := emit_stream C occ
    refine TcpLayerTopRowRecovery.flightCover_sent (σ := s'.built.plan.seq.val) h.flight_cover
      (fun _ => C.hfour) hiss (Nat.le_of_eq (congrArg (·.val) hu.symm)) (emit_fin_kept C) hlg rfl
      hent hstream (by rw [htxseg]; exact C.hseq) hseq_le ?_
    intro k hk1 hk2 hk3 hk4
    have hmax' : row'.send.max.val = max end1.val row.send.max.val := hm
    have hkend : k < end1.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    refine ⟨by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega), ?_⟩
    have hiss' : row'.send.iss.val = row.send.iss.val := congrArg (·.val) hiss
    cases hb1 : s'.built.plan.flags.val.testBit 1
    · cases hb0 : s'.built.plan.flags.val.testBit 0
      · rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have tpos : 0 < s'.built.plan.text.val := by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        have := htl tpos
        ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
      · -- the FIN's own position is excluded
        rw [hb1, hb0] at hend
        simp only [Bool.false_eq_true, ↓reduceIte] at hend
        have hfe := C.hpost.fin_eq
        rw [finMask_testBit, hb0] at hfe
        simp only [↓reduceIte] at hfe
        have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
          have : end1.val < 2 ^ 64 := end1.hBounds
          ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        have hkf := hk4 _ hfe
        have hval : (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)) : U64).val =
            s'.built.plan.seq.val + s'.built.plan.text.val := by
          change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt64
        rw [hval] at hkf
        by_cases tpos : 0 < s'.built.plan.text.val
        · have := htl tpos
          ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
        · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    · -- the SYN alone, at ISS
      obtain ⟨hseqI, htext0, hb0⟩ := hflags.syn_at_iss hb1
      have hseqv : s'.built.plan.seq.val = row.send.iss.val := congrArg (·.val) hseqI
      have htextv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
      rw [hb1, hb0] at hend
      simp only [Bool.false_eq_true, ↓reduceIte] at hend
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)

end Emit

#print axioms emit_newreno_sync
#print axioms emit_flight_cover

end TcpLayerTopRowEmitRecords
