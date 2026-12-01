import TcpLayerTopRowEmitRecordsRecoveryB
import TcpLayerTopRowRecoveryKarnOnce

/-! # TcpLayerTopRowEmitRecordsRecoveryC: `rto_sync`, `rto_est_sync` and `last_send_sync` across a row emit

`Conn::sent` (`output.rs`) changes neither `recover` nor the RTT estimator, and writes the
clock to `last_send` exactly when the segment carries text
(`TcpLayerTopTimersBurstSent.sent_last_send`). The log gains one `.sent` entry,
which moves neither the post-RTO RecoveryPoint nor the RTO state, and is the log's last
segment with text exactly when it carries text. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowRecovery (RowRecovery RtoEst LastSendLe lastTextSendAt KarnUnsampled)
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

/-! ## Spec: a `.sent` entry -/

/-- The log's last segment with text after a `.sent` entry. -/
theorem lastTextSendAt_snoc_sent (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    lastTextSendAt (tr ++ [.sent x m]) =
      if x.seg.data.isEmpty then lastTextSendAt tr else some x.t := by
  unfold lastTextSendAt
  rw [TcpLayerTopRowRecovery.proj_snoc_sent, TcpLayerTopTimersSendRfc.txs_snoc_sent,
    List.filter_append]
  cases h : x.seg.data.isEmpty <;> simp [h]

/-- A log in which we sent no SYN has no post-RTO RecoveryPoint: at every timer expiry no
ISS is known, so nothing is outstanding. -/
theorem rtoRecoveryPoint_none_of_ourSyns_nil (a : Agreed) (tr : List (Entry Msg))
    (h : ourSyns (proj tr) = []) : rtoRecoveryPoint a tr = none := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    have hp : proj (xs ++ [e]) = proj xs ++ proj [e] := by
      unfold proj; exact List.filterMap_append ..
    have hxs : ourSyns (proj xs) = [] := by
      rw [hp] at h
      unfold ourSyns txs at h ⊢
      rw [List.filterMap_append, List.map_append, List.filter_append] at h
      exact (List.append_eq_nil_iff.mp h).1
    have hstep := ih hxs
    have hiss := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a (proj xs) hxs
    unfold rtoRecoveryPoint at hstep ⊢
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep]
    cases e <;> simp [earliestOutstanding, hiss]

/-! ## Native: the Karn marker across `Conn::sent` -/

section NativeK

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The Karn marker of a `sent` tuple is its 38th component. -/
private theorem tupToConn_karn (t : TcpLayerTopTimersBurstSent.SentTup B E) :
    (TcpLayerTopTimersBurstSent.tupToConn t).incarnation.karn = t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases t with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, kr, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59⟩
  rfl

/-- The retry-timer block of `sent` keeps the Karn marker. -/
private theorem tup_karn (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : TcpLayerTopTimersBurstSent.sentTupStep iR iM eR eM self5 plan end1 prev_max now tc =
      ok tup) :
    (TcpLayerTopTimersBurstSent.tupToConn tup).incarnation.karn = self5.incarnation.karn := by
  unfold TcpLayerTopTimersBurstSent.sentTupStep at run
  split at run
  · obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : (TcpLayerTopTimersBurstSent.tupToConn t1).incarnation.karn =
        self5.incarnation.karn := by
      split at ht1
      · obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
        simp only [lift, bind_ok] at ht1
        obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
        have m6 : self6.incarnation.karn = self5.incarnation.karn := by
          split at hs6
          · have F := TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
            rw [F.1]
          · obtain rfl := ok_inj hs6; rfl
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        rfl
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
      x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35,
      x36, x37, kr1, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53,
      x54, x55, x56, x57, x58, x59⟩
    rw [tupToConn_karn] at marker
    dsimp only at marker
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨i49, s7, rl2, es2, b15⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    rw [tupToConn_karn]
    dsimp only
    rw [marker]
  · obtain rfl := ok_inj run
    rw [tupToConn_karn]

/-- The tail of `sent` after the retry-timer block keeps the Karn marker. -/
private theorem after_tuple_karn (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : TcpLayerTopTimersBurstSent.sentAfterTuple iR iM eR eM before plan synFin prevMax
      endSeq now idle timerChanged = ok sent) :
    sent.incarnation.karn = before.incarnation.karn := by
  unfold TcpLayerTopTimersBurstSent.sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.karn = before.incarnation.karn := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · have F := TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM before coldRow plan
            prevMax endSeq now coldRun
          rw [F.1]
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
  have tailShape := TcpLayerTopTimersBurstSent.sent_tail_shape self6 self7 self8 sent tc2 more
    unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.karn = coldRow.incarnation.karn := by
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
  have sentK : sent.incarnation.karn = coldRow.incarnation.karn := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentK]
  exact coldKept

open Classical in
/-- **`Conn::sent` on the Karn marker** (`sent_karn`, `output.rs`): a send that occupies
sequence space with Timestamps off clears the marker below SND.MAX, starts it at the
segment's end from an idle marker, and otherwise keeps it. -/
theorem sent_karn_result (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    ∃ e1 : U64, e1.val = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1
          else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1
          else 0) ∧
      sent.incarnation.karn =
        if e1 ≠ built.plan.seq ∧ old.incarnation.agreed.stamps = .Off then
          if built.plan.seq.val < old.incarnation.send.max.val then
            { old.incarnation.karn with active := false }
          else if old.incarnation.karn.active = false then
            { seq := e1, sent_at := now, active := true }
          else old.incarnation.karn
        else old.incarnation.karn := by
  apply TcpLayerTopTimersBurstSent.sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields
    _newState _reopen _established _finState hend _endNe _next _max _acked _unacked tupleRun
    remainder _hs1cold hkarn
  refine ⟨end1, hend, ?_⟩
  rw [after_tuple_karn iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder,
    tup_karn iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple tupleRun,
    ← hkarn, shape5]

end NativeK

/-! ## The clauses across the emit -/

section EmitC

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

private theorem emit_entries (inc : Inc Msg) (tx : Tx) (more : SendMore) :
    entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by
  rw [appendOwn_entries]; rfl

theorem emit_rto_est_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RtoEst row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  TcpLayerTopRowRecovery.rtoEst_of_same h.rto_est_sync (fun _ => C.hfour) C.hcore.rtt_eq
    (by
      rw [emit_entries]
      exact congrArg RtoState.estimate
        (TcpLayerTopTimersRowEmitResidual.rtoAfter_snoc_sent _ inc.agreed _ tx more))

theorem emit_rto_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
          (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val := by
  have hmax : row.send.max.val ≤ row'.send.max.val := by
    have := C.hcur.max_val
    change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    omega
  have hrec : row'.congestion.recover = row.congestion.recover := by
    change row'.incarnation.congestion.recover = row.incarnation.congestion.recover
    rw [C.hpost.congestion_eq]
  have pre : row.send.iss.val < row.send.max.val ∨
      rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
    by_cases hlt : row.send.iss.val < row.send.max.val
    · exact Or.inl hlt
    · right
      have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
      have hum : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
      have hmi : row.send.max.val = row.send.iss.val := by
        change row.incarnation.send.max.val = row.incarnation.send.iss.val
        change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hlt
        omega
      obtain ⟨hnil, _⟩ := C.hrm0.unsent_syn_no_syns C.hfour hmi
      exact rtoRecoveryPoint_none_of_ourSyns_nil _ _ hnil
  exact TcpLayerTopRowRecovery.rto_sync_sent (es := []) h (fun _ => C.hfour) C.hcur.una hmax hrec
    pre rfl (emit_entries inc tx more) (fun e he => by cases he)

theorem emit_last_send_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    LastSendLe row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _ t0 ht
  have hls := TcpLayerTopTimersBurstSent.sent_last_send _ _ _ _ s'.clock row row' s'.built C.hsent
  rw [emit_entries, lastTextSendAt_snoc_sent] at ht
  have hseg : tx.seg = seg := by rw [C.htx]
  have ht' : tx.t = s'.clock.val := by rw [C.htx]
  have hlen := C.hdlen
  split at ht
  · rename_i hempty
    have hz : ¬ s'.built.plan.text > 0#u64 := by
      rw [hseg] at hempty
      have : seg.data.length = 0 := by simpa using hempty
      intro hgt
      have : 0 < s'.built.plan.text.val := by scalar_tac
      omega
    simp only [hz, ↓reduceIte] at hls
    change t0 ≤ row'.incarnation.last_send.val
    rw [hls]
    exact h.last_send_sync C.hfour t0 ht
  · rename_i hne
    have hpos : s'.built.plan.text > 0#u64 := by
      rw [hseg] at hne
      have : seg.data.length ≠ 0 := by simpa using hne
      have : 0 < s'.built.plan.text.val := by omega
      scalar_tac
    simp only [hpos, ↓reduceIte] at hls
    change t0 ≤ row'.incarnation.last_send.val
    rw [hls]
    simp only [Option.some.injEq] at ht
    omega

/-! ## The Karn clause across the emit -/

private theorem finMask_testBit' (f : U8) :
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
  | true =>
    rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1
    cases h1
  | false =>
    rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1

private theorem u32_ofNat_mod (n : Nat) : (UInt32.ofNat n).toNat = n % 4294967296 := by
  simp [UInt32.toNat_ofNat']

private theorem ofNat_sub_val (a b : Nat) (hab : b ≤ a) (h : a - b < 4294967296) :
    (UInt32.ofNat a - UInt32.ofNat b).toNat = a - b := by
  rw [TcpLayerTopRowRecoveryKarnOnce.u32_sub_val, u32_ofNat_mod, u32_ofNat_mod]
  omega

private theorem ofNat_sub_far (a b : Nat) (hab : b < a) (h : a - b ≤ 1073741826) :
    4294967296 - 1073741826 ≤ (UInt32.ofNat b - UInt32.ofNat a).toNat := by
  rw [TcpLayerTopRowRecoveryKarnOnce.u32_sub_val, u32_ofNat_mod, u32_ofNat_mod]
  omega

private theorem ofNat_ne_of_lt (a b : Nat) (h : a < b) (h2 : b - a < 4294967296) :
    UInt32.ofNat a ≠ UInt32.ofNat b := by
  intro e
  have := congrArg UInt32.toNat e
  rw [u32_ofNat_mod, u32_ofNat_mod] at this
  omega

/-- **`RowRecovery.karn_unsampled` across the emit.** A send that occupies sequence space with
Timestamps off either retransmits below SND.MAX (the native marker clears; the send is no
once-sent sample: `TcpLayerTopRowRecoveryKarnOnce.not_sentOnce_of_outstanding`), or sends new
data from SND.MAX (the marker starts on it when idle, else is kept, and the send occupies only
new positions); any other send keeps the marker. -/
theorem emit_karn_unsampled (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    KarnUnsampled row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  obtain ⟨e1, he1, hk⟩ := sent_karn_result _ _ _ _ s'.clock row row' s'.built C.hsent
  have hev := C.hcur.end_val
  have he : e1 = end1 := UScalar.eq_of_val_eq (by rw [he1, hev])
  subst he
  have hsyn_b := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  have hfin_b := finMask_testBit' s'.built.plan.flags
  rw [hsyn_b, hfin_b] at hev
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hseglen : seg.segLen = e1.val - s'.built.plan.seq.val := by
    unfold Segment.segLen
    rw [C.hdlen, C.hsyn, C.hfin, hev]
    split_ifs <;> omega
  have hLe : seg.segLen ≤ 65537 := TcpLayerTopRowRecoveryKarnOnce.segLen_le_of_encodes C.hencs
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
  have hissUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hwf.2.1
  have hunaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := hwf.2.2.1
  have hflight : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 :=
    hwf.2.2.2.2.2.1
  have hunaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  have hseqMax : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  have hstampsEq : row'.agreed.stamps = row.agreed.stamps := by
    change row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps
    rw [C.hcore.agreed_eq]
  have hseqv : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val := C.hseq
  refine TcpLayerTopRowRecovery.karnUnsampled_sent (seq := s'.built.plan.seq.val)
    h.karn_unsampled (fun _ => C.hfour) hstampsEq C.hcur.una rfl
    (by rw [appendOwn_entries]; rfl) ?_ ?_
  · intro hoff
    change row'.incarnation.agreed.stamps = .Off at hoff
    rw [C.hcore.agreed_eq] at hoff
    by_cases hocc : e1 ≠ s'.built.plan.seq
    · have hcond : e1 ≠ s'.built.plan.seq ∧ row.incarnation.agreed.stamps = .Off := ⟨hocc, hoff⟩
      rw [ite_eq_left hcond] at hk
      have hgt : s'.built.plan.seq.val < e1.val := by
        have hne : e1.val ≠ s'.built.plan.seq.val := fun e => hocc (UScalar.eq_of_val_eq e)
        omega
      have hpos : 0 < seg.segLen := by omega
      -- an occupying plan starts at or after SND.UNA
      have hunaSeq : row.incarnation.send.una.val ≤ s'.built.plan.seq.val := by
        by_cases ht : 0 < s'.built.plan.text.val
        · exact (C.hspan ht).1
        · cases hb0 : s'.built.plan.flags.val.testBit 0
          · cases hb1 : s'.built.plan.flags.val.testBit 1
            · exfalso
              rw [hb0, hb1] at hev
              simp only [Bool.false_eq_true, ↓reduceIte] at hev
              omega
            · obtain ⟨hsi, -, -⟩ := C.hplan.1.syn_at_iss hb1
              have hsv : s'.built.plan.seq.val = row.incarnation.send.iss.val := by rw [hsi]
              rcases C.hplan.1.syn_only_at_unacked hb1 with hss | hni
              · have := (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).1 (Or.inl hss)
                have hv : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
                  congrArg UScalar.val this
                omega
              · have hv := congrArg UScalar.val hni
                omega
          · exact (C.hfinOk hb0).2.2.1
      by_cases hlt : s'.built.plan.seq.val < row.incarnation.send.max.val
      · rw [ite_eq_left hlt] at hk
        left
        -- the send retransmits SND.UNA's flight at its start
        have hissMax : row.send.iss.val < row.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
        obtain ⟨hsi, hsu, hsn, -⟩ := C.hrm0.snd_sync C.hfour hissMax
        have hout : outstanding (sndState inc.agreed (proj (entries inc.log)))
            (UInt32.ofNat s'.built.plan.seq.val) = true := by
          change outstanding (sndState inc.agreed inc.proto) _ = true
          rw [TcpLayerTopRowRecoveryKarnOnce.outstanding_iff, hsi, hsu, hsn]
          refine ⟨rfl, ?_⟩
          rw [ofNat_sub_val _ _ hunaSeq (by omega), ofNat_sub_val _ _ hunaMax (by omega)]
          omega
        have hocc' : occupies tx.seg (UInt32.ofNat s'.built.plan.seq.val) = true := by
          rw [htxseg, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseqv]
          simp only [UInt32.sub_self, UInt32.toNat_zero]
          exact hpos
        have hrst : seg.header.flags.rst = false := by
          have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
              row.send_buffer.storage = ok st :=
            ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
          exact (TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row s'.built hd.len out out' seg inc.pair C.ready C.hspan hbuf
            (C.hrm0.pair_eq C.hfour) C.hwr C.hencs).2.2.1.trans C.hplan.1.no_rst
        have hka : keepAliveForm (sndState inc.agreed (proj (entries inc.log))) tx.seg = false := by
          change keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false
          have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
            rw [hsu, hsn]
            exact ofNat_ne_of_lt _ _
              (by change row.incarnation.send.una.val < row.incarnation.send.max.val; omega)
              (by change row.incarnation.send.max.val - row.incarnation.send.una.val < 4294967296
                  omega)
          simp [keepAliveForm, hne]
        have hstream : streamSend inc.agreed (proj (entries inc.log)) tx.seg = true := by
          unfold streamSend
          rw [htxseg] at hka ⊢
          rw [hrst, hka]
          rfl
        obtain ⟨net0, -, -, het0⟩ :=
          (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
            (by rw [C.hcs_nm]; simp)
        have hshape : ShapeOk (entries inc.log) := het0.1
        have hvalid := het0.2.2.2.2.1
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := hvalid
        refine ⟨hlt, ⟨UInt32.ofNat s'.built.plan.seq.val, ?_⟩, ?_⟩
        · unfold retransmits
          rw [hstream, hocc', hout]
          rfl
        · exact TcpLayerTopRowRecoveryKarnOnce.not_sentOnce_of_outstanding inc.agreed _ _
            (entries inc.log) tx more _ hshape hevok hout hocc'
      · rw [ite_eq_right hlt] at hk
        have hseqEq : s'.built.plan.seq.val = row.incarnation.send.max.val := by omega
        by_cases ha : row.incarnation.karn.active = false
        · rw [ite_eq_left ha] at hk
          right; right
          refine ⟨ha, by change row'.incarnation.karn.active = true; rw [hk], ?_⟩
          change occupies tx.seg (UInt32.ofNat (row'.incarnation.karn.seq.val - 1)) = true
          rw [hk, htxseg, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseqv]
          dsimp only
          rw [ofNat_sub_val _ _ (by omega) (by omega)]
          omega
        · rw [ite_eq_right ha] at hk
          right; left
          refine ⟨hk, fun _ => by simpa using ha, fun y hy1 hy2 hyocc => ?_⟩
          by_contra hlow
          change ¬ row.incarnation.send.max.val ≤ y at hlow
          rw [htxseg, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseqv] at hyocc
          change row'.incarnation.send.una.val ≤ y at hy1
          rw [C.hcur.una] at hy1
          have := ofNat_sub_far s'.built.plan.seq.val y (by omega) (by omega)
          omega
    · have hcond : ¬ (e1 ≠ s'.built.plan.seq ∧ row.incarnation.agreed.stamps = .Off) :=
        fun hc => hocc hc.1
      rw [ite_eq_right hcond] at hk
      have heq : e1 = s'.built.plan.seq := by
        by_contra hne; exact hocc hne
      have hz : seg.segLen = 0 := by rw [hseglen, heq]; simp
      right; left
      refine ⟨hk, fun hp => by rw [htxseg, hz] at hp; omega, fun y _ _ hy => ?_⟩
      exfalso
      rw [htxseg, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hz] at hy
      omega
  · intro act
    exact ((C.hrm0.karn_sync C.hfour).1 act).2.1

end EmitC

#print axioms lastTextSendAt_snoc_sent
#print axioms rtoRecoveryPoint_none_of_ourSyns_nil
#print axioms emit_rto_est_sync
#print axioms emit_rto_sync
#print axioms emit_last_send_sync
#print axioms sent_karn_result
#print axioms emit_karn_unsampled

end TcpLayerTopRowEmitRecords
