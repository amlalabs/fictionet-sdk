import TcpLayerTopRoundEmit
import TcpLayerTopRowEmitRecordsRecoveryOrigin
import TcpLayerTopRowEmitRecordsR1
import TcpLayerTopRowEmitRecordsRecoveryC
import TcpLayerTopRowEmitRecordsFastGate
import TcpLayerTopStreamGoBack
import TcpLayerTopRowEmitRecordsRxtHigh

/-! # TcpLayerTopRowEmitRecordsRecovery: `RowRecovery` of the changed row across a row emit

Every clause of `RowRecovery` after `Layer.emit`, from the old row's clauses and the facts of the
emit (`EmitRecCtx`): the `emit_*` theorems of `RecoveryA`, `RecoveryB`, `RecoveryB2`,
`RecoveryC` and `RecoveryOrigin`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopRowRecovery (RowRecovery)
set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The flight after the emit is within the window bound (the changed row's slot invariant). -/
private theorem emit_flight_after (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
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

/-- `plan_lost` answers a segment with text (`output.rs`: with no octet to send it answers
none). -/
private theorem plan_lost_text_pos {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : 0 < pl.text.val := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨edge, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨⟨hs, he⟩, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases TcpLayerScoreboard.ok_inj h
  · obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨text, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    split at h
    · cases TcpLayerScoreboard.ok_inj h
    · rename_i cond
      obtain ⟨p, hp, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      obtain rfl : p = pl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
      obtain ⟨-, htxt⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c hs text p hp
      rw [htxt]
      by_contra zero
      apply cond
      have t0 : text = 0#u64 := UScalar.eq_of_val_eq (by
        have : (0#u64).val = 0 := rfl
        omega)
      simp [t0]

/-- `RowRecovery.rxt_high` across the emit. A loss episode open before the send has the row in
fast recovery (`cong_sync`), where SND.NXT is SND.MAX (`fast_gate`): a segment that starts
below SND.MAX is the first unacknowledged segment again, from SND.UNA with HighRxt at or below
it (`FirstOwed`, `plan_first_rfc`), or a lost segment from at or past HighRxt (`plan_lost_kept`),
and HighRxt moves to the end of its text (`sent_rxt_frame`); the FIN it carries sits at that
end, or at SND.UNA when it goes alone. A position at or past the old SND.MAX was never resent
(`not_resent_past_nxt`). -/
theorem emit_rxt_high (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    TcpLayerTopRowRecovery.RxtHigh row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  intro hf' _ z lo hi hz
  rw [TcpLayerTopFrame.appendOwn_agreed, hent,
    TcpLayerTopRowRecovery.episodeRetransmitted_snoc] at hz
  cases hep0 : (lossEpisode inc.agreed (entries inc.log)).1 with
  | none => rw [hep0] at hz; simp at hz
  | some ep =>
  rw [hep0] at hz
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hz
  have hopen : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by rw [hep0]; rfl
  obtain ⟨issUna, unaNext, nextMax, -, spanOld⟩ := emit_send_wf C
  have una' : row'.send.una.val = row.send.una.val := congrArg UScalar.val C.hcur.una
  have max' : row'.send.max.val = max end1.val row.send.max.val := C.hcur.max_val
  have spanNew : row'.send.max.val - row'.send.una.val ≤ 1073741826 := emit_flight_after C hf'
  have zNear : z < row.send.una.val + 1073741827 := by omega
  have hseglen := emit_segLen C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have reads := emit_old_reads C
  have flagFacts : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row s'.built.plan := C.hplan.1
  -- the log's rules
  obtain ⟨net, -, -, htr⟩ := (C.hR.1 _ C.hrm0.in_names).2.2.2.2.2.2.2.2 inc (by rw [C.hcs_nm]; simp)
  have records := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- an open episode: established, in fast recovery, SND.NXT at SND.MAX
  have est : established inc.agreed inc.proto = true := by
    by_contra hne
    have none := TcpLayerTopDataGeneralGoReactInputs.lossEpisode_none_before_establishment records
      (Bool.eq_false_iff.mpr hne) C.hrm0.no_pending_obl
    rw [hep0] at none
    cases none
  obtain ⟨-, mssLe, -, -, -, fastIff, -, -⟩ := C.hrm0.cong_sync C.hfour est
  have fast : row.congestion.recovery = .Fast := fastIff.mpr (Or.inr hopen)
  have nextEq : row.send.next.val = row.send.max.val :=
    congrArg UScalar.val ((h.fast_gate C.hfour).2.2.2 fast).1
  have acked : row.send.iss.val < row.send.una.val := by
    by_contra notAcked
    have same : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
    rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).2 same with e | e | e | e
    · exact (reads.syn_sent e).not_fast fast
    · exact (reads.syn_recv_fresh e).not_fast fast
    · exact (reads.fw1_syn_cong (Or.inl e) same).1.not_fast fast
    · exact (reads.fw1_syn_cong (Or.inr e) same).1.not_fast fast
  obtain ⟨-, hsuna, hsnxt, -⟩ := C.hrm0.snd_sync C.hfour (by omega)
  have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
    (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.1
  have noSyn : s'.built.plan.flags.val.testBit 1 = false := by
    cases hb : s'.built.plan.flags.val.testBit 1 with
    | false => rfl
    | true =>
      exfalso
      have e1 := congrArg UScalar.val (flagFacts.syn_at_iss hb).1
      have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
        C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una unaNext nextMax
          (C.hcur.end_ne.mp (fun e => by
            have hev := emit_end_val C
            rw [hb] at hev
            have := congrArg UScalar.val e
            simp only [↓reduceIte] at hev
            omega))
      dsimp only [conn.Conn.send] at *
      omega
  have hend : end1.val = s'.built.plan.seq.val + s'.built.plan.text.val +
      (if s'.built.plan.flags.val.testBit 0 then 1 else 0) := by
    have hev := emit_end_val C
    rw [noSyn] at hev
    simpa using hev
  -- a segment below SND.MAX that occupies sequence space is owed again
  have resend : s'.built.plan.seq.val < row.send.max.val →
      (0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.send_cold.rxt.val ≤ s'.built.plan.seq.val ∧ row.incarnation.resend ≠ .No ∧
        (s'.built.plan.seq.val = row.send.una.val ∨ 0 < s'.built.plan.text.val) := by
    intro below occ'
    have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
      C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una unaNext nextMax occ'
    obtain ⟨src, srcEq, -, srcPlan⟩ := C.ready.plan_source occ'
    have esend : src.incarnation.send = row.incarnation.send :=
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
    have esack : src.sacked = row.sacked :=
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
    have eres : src.incarnation.resend = row.incarnation.resend :=
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) srcEq; exact e
    have ecold : src.incarnation.send_cold = row.incarnation.send_cold :=
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold) srcEq; exact e
    have emss : src.incarnation.congestion.mss = row.incarnation.congestion.mss :=
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.mss) srcEq; exact e
    have eagr : src.incarnation.agreed = row.incarnation.agreed :=
      by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.agreed) srcEq; exact e
    have issNext : row.send.iss.val ≤ row.send.next.val := Nat.le_trans issUna unaNext
    have unaMax : row.send.una.val ≤ row.send.max.val := Nat.le_trans unaNext nextMax
    have hap : TcpProtoSpec.SackRecovery.Apart
        (TcpLayerSackInv.boardOf ((runsLaw laws).view src.sacked.rows) src.sacked.len) := by
      rw [esack]; exact hinv.apart
    rcases TcpLayerTopTimersBurstSent.plan_owed_origin _ _ _ _ src s'.built.plan
        (fun _ => by rw [esend]; exact issUna) (fun _ => by rw [esend]; exact issNext)
        (fun _ _ => by rw [esend]; exact unaNext) (fun _ => by rw [esend]; exact nextMax)
        (fun _ => by rw [esend]; exact unaMax) srcPlan occ' with
      atNext | ⟨firstOwed, first⟩ | ⟨lostOwed, lost⟩
    · exfalso
      have e := congrArg UScalar.val atNext
      rw [esend] at e
      dsimp only [conn.Conn.send] at *
      omega
    · have rfirst : row.resend = .First := eres.symm.trans firstOwed
      have hlt : row.send.una.val < row.send.max.val := by
        dsimp only [conn.Conn.send] at *
        omega
      have sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc :=
        C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp)
      rcases sackRow.first_owed C.hfour rfirst hlt with
        ⟨_, _, hrxt, _⟩ | ⟨notFast, _⟩
      swap
      · exact absurd fast notFast
      obtain ⟨-, -, atUna, -⟩ := TcpLayerSackRecovery.plan_first_rfc _ _ _ _ (runsLaw laws) src
        s'.built.plan first hap (by rw [esend]; exact unaMax)
      have seqUna : s'.built.plan.seq = src.incarnation.send.una :=
        atUna (Or.inr ⟨by rw [ecold, esend]; exact hrxt, by
          rw [esack, esend]
          unfold TcpProtoSpec.SackRecovery.sacked
          rw [List.any_eq_false]
          intro r hr
          have := hinv.above r hr
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt]
          intro le
          omega⟩)
      have e := congrArg UScalar.val seqUna
      rw [esend] at e
      refine ⟨?_, fun c => (by have := rfirst.symm.trans c; cases this), Or.inl e⟩
      dsimp only [conn.Conn.send, conn.Conn.send_cold] at *
      omega
    · have rlost : row.incarnation.resend = .Lost := eres.symm.trans lostOwed
      have tpos := plan_lost_text_pos _ _ _ _ src s'.built.plan lost
      have within := TcpLayerSackRecovery.plan_lost_within _ _ _ _ (runsLaw laws) src
        s'.built.plan lost hap (fun r hr => by
          rw [esack] at hr
          show r.2 ≤ src.incarnation.send.max.val
          rw [esend]; exact (hinv.within r hr).2)
      have kept := TcpLayerSackRecovery.plan_lost_kept _ _ _ _ (runsLaw laws) src
        s'.built.plan lost hap (fun r hr => by
          rw [esack] at hr
          show src.incarnation.send.una.val ≤ r.1 ∧ r.2 ≤ src.incarnation.send.max.val
          rw [esend]
          exact ⟨Nat.le_of_lt (hinv.above r hr), (hinv.within r hr).2⟩)
        (by have := within.2.2; omega)
        (by
          show src.incarnation.agreed.send_mss.val ≤ src.incarnation.congestion.mss.val
          rw [eagr, emss]; exact mssLe)
      obtain ⟨_, _, _, rxtLe, _, _⟩ := TcpLayerScoreboard.rule1Kept_iff.mp kept.1.1
      have rxtLe' : src.incarnation.send_cold.rxt.val ≤ s'.built.plan.seq.val := rxtLe
      rw [ecold] at rxtLe'
      exact ⟨rxtLe', fun c => (by have := rlost.symm.trans c; cases this), Or.inr tpos⟩
  -- HighRxt after the send
  have rxtF := TcpLayerTopTimersBurstSent.sent_rxt_frame _ _ _ _ s'.clock row row' s'.built
    C.hsent C.ready.rto_ge
  -- the FIN a segment below SND.MAX carries is the one sent before, at the end of its text
  have finAt : s'.built.plan.seq.val < row.send.max.val →
      s'.built.plan.flags.val.testBit 0 = true →
      ∃ p, row.send.fin = .Sent p ∧ p.val = s'.built.plan.seq.val + s'.built.plan.text.val := by
    intro below finBit
    cases hf : row.incarnation.send.fin with
    | None => exact absurd hf (C.hfinOk finBit).1
    | Queued =>
      exfalso
      have e := congrArg UScalar.val (flagFacts.fin_queued_at_next finBit hf).1
      dsimp only [conn.Conn.send] at *
      omega
    | Sent at0 =>
      refine ⟨at0, rfl, ?_⟩
      rcases flagFacts.fin_sent_fresh finBit at0 hf with e | ⟨atNext, _⟩
      · exact e.symm
      · exfalso
        have e := congrArg UScalar.val atNext
        dsimp only [conn.Conn.send] at *
        omega
  rcases hz with old | new
  · -- resent in the episode before this send
    by_cases hzmax : z < row.send.max.val
    · rcases h.rxt_high C.hfour hopen z (by omega) hzmax old with below | ⟨p, hp, pz, e⟩
      · left
        rcases rxtF with ⟨keep, -⟩ | ⟨moved, sl, t, -⟩
        · have : row'.send_cold.rxt.val = row.send_cold.rxt.val := congrArg UScalar.val keep
          omega
        · have rf := (resend sl (Or.inl (Nat.pos_of_ne_zero (fun z0 =>
            t (UScalar.eq_of_val_eq (by rw [z0]; rfl)))))).1
          have : row'.send_cold.rxt.val = s'.built.plan.seq.val + s'.built.plan.text.val := moved
          omega
      · rcases rxtF with ⟨keep, -⟩ | ⟨moved, sl, t, -⟩
        · refine Or.inr ⟨p, emit_fin_kept C p hp, pz, ?_⟩
          have : row'.send_cold.rxt.val = row.send_cold.rxt.val := congrArg UScalar.val keep
          omega
        · have tpos : 0 < s'.built.plan.text.val := Nat.pos_of_ne_zero (fun z0 =>
            t (UScalar.eq_of_val_eq (by rw [z0]; rfl)))
          have rf := (resend sl (Or.inl tpos)).1
          have : row'.send_cold.rxt.val = s'.built.plan.seq.val + s'.built.plan.text.val := moved
          rcases e with e | e
          · exact Or.inr ⟨p, emit_fin_kept C p hp, pz, Or.inl (by omega)⟩
          · exact Or.inl (by omega)
    · -- at or past the old SND.MAX: never resent
      exfalso
      have shape : ShapeOk (entries inc.log) := htr.1
      have none := TcpLayerTopRowEmitRxtHigh.not_resent_past_nxt (net := net) shape
        htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
        htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hopen hsuna hsnxt (Nat.le_trans unaNext nextMax) (Nat.le_of_not_lt hzmax)
        (by dsimp only [conn.Conn.send] at *; omega)
      rw [none] at old
      cases old
  · -- this send retransmits the position
    unfold retransmits at new
    simp only [Bool.and_eq_true] at new
    obtain ⟨⟨_, hocc⟩, hout⟩ := new
    have hzmax : z < row.send.max.val := by
      change outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat z) = true at hout
      unfold outstanding at hout
      simp only [Bool.and_eq_true] at hout
      have hin := hout.2
      rw [hsuna, hsnxt, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq, UInt32.toNat_sub] at hin
      simp only [UInt32.toNat_ofNat'] at hin
      omega
    have hoccP : ¬ end1 = s'.built.plan.seq := by
      intro e
      have : tx.seg.segLen = 0 := by have := congrArg UScalar.val e; omega
      unfold occupies at hocc
      rw [this] at hocc
      simp [TcpLayerAcceptable.inRange32_eq] at hocc
    have occ' := C.hcur.end_ne.mp hoccP
    have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
      C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una unaNext nextMax occ'
    have hZseq : s'.built.plan.seq.val ≤ z ∧ z < end1.val := by
      unfold occupies at hocc
      rw [htxseg, C.hseq, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at hocc
      simp only [UInt32.toNat_ofNat'] at hocc
      rw [htxseg] at hseglen
      have seqGe' : row.send.una.val ≤ s'.built.plan.seq.val := seqGe
      omega
    have sl : s'.built.plan.seq.val < row.send.max.val := by omega
    obtain ⟨rxtLe, pending, shapeOf⟩ := resend sl occ'
    rcases rxtF with ⟨keep, why⟩ | ⟨moved, -, -, -⟩
    · -- HighRxt kept: no text, so the FIN alone, at SND.UNA
      have t0 : s'.built.plan.text.val = 0 := by
        rcases why with t0 | ge | no
        · rw [t0]; rfl
        · exact absurd ge (Nat.not_le.mpr sl)
        · exact absurd no pending
      have finBit : s'.built.plan.flags.val.testBit 0 = true := by
        cases hb : s'.built.plan.flags.val.testBit 0 with
        | true => rfl
        | false =>
          exfalso
          rw [hb] at hend
          simp only [Bool.false_eq_true, ↓reduceIte] at hend
          omega
      obtain ⟨p, hp, pv⟩ := finAt sl finBit
      rw [finBit] at hend
      simp only [↓reduceIte] at hend
      refine Or.inr ⟨p, emit_fin_kept C p hp, by omega, Or.inl ?_⟩
      rcases shapeOf with atUna | tpos
      · omega
      · omega
    · have : row'.send_cold.rxt.val = s'.built.plan.seq.val + s'.built.plan.text.val := moved
      by_cases inText : z < s'.built.plan.seq.val + s'.built.plan.text.val
      · exact Or.inl (by omega)
      · have finBit : s'.built.plan.flags.val.testBit 0 = true := by
          cases hb : s'.built.plan.flags.val.testBit 0 with
          | true => rfl
          | false =>
            exfalso
            rw [hb] at hend
            simp only [Bool.false_eq_true, ↓reduceIte] at hend
            omega
        obtain ⟨p, hp, pv⟩ := finAt sl finBit
        rw [finBit] at hend
        simp only [↓reduceIte] at hend
        exact Or.inr ⟨p, emit_fin_kept C p hp, by omega, Or.inr (by omega)⟩

/-- `RowRecovery.lost_owed` across the emit. -/
theorem emit_lost_owed (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) : TcpLayerTopRowRecovery.LostFast row' := by
  intro _ lt l
  change row'.incarnation.resend = .Lost at l
  have hcur := C.hcur
  obtain ⟨hres, hcase⟩ := hcur.resend_kept (by rw [l]; intro c; cases c)
  change row'.incarnation.congestion.recovery = .Fast
  rw [hcur.recovery]
  have l0 : row.incarnation.resend = .Lost := by rw [← hres, l]
  refine h.lost_owed C.hfour ?_ l0
  have una := congrArg UScalar.val hcur.una
  have mx := hcur.max_val
  have ev := hcur.end_val
  have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := C.ready.plan_facts.seq_le_max
  change row'.incarnation.send.una.val < row'.incarnation.send.max.val at lt
  change row.incarnation.send.una.val < row.incarnation.send.max.val
  rcases hcase with ⟨hfl, ht⟩ | ⟨-, -, hlt, ht⟩
  · -- an empty ACK occupies nothing: SND.MAX kept
    rw [hfl, ht] at ev
    have z : end1.val = s'.built.plan.seq.val := by
      rw [ev]; unfold arrive.ACK arrive.SYN arrive.FIN; simp
    omega
  · -- a lost segment resent: from at or past SND.UNA, below SND.MAX
    have tpos : 0 < s'.built.plan.text.val := by
      rcases Nat.eq_zero_or_pos s'.built.plan.text.val with z | p
      · exact absurd (UScalar.eq_of_val_eq (by rw [z]; rfl)) ht
      · exact p
    have := (C.hspan tpos).1
    omega

/-- **`RowRecovery` across the emit.** -/
theorem emit_recovery (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]) where
  newreno_sync := emit_newreno_sync C h
  limited_sync := emit_limited_sync C h
  retrans_origin_sync := emit_retrans_origin_sync C h
  rto_sync := emit_rto_sync C h
  handoff_sync := emit_handoff_sync C h
  syn_resent_timeout := emit_syn_resent_timeout C h
  karn_unsampled := emit_karn_unsampled C h
  rto_est_sync := emit_rto_est_sync C h
  last_send_sync := emit_last_send_sync C h
  deferred_origin := emit_deferred_origin C h
  una_since_far := emit_una_since_far C h
  flight_cover := emit_flight_cover C h
  resent_sync := emit_resent_sync C h
  fast_gate := emit_fast_gate C h
  go_back := TcpLayerTopStreamGoBack.emit_go_back C h
  go_back_pending := TcpLayerTopStreamGoBack.emit_go_back_pending C h
  dup_idle := emit_dup_idle C h
  rxt_high := emit_rxt_high C h
  lost_owed := emit_lost_owed C h
  spec_round := TcpLayerTopRoundEmit.emit_spec_round C h h.spec_round
  r1 := emit_r1 C h

#print axioms emit_recovery

end TcpLayerTopRowEmitRecords
