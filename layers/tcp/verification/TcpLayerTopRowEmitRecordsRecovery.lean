import TcpLayerTopRowEmitRecordsRecoveryOrigin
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

/-! ## `Conn::sent` and the `COLD_IW` bit

As `sent_limBit` (`TcpLayerTopRowEmitRecordsFastGate`), for the initial window's bit: `sent_cold`
only counts under it, and `refresh_cold_mask` keeps it. -/

section IwNative

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix_karn
  sent_tail_shape)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-- The `COLD_IW` bit of a row's cold mask. -/
abbrev iwBit {B E : Type} (x : conn.Conn B E) : Nat := x.cold_mask.val &&& conn.COLD_IW.val

/-- `refresh_cold_mask` keeps the `COLD_IW` bit and every other field. -/
theorem refresh_iw (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ∃ m : U8, d = { x with incarnation.cold_mask := m } ∧ iwBit d = iwBit x := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  have kept := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_kept iR iM eR eM x m h
  refine ⟨m, rfl, ?_⟩
  have kv := congrArg UScalar.val kept
  rw [UScalar.val_and, UScalar.val_and] at kv
  have eight : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_IW.val = conn.COLD_IW.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
  change m.val &&& conn.COLD_IW.val = x.incarnation.cold_mask.val &&& conn.COLD_IW.val
  rw [← eight, ← Nat.and_assoc, ← Nat.and_assoc, kv]
/-- The cold tail of `Conn::sent_cold` keeps the `COLD_IW` bit (`refresh_cold_mask` keeps
it). -/
private theorem coldTail_iw (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    iwBit row' = iwBit row := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  have k1 : iwBit self1 = iwBit row := by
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
  have k2 : iwBit self2 = iwBit self1 := by
    split at h2
    · obtain ⟨_, _, hb⟩ := refresh_iw iR iM eR eM _ _ h2
      exact hb
    · obtain rfl := ok_inj h2; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have k5 : iwBit row' = iwBit self2 := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  rw [k5, k2, k1]

/-- `Conn::sent_cold` keeps the `COLD_IW` bit. -/
private theorem sentCold_iw (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row') :
    iwBit row' = iwBit row := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · have k := coldTail_iw iR iM eR eM _ _ _ _ _ _ h
      exact k
  · have k := coldTail_iw iR iM eR eM _ _ _ _ _ _ h
    exact k

/-- The retry block of `Conn::sent` keeps the `COLD_IW` bit. -/
private theorem tup_iw (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    iwBit (tupToConn tup) = iwBit self5 := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have htup2_c : iwBit (tupToConn tup2) = iwBit self5 := by as_aux_lemma =>
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        split at hs6_t
        · have k := sentCold_iw iR iM eR eM _ _ _ _ _ _ hs6_t
          exact k
        · obtain rfl := ok_inj hs6_t; rfl
      · obtain rfl := ok_inj htup2; rfl
    have hcold : (tupToConn tup).incarnation.cold_mask =
        (tupToConn tup2).incarnation.cold_mask := by as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
    exact (congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) hcold).trans htup2_c
  · obtain rfl := ok_inj run
    rfl

/-- The steps of `Conn::sent` after the retry block keep the `COLD_IW` bit. -/
private theorem after_tuple_iw (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    iwBit sent = iwBit before := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : iwBit coldRow = iwBit before := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact sentCold_iw iR iM eR eM _ _ _ _ _ _ coldRun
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
  have idleKept : self6.incarnation.cold_mask = coldRow.incarnation.cold_mask := by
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
  have sentMask : sent.incarnation.cold_mask = coldRow.incarnation.cold_mask := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  exact (congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) sentMask).trans coldKept

/-- **`Conn::sent` keeps the `COLD_IW` bit.** -/
theorem sent_iwBit (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    iwBit sent = iwBit old := by
  apply sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder _cold1 _karn _keep
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have T := tup_iw iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple
    tupleRun
  have A := after_tuple_iw iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  exact A.trans (T.trans (congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) mask5))

end IwNative

/-! ## The Limited Transmit credit across the emit (`LtCredit`) -/

/-- A send without SYN keeps the log's Limited Transmit verdict: no arrival, no timeout, and our
SYNs kept. -/
theorem limitedTransmitAllowed_snoc_sent {a : Agreed} {tr : List (Entry Msg)} {x : Tx}
    {m : SendMore} (hs : x.seg.isSyn = false) (h : limitedTransmitAllowed a tr = true) :
    limitedTransmitAllowed a (tr ++ [.sent x m]) = true := by
  have hr : inRecovery a (tr ++ [.sent x m]) = inRecovery a tr := by
    unfold inRecovery
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  have hd : dupAcks a (tr ++ [.sent x m]) = dupAcks a tr :=
    TcpLayerTopRowRecovery.dupAcks_snoc_nonrx a tr _ (fun _ _ e => by cases e) (fun _ e => by cases e)
  have hsa : sackAgreed (proj (tr ++ [.sent x m])) = sackAgreed (proj tr) := by
    rw [TcpLayerTopRowRecovery.proj_snoc_sent]
    unfold sackAgreed
    rw [TcpLayerTopInv.ourSyns_snoc_sent_keep _ _ hs, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
  have hn := TcpLayerTopRowRecovery.newSackInfo_snoc_not_received a tr (.sent x m)
    (fun _ _ e => by cases e)
  unfold limitedTransmitAllowed at h ⊢
  simp only at h ⊢
  rw [hr, hd, hsa, hn]; exact h

/-- Established after the emit: our SYN is acknowledged on the row (`snd_sync`). -/
theorem emit_iss_lt_una (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hest : established inc.agreed inc.proto = true) :
    row.send.iss.val < row.send.una.val := by
  have four := C.hfour
  have hrm := C.hrm0
  have issNext : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
  have nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := C.ready.next_max
  have hissMax : row.send.iss.val < row.send.max.val := by
    by_contra hle
    have hmi : row.send.max.val = row.send.iss.val := by
      change row.incarnation.send.max.val = row.incarnation.send.iss.val
      change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hle
      omega
    have hnil := (hrm.unsent_syn_no_syns four hmi).1
    have hf := sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto hnil
    unfold established at hest
    rw [hf] at hest
    simp at hest
  obtain ⟨_, _, _, hsynAcked, _⟩ := hrm.snd_sync four hissMax
  unfold established at hest
  rw [hsynAcked] at hest
  exact (by simpa using hest : _ ∧ _).2

/-- Established before the emit: the segment is no SYN (a SYN goes only at SND.NXT = ISS). -/
theorem emit_not_syn (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hest : established inc.agreed inc.proto = true) : tx.seg.isSyn = false := by
  have hiu := emit_iss_lt_una C hest
  have hflags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row s'.built.plan := C.hplan.1
  have unaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := by
    obtain ⟨_, _, h, _⟩ := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
    exact h
  have htx := C.htx
  subst htx
  show seg.header.flags.syn = false
  rw [C.hsyn]
  cases hb : s'.built.plan.flags.val.testBit 1 with
  | false => rfl
  | true =>
    exfalso
    have hn : row.incarnation.send.next = row.incarnation.send.iss := by
      rcases hflags.syn_only_at_unacked hb with e | e
      · exact hflags.synSent_next_iss e
      · exact e
    have hv := congrArg UScalar.val hn
    change row.incarnation.send.iss.val < row.incarnation.send.una.val at hiu
    omega

/-- **`RowRecovery.lt_credit` across the emit**: the credit never rises (`sent_credit`), and the
log's verdict is kept by a send without SYN. -/
theorem emit_lt_credit (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    TcpLayerTopRowIwCount.LtCredit row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _ t e c
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  change established inc.agreed (proj (entries (Inc.appendOwn inc
    [.entry (.sent tx more)]).log)) = true at e
  rw [hent, TcpLayerTopRowRecovery.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.established_snoc_sent] at e
  have hcred := sent_credit _ _ _ _ s'.clock row row' s'.built C.hsent
  have c0 : row.send_cold.limited_credit ≠ 0#u8 := by
    intro z
    apply c
    apply UScalar.eq_of_val_eq
    have h1 : row'.incarnation.send_cold.limited_credit.val ≤
        row.incarnation.send_cold.limited_credit.val := hcred.1
    have h2 : row.incarnation.send_cold.limited_credit.val = 0 := by
      change row.send_cold.limited_credit.val = 0; rw [z]; rfl
    change row'.incarnation.send_cold.limited_credit.val = (0#u8 : U8).val
    have : (0#u8 : U8).val = 0 := rfl
    omega
  have ntw0 : row.state ≠ .TimeWait := fun htw0 => t (by
    change row'.incarnation.state = .TimeWait
    rcases C.hcore.state_step with e1 | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact e1.trans htw0
    all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1))
  have old := h.lt_credit C.hfour ntw0 e c0
  rw [hag, hent]
  exact limitedTransmitAllowed_snoc_sent (emit_not_syn C e) old

/-! ## The initial window's count across the emit (`IwCount`) -/

private theorem u64_max_val_iw : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

private theorem sat_add_one_val_iw (a : U64) :
    (core.num.U64.saturating_add a 1#u64).val = min 18446744073709551615 (a.val + 1) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val_iw]
  rfl

/-- Count fresh stream octets from the part of the plan past SND.MAX. -/
theorem emit_new_octets_of_established
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (live : HasFourTuple row'.state) (est : established inc.agreed inc.proto = true) :
    newOctets inc.agreed inc.proto tx.seg =
      s'.built.plan.seq.val + s'.built.plan.text.val -
        max row.incarnation.send.max.val s'.built.plan.seq.val := by
  have acked := emit_iss_lt_una C est
  have start : textStart row = row.incarnation.send.una.val := by
    unfold textStart conn.Conn.send at *
    omega
  have flight := (emit_send_wf C).2.2.2.2
  have after := emit_flight_after C live
  rw [C.hcur.max_val] at after
  have una : row'.incarnation.send.una = row.incarnation.send.una := C.hcore.send_una_eq
  rw [una] at after
  have extent : s'.built.plan.seq.val + s'.built.plan.text.val ≤ end1.val := by
    rw [C.hcur.end_val]; split <;> split <;> omega
  obtain ⟨_, _, rstBit, _⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq C.hfour) C.hwr C.hencs
  have txSeg : tx.seg = seg := congrArg Tx.seg C.htx
  have noRst : tx.seg.header.flags.rst = false := by
    rw [txSeg, rstBit]
    exact C.hplan.1.no_rst
  apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore C.hfour C.hrm0 noRst
    (by rw [txSeg]; exact C.hseq) (by rw [txSeg]; exact C.hdlen)
  · intro syn
    rw [txSeg] at syn
    exact (C.hplan.1.syn_at_iss (C.hsyn.symm.trans syn)).2.1
  · intro positive
    rw [start]
    exact (C.hspan positive).1
  · intro _
    exact C.ready.plan_facts.seq_le_max
  · intro positive
    rw [start]
    exact (C.hspan positive).2.1
  · intro _
    change s'.built.plan.seq.val + s'.built.plan.text.val ≤
      row.incarnation.send.una.val + 2147483648
    omega
  · change row.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648
    change row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 at flight
    omega

/-- An emit of new text has queued text past SND.MAX. -/
theorem emit_iw_queued
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (live : HasFourTuple row'.state) (est : established inc.agreed inc.proto = true)
    (newText : 0 < newOctets inc.agreed inc.proto tx.seg) :
    row.send.max.val < textStart row + row.send_buffer.len.val := by
  rw [emit_new_octets_of_established C live est] at newText
  have positive : 0 < s'.built.plan.text.val := by omega
  have span := (C.hspan positive).2.1
  have start : row.incarnation.send.una.val ≤ textStart row := Nat.le_max_left _ _
  unfold conn.Conn.send
  omega

/-- **`RowRecovery.iw_count` across the emit.** A send keeps SND.UNA, the ISS, the bit
(`sent_iwBit`), the congestion state and our SYNs (no SYN once established); a send of new text
under the bit extends SND.MAX and is counted natively (`sent_initial_count`), and the count stays
below the new octets sent, so the native count does not saturate (`sentNew_le_max`). -/
theorem emit_iw_count (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    TcpLayerTopRowIwCount.IwCount row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro f t e d r q
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproto : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [TcpLayerTopFrame.appendOwn_proto]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  rw [hag, hproto, TcpLayerTopTimersSendRfc.established_snoc_sent] at e
  rw [hag, hproto] at d
  rw [hag, hent] at r
  have d0 : firstDataAcked inc.agreed inc.proto = false := by
    cases hd0 : firstDataAcked inc.agreed inc.proto with
    | false => rfl
    | true =>
      rw [TcpLayerTopRowIwCount.firstDataAcked_append _ _ _ hd0] at d
      exact absurd d (by simp)
  have r0 := TcpLayerTopRowRecovery.recoveryEntered_false_of_append _ _ _ r
  have ntw0 : row.state ≠ .TimeWait := fun htw0 => t (by
    change row'.incarnation.state = .TimeWait
    rcases C.hcore.state_step with e1 | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact e1.trans htw0
    all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1))
  have hnosyn := emit_not_syn C e
  have hcur := C.hcur
  have huna : row'.send.una = row.send.una := C.hcore.send_una_eq
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hlen : row'.send_buffer.len = row.send_buffer.len := by
    rw [C.hcore.send_buffer_eq]
  have hmaxv : row'.incarnation.send.max.val = max end1.val row.incarnation.send.max.val :=
    hcur.max_val
  have hmaxle : row.send.max.val ≤ row'.send.max.val := by
    change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hmaxv]; exact Nat.le_max_right _ _
  have hts : textStart row' = textStart row := by unfold textStart; rw [huna, hiss]
  have q0 : row.send.fin = .None ∨ row.send.max.val < textStart row + row.send_buffer.len.val := by
    rcases q with q | q
    · left
      have hf := C.hpost.fin_eq
      change row'.incarnation.send.fin = .None at q
      rw [q] at hf
      split at hf
      · cases hf
      · exact hf.symm
    · right
      rw [hts, hlen] at q
      omega
  obtain ⟨m1, u1, i1, l1⟩ := h.iw_count C.hfour ntw0 e d0 r0 q0
  have hbit : (row'.cold_mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val) :=
    sent_iwBit _ _ _ _ s'.clock row row' s'.built C.hsent
  refine ⟨by rw [hbit]; exact m1, by rw [huna, hiss]; exact u1, ?_, ?_⟩
  · -- the count
    obtain ⟨endSeq, cursor2, count⟩ := TcpLayerTopTimersBurstSent.sent_initial_count _ _ _ _
      s'.clock row row' s'.built C.ready.rto_ge C.hsent
    have hev : endSeq.val = end1.val := by rw [cursor2.end_val, hcur.end_val]
    have hB : ((row.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8) = true := by
      apply bne_iff_ne.mpr
      intro z
      apply m1
      have hz := congrArg UScalar.val z
      rw [UScalar.val_and] at hz
      exact hz
    have hA : ((row.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8) = true := by
      apply bne_iff_ne.mpr
      intro z
      apply m1
      have hz := congrArg UScalar.val z
      rw [UScalar.val_and] at hz
      have eight : (conn.COLD_TX ||| conn.COLD_IW).val &&& conn.COLD_IW.val = conn.COLD_IW.val := by
        unfold conn.COLD_TX conn.COLD_IW; decide
      change row.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0
      rw [← eight, ← Nat.and_assoc, hz]
      simp
    simp only [hA, hB, ↓reduceIte] at count
    have mono : row.incarnation.send_cold.iw_sent.val ≤ row'.incarnation.send_cold.iw_sent.val := by
      rw [count]
      split
      · unfold TcpLayerTopTimersEmitSent.scIW
        split
        · rw [sat_add_one_val_iw]
          have := row.incarnation.send_cold.iw_sent.hBounds
          scalar_tac
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    -- the count stays within the new octets sent, so within SND.MAX
    have hbound : TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log ++ [.sent tx more]) ≤
        row'.send.max.val := by
      have h1 := iwSends_le_sentNew inc.agreed (entries inc.log ++ [.sent tx more])
      have h2 := sentNew_le_max C.hrm' f (by
        change row'.incarnation.send.una.val ≤ row'.incarnation.send.max.val
        rw [C.hcore.send_una_eq, hmaxv]
        exact Nat.le_trans C.ready.una_max (Nat.le_max_right _ _))
      rw [hag, hent] at h2
      omega
    change TcpLayerTopRowIwCount.iwSends inc.agreed (entries (Inc.appendOwn inc
      [.entry (.sent tx more)]).log) ≤ row'.incarnation.send_cold.iw_sent.val
    rw [hent]
    rw [TcpLayerTopRowIwCount.iwSends_snoc] at hbound ⊢
    dsimp only at hbound ⊢
    split
    · rename_i hc
      rw [ite_eq_left hc] at hbound
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hnew := hc.2
      change 0 < newOctets inc.agreed inc.proto tx.seg at hnew
      rw [emit_new_octets_of_established C f e] at hnew
      have extent : s'.built.plan.seq.val + s'.built.plan.text.val ≤ end1.val := by
        rw [hcur.end_val]; split <;> split <;> omega
      have htext : s'.built.plan.text > 0#u64 := by
        change (0#u64 : U64).val < s'.built.plan.text.val
        have : (0#u64 : U64).val = 0 := rfl
        omega
      have hgt : endSeq > row.incarnation.send.max := by
        change row.incarnation.send.max.val < endSeq.val
        omega
      have hiw' : row'.incarnation.send_cold.iw_sent.val =
          min 18446744073709551615 (row.incarnation.send_cold.iw_sent.val + 1) := by
        rw [count]
        simp only [htext, ↓reduceIte]
        unfold TcpLayerTopTimersEmitSent.scIW
        simp only [htext, hgt, decide_true, Bool.and_self, ↓reduceIte]
        exact sat_add_one_val_iw _
      have hmaxB : row'.incarnation.send.max.val ≤ 18446744073709551615 := by
        have := row'.incarnation.send.max.hBounds
        scalar_tac
      change TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) ≤
        row.incarnation.send_cold.iw_sent.val at i1
      change _ ≤ row'.incarnation.send.max.val at hbound
      rw [hiw']
      omega
    · change TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) ≤
        row.incarnation.send_cold.iw_sent.val at i1
      omega
  · intro hs
    rw [hproto] at hs
    have hs0 : synLost inc.proto = true := by
      unfold synLost at hs ⊢
      rw [TcpLayerTopInv.ourSyns_snoc_sent_keep _ _ hnosyn,
        TcpLayerTopTimersSendRfc.rxs_snoc_sent] at hs
      exact hs
    have hcg : row'.incarnation.congestion = row.incarnation.congestion := C.hpost.congestion_eq
    obtain ⟨a1, b1⟩ := l1 hs0
    change row'.incarnation.congestion.cwnd.val ≤ row'.incarnation.congestion.mss.val ∧
      row'.incarnation.congestion.recovery ≠ .Timeout
    rw [hcg]
    exact ⟨a1, b1⟩

/-- **`RowRecovery` across the emit.** -/
theorem emit_recovery (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]) where
  iw_count := emit_iw_count C h
  lt_credit := emit_lt_credit C h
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

#print axioms emit_recovery

end TcpLayerTopRowEmitRecords
