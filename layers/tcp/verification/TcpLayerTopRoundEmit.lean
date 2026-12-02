import TcpLayerTopRowRecoveryRound
import TcpLayerTopRoundPlan
import TcpLayerTopRoundSentUntil
import TcpLayerTopTimersRowEmitResidualCongGateSpec
import TcpLayerTopTimersRowEmitResidualCongWrap
import TcpLayerTopRowEmitRecordsFastGate
import TcpLayerTopTimersOfferRow

/-! # TcpLayerTopRoundEmit: the open recovery rounds across a row emit

`SpecRound` (`TcpLayerTopRowRecoveryRound`) at the send of one emitted segment:

* `recoveryRoundOk_at_emit`: `RecoveryRoundOk` of the log with the send appended, from the old
  log's, the open rounds' room (`SpecRound` of the old row) and what the planner sends in fast
  recovery;
* `specRound_after_emit`: `SpecRound` of the row after `Conn::sent` against the log with the
  send appended.

The planner's part is one hypothesis, `FastPlanKind`, read on the row the plan was made on
(`PreparedRowReady.plan_source`): a plan in fast recovery is quiet, the first unacknowledged
segment owed again (`plan_first`), a lost segment owed while the round has room, or a plan of
new sequence space at SND.NXT while the round has room and, without SACK, neither a partial
ACK was seen nor the first resend is owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_proto)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmitResidual (PlanQuiet)
open TcpLayerTopRowRecovery
open TcpLayerTopRoundSpec
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRoundEmit

open TcpLayerTopRoundPlan (FastPlanKind plan_fast_kind)

/-! ## Segment and position facts -/

private theorem segLen_zero_of_quiet {pl : output.Plan} {seg : Segment}
    (hq : PlanQuiet pl) (hdlen : seg.data.length = pl.text.val)
    (hsyn_bit : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : seg.header.flags.fin = pl.flags.val.testBit 0) : seg.segLen = 0 := by
  obtain ⟨ht, hf⟩ := hq
  have hv : (pl.flags &&& (arrive.SYN ||| arrive.FIN)).val = 0 := by rw [hf]; rfl
  rw [UScalar.val_and, UScalar.val_or] at hv
  have hs : arrive.SYN.val = 2 := by unfold arrive.SYN; rfl
  have hfn : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
  rw [hs, hfn] at hv
  have h3 : (2 ||| 1 : Nat) = 3 := by decide
  rw [h3, show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] at hv
  have b0 : pl.flags.val.testBit 0 = false := by
    rw [Nat.testBit_zero]; simp only [decide_eq_false_iff_not]; omega
  have b1 : pl.flags.val.testBit 1 = false := by
    rw [Nat.testBit_succ, Nat.testBit_zero]; simp only [decide_eq_false_iff_not]; omega
  unfold Segment.segLen
  rw [hdlen, hsyn_bit, hfin_bit, b0, b1, ht]
  rfl

/-- A segment with sequence space has text, the FIN bit or the SYN bit. -/
private theorem occ_bits {pl : output.Plan} {seg : Segment}
    (hdlen : seg.data.length = pl.text.val)
    (hsyn_bit : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : seg.header.flags.fin = pl.flags.val.testBit 0) (hpos : 0 < seg.segLen) :
    0 < pl.text.val ∨ pl.flags.val.testBit 0 = true ∨ pl.flags.val.testBit 1 = true := by
  rcases Nat.eq_zero_or_pos pl.text.val with ht | ht
  · cases b0 : pl.flags.val.testBit 0
    · cases b1 : pl.flags.val.testBit 1
      · exfalso
        have : seg.segLen = 0 := by
          unfold Segment.segLen
          rw [hdlen, hsyn_bit, hfin_bit, b0, b1, ht]
          rfl
        omega
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl ht

/-- `plan_again`'s FIN goes only with a sent FIN at the segment's end. -/
private theorem plan_again_fin {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok p)
    (hfin : p.flags.val.testBit 0 = true) :
    ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ p.seq = start ∧ p.text = text ∧
      start.val + text.val = at0.val := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, hfin_run, h⟩ := bind_ok_inv h
  obtain ⟨flags, hflags, h⟩ := bind_ok_inv h
  have hfl : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK := by
    split at hflags <;> (obtain rfl := ok_inj hflags; first | exact Or.inl rfl | exact Or.inr rfl)
  split at h
  · rename_i hf
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := ok_inj h
    cases hc : c.incarnation.send.fin with
    | None => rw [hc] at hfin_run; obtain rfl := ok_inj hfin_run; cases hf
    | Queued => rw [hc] at hfin_run; obtain rfl := ok_inj hfin_run; cases hf
    | Sent at0 =>
      rw [hc] at hfin_run
      obtain ⟨i, hi, hfin_run⟩ := bind_ok_inv hfin_run
      obtain rfl := ok_inj hfin_run
      have hi' : i = at0 := by simpa using hf
      subst hi'
      have hv := TcpLayerScoreboard.add_ok _ _ _ hi
      exact ⟨i, rfl, rfl, rfl, hv.symm⟩
  · obtain rfl := ok_inj h
    exfalso
    rcases hfl with rfl | rfl
    · revert hfin; dsimp only; unfold arrive.ACK arrive.PSH; decide
    · revert hfin; dsimp only; unfold arrive.ACK; decide

/-- A segment `plan_first` gives with no text carries a sent FIN at its start. -/
private theorem plan_first_fin_at {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) (ht : pl.text.val = 0) :
    ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ pl.seq.val = at0.val := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    simp at ht
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨p, hp, h⟩ := bind_ok_inv h
    obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · cases (ok_inj h)
    · rename_i hne
      obtain rfl := Option.some.inj (ok_inj h)
      have hfinb : p.flags.val.testBit 0 = true := by
        have ht0 : p.text = 0#u64 := UScalar.eq_of_val_eq (by simpa using ht)
        have hi7' : i7 = p.flags &&& arrive.FIN := by simpa [lift] using hi7.symm
        have hne' : (p.flags &&& arrive.FIN).val ≠ 0 := by
          intro h0
          apply hne
          have h0' : p.flags &&& arrive.FIN = 0#u8 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
          simp [ht0, hi7', h0']
        rw [UScalar.val_and] at hne'
        have hfn : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
        rw [hfn, Nat.and_one_is_mod] at hne'
        rw [Nat.testBit_zero]; simp only [decide_eq_true_eq]; omega
      obtain ⟨at0, hat, hseq, htext, hsum⟩ := plan_again_fin iR iM eR eM _ _ _ p hp hfinb
      refine ⟨at0, hat, ?_⟩
      rw [hseq, ← hsum, ← htext, ht, Nat.add_zero]

/-- A position in `[SND.UNA, SND.NXT)` of the log's send state is outstanding. -/
private theorem outstanding_of_between (st : SndState) (U N Y : Nat)
    (hiss : st.iss.isSome = true) (hU : st.una = UInt32.ofNat U) (hN : st.nxt = UInt32.ofNat N)
    (hle : U ≤ Y) (hlt : Y < N) (hspan : N - U < 4294967296) :
    outstanding st (UInt32.ofNat Y) = true := by
  unfold outstanding
  rw [Bool.and_eq_true]
  refine ⟨hiss, ?_⟩
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq, hU, hN, UInt32.toNat_sub]
  simp only [UInt32.toNat_ofNat', Nat.reducePow]
  omega

/-- SND.NXT of the log's send state is not outstanding. -/
private theorem not_outstanding_nxt (st : SndState) (U N : Nat)
    (hU : st.una = UInt32.ofNat U) (hN : st.nxt = UInt32.ofNat N) :
    outstanding st (UInt32.ofNat N) = false := by
  unfold outstanding
  rw [Bool.and_eq_false_iff]
  right
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_false_iff_not, hU, hN, UInt32.toNat_sub]
  simp only [UInt32.toNat_ofNat', Nat.reducePow]
  omega

private theorem sat_add_one_val (a : U64) :
    (core.num.U64.saturating_add a 1#u64).val = min 18446744073709551615 (a.val + 1) := by
  rw [core.num.U64.saturating_add_val_eq]
  have : UScalar.max .U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  rw [this]
  rfl

theorem PartialRounds.mono {a : Agreed} {tr : List (Entry Msg)} {n b una : Nat}
    {first first' notYet notYet' : Prop} (h : PartialRounds a tr n b una first notYet)
    (hf : first' → first) (hny : notYet' → notYet) :
    PartialRounds a tr n b una first' notYet' := by
  intro i s ho
  obtain ⟨c1, r, f, ny⟩ := h i s ho
  exact ⟨c1, r, fun h' => f (hf h'), fun h' => ny (hny h')⟩

section Emit

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
  {inc : Inc Msg} {plan : output.Plan} {tx : Tx} {more : SendMore}

/-- The planning row's kind read on the row, for a segment with sequence space: the first
resend (below SND.MAX, at SND.UNA with an empty scoreboard), a lost segment with room in the
round, or new sequence space at SND.NXT with room and, without SACK, before the first partial
ACK and with no first resend owed. -/
private theorem kind_at_row
    (hap : TcpProtoSpec.SackRecovery.Apart
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len))
    (hunamax : row.send.una.val ≤ row.send.max.val)
    (hfin_lt : ∀ at0 : U64, row.send.fin = .Sent at0 → at0.val < row.send.max.val)
    (hkind : (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ source : conn.Conn Bf Rn,
        ({ source with incarnation.congestion.cwnd := row.incarnation.congestion.cwnd, incarnation.cc := row.incarnation.cc, now := row.now } : conn.Conn Bf Rn) = row ∧
        FastPlanKind bR bM eR eM source plan)
    (hdlen : tx.seg.data.length = plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = plan.flags.val.testBit 0)
    (hpos : 0 < tx.seg.segLen) :
    (row.incarnation.resend = .First ∧ plan.seq.val < row.send.max.val ∧
      (row.sacked.len.val = 0 → plan.seq = row.send.una)) ∨
    (row.incarnation.resend = .Lost ∧
      row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val) ∨
    (row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val ∧
      ¬ (row.congestion.repair = .Partial ∧
        (row.send_cold.ep_partial = .Seen ∨ row.incarnation.resend = .First)) ∧
      plan.seq = row.send.next) := by
  have hocc : 0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    by_contra hn
    rw [not_or, Nat.not_lt, Nat.le_zero, not_not] at hn
    have := segLen_zero_of_quiet ⟨UScalar.eq_of_val_eq hn.1, hn.2⟩ hdlen hsyn_bit hfin_bit
    omega
  obtain ⟨source, hsrc, hk⟩ := hkind hocc
  have e_inc : source.incarnation.send = row.incarnation.send :=
    congrArg (fun r => r.incarnation.send) hsrc
  have e_cold : source.incarnation.send_cold = row.incarnation.send_cold :=
    congrArg (fun r => r.incarnation.send_cold) hsrc
  have e_res : source.incarnation.resend = row.incarnation.resend :=
    congrArg (fun r => r.incarnation.resend) hsrc
  have e_rep : source.incarnation.congestion.repair = row.incarnation.congestion.repair :=
    congrArg (fun r => r.incarnation.congestion.repair) hsrc
  have e_sacked : source.sacked = row.sacked := congrArg (fun r => r.sacked) hsrc
  rcases hk with hq | ⟨hres, hrun⟩ | ⟨hres, hlt⟩ | ⟨hlt, hnr, hseq⟩
  · exact absurd (segLen_zero_of_quiet hq hdlen hsyn_bit hfin_bit) (by omega)
  · left
    have hum_src : source.incarnation.send.una.val ≤ source.incarnation.send.max.val := by
      rw [e_inc]; exact hunamax
    have hap_src : TcpProtoSpec.SackRecovery.Apart
        (TcpLayerSackInv.boardOf (lwE.view source.sacked.rows) source.sacked.len) := by
      rw [e_sacked]; exact hap
    obtain ⟨-, hend, hsimple, -⟩ :=
      TcpLayerSackRecovery.plan_first_rfc bR bM eR eM lwE source plan hrun hap_src hum_src
    rw [e_inc] at hend
    simp only [e_inc, e_sacked] at hsimple
    change plan.seq.val + plan.text.val ≤ row.send.max.val at hend
    refine ⟨by rw [← e_res]; exact hres, ?_, fun h0 => hsimple (Or.inl h0)⟩
    by_cases ht : 0 < plan.text.val
    · omega
    · obtain ⟨at0, hat, hseq⟩ := plan_first_fin_at bR bM eR eM source plan hrun (by omega)
      rw [e_inc] at hat
      rw [hseq]; exact hfin_lt at0 hat
  · right; left
    rw [e_res] at hres; rw [e_cold] at hlt
    exact ⟨hres, hlt⟩
  · right; right
    unfold TcpLayerTopRoundPlan.Repairing at hnr
    rw [e_cold] at hlt; rw [e_cold, e_rep, e_res] at hnr; rw [e_inc] at hseq
    exact ⟨hlt, hnr, hseq⟩

/-- **`RecoveryRoundOk` with the emitted send appended.** `hepEst`: a loss episode runs only
on an established connection. -/
theorem recoveryRoundOk_at_emit
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hLR : RecoveryRoundOk inc.agreed (entries inc.log) tcpEndpointConfig.rto)
    (hround : SpecRound row inc) (hgateRow : FastGate row inc)
    (hepEst : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
      established inc.agreed inc.proto = true)
    (hap : TcpProtoSpec.SackRecovery.Apart
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len))
    (hunamax : row.send.una.val ≤ row.send.max.val)
    (hfin_lt : ∀ at0 : U64, row.send.fin = .Sent at0 → at0.val < row.send.max.val)
    (hkind : row.congestion.recovery = .Fast →
      (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ source : conn.Conn Bf Rn,
        ({ source with incarnation.congestion.cwnd := row.incarnation.congestion.cwnd, incarnation.cc := row.incarnation.cc, now := row.now } : conn.Conn Bf Rn) = row ∧
        FastPlanKind bR bM eR eM source plan)
    (hdlen : tx.seg.data.length = plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = plan.flags.val.testBit 0) :
    RecoveryRoundOk inc.agreed (entries inc.log ++ [.sent tx more]) tcpEndpointConfig.rto := by
  refine recoveryRoundOk_snoc_of_rounds (b := row.send_cold.ep_seg_budget.val) hLR ?_ ?_
  · intro ep hep
    have hest := hepEst (by rw [hep]; rfl)
    obtain ⟨-, -, -, -, -, -, -, hepP, -⟩ := hrm0.cong_sync hft hest
    exact (hepP ep hep).2.2.2.2.1
  · intro _ hl hsome i s ho
    have hest := hepEst hsome
    obtain ⟨-, -, -, -, -, hfi, -, -, -⟩ := hrm0.cong_sync hft hest
    have hfast : row.congestion.recovery = .Fast := hfi.mpr (Or.inr hsome)
    obtain ⟨hS, hP⟩ := hround hft hest hsome hfast
    obtain ⟨-, -, -, hfa⟩ := hgateRow hft
    obtain ⟨-, -, -, -, hfirstG, -⟩ := hfa hfast
    have hk := kind_at_row (bR := bR) (bM := bM) (eR := eR) (eM := eM) hap hunamax hfin_lt (hkind hfast)
      hdlen hsyn_bit hfin_bit hl
    cases hrep : row.congestion.repair with
    | Sack =>
      have hc := (hS hrep i s ho).1
      rcases hk with ⟨hres, -, -⟩ | ⟨-, hlt⟩ | ⟨hlt, -, -⟩
      · rcases hfirstG hres with hlt | ⟨hp, -⟩
        · omega
        · rw [hrep] at hp; cases hp
      · omega
      · omega
    | Partial =>
      obtain ⟨hnl, -, hPR⟩ := hP hrep
      obtain ⟨c1, -, f, ny⟩ := hPR i s ho
      rcases hk with ⟨hres, -, -⟩ | ⟨hres, -⟩ | ⟨hlt, hnr, -⟩
      · cases hpa : row.send_cold.ep_partial with
        | NotYet =>
          have hc := (ny hpa).1
          rcases hfirstG hres with hlt | ⟨-, hseen⟩
          · omega
          · rw [hpa] at hseen; cases hseen
        | Seen => exact c1 (f hres)
      · exact absurd hres hnl
      · cases hpa : row.send_cold.ep_partial with
        | NotYet => have hc := (ny hpa).1; omega
        | Seen => exact absurd ⟨hrep, Or.inl hpa⟩ hnr

/-- **`SpecRound` after the emit.** `row'` is the row after `Conn::sent` and the log gains the
send. `htx_t`: the send is logged at the clock `Conn::sent` ran with.
`hboard`: without SACK the scoreboard is empty. -/
theorem specRound_after_emit {built : output.Built} {now end1 : U64} {len : Usize}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (h : RowRecovery row inc) (hround : SpecRound row inc)
    (hsound : ColdMaskSound row)
    (hap : TcpProtoSpec.SackRecovery.Apart
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len))
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hunamax : row.send.una.val ≤ row.send.max.val)
    (hmax_span : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hsyn_una : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (hntw : (0 < built.plan.text.val ∨
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) → row.state ≠ .TimeWait)
    (hfin_lt : ∀ at0 : U64, row.send.fin = .Sent at0 → at0.val < row.send.max.val)
    (hkind : row.congestion.recovery = .Fast →
      (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ source : conn.Conn Bf Rn,
        ({ source with incarnation.congestion.cwnd := row.incarnation.congestion.cwnd, incarnation.cc := row.incarnation.cc, now := row.now } : conn.Conn Bf Rn) = row ∧
        FastPlanKind bR bM eR eM source built.plan)
    (hff : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row built.plan)
    (hfinOk : TcpLayerSegmentFin.FinOk row built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (hcur : SentCursor row built.plan row' end1)
    (hcong_eq : row'.congestion = row.congestion)
    (hrun : output.Conn.sent bR bM eR eM row built now = ok row')
    (hseqw : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hseglen : built.plan.seq.val + tx.seg.segLen = end1.val)
    (hdlen : tx.seg.data.length = built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (hstream : established inc.agreed inc.proto = true → 0 < tx.seg.segLen →
      streamSend inc.agreed inc.proto tx.seg = true)
    (htx_t : tx.t = now.val)
    (hrto : 1000 ≤ row.incarnation.rtt.rto.val)
    (rttBounded : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hboard : row.state ≠ .TimeWait → row.congestion.recovery = .Fast →
      row.congestion.repair = .Partial → row.sacked.len.val = 0)
    (ready : TcpLayerTopTimersBurstHost.PreparedRowReady bR bM eR eM row built len)
    (reads : TcpLayerTopRowReads.RowReads row inc)
    (unaNext : row.send.una.val ≤ row.send.next.val) :
    SpecRound row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _ hest' hsome' hfast'
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hproto : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  rw [hproto, TcpLayerTopTimersSendRfc.established_snoc_sent] at hest'
  rw [hent, lossEpisode_snoc_sent_fst] at hsome'
  have hest : established inc.agreed inc.proto = true := hest'
  have hsome : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := hsome'
  have hfast : row.congestion.recovery = .Fast := hcur.recovery.symm.trans hfast'
  rw [hent]
  obtain ⟨hS, hP⟩ := hround hft hest hsome hfast
  obtain ⟨-, -, -, hfa⟩ := h.fast_gate hft
  obtain ⟨hnm, -, -, -, hfirstG, -⟩ := hfa hfast
  have hrep_eq : row'.congestion.repair = row.congestion.repair := by rw [hcong_eq]
  have huna : row'.send.una.val = row.send.una.val := congrArg UScalar.val hcur.una
  have hpart : row'.send_cold.ep_partial = row.send_cold.ep_partial :=
    (TcpLayerTopRowEmitRecords.sent_credit bR bM eR eM now row row' built hrun).2
  obtain ⟨e1, he1, -, -, hbud, -, -, hcnt, hkp⟩ :=
    TcpLayerTopTimersRowEmitResidual.sent_cong bR bM eR eM now row row' built hrun hsound
  have he : e1.val = end1.val := by rw [he1, hcur.end_val]
  have hbudv : row'.send_cold.ep_seg_budget.val = row.send_cold.ep_seg_budget.val := by
    change row'.incarnation.send_cold.ep_seg_budget.val = row.incarnation.send_cold.ep_seg_budget.val
    rw [hbud]
  have hkeptRes : row'.incarnation.resend ≠ .No →
      row'.incarnation.resend = row.incarnation.resend := fun hne => (hcur.resend_kept hne).1
  have hiss_lt := TcpLayerTopTimersBurstHost.established_row_una_gt_iss hrm0 hft hest hiss_una
    hunamax
  obtain ⟨hiss_s, huna_s, hnxt_s⟩ :=
    TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hrm0 hft (by omega)
  have hnss : row.state ≠ .SynSent := fun hs => by
    have := congrArg UScalar.val (hsyn_una (Or.inl hs)); omega
  have hnl' : row.congestion.repair = .Partial → row.incarnation.resend ≠ .Lost →
      row'.incarnation.resend ≠ .Lost := by
    intro _ hnl hl'
    have := hkeptRes (by rw [hl']; intro c; cases c)
    rw [hl'] at this
    exact hnl this.symm
  have hfirst_of : row'.incarnation.resend = .First → row.incarnation.resend = .First := by
    intro hf'
    have := hkeptRes (by rw [hf']; intro c; cases c)
    rw [hf'] at this
    exact this.symm
  by_cases hlen : 0 < tx.seg.segLen
  · have hstr : streamSend inc.agreed (proj (entries inc.log)) tx.seg = true := hstream hest hlen
    obtain ⟨hn', hlast', -⟩ := hcnt ⟨hfast, by omega⟩
    have hnv : row'.send_cold.ep_seg_sent.val =
        min 18446744073709551615 (row.send_cold.ep_seg_sent.val + 1) := by
      change row'.incarnation.send_cold.ep_seg_sent.val = _
      rw [hn']; exact sat_add_one_val _
    have hlastv : row'.send_cold.ep_last_seq.val = built.plan.seq.val := by
      change row'.incarnation.send_cold.ep_last_seq.val = _
      rw [hlast']
    have hbnd := row.send_cold.ep_seg_budget.hBounds
    simp only [UScalarTy.numBits] at hbnd
    have hk := kind_at_row (bR := bR) (bM := bM) (eR := eR) (eM := eM) hap hunamax hfin_lt (hkind hfast)
      hdlen hsyn_bit hfin_bit hlen
    have hocc : 0 < built.plan.text.val ∨
        (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
      by_contra hn
      rw [not_or, Nat.not_lt, Nat.le_zero, not_not] at hn
      have := segLen_zero_of_quiet ⟨UScalar.eq_of_val_eq hn.1, hn.2⟩ hdlen hsyn_bit hfin_bit
      omega
    have hge : row.send.una.val ≤ built.plan.seq.val := by
      rcases occ_bits hdlen hsyn_bit hfin_bit hlen with ht | hb0 | hb1
      · exact (hspan ht).1
      · exact (hfinOk hb0).2.2.1
      · exfalso
        rcases hff.syn_only_at_unacked hb1 with hs | hs
        · exact hnss hs
        · have h1 := congrArg UScalar.val hs
          have h2 := congrArg UScalar.val hnm
          change row.send.next.val = row.send.iss.val at h1
          omega
    refine ⟨fun hrep' => ?_, fun hrep' => ?_⟩
    · have hrep : row.congestion.repair = .Sack := by rw [← hrep_eq]; exact hrep'
      have hlt : row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val := by
        rcases hk with ⟨hres, -, -⟩ | ⟨-, hlt⟩ | ⟨hlt, -, -⟩
        · rcases hfirstG hres with hlt | ⟨hp, -⟩
          · exact hlt
          · rw [hrep] at hp; cases hp
        · exact hlt
        · exact hlt
      rw [huna]
      refine SackRounds.snoc_sent (hS hrep) (by omega)
        (TcpLayerTopRoundSentUntil.sent_round_until_mono bR bM eR eM now row row' built hrun
          hsound) (fun _ => by omega) ?_
      intro _ _ _
      refine ⟨by omega, ?_, ?_, by omega⟩
      · have hon := hrm0.repair_sack_sync hft hrep
        obtain ⟨hpeer, hours⟩ := hrm0.agreed_sack_sync hft hnss (hntw hocc)
        have hne : ourSyns inc.proto ≠ [] := by
          intro hnil
          have hsa := TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil inc.agreed _ hnil
          have hest2 := hest
          unfold established at hest2
          rw [hsa] at hest2
          simp at hest2
        show sackAgreed inc.proto = true
        unfold sackAgreed
        rw [hours hon hne, hpeer.mp hon]
        rfl
      · intro finite
        have hu := TcpLayerTopRoundSentUntil.sent_round_until bR bM eR eM now row row' built inc
          hrun hsound hft h.rto_est_sync hfast end1.val hcur.end_val (by omega) hrto rttBounded finite
        unfold roundTripAt
        rw [List.take_length, htx_t]
        exact hu
    · have hrep : row.congestion.repair = .Partial := by rw [← hrep_eq]; exact hrep'
      obtain ⟨hnl, hny0, hPR⟩ := hP hrep
      refine ⟨hnl' hrep hnl, fun _ hz => ?_, ?_⟩
      · exfalso; rw [hnv] at hz; omega
      · rw [huna, hbudv, hpart]
        rcases hk with ⟨hres, hsm, hseq0⟩ | ⟨hres, -⟩ | ⟨hlt, hnr, hseqn⟩
        · have hsv : built.plan.seq.val = row.send.una.val :=
            congrArg UScalar.val (hseq0 (hboard (hntw hocc) hfast hrep))
          have hres' : ¬ row'.incarnation.resend = .First := by
            intro hf'
            obtain ⟨-, hc⟩ := hcur.resend_kept (by rw [hf']; intro c; cases c)
            rcases hc with ⟨hfl, ht⟩ | ⟨hl, -⟩
            · have hq : PlanQuiet built.plan := ⟨ht, by rw [hfl]; unfold arrive.ACK arrive.SYN arrive.FIN; decide⟩
              have := segLen_zero_of_quiet hq hdlen hsyn_bit hfin_bit
              omega
            · rw [hres] at hl; cases hl
          refine PartialRounds.mono (PartialRounds.snoc_retx hPR hres hstr hlen ?_ ?_ ?_)
            (fun hf' => absurd hf' hres') (fun x => x)
          · show outstanding (sndState inc.agreed inc.proto) tx.seg.header.seq = true
            rw [hseqw]
            exact outstanding_of_between _ row.send.una.val row.send.max.val _
              (by rw [hiss_s]; rfl) huna_s hnxt_s (by omega) hsm (by omega)
          · rw [hseqw, hsv]
          · intro hny
            refine ⟨hny, ?_⟩
            rcases hfirstG hres with hlt | ⟨-, hseen⟩
            · rw [hnv]; omega
            · rw [hny] at hseen; cases hseen
        · exact absurd hres hnl
        · have hpa : row.send_cold.ep_partial = .NotYet := by
            cases hp : row.send_cold.ep_partial with
            | NotYet => rfl
            | Seen => exact absurd ⟨hrep, Or.inl hp⟩ hnr
          have hnf : row.incarnation.resend ≠ .First := fun hf => hnr ⟨hrep, Or.inr hf⟩
          have hpos : 1 ≤ row.send_cold.ep_seg_sent.val := by
            by_contra hz
            exact hnf (hny0 hpa (by omega))
          have hsv : built.plan.seq.val = row.send.max.val := by
            rw [hseqn]; exact congrArg UScalar.val hnm
          refine PartialRounds.snoc_new hPR ?_ hpa hlt hpos (by rw [hnv]; omega) hfirst_of
          show outstanding (sndState inc.agreed inc.proto) tx.seg.header.seq = false
          rw [hseqw, hsv]
          exact not_outstanding_nxt _ _ _ huna_s hnxt_s
  · obtain ⟨hn', hlast', hunt⟩ := hkp (fun hc => hlen (by have := hc.2; omega))
    have hnv : row'.send_cold.ep_seg_sent.val = row.send_cold.ep_seg_sent.val := by
      change row'.incarnation.send_cold.ep_seg_sent.val = row.incarnation.send_cold.ep_seg_sent.val
      rw [hn']
    have hlastv : row'.send_cold.ep_last_seq.val = row.send_cold.ep_last_seq.val := by
      change row'.incarnation.send_cold.ep_last_seq.val = row.incarnation.send_cold.ep_last_seq.val
      rw [hlast']
    have huv : row'.send_cold.ep_round_until.val = row.send_cold.ep_round_until.val := by
      change row'.incarnation.send_cold.ep_round_until.val =
        row.incarnation.send_cold.ep_round_until.val
      rw [(Prod.mk.inj hunt).2]
    refine ⟨fun hrep' => ?_, fun hrep' => ?_⟩
    · have hrep : row.congestion.repair = .Sack := by rw [← hrep_eq]; exact hrep'
      rw [huna]
      exact SackRounds.snoc_sent (hS hrep) (by omega) (by omega) (fun hl0 => by omega)
        (fun _ hl0 => absurd hl0 hlen)
    · have hrep : row.congestion.repair = .Partial := by rw [← hrep_eq]; exact hrep'
      obtain ⟨hnl, hny0, hPR⟩ := hP hrep
      have keepFirst (first : row.incarnation.resend = .First) : row'.incarnation.resend = .First := by
        obtain ⟨episode, episodeSome⟩ := Option.isSome_iff_exists.mp hsome
        have recoverMax := ((hrm0.cong_sync hft hest).2.2.2.2.2.2.2.1 episode episodeSome).2.2.2.1
        have unaRecover := reads.fast_una_le hft hfast
        have flight : row.send.una.val < row.send.max.val := by omega
        have state : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨
            row.incarnation.state = .FinWait2 ∨ row.incarnation.state = .CloseWait ∨
            row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck := by
          cases st : row.incarnation.state <;> simp only [st, true_or, false_or,
            reduceCtorEq, or_true, or_false]
          · exact False.elim (by simpa [HasFourTuple, show row.state = .Closed from st] using hft)
          · exact False.elim (by simpa [HasFourTuple, show row.state = .Listen from st] using hft)
          · exact False.elim ((reads.syn_sent st).not_fast hfast)
          · exact False.elim ((reads.syn_recv_fresh st).not_fast hfast)
          · exact (Nat.ne_of_lt flight (congrArg UScalar.val (hrm0.tw_una_max st))).elim
        have endAtStart : end1 = built.plan.seq := UScalar.eq_of_val_eq (by omega)
        have empty := not_or.mp fun occupies => hcur.end_ne.mpr occupies endAtStart
        have text : built.plan.text = 0#u64 :=
          UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos empty.1)
        have control : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
          by_contra control
          exact empty.2 control
        obtain ⟨flags, sequence, owed⟩ :=
          TcpLayerTopTimersOfferRow.prepared_owed_ack_of_empty_with_flight bR bM eR eM lwE
            ready unaNext flight text control
        exact TcpLayerTopTimersBurstSent.sent_owed_ack_keeps_first_fast bR bM eR eM
          now row row' built hrun hrto state hfast first text flags sequence owed
      refine ⟨hnl' hrep hnl, fun hny hz => keepFirst (hny0 (hpart.symm.trans hny) (by omega)), ?_⟩
      rw [huna, hbudv, hpart]
      exact PartialRounds.snoc_uncounted hPR (fun hc => hlen hc.2) hfirst_of (fun x => x)
        (by omega)

end Emit

section RowEmit

open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersRowEmitResidual (FastRow)
open TcpLayerTopRowEmitRecords (emit_old_reads emit_send_wf emit_segLen emit_stream)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {built : output.Built} {len : Usize} {x : Tx} {more : SendMore}

/-- The prepared plan in fast recovery comes from the native planner. -/
theorem round_plan_of_emit
    (rows : RowsInv mem laws config key s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (reads : RowReads row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (recovery : RowRecovery row inc) (fast : row.congestion.recovery = .Fast)
    (occupies : 0 < built.plan.text.val ∨
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    ∃ source : conn.Conn Bf Rn,
      ({ source with incarnation.congestion.cwnd := row.incarnation.congestion.cwnd, incarnation.cc := row.incarnation.cc, now := row.now } : conn.Conn Bf Rn) = row ∧
      FastPlanKind mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst source built.plan := by
  obtain ⟨source, same, _, plan⟩ := ready.plan_source occupies
  have send : source.incarnation.send = row.incarnation.send := by
    have h := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) same
    exact h
  have cold : source.incarnation.send_cold = row.incarnation.send_cold := by
    have h := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold) same
    exact h
  have resend : source.incarnation.resend = row.incarnation.resend := by
    have h := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) same
    exact h
  have repair : source.incarnation.congestion.repair = row.incarnation.congestion.repair := by
    have h := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.repair) same
    exact h
  have status : source.incarnation.congestion.recovery = row.congestion.recovery := by
    have h := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.recovery) same
    exact h
  have state : source.incarnation.state = row.state := by
    have h := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.state) same
    exact h
  have mask : source.incarnation.cold_mask = row.incarnation.cold_mask := by
    have h := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.cold_mask) same
    exact h
  obtain ⟨_, issUna, unaNext, _, _⟩ :=
    (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  have acked : row.send.iss.val < row.send.una.val := by
    by_contra notAcked
    have sameIss : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
    rcases (rows.syn_una_iss_sync at_ row slot four).2 sameIss with
      synSent | synReceived | finWait | closing
    · exact (reads.syn_sent synSent).not_fast fast
    · exact (reads.syn_recv_fresh synReceived).not_fast fast
    · exact (reads.fw1_syn_cong (Or.inl finWait) sameIss).1.not_fast fast
    · exact (reads.fw1_syn_cong (Or.inr closing) sameIss).1.not_fast fast
  have notSynReceived : source.incarnation.state ≠ .SynReceived := by
    intro synReceived
    have synUna := (rows.syn_una_iss_sync at_ row slot four).1
      (Or.inr (state.symm.trans synReceived))
    exact (Nat.ne_of_lt acked) (congrArg UScalar.val synUna.symm)
  have notAtIss : source.incarnation.send.next ≠ source.incarnation.send.iss := by
    rw [send]
    intro atIss
    have equal := congrArg UScalar.val atIss
    change row.send.next.val = row.send.iss.val at equal
    omega
  obtain ⟨next, limited, _, lost, first, _⟩ := (recovery.fast_gate four).2.2.2 fast
  have fastSource : FastRow source :=
    { fast := status.trans fast
      nxt := by rw [send]; exact next
      limited := by rw [cold]; exact limited
      lost := by rw [resend, cold]; exact lost
      first := by rw [resend, cold, repair]; exact first
      cold := by
        rw [mask]
        exact ready.cold_tx_sound (by
          unfold coldTx
          change row.incarnation.congestion.recovery = .Fast at fast
          simp [fast])
      fin_lt := by
        rw [send]
        intro position sent
        exact (reads.fin_past_iss four position sent).2 }
  exact ⟨source, same, plan_fast_kind _ _ _ _ _ _ fastSource notSynReceived notAtIss plan⟩

/-- Preserve the recovery round bound at a row emit from the open rounds on the old row. -/
theorem row_recovery_round_ok {nm : Nat}
    (rows : RowsInv mem laws config key s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (reads : RowReads row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (recovery : RowRecovery row inc) (rounds : SpecRound row inc)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (episodeEstablished : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
      established inc.agreed inc.proto = true)
    (wireText : x.seg.data.length = built.plan.text.val)
    (wireSyn : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (wireFin : x.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (before : RecoveryRoundOk inc.agreed (entries inc.log) tcpEndpointConfig.rto) :
    RecoveryRoundOk inc.agreed (entries inc.log ++ [.sent x more]) tcpEndpointConfig.rto := by
  have board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
    (rows.slot_wf at_ row slot).2.2.2.2.2.2.1
  exact recoveryRoundOk_at_emit (plan := built.plan) four matched before rounds
    recovery.fast_gate episodeEstablished board.apart ready.una_max
    (fun position sent => (reads.fin_past_iss four position sent).2)
    (round_plan_of_emit rows slot four reads ready recovery) wireText wireSyn wireFin

/-- The emitted row preserves the round invariant using the native send context. -/
theorem emit_spec_round {s'' : Tcp M Bf Rn Rw Ow} {row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {seg : Segment} {tx : Tx} {end1 : U64}
    (C : TcpLayerTopRowEmitRecords.EmitRecCtx mem laws config key s' s'' cs l at_ row row'
      init inc hd out out' seg tx more end1)
    (recovery : RowRecovery row inc) (rounds : SpecRound row inc) :
    SpecRound row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have reads := emit_old_reads C
  obtain ⟨issUna, unaNext, _, _, span⟩ := emit_send_wf C
  let rows := C.hRowsP.1
  have slot := rows.slot_wf at_ row C.hslot
  have board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row := slot.2.2.2.2.2.2.1
  have sack : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc :=
    C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp)
  have boardEmpty (notTw : row.state ≠ .TimeWait) (fast : row.congestion.recovery = .Fast)
      (partialRepair : row.congestion.repair = .Partial) : row.sacked.len.val = 0 := by
    have notSyn : row.state ≠ .SynSent := fun syn => (reads.syn_sent syn).not_fast fast
    have notOn : row.agreed.sack ≠ .On := fun on => by
      have sackRepair := (recovery.fast_gate C.hfour).2.1 notSyn on
      rw [partialRepair] at sackRepair
      cases sackRepair
    have disabled : sackAgreed (proj (entries inc.log)) = false := by
      cases hs : sackAgreed (proj (entries inc.log))
      · rfl
      · change sackAgreed inc.proto = true at hs
        unfold sackAgreed at hs
        exact (notOn ((C.hrm0.agreed_sack_sync C.hfour notSyn notTw).1.mpr
          ((Bool.and_eq_true _ _).mp hs).2)).elim
    have empty := TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed
      inc.agreed (entries inc.log) disabled
    let blocks := TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len
    have boardLength : blocks.length = row.sacked.len.val := by
      simp [blocks, TcpLayerSackInv.boardOf, Nat.min_eq_left board.len_le]
    cases members : blocks with
    | nil => simpa [members] using boardLength.symm
    | cons first rest =>
      have member : first ∈ blocks := by rw [members]; exact List.mem_cons_self
      have nonempty := TcpLayerTopDataEarlyAbove.apart_lt _ board.apart first member
      obtain ⟨block, inHistory, -⟩ := sack.sack_board C.hfour first member first.1
        (Nat.le_refl _) nonempty
      rw [empty] at inHistory
      cases inHistory
  have wire : tx.seg = seg := by rw [C.htx]
  have time : tx.t = s'.clock.val := by rw [C.htx]
  have bounded : (RttProofs.tcp row.incarnation.rtt).Bounded := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, finite, -⟩ :=
      slot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
    exact finite
  have length : s'.built.plan.seq.val + tx.seg.segLen = end1.val := by
    rw [Nat.add_comm]
    exact emit_segLen C
  refine specRound_after_emit C.hfour C.hrm0 recovery rounds
    (rows.cold_mask_sound at_ row C.hslot) board.apart issUna C.ready.una_max span
    (rows.syn_una_iss_sync at_ row C.hslot C.hfour).1 C.ready.occupied_not_time_wait
    (fun position sent => (reads.fin_past_iss C.hfour position sent).2)
    (round_plan_of_emit rows C.hslot C.hfour reads C.ready recovery) C.hplan.1 C.hfinOk C.hspan
    C.hcur C.hpost.congestion_eq C.hsent (by rw [wire]; exact C.hseq) length
    (by rw [wire]; exact C.hdlen) (by rw [wire]; exact C.hsyn)
    (by rw [wire]; exact C.hfin) ?_ time C.ready.rto_ge bounded
    boardEmpty C.ready reads unaNext
  intro _ positive
  apply emit_stream C
  intro empty
  have equal := congrArg UScalar.val empty
  omega

end RowEmit

#print axioms recoveryRoundOk_at_emit
#print axioms specRound_after_emit
#print axioms round_plan_of_emit
#print axioms row_recovery_round_ok
#print axioms emit_spec_round

end TcpLayerTopRoundEmit
