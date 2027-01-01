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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Round.Emit.Bound
import TcpLayer.Lemmas.Round.Plan.PlanFastKind
import TcpLayer.Lemmas.Round.SentUntil
import TcpLayer.Lemmas.Round.Spec.Episode
import TcpLayer.Lemmas.Round.Spec.Log
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.FastGate
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitLimitedSync
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Kept
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate.Plan
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.SentCong
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.Kept
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRoundEmit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopRoundPlan (FastPlanKind plan_fast_kind)

/-! ## Segment and position facts -/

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

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
  {inc : Inc Msg} {plan : output.Plan} {tx : Tx} {more : SendMore}

/-- **`SpecRound` after the emit.** `row'` is the row after `Conn::sent` and the log gains the
send. `htx_t`: the send is logged at the clock `Conn::sent` ran with.
`hboard`: without SACK the scoreboard is empty. -/
theorem specRound_after_emit {built : output.Built} {now end1 : U64} {len : Usize}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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
    (hrep_eq : row'.congestion.repair = row.congestion.repair)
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
    (reads : TcpLayerTopRowReads.RowReads deviceMtu row inc)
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
            · have hq : PlanQuiet built.plan := ⟨ht, by rw [hfl]; rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; decide⟩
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
          · simp [HasFourTuple, show row.state = .Closed from st] at hft
          · simp [HasFourTuple, show row.state = .Listen from st] at hft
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
          now row row' built hrun state hfast first text flags sequence owed
      refine ⟨hnl' hrep hnl, fun hny hz => keepFirst (hny0 (hpart.symm.trans hny) (by omega)), ?_⟩
      rw [huna, hbudv, hpart]
      exact PartialRounds.snoc_uncounted hPR (fun hc => hlen hc.2) hfirst_of (fun x => x)
        (by omega)

end Emit

section RowEmit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersRowEmitResidual (FastRow)
open TcpLayerTopRowEmitRecords (emit_old_reads emit_send_wf emit_segLen emit_stream)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {built : output.Built} {len : Usize} {x : Tx} {more : SendMore}

/-- The emitted row preserves the round invariant using the native send context. -/
theorem emit_spec_round {s'' : Tcp M Bf Rn Rw Ow} {row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {out out' : Slice U8} {seg : Segment} {tx : Tx} {end1 : U64}
    (C : TcpLayerTopRowEmitRecords.EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row'
      init inc hd out out' seg tx more end1)
    (recovery : RowRecovery row inc) (rounds : SpecRound row inc) :
    SpecRound row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have reads := emit_old_reads C
  obtain ⟨issUna, unaNext, _, _, span⟩ := emit_send_wf C
  let rows := C.hRowsP.1
  have slot := rows.slot_wf at_ row C.hslot
  have board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row := slot.sack_board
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
    have finite := (slot.connected C.hfour).estimate_bounded
    exact finite
  have length : s'.built.plan.seq.val + tx.seg.segLen = end1.val := by
    rw [Nat.add_comm]
    exact emit_segLen C
  refine specRound_after_emit C.hfour C.hrm0 recovery rounds
    (rows.cold_mask_sound at_ row C.hslot) board.apart issUna C.ready.una_max span
    (rows.syn_una_iss_sync at_ row C.hslot C.hfour).1 C.ready.occupied_not_time_wait
    (fun position sent => (reads.fin_past_iss C.hfour position sent).2)
    (round_plan_of_emit rows C.hslot C.hfour reads C.ready recovery) C.hplan.1 C.hfinOk C.hspan
    C.hcur C.hpost.repair_eq C.hsent (by rw [wire]; exact C.hseq) length
    (by rw [wire]; exact C.hdlen) (by rw [wire]; exact C.hsyn)
    (by rw [wire]; exact C.hfin) ?_ time C.ready.rto_ge bounded
    boardEmpty C.ready reads unaNext
  intro _ positive
  apply emit_stream C
  intro empty
  have equal := congrArg UScalar.val empty
  omega

end RowEmit

#print axioms specRound_after_emit
#print axioms emit_spec_round

end TcpLayerTopRoundEmit
