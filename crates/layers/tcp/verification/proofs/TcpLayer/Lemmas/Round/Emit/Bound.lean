import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Round.Plan.PlanFastKind
import TcpLayer.Lemmas.Round.Spec.Log
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate.Plan
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Lemmas.Cookie.Tag

/-! The recovery round bound at a send, before assembling the emitted row's records. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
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

theorem segLen_zero_of_quiet {pl : output.Plan} {seg : Segment}
    (hq : PlanQuiet pl) (hdlen : seg.data.length = pl.text.val)
    (hsyn_bit : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : seg.header.flags.fin = pl.flags.val.testBit 0) : seg.segLen = 0 := by
  obtain ⟨ht, hf⟩ := hq
  have hv : (pl.flags &&& (arrive.SYN ||| arrive.FIN)).val = 0 := by rw [hf]; rfl
  rw [UScalar.val_and, UScalar.val_or] at hv
  have hs : arrive.SYN.val = 2 := arrive.SYN_val
  have hfn : arrive.FIN.val = 1 := arrive.FIN_val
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

/-- `plan_again`'s FIN goes only with a sent FIN at the segment's end. -/
private theorem plan_again_fin {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok p)
    (hfin : p.flags.val.testBit 0 = true) :
    ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ p.seq = start ∧ p.text = text ∧
      start.val + text.val = at0.val := by
  have hbase0 : (TcpEffect.planAgainBaseFlags c start text).val.testBit 0 = false := by
    unfold TcpEffect.planAgainBaseFlags
    split
    · rewrite [arrive.ACK_eq, arrive.PSH_eq]; decide
    · rewrite [arrive.ACK_eq]; decide
  have go : ∀ p0, TcpEffect.PlanAgainRun c start text p0 → p0.flags.val.testBit 0 = true →
      ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ p0.seq = start ∧ p0.text = text ∧
        start.val + text.val = at0.val := by
    intro p0 run
    match run with
    | .not_sent _ _ =>
      intro hfin0
      dsimp only at hfin0
      rw [hbase0] at hfin0
      cases hfin0
    | .sent (finAt := at0) (endSeq := endSeq) is_sent end_ok =>
      intro hfin0
      have hgoes : (decide (endSeq = at0) && TcpEffect.finFits c at0) = true := by
        by_contra hf
        have hbf : (decide (endSeq = at0) && TcpEffect.finFits c at0) = false := Bool.eq_false_iff.mpr hf
        dsimp only [TcpEffect.planAgainFlags] at hfin0
        rw [hbf] at hfin0
        dsimp only at hfin0
        rw [hbase0] at hfin0
        cases hfin0
      have heq : endSeq = at0 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hgoes).1
      subst heq
      have hv := TcpLayerScoreboard.add_ok _ _ _ end_ok
      exact ⟨endSeq, is_sent, rfl, rfl, hv.symm⟩
  exact go _ ((TcpEffect.plan_again_effect iR iM eR eM c start text _).mp h) hfin

/-- A segment `plan_first` gives with no text carries a sent FIN at its start. -/
private theorem plan_first_fin_at {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) (ht : pl.text.val = 0) :
    ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ pl.seq.val = at0.val := by
  have go : ∀ o, TcpEffect.PlanFirstRun iR iM eR eM c o →
      o = some pl → pl.text.val = 0 →
      ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ pl.seq.val = at0.val := by
    intro o run
    match run with
    | .probe .. =>
      intro heq ht0
      have e := Option.some.inj heq; subst e
      simp at ht0
    | .dropped .. =>
      intro heq _
      cases heq
    | .planned (start := start) (p := p) (again_ok := hp) (keep := hkeep) .. =>
      intro heq ht0
      have e : p = pl := Option.some.inj heq
      rw [← e] at ht0 ⊢
      have hfinb : p.flags.val.testBit 0 = true := by
        unfold TcpEffect.planFirstDropped at hkeep
        have hdrop := Bool.or_eq_false_iff.mp hkeep
        have hleft : ¬ (decide (p.text = 0#u64) && decide ((p.flags &&& arrive.FIN) = 0#u8)) = true := by
          rw [hdrop.1]; decide
        have hpt0 : p.text = 0#u64 := UScalar.eq_of_val_eq (by simpa using ht0)
        have hne : (p.flags &&& arrive.FIN).val ≠ 0 := by
          intro h0
          apply hleft
          have h0' : p.flags &&& arrive.FIN = 0#u8 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
          simp [hpt0, h0']
        rw [UScalar.val_and] at hne
        have hfn : arrive.FIN.val = 1 := arrive.FIN_val
        rw [hfn, Nat.and_one_is_mod] at hne
        rw [Nat.testBit_zero]; simp only [decide_eq_true_eq]; omega
      obtain ⟨at0, hat, hseq, htext, hsum⟩ := plan_again_fin iR iM eR eM c start _ p hp hfinb
      refine ⟨at0, hat, ?_⟩
      rw [hseq, ← hsum, ← htext, ht0, Nat.add_zero]
  exact go _ ((TcpEffect.plan_first_effect iR iM eR eM c _).mp h) rfl ht

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
theorem kind_at_row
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
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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

end Emit

section RowEmit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersRowEmitResidual (FastRow)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {built : output.Built} {len : Usize} {x : Tx} {more : SendMore}

/-- The prepared plan in fast recovery comes from the native planner. -/
theorem round_plan_of_emit
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (reads : RowReads deviceMtu row inc)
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
  have issUna := ((rows.slot_wf at_ row slot).connected four).iss_le_una
  have unaNext := ((rows.slot_wf at_ row slot).connected four).una_le_next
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
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (reads : RowReads deviceMtu row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (recovery : RowRecovery row inc) (rounds : SpecRound row inc)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (episodeEstablished : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
      established inc.agreed inc.proto = true)
    (wireText : x.seg.data.length = built.plan.text.val)
    (wireSyn : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (wireFin : x.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (before : RecoveryRoundOk inc.agreed (entries inc.log) tcpEndpointConfig.rto) :
    RecoveryRoundOk inc.agreed (entries inc.log ++ [.sent x more]) tcpEndpointConfig.rto := by
  have board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
    (rows.slot_wf at_ row slot).sack_board
  exact recoveryRoundOk_at_emit (plan := built.plan) four matched before rounds
    recovery.fast_gate episodeEstablished board.apart ready.una_max
    (fun position sent => (reads.fin_past_iss four position sent).2)
    (round_plan_of_emit rows slot four reads ready recovery) wireText wireSyn wireFin

end RowEmit

#print axioms recoveryRoundOk_at_emit
#print axioms round_plan_of_emit
#print axioms row_recovery_round_ok

end TcpLayerTopRoundEmit
