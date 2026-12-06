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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate.Plan
import TcpLayer.Effect.Arrive.Constants

/-! # TcpLayerTopTimersRowEmitResidualCongGateSpec: the budget gate (`hgate`) from the plan

`hgate` of `cong_sync_after_emit_of_gate`: in a loss episode, a send the round counts
(`episodeDataSend`, not `partialAckResend`) goes only while `ep_seg_sent < ep_seg_budget`.

The send's segment was planned by `output.Conn.plan` on the row (before the restart after idle,
which changes only cwnd, the CUBIC state and the clock). The row is in fast recovery
(`cong_sync`: a loss episode runs), and `plan_fast_gate` gives that the plan, which has sequence
space (`episodeDataSend` counts only sends with octets), went while the round's budget had room,
or is `plan_first`'s segment owed after a partial acknowledgment without SACK
(`repair = Partial`, `ep_partial = Seen`). That segment is a `partialAckResend`: the connection
has no SACK (`repair = Partial`, so SACK was not agreed), the segment starts at an outstanding
position (`plan_first` starts at or past SND.UNA and below SND.MAX), and an ACK of new data came
in this episode (the row's `ep_partial = Seen`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

private theorem segLen_zero_of_quiet {pl : output.Plan} {seg : Segment}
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
    · revert hfin; dsimp only; rewrite [arrive.ACK_eq, arrive.PSH_eq]; decide
    · revert hfin; dsimp only; rewrite [arrive.ACK_eq]; decide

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
        have hfn : arrive.FIN.val = 1 := arrive.FIN_val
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

/-- **The budget gate (`hgate`) from the plan.** The send `tx` carries the segment `built.plan`
that `output.Conn.plan` planned on `source`, the row before the restart after idle (`hsource`,
for every plan with sequence space). The row clauses read in fast recovery: SND.NXT = SND.MAX
(`hnxt`), no Limited Transmit credit (`hlim`), a lost segment owed only while the round has room
(`hlost`), the first unacknowledged segment owed while the round has room or after a partial
acknowledgment without SACK (`hfirst`), with SACK agreed the SACK repair (`hsack`), and after a
partial acknowledgment an ACK of new data in this episode (`hseen`). -/
theorem hgate_of_fast_plan {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {plan : output.Plan} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hsound : ColdMaskSound row)
    (hap : TcpProtoSpec.SackRecovery.Apart
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len))
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hunamax : row.send.una.val ≤ row.send.max.val)
    (hmax_span : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hsyn_una : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (hntw : (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row.state ≠ .TimeWait)
    (hfin_lt : ∀ at0 : U64, row.send.fin = .Sent at0 → at0.val < row.send.max.val)
    (hsource : (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ source : conn.Conn Bf Rn,
        ({ source with incarnation.congestion.cwnd := row.incarnation.congestion.cwnd, incarnation.cc := row.incarnation.cc, now := row.now } : conn.Conn Bf Rn) = row ∧
        output.Conn.plan bR bM eR eM source = ok (.Segment plan))
    (hseqw : tx.seg.header.seq = UInt32.ofNat plan.seq.val)
    (hdlen : tx.seg.data.length = plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = plan.flags.val.testBit 0)
    (hnxt : row.congestion.recovery = .Fast → row.send.next = row.send.max)
    (hlim : row.congestion.recovery = .Fast → row.send_cold.limited_credit = 0#u8)
    (hlost : row.congestion.recovery = .Fast → row.incarnation.resend = .Lost →
      row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val)
    (hfirst : row.congestion.recovery = .Fast → row.incarnation.resend = .First →
      row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val ∨
      (row.congestion.repair = .Partial ∧ row.send_cold.ep_partial = .Seen))
    (hsack : row.state ≠ .SynSent → row.agreed.sack = .On → row.congestion.repair = .Sack)
    (hseen : row.congestion.recovery = .Fast → row.send_cold.ep_partial = .Seen →
      established inc.agreed inc.proto = true →
      (List.range (entries inc.log).length).any (fun j =>
        match (entries inc.log)[j]? with
        | some (.received y _) =>
            acksNew inc.agreed (proj ((entries inc.log).take j)) y &&
              (lossEpisode inc.agreed ((entries inc.log).take j)).1.isSome &&
              lossEpisodeStart inc.agreed ((entries inc.log).take j) ==
                lossEpisodeStart inc.agreed (entries inc.log)
        | _ => false) = true) :
    established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
        episodeDataSend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = true →
        partialAckResend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = false →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val := by
  intro hest ep hep heds hpar
  obtain ⟨-, -, -, -, -, hfi, -, -, -⟩ := hrm0.cong_sync hft hest
  have hfast : row.incarnation.congestion.recovery = .Fast :=
    hfi.mpr (Or.inr (by rw [hep]; rfl))
  -- the send has octets
  have hpos : 0 < tx.seg.segLen := by
    unfold episodeDataSend at heds
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at heds
    simp only [List.getElem?_cons_zero, Bool.and_eq_true, decide_eq_true_eq] at heds
    exact heds.1.2
  have hocc : 0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    by_contra hn
    rw [not_or, Nat.not_lt, Nat.le_zero, not_not] at hn
    have := segLen_zero_of_quiet ⟨UScalar.eq_of_val_eq hn.1, hn.2⟩ hdlen hsyn_bit hfin_bit
    omega
  -- established: our SYN is acknowledged
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    by_cases hmax : row.send.iss.val < row.send.max.val
    · have hs := (hrm0.snd_sync hft hmax).2.2.2.1
      unfold established at hest
      rw [hs, Bool.and_eq_true, decide_eq_true_eq] at hest
      exact hest.2
    · have heq : row.send.max.val = row.send.iss.val := by omega
      have hsa := TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil inc.agreed _
        (hrm0.unsent_syn_no_syns hft heq).1
      unfold established at hest
      rw [hsa] at hest
      simp at hest
  have hiss_max : row.send.iss.val < row.send.max.val := by omega
  have hnss : row.state ≠ .SynSent := fun h => by
    have := congrArg UScalar.val (hsyn_una (Or.inl h)); omega
  have hnsr : row.state ≠ .SynReceived := fun h => by
    have := congrArg UScalar.val (hsyn_una (Or.inr h)); omega
  obtain ⟨source, hsrc, hplan⟩ := hsource hocc
  have e_inc : source.incarnation.send = row.incarnation.send := congrArg (fun r => r.incarnation.send) hsrc
  have e_cold : source.incarnation.send_cold = row.incarnation.send_cold :=
    congrArg (fun r => r.incarnation.send_cold) hsrc
  have e_res : source.incarnation.resend = row.incarnation.resend :=
    congrArg (fun r => r.incarnation.resend) hsrc
  have e_rec : source.incarnation.congestion.recovery = row.incarnation.congestion.recovery :=
    congrArg (fun r => r.incarnation.congestion.recovery) hsrc
  have e_rep : source.incarnation.congestion.repair = row.incarnation.congestion.repair :=
    congrArg (fun r => r.incarnation.congestion.repair) hsrc
  have e_mask : source.incarnation.cold_mask = row.incarnation.cold_mask :=
    congrArg (fun r => r.incarnation.cold_mask) hsrc
  have e_state : source.incarnation.state = row.incarnation.state :=
    congrArg (fun r => r.incarnation.state) hsrc
  have e_sacked : source.sacked = row.sacked := congrArg (fun r => r.sacked) hsrc
  have hcoldtx : (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 :=
    hsound.1 (by unfold coldTx; change row.incarnation.congestion.recovery = .Fast at hfast
                 simp [hfast])
  have F : FastRow source :=
    { fast := by rw [e_rec]; exact hfast
      nxt := by rw [e_inc]; exact hnxt hfast
      limited := by rw [e_cold]; exact hlim hfast
      lost := fun h => by rw [e_cold]; exact hlost hfast (by rw [← e_res]; exact h)
      first := fun h => by
        rw [e_cold, e_rep]; exact hfirst hfast (by rw [← e_res]; exact h)
      cold := by rw [e_mask]; exact hcoldtx
      fin_lt := fun at0 h => by
        have h' : row.incarnation.send.fin = .Sent at0 := by rw [← e_inc]; exact h
        rw [e_inc]; exact hfin_lt at0 h' }
  have hni : source.incarnation.send.next ≠ source.incarnation.send.iss := by
    rw [e_inc, hnxt hfast]; intro h; have := congrArg UScalar.val h
    change row.send.max.val = row.send.iss.val at this; omega
  rcases plan_fast_gate bR bM eR eM source plan F (by rw [e_state]; exact hnsr) hni hplan with
    hq | hlt | ⟨hres, hrep, hpa, hfirst_run⟩
  · exact absurd (segLen_zero_of_quiet hq hdlen hsyn_bit hfin_bit) (by omega)
  · rw [e_cold] at hlt; exact hlt
  · exfalso
    -- the segment starts at an outstanding position
    have hum_src : source.incarnation.send.una.val ≤ source.incarnation.send.max.val := by
      rw [e_inc]; exact hunamax
    have hap_src : TcpProtoSpec.SackRecovery.Apart
        (TcpLayerSackInv.boardOf (lwE.view source.sacked.rows) source.sacked.len) := by
      rw [e_sacked]; exact hap
    obtain ⟨-, hend, hsimple, hcases⟩ :=
      TcpLayerSackRecovery.plan_first_rfc bR bM eR eM lwE source plan hfirst_run hap_src hum_src
    rw [e_inc] at hend
    simp only [e_inc, e_cold, e_sacked, e_rec] at hsimple hcases
    change plan.seq.val + plan.text.val ≤ row.send.max.val at hend
    have hge : row.send.una.val ≤ plan.seq.val := by
      rcases hcases with ⟨-, -, -, hnone, -, -⟩ | hsack_case
      · rw [hfast] at hnone; cases hnone
      · by_cases hlen : 0 < row.sacked.len.val
        · obtain ⟨hsome, hall⟩ := hsack_case hlen
          by_cases hex : ∃ s, max row.send.una.val
                (min row.send_cold.rxt.val row.send.max.val) ≤ s ∧ s < row.send.max.val ∧
              TcpProtoSpec.SackRecovery.sacked
                (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len) s = false
          · obtain ⟨s, h1, h2, h3⟩ := hex
            exact le_trans (le_max_left _ _) (hsome s h1 h2 h3).1
          · have hseq := hall (fun s h1 h2 => by
              by_contra hn
              exact hex ⟨s, h1, h2, by simpa using hn⟩)
            rw [hseq]
        · have hseq := hsimple (Or.inl (by omega))
          rw [hseq]
    have hlt : plan.seq.val < row.send.max.val := by
      by_cases ht : 0 < plan.text.val
      · omega
      · obtain ⟨at0, hat, hseq⟩ := plan_first_fin_at bR bM eR eM source plan hfirst_run (by omega)
        rw [e_inc] at hat
        rw [hseq]; exact hfin_lt at0 hat
    -- no SACK agreed
    have hrep_row : row.congestion.repair = .Partial := by rw [← e_rep]; exact hrep
    have hsack_off : row.agreed.sack ≠ .On := fun h => by
      have := hsack hnss h; rw [hrep_row] at this; cases this
    have hntw' := hntw hocc
    have hpeer := (hrm0.agreed_sack_sync hft hnss hntw').1
    have hpeer_f : (peerSyn inc.proto).any (fun r => r.seg.hasSackPermitted) = false := by
      cases hb : (peerSyn inc.proto).any (fun r => r.seg.hasSackPermitted)
      · rfl
      · exact absurd (hpeer.mpr hb) hsack_off
    have hsa : sackAgreed inc.proto = false := by
      unfold sackAgreed; rw [hpeer_f, Bool.and_false]
    -- the log's send state
    obtain ⟨hiss_s, huna_s, hnxt_s, -⟩ := hrm0.snd_sync hft hiss_max
    have hout : outstanding (sndState inc.agreed inc.proto) tx.seg.header.seq = true := by
      rw [hseqw]
      exact outstanding_of_between _ row.send.una.val row.send.max.val plan.seq.val
        (by rw [hiss_s]; rfl) huna_s hnxt_s hge hlt (by omega)
    have hany := hseen hfast (by have h' := hpa; rw [e_cold] at h'; exact h') hest
    have : partialAckResend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = true := by
      unfold partialAckResend
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp only [List.getElem?_cons_zero]
      rw [List.take_left' rfl]
      change (!sackAgreed inc.proto && outstanding (sndState inc.agreed inc.proto) tx.seg.header.seq &&
        _) = true
      rw [hsa, hout, Bool.not_false, Bool.true_and, Bool.true_and]
      rw [← hany]
      apply any_range_congr
      intro j hj
      rw [List.getElem?_append_left hj, List.take_append_of_le_length (Nat.le_of_lt hj)]
      rfl
    rw [hpar] at this
    cases this

#print axioms hgate_of_fast_plan

end TcpLayerTopTimersRowEmitResidual
