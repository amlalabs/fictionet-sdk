import TcpLayer.Lemmas.NoHangs.Unsent.RowStep
import TcpLayer.Lemmas.Timers.Burst.Host.PreparedSend
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout

/-! # The prepared row, its segment refused

`row_unsent_lt`: see `RowStep.lean` for the argument. The premises are what
the host's relations give of the row `prepare` chose: SND.UNA ≤ SND.NXT and
SND.MAX within a flight of SND.UNA before (`send_room`), SND.NXT within a
flight of SND.UNA after (`send_room` of the state `unsent` leaves), no
retransmission timeout due unless the row is marked deferred at this time
(`quiet`), a lost segment owed only at SND.MAX with a well formed
scoreboard (`FastGate`, `LostFast`, `SackBoardInv`), and a path repair
segment lowering the repair's work (`SentFlightPost.repairShrinks`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstSent TcpLayerTopTimersBurstHost
open TcpEffect (sentRepairCond sentRepairsFin sentRepairReady sentHasFin sentSynFin)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {B E : Type}

private theorem ack_bits_zero (flags : U8) (h : flags = arrive.ACK) :
    ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8 ∧
      ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) = 0#u8 := by
  subst h
  rewrite [arrive.SYN_eq, arrive.FIN_eq, arrive.ACK_eq]
  decide

private theorem ack_flag_set (flags : U8) (h : flags = arrive.ACK) :
    (flags &&& arrive.ACK) ≠ 0#u8 := by
  subst h; rewrite [arrive.ACK_eq]; decide

private theorem ack_fin_bit (flags : U8) (h : flags = arrive.ACK ||| arrive.FIN) :
    ((flags &&& arrive.FIN) != 0#u8) = true := by
  subst h; rewrite [arrive.ACK_eq, arrive.FIN_eq]; decide

theorem row_unsent_lt
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c a : conn.Conn B E} {built : output.Built} {len : Usize} {now : U64} {marks : Bool}
    (ready : PreparedRowReady iR iM eR eM c built len)
    (send : PreparedSend now c built.plan)
    (run : output.Conn.sent iR iM eR eM c built now = ok a)
    (unaNext : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (span : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + rowFlight c)
    (post : (unsentAfterSent (planOccupies built.plan) a).incarnation.send.next.val ≤
      c.incarnation.send.una.val + rowFlight c)
    (quiet : coldAt marks c = true ∨ timerReached c.incarnation.timers.retransmit now = 0)
    (lostAtMax : c.incarnation.resend = .Lost →
      c.incarnation.send.next = c.incarnation.send.max)
    (lostSack : c.incarnation.resend = .Lost → ∃ lw : PoolProofs.Lawful eR eM,
      TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
      ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.send.max.val)
    (shrinks : c.incarnation.resend = .No →
      output.Conn.plan_path_retry iR iM eR eM c = ok (some built.plan) →
      TcpLayerFlight.flightRetryWork a.flight < TcpLayerFlight.flightRetryWork c.flight) :
    rowSilent now.val marks (unsentAfterSent (planOccupies built.plan) a) <
      rowSilent now.val marks c := by
  -- What `sent` does.
  obtain ⟨endSeq, cur⟩ := sent_cursor iR iM eR eM now c a built run
  have sil := sent_silent run ready.iss_una ready.una_max ready.rto_ge send.cap ready.ut_ms_ok ready.idle_ok
    send.clocks ready.plan_facts.seq_le_max send.starts ready.acked ready.syn_received_no_fin
  have posOfCond : sentRepairCond c built.plan = true → 0 < built.plan.text.val := by
    intro hc
    simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.2
  have cursorRepair : sentRepairCond c built.plan = true →
      c.flight.retry_at.val ≤ built.plan.seq.val := fun hc =>
    (TcpLayerFlight.plan_path_retry_retry_bounds
      (TcpLayerPathRetry.ready_repair_selected ready hc) (posOfCond hc)).2.1
  obtain ⟨una_a, retryLe, retryCond, retryFin⟩ := sent_retry iR iM eR eM run cursorRepair
  obtain ⟨_, _, _, ⟨_, _, _, dataEnd, _, hde, _, _, _, _, _, _, _, _, finEq⟩⟩ :=
    TcpLayerFlight.sent_flight_trace iR iM eR eM run
  have nextA : c.incarnation.send.next.val ≤ a.incarnation.send.next.val := by
    rw [cur.next_val]; split
    · exact le_refl _
    · exact le_max_right _ _
  have maxA : a.incarnation.send.max.val = max endSeq.val c.incarnation.send.max.val := cur.max_val
  have boundA : a.incarnation.send.next.val ≤ a.incarnation.send.max.val :=
    sent_next_le_max iR iM eR eM now c a built ready.next_max run
  let r := unsentAfterSent (planOccupies built.plan) a
  have rN : a.incarnation.send.next.val ≤ r.incarnation.send.next.val ∧
      r.incarnation.send.next.val ≤ a.incarnation.send.max.val := unsentAfterSent_next boundA
  have una_r : r.incarnation.send.una = c.incarnation.send.una := una_a
  have hFa : rowFlight a = rowFlight c := by unfold rowFlight; rw [sil.send_buffer]
  have hFr : rowFlight r = rowFlight c := hFa
  have liveC : HasFourTuple c.incarnation.state := ready.live
  have liveR : HasFourTuple r.incarnation.state := by
    change HasFourTuple a.incarnation.state
    rcases sil.state with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact liveC
    all_goals rw [h]; trivial
  -- The refusal keeps every part but SND.NXT.
  have eResend : resendP r = resendP a := rfl
  have eRepair : repairPart r = repairPart a := rfl
  have eAck : ackBit r = ackBit a := rfl
  have eSyn : synUnsentBit r = synUnsentBit a := rfl
  have eProbe : probeAnsBit r = probeAnsBit a := rfl
  have eReset : resetBit r = resetBit a := rfl
  have eOwes : r.owes = a.owes := rfl
  have eFin : r.incarnation.send.fin = a.incarnation.send.fin := rfl
  have eRet : r.incarnation.timers.retransmit = a.incarnation.timers.retransmit := rfl
  have eCold : coldAt marks r = coldAt marks c := by
    unfold coldAt
    change (marks && decide ((a.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)) = _
    rw [sil.cold]
  -- The timer and probe parts.
  have ackTimer : reachedAt a.incarnation.timers.ack now.val ≤
      reachedAt c.incarnation.timers.ack now.val := by
    by_cases hfl : (built.plan.flags &&& arrive.ACK) = 0#u8
    · rw [(sil.ack_off hfl).2]
    · rw [(sil.ack_on hfl).2]
      unfold reachedAt; simp
  have rtoTimer : reachedAt a.incarnation.timers.retransmit now.val ≤
      reachedAt c.incarnation.timers.retransmit now.val := sil.retransmit
  have tp : tickingAt now.val (coldAt marks c) r + probeAnsBit r ≤
      tickingAt now.val (coldAt marks c) c + probeAnsBit c := by
    rw [eProbe]
    have sent : c.incarnation.send.una.val < c.incarnation.send.next.val →
        r.incarnation.send.una.val < r.incarnation.send.next.val := fun h => by
      rw [una_r]; exact h.trans_le (le_trans nextA rN.1)
    have fromTw : (if a.reopen.from_tw then 2 else 0) ≤ (if c.reopen.from_tw then 2 else 0) := by
      rcases sil.from_tw with h | ⟨h1, h2⟩
      · rw [h]
      · rw [h1, h2]; simp
    rcases sil.probe with same | ⟨yes, no⟩
    · have t := tickingAt_le_of (a := r) (cold := coldAt marks c) 0 sil.time_wait sil.tw_at_far sil.state sent
        ((sil.idle same).imp id fun ⟨syn, clear, back, again⟩ => ⟨by simp [coldAt, clear], syn, clear, back, by
          rw [una_r, ← una_a]; exact again.trans_le rN.1⟩) rtoTimer ackTimer
      have pb : probeAnsBit a ≤ probeAnsBit c := by
        unfold probeAnsBit; rw [same]; omega
      omega
    · have t := tickingAt_le_of (a := r) (cold := coldAt marks c) 1 sil.time_wait sil.tw_at_far sil.state sent
        (.inl ((reachedAt_le _ _).trans (Nat.le_add_left _ _))) rtoTimer ackTimer
      have pb : probeAnsBit a + 1 ≤ probeAnsBit c := by
        unfold probeAnsBit; rw [yes, no]; simp only []; omega
      omega
  -- The flight parts.
  have hC : cursorP r ≤ cursorP c := cursorP_le_of una_r (le_trans nextA rN.1) (le_of_eq hFr)
  have hR : rtoP now.val (coldAt marks c) r = 0 ∧ rtoP now.val (coldAt marks c) c = 0 := by
    unfold rtoP
    rcases quiet with hq | hq
    · simp [hq]
    · have hc : reachedAt c.incarnation.timers.retransmit now.val = 0 := hq
      have ha : reachedAt r.incarnation.timers.retransmit now.val = 0 := by
        rw [eRet]; have := rtoTimer; omega
      rw [hc, ha]; simp
  have acksGone (flag : (built.plan.flags &&& arrive.ACK) ≠ 0#u8) : ackBit a = 0 := by
    unfold ackBit; rw [(sil.ack_on flag).1, (sil.ack_on flag).2]; simp
  have hA : ackBit a ≤ ackBit c := by
    by_cases hfl : (built.plan.flags &&& arrive.ACK) = 0#u8
    · unfold ackBit; rw [(sil.ack_off hfl).1, (sil.ack_off hfl).2]
    · rw [acksGone hfl]; exact Nat.zero_le _
  have eAsk : askBit now.val r = askBit now.val a := by
    cases occupied : planOccupies built.plan with
    | false => simp only [r, occupied, unsentAfterSent_false]
    | true =>
      have occupies : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
        simpa [planOccupies, UScalar.lt_equiv] using occupied
      have flight : a.incarnation.send.max ≠ a.incarnation.send.una := fun flat => by
        have := send.starts occupies
        have ends : endSeq.val ≠ built.plan.seq.val := fun same => cur.end_ne.mpr occupies (UScalar.eq_of_val_eq same)
        have := cur.end_val
        have := congrArg UScalar.val flat
        rw [una_a] at this
        omega
      exact (askBit_of_flight (row := r) flight).trans (askBit_of_flight flight).symm
  have hK := sil.ask
  have hS : synUnsentBit a ≤ synUnsentBit c :=
    synUnsentBit_le_sent c a sil.isn sil.iss (le_trans ready.iss_next ready.next_max)
      (by rw [maxA]; exact le_max_right _ _) sil.state
  have hRp : repairPart a ≤ repairPart c := repairPart_mono una_a retryLe (le_of_eq hFa)
  have dataV : dataEnd.val = built.plan.seq.val + built.plan.text.val := Library.add_val hde
  have hF : finUnsentBit r ≤ finUnsentBit c := by
    have step : finUnsentBit r ≤ finUnsentBit a := finUnsentBit_le_of_next eFin rN.1
    by_cases hb : sentHasFin built.plan = 0#u64
    · rw [ite_pos' hb] at finEq
      exact le_trans step (finUnsentBit_le_of_next finEq nextA)
    · rw [ite_neg' hb] at finEq
      have bit : ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN != 0#u8) = true := by
        cases hbool : ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN != 0#u8)
        · exfalso; apply hb
          apply UScalar.eq_of_val_eq
          have hv := from_u64_bool_val ((sentSynFin built.plan &&& arrive.FIN) != 0#u8)
          change (sentHasFin built.plan).val = _ at hv
          rw [hv]; unfold sentSynFin; rw [hbool]; rfl
        · rfl
      have endV := cur.end_val
      rw [bit] at endV
      simp only [↓reduceIte] at endV
      have ne : endSeq ≠ built.plan.seq := fun h => by
        have := congrArg UScalar.val h; omega
      have nextV := cur.next_val
      rw [ite_neg' ne] at nextV
      have zero := finUnsentBit_sent finEq (by rw [nextV, dataV]; omega)
      omega
  -- The resend cursor.
  have maxEqOfEnd : endSeq.val ≤ c.incarnation.send.max.val →
      a.incarnation.send.max = c.incarnation.send.max := fun h =>
    UScalar.eq_of_val_eq (by rw [maxA]; omega)
  have endAck : built.plan.flags = arrive.ACK → built.plan.text = 0#u64 →
      endSeq.val = built.plan.seq.val := by
    intro hf ht
    have endV := cur.end_val
    obtain ⟨b1, b2⟩ := ack_bits_zero _ hf
    have s1 : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
      rw [b1]; rfl
    have s2 : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      rw [b2]; rfl
    rw [s1, s2, ht] at endV
    simp only [Bool.false_eq_true, ↓reduceIte] at endV
    have z : (0#u64 : U64).val = 0 := rfl
    omega
  have lostData : c.incarnation.resend = .Lost → built.plan.text ≠ 0#u64 →
      built.plan.seq.val < c.incarnation.send.max.val →
      a.incarnation.send.max = c.incarnation.send.max ∧
      c.incarnation.send_cold.rxt.val < built.plan.seq.val + built.plan.text.val ∧
      c.incarnation.send.una.val ≤ built.plan.seq.val ∧
      built.plan.seq.val + built.plan.text.val < c.incarnation.send.max.val := by
    intro hl tne seqLt
    have pos : 0 < built.plan.text.val := by
      rcases Nat.eq_zero_or_pos built.plan.text.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) tne
      · exact h
    obtain ⟨lw, hap, hin⟩ := lostSack hl
    obtain ⟨hu, hx, hm, hsyn⟩ := lost_plan_facts ready hl (lostAtMax hl) seqLt pos lw hap hin
    have endV := cur.end_val
    have s1 : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
      rw [hsyn]; rfl
    rw [s1] at endV
    simp only [Bool.false_eq_true, ↓reduceIte] at endV
    have endLe : endSeq.val ≤ c.incarnation.send.max.val := by
      rw [endV]; split <;> omega
    exact ⟨maxEqOfEnd endLe, hx, hu, hm⟩
  have hRs : resendP a ≤ resendP c := by
    rcases sil.resend with ⟨kept, rxt, _, flags, text0⟩ | ⟨hNo, hFirst, hLost, hrxt⟩
    · have mEq := maxEqOfEnd (by rw [endAck flags text0]; exact ready.plan_facts.seq_le_max)
      unfold resendP; rw [kept, rxt, mEq, una_a, hFa]
    · unfold resendP
      cases hc : c.incarnation.resend with
      | No => rw [hNo hc]
      | First => rw [hFirst hc]; simp
      | Lost =>
        rcases hLost hc with hn | ⟨hal, tne, _, _, seqLt⟩
        · rw [hn]; exact Nat.zero_le _
        · rw [hal]
          obtain ⟨mEq, hx, _, _⟩ := lostData hc tne seqLt
          have rxtA : a.incarnation.send_cold.rxt.val = built.plan.seq.val + built.plan.text.val := by
            rcases hrxt with ⟨_, why⟩ | ⟨v, _, _, _⟩
            · exfalso
              rcases why with t0 | ml | no
              · exact tne t0
              · omega
              · rw [hc] at no; cases no
            · exact v
          dsimp only
          rw [mEq, rxtA, una_a]; omega
  -- One part falls.
  have strict : cursorP r < cursorP c ∨ resendP a < resendP c ∨ repairPart a < repairPart c ∨
      ackBit a < ackBit c ∨ askBit now.val a < askBit now.val c := by
    have hpf := ready.plan_facts
    have ackDrop : c.incarnation.ack_owed = true → (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
        ackBit a < ackBit c := by
      intro owed hne
      rw [acksGone hne]; unfold ackBit; simp [owed]
    rcases hpf.progress with ⟨hend_gt, hocc⟩ | hfirst | ⟨hlost, hrxt_lt, hend_le⟩ |
      ⟨asks, hsq_lt, htx0, hfin0, _, hmu, hntw⟩ | ⟨hao_t, hack_ne, _⟩ | rp
    · -- SND.NXT moves past where it was.
      left
      have endV := cur.end_val
      have ne : endSeq ≠ built.plan.seq := fun h => by
        have := congrArg UScalar.val h; omega
      have nextV := cur.next_val
      rw [ite_neg' ne] at nextV
      exact cursorP_lt_of una_r unaNext (by have := rN.1; omega) (by rw [hFr]; exact post)
        (le_of_eq hFr)
    · rcases sil.resend with ⟨_, _, owed, flags, _⟩ | ⟨_, hFirst, _, _⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (ackDrop owed (ack_flag_set _ flags)))))
      · right; left
        unfold resendP; rw [hFirst hfirst, hfirst]; simp
    · rcases sil.resend with ⟨_, _, owed, flags, _⟩ | ⟨_, _, hLost, hrxt⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (ackDrop owed (ack_flag_set _ flags)))))
      · right; left
        unfold resendP
        rw [hlost]
        rcases hLost hlost with hn | ⟨hal, tne, _, _, seqLt⟩
        · rw [hn]; dsimp only
          omega
        · rw [hal]
          obtain ⟨mEq, _, hu, hm⟩ := lostData hlost tne seqLt
          have rxtA : a.incarnation.send_cold.rxt.val = built.plan.seq.val + built.plan.text.val := by
            rcases hrxt with ⟨_, why⟩ | ⟨v, _, _, _⟩
            · exfalso
              rcases why with t0 | ml | no
              · exact tne t0
              · omega
              · rw [hlost] at no; cases no
            · exact v
          have pos : 0 < built.plan.text.val := by
            rcases Nat.eq_zero_or_pos built.plan.text.val with h | h
            · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) tne
            · exact h
          have spanC : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ rowFlight c := by
            omega
          dsimp only
          rw [mEq, rxtA, una_a, hFa]
          omega
    · -- A keep-alive, or a closed window's probe.
      right; right; right; right
      rw [sil.ask_clear (fun quiet => ready.idle_ok.2.2.2.1 hntw (TcpEffect.keep_alive_owed_of_askDue asks quiet))
        (hsq_lt.trans_le (ready.next_max.trans_eq (congrArg UScalar.val hmu))) htx0 hfin0,
        askBit_of_askDue asks hmu send.clock]
      exact Nat.one_pos
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ackDrop hao_t hack_ne))))
    · -- The path repair.
      right; right; left
      have selected := ready.path_retry_selected rp
      cases hocc : rp.occupies with
      | data positive =>
        have cond : sentRepairCond c built.plan = true := by
          have hseq : built.plan.seq < c.incarnation.send.max := by
            have := rp.withinMax
            change built.plan.seq.val < c.incarnation.send.max.val; omega
          have htext : built.plan.text > 0#u64 := positive
          have hnz : (c.flight.retry_end != 0#u64) = true := bne_iff_ne.mpr rp.retryActive
          have hwin : c.incarnation.send.window > 0#u64 := rp.windowOpen
          unfold sentRepairCond sentRepairReady
          rw [rp.noResend]
          cases hrec : c.incarnation.congestion.recovery with
          | Fast => exact absurd hrec rp.notFast
          | None => simp [hseq, htext, hnz, rp.atMax, hwin]
          | Timeout => simp [hseq, htext, hnz, rp.atMax, hwin]
        obtain ⟨_, _, unaSeq, _, _, _, _⟩ := TcpLayerFlight.plan_path_retry_some_pure selected
        obtain ⟨_, _, _, _, endBound, _⟩ :=
          TcpLayerFlight.plan_path_retry_retry_bounds selected positive
        exact repairPart_lt_data una_a rp.retryActive rp.afterRetryCursor unaSeq
          (by omega) endBound (by have := rp.withinMax; rw [hFa]; omega) (le_of_eq hFa)
          (retryCond cond)
      | fin pending _ empty flags beforeMax =>
        have fcond : sentRepairsFin c built.plan = true := by
          have hseq : built.plan.seq < c.incarnation.send.max := beforeMax
          have hnz : (c.flight.retry_end != 0#u64) = true := bne_iff_ne.mpr rp.retryActive
          have hwin : c.incarnation.send.window > 0#u64 := rp.windowOpen
          have hf := ack_fin_bit _ flags
          unfold sentRepairsFin sentRepairReady
          rw [rp.noResend, pending]
          cases hrec : c.incarnation.congestion.recovery with
          | Fast => exact absurd hrec rp.notFast
          | None => simp [hseq, hnz, rp.atMax, hwin, hf]
          | Timeout => simp [hseq, hnz, rp.atMax, hwin, hf]
        exact repairPart_lt_fin rp.retryActive pending (retryFin empty fcond)
          (shrinks rp.noResend selected)
  -- Sum up.
  apply rowSilent_lt_of eCold (fun o => sil.owes (eOwes ▸ o)) tp (eReset.trans (by unfold resetBit; rw [sil.reset]))
  rw [flightPart_live _ _ r liveR, flightPart_live _ _ c liveC, eResend, eRepair, eAck, eAsk, eSyn]
  obtain ⟨hR1, hR2⟩ := hR
  omega

end TcpLayerNoHangs
