import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Congestion.IdleRestart
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.BuiltLength
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen

/-! # `plan_row` on a well-formed row

`plan_row_ready_or_retry`: `plan_row` on a row with `BurstRowWf` either asks to plan
again (`PLAN_AGAIN`) with the row still well formed, or returns `1` with the row
prepared (`PreparedRowReady`) for the built segment's length. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem plan_row_ready_or_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (key : Std.Array U8 32#usize)
    (row row3 : conn.Conn B E) (built b5 : output.Built) (res : U8)
    (within : now.val ≤ clk.val) (hwf : BurstRowWf lwE clk row)
    (hplan : plan_row iR iM eR eM row key built now = ok (res, row3, b5)) :
    (res = PLAN_AGAIN → BurstRowWf lwE clk row3) ∧
      (res = 1#u8 → ∀ len, output.Built.length b5 = ok len →
        PreparedRowReady iR iM eR eM row3 b5 len) := by
  have zeroNotAgain : (0#u8 : U8) ≠ PLAN_AGAIN := by rewrite [PLAN_AGAIN_eq]; decide
  have oneNotAgain : (1#u8 : U8) ≠ PLAN_AGAIN := by rewrite [PLAN_AGAIN_eq]; decide
  have no_output (code : res = 0#u8) :
      (res = PLAN_AGAIN → BurstRowWf lwE clk row3) ∧
        (res = 1#u8 → ∀ len, output.Built.length b5 = ok len →
          PreparedRowReady iR iM eR eM row3 b5 len) :=
    ⟨fun again => (zeroNotAgain (code.symm.trans again)).elim,
      fun one => ((by decide : (0#u8 : U8) ≠ 1#u8) (code.symm.trans one)).elim⟩
  have built_output (code : res = 1#u8)
      (ready : ∀ len, output.Built.length b5 = ok len → PreparedRowReady iR iM eR eM row3 b5 len) :
      (res = PLAN_AGAIN → BurstRowWf lwE clk row3) ∧
        (res = 1#u8 → ∀ len, output.Built.length b5 = ok len →
          PreparedRowReady iR iM eR eM row3 b5 len) :=
    ⟨fun again => (oneNotAgain (code.symm.trans again)).elim, fun _ => ready⟩
  simp only [TcpEffect.plan_row_eq] at hplan
  obtain ⟨clock, readClock, hplan⟩ := bind_ok_inv hplan
  obtain ⟨bsyn, hbsyn, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row1, hrow1, hplan⟩ := bind_ok_inv hplan
  have clockAt : now.val ≤ clock.val ∧ clock.val ≤ clk.val := by
    split at readClock
    · obtain rfl := ok_inj readClock
      exact ⟨Nat.le_refl _, within⟩
    · rename_i later
      obtain rfl := ok_inj readClock
      exact ⟨Nat.le_of_not_gt later, hwf.now_le⟩
  obtain ⟨clockGe, clockLe⟩ := clockAt
  have rowClock1 : row1.now = clock := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      rw [← ok_inj hrow1]
    | true =>
      simp only [↓reduceIte] at hrow1
      obtain ⟨_, _, seated, seat, _, _, _, _, _, fields⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec iR iM eR eM { row with now := clock } key now
      rw [← ok_inj (seat.symm.trans hrow1), fields]
  have hseat1 : SynSeated row1 := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      intro hd
      rw [TcpLayerTopTimersEmitRow.syn_unsent_spec] at hbsyn
      have hno := ok_inj hbsyn
      simp only [decide_eq_false_iff_not] at hno
      exact hno hd
    | true =>
      simp only [↓reduceIte] at hrow1
      obtain ⟨_, _, seated, seat, _, _, _, _, _, fields⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec iR iM eR eM { row with now := clock } key now
      rw [seat] at hrow1
      have hseated : row1.incarnation.isn = conn.Isn.Seated := by
        rw [← ok_inj hrow1, fields]
      intro hd
      rw [hseated] at hd
      cases hd.1
  have hwf1 : BurstRowWf lwE clk row1 := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1; exact { hwf with now_le := clockLe }
    | true =>
      simp only [↓reduceIte] at hrow1
      have hsyn_st : (row.state = .SynSent ∨ row.state = .SynReceived) ∧ row.send.max = row.send.iss := by
        rw [TcpEffect.syn_unsent_eq] at hbsyn
        exact ((TcpEffect.synUnsent_true _).mp (Result.ok_injective hbsyn)).2
      have hft : HasFourTuple row.state := by rcases hsyn_st.1 with h1 | h1 <;> rw [h1] <;> trivial
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, _⟩ := hwf.ft hft
      obtain ⟨_, start, seated, seat, _, _, hlim, _, _, fields⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec iR iM eR eM { row with now := clock } key now
      rw [seat] at hrow1
      have hstart_lt : start.val < seq.LIMIT.val := by omega
      have hr_seat_eq : ∃ urg : U64, row1 = { row with
            now := clock, incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start },
            incarnation.congestion := { row.incarnation.congestion with recover := start },
            incarnation.isn := conn.Isn.Seated,
            incarnation.send_cold.urgent := urg,
            incarnation.isn_chosen_at := now } := by
        rw [← ok_inj hrow1, fields]
        split <;> exact ⟨_, rfl⟩
      obtain ⟨urg, rfl⟩ := hr_seat_eq
      have hnot_lt_old : ¬ row.send.una.val < row.send.max.val := by
        have hmx : row.send.max.val = row.send.iss.val := congrArg UScalar.val hsyn_st.2
        omega
      have hiss_eq : row.send.una = row.send.iss :=
        UScalar.eq_of_val_eq (by have hmx := congrArg UScalar.val hsyn_st.2; omega)
      have hnot_lt_iu : ¬ row.send.iss.val < row.send.una.val := by
        rw [hiss_eq]; exact lt_irrefl _
      have hka_eq : kaDeadline ({ row with now := clock, incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start }, incarnation.congestion := { row.incarnation.congestion with recover := start }, incarnation.isn := conn.Isn.Seated, incarnation.send_cold.urgent := urg, incarnation.isn_chosen_at := now } : conn.Conn B E) =
          kaDeadline row := by
        unfold kaDeadline keepAliveDeadline; rcases hsyn_st.1 with h1 | h1 <;> simp [h1]
      have hut_eq : utDeadline ({ row with now := clock, incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start }, incarnation.congestion := { row.incarnation.congestion with recover := start }, incarnation.isn := conn.Isn.Seated, incarnation.send_cold.urgent := urg, incarnation.isn_chosen_at := now } : conn.Conn B E) =
          utDeadline row := by
        unfold utDeadline
        by_cases hms : row.user_timeout_ms = seq.FAR
        · simp [hms]
        · simp only [hms, ↓reduceIte]
          rcases hsyn_st.1 with h1 | h1 <;> simp [h1, hnot_lt_old, hnot_lt_iu]
      have hka_ex : keepAliveDeadline ({ row with now := clock, incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start }, incarnation.congestion := { row.incarnation.congestion with recover := start }, incarnation.isn := conn.Isn.Seated, incarnation.send_cold.urgent := urg, incarnation.isn_chosen_at := now } : conn.Conn B E) =
          keepAliveDeadline row := by
        unfold keepAliveDeadline; rcases hsyn_st.1 with h1 | h1 <;> simp [h1]
      have hut_ex : userTimeoutDeadline ({ row with now := clock, incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start }, incarnation.congestion := { row.incarnation.congestion with recover := start }, incarnation.isn := conn.Isn.Seated, incarnation.send_cold.urgent := urg, incarnation.isn_chosen_at := now } : conn.Conn B E) =
          userTimeoutDeadline row := by
        unfold userTimeoutDeadline
        simp only [conn.Conn.user_timeout_ms, conn.Conn.send, conn.Conn.state, conn.Conn.keep_alive_ms,
          conn.Conn.probe_answered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt,
          conn.Conn.probes_unanswered, conn.Conn.outstanding_since]
        by_cases hms : row.settings.user_timeout_ms = seq.FAR
        · simp [hms]
        · simp only [hms, ↓reduceIte]
          change ¬ row.incarnation.send.una.val < row.incarnation.send.max.val at hnot_lt_old
          change row.incarnation.send.una = row.incarnation.send.iss at hiss_eq
          rw [hiss_eq] at hnot_lt_old
          rcases hsyn_st.1 with h1 | h1 <;>
            change row.incarnation.state = _ at h1 <;> simp [h1, hnot_lt_old, hiss_eq]
      refine ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
        ⟨hwf.idle_exact.1, hwf.idle_exact.2.1, fun hi => by rw [hka_ex, hut_ex]; exact hwf.idle_exact.2.2 hi⟩,
        fun _ => ⟨a1, le_refl _, le_refl _, fun _ => le_refl _, le_refl _, le_refl _, hstart_lt,
          a6, a7, a8, a9, a10, ⟨a11.1, by rw [hka_eq]; exact a11.2.1, by rw [hut_eq]; exact a11.2.2.1, a11.2.2.2⟩,
          a12, fun hns _ => by
            exfalso; rcases hsyn_st.1 with h1 | h1
            · exact hns.1 h1
            · exact hns.2.1 h1⟩, clockLe, hwf.rto_cap⟩
  have restartWf (cwnd : U64) (cc : conn.Cc) :
      BurstRowWf lwE clk
        { row1 with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } :=
    ⟨hwf1.ka_ms_ok, hwf1.ut_ms_ok, hwf1.idle_off_iff, hwf1.idle_off_ka,
      hwf1.closed_wake, hwf1.listen_wake, hwf1.idle_exact, hwf1.ft,
      hwf1.now_le, hwf1.rto_cap⟩
  have hbuild_ready : ∀ (r_in : conn.Conn B E) (pl : output.Plan),
      BurstRowWf lwE clk r_in →
      PlanFacts r_in pl →
      (0 < pl.text.val → ∃ source : conn.Conn B E, source.send = r_in.send ∧
        source.sacked = r_in.sacked ∧ output.Conn.plan iR iM eR eM source = ok (.Segment pl)) →
      ((∃ source : conn.Conn B E,
        ({ source with incarnation.congestion.cwnd := r_in.incarnation.congestion.cwnd, incarnation.cc := r_in.incarnation.cc } : conn.Conn B E) = r_in ∧
        source.incarnation.congestion.cwnd.val = r_in.incarnation.congestion.cwnd.val ∧
        output.Conn.plan iR iM eR eM source = ok (.Segment pl)) ∨
        (pl.text = 0#u64 ∧ pl.flags = arrive.ACK ∧
          pl.seq = TcpEffect.emptySeqOf r_in.incarnation.send ∧ r_in.incarnation.ack_owed = true ∧
          DeniedRetransmission iR iM eR eM r_in)) →
      HasFourTuple r_in.state →
      (r_in.state = .TimeWait → pl.text = 0#u64 ∧
        (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) →
      SynSeated r_in →
      (r_in.incarnation.send.next = r_in.incarnation.send.iss →
        r_in.incarnation.send.max = r_in.incarnation.send.iss → r_in.incarnation.state ≠ .TimeWait →
        pl.flags.val.testBit 1 = true) →
      (r_in.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed →
        r_in.incarnation.send.next = r_in.incarnation.send.iss → r_in.incarnation.state ≠ .TimeWait →
        pl.flags.val.testBit 1 = true) →
      TcpLayerTopTimersBurstSent.PlanStart r_in pl →
      output.Conn.build iR iM eR eM r_in pl = ok (some b5) →
      ∀ len, output.Built.length b5 = ok len →
        PreparedRowReady iR iM eR eM r_in b5 len := by
    intro r_in pl hwf_in hpf origin source hft_in twQuiet seat_in unsent_in owed_in start_in ho
      len hlen
    have hlen_eq : len.val = b5.header.val + (UScalar.cast UScalarTy.Usize b5.plan.text).val := by
      cases (TcpEffect.built_length_effect b5 len).mp hlen with
      | mk hadd => exact add_ok b5.header _ len hadd
    obtain ⟨a1, a2, a2', _, a4, a4', a5, _, _, a8, _, _, a11, a12, _⟩ := hwf_in.ft hft_in
    have hpl_eq : b5.plan = pl :=
      (build_header_and_len iR iM eR eM r_in pl b5 a1 a12 ho).1
    have hpf' : PlanFacts r_in b5.plan := by
      rw [hpl_eq]; exact ⟨hpf.seq_ge_una_or_ka, hpf.seq_le_max, hpf.progress, hpf.ka_exact⟩
    refine ⟨hlen_eq, by rwa [hpl_eq], hpf', a1, a12, a2, a2', a4, a4', a5, a8,
      hwf_in.ka_ms_ok hft_in, hwf_in.ut_ms_ok hft_in, a11, ?_, hft_in, ?_, seat_in,
      by rw [hpl_eq]; exact unsent_in, by rw [hpl_eq]; exact start_in, ?_,
      by rw [hpl_eq]; exact owed_in⟩
    · rw [hpl_eq]
      exact origin
    · rw [hpl_eq]
      intro occupied tw
      obtain ⟨text, control⟩ := twQuiet tw
      rcases occupied with positive | flags
      · rw [text] at positive
        exact Nat.lt_irrefl 0 positive
      · exact flags control
    · rw [hpl_eq]
      rcases source with ⟨src, srcEq, srcCwnd, srcPlan⟩ | ack
      · refine Or.inl ⟨src, ?_, srcCwnd, srcPlan⟩
        exact congrArg (fun r : conn.Conn B E => ({ r with now := r_in.now } : conn.Conn B E)) srcEq
      · exact Or.inr ack
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
    exact no_output rfl
  | Nothing =>
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
    exact no_output rfl
  | Segment pl =>
    dsimp only at hplan
    have hft1 : HasFourTuple row1.state := by
      by_contra hn
      have hcl_or_li : row1.state = .Closed ∨ row1.state = .Listen := by
        cases hs : row1.state <;> simp [HasFourTuple, hs] at hn ⊢
      have ackOnly : TcpEffect.AckOnly row1.incarnation.state := by
        rcases hcl_or_li with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      rw [TcpEffect.plan_of_ackOnly _ _ _ _ ackOnly] at hp
      obtain ⟨o0, ho0, hp⟩ := bind_ok_inv hp
      cases TcpEffect.segment_or_nothing_segment.mp hp
      cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho0 with
      | owed _ state =>
        apply state
        rcases hcl_or_li with h1 | h1 <;> change row1.incarnation.state = _ at h1 <;>
          simp [TcpEffect.BeforeSync, h1]
    obtain ⟨_, a2, a2', a3, a4, a4', _, _, _, _, _, _, _, _, a13⟩ := hwf1.ft hft1
    have twAck (tw : row1.state = .TimeWait) :
        output.Conn.plan_ack iR iM eR eM row1 = ok (some pl) := by
      have ack := hp
      change row1.incarnation.state = .TimeWait at tw
      rw [TcpEffect.plan_of_ackOnly _ _ _ _ (Or.inr (Or.inr tw))] at ack
      obtain ⟨o0, observed, result⟩ := bind_ok_inv ack
      rw [TcpEffect.segment_or_nothing_eq] at result
      cases o0 with
      | none => cases ok_inj result
      | some planned =>
        obtain rfl := output.Planned.Segment.inj (ok_inj result)
        exact observed
    have twQuiet (tw : row1.state = .TimeWait) : pl.text = 0#u64 ∧
        (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
      plan_ack_quiet iR iM eR eM row1 pl (twAck tw)
    have hpf1 : PlanFacts row1 pl := by
      by_cases timeWait : row1.incarnation.state = .TimeWait
      · exact (plan_ack_facts iR iM eR eM row1 pl a2 a4' a2' a4 (twAck timeWait)).1
      · exact plan_gives_facts iR iM eR eM row1 pl (fun _ => a2) (fun _ => a2') (fun _ hns => a3 hns)
          (fun _ => a4) (fun _ => a4') (fun _ hns hl => a13 ⟨hns.1, hns.2, timeWait⟩ hl) hp
    have hstart1 : TcpLayerTopTimersBurstSent.PlanStart row1 pl := by
      by_cases timeWait : row1.incarnation.state = .TimeWait
      · exact TcpLayerTopTimersBurstSent.planStart_of_quiet (twQuiet timeWait).1 (twQuiet timeWait).2
      · exact TcpLayerTopTimersBurstSent.planStart_of_cursor
          (plan_gives_cursor iR iM eR eM row1 pl (fun _ => a2) (fun _ => a2') (fun _ hns => a3 hns)
            (fun _ => a4) (fun _ => a4') (fun _ hns hl => a13 ⟨hns.1, hns.2, timeWait⟩ hl) hp)
    by_cases hasText : pl.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hplan
      let planned := row1
      have eq : planned = row1 := rfl
      rw [← eq] at hplan
      have plannedFrame : ∃ cwnd cc, planned =
          { row1 with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
          cwnd.val ≤ row1.incarnation.congestion.cwnd.val :=
        ⟨row1.congestion.cwnd, row1.incarnation.cc, rfl, Nat.le_refl _⟩
      have cwndEq : row1.incarnation.congestion.cwnd.val = planned.incarnation.congestion.cwnd.val :=
        rfl
      clear_value planned
    case' pos =>
      rw [ite_eq_left hasText] at hplan
      obtain ⟨idle, -, hplan⟩ := bind_ok_inv hplan
      obtain ⟨rto, -, hplan⟩ := bind_ok_inv hplan
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at hplan
        let planned := row1
        have eq : planned = row1 := rfl
        rw [← eq] at hplan
        have plannedFrame : ∃ cwnd cc, planned =
            { row1 with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
            cwnd.val ≤ row1.incarnation.congestion.cwnd.val :=
          ⟨row1.congestion.cwnd, row1.incarnation.cc, rfl, Nat.le_refl _⟩
        have cwndEq : row1.incarnation.congestion.cwnd.val = planned.incarnation.congestion.cwnd.val :=
          rfl
        clear_value planned
      case' pos =>
        rw [ite_eq_left idleDue] at hplan
        obtain ⟨⟨again, planned⟩, restartRun, hplan⟩ := bind_ok_inv hplan
        simp only [uncurry_apply_pair] at hplan
        have againLe : again = false →
            row1.incarnation.congestion.cwnd.val ≤ planned.incarnation.congestion.cwnd.val := by
          intro notAgain
          obtain ⟨c_cg, cc, heq_again, hframe⟩ :=
            TcpEffect.restart_after_idle_shape iR iM eR eM restartRun
          rw [notAgain] at heq_again
          have hnot : ¬ (c_cg.cwnd < row1.incarnation.congestion.cwnd) := fun hlt => by
            rw [decide_eq_true hlt] at heq_again
            cases heq_again
          rw [hframe]
          change row1.incarnation.congestion.cwnd.val ≤ c_cg.cwnd.val
          have hnot' : ¬ (c_cg.cwnd.val < row1.incarnation.congestion.cwnd.val) := hnot
          omega
        have plannedFrame : ∃ cwnd cc, planned =
            { row1 with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
            cwnd.val ≤ row1.incarnation.congestion.cwnd.val := by
          match (TcpEffect.restart_after_idle_effect iR iM eR eM row1 now (again, planned)).mp
              restartRun with
          | .reno (restart_ok := run) .. =>
            cases (TcpEffect.Congestion.idle_restart_effect _ _ _ _).mp run with
            | @restarted _ cwnd _ _ minRun =>
              exact ⟨cwnd, row1.incarnation.cc, rfl,
                (TcpEffect.min64_val minRun).trans_le (Nat.min_le_right _ _)⟩
            | kept _ => exact ⟨_, row1.incarnation.cc, rfl, Nat.le_refl _⟩
          | .cubic (restart_ok := run) .. =>
            cases (TcpEffect.Congestion.cubic_idle_restart_effect _ _ _ _ _).mp run with
            | @restarted _ cwnd _ _ minRun =>
              exact ⟨cwnd, _, rfl,
                (TcpEffect.min64_val minRun).trans_le (Nat.min_le_right _ _)⟩
            | kept _ => exact ⟨_, _, rfl, Nat.le_refl _⟩
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at hplan
          have noIncrease : planned.incarnation.congestion.cwnd.val ≤
              row1.incarnation.congestion.cwnd.val := by
            obtain ⟨_, _, same, nonincrease⟩ := plannedFrame
            rw [same]
            exact nonincrease
          have cwndEq := Nat.le_antisymm (againLe (Bool.eq_false_iff.mpr retry)) noIncrease
        case' pos =>
          rw [ite_eq_left retry] at hplan
          obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (ok_inj hplan)
          obtain ⟨_, _, eq, _⟩ := plannedFrame
          refine ⟨fun _ => ?_, fun code => (oneNotAgain code.symm).elim⟩
          rw [eq]
          exact restartWf _ _
    all_goals
      obtain ⟨_, _, plannedEq, _⟩ := plannedFrame
      have hwfPlanned : BurstRowWf lwE clk planned := plannedEq.symm ▸ restartWf _ _
      have hftPlanned : HasFourTuple planned.state := by rw [plannedEq]; exact hft1
      have planFacts : PlanFacts planned pl := by
        rw [plannedEq]
        exact ⟨hpf1.seq_ge_una_or_ka, hpf1.seq_le_max, hpf1.progress, hpf1.ka_exact⟩
      have twQuietPlanned (tw : planned.state = .TimeWait) :
          pl.text = 0#u64 ∧ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
        rw [plannedEq] at tw
        exact twQuiet tw
      have sendEq : row1.send = planned.send := by rw [plannedEq]
      have srcEq : ({ row1 with incarnation.congestion.cwnd := planned.incarnation.congestion.cwnd, incarnation.cc := planned.incarnation.cc } : conn.Conn B E) = planned := by rw [plannedEq]
      have sackEq : row1.sacked = planned.sacked := by rw [plannedEq]
      have seatPlanned : SynSeated planned := by rw [plannedEq]; exact hseat1
      have startPlanned : TcpLayerTopTimersBurstSent.PlanStart planned pl := by
        rw [plannedEq]; exact hstart1
      have unsentPlanned : planned.incarnation.send.next = planned.incarnation.send.iss →
          planned.incarnation.send.max = planned.incarnation.send.iss →
          planned.incarnation.state ≠ .TimeWait → pl.flags.val.testBit 1 = true ∧
            pl.seq = planned.incarnation.send.iss := by
        rw [plannedEq]
        intro hni _ hntw
        exact plan_unsent_syn iR iM eR eM row1 pl hp hni hntw
      have owedPlanned : planned.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed →
          planned.incarnation.send.next = planned.incarnation.send.iss →
          planned.incarnation.state ≠ .TimeWait → pl.flags.val.testBit 1 = true := by
        rw [plannedEq]
        intro _ hni hntw
        exact (plan_unsent_syn iR iM eR eM row1 pl hp hni hntw).1
      split at hplan
      · rename_i hseqLt
        simp only [lift, bind_ok] at hplan
        split at hplan
        · rename_i occupying
          obtain ⟨⟨allow, row2⟩, hcr, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
          cases allow with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hplan
            obtain ⟨reached, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨timers, settled, hplan⟩ := bind_ok_inv hplan
            obtain ⟨ack, hAck, hplan⟩ := bind_ok_inv hplan
            cases ack with
            | none =>
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
              exact no_output rfl
            | some ack =>
              obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
              cases o with
              | none =>
                obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
                exact no_output rfl
              | some b1 =>
                simp only [lift, bind_ok] at hplan
                obtain ⟨one, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
                refine built_output one.symm ?_
                have hwf2 := retransmission_allowed_preserves_wf iR iM eR eM lwE clk now planned row2 pl.flags
                  false hwfPlanned hcr
                obtain ⟨_, _, checked, denied, _⟩ :=
                  TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM planned pl.flags now
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans checked))
                have state2 : row2.state = planned.state := by
                  rw [(denied rfl).2]
                have hft2 : HasFourTuple row2.state := state2 ▸ hftPlanned
                have cleaned : BurstRowWf lwE clk { row2 with incarnation.timers := timers } := by
                  rcases denied_persist_timers row2.timers timers reached settled with rfl | ⟨_, rfl⟩
                  · exact hwf2
                  · refine { hwf2 with closed_wake := ?_, listen_wake := ?_ }
                    · intro closed
                      change row2.state = .Closed at closed
                      rw [closed] at hft2
                      exact False.elim hft2
                    · intro listen
                      change row2.state = .Listen at listen
                      rw [listen] at hft2
                      exact False.elim hft2
                obtain ⟨_, lower, lowerNext, _, upperNext, upper, _⟩ := hwf2.ft hft2
                have seat2 : SynSeated { row2 with incarnation.timers := timers } := by
                  rw [(denied rfl).2]; exact seatPlanned
                have ackFacts := plan_ack_facts iR iM eR eM { row2 with incarnation.timers := timers } ack
                  lower upper lowerNext upperNext hAck
                have quiet := plan_ack_quiet iR iM eR eM { row2 with incarnation.timers := timers } ack hAck
                exact hbuild_ready { row2 with incarnation.timers := timers } ack cleaned ackFacts.1
                  (fun positive => by rw [quiet.1] at positive; exact False.elim (Nat.lt_irrefl 0 positive))
                  (Or.inr (by
                    cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp hAck with
                    | owed owed _ =>
                      refine ⟨rfl, rfl, rfl, owed, row1, planned, row2, pl, now, hp, srcEq,
                        hseqLt, occupying, hcr, rfl, ?_⟩
                      change now.val ≤ row2.now.val
                      rw [(denied rfl).2]
                      change now.val ≤ planned.now.val
                      rw [plannedEq]
                      change now.val ≤ row1.now.val
                      rw [rowClock1]
                      exact clockGe))
                  hft2 (fun _ => quiet) seat2 (fun hni hmi hntw => by
                    exfalso
                    have hsend : row2.incarnation.send = planned.incarnation.send := by
                      rw [(denied rfl).2]
                    have hst2 : row2.incarnation.state = planned.incarnation.state := by
                      rw [(denied rfl).2]
                    change row2.incarnation.send.next = row2.incarnation.send.iss at hni
                    change row2.incarnation.send.max = row2.incarnation.send.iss at hmi
                    change row2.incarnation.state ≠ .TimeWait at hntw
                    rw [hsend] at hni hmi
                    rw [hst2] at hntw
                    have hseq := (unsentPlanned hni hmi hntw).2
                    have hlt : pl.seq.val < planned.incarnation.send.max.val := hseqLt
                    rw [hseq, hmi] at hlt
                    exact Nat.lt_irrefl _ hlt)
                  (fun hfo hni hntw => by
                    -- an owed first SYN,ACK at SND.NXT = ISS is exempt, so it was not denied
                    exfalso
                    have hrow2 := (denied rfl).2
                    have hsend : row2.incarnation.send = planned.incarnation.send := by rw [hrow2]
                    have hst2 : row2.incarnation.state = planned.incarnation.state := by rw [hrow2]
                    have hfo2 : row2.incarnation.send_cold = planned.incarnation.send_cold := by
                      rw [hrow2]
                    change row2.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed at hfo
                    change row2.incarnation.send.next = row2.incarnation.send.iss at hni
                    change row2.incarnation.state ≠ .TimeWait at hntw
                    rw [hfo2] at hfo
                    rw [hsend] at hni
                    rw [hst2] at hntw
                    have hx := TcpLayerRetransAllowed.exempt_of_testBit hfo
                      (owedPlanned hfo hni hntw)
                    have hgo := TcpLayerRetransAllowed.retransmission_allowed_exempt iR iM eR eM
                      planned pl.flags now hx
                    have hbad := (Prod.mk.inj (ok_inj (hcr.symm.trans hgo))).1
                    cases hbad)
                  (TcpLayerTopTimersBurstSent.planStart_of_quiet quiet.1 quiet.2) ho
          | true =>
            simp only [↓reduceIte] at hplan
            obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
            cases o with
            | none =>
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
              exact no_output rfl
            | some b1 =>
              simp only [lift, bind_ok] at hplan
              obtain ⟨one, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
              refine built_output one.symm ?_
              have hwf2 := retransmission_allowed_preserves_wf iR iM eR eM lwE clk now planned row3 pl.flags
                true hwfPlanned hcr
              obtain ⟨al', r2', hcr', _, hcr_t⟩ :=
                TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM planned pl.flags now
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
              rw [(hcr_t rfl).1] at ho ⊢
              exact hbuild_ready planned pl hwfPlanned planFacts (fun _ => ⟨row1, sendEq, sackEq, hp⟩) (Or.inl ⟨row1, srcEq, cwndEq, hp⟩) hftPlanned twQuietPlanned seatPlanned (fun a b c => (unsentPlanned a b c).1) owedPlanned startPlanned ho
        · obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
          cases o with
          | none =>
            obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
            exact no_output rfl
          | some b1 =>
            simp only [lift, bind_ok] at hplan
            obtain ⟨one, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
            refine built_output one.symm ?_
            exact hbuild_ready row3 pl hwfPlanned planFacts (fun _ => ⟨row1, sendEq, sackEq, hp⟩) (Or.inl ⟨row1, srcEq, cwndEq, hp⟩) hftPlanned twQuietPlanned seatPlanned (fun a b c => (unsentPlanned a b c).1) owedPlanned startPlanned ho
      · obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
        cases o with
        | none =>
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
          exact no_output rfl
        | some b1 =>
          simp only [lift, bind_ok] at hplan
          obtain ⟨one, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
          refine built_output one.symm ?_
          exact hbuild_ready row3 pl hwfPlanned planFacts (fun _ => ⟨row1, sendEq, sackEq, hp⟩) (Or.inl ⟨row1, srcEq, cwndEq, hp⟩) hftPlanned twQuietPlanned seatPlanned (fun a b c => (unsentPlanned a b c).1) owedPlanned startPlanned ho

end TcpLayerTopTimersBurstHost
