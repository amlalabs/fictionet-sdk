import FictionetLayerTcp.Groups.output_next_path_retry_hole_loop
import TcpLayer.Effect.Flight.RetriesFin
import TcpLayer.Effect.Flight.RetryAt
import Library
import FictionetLayerTcp.Groups.output_Conn_plan_path_retry

/-! # `Conn::plan_path_retry`, the one place proofs read it

Plans the next unsacked portion of an oversized outstanding packet when
`SND.NXT = SND.MAX` and ECN timer hold is off.

`plan_path_retry_effect` states a run as `PlanPathRetryRun`. This is the only
file that unfolds `output.Conn.plan_path_retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The FIN position `Conn::plan_path_retry` may retry below `edge1`: one
constructor per outcome of the FIN candidate. -/
inductive PathRetryFin {B E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (edge1 : U64) : Option U64 → Prop
  /-- No CLOSE yet. -/
  | not_sent (fin_none : self.incarnation.send.fin = .None) :
      PathRetryFin eR eM self edge1 none
  /-- The FIN is queued, not sent. -/
  | queued (fin_queued : self.incarnation.send.fin = .Queued) :
      PathRetryFin eR eM self edge1 none
  /-- The FIN went, but the repair does not cover it. -/
  | no_retry {at_ : U64} (sent : self.incarnation.send.fin = .Sent at_)
      (no_retry : self.flight.retry_fin = false) :
      PathRetryFin eR eM self edge1 none
  /-- The repair cursor is past the FIN. -/
  | retry_after {at_ : U64} (sent : self.incarnation.send.fin = .Sent at_)
      (retry : self.flight.retry_fin = true) (after : ¬ self.flight.retry_at ≤ at_) :
      PathRetryFin eR eM self edge1 none
  /-- The FIN is below SND.UNA. -/
  | before_una {at_ : U64} (sent : self.incarnation.send.fin = .Sent at_)
      (retry : self.flight.retry_fin = true) (at_retry : self.flight.retry_at ≤ at_)
      (below : ¬ self.incarnation.send.una ≤ at_) :
      PathRetryFin eR eM self edge1 none
  /-- The FIN is at or past the edge. -/
  | past_edge {at_ : U64} (sent : self.incarnation.send.fin = .Sent at_)
      (retry : self.flight.retry_fin = true) (at_retry : self.flight.retry_at ≤ at_)
      (from_una : self.incarnation.send.una ≤ at_) (past : ¬ at_ < edge1) :
      PathRetryFin eR eM self edge1 none
  /-- The FIN position is SACKed. -/
  | sacked {at_ next start stop : U64} (sent : self.incarnation.send.fin = .Sent at_)
      (retry : self.flight.retry_fin = true) (at_retry : self.flight.retry_at ≤ at_)
      (from_una : self.incarnation.send.una ≤ at_) (inside : at_ < edge1)
      (next_ok : at_ + 1#u64 = ok next)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked at_ next = ok (start, stop))
      (no_hole : ¬ start < stop) :
      PathRetryFin eR eM self edge1 none
  /-- The FIN position is a hole: the FIN goes again. -/
  | hole {at_ next start stop : U64} (sent : self.incarnation.send.fin = .Sent at_)
      (retry : self.flight.retry_fin = true) (at_retry : self.flight.retry_at ≤ at_)
      (from_una : self.incarnation.send.una ≤ at_) (inside : at_ < edge1)
      (next_ok : at_ + 1#u64 = ok next)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked at_ next = ok (start, stop))
      (is_hole : start < stop) :
      PathRetryFin eR eM self edge1 (some at_)

/-- A data repair retains FIN only when the FIN position is eligible. -/
abbrev pathRetryDataPlan (fin : Option U64) (plan : output.Plan) : output.Plan :=
  if fin.isNone then { plan with flags := plan.flags &&& ~~~ arrive.FIN } else plan

/-- The FIN by itself is considered after the data query returns no hole. -/
abbrev pathRetryFinOnly {B E : Type _} (row : conn.Conn B E) (fin : Option U64) : Option output.Plan :=
  match fin with
  | none => none
  | some at_ =>
    if row.incarnation.send.una ≤ row.incarnation.congestion.recover then
      if at_ != row.incarnation.send.una then none
      else some { seq := at_, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }
    else some { seq := at_, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }

/-- Effective retry ceiling in `Conn::plan_path_retry`: during timeout recovery,
clamped to `max(SND.UNA, timer_resent_end)`. -/
inductive PlanPathRetryEdge {B E : Type _} (self : conn.Conn B E) (edge : U64) : U64 → Prop
  | none_rec (rec_none : self.incarnation.congestion.recovery = .None) :
      PlanPathRetryEdge self edge edge
  | timeout_rec {cap edge1 : U64}
      (rec_timeout : self.incarnation.congestion.recovery = .Timeout)
      (cap_ok : seq.max64 self.incarnation.send.una self.incarnation.send_cold.timer_resent_end = ok cap)
      (clamp_ok : seq.min64 edge cap = ok edge1) :
      PlanPathRetryEdge self edge edge1

/-- What a run of `Conn::plan_path_retry` answers. -/
inductive PlanPathRetryRun {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) : Option output.Plan → Prop
  /-- Rewound send cursor (`send.next ≠ send.max`): returns `none`. -/
  | rewound (ne_max : self.incarnation.send.next ≠ self.incarnation.send.max) :
      PlanPathRetryRun bR bM eR eM self none
  /-- ECN timer hold active: returns `none`. -/
  | ecn_hold
      (at_max : self.incarnation.send.next = self.incarnation.send.max)
      (hold : self.incarnation.ecn.timer_hold = true) :
      PlanPathRetryRun bR bM eR eM self none
  /-- R1 threshold already reached: returns `none`. -/
  | r1_reached
      (at_max : self.incarnation.send.next = self.incarnation.send.max)
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (at_r1 : self.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS) :
      PlanPathRetryRun bR bM eR eM self none
  /-- Fast recovery active: returns `none`. -/
  | fast_recovery
      (at_max : self.incarnation.send.next = self.incarnation.send.max)
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (below_r1 : ¬ (self.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS))
      (fast : self.incarnation.congestion.recovery = .Fast) :
      PlanPathRetryRun bR bM eR eM self none
  /-- With no oversized data hole, only the eligible FIN can go. -/
  | no_hole {allowed edge edge1 : U64} {fin : Option U64} {out : Option output.Plan}
      (at_max : self.incarnation.send.next = self.incarnation.send.max)
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (below_r1 : ¬ (self.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS))
      (not_fast : self.incarnation.congestion.recovery ≠ .Fast)
      (allowed_ok : seq.min64 self.incarnation.send.window self.incarnation.congestion.cwnd = ok allowed)
      (edge_ok : seq.min64
        (core.num.U64.saturating_add self.incarnation.send.una allowed)
        self.incarnation.send.max = ok edge)
      (edge1_ok : PlanPathRetryEdge self edge edge1)
      (fin_ok : PathRetryFin eR eM self edge1 fin)
      (hole_none : output.next_path_retry_hole eR eM self.flight self.sacked
        self.incarnation.send.una edge1 self.incarnation.agreed.send_mss = ok none)
      (fin_plan : pathRetryFinOnly self fin = out) :
      PlanPathRetryRun bR bM eR eM self out
  /-- Recovery still active (`una ≤ recover`) with `start ≠ una`: returns `none`. -/
  | post_rto_skip {allowed edge edge1 start «end» : U64} {fin : Option U64}
      (at_max : self.incarnation.send.next = self.incarnation.send.max)
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (below_r1 : ¬ (self.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS))
      (not_fast : self.incarnation.congestion.recovery ≠ .Fast)
      (allowed_ok : seq.min64 self.incarnation.send.window self.incarnation.congestion.cwnd = ok allowed)
      (edge_ok : seq.min64
        (core.num.U64.saturating_add self.incarnation.send.una allowed)
        self.incarnation.send.max = ok edge)
      (edge1_ok : PlanPathRetryEdge self edge edge1)
      (fin_ok : PathRetryFin eR eM self edge1 fin)
      (hole_some : output.next_path_retry_hole eR eM self.flight self.sacked
        self.incarnation.send.una edge1 self.incarnation.agreed.send_mss = ok (some (start, «end»)))
      (in_rec : self.incarnation.send.una ≤ self.incarnation.congestion.recover)
      (ne_una : start ≠ self.incarnation.send.una) :
      PlanPathRetryRun bR bM eR eM self none
  /-- Hole found, but `min(min(end - start, held), data_mss) = 0`: returns `none`. -/
  | zero_text {allowed edge edge1 start «end» off held span avail dmss : U64} {fin : Option U64}
      (at_max : self.incarnation.send.next = self.incarnation.send.max)
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (below_r1 : ¬ (self.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS))
      (not_fast : self.incarnation.congestion.recovery ≠ .Fast)
      (allowed_ok : seq.min64 self.incarnation.send.window self.incarnation.congestion.cwnd = ok allowed)
      (edge_ok : seq.min64
        (core.num.U64.saturating_add self.incarnation.send.una allowed)
        self.incarnation.send.max = ok edge)
      (edge1_ok : PlanPathRetryEdge self edge edge1)
      (fin_ok : PathRetryFin eR eM self edge1 fin)
      (hole_some : output.next_path_retry_hole eR eM self.flight self.sacked
        self.incarnation.send.una edge1 self.incarnation.agreed.send_mss = ok (some (start, «end»)))
      (order_ok : self.incarnation.send.una ≤ self.incarnation.congestion.recover →
        start = self.incarnation.send.una)
      (off_ok : seq.sub0 start self.incarnation.send.una = ok off)
      (held_ok : seq.sub0 (UScalar.cast .U64 self.send_buffer.len) off = ok held)
      (sub_ok : «end» - start = ok span)
      (avail_ok : seq.min64 span held = ok avail)
      (data_mss_ok : output.Conn.data_mss bR bM eR eM self = ok dmss)
      (min_ok : seq.min64 avail dmss = ok 0#u64) :
      PlanPathRetryRun bR bM eR eM self none
  /-- Hole found with positive `text`: plans `plan_again start text`. -/
  | planned {allowed edge edge1 start «end» off held span avail dmss text : U64}
      {fin : Option U64} {plan : output.Plan}
      (at_max : self.incarnation.send.next = self.incarnation.send.max)
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (below_r1 : ¬ (self.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS))
      (not_fast : self.incarnation.congestion.recovery ≠ .Fast)
      (allowed_ok : seq.min64 self.incarnation.send.window self.incarnation.congestion.cwnd = ok allowed)
      (edge_ok : seq.min64
        (core.num.U64.saturating_add self.incarnation.send.una allowed)
        self.incarnation.send.max = ok edge)
      (edge1_ok : PlanPathRetryEdge self edge edge1)
      (fin_ok : PathRetryFin eR eM self edge1 fin)
      (hole_some : output.next_path_retry_hole eR eM self.flight self.sacked
        self.incarnation.send.una edge1 self.incarnation.agreed.send_mss = ok (some (start, «end»)))
      (order_ok : self.incarnation.send.una ≤ self.incarnation.congestion.recover →
        start = self.incarnation.send.una)
      (off_ok : seq.sub0 start self.incarnation.send.una = ok off)
      (held_ok : seq.sub0 (UScalar.cast .U64 self.send_buffer.len) off = ok held)
      (sub_ok : «end» - start = ok span)
      (avail_ok : seq.min64 span held = ok avail)
      (data_mss_ok : output.Conn.data_mss bR bM eR eM self = ok dmss)
      (min_ok : seq.min64 avail dmss = ok text)
      (text_pos : text ≠ 0#u64)
      (plan_ok : output.Conn.plan_again bR bM eR eM self start text = ok plan) :
      PlanPathRetryRun bR bM eR eM self (some (pathRetryDataPlan fin plan))

private theorem row_recovery_self {B E : Type _} (row : conn.Conn B E) (r : congestion.Recovery)
    (h : row.incarnation.congestion.recovery = r) :
    { row with
      incarnation :=
        { row.incarnation with
          congestion := { row.incarnation.congestion with recovery := r },
          send_cold := row.incarnation.send_cold } } = row := by
  subst h
  rfl

private theorem row_fin_rec_self {B E : Type _} (row : conn.Conn B E) (f : conn.Fin)
    (r : congestion.Recovery) (hf : row.incarnation.send.fin = f)
    (hr : row.incarnation.congestion.recovery = r) :
    { row with
      incarnation :=
        { row.incarnation with
          send := { row.incarnation.send with fin := f },
          congestion := { row.incarnation.congestion with recovery := r },
          send_cold := row.incarnation.send_cold } } = row := by
  rw [← hf, ← hr]

/-- The path retry planner reads neither the clock nor the Cubic state. -/
theorem plan_path_retry_context_eq {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (cc : conn.Cc) :
    output.Conn.plan_path_retry bR bM eR eM { row with now := now, incarnation.cc := cc } =
      output.Conn.plan_path_retry bR bM eR eM row := by
  unfold output.Conn.plan_path_retry
  rfl

/-- The path retry planner does not read the path MSS. -/
theorem plan_path_retry_path_mss {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (p : U64) :
    output.Conn.plan_path_retry bR bM eR eM { row with incarnation.send_cold.path_mss := p } =
      output.Conn.plan_path_retry bR bM eR eM row := by
  let r' : conn.Conn B E := { row with incarnation.send_cold.path_mss := p }
  have hdmss : ∀ f r, output.Conn.data_mss bR bM eR eM
      { r' with incarnation := { r'.incarnation with
        send := { r'.incarnation.send with fin := f },
        congestion := { r'.incarnation.congestion with recovery := r },
        send_cold := r'.incarnation.send_cold } } =
      output.Conn.data_mss bR bM eR eM
      { row with incarnation := { row.incarnation with
        send := { row.incarnation.send with fin := f },
        congestion := { row.incarnation.congestion with recovery := r },
        send_cold := row.incarnation.send_cold } } :=
    fun _ _ => rfl
  have hagain : ∀ f r s t, output.Conn.plan_again bR bM eR eM
      { r' with incarnation := { r'.incarnation with
        send := { r'.incarnation.send with fin := f },
        congestion := { r'.incarnation.congestion with recovery := r },
        send_cold := r'.incarnation.send_cold } } s t =
      output.Conn.plan_again bR bM eR eM
      { row with incarnation := { row.incarnation with
        send := { row.incarnation.send with fin := f },
        congestion := { row.incarnation.congestion with recovery := r },
        send_cold := row.incarnation.send_cold } } s t :=
    fun _ _ _ _ => rfl
  show output.Conn.plan_path_retry bR bM eR eM r' = output.Conn.plan_path_retry bR bM eR eM row
  unfold output.Conn.plan_path_retry
  cases row.incarnation.congestion.recovery <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc,
      hdmss, hagain] <;>
    rfl

private theorem plan_path_retry_to_run {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (out : Option output.Plan)
    (run : output.Conn.plan_path_retry bR bM eR eM row = ok out) :
    PlanPathRetryRun bR bM eR eM row out := by
  unfold output.Conn.plan_path_retry at run
  by_cases atMax : row.incarnation.send.next = row.incarnation.send.max
  · have same : (row.incarnation.send.next != row.incarnation.send.max) = false := by
      rw [atMax, bne_self_eq_false]
    simp only [same, Bool.false_eq_true, ↓reduceIte] at run
    cases hold : row.incarnation.ecn.timer_hold with
    | true =>
      simp only [hold, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .ecn_hold atMax hold
    | false =>
      simp only [hold, Bool.false_eq_true, ↓reduceIte] at run
      by_cases r1 : row.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS
      · simp only [r1, ↓reduceIte] at run
        cases Library.ok_inj run
        exact .r1_reached atMax hold r1
      · simp only [r1, ↓reduceIte] at run
        cases recovery : row.incarnation.congestion.recovery
        case Fast =>
          simp only [recovery, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
          cases Library.ok_inj run
          exact .fast_recovery atMax hold r1 recovery
        case' None =>
          have fast : row.incarnation.congestion.recovery ≠ .Fast := by
            rw [recovery]; intro h; cases h
          simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
            lift] at run
          obtain ⟨allowed, allowedOk, run⟩ := Library.bind_ok_inv run
          obtain ⟨edge, edgeOk, run⟩ := Library.bind_ok_inv run
          let edge1 := edge
          have edgeRun : PlanPathRetryEdge row edge edge1 := .none_rec recovery
        case' Timeout =>
          have fast : row.incarnation.congestion.recovery ≠ .Fast := by
            rw [recovery]; intro h; cases h
          simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
            lift, Std.bind_assoc] at run
          obtain ⟨allowed, allowedOk, run⟩ := Library.bind_ok_inv run
          obtain ⟨edge, edgeOk, run⟩ := Library.bind_ok_inv run
          obtain ⟨cap, capOk, run⟩ := Library.bind_ok_inv run
          obtain ⟨edge1, clampOk, run⟩ := Library.bind_ok_inv run
          have edgeRun : PlanPathRetryEdge row edge edge1 := .timeout_rec recovery capOk clampOk
        all_goals
          obtain ⟨⟨f, fin⟩, hfin, run⟩ := Library.bind_ok_inv run
          have hfinEq : f = row.incarnation.send.fin ∧ PathRetryFin eR eM row edge1 fin := by
            revert hfin
            cases sent : row.incarnation.send.fin with
            | None =>
              intro hfin
              simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
              obtain ⟨rfl, rfl⟩ := hfin
              exact ⟨rfl, .not_sent sent⟩
            | Queued =>
              intro hfin
              simp only [Result.ok.injEq, Prod.mk.injEq] at hfin
              obtain ⟨rfl, rfl⟩ := hfin
              exact ⟨rfl, .queued sent⟩
            | Sent at_ =>
              intro hfin
              simp only [flight_retries_fin_eq, flight_retry_at_eq, bind_ok] at hfin
              obtain ⟨o, ho, hpair⟩ := Library.bind_ok_inv hfin
              simp only [Result.ok.injEq, Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              refine ⟨rfl, ?_⟩
              cases retry : row.flight.retry_fin with
              | false =>
                simp only [retry, Bool.false_eq_true, ↓reduceIte] at ho
                cases Library.ok_inj ho
                exact .no_retry sent retry
              | true =>
                simp only [retry, ↓reduceIte] at ho
                by_cases atRetry : row.flight.retry_at ≤ at_
                case neg =>
                  simp only [atRetry, ↓reduceIte] at ho
                  cases Library.ok_inj ho
                  exact .retry_after sent retry atRetry
                by_cases fromUna : row.incarnation.send.una ≤ at_
                case neg =>
                  simp only [atRetry, fromUna, ↓reduceIte] at ho
                  cases Library.ok_inj ho
                  exact .before_una sent retry atRetry fromUna
                simp only [atRetry, fromUna, ↓reduceIte] at ho
                split at ho
                · rename_i inside
                  obtain ⟨next, nextOk, ho⟩ := Library.bind_ok_inv ho
                  obtain ⟨⟨start, stop⟩, holeOk, ho⟩ := Library.bind_ok_inv ho
                  simp only [uncurry_apply_pair] at ho
                  by_cases isHole : start < stop
                  · simp only [isHole, ↓reduceIte] at ho
                    cases Library.ok_inj ho
                    exact .hole sent retry atRetry fromUna inside nextOk holeOk isHole
                  · simp only [isHole, ↓reduceIte] at ho
                    cases Library.ok_inj ho
                    exact .sacked sent retry atRetry fromUna inside nextOk holeOk isHole
                · rename_i past
                  cases Library.ok_inj ho
                  exact .past_edge sent retry atRetry fromUna past
          obtain ⟨rfl, finOk⟩ := hfinEq
          simp only [uncurry_apply_pair] at run
          obtain ⟨hole, holeOk, run⟩ := Library.bind_ok_inv run
          cases hole with
          | none =>
            have answer : pathRetryFinOnly row fin = out := by
              unfold pathRetryFinOnly
              cases fin with
              | none => exact Library.ok_inj run
              | some at_ =>
                by_cases h1 : row.incarnation.send.una ≤ row.incarnation.congestion.recover
                · by_cases h2 : at_ = row.incarnation.send.una
                  · simp only [h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run ⊢
                    exact Library.ok_inj run
                  · have h3 : (at_ != row.incarnation.send.una) = true := bne_iff_ne.mpr h2
                    simp only [h1, h3, ↓reduceIte] at run ⊢
                    exact Library.ok_inj run
                · simp only [h1, ↓reduceIte] at run ⊢
                  exact Library.ok_inj run
            exact .no_hole atMax hold r1 fast allowedOk edgeOk edgeRun finOk holeOk answer
          | some region =>
            obtain ⟨start, stop⟩ := region
            simp only [uncurry_apply_pair] at run
            by_cases inRecovery : row.incarnation.send.una ≤ row.incarnation.congestion.recover
            case' pos =>
              by_cases startAtUna : start = row.incarnation.send.una
              case neg =>
                have different : (start != row.incarnation.send.una) = true :=
                  bne_iff_ne.mpr startAtUna
                simp only [inRecovery, different, ↓reduceIte] at run
                cases Library.ok_inj run
                exact .post_rto_skip atMax hold r1 fast allowedOk edgeOk edgeRun finOk holeOk
                  inRecovery startAtUna
              case' pos =>
                have order : row.incarnation.send.una ≤ row.incarnation.congestion.recover →
                    start = row.incarnation.send.una := fun _ => startAtUna
                have same : (start != row.incarnation.send.una) = false := by
                  rw [startAtUna, bne_self_eq_false]
                simp only [inRecovery, same, ↓reduceIte, Bool.false_eq_true] at run
            case' neg =>
              have order : row.incarnation.send.una ≤ row.incarnation.congestion.recover →
                  start = row.incarnation.send.una := fun h => (inRecovery h).elim
              simp only [inRecovery, ↓reduceIte] at run
            all_goals
              simp only [row_fin_rec_self row _ _ rfl recovery] at run
              obtain ⟨off, offOk, run⟩ := Library.bind_ok_inv run
              obtain ⟨held, heldOk, run⟩ := Library.bind_ok_inv run
              obtain ⟨span, subOk, run⟩ := Library.bind_ok_inv run
              obtain ⟨avail, availOk, run⟩ := Library.bind_ok_inv run
              obtain ⟨dmss, dataMssOk, run⟩ := Library.bind_ok_inv run
              obtain ⟨text, minOk, run⟩ := Library.bind_ok_inv run
              by_cases zero : text = 0#u64
              · subst text
                simp only [↓reduceIte] at run
                cases Library.ok_inj run
                exact .zero_text atMax hold r1 fast allowedOk edgeOk edgeRun finOk holeOk order
                  offOk heldOk subOk availOk dataMssOk minOk
              · simp only [zero, ↓reduceIte] at run
                obtain ⟨plan, planOk, run⟩ := Library.bind_ok_inv run
                cases hfinOpt : fin with
                | none =>
                  simp only [hfinOpt, core.option.Option.is_none, Option.isNone, ↓reduceIte] at run
                  cases Library.ok_inj run
                  have hp : pathRetryDataPlan none plan =
                      { plan with flags := plan.flags &&& ~~~arrive.FIN } := rfl
                  rw [← hp]
                  exact .planned atMax hold r1 fast allowedOk edgeOk edgeRun
                    (hfinOpt ▸ finOk) holeOk order offOk heldOk subOk availOk dataMssOk minOk
                    zero planOk
                | some at_ =>
                  simp only [hfinOpt, core.option.Option.is_none, Option.isNone,
                    Bool.false_eq_true, ↓reduceIte] at run
                  cases Library.ok_inj run
                  have hp : pathRetryDataPlan (some at_) plan = plan := rfl
                  rw [← hp]
                  exact .planned atMax hold r1 fast allowedOk edgeOk edgeRun
                    (hfinOpt ▸ finOk) holeOk order offOk heldOk subOk availOk dataMssOk minOk
                    zero planOk
  · have unequal : (row.incarnation.send.next != row.incarnation.send.max) = true :=
      bne_iff_ne.mpr atMax
    simp only [unequal, ↓reduceIte] at run
    cases Library.ok_inj run
    exact .rewound atMax

/-- Closes the FIN step of a `Conn::plan_path_retry` run,
`(match self.incarnation.send.fin with …) = ok (self.incarnation.send.fin, fin)`,
from `PathRetryFin eR eM self edge1 fin`. -/
local macro "path_retry_fin_block" found:ident : tactic => `(tactic| (
  cases $found:ident with
  | not_sent none_ => rw [none_]
  | queued queued_ => rw [queued_]
  | no_retry sent no_retry =>
    simp only [sent, flight_retries_fin_eq, bind_ok, no_retry, Bool.false_eq_true, ↓reduceIte]
  | retry_after sent retry after =>
    simp only [sent, flight_retries_fin_eq, flight_retry_at_eq, bind_ok, retry, after,
      ↓reduceIte]
  | before_una sent retry atRetry below =>
    simp only [sent, flight_retries_fin_eq, flight_retry_at_eq, bind_ok, retry, atRetry,
      below, ↓reduceIte]
  | past_edge sent retry atRetry fromUna past =>
    simp only [sent, flight_retries_fin_eq, flight_retry_at_eq, bind_ok, retry, atRetry,
      fromUna, past, ↓reduceIte]
  | sacked sent retry atRetry fromUna inside nextOk holeOk noHole =>
    simp only [sent, flight_retries_fin_eq, flight_retry_at_eq, bind_ok, retry, atRetry,
      fromUna, inside, nextOk, holeOk, uncurry_apply_pair, noHole, ↓reduceIte]
  | hole sent retry atRetry fromUna inside nextOk holeOk isHole =>
    simp only [sent, flight_retries_fin_eq, flight_retry_at_eq, bind_ok, retry, atRetry,
      fromUna, inside, nextOk, holeOk, uncurry_apply_pair, isHole, ↓reduceIte]))

private theorem plan_path_retry_of_run {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (out : Option output.Plan)
    (run : PlanPathRetryRun bR bM eR eM row out) :
    output.Conn.plan_path_retry bR bM eR eM row = ok out := by
  unfold output.Conn.plan_path_retry
  match run with
  | .rewound different =>
    simp only [bne_iff_ne.mpr different, ↓reduceIte]
  | .ecn_hold atMax hold =>
    simp only [atMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hold]
  | .r1_reached atMax hold r1 =>
    simp only [atMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hold, r1]
  | .fast_recovery atMax hold r1 fast =>
    simp only [atMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hold, r1, fast,
      bind_ok, uncurry_apply_pair]
  | .no_hole (fin := fin) atMax hold r1 _ allowedOk edgeOk edgeRun finOk holeOk answer =>
    rw [show (row.incarnation.send.next != row.incarnation.send.max) = false by
      rw [atMax, bne_self_eq_false]]
    simp only [Bool.false_eq_true, ↓reduceIte, hold, r1]
    cases edgeRun
    case' none_rec recovery =>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        allowedOk, lift, edgeOk]
    case' timeout_rec recovery capOk clampOk =>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        allowedOk, lift, edgeOk, capOk, clampOk]
    all_goals
      refine (congrArg (fun m => Std.bind m _)
        (?_ : _ = ok (row.incarnation.send.fin, fin))).trans ?_
      · path_retry_fin_block finOk
      simp only [bind_ok, uncurry_apply_pair, holeOk]
      subst answer
      cases fin with
      | none => rfl
      | some at_ =>
        unfold pathRetryFinOnly
        by_cases h1 : row.incarnation.send.una ≤ row.incarnation.congestion.recover
        · by_cases h2 : at_ = row.incarnation.send.una
          · simp only [h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          · have h3 : (at_ != row.incarnation.send.una) = true := bne_iff_ne.mpr h2
            simp only [h1, h3, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
  | .post_rto_skip (fin := fin) atMax hold r1 _ allowedOk edgeOk edgeRun finOk holeOk ordering
      different =>
    rw [show (row.incarnation.send.next != row.incarnation.send.max) = false by
      rw [atMax, bne_self_eq_false]]
    simp only [Bool.false_eq_true, ↓reduceIte, hold, r1]
    cases edgeRun
    case' none_rec recovery =>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        allowedOk, lift, edgeOk]
    case' timeout_rec recovery capOk clampOk =>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        allowedOk, lift, edgeOk, capOk, clampOk]
    all_goals
      refine (congrArg (fun m => Std.bind m _)
        (?_ : _ = ok (row.incarnation.send.fin, fin))).trans ?_
      · path_retry_fin_block finOk
      simp only [bind_ok, uncurry_apply_pair, holeOk]
      simp only [ordering, bne_iff_ne.mpr different, ↓reduceIte]
  | .zero_text (start := start) (fin := fin) atMax hold r1 _ allowedOk edgeOk edgeRun finOk
      holeOk order offOk heldOk spanOk availOk dmssOk minOk =>
    rw [show (row.incarnation.send.next != row.incarnation.send.max) = false by
      rw [atMax, bne_self_eq_false]]
    simp only [Bool.false_eq_true, ↓reduceIte, hold, r1]
    cases edgeRun
    case' none_rec recovery =>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        allowedOk, lift, edgeOk]
    case' timeout_rec recovery capOk clampOk =>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        allowedOk, lift, edgeOk, capOk, clampOk]
    all_goals
      refine (congrArg (fun m => Std.bind m _)
        (?_ : _ = ok (row.incarnation.send.fin, fin))).trans ?_
      · path_retry_fin_block finOk
      simp only [bind_ok, uncurry_apply_pair, holeOk]
      by_cases inRecovery : row.incarnation.send.una ≤ row.incarnation.congestion.recover
      · have same : (start != row.incarnation.send.una) = false := by
          rw [order inRecovery, bne_self_eq_false]
        simp only [inRecovery, same, Bool.false_eq_true, ↓reduceIte, bind_ok,
          row_fin_rec_self row _ _ rfl recovery, offOk, heldOk, spanOk, availOk, dmssOk, minOk]
      · simp only [inRecovery, ↓reduceIte, bind_ok,
          row_fin_rec_self row _ _ rfl recovery, offOk, heldOk, spanOk, availOk, dmssOk, minOk]
  | .planned (start := start) (fin := fin) (plan := plan) atMax hold r1 _ allowedOk edgeOk
      edgeRun finOk holeOk order offOk heldOk spanOk availOk dmssOk minOk textNe planOk =>
    rw [show (row.incarnation.send.next != row.incarnation.send.max) = false by
      rw [atMax, bne_self_eq_false]]
    simp only [Bool.false_eq_true, ↓reduceIte, hold, r1]
    cases edgeRun
    case' none_rec recovery =>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        allowedOk, lift, edgeOk]
    case' timeout_rec recovery capOk clampOk =>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        allowedOk, lift, edgeOk, capOk, clampOk]
    all_goals
      refine (congrArg (fun m => Std.bind m _)
        (?_ : _ = ok (row.incarnation.send.fin, fin))).trans ?_
      · path_retry_fin_block finOk
      simp only [bind_ok, uncurry_apply_pair, holeOk]
      by_cases inRecovery : row.incarnation.send.una ≤ row.incarnation.congestion.recover
      case' pos =>
        have same : (start != row.incarnation.send.una) = false := by
          rw [order inRecovery, bne_self_eq_false]
        simp only [inRecovery, same, Bool.false_eq_true, ↓reduceIte, bind_ok,
          row_fin_rec_self row _ _ rfl recovery, offOk, heldOk, spanOk, availOk, dmssOk, minOk,
          textNe, planOk]
      case' neg =>
        simp only [inRecovery, ↓reduceIte, bind_ok,
          row_fin_rec_self row _ _ rfl recovery, offOk, heldOk, spanOk, availOk, dmssOk, minOk,
          textNe, planOk]
      all_goals
        cases fin with
        | none =>
          simp [pathRetryDataPlan, core.option.Option.is_none, Option.isNone]
        | some at_ =>
          simp [pathRetryDataPlan, core.option.Option.is_none, Option.isNone]


/-- The effect lemma of `Conn::plan_path_retry`, the only proof that unfolds it. -/
theorem plan_path_retry_effect {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (out : Option output.Plan) :
    output.Conn.plan_path_retry bR bM eR eM row = ok out ↔
      PlanPathRetryRun bR bM eR eM row out :=
  ⟨plan_path_retry_to_run bR bM eR eM row out, plan_path_retry_of_run bR bM eR eM row out⟩

end TcpEffect
