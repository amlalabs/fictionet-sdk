import FictionetLayerTcp.Groups.output_next_path_retry_hole_loop
import TcpLayer.Effect.Flight.RetriesFin
import TcpLayer.Effect.Flight.RetryAt
import Library

/-! # `Conn::plan_path_retry`, the one place proofs read it

Plans the next unsacked portion of an oversized outstanding packet when
`SND.NXT = SND.MAX` and ECN timer hold is off.

`plan_path_retry_effect` states a run as `PlanPathRetryRun`. This is the only
file that unfolds `output.Conn.plan_path_retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A pending FIN is eligible when it is inside the available send interval
and its sequence position is absent from the SACK scoreboard. -/
abbrev pathRetryFinCandidate {B E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (edge : U64) : Result (Option U64) :=
  match row.incarnation.send.fin with
  | .None => ok none
  | .Queued => ok none
  | .Sent at_ =>
    if row.flight.retry_fin then
      if row.flight.retry_at ≤ at_ then
        if row.incarnation.send.una ≤ at_ then
          if at_ < edge then do
            let edgeFin ← at_ + 1#u64
            let (start, stop) ← assemble.Runs.first_hole eR eM row.sacked at_ edgeFin
            if start < stop then ok (some at_) else ok none
          else ok none
        else ok none
      else ok none
    else ok none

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

private def pathRetryDataCore {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (fin : Option U64) (start stop : U64) : Result (Option output.Plan) := do
  let off ← seq.sub0 start row.incarnation.send.una
  let held ← seq.sub0 (UScalar.cast .U64 row.send_buffer.len) off
  let span ← stop - start
  let avail ← seq.min64 span held
  let dataMss ← output.Conn.data_mss bR bM eR eM row
  let text ← seq.min64 avail dataMss
  if text = 0#u64 then ok none
  else
    let plan ← output.Conn.plan_again bR bM eR eM row start text
    ok (some (pathRetryDataPlan fin plan))

private def pathRetryWithEdge {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (edge : U64) : Result (Option output.Plan) := do
  let fin ← pathRetryFinCandidate eR eM row edge
  let hole ← output.next_path_retry_hole eR eM row.flight row.sacked
    row.incarnation.send.una edge row.incarnation.agreed.send_mss
  match hole with
  | none => ok (pathRetryFinOnly row fin)
  | some (start, stop) =>
    if row.incarnation.send.una ≤ row.incarnation.congestion.recover then
      if start != row.incarnation.send.una then ok none
      else pathRetryDataCore bR bM eR eM row fin start stop
    else pathRetryDataCore bR bM eR eM row fin start stop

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
      (fin_ok : pathRetryFinCandidate eR eM self edge1 = ok fin)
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
      (fin_ok : pathRetryFinCandidate eR eM self edge1 = ok fin)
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
      (fin_ok : pathRetryFinCandidate eR eM self edge1 = ok fin)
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
      (fin_ok : pathRetryFinCandidate eR eM self edge1 = ok fin)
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

private abbrev pathRetryAllowed {B E : Type _} (row : conn.Conn B E) : Result U64 :=
  seq.min64 row.incarnation.send.window row.incarnation.congestion.cwnd

private abbrev pathRetryEdge {B E : Type _} (row : conn.Conn B E) (allowed : U64) : Result U64 :=
  seq.min64 (core.num.U64.saturating_add row.incarnation.send.una allowed) row.incarnation.send.max

local instance : DecidableEq congestion.Recovery := by
  intro left right
  cases left <;> cases right <;> first
  | exact isTrue rfl
  | exact isFalse (by intro impossible; cases impossible)

private abbrev pathRetryClamp {B E : Type _} (row : conn.Conn B E) (edge : U64) : Result U64 :=
  if row.incarnation.congestion.recovery = .Timeout then do
    let cap ← seq.max64 row.incarnation.send.una row.incarnation.send_cold.timer_resent_end
    seq.min64 edge cap
  else ok edge

private def pathRetryExpr {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) : Result (Option output.Plan) :=
  if row.incarnation.send.next != row.incarnation.send.max then ok none
  else if row.incarnation.ecn.timer_hold then ok none
  else if row.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS then ok none
  else if row.incarnation.congestion.recovery = .Fast then ok none
  else do
    let allowed ← pathRetryAllowed row
    let edge ← pathRetryEdge row allowed
    let edge1 ← pathRetryClamp row edge
    pathRetryWithEdge bR bM eR eM row edge1

private theorem plan_path_retry_read_eq {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    output.Conn.plan_path_retry bR bM eR eM row = pathRetryExpr bR bM eR eM row := by
  unfold output.Conn.plan_path_retry pathRetryExpr
  by_cases next : row.incarnation.send.next = row.incarnation.send.max
  · simp only [next, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases hold : row.incarnation.ecn.timer_hold
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases r1 : row.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS
      · simp only [r1, ↓reduceIte]
      · simp only [r1, ↓reduceIte, pathRetryAllowed, pathRetryEdge, pathRetryClamp,
          pathRetryWithEdge, pathRetryDataCore, pathRetryDataPlan]
        cases recovery : row.incarnation.congestion.recovery
        case Fast => simp
        case' None =>
          simp only [reduceCtorEq, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, uncurry_apply_pair]
          congr 1
          funext allowed
          congr 1
          funext edge
        case' Timeout =>
          simp only [reduceCtorEq, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, uncurry_apply_pair,
            Std.bind_assoc]
          congr 1
          funext allowed
          congr 1
          funext edge
          congr 1
          funext cap
          congr 1
          funext edge1
        all_goals
          cases fin : row.incarnation.send.fin
          all_goals
            have same : { row with
                incarnation.send.next := row.incarnation.send.next,
                incarnation.send.fin := row.incarnation.send.fin,
                incarnation.congestion.recovery := row.incarnation.congestion.recovery,
                incarnation.send_cold := row.incarnation.send_cold } = row := rfl
            rw [next, fin, recovery] at same
            simp only [pathRetryFinCandidate, fin, flight_retries_fin_eq, flight_retry_at_eq,
              bind_ok, Std.bind_assoc, uncurry_apply_pair, pathRetryFinOnly,
              core.option.Option.is_none, Option.isNone, ↓reduceIte]
          all_goals
            try (congr 1; funext selectedFin; guard_hyp selectedFin : Option U64)
          all_goals
            congr 1
            funext hole
            try cases selectedFin
            all_goals
              cases hole with
              | none =>
                first
                | rfl
                | simp
                  split <;> first | rfl | (split <;> rfl)
              | some range =>
                obtain ⟨start, stop⟩ := range
                simp [same]
    · simp only [↓reduceIte]
  · have unequal : (row.incarnation.send.next != row.incarnation.send.max) = true :=
      bne_iff_ne.mpr next
    simp only [unequal, ↓reduceIte]

/-- The path retry planner reads neither the clock nor the Cubic state. -/
theorem plan_path_retry_context_eq {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) (cc : conn.Cc) :
    output.Conn.plan_path_retry bR bM eR eM { row with now := now, incarnation.cc := cc } =
      output.Conn.plan_path_retry bR bM eR eM row := by
  rw [plan_path_retry_read_eq, plan_path_retry_read_eq]
  rfl

/-- The path retry planner does not read the path MSS. -/
theorem plan_path_retry_path_mss {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (p : U64) :
    output.Conn.plan_path_retry bR bM eR eM { row with incarnation.send_cold.path_mss := p } =
      output.Conn.plan_path_retry bR bM eR eM row := by
  rw [plan_path_retry_read_eq, plan_path_retry_read_eq]
  rfl

/-- The effect lemma of `Conn::plan_path_retry`, the only proof that unfolds it. -/
theorem plan_path_retry_effect {B E : Type _}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (out : Option output.Plan) :
    output.Conn.plan_path_retry bR bM eR eM row = ok out ↔
      PlanPathRetryRun bR bM eR eM row out := by
  rw [plan_path_retry_read_eq]
  constructor
  · intro run
    unfold pathRetryExpr at run
    by_cases atMax : row.incarnation.send.next = row.incarnation.send.max
    · simp only [atMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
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
          by_cases fast : row.incarnation.congestion.recovery = .Fast
          · simp only [fast, ↓reduceIte] at run
            cases Library.ok_inj run
            exact .fast_recovery atMax hold r1 fast
          · simp only [fast, ↓reduceIte] at run
            obtain ⟨allowed, allowedOk, run⟩ := Library.bind_ok_inv run
            obtain ⟨edge, edgeOk, run⟩ := Library.bind_ok_inv run
            obtain ⟨edge1, clamp, run⟩ := Library.bind_ok_inv run
            have edgeRun : PlanPathRetryEdge row edge edge1 := by
              unfold pathRetryClamp at clamp
              cases recovery : row.incarnation.congestion.recovery with
              | Fast => exact (fast recovery).elim
              | None =>
                simp only [recovery, reduceCtorEq, ↓reduceIte] at clamp
                cases Library.ok_inj clamp
                exact .none_rec recovery
              | Timeout =>
                simp only [recovery, ↓reduceIte] at clamp
                obtain ⟨cap, capOk, edge1Ok⟩ := Library.bind_ok_inv clamp
                exact .timeout_rec recovery capOk edge1Ok
            unfold pathRetryWithEdge at run
            obtain ⟨fin, finOk, run⟩ := Library.bind_ok_inv run
            obtain ⟨hole, holeOk, run⟩ := Library.bind_ok_inv run
            cases hole with
            | none =>
              exact .no_hole atMax hold r1 fast allowedOk edgeOk edgeRun finOk holeOk
                (Library.ok_inj run)
            | some region =>
              obtain ⟨start, stop⟩ := region
              have data (order : row.incarnation.send.una ≤ row.incarnation.congestion.recover →
                    start = row.incarnation.send.una)
                  (result : pathRetryDataCore bR bM eR eM row fin start stop = ok out) :
                  PlanPathRetryRun bR bM eR eM row out := by
                unfold pathRetryDataCore at result
                obtain ⟨off, offOk, result⟩ := Library.bind_ok_inv result
                obtain ⟨held, heldOk, result⟩ := Library.bind_ok_inv result
                obtain ⟨span, subOk, result⟩ := Library.bind_ok_inv result
                obtain ⟨avail, availOk, result⟩ := Library.bind_ok_inv result
                obtain ⟨dmss, dataMssOk, result⟩ := Library.bind_ok_inv result
                obtain ⟨text, minOk, result⟩ := Library.bind_ok_inv result
                by_cases zero : text = 0#u64
                · subst text
                  simp only [↓reduceIte] at result
                  cases Library.ok_inj result
                  exact .zero_text atMax hold r1 fast allowedOk edgeOk edgeRun finOk holeOk order
                    offOk heldOk subOk availOk dataMssOk minOk
                · simp only [zero, ↓reduceIte] at result
                  obtain ⟨plan, planOk, result⟩ := Library.bind_ok_inv result
                  cases Library.ok_inj result
                  exact .planned atMax hold r1 fast allowedOk edgeOk edgeRun finOk holeOk order
                    offOk heldOk subOk availOk dataMssOk minOk zero planOk
              by_cases inRecovery : row.incarnation.send.una ≤ row.incarnation.congestion.recover
              · by_cases startAtUna : start = row.incarnation.send.una
                · exact data (fun _ => startAtUna)
                    (by simpa only [inRecovery, startAtUna, ↓reduceIte, bne_self_eq_false,
                      Bool.false_eq_true] using run)
                · have different : (start != row.incarnation.send.una) = true :=
                    bne_iff_ne.mpr startAtUna
                  simp only [inRecovery, different, ↓reduceIte] at run
                  cases Library.ok_inj run
                  exact .post_rto_skip atMax hold r1 fast allowedOk edgeOk edgeRun finOk holeOk
                    inRecovery startAtUna
              · exact data (fun condition => (inRecovery condition).elim)
                  (by simpa only [inRecovery, ↓reduceIte] using run)
    · have unequal : (row.incarnation.send.next != row.incarnation.send.max) = true :=
        bne_iff_ne.mpr atMax
      simp only [unequal, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .rewound atMax
  · intro run
    have fromEdge {allowed edge edge1 : U64}
        (atMax : row.incarnation.send.next = row.incarnation.send.max)
        (hold : row.incarnation.ecn.timer_hold = false)
        (r1 : ¬ row.incarnation.retrans.retransmissions ≥ conn.R1_RETRANSMISSIONS)
        (fast : row.incarnation.congestion.recovery ≠ .Fast)
        (allowedOk : pathRetryAllowed row = ok allowed)
        (edgeOk : pathRetryEdge row allowed = ok edge)
        (edgeRun : PlanPathRetryEdge row edge edge1)
        (selected : pathRetryWithEdge bR bM eR eM row edge1 = ok out) :
        pathRetryExpr bR bM eR eM row = ok out := by
      have clamp : pathRetryClamp row edge = ok edge1 := by
        match edgeRun with
        | .none_rec recovery => simp only [pathRetryClamp, recovery, reduceCtorEq, ↓reduceIte]
        | .timeout_rec recovery capOk clampOk =>
          simp only [pathRetryClamp, recovery, ↓reduceIte, capOk, bind_ok, clampOk]
      simp only [pathRetryExpr, atMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        hold, r1, fast, allowedOk, edgeOk, clamp, bind_ok, selected]
    match run with
    | .rewound different =>
      simp only [pathRetryExpr, bne_iff_ne.mpr different, ↓reduceIte]
    | .ecn_hold atMax hold =>
      simp only [pathRetryExpr, atMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hold]
    | .r1_reached atMax hold r1 =>
      simp only [pathRetryExpr, atMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hold, r1]
    | .fast_recovery atMax hold r1 fast =>
      simp only [pathRetryExpr, atMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hold, r1, fast]
    | .no_hole atMax hold r1 fast allowed edge clamp fin hole answer =>
      apply fromEdge atMax hold r1 fast allowed edge clamp
      simp only [pathRetryWithEdge, fin, hole, bind_ok, answer]
    | .post_rto_skip atMax hold r1 fast allowed edge clamp fin hole ordering different =>
      apply fromEdge atMax hold r1 fast allowed edge clamp
      simp only [pathRetryWithEdge, fin, hole, bind_ok, ↓reduceIte, ordering,
        bne_iff_ne.mpr different]
    | .zero_text (start := start) atMax hold r1 fast allowed edge clamp fin hole order
        off held span avail dmss min =>
      apply fromEdge atMax hold r1 fast allowed edge clamp
      by_cases inRecovery : row.incarnation.send.una ≤ row.incarnation.congestion.recover
      · have same : (start != row.incarnation.send.una) = false := by rw [order inRecovery, bne_self_eq_false]
        simp only [pathRetryWithEdge, fin, hole, bind_ok, ↓reduceIte, inRecovery, same,
          Bool.false_eq_true, pathRetryDataCore, off, held, span, avail, dmss, min]
      · simp only [pathRetryWithEdge, fin, hole, bind_ok, ↓reduceIte, inRecovery,
          pathRetryDataCore, off, held, span, avail, dmss, min]
    | .planned (start := start) atMax hold r1 fast allowed edge clamp fin hole order
        off held span avail dmss min text plan =>
      apply fromEdge atMax hold r1 fast allowed edge clamp
      by_cases inRecovery : row.incarnation.send.una ≤ row.incarnation.congestion.recover
      · have same : (start != row.incarnation.send.una) = false := by rw [order inRecovery, bne_self_eq_false]
        simp only [pathRetryWithEdge, fin, hole, bind_ok, ↓reduceIte, inRecovery, same,
          Bool.false_eq_true, pathRetryDataCore, off, held, span, avail, dmss,
          min, text, plan]
      · simp only [pathRetryWithEdge, fin, hole, bind_ok, ↓reduceIte, inRecovery,
          pathRetryDataCore, off, held, span, avail, dmss, min, text, plan]

end TcpEffect
