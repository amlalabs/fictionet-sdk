module

public import FictionetLayerTcp.Groups.assemble_first_hole_loop
public import Library

@[expose] public section

/-! # `Conn::sack_recovery`, the one place proofs read it

`arrive.Conn.sack_recovery self` runs SACK fast-recovery scheduling on a
connection in `Fast` recovery with `Repair.Sack`:

1. Computes `edge` via `assemble.Runs.lost_edge`, `pipe` via
   `assemble.Runs.pipe`, `flight` via `congestion.flight`, and the updated
   congestion state `c` via `congestion.sack_window`.
2. Clears `send_cold.sack_resent := 0` and writes `congestion := c`:
   - `keep_first`: `resend` is already `Resend.First` -> keeps `Resend.First`.
   - `budget_exhausted`: `ep_seg_budget ≤ ep_seg_sent` -> clears `resend` to
     `Resend.No`.
   - `window_full`: `ssthresh < pipe + mss` -> clears `resend` to `Resend.No`.
   - `no_hole`: `first_hole` from `max64 una rxt` to `edge` yields an empty
     range (`hole_end ≤ hole_start`) -> clears `resend` to `Resend.No`.
   - `resend_lost`: otherwise sets `resend := Resend.Lost` and
     `send_cold.room := ssthresh - pipe`.

`sack_recovery_effect` states a run as `SackRecoveryRun`. This is the only file
that unfolds `arrive.Conn.sack_recovery`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.sack_recovery` produces. -/
inductive SackRecoveryRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Already scheduled to resend the first lost segment: keeps `Resend.First`. -/
  | keep_first {edge pipe flight : U64} {c : congestion.Congestion}
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss =
        ok edge)
      (pipe_ok : assemble.Runs.pipe eR eM self.sacked self.incarnation.send.una
        self.incarnation.send.max edge self.incarnation.send_cold.rxt = ok pipe)
      (flight_ok : congestion.flight self.incarnation.send.una self.incarnation.send.max =
        ok flight)
      (window_ok : congestion.sack_window self.incarnation.congestion flight pipe = ok c)
      (is_first : self.incarnation.resend = conn.Resend.First) :
      SackRecoveryRun self
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.First,
              congestion := c,
              send_cold := { self.incarnation.send_cold with sack_resent := 0#u64 } } }
  /-- Per-round segment budget exhausted: clears `resend` to `Resend.No`. -/
  | budget_exhausted {edge pipe flight : U64} {c : congestion.Congestion}
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss =
        ok edge)
      (pipe_ok : assemble.Runs.pipe eR eM self.sacked self.incarnation.send.una
        self.incarnation.send.max edge self.incarnation.send_cold.rxt = ok pipe)
      (flight_ok : congestion.flight self.incarnation.send.una self.incarnation.send.max =
        ok flight)
      (window_ok : congestion.sack_window self.incarnation.congestion flight pipe = ok c)
      (not_first : self.incarnation.resend ≠ conn.Resend.First)
      (budget_spent : self.incarnation.send_cold.ep_seg_budget ≤
        self.incarnation.send_cold.ep_seg_sent) :
      SackRecoveryRun self
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.No,
              congestion := c,
              send_cold := { self.incarnation.send_cold with sack_resent := 0#u64 } } }
  /-- Not enough congestion window below `ssthresh` for one MSS: clears `resend` to `Resend.No`. -/
  | window_full {edge pipe flight needed : U64} {c : congestion.Congestion}
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss =
        ok edge)
      (pipe_ok : assemble.Runs.pipe eR eM self.sacked self.incarnation.send.una
        self.incarnation.send.max edge self.incarnation.send_cold.rxt = ok pipe)
      (flight_ok : congestion.flight self.incarnation.send.una self.incarnation.send.max =
        ok flight)
      (window_ok : congestion.sack_window self.incarnation.congestion flight pipe = ok c)
      (not_first : self.incarnation.resend ≠ conn.Resend.First)
      (under_budget : self.incarnation.send_cold.ep_seg_sent <
        self.incarnation.send_cold.ep_seg_budget)
      (needed_ok : pipe + self.incarnation.congestion.mss = ok needed)
      (over_ssthresh : self.incarnation.congestion.ssthresh < needed) :
      SackRecoveryRun self
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.No,
              congestion := c,
              send_cold := { self.incarnation.send_cold with sack_resent := 0#u64 } } }
  /-- No lost hole left in `[max64 una rxt, edge)`: clears `resend` to `Resend.No`. -/
  | no_hole {edge pipe flight needed search_from hole_start hole_end : U64}
      {c : congestion.Congestion}
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss =
        ok edge)
      (pipe_ok : assemble.Runs.pipe eR eM self.sacked self.incarnation.send.una
        self.incarnation.send.max edge self.incarnation.send_cold.rxt = ok pipe)
      (flight_ok : congestion.flight self.incarnation.send.una self.incarnation.send.max =
        ok flight)
      (window_ok : congestion.sack_window self.incarnation.congestion flight pipe = ok c)
      (not_first : self.incarnation.resend ≠ conn.Resend.First)
      (under_budget : self.incarnation.send_cold.ep_seg_sent <
        self.incarnation.send_cold.ep_seg_budget)
      (needed_ok : pipe + self.incarnation.congestion.mss = ok needed)
      (within_ssthresh : needed ≤ self.incarnation.congestion.ssthresh)
      (from_ok : seq.max64 self.incarnation.send.una self.incarnation.send_cold.rxt =
        ok search_from)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked search_from edge =
        ok (hole_start, hole_end))
      (empty_hole : hole_end ≤ hole_start) :
      SackRecoveryRun self
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.No,
              congestion := c,
              send_cold := { self.incarnation.send_cold with sack_resent := 0#u64 } } }
  /-- A lost hole exists and budget/window allow sending: schedules `Resend.Lost` with `room`. -/
  | resend_lost {edge pipe flight needed search_from hole_start hole_end room : U64}
      {c : congestion.Congestion}
      (edge_ok : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss =
        ok edge)
      (pipe_ok : assemble.Runs.pipe eR eM self.sacked self.incarnation.send.una
        self.incarnation.send.max edge self.incarnation.send_cold.rxt = ok pipe)
      (flight_ok : congestion.flight self.incarnation.send.una self.incarnation.send.max =
        ok flight)
      (window_ok : congestion.sack_window self.incarnation.congestion flight pipe = ok c)
      (not_first : self.incarnation.resend ≠ conn.Resend.First)
      (under_budget : self.incarnation.send_cold.ep_seg_sent <
        self.incarnation.send_cold.ep_seg_budget)
      (needed_ok : pipe + self.incarnation.congestion.mss = ok needed)
      (within_ssthresh : needed ≤ self.incarnation.congestion.ssthresh)
      (from_ok : seq.max64 self.incarnation.send.una self.incarnation.send_cold.rxt =
        ok search_from)
      (hole_ok : assemble.Runs.first_hole eR eM self.sacked search_from edge =
        ok (hole_start, hole_end))
      (has_hole : hole_start < hole_end)
      (room_ok : self.incarnation.congestion.ssthresh - pipe = ok room) :
      SackRecoveryRun self
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.Lost,
              congestion := c,
              send_cold :=
                { self.incarnation.send_cold with
                  room := room,
                  sack_resent := 0#u64 } } }

/-- Every run of `arrive.Conn.sack_recovery` produces the same connection. -/
theorem SackRecoveryRun.det {self out1 out2 : conn.Conn B E}
    (h1 : SackRecoveryRun eR eM self out1)
    (h2 : SackRecoveryRun eR eM self out2) : out1 = out2 := by
  match h1 with
  | .keep_first (edge_ok := he1) (pipe_ok := hp1) (flight_ok := hf1) (window_ok := hw1)
      (is_first := hfirst1) =>
    match h2 with
    | .keep_first (edge_ok := he2) (pipe_ok := hp2) (flight_ok := hf2) (window_ok := hw2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hf1.symm.trans hf2)
      cases Library.ok_inj (hw1.symm.trans hw2)
      rfl
    | .budget_exhausted (not_first := hnf2) .. => exact absurd hfirst1 hnf2
    | .window_full (not_first := hnf2) .. => exact absurd hfirst1 hnf2
    | .no_hole (not_first := hnf2) .. => exact absurd hfirst1 hnf2
    | .resend_lost (not_first := hnf2) .. => exact absurd hfirst1 hnf2
  | .budget_exhausted (edge_ok := he1) (pipe_ok := hp1) (flight_ok := hf1) (window_ok := hw1)
      (not_first := hnf1) (budget_spent := hbs1) =>
    match h2 with
    | .keep_first (is_first := hfirst2) .. => exact absurd hfirst2 hnf1
    | .budget_exhausted (edge_ok := he2) (pipe_ok := hp2) (flight_ok := hf2)
        (window_ok := hw2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hf1.symm.trans hf2)
      cases Library.ok_inj (hw1.symm.trans hw2)
      rfl
    | .window_full (under_budget := hub2) .. => exact absurd hbs1 (Nat.not_le_of_gt hub2)
    | .no_hole (under_budget := hub2) .. => exact absurd hbs1 (Nat.not_le_of_gt hub2)
    | .resend_lost (under_budget := hub2) .. => exact absurd hbs1 (Nat.not_le_of_gt hub2)
  | .window_full (edge_ok := he1) (pipe_ok := hp1) (flight_ok := hf1) (window_ok := hw1)
      (not_first := hnf1) (under_budget := hub1) (needed_ok := hn1) (over_ssthresh := hos1) =>
    match h2 with
    | .keep_first (is_first := hfirst2) .. => exact absurd hfirst2 hnf1
    | .budget_exhausted (budget_spent := hbs2) .. => exact absurd hbs2 (Nat.not_le_of_gt hub1)
    | .window_full (edge_ok := he2) (pipe_ok := hp2) (flight_ok := hf2) (window_ok := hw2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hf1.symm.trans hf2)
      cases Library.ok_inj (hw1.symm.trans hw2)
      rfl
    | .no_hole (edge_ok := he2) (pipe_ok := hp2) (needed_ok := hn2)
        (within_ssthresh := hws2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hn1.symm.trans hn2)
      exact absurd hos1 (Nat.not_lt_of_le hws2)
    | .resend_lost (edge_ok := he2) (pipe_ok := hp2) (needed_ok := hn2)
        (within_ssthresh := hws2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hn1.symm.trans hn2)
      exact absurd hos1 (Nat.not_lt_of_le hws2)
  | .no_hole (edge_ok := he1) (pipe_ok := hp1) (flight_ok := hf1) (window_ok := hw1)
      (not_first := hnf1) (under_budget := hub1) (needed_ok := hn1) (within_ssthresh := hws1)
      (from_ok := hfr1) (hole_ok := hh1) (empty_hole := hem1) =>
    match h2 with
    | .keep_first (is_first := hfirst2) .. => exact absurd hfirst2 hnf1
    | .budget_exhausted (budget_spent := hbs2) .. => exact absurd hbs2 (Nat.not_le_of_gt hub1)
    | .window_full (edge_ok := he2) (pipe_ok := hp2) (needed_ok := hn2)
        (over_ssthresh := hos2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hn1.symm.trans hn2)
      exact absurd hos2 (Nat.not_lt_of_le hws1)
    | .no_hole (edge_ok := he2) (pipe_ok := hp2) (flight_ok := hf2) (window_ok := hw2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hf1.symm.trans hf2)
      cases Library.ok_inj (hw1.symm.trans hw2)
      rfl
    | .resend_lost (edge_ok := he2) (from_ok := hfr2) (hole_ok := hh2) (has_hole := hhas2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hfr1.symm.trans hfr2)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hh1.symm.trans hh2)
      exact absurd hhas2 (Nat.not_lt_of_le hem1)
  | .resend_lost (edge_ok := he1) (pipe_ok := hp1) (flight_ok := hf1) (window_ok := hw1)
      (not_first := hnf1) (under_budget := hub1) (needed_ok := hn1) (within_ssthresh := hws1)
      (from_ok := hfr1) (hole_ok := hh1) (has_hole := hhas1) (room_ok := hr1) =>
    match h2 with
    | .keep_first (is_first := hfirst2) .. => exact absurd hfirst2 hnf1
    | .budget_exhausted (budget_spent := hbs2) .. => exact absurd hbs2 (Nat.not_le_of_gt hub1)
    | .window_full (edge_ok := he2) (pipe_ok := hp2) (needed_ok := hn2)
        (over_ssthresh := hos2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hn1.symm.trans hn2)
      exact absurd hos2 (Nat.not_lt_of_le hws1)
    | .no_hole (edge_ok := he2) (from_ok := hfr2) (hole_ok := hh2) (empty_hole := hem2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hfr1.symm.trans hfr2)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hh1.symm.trans hh2)
      exact absurd hhas1 (Nat.not_lt_of_le hem2)
    | .resend_lost (edge_ok := he2) (pipe_ok := hp2) (flight_ok := hf2) (window_ok := hw2)
        (room_ok := hr2) .. =>
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (hp1.symm.trans hp2)
      cases Library.ok_inj (hf1.symm.trans hf2)
      cases Library.ok_inj (hw1.symm.trans hw2)
      cases Library.ok_inj (hr1.symm.trans hr2)
      rfl

private def isResendFirst : conn.Resend → Bool
  | .First => true
  | _ => false

private theorem isResendFirst_iff (r : conn.Resend) :
    isResendFirst r = true ↔ r = conn.Resend.First := by
  cases r <;> simp [isResendFirst]

private theorem isResendFirst_false_of_ne {r : conn.Resend} (h : r ≠ conn.Resend.First) :
    isResendFirst r = false := by
  cases r with
  | No | Lost => rfl
  | First => exact absurd rfl h

private def sackRecoveryBody (self : conn.Conn B E) : Result (conn.Conn B E) := do
  let edge ← assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss
  let pipe ← assemble.Runs.pipe eR eM self.sacked self.incarnation.send.una
    self.incarnation.send.max edge self.incarnation.send_cold.rxt
  let flight ← congestion.flight self.incarnation.send.una self.incarnation.send.max
  let c ← congestion.sack_window self.incarnation.congestion flight pipe
  if isResendFirst self.incarnation.resend then
    ok
      { self with
        incarnation :=
          { self.incarnation with
            resend := conn.Resend.First,
            congestion := c,
            send_cold := { self.incarnation.send_cold with sack_resent := 0#u64 } } }
  else
    if self.incarnation.send_cold.ep_seg_sent >=
        self.incarnation.send_cold.ep_seg_budget then
      ok
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.No,
              congestion := c,
              send_cold := { self.incarnation.send_cold with sack_resent := 0#u64 } } }
    else
      let needed ← pipe + self.incarnation.congestion.mss
      if self.incarnation.congestion.ssthresh < needed then
        ok
          { self with
            incarnation :=
              { self.incarnation with
                resend := conn.Resend.No,
                congestion := c,
                send_cold := { self.incarnation.send_cold with sack_resent := 0#u64 } } }
      else
        let search_from ← seq.max64 self.incarnation.send.una self.incarnation.send_cold.rxt
        let (hole_start, hole_end) ← assemble.Runs.first_hole eR eM self.sacked search_from edge
        if hole_start >= hole_end then
          ok
            { self with
              incarnation :=
                { self.incarnation with
                  resend := conn.Resend.No,
                  congestion := c,
                  send_cold := { self.incarnation.send_cold with sack_resent := 0#u64 } } }
        else
          let room ← self.incarnation.congestion.ssthresh - pipe
          ok
            { self with
              incarnation :=
                { self.incarnation with
                  resend := conn.Resend.Lost,
                  congestion := c,
                  send_cold :=
                    { self.incarnation.send_cold with
                      room := room,
                      sack_resent := 0#u64 } } }

private theorem sack_recovery_body (self : conn.Conn B E) :
    arrive.Conn.sack_recovery iR iM eR eM self = sackRecoveryBody eR eM self := by
  unfold arrive.Conn.sack_recovery sackRecoveryBody
  simp only
  refine congrArg (fun k => Std.bind (assemble.Runs.lost_edge eR eM self.sacked
    self.incarnation.congestion.mss) k) (funext fun edge => ?_)
  refine congrArg (fun k => Std.bind (assemble.Runs.pipe eR eM self.sacked
    self.incarnation.send.una self.incarnation.send.max edge
    self.incarnation.send_cold.rxt) k) (funext fun pipe => ?_)
  refine congrArg (fun k => Std.bind (congestion.flight self.incarnation.send.una
    self.incarnation.send.max) k) (funext fun flight => ?_)
  refine congrArg (fun k => Std.bind (congestion.sack_window self.incarnation.congestion
    flight pipe) k) (funext fun c => ?_)
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = ok (self.incarnation.resend, isResendFirst self.incarnation.resend))).trans ?_
  · cases self.incarnation.resend <;> rfl
  simp only [bind_ok, uncurry_apply_pair]
  cases self.incarnation.resend <;>
    simp only [isResendFirst, Bool.false_eq_true, ↓reduceIte]

theorem sack_recovery_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM self = ok out) :
    SackRecoveryRun eR eM self out := by
  rw [sack_recovery_body] at h
  unfold sackRecoveryBody at h
  obtain ⟨edge, hedge, h⟩ := Library.bind_ok_inv h
  obtain ⟨pipe, hpipe, h⟩ := Library.bind_ok_inv h
  obtain ⟨flight, hflight, h⟩ := Library.bind_ok_inv h
  obtain ⟨c, hc, h⟩ := Library.bind_ok_inv h
  cases hfirst : isResendFirst self.incarnation.resend
  · simp only [hfirst, Bool.false_eq_true, ↓reduceIte] at h
    have hnot : self.incarnation.resend ≠ conn.Resend.First := by
      intro heq
      have ht : isResendFirst self.incarnation.resend = true := (isResendFirst_iff _).mpr heq
      rw [hfirst] at ht
      cases ht
    by_cases hbudget : self.incarnation.send_cold.ep_seg_sent >=
        self.incarnation.send_cold.ep_seg_budget
    · simp only [hbudget, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .budget_exhausted hedge hpipe hflight hc hnot hbudget
    · simp only [hbudget, ↓reduceIte] at h
      have hunder : self.incarnation.send_cold.ep_seg_sent <
          self.incarnation.send_cold.ep_seg_budget :=
        Nat.lt_of_not_le hbudget
      obtain ⟨needed, hneeded, h⟩ := Library.bind_ok_inv h
      by_cases hover : self.incarnation.congestion.ssthresh < needed
      · simp only [hover, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .window_full hedge hpipe hflight hc hnot hunder hneeded hover
      · simp only [hover, ↓reduceIte] at h
        have hwithin : needed ≤ self.incarnation.congestion.ssthresh :=
          Nat.le_of_not_lt hover
        obtain ⟨search_from, hfrom, h⟩ := Library.bind_ok_inv h
        obtain ⟨hole_start, hole_end, hhole, h⟩ := Library.bind_pair_ok_inv h
        by_cases hempty : hole_start >= hole_end
        · simp only [hempty, ↓reduceIte] at h
          cases Library.ok_inj h
          exact .no_hole hedge hpipe hflight hc hnot hunder hneeded hwithin hfrom hhole hempty
        · simp only [hempty, ↓reduceIte] at h
          have hhas : hole_start < hole_end := Nat.lt_of_not_le hempty
          obtain ⟨room, hroom, h⟩ := Library.bind_ok_inv h
          cases Library.ok_inj h
          exact .resend_lost hedge hpipe hflight hc hnot hunder hneeded hwithin hfrom hhole
            hhas hroom
  · simp only [hfirst, ↓reduceIte] at h
    have heq : self.incarnation.resend = conn.Resend.First := (isResendFirst_iff _).mp hfirst
    cases Library.ok_inj h
    exact .keep_first hedge hpipe hflight hc heq

theorem sack_recovery_of_run {self out : conn.Conn B E}
    (run : SackRecoveryRun eR eM self out) :
    arrive.Conn.sack_recovery iR iM eR eM self = ok out := by
  rw [sack_recovery_body]
  unfold sackRecoveryBody
  match run with
  | .keep_first (edge_ok := edge_ok) (pipe_ok := pipe_ok) (flight_ok := flight_ok)
      (window_ok := window_ok) (is_first := is_first) =>
    have hf : isResendFirst self.incarnation.resend = true := (isResendFirst_iff _).mpr is_first
    simp only [edge_ok, bind_ok, pipe_ok, flight_ok, window_ok, hf, ↓reduceIte]
  | .budget_exhausted (edge_ok := edge_ok) (pipe_ok := pipe_ok) (flight_ok := flight_ok)
      (window_ok := window_ok) (not_first := not_first) (budget_spent := budget_spent) =>
    have hf : isResendFirst self.incarnation.resend = false := isResendFirst_false_of_ne not_first
    have hge : self.incarnation.send_cold.ep_seg_sent >=
        self.incarnation.send_cold.ep_seg_budget := budget_spent
    simp only [edge_ok, bind_ok, pipe_ok, flight_ok, window_ok, hf, Bool.false_eq_true,
      ↓reduceIte, hge]
  | .window_full (edge_ok := edge_ok) (pipe_ok := pipe_ok) (flight_ok := flight_ok)
      (window_ok := window_ok) (not_first := not_first) (under_budget := under_budget)
      (needed_ok := needed_ok) (over_ssthresh := over_ssthresh) =>
    have hf : isResendFirst self.incarnation.resend = false := isResendFirst_false_of_ne not_first
    have hnot_budget : ¬ self.incarnation.send_cold.ep_seg_sent >=
        self.incarnation.send_cold.ep_seg_budget := Nat.not_le_of_gt under_budget
    simp only [edge_ok, bind_ok, pipe_ok, flight_ok, window_ok, hf, Bool.false_eq_true,
      ↓reduceIte, hnot_budget, needed_ok, over_ssthresh]
  | .no_hole (needed := needed) (hole_start := hole_start) (hole_end := hole_end)
      (edge_ok := edge_ok) (pipe_ok := pipe_ok) (flight_ok := flight_ok) (window_ok := window_ok)
      (not_first := not_first) (under_budget := under_budget) (needed_ok := needed_ok)
      (within_ssthresh := within_ssthresh) (from_ok := from_ok) (hole_ok := hole_ok)
      (empty_hole := empty_hole) =>
    have hf : isResendFirst self.incarnation.resend = false := isResendFirst_false_of_ne not_first
    have hnot_budget : ¬ self.incarnation.send_cold.ep_seg_sent >=
        self.incarnation.send_cold.ep_seg_budget := Nat.not_le_of_gt under_budget
    have hnot_over : ¬ self.incarnation.congestion.ssthresh < needed :=
      Nat.not_lt_of_le within_ssthresh
    have hge_hole : hole_start >= hole_end := empty_hole
    simp only [edge_ok, bind_ok, pipe_ok, flight_ok, window_ok, hf, Bool.false_eq_true,
      ↓reduceIte, hnot_budget, needed_ok, hnot_over, from_ok, hole_ok, uncurry_apply_pair,
      hge_hole]
  | .resend_lost (needed := needed) (hole_start := hole_start) (hole_end := hole_end)
      (edge_ok := edge_ok) (pipe_ok := pipe_ok) (flight_ok := flight_ok) (window_ok := window_ok)
      (not_first := not_first) (under_budget := under_budget) (needed_ok := needed_ok)
      (within_ssthresh := within_ssthresh) (from_ok := from_ok) (hole_ok := hole_ok)
      (has_hole := has_hole) (room_ok := room_ok) =>
    have hf : isResendFirst self.incarnation.resend = false := isResendFirst_false_of_ne not_first
    have hnot_budget : ¬ self.incarnation.send_cold.ep_seg_sent >=
        self.incarnation.send_cold.ep_seg_budget := Nat.not_le_of_gt under_budget
    have hnot_over : ¬ self.incarnation.congestion.ssthresh < needed :=
      Nat.not_lt_of_le within_ssthresh
    have hnot_hole : ¬ hole_start >= hole_end := Nat.not_le_of_gt has_hole
    simp only [edge_ok, bind_ok, pipe_ok, flight_ok, window_ok, hf, Bool.false_eq_true,
      ↓reduceIte, hnot_budget, needed_ok, hnot_over, from_ok, hole_ok, uncurry_apply_pair,
      hnot_hole, room_ok]

/-- `arrive.Conn.sack_recovery` succeeds with `out` iff `SackRecoveryRun` holds. -/
theorem sack_recovery_effect (self out : conn.Conn B E) :
    arrive.Conn.sack_recovery iR iM eR eM self = ok out ↔
      SackRecoveryRun eR eM self out :=
  ⟨sack_recovery_to_run iR iM eR eM, sack_recovery_of_run iR iM eR eM⟩

end TcpEffect
