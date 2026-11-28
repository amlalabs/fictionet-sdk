import TcpLayerTopDataArriveDueClose
import TcpLayerTopCloseArriveClosingTick
import TcpLayerTopDataPhaseSelect
import TcpLayerTopTimersTickCalmIdle
import TcpLayerTopTimersTickCloseRow

/-! # Phase 2: a data arrival whose due tick keeps the open row

An arrival on an open data row (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2,
CLOSE-WAIT) whose wake is reached at the arrival clock: `Tcp.take_general`
ticks the row first (`Tcp.tick_row_for_take`, `output.rs` `Conn::tick`).
This file covers the tick that keeps the row in its state.

* `tick_settles_open`: that tick leaves the row `Settled` at the clock, as
  `TcpLayerTopCloseArriveClosingTick.tick_settles` does for CLOSING and
  LAST-ACK, and with the keep-alive deadline not reached (`KaQuiet`): a
  reached keep-alive deadline makes the probe owed (`keep_alive_due`), so
  `arm_idle` moves the deadline to `FAR` (RFC 9293 §3.8.4).
* `tick_settled_open`, `tick_fixed_open`: a settled open row at its clock is a
  fixed point of `Conn::tick`, so the tick of a second take at the same clock
  changes nothing (`TickRun row now row`).
* `take_general_retake`: the take on the ticked host at the same clock does
  what the rest of the original take does, up to `TcpObsEq` (both write the
  row back through `row_mut`).
* `data_due_keep`: the agreed `dataDue` obligation (`ArriveObl`) for a due
  open row whose tick keeps the state, from `data_due_tick` and the quiet
  open-row producers on the ticked host: `dataQuietEst` / `dataQuietOther`
  (their exact types) when the ticked row is not due, and `dataStillDue`
  when its persist timer is still reached (data unsent at SND.NXT = SND.UNA,
  RFC 9293 §3.8.6.1: the zero-window probe is sent by the flush after the
  arrival).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveClosingTick

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveDueKeep

theorem open_ne {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .SynReceived ∧ st ≠ .Listen ∧ st ≠ .SynSent := by
  cases st <;> simp [IsOpenDataState] at h ⊢

theorem open_four {st : conn.State} (h : IsOpenDataState st) : HasFourTuple st := by
  cases st <;> simp [IsOpenDataState, HasFourTuple] at h ⊢

theorem open_cases {st : conn.State} (h : IsOpenDataState st) :
    st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨ st = .CloseWait := by
  cases st <;> simp [IsOpenDataState] at h ⊢

/-! ## The tick of an open row -/

section tick

open TcpLayerTopTimersTickRow

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- The keep-alive deadline is not reached at `now`. -/
abbrev KaQuiet (r : conn.Conn B E) (now : U64) : Prop :=
  ¬ (r.keep_alive_at.val ≤ now.val ∧ r.keep_alive_at.val < seq.FAR.val)

private theorem ite_pos' {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_neg' {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem ite_cases {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (P : α → Prop)
    (h : P (if c then a else b)) : P a ∨ P b := by
  by_cases hc : c
  · exact Or.inl (ite_pos' (a := a) (b := b) hc ▸ h)
  · exact Or.inr (ite_neg' (a := a) (b := b) hc ▸ h)

private theorem not_reached_of_far {x now : U64} (h : x = seq.FAR) :
    ¬ (x.val ≤ now.val ∧ x.val < seq.FAR.val) := by
  rw [h]; exact fun hh => Nat.lt_irrefl _ hh.2

private theorem not_reached_backoff {d now : U64} {rto : Nat} (hlo : 1000 ≤ rto)
    (hd : d.val = min (now.val + rto) seq.FAR.val) :
    ¬ (d.val ≤ now.val ∧ d.val < seq.FAR.val) := by
  rintro ⟨h1, h2⟩
  have hf := u64_val_le_far now
  omega

private theorem userTimeoutDeadline_mono {r r' : conn.Conn B E}
    (h1 : r'.user_timeout_ms = r.user_timeout_ms) (h2 : r'.state = r.state)
    (h3 : r'.send.una = r.send.una) (h4 : r'.send.iss = r.send.iss)
    (h5 : r'.probe_answered = r.probe_answered) (h6 : r'.send.window = r.send.window)
    (h7 : r'.send.max = r.send.max) (h8 : r'.outstanding_since = r.outstanding_since)
    (h9 : r'.keep_alive_ms = r.keep_alive_ms) (h10 : r'.probes_unanswered = r.probes_unanswered)
    (h11 : r'.last_heard = r.last_heard) (h12 : r'.keep_alive_from = r.keep_alive_from)
    (h13 : r.rtt.rto.val ≤ r'.rtt.rto.val) :
    userTimeoutDeadline r ≤ userTimeoutDeadline r' := by
  unfold userTimeoutDeadline
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  dsimp only
  split_ifs <;> omega

/-- The keep-alive deadline only moves later when the RTO grows and the
fields it reads otherwise stay. -/
private theorem keepAliveDeadline_mono {r r' : conn.Conn B E}
    (h1 : r'.keep_alive_ms = r.keep_alive_ms) (h2 : r'.state = r.state)
    (h3 : r'.keep_alive_owed = r.keep_alive_owed) (h4 : r'.send.max = r.send.max)
    (h5 : r'.send.una = r.send.una) (h6 : r'.keep_alive_from = r.keep_alive_from)
    (h7 : r'.probes_unanswered = r.probes_unanswered) (h8 : r.rtt.rto.val ≤ r'.rtt.rto.val) :
    keepAliveDeadline r ≤ keepAliveDeadline r' := by
  unfold keepAliveDeadline
  rw [h1, h2, h3, h4, h5, h6, h7]
  dsimp only
  split_ifs <;> omega

/-- An owed keep-alive has its deadline at `FAR`. -/
theorem keepAliveDeadline_owed (row : conn.Conn B E) :
    keepAliveDeadline ({ row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } :
      conn.Conn B E) = seq.FAR.val := by
  unfold keepAliveDeadline
  simp

/-- A keep-alive deadline before `FAR` is only armed in ESTABLISHED,
CLOSE-WAIT and FIN-WAIT-2 with nothing in flight. -/
theorem keepAlive_eligible (r : conn.Conn B E) (h : keepAliveDeadline r < seq.FAR.val) :
    (r.state = .Established ∨ r.state = .CloseWait ∨ r.state = .FinWait2) ∧
    r.send.max = r.send.una := by
  unfold keepAliveDeadline at h
  refine ⟨?_, ?_⟩
  · cases hs : r.state <;> simp [hs] at h ⊢
  · by_contra hne
    simp [hne] at h

private theorem arm_idle_ut (r r2 : conn.Conn B E)
    (h : alive.Conn.arm_idle bR bM eR eM r = ok r2)
    (hiss : HasFourTuple r.incarnation.state → r.incarnation.send.iss.val ≤ r.incarnation.send.una.val) :
    r2.user_timeout_at.val = userTimeoutDeadline r := by
  obtain ⟨ka, ut, it, wt, h', -, hut, -⟩ := arm_idle_spec bR bM eR eM r hiss
  rw [h] at h'
  rw [TcpLayerArrive.ok_inj h']
  exact hut

private theorem arm_idle_ka (r r2 : conn.Conn B E)
    (h : alive.Conn.arm_idle bR bM eR eM r = ok r2)
    (hiss : HasFourTuple r.incarnation.state → r.incarnation.send.iss.val ≤ r.incarnation.send.una.val) :
    r2.keep_alive_at.val = keepAliveDeadline r := by
  obtain ⟨ka, ut, it, wt, h', hka, -⟩ := arm_idle_spec bR bM eR eM r hiss
  rw [h] at h'
  rw [TcpLayerArrive.ok_inj h']
  exact hka

/-- **`idle_due` on a row whose keep-alive deadline is reached owes the
probe.** In ESTABLISHED, CLOSE-WAIT or FIN-WAIT-2 with nothing in flight and
the user timeout not due, `alive.Conn.idle_due` sets `keep_alive_owed` and
re-arms the idle deadlines (`alive.rs` `keep_alive_due`, `arm_idle`). -/
theorem idle_due_ka_owed (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
      (row.incarnation.idle = conn.Idle.Off →
        row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR) ∧
      (row.incarnation.idle = conn.Idle.On →
        row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
        row.incarnation.user_timeout_at.val = userTimeoutDeadline row))
    (hka_r : row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val)
    (hut_any : ¬ ((row.incarnation.user_timeout_at.val ≤ now.val ∧
        row.incarnation.user_timeout_at.val < seq.FAR.val) ∨ idleUtAtFar row now))
    (hst : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait ∨
      row.incarnation.state = .FinWait2)
    (hmax : row.incarnation.send.max = row.incarnation.send.una) :
    ∃ ka ut idle_t wake_t : U64,
      alive.Conn.idle_due bR bM eR eM row now = ok (false,
        { ({ row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } : conn.Conn B E) with
          incarnation.timers := { row.incarnation.timers with idle := idle_t, wake := wake_t },
          incarnation.keep_alive_at := ka,
          incarnation.user_timeout_at := ut }) ∧
      ka.val = keepAliveDeadline
        ({ row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } : conn.Conn B E) ∧
      ut.val = userTimeoutDeadline
        ({ row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } : conn.Conn B E) ∧
      idle_t.val = min ka.val ut.val ∧
      wake_t.val = min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val
          (min row.incarnation.timers.persist.val idle_t.val))) := by
  have hidle_r : row.incarnation.timers.idle.val ≤ now.val ∧
      row.incarnation.timers.idle.val < seq.FAR.val := by
    have h1 := hidle_exact.1
    constructor <;> omega
  unfold alive.Conn.idle_due
  set pa : Bool := match row.incarnation.probe_answered with | .No => false | .Yes => true
  set inact : Bool := match row.incarnation.state with | .Closed | .Listen | .TimeWait => true | _ => false
  have hbind_ok : ∀ {α β : Type _} (m : Result α) (v : α) (f : α → Result β),
      m = ok v → (do let x ← m; f x) = f v := fun _ _ _ hm => by rw [hm, bind_ok]
  rw [hbind_ok _ pa _ (by cases h : row.incarnation.probe_answered <;> simp [pa, h])]
  rw [hbind_ok _ (row.incarnation.state, inact) _ (by cases h : row.incarnation.state <;> simp [inact, h])]
  simp only [uncurry_apply_pair]
  obtain ⟨el, hel, helv⟩ := seq_sub0_spec now row.incarnation.outstanding_since
  rw [hel, bind_ok, seq_reached_eq, bind_ok, seq_reached_eq, bind_ok]
  have hrow_st : { row with incarnation.state := row.incarnation.state } = row := rfl
  have hb_iff : pa = true ↔ row.incarnation.probe_answered = conn.Answered.Yes := by
    cases h : row.incarnation.probe_answered <;> simp [pa, h]
  have hb1_iff : ¬ (inact = true) ↔ HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ conn.State.TimeWait := by
    cases h : row.incarnation.state <;> simp [inact, h, HasFourTuple]
  have hutFar_iff :
      ((((((decide (now = seq.FAR) && decide (row.settings.user_timeout_ms < seq.FAR)) &&
          decide (¬ inact = true)) &&
          decide (¬ (((decide (row.incarnation.send.window = 0#u64) && pa) &&
            decide (row.incarnation.send.una > row.incarnation.send.iss)) = true))) &&
          decide (row.incarnation.send.max > row.incarnation.send.una)) &&
          decide (el ≥ row.settings.user_timeout_ms)) = true) ↔ idleUtAtFar row now := by
    clear hut_any hst hmax hka_r hidle_r hidle_exact hiss
    simp only [Bool.and_eq_true, decide_eq_true_eq, idleUtAtFar, UScalar.lt_equiv, uscalar_gt_iff,
      uscalar_ge_iff, helv, hb_iff, hb1_iff]
    tauto
  simp only [decide_eq_true hidle_r, ↓reduceIte]
  have hcond_f : ¬ ((decide (row.incarnation.user_timeout_at.val ≤ now.val ∧ row.incarnation.user_timeout_at.val < seq.FAR.val) ||
      ((((((decide (now = seq.FAR) && decide (row.settings.user_timeout_ms < seq.FAR)) &&
        decide (¬ inact = true)) &&
        decide (¬ (((decide (row.incarnation.send.window = 0#u64) && pa) &&
          decide (row.incarnation.send.una > row.incarnation.send.iss)) = true))) &&
        decide (row.incarnation.send.max > row.incarnation.send.una)) &&
        decide (el ≥ row.settings.user_timeout_ms)))) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, hutFar_iff]; exact hut_any
  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
  rw [seq_reached_eq, bind_ok]
  simp only [decide_eq_true hka_r, ↓reduceIte, hrow_st, keep_alive_due_spec, bind_ok]
  split_ifs with hc
  · obtain ⟨ka, ut, idle_t, wake_t, harm, hka1, hut1, hidle1, hwake1⟩ :=
      arm_idle_spec bR bM eR eM
        ({ row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } : conn.Conn B E) hiss
    rw [harm, bind_ok]
    exact ⟨ka, ut, idle_t, wake_t, rfl, hka1, hut1, hidle1, hwake1⟩
  · exfalso
    apply hc
    rcases hst with h | h | h <;> simp [h, hmax]

#print axioms idle_due_ka_owed

/-- **What `idle_due` leaves when it keeps the row.** Either the row as it
was, with its keep-alive deadline not reached, or (a reached keep-alive
deadline) the row with the probe owed and its idle deadlines re-armed: the
tick premises carry over, `owes`, the clock and the state stay, the
keep-alive deadline is `FAR`, the user timeout is still not reached. -/
theorem idle_kept_cases (R X : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple R.state → R.send.iss.val ≤ R.send.una.val)
    (hidle_exact :
      R.timers.idle.val = min R.keep_alive_at.val R.user_timeout_at.val ∧
      (R.idle = conn.Idle.Off → R.keep_alive_at = seq.FAR ∧ R.user_timeout_at = seq.FAR) ∧
      (R.idle = conn.Idle.On →
        R.keep_alive_at.val = keepAliveDeadline R ∧ R.user_timeout_at.val = userTimeoutDeadline R))
    (hwake : R.timers.wake.val = min R.timers.retransmit.val
      (min R.timers.ack.val (min R.timers.time_wait.val
        (min R.timers.persist.val R.timers.idle.val))))
    (hidle : alive.Conn.idle_due bR bM eR eM R now = ok (false, X)) :
    (X = R ∧ KaQuiet R now) ∨
    ((TickPremises R → TickPremises X) ∧ X.owes = R.owes ∧ X.now = R.now ∧
      X.incarnation.state = R.incarnation.state ∧ KaQuiet X now ∧
      ¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar X now) := by
  obtain ⟨hkept, hut0, hfar0⟩ :=
    TcpLayerTopTimersTickCalmIdle.idle_due_kept bR bM eR eM R X now hiss hidle_exact hidle
  by_cases hka : R.keep_alive_at.val ≤ now.val ∧ R.keep_alive_at.val < seq.FAR.val
  · right
    have hon : R.idle = conn.Idle.On := by
      cases ho : R.idle with
      | On => rfl
      | Off =>
        have hf := (hidle_exact.2.1 ho).1
        rw [hf] at hka
        exact absurd hka.2 (Nat.lt_irrefl _)
    have hlt : keepAliveDeadline R < seq.FAR.val := by
      rw [← (hidle_exact.2.2 hon).1]; exact hka.2
    obtain ⟨hst, hmax⟩ := keepAlive_eligible R hlt
    obtain ⟨ka, ut, it, wt, hrun, hka1, hut1, hit1, -⟩ :=
      idle_due_ka_owed bR bM eR eM R now hiss hidle_exact hka (fun h => h.elim hut0 hfar0) hst hmax
    obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hidle.symm.trans hrun))
    have hkaF : ka.val = seq.FAR.val := hka1.trans (keepAliveDeadline_owed R)
    have hutR : ut.val = R.user_timeout_at.val := hut1.trans (hidle_exact.2.2 hon).2.symm
    refine ⟨?_, rfl, rfl, rfl, ?_, ?_, hfar0⟩
    · rintro ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, -⟩
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, hit1,
        fun h => absurd (hon.symm.trans h) (by intro h'; cases h'), fun _ => ⟨hka1, hut1⟩⟩
    · intro h
      change ka.val ≤ now.val ∧ ka.val < seq.FAR.val at h
      omega
    · intro h
      change ut.val ≤ now.val ∧ ut.val < seq.FAR.val at h
      apply hut0
      constructor <;> omega
  · left
    rcases hkept with rfl | ⟨hon, r1, ka, ut, it, wt, hr1, rfl, hkaV, hutV, hitV, hwtV⟩
    · exact ⟨rfl, hka⟩
    · have hr1' : r1 = R := by
        rcases hr1 with h | ⟨hle, hlt, -⟩
        · exact h
        · exact absurd ⟨hle, hlt⟩ hka
      subst r1
      have eka : ka = R.incarnation.keep_alive_at :=
        UScalar.eq_of_val_eq (hkaV.trans (hidle_exact.2.2 hon).1.symm)
      have eut : ut = R.incarnation.user_timeout_at :=
        UScalar.eq_of_val_eq (hutV.trans (hidle_exact.2.2 hon).2.symm)
      subst eka eut
      have eit : it = R.incarnation.timers.idle :=
        UScalar.eq_of_val_eq (hitV.trans hidle_exact.1.symm)
      subst eit
      have ewt : wt = R.incarnation.timers.wake := UScalar.eq_of_val_eq (hwtV.trans hwake.symm)
      subst ewt
      exact ⟨rfl, hka⟩

#print axioms idle_kept_cases

/-- The backoff of a timeout with nothing in flight
(`TcpLayerTopTimersTickRto.WaitingBackoff`) on a row `marked` that agrees with
`X` on the fields read here. -/
private theorem waiting_settles_open (marked X row2 : conn.Conn B E) (now : U64)
    (hwait : TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM marked row2 now)
    (e1 : marked.owes = X.owes) (e2 : marked.now = X.now)
    (e3 : marked.user_timeout_at = X.user_timeout_at) (e4 : marked.idle = X.idle)
    (e5 : marked.state = X.state) (e6 : marked.send = X.send) (e7 : marked.settings = X.settings)
    (e8 : marked.probe_answered = X.probe_answered)
    (e9 : marked.outstanding_since = X.outstanding_since)
    (e10 : marked.probes_unanswered = X.probes_unanswered)
    (e11 : marked.last_heard = X.last_heard) (e12 : marked.keep_alive_from = X.keep_alive_from)
    (e13 : marked.rtt.rto = X.rtt.rto)
    (e14 : marked.keep_alive_at = X.keep_alive_at) (e15 : marked.keep_alive_owed = X.keep_alive_owed)
    (p1 : HasFourTuple X.state → X.send.iss.val ≤ X.send.una.val)
    (p9 : X.rtt.rto.val ≤ 60000)
    (p10 : X.idle = conn.Idle.On → X.user_timeout_at.val = userTimeoutDeadline X)
    (p10ka : X.idle = conn.Idle.On → X.keep_alive_at.val = keepAliveDeadline X) :
    row2.owes = X.owes ∧ row2.now = X.now ∧
    ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
    (¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) →
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val)) ∧
    (idleUtAtFar row2 now → idleUtAtFar X now) ∧
    (KaQuiet X now → KaQuiet row2 now) := by
  obtain ⟨rtt, deadline, -, hrto, hlo, -, -, hdl, hidle⟩ := hwait
  have hfar : idleUtAtFar (backed marked deadline rtt) now → idleUtAtFar X now := by
    intro h
    unfold idleUtAtFar at h ⊢
    change now = seq.FAR ∧ marked.settings.user_timeout_ms.val < seq.FAR.val ∧
      HasFourTuple marked.incarnation.state ∧ marked.incarnation.state ≠ conn.State.TimeWait ∧
      ¬ (marked.incarnation.send.window = 0#u64 ∧ marked.incarnation.probe_answered = conn.Answered.Yes ∧
        marked.incarnation.send.iss.val < marked.incarnation.send.una.val) ∧
      marked.incarnation.send.una.val < marked.incarnation.send.max.val ∧
      marked.settings.user_timeout_ms.val ≤ now.val - marked.incarnation.outstanding_since.val at h
    have e5' : marked.incarnation.state = X.incarnation.state := e5
    have e6' : marked.incarnation.send = X.incarnation.send := e6
    have e8' : marked.incarnation.probe_answered = X.incarnation.probe_answered := e8
    have e9' : marked.incarnation.outstanding_since = X.incarnation.outstanding_since := e9
    rw [e5', e6', e7, e8', e9'] at h
    exact h
  rcases hidle with ⟨-, rfl⟩ | ⟨hon, ka, ut, idl, wk, harm, hrow⟩
  · refine ⟨e1, e2, not_reached_backoff hlo hdl, ?_, hfar, ?_⟩
    · intro h; rw [← e3] at h; exact h
    · intro h hh
      apply h
      have e14' : marked.incarnation.keep_alive_at = X.incarnation.keep_alive_at := e14
      change marked.incarnation.keep_alive_at.val ≤ now.val ∧
        marked.incarnation.keep_alive_at.val < seq.FAR.val at hh
      rw [e14'] at hh
      exact hh
  · have hiss : HasFourTuple (backed marked deadline rtt).incarnation.state →
        (backed marked deadline rtt).incarnation.send.iss.val ≤
        (backed marked deadline rtt).incarnation.send.una.val := by
      intro h
      have e5' : marked.incarnation.state = X.incarnation.state := e5
      have e6' : marked.incarnation.send = X.incarnation.send := e6
      change HasFourTuple marked.incarnation.state at h
      change marked.incarnation.send.iss.val ≤ marked.incarnation.send.una.val
      rw [e5'] at h; rw [e6']; exact p1 h
    have hutv := arm_idle_ut bR bM eR eM _ _ harm hiss
    have hkav := arm_idle_ka bR bM eR eM _ _ harm hiss
    have hrtoX : X.rtt.rto.val ≤ rtt.rto.val := by
      rw [hrto, show marked.rtt.rto.val = X.rtt.rto.val from congrArg (·.val) e13]
      omega
    have hmono : userTimeoutDeadline X ≤ userTimeoutDeadline
        (backed marked deadline rtt) := by
      apply userTimeoutDeadline_mono
      · exact congrArg (·.user_timeout_ms) e7
      · exact e5
      · exact congrArg (·.una) e6
      · exact congrArg (·.iss) e6
      · exact e8
      · exact congrArg (·.window) e6
      · exact congrArg (·.max) e6
      · exact e9
      · exact congrArg (·.keep_alive_ms) e7
      · exact e10
      · exact e11
      · exact e12
      · exact hrtoX
    have hkmono : keepAliveDeadline X ≤ keepAliveDeadline (backed marked deadline rtt) := by
      apply keepAliveDeadline_mono
      · exact congrArg (·.keep_alive_ms) e7
      · exact e5
      · exact e15
      · exact congrArg (·.max) e6
      · exact congrArg (·.una) e6
      · exact e12
      · exact e10
      · exact hrtoX
    have hXon : X.idle = conn.Idle.On := e4 ▸ hon
    subst hrow
    refine ⟨e1, e2, not_reached_backoff hlo hdl, ?_, hfar, ?_⟩
    · intro hX hh
      apply hX
      have hXv := p10 hXon
      have hutv' : ut.val = userTimeoutDeadline
          (backed marked deadline rtt) := hutv
      change ut.val ≤ now.val ∧ ut.val < seq.FAR.val at hh
      omega
    · intro hX hh
      apply hX
      have hXka := p10ka hXon
      have hkav' : ka.val = keepAliveDeadline (backed marked deadline rtt) := hkav
      change ka.val ≤ now.val ∧ ka.val < seq.FAR.val at hh
      constructor <;> omega

/-- **A retransmission timeout that keeps an open row's state** keeps `owes`
and the clock, does not bring the user timeout or the keep-alive deadline
due, and leaves the retransmission timer past `now`. -/
theorem rto_settles_open (X row2 : conn.Conn B E) (now : U64) (prem : TickPremises X)
    (hns : X.incarnation.state ≠ conn.State.SynReceived)
    (hcl : X.incarnation.state ≠ conn.State.Closed)
    (hrun : output.Conn.retransmit_timeout bR bM eR eM X now = ok row2)
    (kept : row2.state = X.state) :
    row2.owes = X.owes ∧ row2.now = X.now ∧
    ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
    (¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) →
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val)) ∧
    (idleUtAtFar row2 now → idleUtAtFar X now) ∧
    (KaQuiet X now → KaQuiet row2 now) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  have spec := TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM X now p2 p3 p4 p5 p6
    p7 p8 p9
  dsimp only at spec
  obtain ⟨row', hrun', hhit, hmiss⟩ := spec
  rw [hrun] at hrun'
  obtain rfl := TcpLayerArrive.ok_inj hrun'
  rcases Or.imp hhit hmiss (Classical.em _) with hit | miss
  · exfalso
    obtain ⟨-, -, hclose⟩ := hit
    obtain ⟨rs, -, hrow⟩ := hclose (fun h => hns h.1)
    have k : row2.incarnation.state = X.incarnation.state := kept
    rw [hrow] at k
    exact hcl k.symm
  · have p10' : X.idle = conn.Idle.On → X.user_timeout_at.val = userTimeoutDeadline X :=
      fun h => (p10.2.2 h).2
    have p10ka : X.idle = conn.Idle.On → X.keep_alive_at.val = keepAliveDeadline X :=
      fun h => (p10.2.2 h).1
    rcases miss with ⟨-, hwait⟩ | ⟨-, c', cb', rtt', mask, cwr, red, pls, ple, next', persist',
        retrans', -, -, -, hlo, -, -, -, hret, -, -, -, -, hrow, -⟩
    · rcases ite_cases (fun m => TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM m row2 now) hwait
        with hw | hw <;>
        exact waiting_settles_open bR bM eR eM _ X row2 now hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl p1 p9 p10' p10ka
    · rcases ite_cases (fun R : conn.Conn B E => row2 = ({ R with
            incarnation.cold_mask := mask,
            incarnation.resend := conn.Resend.No,
            incarnation.timers := { R.timers with persist := persist', retransmit := retrans' },
            incarnation.send := { R.send with next := next' },
            incarnation.congestion := c',
            incarnation.rtt := rtt',
            incarnation.karn := { R.karn with active := false },
            incarnation.ecn := { R.ecn with cwr_owed := cwr, reduced_until := red, timer_hold := false },
            incarnation.send_cold := { R.send_cold with
              prev_loss_start := pls, prev_loss_end := ple,
              sack_resent := 0#u64, ep_seg_budget := 0#u64,
              ep_seg_sent := 0#u64 },
            sacked := { R.sacked with len := 0#usize, dropped := 0#u64 },
            incarnation.cc := { R.cc with cubic := cb' } } : conn.Conn B E)) hrow with hr | hr <;>
        (clear hrow; subst row2
         exact ⟨rfl, rfl, not_reached_backoff hlo hret, fun h => h, fun h => h, fun h => h⟩)

#print axioms rto_settles_open

/-- **The rest of the tick after `idle_due` kept the row.** From the row `X`
`idle_due` left (settled up to the timers that follow), the retransmission,
delayed-ACK and persist branches of `Conn::tick` leave a settled row. -/
theorem settles_after_idle (X row1 : conn.Conn B E) (now : U64) (premX : TickPremises X)
    (hns : X.incarnation.state ≠ conn.State.SynReceived)
    (hcl : X.incarnation.state ≠ conn.State.Closed)
    (owesX : X.owes = true) (nowX : X.now = now)
    (hut0 : ¬ (X.incarnation.user_timeout_at.val ≤ now.val ∧
      X.incarnation.user_timeout_at.val < seq.FAR.val))
    (hfar0 : ¬ idleUtAtFar X now) (kaX : KaQuiet X now)
    (row2 : conn.Conn B E)
    (hrow2 : if X.incarnation.timers.retransmit.val ≤ now.val ∧
        X.incarnation.timers.retransmit.val < seq.FAR.val then
        if (decide (X.send.max = X.send.una) && X.incarnation.ecn.timer_hold) = true then
          TcpLayerTopTimersTickRto.tickEcnRelease bR bM eR eM X now = ok row2
        else output.Conn.retransmit_timeout bR bM eR eM X now = ok row2
      else row2 = X)
    (ack_owed' : Bool) (ack_t' persist_t' wake_t' : U64)
    (hack : if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val
      then ack_owed' = true ∧ ack_t' = seq.FAR
      else ack_owed' = row2.incarnation.ack_owed ∧ ack_t' = row2.incarnation.timers.ack)
    (hper : if (row2.incarnation.timers.persist.val ≤ now.val ∧
          row2.incarnation.timers.persist.val < seq.FAR.val) ∧
        (row2.send_buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
         row2.send.next ≠ row2.send.una ∨
         row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
      then persist_t' = seq.FAR
      else persist_t' = row2.incarnation.timers.persist)
    (hwt : wake_t'.val = min row2.incarnation.timers.retransmit.val
      (min ack_t'.val (min row2.incarnation.timers.time_wait.val
        (min persist_t'.val row2.incarnation.timers.idle.val))))
    (hrow1 : row1 = { row2 with
      incarnation.ack_owed := ack_owed',
      incarnation.timers := { row2.incarnation.timers with
        ack := ack_t', persist := persist_t', wake := wake_t' } })
    (kept : row1.state = X.state) :
    row1.now = now ∧ Settled row1 now ∧ KaQuiet row1 now := by
  have kept2 : row2.incarnation.state = X.incarnation.state := by
    have k : row1.incarnation.state = X.incarnation.state := kept
    rw [hrow1] at k; exact k
  have h2 : row2.owes = true ∧ row2.now = now ∧
      ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row2 now ∧ KaQuiet row2 now := by
    split at hrow2
    · split at hrow2
      · cases hfh : X.incarnation.retrans.first_handoff with
        | None =>
          have h3 := (TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff bR bM eR eM X now hfh).symm.trans
            hrow2
          obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
            ({ X with
              incarnation.timers.retransmit := seq.FAR,
              incarnation.ecn.timer_hold := false } : conn.Conn B E)
          obtain rfl := TcpLayerArrive.ok_inj (hm.symm.trans h3)
          exact ⟨owesX, nowX, not_reached_of_far rfl, hut0, hfar0, kaX⟩
        | Deferred =>
          obtain ⟨mask, deadline, -, hrun⟩ :=
            TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM X now hfh
          have h3 := hrun.symm.trans hrow2
          split at h3
          · obtain ⟨o, n, r, u, f, k⟩ := rto_settles_open bR bM eR eM
              ({ X with
                incarnation.ecn.timer_hold := false,
                incarnation.timers.retransmit := deadline,
                incarnation.cold_mask := mask } : conn.Conn B E) row2 now premX hns hcl h3 kept2
            exact ⟨o.trans owesX, n.trans nowX, r, u hut0, fun h => hfar0 (f h), k kaX⟩
          · obtain rfl := TcpLayerArrive.ok_inj h3
            rename_i hnr
            exact ⟨owesX, nowX, hnr, hut0, hfar0, kaX⟩
      · obtain ⟨o, n, r, u, f, k⟩ := rto_settles_open bR bM eR eM X row2 now premX hns hcl
          hrow2 kept2
        exact ⟨o.trans owesX, n.trans nowX, r, u hut0, fun h => hfar0 (f h), k kaX⟩
    · subst hrow2
      rename_i hnr
      exact ⟨owesX, nowX, hnr, hut0, hfar0, kaX⟩
  obtain ⟨o2, n2, r2, u2, f2, k2⟩ := h2
  subst hrow1
  refine ⟨n2, ⟨o2, u2, f2, r2, ?_, ?_, hwt⟩, k2⟩
  · split at hack
    · obtain ⟨-, rfl⟩ := hack
      exact not_reached_of_far rfl
    · obtain ⟨-, rfl⟩ := hack
      rename_i hnr
      exact hnr
  · split at hper
    · subst hper
      intro h
      exact absurd h (not_reached_of_far rfl)
    · subst hper
      rename_i hnr
      intro hr hcond
      exact hnr ⟨hr, hcond⟩

#print axioms settles_after_idle

/-- **The due tick of an open row that keeps its state leaves it settled at
`now`, with its keep-alive deadline not reached.** -/
theorem tick_settles_open (row row1 : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (state : IsOpenDataState row.state) (hle : row.now.val ≤ now.val)
    (hwake : row.timers.wake.val = min row.timers.retransmit.val
      (min row.timers.ack.val (min row.timers.time_wait.val
        (min row.timers.persist.val row.timers.idle.val))))
    (due : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (htick : output.Conn.tick bR bM eR eM row now = ok row1)
    (kept : row1.state = row.state) :
    row1.now = now ∧ Settled row1 now ∧ KaQuiet row1 now := by
  have premX := prem
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now p1 p2 p3 p4 p5 p6 p7
    p8 p9 p10
  dsimp only at spec
  have hn' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
  rw [hn'] at spec
  obtain ⟨row', htick', -, -, hdue⟩ := spec
  obtain rfl := TcpLayerArrive.ok_inj (htick.symm.trans htick')
  obtain ⟨hcl, htw, hsr, -, -⟩ := open_ne state
  have hnotw : ¬ (row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧
        row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
    rintro ⟨h, -⟩
    exact htw h
  obtain ⟨closed, rowI, hidle, hc, hnc⟩ := hdue ⟨due, hnotw⟩
  obtain ⟨closed', rowI', hidle', hct, hcf⟩ := idle_due_spec bR bM eR eM (owed row now) now p1 p10
  obtain ⟨e1, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hidle'.symm.trans hidle))
  subst closed' rowI'
  cases closed with
  | true =>
    exfalso
    obtain ⟨rs, -, hrow⟩ := (hct rfl).2
    have k : row1.incarnation.state = row.incarnation.state := kept
    rw [hc rfl, hrow] at k
    exact hcl k.symm
  | false =>
    obtain ⟨⟨hut0, hfar0⟩, -⟩ := hcf rfl
    obtain ⟨row2, hrow2, a', at', pt', wt', hack, hper, hwt, hrow1⟩ := hnc rfl
    rcases idle_kept_cases bR bM eR eM (owed row now) rowI now p1 p10 hwake hidle with
      ⟨rfl, kaq⟩ | ⟨hprem, howes, hnowI, hstI, kaq, hutI, hfarI⟩
    · exact settles_after_idle bR bM eR eM (owed row now) row1 now premX hsr hcl rfl rfl hut0 hfar0
        kaq row2 hrow2 a' at' pt' wt' hack hper hwt hrow1 kept
    · exact settles_after_idle bR bM eR eM rowI row1 now (hprem premX)
        (fun h => hsr (hstI.symm.trans h)) (fun h => hcl (hstI.symm.trans h)) howes hnowI hutI hfarI
        kaq row2 hrow2 a' at' pt' wt' hack hper hwt hrow1 (kept.trans hstI.symm)

#print axioms tick_settles_open

/-- **A settled open row at its own clock, with its keep-alive deadline not
reached, is a fixed point of `Conn::tick`.** -/
theorem tick_settled_open (row : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (state : IsOpenDataState row.state) (hnow : row.now = now)
    (settled : Settled row now) (kaq : KaQuiet row now) :
    output.Conn.tick bR bM eR eM row now = ok row := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  obtain ⟨sOwes, sUt, sFar, sRet, sAck, sPer, sWake⟩ := settled
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now p1 p2 p3 p4 p5 p6 p7
    p8 p9 p10
  dsimp only at spec
  have hn' : (if row.now.val < now.val then now else row.now) = row.now := by
    subst hnow; simp
  rw [hn'] at spec
  obtain ⟨row', htick, hearly, -, hdue⟩ := spec
  rw [htick]
  obtain ⟨-, htw, -, -, -⟩ := open_ne state
  have hnotw : ¬ (row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧
        row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
    rintro ⟨h, -⟩
    exact htw h
  by_cases hw : row.incarnation.timers.wake.val ≤ now.val ∧
      row.incarnation.timers.wake.val < seq.FAR.val
  · obtain ⟨closed, rowI, hidle, hc, hnc⟩ := hdue ⟨hw, hnotw⟩
    have hX : owed row row.now = row := by
      obtain ⟨⟩ := row
      cases sOwes
      rfl
    have hidle2 : alive.Conn.idle_due bR bM eR eM row now = ok (closed, rowI) := by
      rw [← hX]; exact hidle
    obtain ⟨closed', rowI', hidle', hct, hcf⟩ := idle_due_spec bR bM eR eM row now p1 p10
    obtain ⟨e1, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hidle'.symm.trans hidle2))
    subst closed' rowI'
    cases closed with
    | true =>
      exfalso
      rcases (hct rfl).1 with ⟨-, hle, hlt, -⟩ | hfar
      · exact sUt ⟨hle, hlt⟩
      · exact sFar hfar
    | false =>
      obtain ⟨-, hshape⟩ := hcf rfl
      have hI : rowI = row := by
        rcases hshape with ⟨-, rfl⟩ | ⟨hon, r1, ka, ut, it, wt, hr1, rfl, hkaV, hutV, hitV, hwtV⟩
        · rfl
        · have hr1' : r1 = row := by
            rcases hr1 with h | ⟨hle, hlt, -⟩
            · exact h
            · exact absurd ⟨hle, hlt⟩ kaq
          subst hr1'
          have eka : ka = r1.incarnation.keep_alive_at :=
            UScalar.eq_of_val_eq (hkaV.trans (p10.2.2 hon).1.symm)
          have eut : ut = r1.incarnation.user_timeout_at :=
            UScalar.eq_of_val_eq (hutV.trans (p10.2.2 hon).2.symm)
          subst eka eut
          have eit : it = r1.incarnation.timers.idle :=
            UScalar.eq_of_val_eq (hitV.trans p10.1.symm)
          subst eit
          have ewt : wt = r1.incarnation.timers.wake := UScalar.eq_of_val_eq (hwtV.trans sWake.symm)
          subst ewt
          rfl
      rw [hI] at hnc
      obtain ⟨row2, hrow2, a', at', pt', wt', hack, hper, hwt, hrow'⟩ := hnc rfl
      rw [ite_neg' sRet] at hrow2
      subst row2
      rw [ite_neg' sAck] at hack
      obtain ⟨ha, hat⟩ := hack
      subst a' at'
      rw [ite_neg' (fun h => sPer h.1 h.2)] at hper
      subst pt'
      have ewt : wt' = row.incarnation.timers.wake := UScalar.eq_of_val_eq (hwt.trans sWake.symm)
      subst wt'
      rw [hrow']
  · exact congrArg ok (hearly ⟨hw, hnotw⟩)

#print axioms tick_settled_open

/-- **The take's tick of a settled open row at its own clock is a no-op.** -/
theorem tick_fixed_open (row : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (state : IsOpenDataState row.state) (hnow : row.now = now)
    (settled : Settled row now) (kaq : KaQuiet row now) :
    TickRun bR bM eR eM row now row := by
  unfold TickRun
  have hng : ¬ (now > row.now) := by rw [hnow]; exact Nat.lt_irrefl _
  have h0 : ({ row with now := if now > row.now then now else row.now } : conn.Conn B E) = row := by
    simp only [hng, ↓reduceIte]
  dsimp only
  rw [h0]
  split
  · exact tick_settled_open bR bM eR eM row now prem state hnow settled kaq
  · rfl

#print axioms tick_fixed_open

end tick

/-! ## Looking up the ticked row -/

section lookup

variable {M Bf Rn Rw Ow : Type}

/-- An open row matches a segment exactly as another row with its state and
ends does (`matches_peer` reads the bound address only for LISTEN, CLOSED and
SYN-SENT rows). -/
theorem matches_peer_open_congr {B E : Type} (r1 r2 : conn.Conn B E)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hs : r1.incarnation.state = r2.incarnation.state)
    (he : r1.incarnation.ends = r2.incarnation.ends)
    (hopen : IsOpenDataState r2.incarnation.state) :
    matches_peer r1 net sp dp = matches_peer r2 net sp dp := by
  unfold matches_peer
  rw [hs, he]
  cases h : r2.incarnation.state <;>
    simp only [IsOpenDataState, h, bind_ok, Bool.false_eq_true, ↓reduceIte] at hopen ⊢
  all_goals rfl

theorem find_for_loop_congr_match (mem : memory.Memory M Bf Rn Rw Ow) {t1 t2 : Rw}
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize)
    (hsame : ∀ j : Usize, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 j ∨
      ∃ r1 r2, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 j = ok (some r1) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 j = ok (some r2) ∧
        matches_peer r1 net sp dp = matches_peer r2 net sp dp) :
    ∀ (k : Nat) (listener at_ : Usize) (res : Option Usize), count.val - at_.val ≤ k →
      Tcp.find_for_loop mem t2 net sp dp count listener at_ = ok res →
      Tcp.find_for_loop mem t1 net sp dp count listener at_ = ok res
  | 0, listener, at_, res, hk, h => by
    unfold Tcp.find_for_loop at h ⊢
    have hge : ¬ at_ < count := fun hlt => by have : at_.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h ⊢; exact h
  | k + 1, listener, at_, res, hk, h => by
    unfold Tcp.find_for_loop at h ⊢
    by_cases hlt : at_ < count
    · simp only [hlt, ↓reduceIte] at h ⊢
      obtain ⟨o, ho, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      rcases hsame at_ with heq | ⟨r1, r2, h1, h2, hm⟩
      · rw [heq, ho, bind_ok]
        cases o with
        | none =>
          dsimp only at h ⊢
          obtain ⟨at1, hat1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
          have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
          rw [hat1, bind_ok]
          exact find_for_loop_congr_match mem net sp dp count hsame k listener at1 res (by omega) h
        | some r =>
          dsimp only at h ⊢
          obtain ⟨m, hm, h⟩ := TcpLayerScoreboard.bind_ok_inv h
          rw [hm, bind_ok]
          cases m with
          | Connection => exact h
          | Listener =>
            dsimp only at h ⊢
            obtain ⟨l1, hl1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
            obtain ⟨at1, hat1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
            have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
            rw [hl1, bind_ok, hat1, bind_ok]
            exact find_for_loop_congr_match mem net sp dp count hsame k l1 at1 res (by omega) h
          | No =>
            dsimp only at h ⊢
            obtain ⟨at1, hat1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
            have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
            rw [hat1, bind_ok]
            exact find_for_loop_congr_match mem net sp dp count hsame k listener at1 res (by omega) h
      · rw [h2] at ho
        obtain rfl := TcpLayerScoreboard.ok_inj ho
        rw [h1, bind_ok]
        dsimp only at h ⊢
        obtain ⟨m, hm2, h⟩ := TcpLayerScoreboard.bind_ok_inv h
        rw [hm, hm2, bind_ok]
        cases m with
        | Connection => exact h
        | Listener =>
          dsimp only at h ⊢
          obtain ⟨l1, hl1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
          obtain ⟨at1, hat1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
          have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
          rw [hl1, bind_ok, hat1, bind_ok]
          exact find_for_loop_congr_match mem net sp dp count hsame k l1 at1 res (by omega) h
        | No =>
          dsimp only at h ⊢
          obtain ⟨at1, hat1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
          have h1 : at1.val = at_.val + 1 := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1
          rw [hat1, bind_ok]
          exact find_for_loop_congr_match mem net sp dp count hsame k listener at1 res (by omega) h
    · simp only [hlt, ↓reduceIte] at h ⊢; exact h

/-- **`find_for` on two tables that agree up to rows with the same match.** -/
theorem find_for_congr_match (mem : memory.Memory M Bf Rn Rw Ow) {s1 s2 : Tcp M Bf Rn Rw Ow}
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hcount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows)
    (hsame : ∀ j : Usize, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j ∨
      ∃ r1 r2, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j = ok (some r1) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = ok (some r2) ∧
        matches_peer r1 net sp dp = matches_peer r2 net sp dp)
    {res : Option Usize} (h : Tcp.find_for mem s2 net sp dp = ok res) :
    Tcp.find_for mem s1 net sp dp = ok res := by
  unfold Tcp.find_for at h ⊢
  obtain ⟨n, hn, hloop⟩ := TcpLayerScoreboard.bind_ok_inv h
  rw [hcount, hn, bind_ok]
  exact find_for_loop_congr_match mem net sp dp n hsame n.val n 0#usize res (by simp) hloop

#print axioms find_for_congr_match

end lookup

/-! ## The take on the ticked host -/

section retake

open TcpLayerTopHandshakeTakeRow
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)

variable {M Bf Rn Rw Ow : Type}

/-- `owe_with_ts` reads and writes only the owed ring. -/
theorem owe_with_ts_rows (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (T : Tcp M Bf Rn Rw Ow) (R : Rw) (ends : conn.Ends) (reply : arrive.Reply) (tos : U8)
    (hop : Option U8) (p : Bool) (v e : U32) :
    Tcp.owe_with_ts mem { T with rows := R } ends reply tos hop p v e =
      (do let s ← Tcp.owe_with_ts mem T ends reply tos hop p v e; ok { s with rows := R }) := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, -⟩ := (owedLaw laws).as_mut T.owed
  simp only [hmut, bind_ok, uncurry_apply_pair]
  by_cases hfull : T.owed_len >= Slice.len ((owedLaw laws).view T.owed)
  · simp only [hfull, ↓reduceIte, bind_ok]
  · simp only [hfull, ↓reduceIte, bind_ok]
    cases reply <;> simp only [Std.bind_assoc, bind_assoc_eq, bind_ok, bind_tc_ok]

#print axioms owe_with_ts_rows

/-- `Tcp.take_general` for a segment selecting an open row (`TakeOut`). -/
theorem takeOut_open (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : IsOpenDataState row2.state)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends false present ecr := by
  have hread : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some row2) := by
    obtain ⟨opt, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := fun _ =>
    TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 at_ row2 sg hread (Or.inr hst2)
  rcases open_cases hst2 with h | h | h | h
  · exact TcpLayerTopCloseArriveFinTake.take_general_established_spec mem laws s net bytes sy ce now
      now1 decoded sg at_ s2 row2 back ends false present ecr hclk hdec hseg hign hmarks hfind htick
      hmut h hends hrw
  · exact TcpLayerTopCloseArriveFinTake.take_general_finWait1_spec mem laws s net bytes sy ce now
      now1 decoded sg at_ s2 row2 back ends false present ecr hclk hdec hseg hign hmarks hfind htick
      hmut h hends hrw
  · exact TcpLayerTopCloseArriveFinTake.take_general_finWait2_spec mem laws s net bytes sy ce now
      now1 decoded sg at_ s2 row2 back ends false present ecr hclk hdec hseg hign hmarks hfind htick
      hmut h hends hrw
  · exact TcpLayerTopCloseArrivePeerFin.take_general_closeWait_spec mem laws s net bytes sy ce now
      now1 decoded sg at_ s2 row2 back ends false present ecr hclk hdec hseg hign hmarks hfind htick
      hmut h hends hrw

#print axioms takeOut_open

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A take that answers `ok` ran `arrive_row_with` on the selected open row
to an `ok` result. The proof reads both translations of `Tcp.take_general`:
with and without the `syn_sent_unsent` guard (and the SYN-SENT premise of
`no_opening_reset` that came with it), so one alternative of each `first` is
unused on either base. -/
theorem take_arrive_ok (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : IsOpenDataState row2.state)
    {v : Arrived × Tcp M Bf Rn Rw Ow}
    (h : Tcp.take_general mem s net bytes sy ce now = ok v) :
    ∃ r1 row', arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now1 = ok (r1, row') := by
  have hread : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some row2) := by
    obtain ⟨opt, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := fun _ =>
    TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 at_ row2 sg hread (Or.inr hst2)
  have opening (_ : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false := by
    first
      | exact no_opening_reset mem laws s2 at_ row2 back sg decoded.options.mss hmut
          (open_ne hst2).2.2.2.1 (open_ne hst2).2.1 (open_ne hst2).2.2.2.2
      | exact no_opening_reset mem laws s2 at_ row2 back sg decoded.options.mss hmut
          (open_ne hst2).2.2.2.1 (open_ne hst2).2.1
  have hcase : ∀ (q : Result (arrive.Reply × conn.Conn Bf Rn)), (∀ p, q ≠ ok p) →
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce now1 = q →
      ∀ w, Tcp.take_general mem s net bytes sy ce now ≠ ok w := by
    intro q hq harr w htake
    revert htake
    read_general_take
    all_goals
      rw [hfind, bind_ok]
      dsimp only
      rw [htick, bind_ok]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      first
        | (rw [TcpLayerTier1.syn_sent_unsent_false mem s2 at_ row2 hread
              (Or.inl (open_ne hst2).2.2.2.2), bind_ok]
           simp only [Bool.false_eq_true, ↓reduceIte])
        | skip
      rw [(owedLaw laws).as_ref, bind_ok]
      by_cases hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)
      all_goals first
        | (simp only [eq_true hfull, ↓reduceIte]; rw [hrw hfull, bind_ok]
           simp only [Bool.false_eq_true, ↓reduceIte]
           rw [opening hfull, bind_ok]
           simp only [Bool.false_eq_true, ↓reduceIte])
        | simp only [eq_false hfull, ↓reduceIte]
      all_goals
        rw [hmut, bind_ok]
        simp only [uncurry_apply_pair]
        rcases open_cases hst2 with hs | hs | hs | hs
        all_goals
          have typedState : row2.incarnation.state = _ := hs
          simp only [typedState, bind_ok, uncurry_apply_pair]
          rw [TcpLayerTopHandshakeTakeRow.with_state_self row2 _ hs, harr]
          intro hrun
          obtain ⟨x, hx, -⟩ := TcpLayerScoreboard.bind_ok_inv hrun
          obtain ⟨y, hy, -⟩ := TcpLayerScoreboard.bind_ok_inv hx
          exact hq y hy
  by_contra hno
  exact hcase _ (fun p hp => hno ⟨p.1, p.2, hp⟩) rfl v h

#print axioms take_arrive_ok

/-- **The take on the ticked host does what the rest of the original take
does.** The take on `s0` stepped its clock to `now1`, found the open row in
slot `at_` and ticked it to `s1` without closing it (`htick0`). When that row
`row1` is a fixed point of the tick at `now1` (`hfixed`), a take on `s1` at
`now1` answers what the take on `s0` answers, on a host equal up to the row
table's representation (`TcpObsEq`). -/
theorem take_general_retake (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now0 now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {row1 : conn.Conn Bf Rn} {back1 : Option (conn.Conn Bf Rn) → Rw}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hclk0 : Tcp.step_clock mem s0 now0 = ok (now1, { s0 with clock := now1 }))
    (hfind0 : Tcp.find_for mem { s0 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick0 : Tcp.tick_row_for_take mem { s0 with clock := now1 } at_ now1 = ok (false, s1))
    (hclk1 : s1.clock = now1)
    (hmut1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s1.rows at_ = ok (some row1, back1))
    (hopen : IsOpenDataState row1.state)
    (hfixed : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row1 now1 row1)
    (hrep : row1.reports.pending = true → s1.reports_owed = true)
    (hadv : row1.retrans.negative_advice_owed = true → s1.advice_owed = true)
    (hcap_pos : 0 < ((owedLaw laws).view s1.owed).length)
    (hcap_ok : ((owedLaw laws).view s1.owed).length ≤ Usize.max / 2)
    (hlen_le : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length)
    (hstart_lt : s1.owed_start.val < ((owedLaw laws).view s1.owed).length)
    (hfind1 : Tcp.find_for mem s1 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    {arr : Arrived} {A' : Tcp M Bf Rn Rw Ow}
    (h1 : Tcp.take_general mem s1 net bytes sy ce now1 = ok (arr, A')) :
    ∃ A, Tcp.take_general mem s0 net bytes sy ce now0 = ok (arr, A) ∧ TcpObsEq mem A A' := by
  have hs1eq : ({ s1 with clock := now1 } : Tcp M Bf Rn Rw Ow) = s1 := by
    rw [← hclk1]
  have hclk1' : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    rw [TcpLayerTopDataTake.tcp_step_clock_spec, hs1eq]
    have hng : ¬ (now1 > s1.clock) := by rw [hclk1]; exact Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]
    rw [hclk1]
  have hfind1' : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) := by
    rw [hs1eq]; exact hfind1
  -- the re-entered tick writes the row back as it is
  have hstc : stateClosed row1.state = false := by
    cases hc : stateClosed row1.state
    · rfl
    · exact absurd ((stateClosed_iff _).mp hc) (open_ne hopen).1
  have hro : (row1.reports.pending || s1.reports_owed) = s1.reports_owed := by
    cases hp : row1.reports.pending
    · simp
    · simp [hrep hp]
  have hadq : (row1.retrans.negative_advice_owed || s1.advice_owed) = s1.advice_owed := by
    cases hp : row1.retrans.negative_advice_owed
    · simp
    · simp [hadv hp]
  have hflags : raiseFlags (M := M) row1 { s1 with rows := back1 (some row1) } =
      { s1 with rows := back1 (some row1) } := by
    unfold raiseFlags
    dsimp only
    rw [hro, hadq]
  have htick1 : Tcp.tick_row_for_take mem { s1 with clock := now1 } at_ now1 =
      ok (false, { s1 with rows := back1 (some row1) }) := by
    rw [hs1eq, tick_row_for_take_spec mem s1 at_ now1 row1 row1 back1 hmut1 hfixed,
      backToListen_same, hstc, hflags]
    simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hcnt1, hrd1⟩ := laws.rows.2.1 s1.rows at_ row1 back1 hmut1 row1
  obtain ⟨o2, back2, hread2, hmut2⟩ := laws.rows.1 (back1 (some row1)) at_
  have hr2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row1)) at_ =
      ok (some row1) := by
    rw [hrd1]
    simp
  rw [hr2] at hread2
  obtain rfl := TcpLayerScoreboard.ok_inj hread2
  -- the two takes
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout0 := takeOut_open mem laws s0 net bytes sy ce now0 now1 decoded sg at_ s1 row1 back1
    ends present ecr hclk0 hdec hseg hign hmarks hfind0 htick0 hmut1 hopen hends
  have hout1 := takeOut_open mem laws s1 net bytes sy ce now1 now1 decoded sg at_
    { s1 with rows := back1 (some row1) } row1 back2 ends present ecr hclk1' hdec hseg hign hmarks
    hfind1' htick1 hmut2 hopen hends
  obtain ⟨r1, row', harr⟩ := take_arrive_ok mem laws s1 net bytes sy ce now1 now1 decoded sg at_
    { s1 with rows := back1 (some row1) } row1 back2 present ecr hclk1' hdec hseg hign hmarks
    hfind1' htick1 hmut2 hopen h1
  obtain ⟨tos, hop, hmk⟩ : ∃ tos hop, ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop := by
    by_cases hc : row'.incarnation.state = .Closed ∨ row'.incarnation.state = .Listen
    · exact ⟨0#u8, none, fun _ => ⟨rfl, rfl⟩, fun hn => absurd hc (fun h => h.elim hn.1 hn.2)⟩
    · obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row' 0#u64 0#u64 arrive.RST
      exact ⟨tos, row'.hop_limit, fun h => absurd h hc, fun _ => ⟨htos, rfl⟩⟩
  have o0 := hout0.2 (by rintro ⟨_, h⟩; cases h) r1 row' tos hop harr hmk
  have o1 := hout1.2 (by rintro ⟨_, h⟩; cases h) r1 row' tos hop harr hmk
  obtain ⟨hcntA, hrdA⟩ := laws.rows.2.1 s1.rows at_ row1 back1 hmut1 row'
  obtain ⟨hcntB, hrdB⟩ := laws.rows.2.1 (back1 (some row1)) at_ row1 back2 hmut2 row'
  have hcount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back1 (some row')) =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back2 (some row')) := by
    rw [hcntA, hcntB, hcnt1]
  have hrows : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row')) j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row')) j := by
    intro j
    rw [hrdA j, hrdB j, hrd1 j]
    by_cases hj : j = at_
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
  cases r1 with
  | None =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (h1.symm.trans (o1.1 rfl)))
    exact ⟨_, o0.1 rfl, rfl, hcount, hrows⟩
  | Reset q =>
    obtain ⟨s3, howe0, hs3, -⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec mem laws
      { s1 with rows := back1 (some row'), reports_owed := row'.reports.pending || s1.reports_owed }
      ends (.Reset q) tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr hcap_pos hcap_ok hlen_le hstart_lt
    have key := owe_with_ts_rows mem laws
      { s1 with rows := back1 (some row'), reports_owed := row'.reports.pending || s1.reports_owed }
      (back2 (some row')) ends (.Reset q) tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr
    rw [howe0, bind_ok] at key
    have hrows3 : s3.rows = back1 (some row') := congrArg Tcp.rows hs3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj
      (h1.symm.trans (o1.2 _ (by intro h; cases h) key)))
    refine ⟨s3, o0.2 s3 (by intro h; cases h) howe0, rfl, ?_, ?_⟩
    · rw [hrows3]; exact hcount
    · intro j; rw [hrows3]; exact hrows j
  | ResetAck q =>
    obtain ⟨s3, howe0, hs3, -⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec mem laws
      { s1 with rows := back1 (some row'), reports_owed := row'.reports.pending || s1.reports_owed }
      ends (.ResetAck q) tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr hcap_pos hcap_ok hlen_le hstart_lt
    have key := owe_with_ts_rows mem laws
      { s1 with rows := back1 (some row'), reports_owed := row'.reports.pending || s1.reports_owed }
      (back2 (some row')) ends (.ResetAck q) tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr
    rw [howe0, bind_ok] at key
    have hrows3 : s3.rows = back1 (some row') := congrArg Tcp.rows hs3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj
      (h1.symm.trans (o1.2 _ (by intro h; cases h) key)))
    refine ⟨s3, o0.2 s3 (by intro h; cases h) howe0, rfl, ?_, ?_⟩
    · rw [hrows3]; exact hcount
    · intro j; rw [hrows3]; exact hrows j

#print axioms take_general_retake

end retake

/-! ## The arm of `dataDue` whose tick keeps the row -/

section arm

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The arrival's clock event, when the take does not mark the segment CE:
the host keeps `TcpTopRel`, the event is at the clock and on time, and the
clock does not move. -/
theorem prelude_step {s : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s L h) {n : U64} (hc : s.clock = n) (ce : Bool)
    (P : List (CallsEv Msg))
    (hP : P = if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock L n)]) :
    TcpTopRel mem laws config key s (L ++ P) h ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock L n) P ∧
    OnTime (tcpHostForm config.receive_bytes key) L P
      ((tcpHostForm config.receive_bytes key).clock L n)
      ((tcpHostForm config.receive_bytes key).clock L n) ∧
    (tcpHostForm config.receive_bytes key).clock (L ++ P) n =
      (tcpHostForm config.receive_bytes key).clock L n := by
  have hng : ¬ (n > s.clock) := by rw [hc]; exact Nat.lt_irrefl _
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte] at hP
    subst hP
    obtain ⟨c1, c2, c3⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core n []
      (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
    refine ⟨by simpa only [hng, ↓reduceIte, List.append_nil] using c1, c2, c3, ?_⟩
    have hl : (tcpHostForm config.receive_bytes key).latest
        (L ++ [.clockTick ((tcpHostForm config.receive_bytes key).clock L n)]) =
        (tcpHostForm config.receive_bytes key).clock L n :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) L n) rfl
    unfold Machines.Rfc.clock at hl ⊢
    rw [hl]
    omega
  · simp only [↓reduceIte] at hP
    subst hP
    refine ⟨by simpa only [List.append_nil] using rel, ?_,
      fun hr => by simpa only [List.append_nil] using hr, by simp only [List.append_nil]⟩
    intro e he
    cases he

/-- A host related to its log is at the log's clock. -/
theorem clock_of_rel {s : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s L h) {n : U64} (hc : s.clock = n) :
    (tcpHostForm config.receive_bytes key).clock L n = n.val := by
  unfold Machines.Rfc.clock
  rw [← rel.clock_inv.clock_eq, hc]
  omega

/-- The take's answer after the clock, tick and re-entered take, as one
step on the original host. -/
theorem keep_finish {base A A' : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {effective : U64} {i' : Usize}
    {L0 E1 P es' : List (CallsEv Msg)} {h : List LayerEv} {b : Bl} {t τ1 τ2 : Nat}
    (htake : Tcp.take_general mem base net bytes sy ce effective = ok (.Row i', A))
    (obs : TcpObsEq mem A A')
    (relA : TcpTopRel mem laws config key A' (((L0 ++ E1) ++ P) ++ es') (h ++ [.below b]))
    (at1 : (tcpHostForm config.receive_bytes key).At τ1 E1)
    (on1 : OnTime (tcpHostForm config.receive_bytes key) L0 E1 τ1 τ1)
    (atP : (tcpHostForm config.receive_bytes key).At τ2 P)
    (onP : OnTime (tcpHostForm config.receive_bytes key) (L0 ++ E1) P τ2 τ2)
    (atA : (tcpHostForm config.receive_bytes key).At τ2 es')
    (onA : OnTime (tcpHostForm config.receive_bytes key) ((L0 ++ E1) ++ P) es' τ2 τ2)
    (h1 : τ1 = t) (h2 : τ2 = t) :
    ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
      TcpTopRel mem laws config key after (L0 ++ es) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes key).At t es ∧
      OnTime (tcpHostForm config.receive_bytes key) L0 es t t := by
  subst h1 h2
  refine ⟨i', A, E1 ++ (P ++ es'), htake,
    tcpTopRel_of_obsEq obs (by simpa only [List.append_assoc] using relA), ?_, ?_⟩
  · intro e he t' ht'
    rcases List.mem_append.mp he with hm | hm
    · exact at1 e hm t' ht'
    · rcases List.mem_append.mp hm with hm' | hm'
      · exact atP e hm' t' ht'
      · exact atA e hm' t' ht'
  · intro hr
    have x := onA (onP (on1 hr))
    simpa only [List.append_assoc] using x

/-- **The arm of `dataDue` whose tick keeps the open row**
(`TcpLayerTopDataArriveDueClose.DataKeptArm`; RFC 9293 §3.10.7.4,
§3.8.6.1). The public take is the general take on `start`, which stepped its
clock and ticked the row to `after` without changing its state. The ticked row
is settled and a fixed point of the tick (`tick_settles_open`,
`tick_fixed_open`), so the rest of the take is the take on `after` at the same
clock (`take_general_retake`), whose arrival the quiet producers give:
`dataQuietEst` / `dataQuietOther` (their exact types) when the ticked row is
not due, `dataStillDue` when its persist timer is still reached. -/
theorem data_kept_arm
    (dataQuietEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataQuietOther : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataStillDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if now > s.clock then { s with clock := now } else s) ∧
           effective = (if now > s.clock then now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row →
        (row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    TcpLayerTopDataArriveDueClose.DataKeptArm mem laws config key := by
  intro s l h now b at_ row net bytes sy ce rows after1 cT0 events cs' _ _ openRow due _ relS
    hex targetS publicRun hstep htick frame curSlot curState rel1 _ rows1 nb1 due1 at1 on1
  obtain ⟨proto, dg, src, dst, decoded, hb, ha, hn, hd, hdecode, hsy, hign, hfind, hslot, hce⟩ := hex
  generalize hbase : ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) = base at relS hstep htick frame hfind hslot targetS publicRun at1 on1
  have heffs : TcpLayerTopTimersChosen.effNow base now = TcpLayerTopTimersChosen.effNow s now := by
    rw [← hbase]; rfl
  have due' : row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
      row.timers.wake.val < seq.FAR.val := by
    rw [heffs]; exact due
  have hstepped : TcpLayerTopTimersChosen.stepped base now =
      { base with clock := TcpLayerTopTimersChosen.effNow base now } := by
    unfold TcpLayerTopTimersChosen.stepped TcpLayerTopTimersChosen.effNow
    split_ifs <;> rfl
  have heffT : (TcpLayerTopTimersChosen.effNow base now).val =
      (tcpHostForm config.receive_bytes key).clock l now := by
    rw [TcpLayerTopTimersChosen.effNow_val]
    unfold Machines.Rfc.clock
    rw [← relS.clock_inv.clock_eq]
  -- the take's tick of the row
  have slotC : SlotSome mem (TcpLayerTopTimersChosen.stepped base now) at_ row := by
    rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ :=
    laws.rows.1 (TcpLayerTopTimersChosen.stepped base now).rows at_
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := TcpLayerScoreboard.ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4t : HasFourTuple row.state := open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hnsA : ({ row with now := if TcpLayerTopTimersChosen.effNow base now > row.now
      then TcpLayerTopTimersChosen.effNow base now else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if TcpLayerTopTimersChosen.effNow base now > row.now
        then TcpLayerTopTimersChosen.effNow base now else row.now } : conn.Conn Bf Rn)
      (TcpLayerTopTimersChosen.effNow base now) hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerTopTimersChosen.effNow base now) cT := by
    unfold TickRun
    simp only [show ((row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
      row.timers.wake.val < seq.FAR.val) ∨
      (TcpLayerTopTimersChosen.effNow base now = seq.FAR ∧ row.incarnation.tw_at_far = true))
      from Or.inl due', ↓reduceIte]
    exact htc
  have htickC := tick_row_for_take_spec mem (TcpLayerTopTimersChosen.stepped base now) at_
    (TcpLayerTopTimersChosen.effNow base now) row cT backC hmutC hrun
  have hbl : backToListen row.state cT.state = false := by
    rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
  rw [hbl] at htickC
  simp only [Bool.false_eq_true, ↓reduceIte] at htickC
  obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
  -- the ticked host
  have hclk1 : after1.clock = TcpLayerTopTimersChosen.effNow base now :=
    frame.clock.trans (by rw [hstepped])
  obtain ⟨-, hrdC⟩ := laws.rows.2.1 (TcpLayerTopTimersChosen.stepped base now).rows at_
    row backC hmutC cT
  have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows at_ = ok (some cT) := by
    rw [hafter]
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) at_ = ok (some cT)
    rw [hrdC]
    simp
  obtain ⟨o1, back1, hread1, hmut1⟩ := laws.rows.1 after1.rows at_
  rw [hrow1] at hread1
  obtain rfl := TcpLayerScoreboard.ok_inj hread1
  obtain ⟨n1, hn1, hlt1, hcur⟩ := curSlot
  rw [hrow1] at hcur
  obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
  have cSlot1 : SlotSome mem after1 at_ cT := ⟨n1, hn1, hlt1, hrow1⟩
  have hkept : cT.state = row.state := curState
  have open1 : IsOpenDataState cT.state := by rw [hkept]; exact openRow
  -- the ticked row is settled and a fixed point of the tick
  have premA : TickPremises row := TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA
      hslot) h4t
  have prem1 : TickPremises cT := TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1
      cSlot1) (open_four open1)
  have hwakeA := hNbA.timers_wake_eq at_ row hslot
  have hleA : row.now.val ≤ (TcpLayerTopTimersChosen.effNow base now).val := by
    have h1 := relS.clock_inv.row_now_le at_ row hslot
    rw [TcpLayerTopTimersChosen.effNow_val]
    omega
  have hstepA : ({ row with now := if TcpLayerTopTimersChosen.effNow base now > row.now
      then TcpLayerTopTimersChosen.effNow base now else row.now } : conn.Conn Bf Rn).now.val
      ≤ (TcpLayerTopTimersChosen.effNow base now).val := by
    show (if TcpLayerTopTimersChosen.effNow base now > row.now
      then TcpLayerTopTimersChosen.effNow base now else row.now).val ≤ _
    by_cases hgt : TcpLayerTopTimersChosen.effNow base now > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨hnow1, hset1, hka1⟩ := tick_settles_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ row with now := if TcpLayerTopTimersChosen.effNow base now > row.now
      then TcpLayerTopTimersChosen.effNow base now else row.now } : conn.Conn Bf Rn)
    cT (TcpLayerTopTimersChosen.effNow base now) premA openRow hstepA hwakeA due' htc hkept
  have hfixed := tick_fixed_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst cT (TcpLayerTopTimersChosen.effNow base now)
    prem1 open1 hnow1 hset1 hka1
  -- a segment that finds the row on `base` finds the ticked row
  have hfindAfter : ∀ (net' : fictionet_proto_tcp.segment.Network) (sp dp : U16),
      Tcp.find_for mem base net' sp dp = ok (some at_) →
      Tcp.find_for mem after1 net' sp dp = ok (some at_) := by
    intro net' sp dp hf
    have hfC : Tcp.find_for mem (TcpLayerTopTimersChosen.stepped base now) net' sp dp =
        ok (some at_) := by
      rw [hstepped]
      exact TcpLayerTopDataTake.find_for_congr mem base _ net' _ _ rfl (fun _ => rfl) _ hf
    refine find_for_congr_match mem net' _ _ frame.count ?_ hfC
    intro j
    by_cases hj : j = at_
    · subst hj
      exact Or.inr ⟨cT, row, hrow1, hrC, matches_peer_open_congr cT row net' _ _ hkept hendsT openRow⟩
    · exact Or.inl (frame.other j hj)
  have hfind1 := hfindAfter net _ _ hfind
  have targets1 : TargetsRow mem after1 b at_ cT false := by
    obtain ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign', hfind',
      -, hfin'⟩ := targetS
    exact ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign',
      hfindAfter n' _ _ hfind', cSlot1, hfin'⟩
  -- the arrival on the ticked host
  have hng : ¬ (TcpLayerTopTimersChosen.effNow base now > after1.clock) := by
    rw [hclk1]; exact Nat.lt_irrefl _
  have hroute1 : (if ce then after1 = after1 ∧
        TcpLayerTopTimersChosen.effNow base now = TcpLayerTopTimersChosen.effNow base now
      else TcpObsEq mem after1 (if TcpLayerTopTimersChosen.effNow base now > after1.clock
          then { after1 with clock := TcpLayerTopTimersChosen.effNow base now } else after1) ∧
        TcpLayerTopTimersChosen.effNow base now =
          (if TcpLayerTopTimersChosen.effNow base now > after1.clock
            then TcpLayerTopTimersChosen.effNow base now else after1.clock)) := by
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨TcpObsEq.refl mem after1, hclk1.symm⟩
  obtain ⟨relP, atP, onP, clockP⟩ := prelude_step rel1 hclk1 ce _ rfl
  have notdue : ¬ (cT.timers.persist.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
        cT.timers.persist.val < seq.FAR.val) →
      ¬ (cT.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
        cT.timers.wake.val < seq.FAR.val) := by
    intro hper hw
    obtain ⟨-, sUt, -, sRet, sAck, -, sWake⟩ := hset1
    obtain ⟨-, -, -, -, -, -, -, -, -, pIdle, -, -⟩ := prem1
    have hTW := (nb1.time_wait_only at_ cT cSlot1 (open_ne open1).2.1).1
    have hka' : ¬ (cT.keep_alive_at.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
        cT.keep_alive_at.val < seq.FAR.val) := hka1
    rw [hTW] at sWake
    omega
  obtain ⟨i', A', es', htake1, relA, atA, onA⟩ :=
    if hper : cT.timers.persist.val ≤ (TcpLayerTopTimersChosen.effNow base now).val ∧
        cT.timers.persist.val < seq.FAR.val then
      dataStillDue (TcpLayerTopTimersChosen.effNow base now) b rel1 proto dg src dst net bytes
        sy ce after1 (TcpLayerTopTimersChosen.effNow base now) at_ cT hb ha hn hd hsy hce
        hroute1 relP clockP targets1 open1 hfixed hper
    else
      match open_cases open1 with
      | .inl hs =>
        dataQuietEst (TcpLayerTopTimersChosen.effNow base now) b rel1 proto dg src dst net
          bytes sy ce after1 (TcpLayerTopTimersChosen.effNow base now) at_ cT hb ha hn hd hsy
          hce hroute1 relP clockP targets1 hs (notdue hper)
      | .inr hs =>
        dataQuietOther (TcpLayerTopTimersChosen.effNow base now) b rel1 proto dg src dst net
          bytes sy ce after1 (TcpLayerTopTimersChosen.effNow base now) at_ cT hb ha hn hd hsy
          hce hroute1 relP clockP targets1 hs (notdue hper)
  -- the public take answers the same
  have hclk0 : Tcp.step_clock mem base now =
      ok (TcpLayerTopTimersChosen.effNow base now,
        { base with clock := TcpLayerTopTimersChosen.effNow base now }) := by
    rw [hstep, hstepped]
  have hfind0 : Tcp.find_for mem { base with clock := TcpLayerTopTimersChosen.effNow base now }
      net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  have htick0 : Tcp.tick_row_for_take mem
      { base with clock := TcpLayerTopTimersChosen.effNow base now } at_
      (TcpLayerTopTimersChosen.effNow base now) = ok (false, after1) := by
    rw [← hstepped]; exact htick
  obtain ⟨_, _, _, h4do, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdecode
  obtain ⟨sg, hseg, -, -, hseg_fl, -⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hrep : cT.reports.pending = true → after1.reports_owed = true := by
    intro hp; rw [hafter]; simp [raiseFlags, hp]
  have hadv : cT.retrans.negative_advice_owed = true → after1.advice_owed = true := by
    intro hp; rw [hafter]; simp [raiseFlags, hp]
  obtain ⟨A, htake0, obs⟩ := take_general_retake mem laws base after1 net bytes sy ce now
    (TcpLayerTopTimersChosen.effNow base now) hdecode hseg hign_seg hclk0 hfind0 htick0 hclk1
    hmut1 open1 hfixed hrep hadv rel1.clock_inv.owed_cap_pos rel1.clock_inv.owed_cap_ok
    rel1.clock_inv.owed_len_le rel1.clock_inv.owed_start_lt hfind1 htake1
  obtain ⟨i2, A2, es, htake2, relF, atF, onF⟩ := keep_finish (L0 := l) htake0 obs relA at1 on1 atP
    onP atA onA heffT ((clock_of_rel rel1 hclk1).trans heffT)
  exact ⟨.Done, A2, publicRun _ _ htake2, trivial,
    Or.inl ⟨es, relF, atF, onF, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

#print axioms data_kept_arm

end arm

end TcpLayerTopDataArriveDueKeep
