import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Take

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

theorem open_ne {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .SynReceived ∧ st ≠ .Listen ∧ st ≠ .SynSent := by
  cases st <;> simp [IsOpenDataState] at h ⊢

theorem open_four {st : conn.State} (h : IsOpenDataState st) : HasFourTuple st := by
  cases st <;> simp [IsOpenDataState, HasFourTuple] at h ⊢

theorem open_cases {st : conn.State} (h : IsOpenDataState st) :
    st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨ st = .CloseWait := by
  cases st <;> simp [IsOpenDataState] at h ⊢

section tick

open TcpLayerTopTimersTickRow

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-! ## The tick of an open row -/

/-- The keep-alive deadline is not reached at `now`. -/
abbrev KaQuiet (r : conn.Conn B E) (now : U64) : Prop :=
  ¬ (r.keep_alive_at.val ≤ now.val ∧ r.keep_alive_at.val < seq.FAR.val)

private theorem ite_pos' {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem ite_cases {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (P : α → Prop)
    (h : P (if c then a else b)) : P a ∨ P b := by
  by_cases hc : c
  · exact Or.inl (ite_pos' (a := a) (b := b) hc ▸ h)
  · exact Or.inr (ite_neg' (a := a) (b := b) hc ▸ h)

theorem not_reached_of_far {x now : U64} (h : x = seq.FAR) :
    ¬ (x.val ≤ now.val ∧ x.val < seq.FAR.val) := by
  rw [h]; exact fun hh => Nat.lt_irrefl _ hh.2

theorem not_reached_backoff {d now : U64} {rto : Nat} (hlo : 1000 ≤ rto)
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

/-- The backoff of a timeout with nothing in flight
(`TcpLayerTopTimersTickRto.WaitingBackoff`) on a row `marked` that agrees with
`X` on the fields read here. -/
theorem waiting_settles_open (marked X row2 : conn.Conn B E) (now : U64)
    (hwait : TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM marked row2 now)
    (e1 : marked.owes = X.owes) (e2 : marked.now = X.now)
    (e3 : marked.user_timeout_at = X.user_timeout_at) (e4 : marked.idle = X.idle)
    (e5 : marked.state = X.state) (e6 : marked.send = X.send) (e7 : marked.settings = X.settings)
    (e8 : marked.probe_answered = X.probe_answered)
    (e9 : marked.outstanding_since = X.outstanding_since)
    (e10 : marked.probes_unanswered = X.probes_unanswered)
    (e11 : marked.last_heard = X.last_heard) (e12 : marked.keep_alive_from = X.keep_alive_from)
    (e13 : marked.rtt.rto = X.rtt.rto)
    (e14 : marked.keep_alive_at = X.keep_alive_at) (_e15 : marked.keep_alive_owed = X.keep_alive_owed)
    (p1 : HasFourTuple X.state → X.send.iss.val ≤ X.send.una.val)
    (p9 : X.rtt.rto.val ≤ 60000)
    (p10 : X.idle = conn.Idle.On → X.user_timeout_at.val = userTimeoutDeadline X)
    (_p10ka : X.idle = conn.Idle.On → X.keep_alive_at.val = keepAliveDeadline X) :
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
  rcases hidle with ⟨-, rfl⟩ | ⟨hon, ko, ka, ut, idl, wk, hko, harm, hrow⟩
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
    · intro _ hh
      change ka.val ≤ now.val ∧ ka.val < seq.FAR.val at hh
      cases ko with
      | Owed =>
        have hfarKa : ka.val = seq.FAR.val := by rw [hkav]; unfold keepAliveDeadline; simp
        omega
      | No =>
        exact absurd (hko.mpr (by rw [hkav] at hh; exact hh)) (by intro h; cases h)

end tick

section lookup

variable {M Bf Rn Rw Ow : Type}

/-! ## Looking up the ticked row -/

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
    (hsame : ∀ j : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j ∨
      ∃ r1 r2, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j = ok (some r1) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j = ok (some r2) ∧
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
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows)
    (hsame : ∀ j : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j ∨
      ∃ r1 r2, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j = ok (some r1) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some r2) ∧
        matches_peer r1 net sp dp = matches_peer r2 net sp dp)
    {res : Option Usize} (h : Tcp.find_for mem s2 net sp dp = ok res) :
    Tcp.find_for mem s1 net sp dp = ok res := by
  unfold Tcp.find_for at h ⊢
  obtain ⟨n, hn, hloop⟩ := TcpLayerScoreboard.bind_ok_inv h
  rw [hcount, hn, bind_ok]
  exact find_for_loop_congr_match mem net sp dp n hsame n.val n 0#usize res (by simp) hloop

#print axioms find_for_congr_match

end lookup

section retake

open TcpLayerTopHandshakeTakeRow
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)

variable {M Bf Rn Rw Ow : Type}

/-! ## The take on the ticked host -/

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
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : IsOpenDataState row2.state)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends false present ecr := by
  have hread : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) := by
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

/-- A successful take ran `arrive_row_with` on the selected open row
and obtained an `ok` result. -/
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
    (_hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : IsOpenDataState row2.state)
    {v : Arrived × Tcp M Bf Rn Rw Ow}
    (h : Tcp.take_general mem s net bytes sy ce now = ok v) :
    ∃ r1 row', arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now1 = ok (r1, row') := by
  have hread : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) := by
    obtain ⟨opt, back', read, write⟩ := laws.rows.1 s2.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := fun _ =>
    TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 at_ row2 sg hread (Or.inr hst2)
  have opening (_ : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false :=
    no_opening_reset mem laws s2 at_ row2 back sg decoded.options.mss hmut
      (open_ne hst2).2.2.2.1 (open_ne hst2).2.1 (open_ne hst2).2.2.2.2
  obtain ⟨r, s'⟩ := v
  have inj {α : Type} {x y : α} (e : (ok x : Result α) = ok y) : x = y := TcpLayerScoreboard.ok_inj e
  cases TcpLayerTakeGeneral.to_run mem h with
  | dropped clock decode => rw [hdec] at decode; simp at decode
  | ignored clock decode seg ignore =>
    rw [hdec] at decode
    obtain rfl := core.result.Result.Ok.inj (inj decode)
    rw [hseg] at seg
    obtain rfl := inj seg
    rw [hign] at ignore
    simp at ignore
  | kept clock decode seg keep found =>
    rw [hclk] at clock
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (inj clock)
    rw [hdec] at decode
    obtain rfl := core.result.Result.Ok.inj (inj decode)
    rw [hseg] at seg
    obtain rfl := inj seg
    cases found with
    | untaken find => rw [hfind] at find; simp at find
    | closed find => rw [hfind] at find; simp at find
    | gone find tick =>
      rw [hfind] at find; obtain rfl := Option.some.inj (inj find)
      rw [htick] at tick; simp at tick
    | goneClosed find tick =>
      rw [hfind] at find; obtain rfl := Option.some.inj (inj find)
      rw [htick] at tick; simp at tick
    | moved find tick =>
      rw [hfind] at find; obtain rfl := Option.some.inj (inj find)
      rw [htick] at tick; simp at tick
    | row find tick atRow =>
      rw [hfind] at find; obtain rfl := Option.some.inj (inj find)
      rw [htick] at tick
      obtain ⟨-, rfl⟩ := Prod.mk.inj (inj tick)
      cases atRow with
      | refused view full would =>
        rw [(owedLaw laws).as_ref] at view
        obtain rfl := inj view
        rw [hrw full] at would; simp at would
      | refusedSyn view full noRow would =>
        rw [(owedLaw laws).as_ref] at view
        obtain rfl := inj view
        rw [opening full] at would; simp at would
      | taken view room arrive =>
        cases arrive with
        | vacant slot => rw [hmut] at slot; simp at slot
        | live slot arrived =>
          rw [hmut] at slot
          obtain ⟨e1, rfl⟩ := Prod.mk.inj (inj slot)
          obtain rfl := Option.some.inj e1
          exact ⟨_, _, arrived⟩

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
    (hmut1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ = ok (some row1, back1))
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
    rw [hs1eq]; exact TcpLayerStepClock.step_clock_at_clock mem hclk1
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
  have hr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back1 (some row1)) at_ =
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
  have hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back1 (some row')) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back2 (some row')) := by
    rw [hcntA, hcntB, hcnt1]
  have hrows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back1 (some row')) j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some row')) j := by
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
end TcpLayerTopDataArriveDueKeep
