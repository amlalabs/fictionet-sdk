import FictionetLayerTcp.Groups.output_Conn_arm_deferred_first
import TcpLayer.Effect.Conn.Probe
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Output.StartPutOff
import Library

/-! # `Conn::arm_deferred_first`, the one place proofs read it

The layer below put off the first segment that takes sequence space at SND.UNA, or a probe of a closed window, with
nothing in flight (`ArmsDeferred`). When nothing was put off before, the retransmission timer starts, if it stands still
and no probe is unanswered. When something was, and the window has closed since, the count of its probes starts. The
row is then `armDeferredRow`; any other row stays as it was.

`arm_deferred_first_eq` is the only proof that unfolds `output.Conn.arm_deferred_first`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerRetransmitTimeout (zeroWindow)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Active states eligible for `arm_deferred_first`. -/
def armDeferredActiveState (st : conn.State) : Bool :=
  match st with
  | .Closed | .Listen | .TimeWait => false
  | _ => true

/-- What the layer below puts off takes sequence space at SND.UNA, or is a probe of a closed window. -/
def armDeferredFirstWaits (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  if plan.seq = self.incarnation.send.una then
    (plan.text != 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)
  else probing self

/-- Whether `arm_deferred_first` starts the timer or the count. -/
def armDeferredEligible (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  decide (self.incarnation.send.max = self.incarnation.send.una) &&
    armDeferredActiveState self.incarnation.state && armDeferredFirstWaits self plan &&
    match self.incarnation.retrans.first_handoff with
    | .None => decide (self.incarnation.timers.retransmit = seq.FAR) &&
      (decide (self.incarnation.retrans.probe_ms = 0#u64) ||
        decide (self.incarnation.retrans.probe_owed = .Owed) && decide (self.incarnation.retrans.probe_since = seq.FAR))
    | .Deferred => zeroWindow self && decide (self.incarnation.retrans.probe_since = seq.FAR)

/-- Why the timer or the count starts. -/
structure ArmsDeferred (row : conn.Conn B E) (plan : output.Plan) : Prop where
  empty : row.incarnation.send.max = row.incarnation.send.una
  live : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .TimeWait
  waits : armDeferredFirstWaits row plan = true
  first : row.incarnation.retrans.first_handoff = .None → row.incarnation.timers.retransmit = seq.FAR ∧
    (row.incarnation.retrans.probe_ms = 0#u64 ∨
      row.incarnation.retrans.probe_owed = .Owed ∧ row.incarnation.retrans.probe_since = seq.FAR)
  again : row.incarnation.retrans.first_handoff = .Deferred →
    zeroWindow row = true ∧ row.incarnation.retrans.probe_since = seq.FAR

theorem armDeferredEligible_iff {self : conn.Conn B E} {plan : output.Plan} :
    armDeferredEligible self plan = true ↔ ArmsDeferred self plan := by
  have active : armDeferredActiveState self.incarnation.state = true ↔
      self.incarnation.state ≠ .Closed ∧ self.incarnation.state ≠ .Listen ∧ self.incarnation.state ≠ .TimeWait := by
    cases self.incarnation.state <;> simp [armDeferredActiveState]
  unfold armDeferredEligible
  constructor
  · intro ready
    cases handoff : self.incarnation.retrans.first_handoff <;>
      simp only [handoff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, active] at ready <;>
      constructor <;> simp_all
  · rintro ⟨empty, live, waits, first, again⟩
    cases handoff : self.incarnation.retrans.first_handoff <;> simp_all

/-- The retransmission fields of an armed row. Only a segment put off anew starts the time of its first send, and ends
the wait between probes. -/
def armDeferredRetrans (self : conn.Conn B E) (now : U64) : conn.RetransLimits :=
  { self.incarnation.retrans with
    retry_since := match self.incarnation.retrans.first_handoff with
      | .None => now
      | .Deferred => self.incarnation.retrans.retry_since
    first_handoff := .Deferred
    probe_ms := match self.incarnation.retrans.first_handoff with
      | .None => 0#u64
      | .Deferred => self.incarnation.retrans.probe_ms
    probe_since := if zeroWindow self then now else self.incarnation.retrans.probe_since
    retransmissions := 0#u8
    r1_advised := false }

/-- The persist timer of an armed row: stopped, unless it has run out and the window is open. -/
def armDeferredPersist (self : conn.Conn B E) (now : U64) : U64 :=
  if zeroWindow self then seq.FAR
  else if self.incarnation.timers.persist.val ≤ now.val ∧ self.incarnation.timers.persist.val < seq.FAR.val then
    self.incarnation.timers.persist
  else seq.FAR

/-- The retransmission timer of an armed row: one RTO from `now` for a segment put off anew, unless a hold has it. -/
def armDeferredDeadline (self : conn.Conn B E) (now : U64) : U64 :=
  match self.incarnation.retrans.first_handoff with
  | .None => if self.incarnation.ecn.timer_hold then self.incarnation.timers.retransmit
    else core.num.U64.saturating_add now (rtoMs self)
  | .Deferred => self.incarnation.timers.retransmit

/-- The timers of an armed row, before the idle timer is armed again. -/
def armDeferredTimers (self : conn.Conn B E) (now : U64) : conn.Timers :=
  let timers := { self.incarnation.timers with
    persist := armDeferredPersist self now, retransmit := armDeferredDeadline self now }
  { timers with wake := wakeOf timers }

/-- The row whose timer or count `arm_deferred_first` started. -/
def armDeferredRow (self : conn.Conn B E) (now : U64) : conn.Conn B E :=
  rearmed { self with incarnation := { self.incarnation with
    retrans := armDeferredRetrans self now
    timers := armDeferredTimers self now } }

theorem armDeferredPersist_or (self : conn.Conn B E) (now : U64) :
    armDeferredPersist self now = self.incarnation.timers.persist ∨ armDeferredPersist self now = seq.FAR := by
  unfold armDeferredPersist
  split
  · exact .inr rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

/-- With the window closed the persist timer stops: the retransmission timer runs for the probes. -/
theorem armDeferredPersist_shut {self : conn.Conn B E} (now : U64) (shut : zeroWindow self = true) :
    armDeferredPersist self now = seq.FAR := ite_eq_left shut

/-- With the window open a persist timer that runs on is stopped. -/
theorem armDeferredPersist_open {self : conn.Conn B E} (now : U64) (opened : self.incarnation.send.window ≠ 0#u64) :
    armDeferredPersist self now = self.incarnation.timers.persist ∨
      (armDeferredPersist self now = seq.FAR ∧ now.val < self.incarnation.timers.persist.val) := by
  have running : self.incarnation.timers.persist.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
  unfold armDeferredPersist
  rw [ite_eq_right fun shut => opened (window_of_zeroWindow shut)]
  split
  · exact .inl rfl
  · by_cases stopped : self.incarnation.timers.persist = seq.FAR
    · exact .inl stopped.symm
    · have : self.incarnation.timers.persist.val ≠ seq.FAR.val := fun same => stopped (UScalar.eq_of_val_eq same)
      exact .inr ⟨rfl, by omega⟩

/-- A hold keeps the timer. -/
theorem armDeferredDeadline_held {self : conn.Conn B E} (now : U64) (held : self.incarnation.ecn.timer_hold = true) :
    armDeferredDeadline self now = self.incarnation.timers.retransmit := by
  unfold armDeferredDeadline
  split
  · exact ite_eq_left held
  · rfl

/-- What waits already keeps its timer. -/
theorem armDeferredDeadline_again {self : conn.Conn B E} (now : U64)
    (again : self.incarnation.retrans.first_handoff = .Deferred) :
    armDeferredDeadline self now = self.incarnation.timers.retransmit := by
  rw [armDeferredDeadline, again]

/-- The time of the first send starts for a segment put off anew. -/
theorem armDeferredRetrans_since_first {self : conn.Conn B E} (now : U64)
    (first : self.incarnation.retrans.first_handoff = .None) : (armDeferredRetrans self now).retry_since = now := by
  simp only [armDeferredRetrans, first]

/-- What waits already keeps the time of its first send. -/
theorem armDeferredRetrans_since_again {self : conn.Conn B E} (now : U64)
    (again : self.incarnation.retrans.first_handoff = .Deferred) :
    (armDeferredRetrans self now).retry_since = self.incarnation.retrans.retry_since := by
  simp only [armDeferredRetrans, again]

/-- No probe of the row waits for a next one. -/
theorem armDeferredRetrans_unprobed {self : conn.Conn B E} (now : U64)
    (unprobed : self.incarnation.retrans.first_handoff = .Deferred → self.incarnation.retrans.probe_ms = 0#u64) :
    (armDeferredRetrans self now).probe_ms = 0#u64 := by
  unfold armDeferredRetrans
  dsimp only
  split
  · rfl
  · next again => exact unprobed again

theorem armDeferredRetrans_since_le {self : conn.Conn B E} {now at_ : U64} (started : now.val ≤ at_.val)
    (since : self.incarnation.retrans.retry_since.val ≤ at_.val) :
    (armDeferredRetrans self now).retry_since.val ≤ at_.val := by
  unfold armDeferredRetrans
  dsimp only
  split
  · exact started
  · exact since

private theorem putOffCounted_started {self : conn.Conn B E} (now : U64)
    (first : self.incarnation.retrans.first_handoff = .None) :
    putOffCounted (putOffStarted self now) now = armDeferredRow self now := by
  unfold armDeferredRow armDeferredTimers armDeferredRetrans armDeferredDeadline
  rw [first]
  rfl

private theorem putOffCounted_again {self : conn.Conn B E} (now : U64)
    (again : self.incarnation.retrans.first_handoff = .Deferred) (shut : zeroWindow self = true) :
    putOffCounted self now = armDeferredRow self now := by
  unfold armDeferredRow armDeferredTimers armDeferredRetrans armDeferredDeadline armDeferredPersist putOffCounted
    putOffPersist
  simp only [shut, ↓reduceIte, again]

/-- The timer or the count starts for a row and a segment that are eligible, and for no other. -/
theorem arm_deferred_first_eq (self : conn.Conn B E) (plan : output.Plan) (now : U64) :
    output.Conn.arm_deferred_first iR iM eR eM self plan now =
      ok (if armDeferredEligible self plan then armDeferredRow self now else self) := by
  have waits : (if plan.seq = self.incarnation.send.una then do
        let bits ← lift (arrive.SYN ||| arrive.FIN)
        let has ← lift (plan.flags &&& bits)
        ok ((plan.text != 0#u64) || (has != 0#u8))
      else output.Conn.probing iR iM eR eM self) = ok (armDeferredFirstWaits self plan) := by
    unfold armDeferredFirstWaits
    split
    · simp only [lift, bind_ok]
    · exact probing_eq ..
  unfold output.Conn.arm_deferred_first armDeferredEligible
  by_cases empty : self.incarnation.send.max = self.incarnation.send.una
  swap
  · simp [empty]
  cases state : self.incarnation.state <;> cases handoff : self.incarnation.retrans.first_handoff <;>
    cases owed : self.incarnation.retrans.probe_owed <;>
    simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, decide_true,
      armDeferredActiveState, Bool.true_and, Bool.and_false, Bool.false_and, reduceCtorEq, decide_false] <;>
    simp only [← state, ← owed] <;>
    (refine (congrArg (Std.bind · _) waits).trans ?_
     simp only [bind_ok, start_put_off_eq, count_put_off_eq, shut_eq]
     split <;> rename_i ready <;> split <;> rename_i eligible <;>
       first
         | rfl
         | exact absurd ((Bool.and_assoc ..).symm.trans ready) eligible
         | exact absurd ((Bool.and_assoc ..).trans eligible) ready
         | exact congrArg ok (putOffCounted_started now handoff)
         | (simp only [Bool.and_eq_true] at eligible
            exact congrArg ok (putOffCounted_again now handoff eligible.2.1)))

/-- `arm_deferred_first` returns, with the row as it was or with its timer or its count started. -/
theorem arm_deferred_first_cases (self : conn.Conn B E) (plan : output.Plan) (now : U64) :
    ∃ armed, output.Conn.arm_deferred_first iR iM eR eM self plan now = ok armed ∧
      (armed = self ∨ ArmsDeferred self plan ∧ armed = armDeferredRow self now) := by
  refine ⟨_, arm_deferred_first_eq .., ?_⟩
  split
  · next ready => exact .inr ⟨armDeferredEligible_iff.mp ready, rfl⟩
  · exact .inl rfl

theorem arm_deferred_first_shape {self armed : conn.Conn B E} {plan : output.Plan} {now : U64}
    (run : output.Conn.arm_deferred_first iR iM eR eM self plan now = ok armed) :
    armed = self ∨ ArmsDeferred self plan ∧ armed = armDeferredRow self now := by
  obtain ⟨_, again, shape⟩ := arm_deferred_first_cases iR iM eR eM self plan now
  exact Library.ok_inj (again.symm.trans run) ▸ shape

end TcpEffect
