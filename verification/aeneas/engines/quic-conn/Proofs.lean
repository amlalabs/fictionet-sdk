import FictionetEngines
import Spec

open Aeneas Aeneas.Std Result
open fictionet_engines.quic_conn.state

namespace QuicProofs

namespace Projection
open QuicSpec

private theorem completion_projection (context : Machine) (parameters : Parameters)
    (role : Role) (phase next : QuicSpec.State) :
    (∃ before after out, before.role = role ∧ before.phase = phase ∧
      Step before (.complete true true) out after ∧ after.phase = next) ↔
    phase = .handshaking ∧
      ((role = .client ∧ next = .active) ∨ (role = .server ∧ next = .confirmed)) := by
  constructor
  · rintro ⟨before, after, out, roleEq, phaseEq, edge, afterEq⟩
    cases edge <;> simp_all [discard]
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · let before := { context with
        role := .client
        phase := .handshaking
        parameters := some parameters
        writeKeys := fun _ => true }
      exact ⟨before, _, _, rfl, rfl,
        .completeClient rfl rfl ⟨parameters, rfl⟩ ⟨rfl, rfl⟩, rfl⟩
    · let before := { context with
        role := .server
        phase := .handshaking
        parameters := some parameters
        writeKeys := fun _ => true }
      exact ⟨before, _, _, rfl, rfl,
        .completeServer rfl rfl ⟨parameters, rfl⟩ ⟨rfl, rfl⟩, rfl⟩


private theorem confirmation_projection (context : Machine) (role : Role) (phase next : QuicSpec.State) :
    (∃ before after out, before.role = role ∧ before.phase = phase ∧
      FrameStep before .application .handshakeDone out after ∧ after.phase = next) ↔
    role = .client ∧ (phase = .active ∨ phase = .confirmed) ∧ next = .confirmed := by
  constructor
  · rintro ⟨before, after, out, roleEq, phaseEq, edge, afterEq⟩
    cases edge <;> simp_all [discard]
  · rintro ⟨rfl, complete, rfl⟩
    let before := { context with role := .client, phase := phase }
    exact ⟨before, _, _, rfl, rfl, .handshakeDone rfl rfl complete, rfl⟩

private theorem close_projection (context : Machine) (role : Role) (phase next : QuicSpec.State) :
    (∃ before after error out, before.role = role ∧ before.phase = phase ∧
      Step before (.close error) out after ∧ after.phase = next) ↔
    Live phase ∧ next = .closing := by
  constructor
  · rintro ⟨before, after, error, out, roleEq, phaseEq, edge, afterEq⟩
    cases edge <;> simp_all [closing]
  · rintro ⟨live, rfl⟩
    let before := { context with
      role := role
      phase := phase
      closingPeriod := 3 * context.pto }
    exact ⟨before, _, .internal, _, rfl, rfl,
      .close live (Nat.le_refl _) (by decide), rfl⟩

private theorem peer_close_projection (context : Machine) (role : Role) (phase next : QuicSpec.State) :
    (∃ before after error out, before.phase ≠ .closed ∧
      before.role = role ∧ before.phase = phase ∧
      FrameStep before .application (.transportClose error) out after ∧ after.phase = next) ↔
    phase ≠ .closed ∧ next = .draining := by
  constructor
  · rintro ⟨before, after, error, out, retained, roleEq, phaseEq, edge, afterEq⟩
    cases edge <;> simp_all [draining]
  · rintro ⟨retained, rfl⟩
    let before := { context with role := role, phase := phase }
    exact ⟨before, _, .internal, _, retained, rfl, rfl, .transportClose, rfl⟩

private theorem expiry_projection (context : Machine) (role : Role) (phase next : QuicSpec.State) :
    (∃ before after now deadline out, before.role = role ∧ before.phase = phase ∧
      Retiring before.phase ∧ before.closeDeadline = some deadline ∧ deadline ≤ now ∧
      Step before (.clock now) out after ∧ after.phase = next) ↔
    Retiring phase ∧ next = .closed := by
  constructor
  · rintro ⟨before, after, now, deadline, out, roleEq, phaseEq, retiring, dueAt, due, edge, afterEq⟩
    have closed := expired_clock edge retiring dueAt due
    simp_all
  · rintro ⟨retiring, rfl⟩
    let before := { context with
      role := role
      phase := phase
      closeDeadline := some context.now }
    exact ⟨before, _, context.now, context.now, _, rfl, rfl, retiring, rfl,
      Nat.le_refl _, .expire retiring rfl (Nat.le_max_left _ _), rfl⟩

end Projection

private theorem result_value {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

def abstractState : State → QuicSpec.State
  | .Handshaking => .handshaking
  | .Active => .active
  | .Confirmed => .confirmed
  | .Closing => .closing
  | .Draining => .draining
  | .Closed => .closed

def abstractMessage (role : QuicSpec.Role) (phase : QuicSpec.State)
    (message : Signal) (next : QuicSpec.State) : Prop :=
  match message with
  | .Complete =>
      ∃ before after out, before.role = role ∧ before.phase = phase ∧
        QuicSpec.Step before (.complete true true) out after ∧ after.phase = next
  | .Confirm =>
      ∃ before after out, before.role = role ∧ before.phase = phase ∧
        QuicSpec.FrameStep before .application .handshakeDone out after ∧ after.phase = next
  | .Close =>
      ∃ before after error out, before.role = role ∧ before.phase = phase ∧
        QuicSpec.Step before (.close error) out after ∧ after.phase = next
  | .PeerClose =>
      ∃ before after error out, before.phase ≠ .closed ∧ before.role = role ∧
        before.phase = phase ∧
        QuicSpec.FrameStep before .application (.transportClose error) out after ∧
        after.phase = next
  | .Expire =>
      ∃ before after now deadline out, before.role = role ∧ before.phase = phase ∧
        QuicSpec.Retiring before.phase ∧ before.closeDeadline = some deadline ∧
        deadline ≤ now ∧ QuicSpec.Step before (.clock now) out after ∧ after.phase = next

def abstractRole (server : Bool) : QuicSpec.Role :=
  if server then .server else .client

/-- Phase changes project the RFC machine and frame operations. A signal
without any changing RFC edge preserves the phase. -/
theorem transition_refines (context : QuicSpec.Machine) (parameters : QuicSpec.Parameters)
    (s : State) (m : Signal) (server : Bool) :
    ∃ t, transition s m server = ok t ∧
      (abstractMessage (abstractRole server) (abstractState s) m (abstractState t) ∨
        (t = s ∧ ∀ next, abstractMessage (abstractRole server) (abstractState s) m next →
          next = abstractState s)) := by
  cases s <;> cases m <;> cases server <;> refine ⟨_, rfl, ?_⟩ <;>
    simp [abstractState, abstractRole, abstractMessage,
      Projection.completion_projection context parameters,
      Projection.confirmation_projection context,
      Projection.close_projection context, Projection.peer_close_projection context,
      Projection.expiry_projection context, QuicSpec.Live, QuicSpec.Retiring]

theorem send_gate (s : State) :
    sending s = ok true ↔ (QuicSpec.Live (abstractState s) ∨ abstractState s = .closing) := by
  cases s <;> simp [sending, abstractState, QuicSpec.Live]

theorem delivery_gate (s : State) :
    receiving s = ok true ↔ QuicSpec.Live (abstractState s) := by
  cases s <;> simp [receiving, abstractState, QuicSpec.Live]

theorem draining_is_silent : sending .Draining = ok false := by simp [sending]

theorem closed_is_permanent (m : Signal) (server : Bool) :
    transition .Closed m server = ok .Closed := by rfl

theorem overlap_keeps_first_byte (old incoming : U8) :
    accept_byte true old incoming = ok old := by rfl

theorem new_byte_is_preserved (old incoming : U8) :
    accept_byte false old incoming = ok incoming := by rfl

/-- Every reservation either advances to a strictly larger number or refuses
an exhausted space. It cannot panic or wrap a machine word. -/
theorem reservation_total (n : U64) :
    ∃ result, reserve n = ok result ∧
      match result with
      | some (number, next) => number = n ∧ next.val = n.val + 1 ∧ n.val < 2^62
      | none => 2^62 ≤ n.val := by
  unfold reserve
  split
  · rename_i room
    obtain ⟨next, step, value⟩ := result_value (U64.add_spec (x := n) (y := 1#u64) (by scalar_tac))
    refine ⟨some (n, next), ?_, rfl, ?_, ?_⟩
    · simp [step]
    · simpa using value
    · scalar_tac
  · refine ⟨none, rfl, ?_⟩
    scalar_tac

theorem reservations_increase (a b c d : U64)
    (first : reserve a = ok (some (b, c)))
    (second : reserve c = ok (some (d, e))) : b.val < d.val := by
  obtain ⟨r, h, property⟩ := reservation_total a
  rw [first] at h
  simp only [ok.injEq] at h
  subst r
  simp only at property
  obtain ⟨r, h, nextProperty⟩ := reservation_total c
  rw [second] at h
  simp only [ok.injEq] at h
  subst r
  simp only at nextProperty
  obtain ⟨rfl, hc, _⟩ := property
  obtain ⟨rfl, _, _⟩ := nextProperty
  omega

inductive Reservations : U64 → List U64 → U64 → Prop where
  | empty : Reservations n [] n
  | next : reserve n = ok (some (number, after)) → Reservations after rest last →
      Reservations n (number :: rest) last

theorem reservation_cursor_monotone (run : Reservations start numbers last) :
    start.val ≤ last.val := by
  induction run with
  | empty => omega
  | next edge _ ih =>
      obtain ⟨r, h, property⟩ := reservation_total _
      rw [edge] at h
      simp only [ok.injEq] at h
      subst r
      simp only at property
      obtain ⟨rfl, advance, _⟩ := property
      omega

/-- Arbitrary finite runs of the translated allocator are strictly increasing.
Key changes do not form part of this run and cannot reset its cursor. -/
theorem reservation_history (run : Reservations start numbers last) :
    numbers.Pairwise (fun a b => a.val < b.val) ∧
    (∀ n ∈ numbers, start.val ≤ n.val ∧ n.val < last.val) := by
  induction run with
  | empty => simp
  | @next n number after rest last edge tail ih =>
      obtain ⟨r, h, property⟩ := reservation_total n
      rw [edge] at h
      simp only [ok.injEq] at h
      subst r
      simp only at property
      obtain ⟨rfl, advance, _⟩ := property
      obtain ⟨pairwise, bounds⟩ := ih
      constructor
      · apply List.pairwise_cons.mpr
        constructor
        · intro item member
          have := bounds item member
          omega
        · exact pairwise
      · intro item member
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · constructor
          · omega
          · have := reservation_cursor_monotone tail
            omega
        · have := bounds item member
          omega

theorem reservation_history_no_reuse (run : Reservations start numbers last) :
    numbers.Pairwise (· ≠ ·) := by
  apply (reservation_history run).1.imp
  intro a b less equal
  subst b
  omega

theorem reservation_refines (n number next : U64)
    (step : reserve n = ok (some (number, next))) :
    QuicSpec.Reserve n.val number.val next.val := by
  obtain ⟨r, h, property⟩ := reservation_total n
  rw [step] at h
  simp only [ok.injEq] at h
  subst r
  simp only at property
  obtain ⟨rfl, advance, room⟩ := property
  rw [advance]
  exact .next room

/-- Successful delivery advances exactly one position, only for a present byte
strictly below the receive limit. -/
theorem delivery_advances (cursor limit next : Usize) (present : Bool)
    (step : deliver cursor limit present = ok (some next)) :
    present = true ∧ cursor.val < limit.val ∧ next.val = cursor.val + 1 := by
  have checked := Usize.checked_add_bv_spec cursor 1#usize
  unfold deliver at step
  split at step <;> simp_all
  split at step <;> simp_all

inductive Run : State → State → Prop where
  | initial : Run s s
  | next : Run s t → transition t message server = ok u → Run s u

inductive SpecRun : QuicSpec.State → QuicSpec.State → Prop where
  | initial : SpecRun s s
  | next : SpecRun s t →
      (abstractMessage role t message u ∨
        (u = t ∧ ∀ next, abstractMessage role t message next → next = t)) → SpecRun s u

theorem histories_refine (context : QuicSpec.Machine) (parameters : QuicSpec.Parameters)
    (run : Run s t) : SpecRun (abstractState s) (abstractState t) := by
  induction run with
  | initial => exact .initial
  | next _ edge ih =>
      obtain ⟨u, step, allowed⟩ := transition_refines context parameters _ _ _
      rw [edge] at step
      simp only [ok.injEq] at step
      rw [← step] at allowed
      rcases allowed with changed | ⟨same, unchanged⟩
      · exact .next ih (Or.inl changed)
      · exact .next ih (Or.inr ⟨congrArg abstractState same, unchanged⟩)

/-- Repeating a number in one space contradicts the RFC run's strict order. -/
theorem reuse_control (run : QuicSpec.Run) (first second : Nat) (space : QuicSpec.Space)
    (number bytes otherBytes : Nat) (frames otherFrames : List QuicSpec.Frame)
    (order : first < second)
    (firstEvent : run.event first = .send space bytes frames)
    (firstSent : QuicSpec.Effect.transmit space number bytes frames ∈ run.output first)
    (secondEvent : run.event second = .send space otherBytes otherFrames)
    (secondSent : QuicSpec.Effect.transmit space number otherBytes otherFrames ∈ run.output second) :
    False := by
  exact (Nat.lt_irrefl number)
    (QuicSpec.no_number_reuse run order firstEvent firstSent secondEvent secondSent)

#print axioms transition_refines
#print axioms histories_refine
#print axioms reservation_history_no_reuse
#print axioms reuse_control

end QuicProofs

