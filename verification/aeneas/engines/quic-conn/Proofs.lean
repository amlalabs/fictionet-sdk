import FictionetEngines
import Spec

open Aeneas Aeneas.Std Result
open fictionet_engines.quic_conn.state

namespace QuicProofs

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

def abstractMessage : Signal → QuicSpec.Message
  | .Complete => .tlsComplete
  | .Confirm => .handshakeDone
  | .Close => .localClose
  | .PeerClose => .peerClose
  | .Expire => .timeout

def abstractRole (server : Bool) : QuicSpec.Role :=
  if server then .server else .client

/-- Every translated phase transition terminates and refines the independent
RFC transition relation, for both roles and every input and phase. -/
theorem transition_refines (s : State) (m : Signal) (server : Bool) :
    ∃ t, transition s m server = ok t ∧
      QuicSpec.Step (abstractRole server) (abstractState s)
        (abstractMessage m) (abstractState t) := by
  cases s <;> cases m <;> cases server <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp only [abstractState, abstractMessage, abstractRole, Bool.false_eq_true,
      ite_false, ite_true] <;>
    solve
    | exact .completeClient
    | exact .completeServer
    | exact .confirm
    | apply QuicSpec.Step.close; simp
    | apply QuicSpec.Step.peerClose; simp
    | exact .expireClosing
    | exact .expireDraining
    | exact .closed
    | apply QuicSpec.Step.closing; simp
    | apply QuicSpec.Step.draining; simp
    | apply QuicSpec.Step.unchanged <;> simp

theorem send_gate (s : State) :
    sending s = ok true ↔ QuicSpec.CanSend (abstractState s) := by
  cases s <;> simp [sending, abstractState, QuicSpec.CanSend]

theorem delivery_gate (s : State) :
    receiving s = ok true ↔ QuicSpec.CanDeliver (abstractState s) := by
  cases s <;> simp [receiving, abstractState, QuicSpec.CanDeliver]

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
  | next : SpecRun s t → QuicSpec.Step role t message u → SpecRun s u

theorem histories_refine (run : Run s t) : SpecRun (abstractState s) (abstractState t) := by
  induction run with
  | initial => exact .initial
  | next _ edge ih =>
      obtain ⟨u, step, allowed⟩ := transition_refines _ _ _
      rw [edge] at step
      simp only [ok.injEq] at step
      rw [← step] at allowed
      exact .next ih allowed

/-- A deliberate packet-number-reuse control violates the independent trace
property even when the two packets occupy the same space and key generation. -/
theorem reuse_control (s : QuicSpec.Space) (number : Nat) :
    ¬ QuicSpec.NoNumberReuse [(s, number), (s, number)] := by
  simp [QuicSpec.NoNumberReuse]

end QuicProofs
