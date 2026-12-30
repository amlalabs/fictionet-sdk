import Http1Engine.Effect.Http1.WireBound
import Http1Engine.Effect.Http1.CancelRequests
import Http1Engine.Effect.Http1.TransportFailed

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok usub_ok bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem cancelFront_free (front : Option (Wire B)) :
    frontCharge (cancelFront front) = 0 := by
  cases front with
  | none => rfl
  | some w => cases w <;> rfl

/-- The first part of the queue is still to be scanned. Anything put
back behind it is a control and costs no bytes. -/
private structure Scanning (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (todo : List (Wire B)) : Prop where
  free : frontCharge s.front = 0
  tail : ∃ done, QueueProofs.Holds s.wire (todo ++ done) ∧ queuedCharge done = 0

private theorem send_control {todo : List (Wire B)} {w : Wire B}
    (free : charge w = 0) (scan : Scanning s todo)
    (send : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    next.user = s.user ∧ Scanning next todo := by
  obtain ⟨front, done, held, empty⟩ := scan
  cases (send_iff aR aM cB hH kK cC s next w).mp send with
  | front _ _ same => subst next; exact And.intro rfl { free := free, tail := ⟨done, held, empty⟩ }
  | queued _ _ _ _ push same | overrun _ _ _ _ _ push same =>
    subst next
    rcases push_cases held push with added | rfl
    · rw [List.append_assoc] at added
      exact And.intro rfl { free := front, tail := ⟨_, added, by
        rw [queuedCharge_append, empty]; simp [queuedCharge, free]⟩ }
    · exact And.intro rfl { free := front, tail := ⟨done, held, empty⟩ }

private theorem scan_bound {left : Usize} (todo : List (Wire B))
    (size : left.val = todo.length) (scan : Scanning s todo)
    (run : rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left = ok next) :
    next.user = s.user ∧ ∃ ws, QueueProofs.Holds next.wire ws ∧
      frontCharge next.front + queuedCharge ws ≤ (0#usize).val := by
  induction todo generalizing s left with
  | nil =>
    obtain ⟨front, done, held, empty⟩ := scan
    have zero : left = 0#usize := by simp at size; scalar_tac
    rw [rules.Http1.cancel_requests_loop.eq_1, zero] at run
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at run
    subst next
    rw [List.nil_append] at held
    exact ⟨rfl, done, held, by rw [front, empty]; exact Nat.le_refl 0⟩
  | cons w todo ih =>
    obtain ⟨front, done, held, empty⟩ := scan
    obtain ⟨q, pop, kept⟩ := QueueProofs.pop_spec _ _ held
    rw [rules.Http1.cancel_requests_loop.eq_1] at run
    split at run
    · rw [pop, bind_ok, uncurry_apply_pair] at run
      obtain ⟨mid, moved, rest⟩ := bind_eq_ok.mp run
      obtain ⟨remaining, debit, later⟩ := bind_eq_ok.mp rest
      have smaller := (usub_ok debit).2
      have initial : Scanning { s with wire := q } todo := ⟨front, done, kept, empty⟩
      have turn : mid.user = s.user ∧ Scanning mid todo := by
        cases w with
        | Octets _ _ => obtain rfl := ok_eq_ok.mp moved; exact ⟨rfl, initial⟩
        | Finish =>
          have sent := send_control aR aM cB hH kK cC (w := .Finish) rfl initial moved
          exact sent
        | Close =>
          have sent := send_control aR aM cB hH kK cC (w := .Close) rfl initial moved
          exact sent
      obtain ⟨user, bound⟩ := ih (left := remaining)
        (by simp at size smaller; omega) turn.2 later
      exact ⟨user.trans turn.1, bound⟩
    · rename_i stopped
      simp at stopped size
      scalar_tac

theorem cancel_bound (held : WireBound s.front s.wire s.wire_octets)
    (run : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok next) :
    next.user = s.user ∧ WireBound next.front next.wire next.wire_octets := by
  obtain ⟨ws, items, _⟩ := held
  have scan : Scanning { s with front := cancelFront s.front } ws :=
    ⟨cancelFront_free _, [], by rw [List.append_nil]; exact items, rfl⟩
  cases (cancel_requests_iff aR aM cB hH kK cC s next).mp run with
  | kept _ loop front eq =>
    subst next
    have result := scan_bound aR aM cB hH kK cC ws items.1 scan loop
    obtain ⟨user, _, valid, cost⟩ := result
    exact And.intro user ⟨_, valid, cost, fun h => (front h).elim⟩
  | popped _ loop _ _ _ pop eq =>
    subst next
    obtain ⟨user, _, queued, cost⟩ := scan_bound aR aM cB hH kK cC ws items.1 scan loop
    obtain ⟨after, amount⟩ := pop_charge queued pop
    exact And.intro user ⟨_, after, amount.le.trans ((Nat.le_add_left _ _).trans cost), pop_front queued pop⟩

theorem drain_wire_returns {q : fictionet_core.queue.Queue (Wire B) WIRE}
    {left : Usize} {ws} (held : QueueProofs.Holds q ws) (size : left.val = ws.length) :
    ∃ q', rules.Http1.transport_failed_loop q left = ok q' ∧ QueueProofs.Holds q' [] := by
  induction ws generalizing q left with
  | nil =>
    have zero : left = 0#usize := by simp at size; scalar_tac
    rw [rules.Http1.transport_failed_loop.eq_1, zero]
    exact ⟨_, rfl, held⟩
  | cons w ws ih =>
    rw [List.length_cons] at size
    have nonempty : left ≠ 0#usize := by scalar_tac
    obtain ⟨mid, pop, rest⟩ := QueueProofs.pop_spec _ _ held
    obtain ⟨remaining, debit, _⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have smaller := (usub_ok debit).2
    obtain ⟨last, later, empty⟩ := ih (q := mid) (left := remaining) rest
      (by simp at smaller; omega)
    refine ⟨last, ?_, empty⟩
    rw [rules.Http1.transport_failed_loop.eq_1]
    have yes : (left != 0#usize) = true := by exact bne_iff_ne.mpr nonempty
    simp only [yes, ↓reduceIte, pop, debit, bind_ok, uncurry_apply_pair, later]

theorem drain_wire {q q' : fictionet_core.queue.Queue (Wire B) WIRE}
    {left : Usize} {ws} (held : QueueProofs.Holds q ws) (size : left.val = ws.length)
    (run : rules.Http1.transport_failed_loop q left = ok q') :
    QueueProofs.Holds q' [] := by
  obtain ⟨_, finish, empty⟩ := drain_wire_returns held size
  exact Result.ok_injective (finish.symm.trans run) ▸ empty

end Http1EnginePorts
