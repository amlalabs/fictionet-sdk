import FictionetInterfaceDatagramsCounted.route_end_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of reading where a source route ends

`route_end` steps from option to option, at most five steps for each octet of them. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_interface_datagrams.Counted

/-- An option ends behind its first octet. -/
theorem option_end_further {area : Slice U8} {«at» : Usize} (inside : «at».val < area.length) :
    ∀ next c, (option_end area «at»).run = ok (next, c) → «at».val < next.val := by
  intro next c run
  have ran := (option_end.erase area «at» next).2 ⟨c, run⟩
  unfold fictionet_interface_datagrams.option_end at ran
  obtain ⟨kind, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain rfl := Library.ok_inj ran
    exact inside
  split at ran
  · have := Counted.uscalar_add_ok ran
    scalar_tac
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨len, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain rfl := Library.ok_inj ran
    exact inside
  · have := Counted.uscalar_add_ok ran
    scalar_tac

theorem route_end_loop_rounds_le (options : Slice U8) («at» : Usize) :
    Bounded (route_end_loop options «at») (5 * (options.length - «at».val)) := by
  generalize hk : options.length - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [route_end_loop]
    dsimp only
    bound_ite
    · have IH : ∀ nxt, «at».val < nxt.val → Bounded (route_end_loop options nxt) (5 * (options.length - nxt.val)) :=
        fun nxt less => ih _ (by scalar_tac) nxt rfl
      have further := option_end_further (area := options) («at» := «at») (by scalar_tac)
      clear ih
      bound_done_split
    · bound_done

theorem route_end.work (options : Slice U8) : Bounded (route_end options) (5 * options.length + 1) := by
  unfold route_end
  bound_done

end fictionet_interface_datagrams.Counted
