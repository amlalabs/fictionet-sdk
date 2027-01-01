import DnsWork.Names.Ends
import FictionetEngineDnsCounted.zones_name_end_loop
import CoreProofs.Lemmas.CountedBound

/-! # The work of `name_end`

One step a label, and a label is at least two octets. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem zones.name_end_loop_rounds_le {x : Slice U8} {m : Nat} (here : Usize) (ends : Ends x here.val m) :
    Bounded (zones.name_end_loop x here) (m / 2 + 1) := by
  induction m using Nat.strong_induction_on generalizing here with
  | _ m ih =>
  rw [zones.name_end_loop]
  bound_ite
  · rename_i inside
    obtain ⟨tag, -, read, after⟩ := ends.turn inside
    have wide : Std.lift (UScalar.cast .Usize tag) = ok (UScalar.cast .Usize tag) := rfl
    have go (nonzero : ¬ tag = 0#u8) (next : Usize) (is : next.val = here.val + tag.val + 1) : Bounded (zones.name_end_loop x next) (m / 2) := by
      obtain ⟨m', same, rest⟩ := after nonzero
      exact (ih m' (by omega) next (rest next is)).mono (by scalar_tac)
    clear ih
    bound_done
  · bound_done

counted_work zones.name_end {m : Nat} (ends : Ends x a.val m)

end fictionet_engine_dns.Counted
