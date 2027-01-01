import DnsWork.Names.Ends
import DnsEngine.Effect.Zones.Labels
import FictionetEngineDnsCounted.zones_labels_loop
import CoreProofs.Lemmas.CountedBound

/-! # The work of `labels`

One step a label, and a label is at least two octets. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem zones.labels_loop_rounds_le {x : Slice U8} {m : Nat} (here count : Usize) (ends : Ends x here.val m) :
    Bounded (zones.labels_loop x here count) (m / 2 + 1) := by
  induction m using Nat.strong_induction_on generalizing here count with
  | _ m ih =>
  rw [zones.labels_loop]
  bound_ite
  · rename_i inside
    obtain ⟨tag, -, read, after⟩ := ends.turn inside
    have wide : Std.lift (UScalar.cast .Usize tag) = ok (UScalar.cast .Usize tag) := rfl
    have go (nonzero : ¬ tag = 0#u8) (next count : Usize) (is : next.val = here.val + tag.val + 1) :
        Bounded (zones.labels_loop x next count) (m / 2) := by
      obtain ⟨m', same, rest⟩ := after nonzero
      exact (ih m' (by omega) next count (rest next is)).mono (by scalar_tac)
    clear ih
    bound_done
  · bound_done

counted_work zones.labels {m : Nat} (ends : Ends x a.val m)

end fictionet_engine_dns.Counted

namespace DnsWork

open fictionet_engine_dns

/-- A name has at most one label for each two octets. -/
theorem labels_le {x : Slice U8} {a r : Usize} {m : Nat} (ends : Ends x a.val m) (run : zones.labels x a = ok r) : 2 * r.val ≤ m := by
  suffices walk : ∀ {here count r : Usize} {m : Nat}, Ends x here.val m → DnsEffect.Zones.Labels x here count r → 2 * r.val ≤ 2 * count.val + m by
    simpa using walk ends ((DnsEffect.Zones.labels_effect x a r).mp run)
  intro here count r m ends labels
  induction labels generalizing m with
  | past | root => omega
  | label read nonzero skip counted _ ih =>
    obtain ⟨m', same, rest⟩ := ends.next read nonzero
    have := ih (skip ▸ rest)
    scalar_tac

end DnsWork
