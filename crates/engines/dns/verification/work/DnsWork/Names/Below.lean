import DnsWork.Names.Labels
import DnsWork.Names.SameName
import DnsWork.Names.Skip
import FictionetEngineDnsCounted.responder_names_strictly_below

/-! # The work of `below` and `strictly_below`

The labels of both names are counted, the first name's extra labels passed, and the rest compared. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

/-- `below` on a name that ends within `m` octets and one that ends within `m'`. -/
theorem zones.below.work {x y : Slice U8} {a b : Usize} {m m' : Nat} (ends : Ends x a.val m) (ends' : Ends y b.val m') :
    Bounded (zones.below x a y b) ((3 * m + 11 * m') / 2 + 8) := by
  have few (r : Usize) (c : Nat) (run : (zones.labels x a).run = ok (r, c)) : 2 * r.val ≤ m :=
    labels_le ends ((zones.labels.erase x a r).mpr ⟨c, run⟩)
  unfold zones.below
  bound_done

counted_work responder.names.strictly_below {m : Nat} (ends : Ends x a.val m) (ends' : Ends y b.val m)

end fictionet_engine_dns.Counted
