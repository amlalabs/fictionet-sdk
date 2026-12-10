import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # `Link::report` on a link that holds no IPv6 address

`Link::report` answers what became of an address IP installed: assigned,
a duplicate, or nothing while it is tested or not held. A link whose
address table is empty holds none, so it answers nothing for every
address (`report_none_of_empty`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkEffect

/-- `report` on a link with no IPv6 address answers `None`. -/
theorem report_none_of_empty {s : ArrayLink} (address : U128) (empty : s.nd.own_len = 0#usize) :
    discovery.Link.report Mem s address = ok none := by
  obtain ⟨idx, post⟩ := LinkLayerNdCore.own_place_spec s.nd address (by rw [empty]; scalar_tac)
  have at0 : idx = s.nd.own_len := by
    have le := post.le
    rw [empty] at le ⊢
    apply UScalar.eq_of_val_eq
    scalar_tac
  unfold discovery.Link.report
  rw [post.run, Std.bind_ok, ite_eq_left at0]

end LinkEffect
