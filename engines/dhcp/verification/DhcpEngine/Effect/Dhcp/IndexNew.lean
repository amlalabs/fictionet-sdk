import FictionetProtoDhcp.Groups.dhcp_Index
import FictionetProtoDhcp.Groups.dhcp_Index_new

/-! # `dhcp::Index::new`, the one place proofs read it

Form: one lemma that the call answers (`index_new_ok`); no proof reads the
empty index's tables.

`Index::new` makes the empty option index the codec fills while it reads a
message. `index_new_ok` is the only proof that unfolds `dhcp.Index.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The effect lemma of `dhcp::Index::new`: it answers. -/
theorem index_new_ok : ∃ i, dhcp.Index.new = ok i := by
  unfold dhcp.Index.new
  exact ⟨_, rfl⟩

end DhcpEffect
