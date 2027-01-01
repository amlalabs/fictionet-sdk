import FictionetLayerLink

/-! # `emptied`, the one place proofs read it

`emptied n` is a place with nothing in it but the failed resolution the place
of `n` remembers (`emptiedRow`). `failedRow n hold` is the place of `n` after
its resolution failed: emptied, and remembering that failure until `hold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- A place with nothing in it but the failed resolution the place of `n` remembers. -/
def emptiedRow (n : Neighbour) : Neighbour :=
  { kept := .Empty, address := 0#u32, link := Array.repeat 6#usize 0#u8, «until» := 0#u64
    updated := 0#u64, changed := 0#u64, confirmed := false, sent := 0#u8, want := .No, asked := .Never, origin := .Peer, failed := n.failed }

/-- The place of `n` once its resolution failed, which it remembers until `hold`. -/
def failedRow (n : Neighbour) (hold : U64) : Neighbour :=
  emptiedRow { n with failed := { address := n.address, «until» := hold } }

@[simp] theorem emptiedRow_kept (n : Neighbour) : (emptiedRow n).kept = .Empty := rfl
@[simp] theorem emptiedRow_failed (n : Neighbour) : (emptiedRow n).failed = n.failed := rfl
@[simp] theorem failedRow_kept (n : Neighbour) (hold : U64) : (failedRow n hold).kept = .Empty := rfl
@[simp] theorem failedRow_failed (n : Neighbour) (hold : U64) :
    (failedRow n hold).failed = { address := n.address, «until» := hold } := rfl

theorem emptied_eq (n : Neighbour) : emptied n = ok (emptiedRow n) := by
  unfold emptied NO_NEIGHBOUR
  rfl

end LinkEffect
