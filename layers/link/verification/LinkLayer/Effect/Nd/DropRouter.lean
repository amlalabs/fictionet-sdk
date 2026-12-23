import FictionetLayerLink
import Library

/-! # `nd.Nd.drop_router`: the next hops kept through a router are cleared -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `DropRouter mem n router n'`: `drop_router` on `n` leaves `n'`. -/
inductive DropRouter (n : nd.Nd M A N O N6 R6 D6 Ow OU) (router : U128) : nd.Nd M A N O N6 R6 D6 Ow OU → Prop
  /-- Address zero names no router. -/
  | none (zero : router = 0#u128) : DropRouter n router n
  /-- The loop clears the destinations sent through `router`. -/
  | cleared {rows rows' : Slice nd.Dest6} {back : Slice nd.Dest6 → D6} (some : router ≠ 0#u128)
      (read : mem.coreconvertAsMutSelf_Destinations6SliceDest6Inst.as_mut n.dests = ok (rows, back))
      (clear : nd.Nd.drop_router_loop router 0#usize rows = ok rows') :
      DropRouter n router { n with dests := back rows' }

theorem drop_router_effect (n : nd.Nd M A N O N6 R6 D6 Ow OU) (router : U128) (n' : nd.Nd M A N O N6 R6 D6 Ow OU) :
    nd.Nd.drop_router mem n router = ok n' ↔ DropRouter mem n router n' := by
  unfold nd.Nd.drop_router
  constructor
  · intro run
    by_cases zero : router = 0#u128
    · rw [ite_eq_left zero] at run
      obtain rfl := Library.ok_inj run
      exact .none zero
    · rw [ite_eq_right zero] at run
      obtain ⟨⟨rows, back⟩, read, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨rows', clear, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      exact .cleared zero read clear
  · intro effect
    cases effect with
    | none zero => rw [ite_eq_left zero]
    | cleared some read clear =>
      rw [ite_eq_right some, read, Std.bind_ok, Std.uncurry_apply_pair, clear, Std.bind_ok]

/-- Only the destinations change. -/
theorem drop_router_frame {n n' : nd.Nd M A N O N6 R6 D6 Ow OU} {router : U128}
    (run : nd.Nd.drop_router mem n router = ok n') : n' = { n with dests := n'.dests } := by
  cases (drop_router_effect mem n router n').mp run <;> rfl

end LinkEffect
