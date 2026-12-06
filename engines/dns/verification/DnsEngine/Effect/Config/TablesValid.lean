import FictionetEngineDns
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Foreign
import DnsEngine.Effect.Table.OnPort

/-! # `Config::tables_valid`, the one place proofs read it

`Config::tables_valid` holds when no live source has port `0` and every live
source's address is one of the live unicast addresses (no source is
`Foreign`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Config

open DnsEffect.Table

variable {P X : Usize}

/-- A live source with port `0`. -/
def zeroPort (c : Config P X) : Bool :=
  (live c.sources c.source_count).any (fun e => decide (e.port = 0#u16))

/-- A live source whose address is none of the live unicast addresses, for an
`Address::is_of` that answers `isOf`. -/
def foreignSource (c : Config P X) (isOf : Address → Endpoint → Bool) : Bool :=
  (live c.sources c.source_count).any (fun e => !(live c.unicast c.unicast_count).any (isOf · e))

/-- The effect of `Config::tables_valid`, for an `Address::is_of` that answers
`isOf` on the live unicast addresses and live sources. -/
theorem tables_valid_eq (c : Config P X) (isOf : Address → Endpoint → Bool)
    (h : ∀ e ∈ live c.sources c.source_count, ∀ a ∈ live c.unicast c.unicast_count,
      Address.is_of a e = ok (isOf a e)) :
    Config.tables_valid c = ok (!zeroPort c && !foreignSource c isOf) := by
  unfold Config.tables_valid
  rw [any_eq _ _ _ _ (fun e => decide (e.port = 0#u16)) (fun e _ => onPort_test 0#u16 e), bind_ok]
  unfold zeroPort
  cases (live c.sources c.source_count).any (fun e => decide (e.port = 0#u16)) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [any_eq _ _ _ _ (fun e => !(live c.unicast c.unicast_count).any (isOf · e))
      (fun e he => foreign_test _ e (isOf · e) (fun a ha => h e he a ha)), bind_ok]
    unfold foreignSource
    cases (live c.sources c.source_count).any
      (fun e => !(live c.unicast c.unicast_count).any (isOf · e)) <;> rfl

end DnsEffect.Config
