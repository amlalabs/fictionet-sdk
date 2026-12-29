import FictionetEngineDns
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Foreign
import DnsEngine.Effect.Table.OnPort

/-! # `Config::tables_valid`, the one place proofs read it

`Config::tables_valid` holds when no live source has port `0` and every live
source's address is one of the live unicast addresses. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Config

open DnsEffect.Table

theorem tables_valid_eq {P X : Usize} (c : Config P X) :
    Config.tables_valid c = ok (decide (∀ e ∈ live c.sources c.source_count,
      0 < e.port.val ∧ e.address ∈ live c.unicast c.unicast_count)) := by
  have zero : ∀ p : U16, p = 0#u16 ↔ ¬ 0 < p.val := fun p => by scalar_tac
  unfold Config.tables_valid
  rw [any_eq _ _ _ _ (fun e => decide (e.port = 0#u16)) (fun e _ => onPort_test 0#u16 e), bind_ok,
    any_eq _ _ _ _ (fun e => decide (e.address ∉ live c.unicast c.unicast_count))
      (fun e _ => foreign_test _ e), bind_ok]
  split <;> rename_i port <;> refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  · obtain ⟨e, live, none⟩ := List.any_eq_true.mp port
    simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff]
    exact fun all => (zero e.port).mp (of_decide_eq_true none) (all e live).1
  · simp only [List.any_eq_true, not_exists, not_and, decide_eq_true_eq, zero, not_not] at port
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_not]
    exact ⟨fun own e live => ⟨port e live, own e live⟩, fun all e live => (all e live).2⟩

end DnsEffect.Config
