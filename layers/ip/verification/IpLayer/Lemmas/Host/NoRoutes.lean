import IpLayer.Lemmas.Wire
import IpLayer.Lemmas.Host.TakenSource4
import Ip.Facts.Routing

/-! # No static route: `any_ip` takes no address

The proved host holds no static route (`IpInv0.routes4Empty`, `routes6Empty`),
so `any_ip_ours4` and `any_ip_ours6` take no address, whether `any_ip` is on or
off. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerNoRoutes
variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem lookup4_none (table : Slice routes.Route4) (a : U32) (now : U64) :
    routes.lookup4 table 0#usize a now = ok none := by
  have limit : (if (0#usize : Usize) < Slice.len table then ok (0#usize : Usize)
      else ok (Slice.len table)) = ok 0#usize := by
    split
    · rfl
    · exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  unfold routes.lookup4
  simp only [limit, bind_ok]
  rw [routes.lookup4_loop]
  simp

theorem lookup6_none (table : Slice routes.Route6) (a : U128) (now : U64) :
    routes.lookup6 table 0#usize a now = ok none := by
  have limit : (if (0#usize : Usize) < Slice.len table then ok (0#usize : Usize)
      else ok (Slice.len table)) = ok 0#usize := by
    split
    · rfl
    · exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))
  unfold routes.lookup6
  simp only [limit, bind_ok]
  rw [routes.lookup6_loop]
  simp

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem any_ip_ours4_noRoutes (laws : MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes4_len = 0#usize) (a : U32) : v4.Host.any_ip_ours4 mem h a = ok false := by
  obtain ⟨table, _, read, _⟩ := laws.lawR4 h.routes4
  have total : ∃ b, routes.is_unicast4 a = ok b := by
    have spec : routes.is_unicast4 a ⦃ _ => True ⦄ := by
      unfold routes.is_unicast4
      step*
    cases run : routes.is_unicast4 a <;> simp_all
  obtain ⟨b, unicast⟩ := total
  unfold v4.Host.any_ip_ours4
  rw [unicast, read, empty]
  simp only [bind_ok, lookup4_none]
  split <;> first | rfl | (split <;> rfl)

theorem any_ip_ours6_noRoutes (laws : MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes6_len = 0#usize) (a : U128) : v6.Host.any_ip_ours6 mem h a = ok false := by
  obtain ⟨table, _, read, _⟩ := laws.lawR6 h.routes6
  have total : ∃ b, routes.is_unicast6 a = ok b := by
    have spec : routes.is_unicast6 a ⦃ _ => True ⦄ := by
      unfold routes.is_unicast6
      step*
    cases run : routes.is_unicast6 a <;> simp_all
  obtain ⟨b, unicast⟩ := total
  unfold v6.Host.any_ip_ours6
  rw [unicast, read, empty]
  simp only [bind_ok, lookup6_none]
  split <;> first | rfl | (split <;> rfl)

/-- With no static route no address is only taken in. -/
theorem ownSource4_noRoutes (laws : MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes4_len = 0#usize) (src : U32) : IpLayerHost.OwnSource4 mem h src :=
  ⟨false, any_ip_ours4_noRoutes laws empty src, fun no => Bool.noConfusion no⟩

end IpLayerNoRoutes
