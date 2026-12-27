import IpLayer.Lemmas.Wire
import IpLayer.Lemmas.Host.TakenSource4
import IpLayer.Top.Routes.Lookup4Loop

/-! # No static route: a host may use every source

The proved host holds no static route (`IpInv0.routes4Empty`), so `any_ip`
takes no address in, whether it is on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerRoutes
set_option autoImplicit false

namespace IpLayerNoRoutes
variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem lookup4_none (table : Slice routes.Route4) (first : Usize) (a : U32) (now : U64) :
    routes.lookup4 table 0#usize first a now = ok none := by
  obtain ⟨found, run, longest⟩ := lookup4_rfc table 0#usize first a now
  cases found with
  | none => exact run
  | some gateway => obtain ⟨_, inside, _⟩ := longest; simp at inside

theorem any_ip_ours4_noRoutes (laws : MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes4_len = 0#usize) (a : U32) : v4.Host.any_ip_ours4 mem h a = ok false := by
  obtain ⟨table, _, read, _⟩ := laws.lawR4 h.routes4
  obtain ⟨b, unicast, _⟩ := Library.ok_of_spec (is_unicast4_spec a)
  rw [IpEffect.any_ip_ours4_answers mem (own := fun _ => false) unicast read
    (by rw [empty]; exact lookup4_none table h.default4 a h.now) (by simp)]
  simp

theorem lookup6_none (table : Slice routes.Route6) (first : Usize) (a : U128) (now : U64) :
    routes.lookup6 table 0#usize first a now = ok none := by
  obtain ⟨found, run, longest⟩ := lookup6_rfc table 0#usize first a now
  cases found with
  | none => exact run
  | some gateway => obtain ⟨_, inside, _⟩ := longest; simp at inside

theorem any_ip_ours6_noRoutes (laws : MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes6_len = 0#usize) (a : U128) : v6.Host.any_ip_ours6 mem h a = ok false := by
  obtain ⟨table, _, read, _⟩ := laws.lawR6 h.routes6
  obtain ⟨b, unicast, _⟩ := Library.ok_of_spec (IpLayerHost.is_unicast6_spec a)
  rw [IpEffect.any_ip_ours6_answers mem (own := fun _ => false) unicast read
    (by rw [empty]; exact lookup6_none table h.default6 a h.now) (by simp)]
  simp

/-- With no static route no address is only taken in. -/
theorem ownSource4_noRoutes (laws : MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes4_len = 0#usize) (src : U32) : IpLayerHost.OwnSource4 mem h src :=
  ⟨false, any_ip_ours4_noRoutes laws empty src, fun no => Bool.noConfusion no⟩

end IpLayerNoRoutes
