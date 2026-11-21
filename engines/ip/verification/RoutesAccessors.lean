module
public import RoutesTable
import all RoutesTable
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core RoutesBasic RoutesTable

namespace RoutesAccessors

theorem prefix_address_spec (p : fictionet_core.addresses.Prefix) :
    fictionet_core.addresses.Prefix.impl.address p = ok (codeAddr (specPrefix p).address) := by
  simp [fictionet_core.addresses.Prefix.impl.address]

theorem prefix_length_spec (p : fictionet_core.addresses.Prefix) (hp : Valid p) :
    ∃ length, fictionet_core.addresses.Prefix.impl.length p = ok length ∧
      length.val = (specPrefix p).length.val :=
  ⟨p.length, rfl, (specPrefix_length p hp).symm⟩

variable {T : Type} {N : Usize}

theorem len_spec (copy : core.marker.Copy T) (t : fictionet_engine_ip.routes.RouteTable T N)
    (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l) :
    ∃ count, fictionet_engine_ip.routes.RouteTable.len copy t = ok count ∧ count.val = l.length :=
  ⟨t.count, rfl, count_holds t l h⟩

theorem is_empty_spec (copy : core.marker.Copy T) (t : fictionet_engine_ip.routes.RouteTable T N)
    (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l) :
    fictionet_engine_ip.routes.RouteTable.is_empty copy t = ok (decide (l = [])) := by
  have hc := count_holds t l h
  simp only [fictionet_engine_ip.routes.RouteTable.is_empty, scalar_eq_iff]
  simp [hc]

theorem get_spec (copy : core.marker.Copy T) (t : fictionet_engine_ip.routes.RouteTable T N)
    (l : List (fictionet_engine_ip.routes.Route T)) (h : Holds t l) (at' : Usize) :
    fictionet_engine_ip.routes.RouteTable.get copy t at' = ok l[at'.val]? := by
  have hc := count_holds t l h
  unfold fictionet_engine_ip.routes.RouteTable.get
  by_cases hout : at' ≥ t.count
  · have hle : l.length ≤ at'.val := by scalar_tac
    simp [hout, List.getElem?_eq_none hle]
  · have hlt : at'.val < l.length := by scalar_tac
    obtain ⟨hi, he⟩ := held_get t l h at'.val hlt
    simp [hout, index_eq t.rows at' hi, he, List.getElem?_eq_getElem hlt]

theorem default_spec (copy : core.marker.Copy T) :
    ∃ t, fictionet_engine_ip.routes.RouteTable.Insts.CoreDefaultDefault.default N copy = ok t ∧ Holds t [] := by
  unfold fictionet_engine_ip.routes.RouteTable.Insts.CoreDefaultDefault.default
  exact new_holds copy

end RoutesAccessors
