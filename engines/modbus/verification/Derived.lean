import Initial

open Aeneas Aeneas.Std Result
open fictionet_engine_modbus

namespace ModbusDerived

theorem role_clone_spec (role : Role) :
    Role.Insts.CoreCloneClone.clone role = ok role := by
  cases role <;> rfl

theorem role_eq_spec (left right : Role) :
    ∃ equal, Role.Insts.CoreCmpPartialEqRole.eq left right = ok equal ∧
      (equal = true ↔ left = right) := by
  cases left <;> cases right <;>
    simp [Role.Insts.CoreCmpPartialEqRole.eq, Role.read_discriminant]

theorem connection_clone_spec (connection : Connection) :
    Connection.Insts.CoreCloneClone.clone connection = ok connection := by
  rfl

theorem handle_matches_spec (handle key : U64) :
    Handle.Insts.Fictionet_coreTableMatchesU64.matches handle key =
      ok (decide (handle = key)) := by
  rfl

theorem connections_default_spec (C : Usize) :
    ∃ state, Connections.Insts.CoreDefaultDefault.default C = ok state ∧
      ModbusInitial.Empty state := by
  obtain ⟨state, hs, he⟩ := ModbusInitial.new_spec C
  exact ⟨state, by simpa only [Connections.Insts.CoreDefaultDefault.default] using hs, he⟩

theorem pending_default_spec (Q : Type) :
    ∃ state, ClientPending.Insts.CoreDefaultDefault.default Q = ok state ∧
      state.rows.rows.val = List.replicate 16 none := by
  obtain ⟨state, hs, he⟩ := ModbusInitial.pending_new_spec Q
  exact ⟨state, by simpa only [ClientPending.Insts.CoreDefaultDefault.default] using hs, he⟩

#print axioms role_clone_spec
#print axioms role_eq_spec
#print axioms connection_clone_spec
#print axioms handle_matches_spec
#print axioms connections_default_spec
#print axioms pending_default_spec

end ModbusDerived
