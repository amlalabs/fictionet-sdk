import FictionetEngineModbus
import ModbusEngineSpec
import Table

open Aeneas Aeneas.Std Result
open fictionet_engine_modbus

namespace ModbusInitial

/-- An empty connection table represents the initial connection component. -/
def Empty {C : Usize} (s : Connections C) : Prop :=
  s.next_connection.val = 0 ∧ s.rows.rows.val = List.replicate C.val none

/-- Construction returns normally with no connection records. -/
theorem new_spec (C : Usize) :
    ∃ s, Connections.new C = ok s ∧ Empty s := by
  obtain ⟨rows, hr, hrows⟩ := TableProofs.new_spec U64 Connection C
  refine ⟨⟨0#u64, rows⟩, ?_, ⟨rfl, hrows⟩⟩
  simp only [Connections.new, hr, bind_ok]

/-- Construction agrees with the connection component of spec initial. -/
theorem new_initial (C : Usize) (data : Spec.DataModel) :
    ∃ s, Connections.new C = ok s ∧ Empty s ∧
      (Spec.initial data).nextConnection = s.next_connection.val ∧
      (Spec.initial data).connections = [] := by
  obtain ⟨s, hs, he⟩ := new_spec C
  exact ⟨s, hs, he, by simp [Spec.initial, he.1], by simp [Spec.initial]⟩

/-- The client pending table starts with every identifier vacant. -/
theorem pending_new_spec (Q : Type) :
    ∃ runtime, ClientPending.new Q = ok runtime ∧
      runtime.rows.rows.val = List.replicate 16 none := by
  obtain ⟨rows, hr, hrows⟩ := TableProofs.new_spec Unit (Pending Q) 16#usize
  refine ⟨⟨rows⟩, ?_, hrows⟩
  simp only [ClientPending.new, hr, bind_ok]

#print axioms new_spec
#print axioms new_initial
#print axioms pending_new_spec

end ModbusInitial
