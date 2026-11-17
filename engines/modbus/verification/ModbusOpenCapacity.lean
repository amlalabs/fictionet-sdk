import ModbusEngineSpec

namespace ModbusOpenCapacity

open Spec

def Steps (c : Config) := Relation.ReflTransGen
  (fun s t : State => ∃ i o, Transition c s i o t)

def opens (data : DataModel) : Nat → State
  | 0 => initial data
  | n + 1 =>
      let s := opens data n
      { s with
        nextConnection := n + 1
        connections := s.connections ++
          [⟨n, 0, ⟨502, by decide⟩, ⟨1025, by decide⟩, .server, true⟩] }

theorem opens_next (data : DataModel) (n : Nat) :
    (opens data n).nextConnection = n := by
  cases n <;> rfl

theorem opens_length (data : DataModel) (n : Nat) :
    (opens data n).connections.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [opens, ih]

theorem opens_live (data : DataModel) (n : Nat) :
    ∀ x ∈ (opens data n).connections, x.isOpen = true := by
  induction n with
  | zero => simp [opens, initial]
  | succ n ih =>
    intro x hx
    simp only [opens, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h
    · exact ih x h
    · subst x
      rfl

theorem opens_steps (c : Config) (data : DataModel) (n : Nat) :
    Steps c (initial data) (opens data n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply ih.tail
    refine ⟨_, _, Transition.opened (opens data n) n 0
      ⟨502, by decide⟩ ⟨1025, by decide⟩ .server ?_ ?_⟩
    · rw [opens_next]
    · exact c.transport.listens.1

/-- Every finite connection bound is exceeded by an enabled finite schedule
from the initial state. TCP may keep all these server connections open. -/
theorem unbounded_open_connections (c : Config) (data : DataModel) (bound : Nat) :
    ∃ s, Steps c (initial data) s ∧ bound < s.connections.length ∧
      (∀ x ∈ s.connections, x.isOpen = true) := by
  refine ⟨opens data (bound + 1), opens_steps c data (bound + 1), ?_, opens_live data (bound + 1)⟩
  rw [opens_length]
  omega

#print axioms unbounded_open_connections

end ModbusOpenCapacity
