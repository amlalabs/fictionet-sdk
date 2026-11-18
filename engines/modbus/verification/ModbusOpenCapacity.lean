import ModbusEngineSpec.Capacity

namespace ModbusOpenCapacity

open Spec

/-- The former open notification, before provider row reservation was
required. This preserves the unlimited live-connection counterexample. -/
inductive OldOpen (c : Config) : State → State → Prop where
  | opened (s conn remote lp rp role) (fresh : s.nextConnection ≤ conn)
      (ports : match role with
        | .client => 1024 < lp.val ∧ rp.val = c.transport.servicePort ∧
            ∀ x ∈ s.connections, x.role = .client → x.isOpen = true → x.localPort ≠ lp
        | .server => lp.val ∈ c.transport.listeningPorts) :
      OldOpen c s
        { s with
          nextConnection := conn + 1
          connections := s.connections ++ [⟨conn, remote, lp, rp, role, true⟩] }

def OldSteps (c : Config) := Relation.ReflTransGen (OldOpen c)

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

theorem old_opens_steps (c : Config) (data : DataModel) (n : Nat) :
    OldSteps c (initial data) (opens data n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply ih.tail
    refine OldOpen.opened (opens data n) n 0
      ⟨502, by decide⟩ ⟨1025, by decide⟩ .server ?_ ?_
    · rw [opens_next]
    · exact c.transport.listens.1

/-- Without provider reservation every finite connection bound was
exceeded by an enabled finite schedule with all connections live. -/
theorem unbounded_open_connections (c : Config) (data : DataModel) (bound : Nat) :
    ∃ s, OldSteps c (initial data) s ∧ bound < s.connections.length ∧
      (∀ x ∈ s.connections, x.isOpen = true) := by
  refine ⟨opens data (bound + 1), old_opens_steps c data (bound + 1), ?_, opens_live data (bound + 1)⟩
  rw [opens_length]
  omega

/-- All opens that have provider rows are still admitted. -/
theorem opens_steps (c : Config) (data : DataModel) (n : Nat)
    (room : n ≤ c.transport.connectionLimit) :
    Capacity.Steps c (initial data) (opens data n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply (ih (by omega)).tail
    refine ⟨_, _, Transition.opened (opens data n) n 0 502 1025 .server
      (by rw [opens_next]; exact Nat.le_refl n) c.transport.listens.1 ?_⟩
    unfold ConnectionRoom
    rw [opens_length]
    omega

/-- The old counterexample is rejected by the repaired spec, for every
configuration and data model [TCP 4.2.1.1]. -/
theorem old_schedule_rejected (c : Config) (data : DataModel) :
    ¬Capacity.Steps c (initial data) (opens data (c.transport.connectionLimit + 1)) := by
  intro h
  have := Capacity.connections_bounded h
  rw [opens_length] at this
  omega

theorem full_open_not_enabled (c : Config) (data : DataModel) :
    ¬Interface.Enabled c (opens data c.transport.connectionLimit)
      (.opened c.transport.connectionLimit 0 502 1025 .server) := by
  rintro ⟨_, _, h⟩
  cases h with
  | opened _ _ _ _ _ _ _ reserved =>
    unfold ConnectionRoom at reserved
    rw [opens_length] at reserved
    omega

#print axioms unbounded_open_connections
#print axioms opens_steps
#print axioms old_schedule_rejected
#print axioms full_open_not_enabled

end ModbusOpenCapacity
