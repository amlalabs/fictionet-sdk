import ModbusEngineSpec

/-! A finite input schedule exposing the missing receive backpressure
condition in the engine interface. These facts concern the specification
only and make no claim about an implementation. -/

namespace ModbusCapacity

open Spec
open scoped Modbus

def Steps (c : Config) := Relation.ReflTransGen
  (fun s t : State => ∃ i o, Transition c s i o t)

def withServer (data : DataModel) : State :=
  { initial data with connections := [⟨0, 0, ⟨502, by decide⟩, ⟨1025, by decide⟩, .server, true⟩] }

theorem opened (c : Config) (data : DataModel) : Steps c (initial data) (withServer data) := by
  apply Relation.ReflTransGen.single
  refine ⟨_, _, Transition.opened (initial data) 0 0 ⟨502, by decide⟩
    ⟨1025, by decide⟩ .server (by simp [initial]) ?_⟩
  exact c.transport.listens.1

def fill (s : State) : Nat → State
  | 0 => s
  | n + 1 => refuse (fill s n) 0 ⟨0, by decide⟩ 255 7 1

theorem fill_connections (s : State) (n : Nat) : (fill s n).connections = s.connections := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fill, refuse]; exact ih

theorem fill_slots (s : State) (n : Nat) : (fill s n).slots.length = s.slots.length + n := by
  induction n with
  | zero => simp [fill]
  | succ n ih => simp [fill, refuse, ih, Nat.add_assoc]

theorem fill_steps (c : Config) (s : State) (live : Open s 0 .server) :
    ∀ n, s.slots.length + n ≤ c.serverLimit → Steps c s (fill s n) := by
  intro n
  induction n with
  | zero => intro _; exact .refl
  | succ n ih =>
    intro hn
    apply (ih (by omega)).tail
    refine ⟨_, _, Transition.serialOnly (fill s n) 0 ⟨0, by decide⟩ 255 7 ?_
      (by simp) ?_⟩
    · simpa only [Open, fill_connections] using live
    · rw [fill_slots]; omega

def busy : TcpOutput := responseOutput none 0 ⟨0, by decide⟩ 255 (.exception 135 6)

def flood (s : State) (n : Nat) : State := { s with tcp := s.tcp ++ List.replicate n busy }

theorem serial_full_forced (c : Config) (s t : State) (live : Open s 0 .server)
    (full : c.serverLimit ≤ s.slots.length) (o : Observation)
    (h : Transition c s (.indication 0 ⟨⟨0, by decide⟩, 0, 255, .serialOnly 7⟩) o t) :
    o = .none ∧ t = { s with tcp := s.tcp ++ [busy] } := by
  cases h with
  | wrongProtocol _ _ _ bad => exact False.elim (bad rfl)
  | closedIndication _ _ closed => exact False.elim (closed live)
  | busySerial => exact ⟨rfl, rfl⟩
  | serialOnly _ _ _ _ _ _ room => omega

theorem flood_step (c : Config) (s : State) (live : Open s 0 .server)
    (full : c.serverLimit ≤ s.slots.length) (n : Nat) :
    Transition c (flood s n) (.indication 0 ⟨⟨0, by decide⟩, 0, 255, .serialOnly 7⟩)
      .none (flood s (n + 1)) := by
  have h := Transition.busySerial (c := c) (flood s n) 0 ⟨0, by decide⟩ 255 7
    live (by simp) full
  simpa only [flood, busy, List.replicate_succ', List.append_assoc] using h

theorem flood_steps (c : Config) (s : State) (live : Open s 0 .server)
    (full : c.serverLimit ≤ s.slots.length) (n : Nat) : Steps c s (flood s n) := by
  induction n with
  | zero =>
    have hz : flood s 0 = s := by cases s; simp [flood]
    rw [hz]
    exact .refl
  | succ n ih => exact ih.tail ⟨_, _, flood_step c s live full n⟩

/-- For every configuration and every queue bound, a finite schedule from
the initial state exceeds that bound using one TCP peer. It first fills the
declared server slots, then sends serial-only requests without draining TCP.
The busy rule has no queue-room precondition ([TCP] 4.4.2.2). -/
theorem unbounded_tcp (c : Config) (data : DataModel) (bound : Nat) :
    ∃ s, Steps c (initial data) s ∧ bound < s.tcp.length := by
  let base := withServer data
  have live : Open base 0 .server := by
    exact ⟨⟨0, 0, ⟨502, by decide⟩, ⟨1025, by decide⟩, .server, true⟩,
      by simp [base, withServer], rfl, rfl, rfl⟩
  let full := fill base c.serverLimit
  have hf : Steps c base full := fill_steps c base live c.serverLimit (by simp [base, withServer, initial])
  have hfull : c.serverLimit ≤ full.slots.length := by
    simp [full, fill_slots, base, withServer, initial]
  have hlive : Open full 0 .server := by
    simpa only [full, Open, fill_connections] using live
  refine ⟨flood full (bound + 1), (opened c data).trans (hf.trans
    (flood_steps c full hlive hfull (bound + 1))), ?_⟩
  simp only [flood, List.length_append, List.length_replicate]
  omega

#print axioms unbounded_tcp

def closedConnection (id : Nat) : Connection :=
  ⟨id, 0, ⟨502, by decide⟩, ⟨1025, by decide⟩, .server, false⟩

def history (data : DataModel) (n : Nat) : State :=
  { initial data with connections := (List.range n).map closedConnection }

theorem history_steps (c : Config) (data : DataModel) :
    ∀ n, Steps c (initial data) (history data n) := by
  intro n
  induction n with
  | zero =>
    have h : history data 0 = initial data := rfl
    rw [h]
    exact .refl
  | succ n ih =>
    let openedState : State := { history data n with connections :=
      (history data n).connections ++ [⟨n, 0, ⟨502, by decide⟩, ⟨1025, by decide⟩, .server, true⟩] }
    have hop : Steps c (history data n) openedState := by
      apply Relation.ReflTransGen.single
      refine ⟨_, _, Transition.opened (history data n) n 0 ⟨502, by decide⟩
        ⟨1025, by decide⟩ .server ?_ c.transport.listens.1⟩
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have hkn : k < n := List.mem_range.mp hk
      change k ≠ n
      omega
    have hc : close openedState n = history data (n + 1) := by
      simp [openedState, history, close, initial, List.range_succ, List.map_append,
        List.map_map, Function.comp_def, closedConnection]
      intro a ha
      have hn : a ≠ n := by omega
      simp [hn]
    exact (ih.trans hop).tail ⟨_, _, hc ▸ Transition.close openedState n⟩

/-- Repeated open/close cycles retain all closed connection records, even
with no active connection and no queued message ([TCP] 4.2.1.1-2). -/
theorem unbounded_history (c : Config) (data : DataModel) (bound : Nat) :
    ∃ s, Steps c (initial data) s ∧ bound < s.connections.length ∧
      (∀ conn role, ¬Open s conn role) ∧ s.tcp = [] := by
  refine ⟨history data (bound + 1), history_steps c data _, ?_, ?_, rfl⟩
  · simp [history]
  · intro conn role ⟨x, hx, _, _, hopen⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    simp [closedConnection] at hopen

#print axioms serial_full_forced
#print axioms unbounded_history

end ModbusCapacity
