import TcpEngineSpec

/-!
A pre-receive extension sees the same demultiplexing result as Host.receive.
Plain is RFC TCP. Ignoring a packet is a separately named filtered relation;
it is not silently added to HostStep or credited as an RFC refinement.
The extension cannot rewrite state, packets, sequence numbers or effects.
-/

namespace TcpSpec

inductive Matched where
  | connection | listener | nothing
  deriving DecidableEq

structure Arriving where
  flags : Flags
  options : List TcpOption
  localPort : UInt16
  matched : Matched

def Host.matched (h : Host) (i : Incoming) : Matched :=
  match h.connectionFor i with
  | some _ => .connection
  | none => match h.listenerFor i with
    | some _ => .listener
    | none => .nothing

def Host.arriving (h : Host) (i : Incoming) : Arriving :=
  ⟨i.arrival.segment.header.flags, i.arrival.segment.options,
    i.pair.localSocket.port, h.matched i⟩

structure Extension where
  ignores : Arriving → Bool

def Extension.plain : Extension := ⟨fun _ => false⟩

/-- A server policy for a pool of listeners: only an initial SYN on a
configured port with neither a connection nor a listener can be ignored.
This is an explicit policy extension, not the RFC CLOSED-state reset rule. -/
def Extension.dropUnmatchedSyn (ports : List UInt16) : Extension :=
  ⟨fun a => a.flags.syn && !a.flags.rst && !a.flags.ack &&
    decide (a.localPort ∈ ports) && decide (a.matched = .nothing)⟩

def Host.receiveWith (h : Host) (extension : Extension) (i : Incoming)
    (iss : Int) (choice : Choice) : Host :=
  if extension.ignores (h.arriving i) then h else h.receive i iss choice

/-- The exact extension policy is part of the relation's name/parameter.
Every non-ignored arrival is the original host receive with an allowed choice.
No callback may supply an arbitrary replacement TCP state. -/
inductive FilteredReceive (extension : Extension) (src : IssSource) :
    Host → Incoming → Host → Prop where
  | received (h i iss choice) (allowed : HostChoice h choice)
      (fresh : h.ReceiveFresh src i iss)
      (cycle : (Event.segment i.arrival iss).IssInCycle)
      (kept : extension.ignores (h.arriving i) = false) :
      FilteredReceive extension src h i (h.receive i iss choice)
  | ignored (h i) (dropped : extension.ignores (h.arriving i) = true) :
      FilteredReceive extension src h i h

theorem receiveWith_preserves (extension : Extension) (src : IssSource)
    (h : Host) (i : Incoming) (iss : Int) (choice : Choice) (allowed : HostChoice h choice)
    (fresh : h.ReceiveFresh src i iss) (cycle : (Event.segment i.arrival iss).IssInCycle) :
    FilteredReceive extension src h i (h.receiveWith extension i iss choice) := by
  unfold Host.receiveWith
  cases e : extension.ignores (h.arriving i) with
  | false => exact .received h i iss choice allowed fresh cycle e
  | true => exact .ignored h i e

theorem filtered_effects {extension : Extension} {src : IssSource}
    {h next : Host} {i : Incoming} (step : FilteredReceive extension src h i next) :
    (next = h ∧ extension.ignores (h.arriving i) = true) ∨
      (HostStep src h next ∧ extension.ignores (h.arriving i) = false) := by
  cases step with
  | received iss choice allowed fresh cycle kept =>
    exact Or.inr ⟨.receive _ _ iss choice allowed fresh cycle, kept⟩
  | ignored dropped => exact Or.inl ⟨rfl, dropped⟩

theorem plain_receive (src : IssSource) (h : Host) (i : Incoming) (iss : Int) (choice : Choice)
    (allowed : HostChoice h choice) (fresh : h.ReceiveFresh src i iss)
    (cycle : (Event.segment i.arrival iss).IssInCycle) :
    h.receiveWith .plain i iss choice = h.receive i iss choice ∧
      HostStep src h (h.receiveWith .plain i iss choice) :=
  ⟨rfl, .receive h i iss choice allowed fresh cycle⟩

theorem plain_filtered_refines {src : IssSource} {h next : Host} {i : Incoming}
    (step : FilteredReceive .plain src h i next) : HostStep src h next := by
  rcases filtered_effects step with ⟨_, impossible⟩ | ⟨actual, _⟩
  · cases impossible
  · exact actual

theorem connection_priority (h : Host) (i : Incoming) (c : Connection)
    (found : h.connectionFor i = some c) : h.matched i = .connection := by
  simp [Host.matched, found]

theorem unmatched (h : Host) (i : Incoming) :
    h.matched i = .nothing ↔ h.connectionFor i = none ∧ h.listenerFor i = none := by
  unfold Host.matched
  cases h.connectionFor i <;> cases h.listenerFor i <;> simp

theorem dropped_syn_shape (ports : List UInt16) (h : Host) (i : Incoming)
    (dropped : (Extension.dropUnmatchedSyn ports).ignores (h.arriving i) = true) :
    i.arrival.segment.header.flags.syn = true ∧
      i.arrival.segment.header.flags.rst = false ∧
      i.arrival.segment.header.flags.ack = false ∧
      i.pair.localSocket.port ∈ ports ∧
      h.connectionFor i = none ∧ h.listenerFor i = none := by
  simp only [Extension.dropUnmatchedSyn, Host.arriving, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at dropped
  exact ⟨dropped.1.1.1.1, dropped.1.1.1.2, dropped.1.1.2, dropped.1.2,
    (unmatched h i).mp dropped.2⟩

theorem matched_is_kept (ports : List UInt16) (h : Host) (i : Incoming)
    (found : h.matched i ≠ .nothing) :
    h.receiveWith (Extension.dropUnmatchedSyn ports) i iss choice =
      h.receive i iss choice := by
  simp [Host.receiveWith, Extension.dropUnmatchedSyn, Host.arriving, found]

#print axioms receiveWith_preserves
#print axioms plain_filtered_refines
#print axioms dropped_syn_shape
#print axioms matched_is_kept

end TcpSpec
