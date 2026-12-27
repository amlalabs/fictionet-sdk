import TcpLayer.Inv.TopInv.PawsUsed
import RfcFormTcpCalls.SendsCover

/-! # Every segment sent answers every ACK owed when it goes (`SendsCovered`)

In every incarnation of every record the acknowledgment number of a segment, a reset apart, is at least
the RCV.NXT of each ACK owed when it goes (`SendsCover`). The frames below state what a step must show:
only for the incarnation whose segments or agreed values change. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- `SendsCover` in every incarnation of every record the log names. -/
def SendsCovered (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm, SendsCover inc.agreed inc.proto

variable {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}

/-- The general frame: each incarnation after the step has the agreed values and the segments of one
before it, or is covered. -/
theorem SendsCovered.step (h : SendsCovered cs l)
    (back : ∀ n ∈ names (toHostLog l'), ∀ c ∈ cs' n,
      (∃ m ∈ names (toHostLog l), ∃ old ∈ cs m, c.agreed = old.agreed ∧ c.proto = old.proto) ∨
        SendsCover c.agreed c.proto) : SendsCovered cs' l' := by
  intro n named c member
  rcases back n named c member with ⟨m, old_named, old, old_member, agreed, proto⟩ | covers
  · rw [agreed, proto]; exact h m old_named old old_member
  · exact covers

/-- It holds of a record's last incarnation. -/
theorem SendsCovered.of_last (h : SendsCovered cs l) {nm : Nat} {init : List (Inc Msg)} {inc : Inc Msg}
    (named : nm ∈ names (toHostLog l)) (record : cs nm = init ++ [inc]) :
    SendsCover inc.agreed inc.proto :=
  h nm named inc (by rw [record]; simp)

/-- The records keep their logs and no name is new. -/
theorem SendsCovered.same_records (h : SendsCovered cs l)
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l)) : SendsCovered cs l' :=
  fun n named => h n (namesBack n named)

/-- One record's last incarnation changes; the new one is shown to be covered from the old one. -/
theorem SendsCovered.last (h : SendsCovered cs l) {nm : Nat} {init : List (Inc Msg)}
    {inc inc' : Inc Msg}
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l))
    (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (covers : SendsCover inc.agreed inc.proto → SendsCover inc'.agreed inc'.proto) :
    SendsCovered cs' l' := by
  intro n named c member
  have old_named := namesBack n named
  by_cases same : n = nm
  · subst same
    rw [after, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact h n old_named c (by rw [before]; exact List.mem_append_left _ earlier)
    · exact covers (h.of_last old_named before)
  · rw [other n same old_named] at member
    exact h n old_named c member

/-- One record's last log grows by events that send nothing but resets. -/
theorem SendsCovered.quiet (h : SendsCovered cs l) {nm : Nat} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {added : List Event}
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l))
    (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (agreed : inc'.agreed = inc.agreed) (grown : inc'.proto = inc.proto ++ added)
    (quiet : added.any plainSend = false := by rfl) : SendsCovered cs' l' :=
  h.last namesBack before after other fun old => by
    rw [agreed, grown]
    exact old.append_quiet quiet

/-- A fresh record; the others keep their logs. -/
theorem SendsCovered.fresh (h : SendsCovered cs l) {nm : Nat} {inc : Inc Msg}
    (namesBack : ∀ n ∈ names (toHostLog l'), n = nm ∨ n ∈ names (toHostLog l))
    (opened : cs' nm = [inc]) (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (covers : SendsCover inc.agreed inc.proto) : SendsCovered cs' l' := by
  intro n named c member
  by_cases same : n = nm
  · subst same
    rw [opened, List.mem_singleton] at member
    rw [member]; exact covers
  · have old_named := (namesBack n named).resolve_left same
    rw [other n same old_named] at member
    exact h n old_named c member

/-- A log with no names. -/
theorem SendsCovered.of_no_names (empty : names (toHostLog l) = []) : SendsCovered cs l :=
  fun n named => by rw [empty] at named; cases named

end TcpLayerTopInv
