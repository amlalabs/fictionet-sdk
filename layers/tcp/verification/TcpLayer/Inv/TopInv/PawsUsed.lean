import TcpLayer.Inv.TopInv.RowDefs.ActiveRow
import TcpLayer.Lemmas.Frame.ToListen

/-! # Every record of the stack runs PAWS (`PawsUsed`)

The endpoint's own reading of its call log has PAWS on in every incarnation
of every record: `defaultAgreed` and `listenSynAgreed` turn it on, and no
other step changes it. The frames below state what a step must show: the new
records' agreed values are old ones, or have PAWS on.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- Every incarnation of every record the log names has PAWS on (RFC 7323
Section 5). -/
def PawsUsed (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm, inc.agreed.pawsEnabled = true

variable {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}

/-- The general frame: each incarnation after the step has the agreed values
of an incarnation before it, or has PAWS on. -/
theorem PawsUsed.step (h : PawsUsed cs l)
    (back : ∀ n ∈ names (toHostLog l'), ∀ c ∈ cs' n,
      (∃ m ∈ names (toHostLog l), ∃ old ∈ cs m, c.agreed = old.agreed) ∨
        c.agreed.pawsEnabled = true) : PawsUsed cs' l' := by
  intro n named c member
  rcases back n named c member with ⟨m, old_named, old, old_member, same⟩ | used
  · rw [same]; exact h m old_named old old_member
  · exact used

/-- PAWS is on in a record's last incarnation. -/
theorem PawsUsed.of_last (h : PawsUsed cs l) {nm : Nat} {init : List (Inc Msg)} {inc : Inc Msg}
    (named : nm ∈ names (toHostLog l)) (record : cs nm = init ++ [inc]) :
    inc.agreed.pawsEnabled = true :=
  h nm named inc (by rw [record]; simp)

/-- Events of a named record add no name. -/
theorem names_back_of_conns {L L' : List (HostEv Msg)} {nm : Nat} {xs : List (Tagged Msg)}
    (grown : L' = L ++ xs.map (HostEv.conn nm)) (old : nm ∈ names L) :
    ∀ n ∈ names L', n ∈ names L := by
  intro n named
  by_cases same : n = nm
  · rw [same]; exact old
  · rw [grown] at named
    exact TcpLayerTopFrameToListen.names_append_conns xs n named same

/-- The records keep their logs and no name is new. -/
theorem PawsUsed.same_records (h : PawsUsed cs l)
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l)) : PawsUsed cs l' :=
  fun n named => h n (namesBack n named)

/-- One record's last incarnation changes, and the new one has PAWS on. -/
theorem PawsUsed.last_used (h : PawsUsed cs l) {nm : Nat} {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l))
    (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (used : inc'.agreed.pawsEnabled = true) : PawsUsed cs' l' := by
  intro n named c member
  have old_named := namesBack n named
  by_cases same : n = nm
  · subst same
    rw [after, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact h n old_named c (by rw [before]; exact List.mem_append_left _ earlier)
    · exact used
  · rw [other n same old_named] at member
    exact h n old_named c member

/-- One record's last incarnation changes and keeps its agreed values. -/
theorem PawsUsed.last (h : PawsUsed cs l) {nm : Nat} {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l))
    (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (same : inc'.agreed = inc.agreed) : PawsUsed cs' l' := by
  by_cases named : nm ∈ names (toHostLog l')
  · exact h.last_used namesBack before after other
      (by rw [same]; exact h.of_last (namesBack nm named) before)
  · intro n member c found
    have different : n ≠ nm := fun eq => named (eq ▸ member)
    rw [other n different (namesBack n member)] at found
    exact h n (namesBack n member) c found

/-- A fresh record opens with PAWS on; the others keep their logs. -/
theorem PawsUsed.fresh (h : PawsUsed cs l) {nm : Nat} {inc : Inc Msg}
    (namesBack : ∀ n ∈ names (toHostLog l'), n = nm ∨ n ∈ names (toHostLog l))
    (opened : cs' nm = [inc]) (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (used : inc.agreed.pawsEnabled = true) : PawsUsed cs' l' := by
  intro n named c member
  by_cases same : n = nm
  · subst same
    rw [opened, List.mem_singleton] at member
    rw [member]; exact used
  · have old_named := (namesBack n named).resolve_left same
    rw [other n same old_named] at member
    exact h n old_named c member

/-- A log with no names. -/
theorem PawsUsed.of_no_names (empty : names (toHostLog l) = []) : PawsUsed cs l :=
  fun n named => by rw [empty] at named; cases named

end TcpLayerTopInv
