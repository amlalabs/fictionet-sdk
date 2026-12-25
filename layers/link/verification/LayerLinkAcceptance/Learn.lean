import LayerLinkAcceptance.Calls
import LayerLinkAcceptance.Start
import LinkLayer.Effect.Constants
import LinkLayer.Top.Learned

/-! # When the link takes an ARP pair its user teaches

`LearnRule calls`: in every state the stack's calls reach, `learn` returns and does what `Learned` says.
The theorem to prove is `LearnRule shipped`.
`Learned`, with the RFC text it follows, is in `LinkLayer/Top/Learned.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkCalls

set_option autoImplicit false

namespace LinkLearn

/-- **When the link takes a pair it is taught**. -/
def LearnRule (calls : Calls) : Prop :=
  ∀ (s : ArrayLink) (t : U64) (address : U32) (mac : Std.Array U8 6#usize), Reached calls s t →
    ∃ merged s', calls.learn s address mac t .Yes .No = ok (merged, s') ∧ Learned s t address mac s'

/-- A link that lets every taught pair go by. -/
def deaf : Calls := { shipped with learn := fun s _ _ _ _ _ => ok (false, s) }

/-- 10.0.0.2. -/
def neighbour : U32 := 0x0a000002#u32

/-- 02:00:00:00:00:02. -/
def neighbourMac : Std.Array U8 6#usize := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8]

/-- A new link has a free place for every pair, so one that takes none breaks the rule. -/
theorem deaf_refused : ¬ LearnRule deaf := by
  intro rule
  obtain ⟨s₀, made, start⟩ := LinkLayerAcceptance.started
  obtain ⟨merged, s', ran, learned⟩ := rule s₀ 0#u64 neighbour neighbourMac (.new made)
  cases Result.ok_injective ran
  have table := learned.table
  have empty : ∀ n ∈ rows s₀, n = NO_NEIGHBOUR := by
    intro n held
    unfold rows at held
    rw [start.neighbours] at held
    exact (List.mem_replicate.mp held).2
  have unused : NO_NEIGHBOUR.kept = .Empty := by simp [LinkEffect.no_neighbour_eq]
  have free : Free NO_NEIGHBOUR 0#u64 := .inl ⟨unused, by simp [LinkEffect.no_neighbour_eq]⟩
  have one : ¬ Group s₀ neighbour := by simp [Group, neighbour]
  generalize after : rows s₀ = found at table
  cases table with
  | group group => exact one group
  | locked _ at_ _ live | merged _ at_ _ live =>
    have := empty _ (List.mem_of_getElem? at_)
    subst this
    exact absurd live.1 (by rw [unused]; simp)
  | renewed _ at_ _ used =>
    have := empty _ (List.mem_of_getElem? at_)
    subst this
    exact used unused
  | recovered _ at_ _ _ active =>
    have := empty _ (List.mem_of_getElem? at_)
    subst this
    exact absurd active (by simp [LinkEffect.no_neighbour_eq])
  | @added i n _ _ at_ =>
    have inside : i < (rows s₀).length := (List.getElem?_eq_some_iff.mp at_).1
    have placed : taught s₀ neighbour neighbourMac 0#u64 .Never .Peer ∈ rows s₀ := by
      rw [after]
      exact List.mem_set inside _
    have := congrArg Neighbour.kept (empty _ placed)
    rw [unused] at this
    simp [taught] at this
  | full _ _ none =>
    refine (none NO_NEIGHBOUR ?_).1 (.inl free)
    unfold rows
    rw [start.neighbours]
    simp

end LinkLearn
