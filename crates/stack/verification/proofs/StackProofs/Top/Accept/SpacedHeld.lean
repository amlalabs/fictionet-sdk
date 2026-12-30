import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.GoesToAtRest
import StackProofs.Top.Accept.NoRequestYet6Ceiling
import StackProofs.Top.Accept.NoRequestYetCeiling4

/-! # A rest ends before the next hop of a held path may be asked for

A path waits for one of its first hops, and these stay the same as long as the stack rests. So a stack cannot rest at a
time at which each of them may be asked for. -/

open Aeneas.Std FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {from_ : Int} {t : Nat} {path : PathKey} {hop : List UInt8}

theorem NoRequestYet.octets (spaced : NoRequestYet s r t hop) : hop.length = 4 ∨ hop.length = 16 := by
  refine spaced.imp And.left ?_
  rintro ⟨_, _, _, ⟨_, named, _⟩ | ⟨_, named, _⟩⟩ <;> rw [← named, Vector.length_toList]

private theorem msOf_ms (t : Nat) : msOf ((t : Int) * 1000) = min t (U64.max - 1) := by
  rw [msOf, show ((t : Int) * 1000).toNat / 1000 = t by omega]

/-- A stack that rests at `t` rests at the last clock value up to `t`. -/
theorem at_rest_capped (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) :
    AtRest state (msOf ((t : Int) * 1000)) := by
  have clock : state.ifaceState.stack.last_now.val ≤ fictionet_stack.facade.MAX_INSTANT_MS.val :=
    stood.with_.reached.lower.maxTime
  rw [max_instant_ms_val] at clock
  have maxValue : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  rw [msOf_ms]
  exact ⟨le_min rest.clock (by omega), fun selected ran =>
    (rest.past selected ran).imp_right (min_le_left _ _).trans_lt⟩

/-- A path has the same first hops at the start of a rest and at the last clock value of it. -/
private theorem goes_at_rest_iff (stood : Stood codeOffsets s n state m g r)
    (clock : state.ifaceState.stack.last_now.val ≤ msOf from_) (later : msOf from_ < t) (rest : AtRest state t) :
    GoesTo s r (msOf ((t : Int) * 1000)) path hop ↔ GoesTo s r (msOf from_) path hop := by
  obtain ⟨start, atStart, small⟩ := time_of_ms from_
  obtain ⟨u, atU, smallU⟩ := time_of_ms ((t : Int) * 1000)
  have capped := msOf_ms t
  rw [← atStart, ← atU]
  exact goesTo_at_rest_iff stood (by omega) (by omega) (atU ▸ at_rest_capped stood rest) smallU

/-- At a time at which every first hop of a path may be asked for, the path does not wait for one. -/
theorem spaced_wait_ends (stood : Stood codeOffsets s n state m g r)
    (clock : state.ifaceState.stack.last_now.val ≤ msOf from_) (later : msOf from_ < t) (rest : AtRest state t)
    (released : ∀ hop, GoesTo s r (msOf from_) path hop → ¬ LinkWaits s r hop ∧ ¬ NoRequestYet s r t hop) :
    ¬ WaitsForHop s r (msOf ((t : Int) * 1000)) path := by
  rintro ⟨hop, goes, wait⟩
  obtain ⟨notAsked, released⟩ := released hop ((goes_at_rest_iff stood clock later rest).mp goes)
  have spaced := wait.resolve_left notAsked
  by_cases inside : t < U64.max
  · exact released (by rwa [msOf_ms, min_eq_left (by omega)] at spaced)
  · rw [msOf_ms, min_eq_right (by omega)] at spaced
    exact spaced.octets.elim (no_request_yet4_at_ceiling stood · spaced) (no_request_yet6_at_ceiling stood · spaced)

/-- Nor is it held for another reason, when it has a source and a first hop. -/
theorem spaced_held_ends (stood : Stood codeOffsets s n state m g r)
    (clock : state.ifaceState.stack.last_now.val ≤ msOf from_) (later : msOf from_ < t) (rest : AtRest state t)
    (released : ∀ hop, GoesTo s r (msOf from_) path hop → ¬ LinkWaits s r hop ∧ ¬ NoRequestYet s r t hop)
    (source : HasSource s r path.source) (nonzero : ¬ ∀ octet ∈ path.source, octet = 0)
    (goes : GoesTo s r (msOf from_) path hop) : ¬ Held s r False (msOf ((t : Int) * 1000)) path
  | .source no => source.elim (· no) (nonzero ·.1)
  | .noHop _ none_ => none_ ⟨hop, (goes_at_rest_iff stood clock later rest).mpr goes⟩
  | .waits waits => spaced_wait_ends stood clock later rest released waits

end StackAccept
