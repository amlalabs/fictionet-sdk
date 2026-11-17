module

public import EntropySpec.ModelRuns

@[expose] public section

set_option autoImplicit false

/-! Work of the concrete stream API: list visits, scalar operations, and
generator block calls. A configured generator's block call is an abstract
operation here; this does not prove the runtime of a supplied callback.
The ChaCha20 implementation and the Rust exhaustion panic are not hidden
inside a claimed Rust refinement theorem. Refusal is explicit in this model.
-/

namespace EntropySpec.Work

/-- `byteAt` inspects at most 64 cells of a generator block. The modulus,
counter calculation, block invocation and option handling are charged too. -/
def byteAt (index : Nat) : Nat := min (index % 64 + 1) 64 + 5

theorem byteAt_bound (index : Nat) : byteAt index ≤ 69 := by
  have := Nat.min_le_right (index % 64 + 1) 64
  unfold byteAt
  omega

/-- The range construction and map of `Generator.window`, including every
block invocation, even when adjacent bytes come from the same block. -/
def window (position : Nat) : Nat → Nat
  | 0 => 1
  | count + 1 => window position count + byteAt (position + count) + 2

theorem window_bound (position count : Nat) : window position count ≤ 71 * count + 1 := by
  induction count with
  | zero => simp [window]
  | succ count ih =>
    have := byteAt_bound (position + count)
    simp only [window]
    omega

/-- A fitting fill never asks the abstract generator for a counter outside
the Rust `u64` domain, including a fill ending exactly at stream exhaustion. -/
theorem fill_counter_bridge (s : Stream) (count offset : Nat)
    (fits : s.pos + count ≤ keystreamLength) (inside : offset < count) :
    (s.pos + offset) / 64 < 2 ^ 64 := by
  unfold keystreamLength at fits
  omega

def sampler (G : Generator) (s : Stream) (bound : Nat) : Nat :=
  600 * (FiniteSampler.draw G s bound).2 + 5

theorem sampler_bound (G : Generator) (s : Stream) (bound : Nat) :
    sampler G s bound ≤ 600 * (keystreamLength / 8) + 5 := by
  have draws := FiniteSampler.draw_work G s bound
  have remaining : FiniteSampler.remaining s ≤ keystreamLength / 8 := by
    unfold FiniteSampler.remaining
    exact Nat.div_le_div_right (Nat.sub_le _ _)
  have := Nat.mul_le_mul_left 600 (Nat.le_trans draws remaining)
  unfold sampler
  omega

/-- The finite implementation of the same public calls as `EntropySpec.Op`.
Unlike the pure unlimited stream relation, this reports resource exhaustion.
The sampler is executable and agrees with the bounded reference API. -/
def call (G : Generator) (s : Stream) : Op → Option (Out × Stream)
  | .fill count => ((Satisfiable.streamModel G).fill s count).map fun r => (.bytes r.1, r.2)
  | .randomU32 => ((Satisfiable.streamModel G).randomU32 s).map fun r => (.value r.1, r.2)
  | .randomU64 => ((Satisfiable.streamModel G).randomU64 s).map fun r => (.value r.1, r.2)
  | .randomF64Bits => ((Satisfiable.streamModel G).randomF64Bits s).map fun r => (.value r.1, r.2)
  | .randomBelow bound => ((Satisfiable.streamModel G).randomBelow s bound).map fun r => (.value r.1, r.2)
  | .fork => ((Satisfiable.streamModel G).fork s).map fun r => (.child r.1, r.2)

theorem call_eq (G : Generator) (s : Stream) (op : Op) :
    call G s op = match EntropySpec.step G s op with
      | none => none
      | some (out, after) => if after.pos ≤ keystreamLength then some (out, after) else none := by
  cases op with
  | randomBelow bound =>
    change ((FiniteSampler.draw G s bound).1.map fun r => (Out.value r.1, r.2)) = _
    rw [FiniteSampler.draw_eq]
    cases drawn : randomBelow G s bound with
    | none => simp only [EntropySpec.step, drawn, Option.map_none]
    | some result =>
      obtain ⟨value, after⟩ := result
      simp only [EntropySpec.step, drawn, Option.map_some]
      split <;> rfl
  | fill count =>
    simp only [call, Satisfiable.streamModel, EntropySpec.step, fill, Stream.skip]
    split <;> rfl
  | randomU32 =>
    simp only [call, Satisfiable.streamModel, EntropySpec.step, randomU32, fill, Stream.skip]
    split <;> rfl
  | randomU64 =>
    simp only [call, Satisfiable.streamModel, EntropySpec.step, randomU64, fill, Stream.skip]
    split <;> rfl
  | randomF64Bits =>
    simp only [call, Satisfiable.streamModel, EntropySpec.step, randomF64Bits, randomU64, fill, Stream.skip]
    split <;> rfl
  | fork =>
    simp only [call, Satisfiable.streamModel, EntropySpec.step, fork, Stream.skip]
    split <;> rfl

theorem call_refines {G : Generator} {s after : Stream} {op : Op} {out : Out}
    (called : call G s op = some (out, after)) :
    EntropySpec.step G s op = some (out, after) ∧ after.pos ≤ keystreamLength := by
  rw [call_eq] at called
  split at called
  · cases called
  · rename_i value next returned
    split at called
    · cases called
      exact ⟨returned, by assumption⟩
    · cases called

def cost (G : Generator) (s : Stream) : Op → Nat
  | .fill count => if s.pos + count ≤ keystreamLength then window s.pos count + 3 else 3
  | .randomU32 => if s.pos + 4 ≤ keystreamLength then window s.pos 4 + 12 else 3
  | .randomU64 => if s.pos + 8 ≤ keystreamLength then window s.pos 8 + 20 else 3
  | .randomF64Bits => if s.pos + 8 ≤ keystreamLength then window s.pos 8 + 40 else 3
  | .randomBelow bound => sampler G s bound
  | .fork => if s.pos + 32 ≤ keystreamLength then window s.pos 32 + 4 else 3

def requestedBytes : Op → Nat
  | .fill count => count
  | _ => 0

def perEvent : Nat := 600 * (keystreamLength / 8) + 2500

theorem cost_bound (G : Generator) (s : Stream) (op : Op) :
    cost G s op ≤ 71 * requestedBytes op + perEvent := by
  have floor : 2500 ≤ perEvent := Nat.le_add_left _ _
  cases op with
  | fill count =>
    have work := window_bound s.pos count
    simp only [cost, requestedBytes]
    split
    · exact Nat.le_trans (show window s.pos count + 3 ≤ 71 * count + 2500 by omega)
        (Nat.add_le_add_left floor _)
    · exact Nat.le_trans (by omega : 3 ≤ 2500) (Nat.le_trans floor (Nat.le_add_left _ _))
  | randomBelow bound =>
    simp only [cost, requestedBytes, Nat.mul_zero, Nat.zero_add]
    unfold perEvent
    exact Nat.le_trans (sampler_bound G s bound) (Nat.add_le_add_left (by omega : 5 ≤ 2500) _)
  | randomU32 =>
    have work := window_bound s.pos 4
    simp only [cost, requestedBytes, Nat.mul_zero, Nat.zero_add]
    split
    · exact Nat.le_trans (show window s.pos 4 + 12 ≤ 2500 by omega) floor
    · exact Nat.le_trans (by omega : 3 ≤ 2500) floor
  | randomU64 =>
    have work := window_bound s.pos 8
    simp only [cost, requestedBytes, Nat.mul_zero, Nat.zero_add]
    split
    · exact Nat.le_trans (show window s.pos 8 + 20 ≤ 2500 by omega) floor
    · exact Nat.le_trans (by omega : 3 ≤ 2500) floor
  | randomF64Bits =>
    have work := window_bound s.pos 8
    simp only [cost, requestedBytes, Nat.mul_zero, Nat.zero_add]
    split
    · exact Nat.le_trans (show window s.pos 8 + 40 ≤ 2500 by omega) floor
    · exact Nat.le_trans (by omega : 3 ≤ 2500) floor
  | fork =>
    have work := window_bound s.pos 32
    simp only [cost, requestedBytes, Nat.mul_zero, Nat.zero_add]
    split
    · exact Nat.le_trans (show window s.pos 32 + 4 ≤ 2500 by omega) floor
    · exact Nat.le_trans (by omega : 3 ≤ 2500) floor

def Transition (G : Generator) (s : Stream) (op : Op) (result : Option (Out × Stream))
    (work : Nat) : Prop := call G s op = result ∧ work = cost G s op

theorem transition_bound {G : Generator} {s : Stream} {op : Op} {result : Option (Out × Stream)}
    {work : Nat} (transition : Transition G s op result work) :
    work ≤ 71 * requestedBytes op + perEvent := by
  rw [transition.2]
  exact cost_bound G s op

def run (G : Generator) (s : Stream) : List Op → Nat
  | [] => 0
  | op :: rest => cost G s op + match call G s op with
      | none => 0
      | some (_, next) => run G next rest

theorem run_bound (G : Generator) (s : Stream) (ops : List Op) :
    run G s ops ≤ 71 * (ops.map requestedBytes).sum + ops.length * perEvent := by
  induction ops generalizing s with
  | nil => simp [run]
  | cons op rest ih =>
    have head := cost_bound G s op
    simp only [run, List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    split
    · omega
    · rename_i value next called
      have tail := ih next
      omega

#print axioms call_refines
#print axioms transition_bound
#print axioms run_bound

end EntropySpec.Work
