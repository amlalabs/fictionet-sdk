module

public import HttpsigProofs.Lemmas.ParameterLoop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The charged part of a field read consists of the ordered-map searches
    and the continuing Parameters loop guards. The terminal Parameters guard
    is accounted for by the one-call bound. Dictionary searches are counted
    separately because an entry's value can itself contain Parameters. -/
inductive ReaderSearchRun (input : Slice U8) (capacity : Nat) :
    Nat → Nat → Nat → Nat → Prop where
  | skipped (forward : first ≤ last) : ReaderSearchRun input capacity first last 0 0
  | parameters (run : ParameterSearchRun input reader nodes chain result next out tests)
      (arena : nodes.val.length = capacity) :
      ReaderSearchRun input capacity reader.at.val next.at.val (tests - 1) 0
  | dictionary (parameters : ReaderSearchRun input capacity first last tests 0)
      (read : Slice.index_usize nodes index = .ok node)
      (walk : ComponentChain nodes chain.first indices)
      (valid : KeySpanValid input node.key)
      (keys : ∀ i ∈ indices, ∀ old, Slice.index_usize nodes i = .ok old → KeySpanValid input old.key)
      (width : first ≤ node.key.start.val ∧ node.key.start.val < node.key.end.val ∧ node.key.end.val ≤ last)
      (arena : nodes.val.length = capacity)
      (insert : sf.Chain.insert chain input nodes index .Overwrite = .ok (.Ok (), linked, final)) :
      ReaderSearchRun input capacity first last tests (searchKeysWithWork input nodes node.key indices).2
  | sequence (before : ReaderSearchRun input capacity first middle paramBefore dictBefore)
      (after : ReaderSearchRun input capacity middle last paramAfter dictAfter) :
      ReaderSearchRun input capacity first last (paramBefore + paramAfter) (dictBefore + dictAfter)

theorem reader_search_run_bound
    (run : ReaderSearchRun input capacity first last parameters dictionary) :
    first ≤ last ∧
      parameters ≤ (last - first) * (2 * (capacity + 1)) ∧
      dictionary ≤ (last - first) * (3 * capacity) := by
  induction run with
  | skipped forward => exact ⟨forward, Nat.zero_le _, Nat.zero_le _⟩
  | parameters run same =>
    obtain ⟨forward, bound⟩ := parameter_search_work_bound run
    rw [same] at bound
    exact ⟨forward, by omega, Nat.zero_le _⟩
  | @dictionary first last tests nodes index node indices chain linked final _ _ walk _ _ width arena _ ih =>
    obtain ⟨forward, parameters, _⟩ := ih
    obtain ⟨_, counted⟩ := search_keys_work_bound input nodes node.key indices
    have widthOctets : (keyOctets input node.key).length ≤ node.key.end.val - node.key.start.val := by
      simp [keyOctets, List.slice]
    have charged : (keyOctets input node.key).length + 2 ≤ (last - first) * 3 := by omega
    have slots := component_chain_bound walk
    rw [arena] at slots
    refine ⟨forward, parameters, ?_⟩
    calc
      _ ≤ capacity * ((last - first) * 3) := counted.trans (Nat.mul_le_mul slots charged)
      _ = (last - first) * (3 * capacity) := by ac_rfl
  | @sequence first middle paramBefore dictBefore last paramAfter dictAfter _ _ left right =>
    obtain ⟨forward, p₁, d₁⟩ := left
    obtain ⟨advance, p₂, d₂⟩ := right
    have split : last - first = (middle - first) + (last - middle) := by omega
    rw [split, Nat.add_mul, Nat.add_mul]
    exact ⟨forward.trans advance, Nat.add_le_add p₁ p₂, Nat.add_le_add d₁ d₂⟩

abbrev HasParameterWork (input : Slice U8) (capacity first last : Nat) : Prop :=
  ∃ tests, ReaderSearchRun input capacity first last tests 0

abbrev HasReaderSearchWork (input : Slice U8) (capacity first last : Nat) : Prop :=
  ∃ parameters dictionary, ReaderSearchRun input capacity first last parameters dictionary

theorem HasParameterWork.skipped (forward : first ≤ last) :
    HasParameterWork input capacity first last :=
  ⟨0, .skipped forward⟩

theorem HasParameterWork.parameters
    (trace : ParameterSearchRun input reader nodes chain result next out tests)
    (capacityEq : nodes.val.length = capacity) :
    HasParameterWork input capacity reader.at.val next.at.val :=
  ⟨tests - 1, .parameters trace capacityEq⟩

theorem HasParameterWork.append
    (left : HasParameterWork input capacity first middle)
    (right : HasParameterWork input capacity middle last) :
    HasParameterWork input capacity first last := by
  obtain ⟨l, left⟩ := left
  obtain ⟨r, right⟩ := right
  exact ⟨l + r, .sequence left right⟩

theorem HasReaderSearchWork.skipped (forward : first ≤ last) :
    HasReaderSearchWork input capacity first last :=
  ⟨0, 0, .skipped forward⟩

theorem HasReaderSearchWork.append
    (left : HasReaderSearchWork input capacity first middle)
    (right : HasReaderSearchWork input capacity middle last) :
    HasReaderSearchWork input capacity first last := by
  obtain ⟨lp, ld, left⟩ := left
  obtain ⟨rp, rd, right⟩ := right
  exact ⟨lp + rp, ld + rd, .sequence left right⟩

theorem HasReaderSearchWork.full_input
    (work : HasReaderSearchWork input capacity first last) (bound : last ≤ input.val.length) :
    HasReaderSearchWork input capacity 0 input.val.length :=
  (HasReaderSearchWork.skipped (Nat.zero_le first)).append
    (work.append (HasReaderSearchWork.skipped bound))

theorem HasParameterWork.asReaderSearchWork (work : HasParameterWork input capacity first last) :
    HasReaderSearchWork input capacity first last := by
  obtain ⟨tests, work⟩ := work
  exact ⟨tests, 0, work⟩

end HttpsigInterface
