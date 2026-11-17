import IpReassemblyContracts6

namespace IpSpec.Reassembly6.Kernel

open FictionetSpec.Ip

/-- The semantic form of zeroIf6: every arriving offset-zero fragment updates
the saved metadata. This fold retains the input order. -/
def arrivalState (fs : List Ipv6Fragment) (r : Reassembly) : Reassembly :=
  fs.foldl (fun old f => accumulate 0 (some old) (piece f)
    (if f.offset = 0 then some (zero f) else none)) r

def latestZero : List Ipv6Fragment → Option Ipv6Fragment
  | [] => none
  | f :: fs => (latestZero fs).or (if f.offset = 0 then some f else none)

theorem arrivalState_zero (fs : List Ipv6Fragment) (r : Reassembly) :
    (arrivalState fs r).zero = ((latestZero fs).map zero).or r.zero := by
  induction fs generalizing r with
  | nil => rfl
  | cons f fs ih =>
    change (arrivalState fs (accumulate 0 (some r) (piece f)
      (if f.offset = 0 then some (zero f) else none))).zero = _
    rw [ih]
    cases tail : latestZero fs with
    | none => by_cases initial : f.offset = 0 <;> simp [latestZero, tail, initial, accumulate]
    | some last => simp [latestZero, tail]

/-- The ordinary arrival fold has exactly the same fragment and end summary
as the retained-set fold. Only its offset-zero metadata selection can differ. -/
theorem arrivalState_summary (first : Ipv6Fragment) (fs : List Ipv6Fragment)
    (r before : Reassembly) (fragments : r.fragments = before.fragments)
    (last : r.last = before.last) :
    (arrivalState fs r).fragments = (accumulateSet first fs before).fragments ∧
    (arrivalState fs r).last = (accumulateSet first fs before).last := by
  induction fs generalizing r before with
  | nil => exact ⟨fragments, last⟩
  | cons f fs ih =>
    apply ih
    · simp only [accumulate, fragments]
    · simp only [accumulate, last]

theorem latestZero_mem {fs : List Ipv6Fragment} {f : Ipv6Fragment}
    (latest : latestZero fs = some f) : f ∈ fs ∧ f.offset = 0 := by
  induction fs with
  | nil => cases latest
  | cons g gs ih =>
    simp only [latestZero] at latest
    cases tail : latestZero gs with
    | some previous =>
      rw [tail] at latest
      have same : previous = f := Option.some.inj latest
      subst previous
      exact ⟨List.mem_cons_of_mem _ (ih tail).1, (ih tail).2⟩
    | none =>
      rw [tail] at latest
      by_cases offset : g.offset = 0
      · simp only [offset, ite_true, Option.none_or] at latest
        cases latest
        exact ⟨List.mem_cons_self, offset⟩
      · simp [offset] at latest

/-- When a candidate selects the last retained offset-zero arrival, its
completion and rebuilding data are backed by the actual metadata-update fold.
The selection equality is explicit: arbitrary candidate metadata is not an
invariant of an input-order receive trace. -/
theorem Candidate.arrival_kernel {cfg : Ipv6Config} {dropDuplicates : Bool}
    {fs : List Ipv6Fragment} (c : Candidate cfg dropDuplicates fs)
    (latest : latestZero fs = some c.first) :
    let retained := arrivalState fs empty
    retained.fragments = fs.map piece ∧ Finished retained c.last.stop (zero c.first) ∧
      Reassembles retained.fragments c.last.stop c.data ∧ ReassemblyEcn retained.fragments c.code := by
  have candidate := c.kernel
  have summary := arrivalState_summary c.first fs empty empty rfl rfl
  have stored : (arrivalState fs empty).zero = some (zero c.first) := by
    rw [arrivalState_zero, latest]
    rfl
  dsimp only at candidate ⊢
  have complete : Complete (arrivalState fs empty).fragments (arrivalState fs empty).last := by
    rw [summary.1, summary.2]
    exact candidate.2.1.2.1
  rw [summary.1]
  refine ⟨candidate.1, ⟨summary.2.trans candidate.2.1.1, complete, stored⟩,
    candidate.2.2.1, candidate.2.2.2⟩

namespace MetadataOrderExample

def earlier : Ipv6Fragment :=
  { IncompleteFirst.fragment with nextHeader := 59 }

def later : Ipv6Fragment :=
  { earlier with perFragment := earlier.perFragment.set 7 63 }

def packet (f : Ipv6Fragment) : Ipv6Packet :=
  { header := ⟨0, 0, 16, 44, BitVec.ofNat 8 (byteAt f.perFragment 7), 2, 3⟩,
    exts := [⟨40, .fragment 0 true 1, 59⟩],
    tail := .fragmentData 48, body := List.replicate 8 0 }

theorem errors (f : Ipv6Fragment) (member : f ∈ [earlier, later]) (e : Ipv6Error) :
    ¬ Ipv6HasError IncompleteFirst.config f.wire e := by
  have walked : ipv6Walk IncompleteFirst.config f.wire =
      { exts := [⟨40, .fragment 0 true 1, 59⟩], soft := [], result := .ok (.fragmentData 48) } := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    all_goals apply protocolWalk_eq <;> decide +kernel
  have length : f.wire.length = 56 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel
  have payload : v6PacketPayloadLength f.wire = 16 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel
  have version : v6Version f.wire = 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel
  cases e <;> simp [Ipv6HasError, walked, length, payload, version]

theorem valid (f : Ipv6Fragment) (member : f ∈ [earlier, later]) :
    Ipv6FragmentOf IncompleteFirst.config f.wire f := by
  refine ⟨?_, packet f, ⟨40, .fragment 0 true 1, 59⟩, ?_⟩
  · rintro ⟨error, problem, _⟩
    exact errors f member error problem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel

/-- A mutable Hop Limit difference alone distinguishes the saved metadata.
The ordinary fold saves the last copy; selecting the first is a different
retained-set projection. -/
theorem last_metadata : latestZero [earlier, later] = some later := by decide +kernel

theorem metadata_different : zero earlier ≠ zero later := by
  intro equal
  have same := congrArg (fun z : Zero => byteAt z.header 7) equal
  have initial : byteAt (zero earlier).header 7 = 64 := by decide +kernel
  have finalHop : byteAt (zero later).header 7 = 63 := by decide +kernel
  rw [initial, finalHop] at same
  omega

theorem arrival_differs_from_first_selection :
    (arrivalState [earlier, later] empty).zero ≠
      (accumulateSet earlier [earlier, later] empty).zero := by
  rw [arrivalState_zero, last_metadata, accumulateSet_zero]
  simp only [List.mem_cons_self, ite_true, Option.map_some, Option.some_or]
  exact fun equal => metadata_different (Option.some.inj equal).symm

end MetadataOrderExample

#print axioms arrivalState_zero
#print axioms Candidate.arrival_kernel
#print axioms MetadataOrderExample.arrival_differs_from_first_selection

end IpSpec.Reassembly6.Kernel
