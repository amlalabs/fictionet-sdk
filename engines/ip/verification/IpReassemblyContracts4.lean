import IpReassembly4

namespace IpSpec.Reassembly4

open FictionetSpec.Ip (Ipv4Datagram Ipv4Whole Ipv4MustReject ipv4Meaning SameIpv4Datagram
  Ipv4WithinTimeout Ipv4Reassembly fragStart fragEnd EcnReassembly byteAt v4Ihl)

/-! ## The reassembly kernel as a batch operation

The protocol's function contract concerns one retained set, rather than the
machine's admission policy. This projection uses the engine's fragment and
reassembly relations. It has no slot table or host-address filter.
-/

def datagramPiece (f : Ipv4Datagram) : Fragment :=
  { start := fragStart f, bytes := f.payload, more := f.header.mf,
    ecn := f.header.tos.toNat % 4 }

def batchLast : List Ipv4Datagram → Option Nat
  | [] => none
  | f :: fs => (batchLast fs).or (if f.header.mf then none else some (fragEnd f))

def batchFirst (fs : List Ipv4Datagram) : Option Ipv4Datagram :=
  fs.reverse.find? (fun f => f.header.fragmentOffset.toNat == 0)

def batchState (fs : List Ipv4Datagram) : Reassembly :=
  { first := 0, fragments := fs.map datagramPiece, last := batchLast fs,
    zero := none, abandoned := false }

theorem datagramPiece_finish (f : Ipv4Datagram) : (datagramPiece f).finish = fragEnd f := rfl

theorem batchLast_append (fs : List Ipv4Datagram) (f : Ipv4Datagram) :
    batchLast (fs ++ [f]) = FinalEnd (batchLast fs) (datagramPiece f) := by
  induction fs with
  | nil => cases more : f.header.mf <;> simp [batchLast, FinalEnd, datagramPiece, Fragment.finish,
      fragEnd, more]
  | cons g gs ih =>
    cases more : f.header.mf <;>
      simp [batchLast, ih, FinalEnd, datagramPiece, more]

/-- The summary is exactly the engine accumulator, including its last-fragment
end policy. The semantic header is retained separately by `batchFirst`. -/
theorem batchState_append (fs : List Ipv4Datagram) (f : Ipv4Datagram) :
    batchState (fs ++ [f]) =
      accumulate 0 (some (batchState fs)) (datagramPiece f) none := by
  simp [batchState, batchLast_append, accumulate]

theorem batchState_fold (fs : List Ipv4Datagram) :
    fs.foldl (fun r f => accumulate 0 (some r) (datagramPiece f) none) (batchState []) =
      batchState fs := by
  induction fs using List.reverseRecOn with
  | nil => rfl
  | append_singleton fs f ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih, batchState_append]

theorem datagramPiece_of_meaning (p : List UInt8) : datagramPiece (meaningOf p) = piece4 p := by
  unfold datagramPiece
  rw [fragStart_of, ecn_of]
  rfl

theorem batchLast_mem {fs : List Ipv4Datagram} {n : Nat} (h : batchLast fs = some n) :
    ∃ f ∈ fs, f.header.mf = false ∧ fragEnd f = n := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    simp only [batchLast] at h
    cases old : batchLast fs with
    | some m =>
      rw [old] at h
      have same : m = n := by simpa using h
      subst m
      obtain ⟨g, mem, more, last⟩ := ih old
      exact ⟨g, List.mem_cons_of_mem _ mem, more, last⟩
    | none =>
      rw [old] at h
      cases more : f.header.mf with
      | true => simp [more] at h
      | false => exact ⟨f, by simp, more, by simpa [more] using h⟩

theorem batchLast_complete {fs : List Ipv4Datagram} {n : Nat}
    (last : ∃ f ∈ fs, f.header.mf = false)
    (ends : ∀ f ∈ fs, f.header.mf = false → fragEnd f = n) :
    batchLast fs = some n := by
  induction fs with
  | nil => obtain ⟨f, mem, _⟩ := last; cases mem
  | cons f fs ih =>
    by_cases later : ∃ g ∈ fs, g.header.mf = false
    · have rest := ih later (fun g mem => ends g (List.mem_cons_of_mem _ mem))
      simp [batchLast, rest]
    · have tail : batchLast fs = none := by
        cases found : batchLast fs with
        | none => rfl
        | some m =>
          obtain ⟨g, mem, more, _⟩ := batchLast_mem found
          exact False.elim (later ⟨g, mem, more⟩)
      obtain ⟨g, mem, more⟩ := last
      rcases List.mem_cons.mp mem with same | mem
      · subst same
        simp [batchLast, tail, more, ends g (by simp) more]
      · exact False.elim (later ⟨g, mem, more⟩)

theorem batchFirst_mem {fs : List Ipv4Datagram} {f : Ipv4Datagram}
    (h : batchFirst fs = some f) : f ∈ fs ∧ fragStart f = 0 := by
  have mem := List.mem_of_find?_eq_some h
  have pred := List.find?_some h
  refine ⟨List.mem_reverse.mp mem, ?_⟩
  have zero : f.header.fragmentOffset.toNat = 0 := by simpa using pred
  simp [fragStart, zero]

theorem batchFirst_exists {fs : List Ipv4Datagram}
    (zero : ∃ f ∈ fs, fragStart f = 0) : ∃ f, batchFirst fs = some f := by
  have some' : (batchFirst fs).isSome := by
    rw [batchFirst, List.find?_isSome]
    obtain ⟨f, mem, start⟩ := zero
    refine ⟨f, List.mem_reverse.mpr mem, ?_⟩
    simp only [fragStart] at start
    have offset : f.header.fragmentOffset.toNat = 0 := by omega
    simp [offset]
  exact Option.isSome_iff_exists.mp some'

def BatchInputs (fs : List Ipv4Datagram) : Prop :=
  (∀ f ∈ fs, ¬ Ipv4Whole f ∧ ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f) ∧
  ∀ a ∈ fs, ∀ c ∈ fs, SameIpv4Datagram a c

def batchResult (first : Ipv4Datagram) (n code : Nat) (out : List UInt8) : Ipv4Datagram :=
  { header :=
      { first.header with
        mf := false
        fragmentOffset := 0
        tos := BitVec.ofNat 8 (first.header.tos.toNat / 4 * 4 + code)
        totalLength := BitVec.ofNat 16 (first.header.ihl.toNat * 4 + n) }
    payload := out }

theorem batchResult_of_meaning (p : List UInt8) (n code : Nat) (out : List UInt8) :
    batchResult (meaningOf p) n code out = rebuilt p n code out := by
  have byte := byteAt_lt p 1
  simp only [batchResult, meaningOf, datagramOf, rebuilt, FictionetSpec.Ip.v4Tos,
    BitVec.toNat_ofNat, Nat.reducePow, v4Ihl, Nat.mod_mod,
    Nat.mod_eq_of_lt byte]
  rfl

noncomputable def batch (timeout : Nat) (fs : List (Nat × Ipv4Datagram)) :
    Option Ipv4Datagram := by
  classical
  let ds := fs.map Prod.snd
  let r := batchState ds
  exact if BatchInputs ds ∧ Ipv4WithinTimeout timeout fs then
    match batchFirst ds, r.last with
    | some first, some n =>
      if Complete r.fragments r.last ∧ first.header.ihl.toNat * 4 + n ≤ 65535 then
        if h : ∃ out code, Reassembles r.fragments n out ∧ ReassemblyEcn r.fragments code then
          some (batchResult first n h.choose_spec.choose h.choose)
        else none
      else none
    | _, _ => none
  else none

theorem batch_sound {timeout : Nat} {fs : List (Nat × Ipv4Datagram)} {out : Ipv4Datagram}
    (h : batch timeout fs = some out) :
    Ipv4WithinTimeout timeout fs ∧ Ipv4Reassembly (fs.map Prod.snd) out := by
  classical
  unfold batch at h
  dsimp only at h
  split at h
  next valid =>
    split at h
    next first n firstEq lastEq =>
      split at h
      next finished =>
        split at h
        next available =>
          cases h
          -- The witnesses selected by the operation obey these same relations.
          have chosen := available.choose_spec.choose_spec
          obtain ⟨firstMem, firstZero⟩ := batchFirst_mem firstEq
          obtain ⟨last, lastMem, lastMore, lastEnd⟩ := batchLast_mem lastEq
          refine ⟨valid.2, valid.1.1, n, first, last, valid.1.2,
            firstMem, firstZero, lastMem, lastMore, lastEnd, ?_, finished.2, ?_, ?_, ?_,
            chosen.1.1, ?_⟩
          · obtain ⟨m, known, cover⟩ := finished.1
            have same : m = n := Option.some.inj (known.symm.trans lastEq)
            subst same
            intro i inside
            obtain ⟨g, mem, low, high⟩ := cover i inside
            obtain ⟨f, fm, rfl⟩ := List.mem_map.mp mem
            exact ⟨f, fm, low, high⟩
          · have codeBound := chosen.2.1
            have tosBound := first.header.tos.isLt
            have resultEcn : (batchResult first n available.choose_spec.choose
                available.choose).header.tos.toNat % 4 = available.choose_spec.choose := by
              simp only [batchResult, BitVec.toNat_ofNat, Nat.reducePow]
              omega
            change EcnReassembly _ _
            rw [resultEcn]
            simpa only [ReassemblyEcn, batchState, List.map_map, Function.comp_def,
              datagramPiece] using chosen.2
          · have tos := first.header.tos.isLt
            have codeBound := chosen.2.1
            simp only [batchResult, BitVec.toNat_ofNat, Nat.reducePow]
            omega
          · rfl
          · intro i inside
            have insideData : i < available.choose.length := by rw [chosen.1.1]; exact inside
            obtain ⟨g, mem, byte⟩ := chosen.1.2 i available.choose[i]
              (List.getElem?_eq_getElem insideData)
            obtain ⟨f, fm, rfl⟩ := List.mem_map.mp mem
            unfold Fragment.byteAt at byte
            split at byte
            next low =>
              obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp byte
              change fragStart f ≤ i at low
              change i - fragStart f < f.payload.length at within
              refine ⟨f, fm, low, ?_, ?_⟩
              · change i < fragStart f + f.payload.length
                omega
              · exact (List.getElem?_eq_getElem insideData).trans byte.symm
            next => cases byte
        next => cases h
      next => cases h
    all_goals cases h
  next => cases h

theorem batch_delivers {timeout : Nat} {fs : List (Nat × Ipv4Datagram)} {n : Nat}
    {first : Ipv4Datagram}
    (complete : FictionetSpec.Ip.Ipv4FragmentsComplete (fs.map Prod.snd) n)
    (valid : ∀ f ∈ fs.map Prod.snd, ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f)
    (compatible : ¬ ((∃ f ∈ fs, f.2.header.tos.toNat % 4 = 0) ∧
      (∃ f ∈ fs, f.2.header.tos.toNat % 4 = 3)))
    (within : Ipv4WithinTimeout timeout fs) (firstMem : first ∈ fs.map Prod.snd)
    (firstZero : fragStart first = 0) (small : first.header.ihl.toNat * 4 + n ≤ 576) :
    ∃ out, batch timeout fs = some out := by
  classical
  let ds := fs.map Prod.snd
  have inputs : BatchInputs ds :=
    ⟨fun f mem => ⟨complete.1 f mem, valid f mem⟩, complete.2.1⟩
  have lastEq : batchLast ds = some n := batchLast_complete complete.2.2.2.1 complete.2.2.2.2.1
  obtain ⟨zero, zeroEq⟩ := batchFirst_exists ⟨first, firstMem, firstZero⟩
  have stateComplete : Complete (batchState ds).fragments (batchState ds).last := by
    refine ⟨n, lastEq, fun i inside => ?_⟩
    obtain ⟨f, mem, low, high⟩ := complete.2.2.2.2.2.2 i inside
    exact ⟨datagramPiece f, List.mem_map_of_mem mem, low, high⟩
  have sized : zero.header.ihl.toNat * 4 + n ≤ 65535 := by
    have bound := zero.header.ihl.isLt
    omega
  have codes : ∀ f ∈ (batchState ds).fragments, f.ecn < 4 := by
    intro f mem
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
    change d.header.tos.toNat % 4 < 4
    omega
  have compatible' : ¬ (0 ∈ (batchState ds).fragments.map Fragment.ecn ∧
      3 ∈ (batchState ds).fragments.map Fragment.ecn) := by
    have translate : ∀ c, c ∈ (batchState ds).fragments.map Fragment.ecn →
        ∃ f ∈ fs, f.2.header.tos.toNat % 4 = c := by
      intro c mem
      obtain ⟨g, gm, code⟩ := List.mem_map.mp mem
      obtain ⟨d, dm, rfl⟩ := List.mem_map.mp gm
      obtain ⟨tf, tm, rfl⟩ := List.mem_map.mp dm
      exact ⟨tf, tm, code⟩
    intro mixed
    exact compatible ⟨translate 0 mixed.1, translate 3 mixed.2⟩
  obtain ⟨code, ecn⟩ := reassemblyEcn_available _ codes compatible'
  obtain ⟨data, built⟩ := reassembles_exists stateComplete lastEq
  have available : ∃ data code, Reassembles (batchState ds).fragments n data ∧
      ReassemblyEcn (batchState ds).fragments code := ⟨data, code, built, ecn⟩
  unfold batch
  dsimp only
  split
  next accepted =>
    change ∃ out, (match batchFirst ds, (batchState ds).last with
      | some first, some n =>
        if Complete (batchState ds).fragments (batchState ds).last ∧
            first.header.ihl.toNat * 4 + n ≤ 65535 then
          if h : ∃ data code, Reassembles (batchState ds).fragments n data ∧
            ReassemblyEcn (batchState ds).fragments code then
            some (batchResult first n h.choose_spec.choose h.choose) else none
        else none
      | _, _ => none) = some out
    rw [zeroEq, show (batchState ds).last = some n from lastEq]
    dsimp only
    split
    next finished => exact ⟨_, rfl⟩
    next denied =>
      exact False.elim (denied ⟨by simpa only [batchState, lastEq] using stateComplete, sized⟩)
  next denied => exact False.elim (denied ⟨inputs, within⟩)

theorem batch_contract (timeout : Nat) (positive : 0 < timeout) :
    FictionetSpec.Ip.Ipv4ReassemblyContract timeout (batch timeout) := by
  refine ⟨positive, fun _ _ h => batch_sound h, ?_⟩
  intro fs n first complete valid _ compatible within member zero small
  exact batch_delivers complete valid compatible within member zero small

#print axioms batchState_fold
#print axioms batch_contract

def batchDeadline (timeout : Nat) (fs : List (Nat × Ipv4Datagram)) : Nat :=
  (fs.head?.map Prod.fst).getD 0 + timeout

theorem batchDeadline_cons (timeout : Nat) (tf : Nat × Ipv4Datagram)
    (fs : List (Nat × Ipv4Datagram)) : batchDeadline timeout (tf :: fs) = tf.1 + timeout := rfl

theorem batchDeadline_trace_within {timeout : Nat} {fs : List (Nat × Ipv4Datagram)}
    (trace : FictionetSpec.Ip.Ipv4DeadlineTrace (batchDeadline timeout) fs) :
    Ipv4WithinTimeout timeout fs := by
  cases fs with
  | nil => intro a mem; cases mem
  | cons first rest =>
    intro a ma c mc
    obtain ⟨i, ai⟩ := List.mem_iff_getElem?.mp ma
    obtain ⟨j, cj⟩ := List.mem_iff_getElem?.mp mc
    have before := (trace j c.1 c.2 cj).1
    simp only [List.take_succ_cons, batchDeadline_cons] at before
    have earliest : first.1 ≤ a.1 := by
      by_cases zero : i = 0
      · subst zero; simp only [List.getElem?_cons_zero] at ai; cases ai; exact Nat.le_refl _
      · exact (trace i a.1 a.2 ai).2.2 0 first.1 first.2 (by omega) rfl
    omega

noncomputable def timedBatch (timeout now : Nat) (fs : List (Nat × Ipv4Datagram)) :
    Option Ipv4Datagram := by
  classical
  exact if FictionetSpec.Ip.Ipv4DeadlineTrace (batchDeadline timeout) fs ∧
      (∀ a ∈ fs, a.1 ≤ now) ∧ now < batchDeadline timeout fs then batch timeout fs else none

noncomputable def batchRetained (timeout now : Nat) (fs : List (Nat × Ipv4Datagram)) :
    List (Nat × Ipv4Datagram) := by
  classical
  exact if batchDeadline timeout fs ≤ now ∨ (timedBatch timeout now fs).isSome then [] else fs

theorem timedBatch_contract (timeout : Nat) (positive : 0 < timeout) :
    FictionetSpec.Ip.Ipv4TimedReassemblyContract (batchDeadline timeout)
      (timedBatch timeout) (batchRetained timeout) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t f
    simp only [batchDeadline_cons]
    omega
  · intro fs t f nonempty _ _ before
    cases fs with
    | nil => exact absurd rfl nonempty
    | cons first rest => simpa only [List.cons_append, batchDeadline_cons] using before
  · intro now fs result delivered
    unfold timedBatch at delivered
    split at delivered
    next alive => exact ⟨alive.1, alive.2.1, alive.2.2, (batch_sound delivered).2⟩
    next => cases delivered
  · intro now fs expired
    have dead : timedBatch timeout now fs = none := by
      unfold timedBatch
      split
      next alive => exact False.elim (Nat.not_lt_of_ge expired alive.2.2)
      next => rfl
    exact ⟨dead, by simp [batchRetained, expired]⟩
  · intro now fs f member
    unfold batchRetained at member
    split at member
    next => cases member
    next => exact member
  · intro now fs result delivered
    simp [batchRetained, delivered]
  · intro now fs n first trace arrived alive complete valid _ compatible member zero small
    have within := batchDeadline_trace_within trace
    have compatible' : ¬ ((∃ f ∈ fs, f.2.header.tos.toNat % 4 = 0) ∧
        (∃ f ∈ fs, f.2.header.tos.toNat % 4 = 3)) := by
      simpa only [List.mem_map] using compatible
    obtain ⟨result, delivered⟩ := batch_delivers complete valid compatible' within member zero small
    refine ⟨result, ?_⟩
    unfold timedBatch
    split
    next => exact delivered
    next denied => exact False.elim (denied ⟨trace, arrived, alive⟩)

#print axioms timedBatch_contract

end IpSpec.Reassembly4
