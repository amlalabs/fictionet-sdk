import IpReassembly6

/-!
# IPv6 retained-set reassembly kernel contracts

`Kernel.batch_contract` constructs the protocol's functional reassembly
contract from the engine's fragment accumulator, completion, octet-choice,
ECN and rebuild relations. `Kernel.batch_kernel` exposes that accumulator
state for every result. The selected offset-zero metadata comes from the
retained set. Machine admission, duplicate disposal and the selection made
by a particular receive trace are covered separately by `IpReassembly6`.

`IncompleteFirst` demonstrates why the minimum-delivery clause must respect
the RFC 7112 profile's permitted rejection of incomplete first headers.
-/

set_option maxRecDepth 4096

namespace IpSpec.Reassembly6

open FictionetSpec.Ip (Ipv6Config Ipv6Fragment Ipv6ExtEntry walkChain ipv6Walk ipv6Meaning
  Ipv6FragmentOf)

theorem protocolWalk_eq {a b : FictionetSpec.Ip.ChainWalk}
    (exts : a.exts = b.exts) (soft : a.soft = b.soft) (result : a.result = b.result) : a = b := by
  cases a
  cases b
  cases exts
  cases soft
  cases result
  rfl

/-- Every extension-header position returned by the protocol walker is at or
after the position at which that walk began. -/
theorem protocol_walkChain_position {cfg : Ipv6Config} {pl nh nhPos pos base : Nat}
    {fromHeader : Bool} {l : List UInt8} {e : Ipv6ExtEntry}
    (member : e ∈ (walkChain cfg pl nh nhPos fromHeader pos l base).exts) : pos ≤ e.pos := by
  rw [walkChain] at member
  split at member
  · cases member
  · split at member
    · cases member
    · split at member
      · split at member
        · cases member
        · split at member
          · dsimp only at member
            split at member
            · split at member
              · cases member
              · dsimp only at member
                rcases List.mem_cons.mp member with same | later
                · cases same; exact Nat.le_refl _
                · have bound := protocol_walkChain_position later
                  omega
            · split at member
              · cases member
              · dsimp only at member
                rcases List.mem_cons.mp member with same | later
                · cases same; exact Nat.le_refl _
                · have bound := protocol_walkChain_position later
                  omega
          · cases member
      · split at member
        · split at member
          · cases member
          · split at member
            · cases member
            · dsimp only at member
              split at member
              · cases member
              · split at member
                · dsimp only at member
                  rcases List.mem_cons.mp member with same | later
                  · cases same; exact Nat.le_refl _
                  · have bound := protocol_walkChain_position later
                    omega
                · generalize errorsEq :
                    ((if FictionetSpec.Ip.be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then
                        [FictionetSpec.Ip.Ipv6Error.fragmentMisaligned] else []) ++
                      if (if FictionetSpec.Ip.be16 l 2 / 8 = 0 then pos - 40 else 0) +
                          8 * (FictionetSpec.Ip.be16 l 2 / 8) + (l.length - 8) > 65535 then
                        [FictionetSpec.Ip.Ipv6Error.fragmentTooLong (pos + 2)] else []) = errs at member
                  generalize softEq :
                    (if FictionetSpec.Ip.be16 l 2 / 8 = 0 ∧
                        ¬ FictionetSpec.Ip.chainComplete cfg (FictionetSpec.Ip.byteAt l 0) (l.drop 8) then
                      [FictionetSpec.Ip.Ipv6Error.firstFragmentIncomplete] else []) = soft at member
                  split at member
                  · simp only [List.mem_singleton] at member
                    cases member
                    exact Nat.le_refl _
                  · cases member
        · repeat' split at member
          all_goals cases member
termination_by l.length
decreasing_by
  all_goals simp [List.length_drop]
  all_goals omega

theorem protocol_walk_position {cfg : Ipv6Config} {b : List UInt8} {e : Ipv6ExtEntry}
    (member : e ∈ (ipv6Walk cfg b).exts) : 40 ≤ e.pos := by
  unfold ipv6Walk at member
  split at member
  · split at member
    · dsimp only at member
      split at member <;> cases member
    · cases member
  · exact protocol_walkChain_position member

theorem valid_fragment_shape {cfg : Ipv6Config} {f : Ipv6Fragment}
    (valid : Ipv6FragmentOf cfg f.wire f) :
    40 ≤ f.perFragment.length ∧ f.nhField < f.perFragment.length := by
  obtain ⟨_, p, e, meaning, member, _, _, _, _, headerPrefix, _, _, field⟩ := valid
  have exts : p.exts = (ipv6Walk cfg f.wire).exts := by
    unfold ipv6Meaning at meaning
    split at meaning
    · split at meaning
      · cases meaning; rfl
      · cases meaning
    · cases meaning
  have position : 40 ≤ e.pos := protocol_walk_position (by rw [← exts]; exact member)
  have lengthWire : f.wire.length = f.perFragment.length + 8 + f.data.length := by
    simp [Ipv6Fragment.wire, FictionetSpec.Ip.natBytes, List.length_append]
    omega
  have prefixLength := congrArg List.length headerPrefix
  simp only [List.length_take] at prefixLength
  have samePosition : e.pos = f.perFragment.length := by omega
  refine ⟨by omega, ?_⟩
  rw [field]
  cases previous : (p.exts.filter (fun h => h.pos < e.pos)).getLast? with
  | none => simp only; omega
  | some h =>
    have hm := List.mem_of_getLast? previous
    have before := (List.mem_filter.mp hm).2
    simp only [decide_eq_true_eq] at before
    simpa only [samePosition] using before

#print axioms protocol_walkChain_position
#print axioms valid_fragment_shape

namespace Kernel

open FictionetSpec.Ip (SameIpv6Packet Ipv6Overlap Ipv6Reassembly EcnReassembly
  v6TrafficClass slice overwrite natBytes)

def piece (f : Ipv6Fragment) : Fragment :=
  { start := f.start, bytes := f.data, more := f.more,
    ecn := v6TrafficClass f.perFragment % 4 }

def zero (f : Ipv6Fragment) : Zero :=
  { header := f.perFragment.set f.nhField (UInt8.ofNat f.nextHeader),
    nextHeaderField := f.nhField, nextHeader := f.nextHeader,
    invoking := f.wire, reportable := false, linkGroup := false }

/-- Metadata and retained fragment checks, before choosing any reassembled
octets. Coverage and octet choice use the engine's reassembly predicates. -/
structure Sources (cfg : Ipv6Config) (dropDuplicates : Bool) (fs : List Ipv6Fragment)
    (first last : Ipv6Fragment) : Prop where
  valid : ∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f
  first_mem : first ∈ fs
  first_zero : first.offset = 0
  last_mem : last ∈ fs
  last_final : last.more = false
  same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv6Packet a b
  apart : ∀ (i j : Nat) (a b : Ipv6Fragment), i ≠ j → fs[i]? = some a → fs[j]? = some b →
    ¬ Ipv6Overlap dropDuplicates a b
  ends : ∀ f ∈ fs, f.stop ≤ last.stop
  finals : ∀ f ∈ fs, f.more = false → f.stop = last.stop
  complete : Complete (fs.map piece) (some last.stop)
  times : ∀ a ∈ fs, ∀ b ∈ fs, b.arrival ≤ a.arrival + 60

theorem octets_agree {cfg : Ipv6Config} {dropDuplicates : Bool} {fs : List Ipv6Fragment}
    {first last a b : Ipv6Fragment} (sources : Sources cfg dropDuplicates fs first last)
    (am : a ∈ fs) (bm : b ∈ fs) {position : Nat}
    (al : a.start ≤ position) (ah : position < a.stop)
    (bl : b.start ≤ position) (bh : position < b.stop) :
    a.offset = b.offset ∧ a.data = b.data := by
  classical
  obtain ⟨i, ai⟩ := List.mem_iff_getElem?.mp am
  obtain ⟨j, bj⟩ := List.mem_iff_getElem?.mp bm
  by_cases indices : i = j
  · subst j
    have same := Option.some.inj (ai.symm.trans bj)
    subst b
    exact ⟨rfl, rfl⟩
  · have separate := sources.apart i j a b indices ai bj
    by_cases identical : dropDuplicates = true ∧ a.offset = b.offset ∧ a.data = b.data ∧ a.more = b.more
    · exact ⟨identical.2.1, identical.2.2.1⟩
    · apply False.elim
      apply separate
      refine ⟨?_, ?_, ?_, ?_, identical⟩ <;> omega

theorem pieces_placed {cfg : Ipv6Config} {dropDuplicates : Bool} {fs : List Ipv6Fragment}
    {first last : Ipv6Fragment} (sources : Sources cfg dropDuplicates fs first last)
    {data : List UInt8} (built : Reassembles (fs.map piece) last.stop data) :
    ∀ f ∈ fs, (data.drop f.start).take f.data.length = f.data := by
  intro f fm
  apply placed
  intro i inside
  have fin := sources.ends f fm
  have outLength := built.1
  have location : f.start + i < data.length := by
    change f.start + f.data.length ≤ last.stop at fin
    omega
  obtain ⟨g, gm, sourceByte⟩ := built.2 (f.start + i) data[f.start + i]
    (List.getElem?_eq_getElem location)
  obtain ⟨other, om, rfl⟩ := List.mem_map.mp gm
  obtain ⟨low, high, byte⟩ := byteAt_some sourceByte
  change other.start ≤ f.start + i at low
  change f.start + i < other.stop at high
  change other.data[f.start + i - other.start]? = some data[f.start + i] at byte
  have agree := octets_agree sources fm om (by omega) (by
    change f.start + i < f.start + f.data.length
    omega) low high
  have starts : f.start = other.start := by simp only [Ipv6Fragment.start, agree.1]
  have index : f.start + i - other.start = i := by omega
  rw [index, ← agree.2] at byte
  exact (List.getElem?_eq_getElem location).trans byte.symm

structure Candidate (cfg : Ipv6Config) (dropDuplicates : Bool) (fs : List Ipv6Fragment) where
  first : Ipv6Fragment
  last : Ipv6Fragment
  data : List UInt8
  code : Nat
  sources : Sources cfg dropDuplicates fs first last
  built : Reassembles (fs.map piece) last.stop data
  ecn : ReassemblyEcn (fs.map piece) code
  sized : first.perFragment.length - 40 + last.stop ≤ 65535

def selectedZero (first f : Ipv6Fragment) : Option Zero :=
  if f = first then some (zero f) else none

def accumulateSet (first : Ipv6Fragment) (fs : List Ipv6Fragment) (r : Reassembly) : Reassembly :=
  fs.foldl (fun r f => accumulate 0 (some r) (piece f) (selectedZero first f)) r

def empty : Reassembly := ⟨0, [], none, none, false⟩

theorem accumulateSet_fragments (first : Ipv6Fragment) (fs : List Ipv6Fragment) (r : Reassembly) :
    (accumulateSet first fs r).fragments = r.fragments ++ fs.map piece := by
  induction fs generalizing r with
  | nil => simp [accumulateSet]
  | cons f fs ih =>
    change (accumulateSet first fs (accumulate 0 (some r) (piece f) (selectedZero first f))).fragments = _
    rw [ih]
    simp [accumulate, List.append_assoc]

theorem accumulateSet_zero (first : Ipv6Fragment) (fs : List Ipv6Fragment) (r : Reassembly) :
    (accumulateSet first fs r).zero = if first ∈ fs then some (zero first) else r.zero := by
  classical
  induction fs generalizing r with
  | nil => simp [accumulateSet]
  | cons f fs ih =>
    change (accumulateSet first fs (accumulate 0 (some r) (piece f) (selectedZero first f))).zero = _
    rw [ih]
    by_cases later : first ∈ fs
    · simp [later]
    · by_cases same : f = first
      · subst f
        simp [later, selectedZero, accumulate]
      · have other : first ≠ f := Ne.symm same
        simp [later, same, other, selectedZero, accumulate]

theorem accumulateSet_last (first : Ipv6Fragment) (fs : List Ipv6Fragment) (r : Reassembly) (n : Nat)
    (ends : ∀ f ∈ fs, f.more = false → f.stop = n)
    (initial : r.last = none ∨ r.last = some n)
    (final : r.last = some n ∨ ∃ f ∈ fs, f.more = false) :
    (accumulateSet first fs r).last = some n := by
  induction fs generalizing r with
  | nil =>
    rcases final with known | ⟨f, member, _⟩
    · exact known
    · cases member
  | cons f fs ih =>
    change (accumulateSet first fs (accumulate 0 (some r) (piece f) (selectedZero first f))).last = _
    have tail : ∀ g ∈ fs, g.more = false → g.stop = n :=
      fun g member => ends g (List.mem_cons_of_mem _ member)
    cases more : f.more with
    | false =>
      have end' := ends f (by simp) more
      have known : (accumulate 0 (some r) (piece f) (selectedZero first f)).last = some n := by
        simpa only [accumulate, FinalEnd, piece, Fragment.finish, Ipv6Fragment.stop,
          Ipv6Fragment.start, more, Bool.false_eq_true, ite_false] using congrArg some end'
      exact ih _ tail (Or.inr known) (Or.inl known)
    | true =>
      have kept : (accumulate 0 (some r) (piece f) (selectedZero first f)).last = r.last := by
        simp [accumulate, FinalEnd, piece, more]
      apply ih _ tail (by rw [kept]; exact initial)
      rcases final with known | ⟨g, member, last⟩
      · exact Or.inl (kept.trans known)
      · rcases List.mem_cons.mp member with same | member
        · subst g; rw [more] at last; cases last
        · exact Or.inr ⟨g, member, last⟩

/-- Every candidate is backed by the engine's actual accumulator and completion
relation. Offset-zero metadata is selected from the retained set; this kernel
statement makes no assertion about machine admission or duplicate policy. -/
theorem Candidate.kernel {cfg : Ipv6Config} {dropDuplicates : Bool} {fs : List Ipv6Fragment}
    (c : Candidate cfg dropDuplicates fs) :
    let r := accumulateSet c.first fs empty
    r.fragments = fs.map piece ∧ Finished r c.last.stop (zero c.first) ∧
      Reassembles r.fragments c.last.stop c.data ∧ ReassemblyEcn r.fragments c.code := by
  dsimp only
  have fragments : (accumulateSet c.first fs empty).fragments = fs.map piece := by
    rw [accumulateSet_fragments]; rfl
  have last := accumulateSet_last c.first fs empty c.last.stop c.sources.finals
    (Or.inl rfl) (Or.inr ⟨c.last, c.sources.last_mem, c.sources.last_final⟩)
  have first : (accumulateSet c.first fs empty).zero = some (zero c.first) := by
    rw [accumulateSet_zero]
    simp only [c.sources.first_mem, ite_true]
  refine ⟨fragments, ⟨last, ?_, first⟩, ?_, ?_⟩
  · rw [fragments, last]; exact c.sources.complete
  · rw [fragments]; exact c.built
  · rw [fragments]; exact c.ecn

def Candidate.output {cfg : Ipv6Config} {dropDuplicates : Bool} {fs : List Ipv6Fragment}
    (c : Candidate cfg dropDuplicates fs) : List UInt8 := rebuildEcn6 (zero c.first) c.data c.code

theorem Candidate.sound {cfg : Ipv6Config} {dropDuplicates : Bool} {fs : List Ipv6Fragment}
    (c : Candidate cfg dropDuplicates fs) :
    (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) ∧ Ipv6Reassembly dropDuplicates fs c.output := by
  obtain ⟨long, field⟩ := valid_fragment_shape (c.sources.valid c.first c.sources.first_mem)
  have headerLength : (zero c.first).header.length = c.first.perFragment.length :=
    List.length_set ..
  have zlong : 40 ≤ (zero c.first).header.length := by omega
  have tc := rebuilt_ecn (zero c.first) c.data c.code zlong c.ecn.1
  have split := rebuild_split (zero c.first) c.data c.code zlong
  rw [headerLength, c.built.1] at split
  have headersLength :
      (((((zero c.first).header.set 4 (UInt8.ofNat ((c.first.perFragment.length + c.last.stop - 40) / 256))).set 5
        (UInt8.ofNat (c.first.perFragment.length + c.last.stop - 40))).set 1
        (UInt8.ofNat (FictionetSpec.Ip.byteAt (zero c.first).header 1 / 64 * 64 + c.code * 16 +
          FictionetSpec.Ip.byteAt (zero c.first).header 1 % 16)))).length = c.first.perFragment.length := by
    simp only [List.length_set]; exact headerLength
  refine ⟨c.sources.valid, c.first, c.last, c.sources.first_mem, c.sources.first_zero,
    c.sources.last_mem, c.sources.last_final, c.sources.same, c.sources.apart,
    c.sources.ends, c.sources.finals, ?_, c.sources.times, ?_, ?_⟩
  · obtain ⟨n, known, covered⟩ := c.sources.complete
    have same := Option.some.inj known
    subst n
    intro i inside
    obtain ⟨g, gm, low, high⟩ := covered i inside
    obtain ⟨f, fm, rfl⟩ := List.mem_map.mp gm
    exact ⟨f, fm, low, high⟩
  · rw [show v6TrafficClass c.output % 4 = c.code from tc]
    simpa only [ReassemblyEcn, List.map_map, Function.comp_def, piece] using c.ecn
  · dsimp only
    rw [show v6TrafficClass c.output % 4 = c.code from tc]
    refine ⟨c.sized, ?_, ?_, ?_⟩
    · change (rebuildEcn6 (zero c.first) c.data c.code).take _ = _
      rw [split, List.take_left' headersLength]
      have lengthEq : c.first.perFragment.length + c.last.stop - 40 =
          c.first.perFragment.length - 40 + c.last.stop := by omega
      simp only [zero, lengthEq]
      exact header_eq c.first.perFragment c.first.nhField (UInt8.ofNat c.first.nextHeader)
        (c.first.perFragment.length - 40 + c.last.stop) c.code field long
    · change (rebuildEcn6 (zero c.first) c.data c.code).length = _
      rw [split, List.length_append, headersLength, c.built.1]
    · intro f fm
      change slice (rebuildEcn6 (zero c.first) c.data c.code)
        (c.first.perFragment.length + f.start) f.data.length = f.data
      obtain ⟨headers, len, parts⟩ : ∃ headers : List UInt8,
          headers.length = c.first.perFragment.length ∧
            rebuildEcn6 (zero c.first) c.data c.code = headers ++ c.data :=
        ⟨_, headersLength, split⟩
      rw [parts]
      unfold slice
      rw [← len, List.drop_length_add_append]
      exact pieces_placed c.sources c.built f fm

noncomputable def batch (cfg : Ipv6Config) (dropDuplicates : Bool) (fs : List Ipv6Fragment) :
    Option (List UInt8) := by
  classical
  exact if h : Nonempty (Candidate cfg dropDuplicates fs) then some (Classical.choice h).output else none

theorem batch_sound {cfg : Ipv6Config} {dropDuplicates : Bool} {fs : List Ipv6Fragment}
    {r : List UInt8} (delivered : batch cfg dropDuplicates fs = some r) :
    (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) ∧ Ipv6Reassembly dropDuplicates fs r := by
  classical
  unfold batch at delivered
  split at delivered
  next available => cases delivered; exact (Classical.choice available).sound
  next => cases delivered

theorem batch_kernel {cfg : Ipv6Config} {dropDuplicates : Bool} {fs : List Ipv6Fragment}
    {r : List UInt8} (delivered : batch cfg dropDuplicates fs = some r) :
    ∃ first last data code, first ∈ fs ∧ last ∈ fs ∧
      let retained := accumulateSet first fs empty
      Finished retained last.stop (zero first) ∧
      Reassembles retained.fragments last.stop data ∧ ReassemblyEcn retained.fragments code ∧
      r = rebuildEcn6 (zero first) data code := by
  classical
  unfold batch at delivered
  split at delivered
  next available =>
    cases delivered
    let c := Classical.choice available
    have kernel := c.kernel
    exact ⟨c.first, c.last, c.data, c.code, c.sources.first_mem, c.sources.last_mem,
      kernel.2.1, kernel.2.2.1, kernel.2.2.2, rfl⟩
  next => cases delivered

theorem batch_complete {cfg : Ipv6Config} {dropDuplicates : Bool} {fs : List Ipv6Fragment}
    {r : List UInt8} (valid : ∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f)
    (reassembled : Ipv6Reassembly dropDuplicates fs r) :
    ∃ out, batch cfg dropDuplicates fs = some out := by
  classical
  obtain ⟨first, last, fm, fz, lm, lf, same, apart, ends, finals, cover, times, ecn,
    sized, header, length, bytes⟩ := reassembled
  let data := r.drop first.perFragment.length
  have dataLength : data.length = last.stop := by simp only [data, List.length_drop, length]; omega
  have built : Reassembles (fs.map piece) last.stop data := by
    refine ⟨dataLength, fun i byte atByte => ?_⟩
    have inside : i < last.stop := by
      have index := (List.getElem?_eq_some_iff.mp atByte).1
      omega
    obtain ⟨f, member, low, high⟩ := cover i inside
    refine ⟨piece f, List.mem_map_of_mem member, ?_⟩
    unfold Fragment.byteAt
    simp only [piece]
    simp only [low, ite_true]
    have index : i - f.start < f.data.length := by
      change i < f.start + f.data.length at high
      omega
    have fromR := congrArg (fun x : List UInt8 => x[i - f.start]?) (bytes f member)
    simp only [slice, List.getElem?_take, List.getElem?_drop, index, ite_true] at fromR
    have offsetSum : first.perFragment.length + f.start + (i - f.start) =
        first.perFragment.length + i := by omega
    rw [offsetSum] at fromR
    have atR : r[first.perFragment.length + i]? = some byte := by
      simpa only [data, List.getElem?_drop] using atByte
    exact fromR.symm.trans atR
  have sources : Sources cfg dropDuplicates fs first last :=
    { valid := valid, first_mem := fm, first_zero := fz, last_mem := lm, last_final := lf,
      same := same, apart := apart, ends := ends, finals := finals,
      complete := ⟨last.stop, rfl, fun i inside => by
        obtain ⟨f, member, low, high⟩ := cover i inside
        exact ⟨piece f, List.mem_map_of_mem member, low, high⟩⟩,
      times := times }
  have candidate : Candidate cfg dropDuplicates fs :=
    { first := first, last := last, data := data, code := v6TrafficClass r % 4,
      sources := sources, built := built,
      ecn := by simpa only [ReassemblyEcn, List.map_map, Function.comp_def, piece] using ecn,
      sized := sized }
  unfold batch
  split
  next available => exact ⟨_, rfl⟩
  next denied => exact False.elim (denied ⟨candidate⟩)

theorem batch_contract (cfg : Ipv6Config) (dropDuplicates : Bool) :
    FictionetSpec.Ip.Ipv6ReassemblyContract cfg dropDuplicates (batch cfg dropDuplicates) := by
  refine ⟨fun _ _ delivered => batch_sound delivered, ?_⟩
  intro fs r valid _ _ reassembled _
  exact batch_complete valid reassembled

#print axioms Candidate.sound
#print axioms Candidate.kernel
#print axioms batch_kernel
#print axioms batch_contract

end Kernel

namespace IncompleteFirst

def fragment : Ipv6Fragment :=
  { arrival := 0, src := 2, dst := 3, ident := 1,
    perFragment := [0x60, 0, 0, 0, 0, 16, 44, 64] ++
      FictionetSpec.Ip.natBytes 16 2 ++ FictionetSpec.Ip.natBytes 16 3,
    nhField := 6, nextHeader := 6, offset := 0, more := true, data := List.replicate 8 0 }

def config : Ipv6Config := FictionetSpec.Ip.RfcExamples.config6

def entry : Ipv6ExtEntry := ⟨40, .fragment 0 true 1, 6⟩

def packet : FictionetSpec.Ip.Ipv6Packet :=
  { header := ⟨0, 0, 16, 44, 64, 2, 3⟩,
    exts := [entry], tail := .fragmentData 48, body := List.replicate 8 0 }

theorem errors (e : FictionetSpec.Ip.Ipv6Error) :
    FictionetSpec.Ip.Ipv6HasError config fragment.wire e ↔ e = .firstFragmentIncomplete := by
  have walked : ipv6Walk config fragment.wire =
      { exts := [entry], soft := [.firstFragmentIncomplete], result := .ok (.fragmentData 48) } :=
    by apply protocolWalk_eq <;> decide +kernel
  have length : fragment.wire.length = 56 := by decide +kernel
  have payload : FictionetSpec.Ip.v6PacketPayloadLength fragment.wire = 16 := by decide +kernel
  have version : FictionetSpec.Ip.v6Version fragment.wire = 6 := by decide +kernel
  cases e <;> simp [FictionetSpec.Ip.Ipv6HasError, walked, length, payload, version]

/-- The pure protocol's fragment validation permits this fragment: the missing
upper-layer header is a permitted rejection, rather than a mandatory one. -/
theorem valid : Ipv6FragmentOf config fragment.wire fragment := by
  constructor
  · rintro ⟨e, has, mandatory⟩
    have same := (errors e).mp has
    subst e
    cases mandatory
  · exact ⟨packet, entry, by decide +kernel⟩

/-- The engine implements the RFC 7112 recommendation to discard it. -/
theorem engine_refuses (cfg : Config) : ¬ Queueable cfg fragment.wire 56 40 := by
  intro queueable
  have required := queueable.2.2.1 (by decide +kernel)
  have absent : headersIncluded cfg fragment.wire 56 40 = false := by rfl
  rw [absent] at required
  cases required

def lastFragment : Ipv6Fragment :=
  { fragment with
    perFragment := [0x60, 0, 0, 0, 0, 20, 44, 64] ++
      FictionetSpec.Ip.natBytes 16 2 ++ FictionetSpec.Ip.natBytes 16 3
    offset := 1
    more := false
    data := List.replicate 12 0 }

def lastPacket : FictionetSpec.Ip.Ipv6Packet :=
  { header := ⟨0, 0, 20, 44, 64, 2, 3⟩,
    exts := [⟨40, .fragment 1 false 1, 6⟩], tail := .fragmentData 48,
    body := List.replicate 12 0 }

theorem last_valid : Ipv6FragmentOf config lastFragment.wire lastFragment := by
  constructor
  · have walked : ipv6Walk config lastFragment.wire =
        { exts := [⟨40, .fragment 1 false 1, 6⟩], soft := [], result := .ok (.fragmentData 48) } :=
      by apply protocolWalk_eq <;> decide +kernel
    have length : lastFragment.wire.length = 60 := by decide +kernel
    have payload : FictionetSpec.Ip.v6PacketPayloadLength lastFragment.wire = 20 := by decide +kernel
    have version : FictionetSpec.Ip.v6Version lastFragment.wire = 6 := by decide +kernel
    rintro ⟨e, has, _⟩
    cases e <;> simp [FictionetSpec.Ip.Ipv6HasError, walked, length, payload, version] at has
  · exact ⟨lastPacket, ⟨40, .fragment 1 false 1, 6⟩, by decide +kernel⟩

def output : List UInt8 :=
  [0x60, 0, 0, 0, 0, 20, 6, 64] ++ FictionetSpec.Ip.natBytes 16 2 ++
    FictionetSpec.Ip.natBytes 16 3 ++ List.replicate 20 0

theorem complete : FictionetSpec.Ip.Ipv6Reassembly false [fragment, lastFragment] output := by
  refine ⟨fragment, lastFragment, by simp, rfl, by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ma b mb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb
    rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;>
      unfold FictionetSpec.Ip.SameIpv6Packet <;> decide +kernel
  · intro i j a b different ai bj
    have ib : i < 2 := by
      have bound := (List.getElem?_eq_some_iff.mp ai).1
      simpa only [List.length_cons, List.length_nil] using bound
    have jb : j < 2 := by
      have bound := (List.getElem?_eq_some_iff.mp bj).1
      simpa only [List.length_cons, List.length_nil] using bound
    have iv : i = 0 ∨ i = 1 := by omega
    have jv : j = 0 ∨ j = 1 := by omega
    rcases iv with rfl | rfl <;> rcases jv with rfl | rfl
    all_goals first
      | exact False.elim (different rfl)
      | (simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at ai bj
         cases ai; cases bj; unfold FictionetSpec.Ip.Ipv6Overlap; decide +kernel)
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel
  · intro f member final
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · cases final
    · rfl
  · intro k inside
    change k < 20 at inside
    by_cases early : k < 8
    · exact ⟨fragment, by simp, Nat.zero_le _, early⟩
    · exact ⟨lastFragment, by simp, by change 8 ≤ k; omega, inside⟩
  · intro a ma b mb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb
    rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> decide +kernel
  · change FictionetSpec.Ip.EcnReassembly [0, 0] 0
    simp [FictionetSpec.Ip.EcnReassembly]
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel

theorem required_by_unqualified_minimum :
    (∀ f ∈ [fragment, lastFragment], Ipv6FragmentOf config f.wire f) ∧
    FictionetSpec.Ip.Ipv6Reassembly false [fragment, lastFragment] output ∧
    output.length ≤ FictionetSpec.Ip.ipv6MinReassembly := by
  refine ⟨?_, complete, by decide +kernel⟩
  intro f member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact valid
  · exact last_valid

theorem excluded_by_complete_header_profile :
    ¬ (∀ f ∈ [fragment, lastFragment],
      ¬ FictionetSpec.Ip.Ipv6HasError config f.wire .firstFragmentIncomplete) := by
  intro allowed
  exact allowed fragment (by simp) ((errors _).mpr rfl)

#print axioms valid
#print axioms engine_refuses
#print axioms required_by_unqualified_minimum
#print axioms excluded_by_complete_header_profile

end IncompleteFirst

end IpSpec.Reassembly6
