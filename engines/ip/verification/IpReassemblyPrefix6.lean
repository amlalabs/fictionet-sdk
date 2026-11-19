import IpErrorPrefix6

namespace IpSpec.Interface

open FictionetSpec.Ip

set_option linter.unusedSimpArgs false in
/-- The options parser only tests whether the base Payload Length is zero.
Changing a nonzero length during reassembly preserves its decisions. -/
theorem walkOptions_nonzero_base (cfg : Ipv6Config) (hop : Bool) (headerStart pos bpl bpl' : Nat)
    (nonzero : bpl ≠ 0) (nonzero' : bpl' ≠ 0) (area : Bytes) :
    walkOptions cfg hop headerStart bpl pos area = walkOptions cfg hop headerStart bpl' pos area := by
  cases area with
  | nil => rw [walkOptions.eq_def, walkOptions.eq_def]
  | cons t rest =>
    conv_lhs => rw [walkOptions.eq_def]
    conv_rhs => rw [walkOptions.eq_def]
    by_cases pad : t.toNat = 0
    · simp only [pad, ite_true]
      rw [walkOptions_nonzero_base cfg hop headerStart (pos + 1) bpl bpl' nonzero nonzero' rest]
    · simp only [pad, ite_false]
      cases rest with
      | nil => rfl
      | cons len data =>
        by_cases over : len.toNat > data.length
        · simp only [over, ite_true]
        · simp only [over, ite_false]
          have same := walkOptions_nonzero_base cfg hop headerStart (pos + 2 + len.toNat)
            bpl bpl' nonzero nonzero' (data.drop len.toNat)
          simp only [same]
          simp [nonzero, nonzero']
termination_by area.length
decreasing_by
  all_goals simp [List.length_drop]
  all_goals omega

theorem slice_eq_of_byteAt_eq (p q : Bytes) (off count : Nat)
    (roomP : off + count ≤ p.length) (roomQ : off + count ≤ q.length)
    (each : ∀ i, i < count → byteAt p (off + i) = byteAt q (off + i)) :
    slice p off count = slice q off count := by
  have lenP : (slice p off count).length = count := by
    simp only [slice, List.length_take, List.length_drop]; omega
  have lenQ : (slice q off count).length = count := by
    simp only [slice, List.length_take, List.length_drop]; omega
  apply List.ext_getElem (lenP.trans lenQ.symm)
  intro i ip iq
  have inside : i < count := by rwa [lenP] at ip
  apply UInt8.toNat_inj.mp
  have equal := each i inside
  rw [← byteAt_slice p off count i inside, ← byteAt_slice q off count i inside] at equal
  simpa only [byteAt, List.getElem?_eq_getElem ip, List.getElem?_eq_getElem iq,
    Option.map_some, Option.getD_some] using equal

/-- The headers already consumed by the IP receiver. The current Next Header
is read at `field`; it is not stored separately, so a reassembly may replace
the final Next Header without changing the earlier validation trace. -/
inductive ParsedPrefix6 (cfg : Config) (p : Bytes) (limit : Nat) : Nat → Nat → Bool → Prop where
  | root (bounded : limit ≤ p.length) (long : 40 ≤ limit) :
      ParsedPrefix6 cfg p limit 40 6 true
  | resumedRoot (bounded : limit ≤ p.length) (long : 40 ≤ limit)
      (notHopByHop : byteAt p 6 ≠ 0) : ParsedPrefix6 cfg p limit 40 6 false
  | routing {position field : Nat} {first : Bool}
      (earlier : ParsedPrefix6 cfg p limit position field first)
      (kind : byteAt p field = 43)
      (room : position + (8 + 8 * byteAt p (position + 1)) ≤ limit)
      (segments : byteAt p (position + 3) = 0) :
      ParsedPrefix6 cfg p limit (position + (8 + 8 * byteAt p (position + 1))) position false
  | options {position field : Nat} {first : Bool}
      (earlier : ParsedPrefix6 cfg p limit position field first)
      (kind : (byteAt p field = 0 ∧ first = true) ∨ byteAt p field = 60)
      (room : position + (8 + 8 * byteAt p (position + 1)) ≤ limit)
      (normal : ¬ (first = true ∧ byteAt p field = 0 ∧ v6PayloadLength p = 0 ∧ validJumbo6 p = none))
      (valid : (walkOptions (protocolConfig6 cfg) (byteAt p field == 0) position
        (v6PayloadLength p) (position + 2) (slice p (position + 2) (6 + 8 * byteAt p (position + 1)))).stop = none) :
      ParsedPrefix6 cfg p limit (position + (8 + 8 * byteAt p (position + 1))) position false
  | atomic {position field : Nat} {first : Bool}
      (earlier : ParsedPrefix6 cfg p limit position field first)
      (kind : byteAt p field = 44) (room : position + 8 ≤ limit)
      (whole : fragOffset p position = 0 ∧ fragMore p position = false)
      (notHopByHop : fragNext p position ≠ 0) :
      ParsedPrefix6 cfg p limit (position + 8) position false

theorem ParsedPrefix6.bounds {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first) :
    40 ≤ position ∧ field < position ∧ position ≤ limit ∧ limit ≤ p.length ∧
      (first = true → position = 40 ∧ field = 6) := by
  induction parsed with
  | root bounded long => exact ⟨Nat.le_refl _, by omega, long, bounded, fun _ => ⟨rfl, rfl⟩⟩
  | resumedRoot bounded long _ => exact ⟨Nat.le_refl _, by omega, long, bounded, by intro bad; cases bad⟩
  | routing earlier kind room segments ih =>
    exact ⟨by omega, by omega, room, ih.2.2.2.1, by intro bad; cases bad⟩
  | options earlier kind room normal valid ih =>
    exact ⟨by omega, by omega, room, ih.2.2.2.1, by intro bad; cases bad⟩
  | atomic earlier kind room whole notHopByHop ih =>
    exact ⟨by omega, by omega, room, ih.2.2.2.1, by intro bad; cases bad⟩

theorem ParsedPrefix6.resume {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first)
    (notHopByHop : byteAt p field ≠ 0) : ParsedPrefix6 cfg p limit position field false := by
  cases flag : first with
  | false => simpa only [flag] using parsed
  | true =>
    obtain ⟨_, _, _, bounded, atRoot⟩ := parsed.bounds
    obtain ⟨pos, fld⟩ := atRoot flag
    subst pos fld
    exact .resumedRoot bounded parsed.bounds.2.2.1 notHopByHop

theorem ParsedPrefix6.field_lower {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first) : 6 ≤ field := by
  cases parsed with
  | root => omega
  | resumedRoot => omega
  | routing earlier => have bound := earlier.bounds.1; omega
  | options earlier => have bound := earlier.bounds.1; omega
  | atomic earlier => have bound := earlier.bounds.1; omega

theorem walk_fragment_no_missing (cfg : Config) (p : Bytes) (limit : Nat) (mc : Bool)
    (fuel nh position field : Nat) (first : Bool) (fp ff : Nat)
    (walked : walk cfg p limit mc fuel nh position field first = .fragment fp ff) :
    ¬ (first = true ∧ nh = 0 ∧ v6PayloadLength p = 0 ∧ validJumbo6 p = none) := by
  rintro ⟨firstTrue, zero, base, missing⟩
  cases fuel with
  | zero => cases walked
  | succ fuel =>
    simp [walk, firstTrue, zero, base, missing] at walked
    repeat' split at walked
    all_goals cases walked

set_option linter.unusedSimpArgs false in
theorem ParsedPrefix6.fragment {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first) (mc : Bool)
    (fuel nh fp ff : Nat) (named : nh = byteAt p field)
    (walked : walk cfg p limit mc fuel nh position field first = .fragment fp ff) :
    ∃ flag, ParsedPrefix6 cfg p limit fp ff flag ∧ byteAt p ff = 44 := by
  induction fuel generalizing nh position field first fp ff with
  | zero => cases walked
  | succ fuel ih =>
    obtain ⟨long, beforeField, ordered, bounded, _⟩ := parsed.bounds
    have normal := walk_fragment_no_missing cfg p limit mc (fuel + 1) nh position field first fp ff walked
    simp only [walk] at walked
    by_cases noNext : nh = 59
    · simp [noNext] at walked
    · simp only [noNext, ite_false] at walked
      by_cases misplaced : nh = 0 ∧ first = false
      · simp [misplaced] at walked
      · simp only [misplaced, ite_false] at walked
        by_cases fragment : nh = 44
        · simp only [fragment, ite_true] at walked
          by_cases jumbo : payloadLength6 p > 65535
          · simp [jumbo] at walked
          · simp only [jumbo, ite_false] at walked
            by_cases over : limit < position + 8
            · simp [over] at walked
            · simp only [over, ite_false] at walked
              by_cases bad : be16 p (position + 2) / 8 = 0 ∧ byteAt p position = 0
              · simp [bad] at walked
              · simp only [bad, ite_false] at walked
                cases walked
                exact ⟨first, parsed, named.symm.trans fragment⟩
        · simp only [fragment, ite_false] at walked
          by_cases extension : nh = 0 ∨ nh = 60 ∨ nh = 43
          · simp only [extension, ite_true] at walked
            have missing : (first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone) = false := by
              apply Bool.eq_false_iff.mpr
              simpa [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] using normal
            simp only [missing, Bool.false_eq_true, ite_false] at walked
            let size := 8 + 8 * byteAt p (position + 1)
            by_cases over : limit < position + size
            · simp [size, over] at walked
            · have sized : position + size ≤ limit := by omega
              simp only [show ¬ limit < position + (8 + 8 * byteAt p (position + 1)) from over,
                ite_false] at walked
              by_cases routing : nh = 43
              · simp only [routing, ite_true] at walked
                by_cases segments : byteAt p (position + 3) = 0
                · simp only [segments, ite_true] at walked
                  have next : ParsedPrefix6 cfg p limit (position + size) position false :=
                    .routing parsed (named.symm.trans routing) sized segments
                  exact ih next (byteAt p position) fp ff rfl walked
                · simp [segments] at walked
              · simp only [routing, ite_false] at walked
                have kind : (byteAt p field = 0 ∧ first = true) ∨ byteAt p field = 60 := by
                  rcases extension with zero | dest | route
                  · left
                    refine ⟨named.symm.trans zero, ?_⟩
                    cases h : first with
                    | true => rfl
                    | false => exact False.elim (misplaced ⟨zero, h⟩)
                  · exact Or.inr (named.symm.trans dest)
                  · exact False.elim (routing route)
                have opts := options_report_sound cfg p mc (nh == 0) (size - 2) (position + 2)
                  (position + size) position (by omega) (by dsimp [size]; omega)
                have area : position + size - (position + 2) = 6 + 8 * byteAt p (position + 1) := by
                  dsimp [size]; omega
                rw [area] at opts
                cases optionResult : IpSpec.options cfg p mc (nh == 0) (size - 2) (position + 2) (position + size) with
                | discard => simp [size, optionResult] at walked
                | problem ptr special => simp [size, optionResult] at walked
                | malformed ptr => simp [size, optionResult] at walked
                | ok =>
                  have valid : (walkOptions (protocolConfig6 cfg) (byteAt p field == 0) position
                      (v6PayloadLength p) (position + 2)
                      (slice p (position + 2) (6 + 8 * byteAt p (position + 1)))).stop = none := by
                    have stopped : (walkOptions (protocolConfig6 cfg) (nh == 0) position
                        (v6PayloadLength p) (position + 2)
                        (slice p (position + 2) (6 + 8 * byteAt p (position + 1)))).stop = none := by
                      simpa only [optionResult, OptionReportSound] using opts
                    simpa only [named] using stopped
                  have normal' : ¬ (first = true ∧ byteAt p field = 0 ∧ v6PayloadLength p = 0 ∧ validJumbo6 p = none) := by
                    simpa only [named] using normal
                  have next : ParsedPrefix6 cfg p limit (position + size) position false :=
                    .options parsed kind sized normal' valid
                  have continued : walk cfg p limit mc fuel (byteAt p position) (position + size) position false =
                      .fragment fp ff := by simpa [size, optionResult, missing] using walked
                  exact ih next (byteAt p position) fp ff rfl continued
          · simp only [extension, ite_false] at walked
            split at walked <;> cases walked

/-- Base ECN and Payload Length are updated on reassembly. The last consumed
header's Next Header is replaced by the Fragment header's Next Header. Every
other byte of the consumed prefix is the received byte. -/
def PrefixBytes6 (p q : Bytes) (position field : Nat) : Prop :=
  ∀ i, i < position → i ≠ 1 → i ≠ 4 → i ≠ 5 → i ≠ field → byteAt p i = byteAt q i

theorem PrefixBytes6.read {p q : Bytes} {position field i : Nat}
    (same : PrefixBytes6 p q position field) (inside : i < position) (high : 6 ≤ i)
    (fixed : i ≠ field) : byteAt p i = byteAt q i :=
  same i inside (by omega) (by omega) (by omega) fixed

theorem PrefixBytes6.before {p q : Bytes} {position field : Nat}
    (same : PrefixBytes6 p q position field) (oldPosition oldField : Nat)
    (inside : oldPosition ≤ position) (beforeField : oldPosition ≤ field) :
    PrefixBytes6 p q oldPosition oldField := by
  intro i before n1 n4 n5 _
  exact same i (by omega) n1 n4 n5 (by omega)

set_option linter.unusedSimpArgs false in
theorem ParsedPrefix6.transplant {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first) (q : Bytes) (newLimit : Nat)
    (bounded : newLimit ≤ q.length) (room : position ≤ newLimit)
    (bytes : PrefixBytes6 p q position field)
    (positive : 40 < position → v6PayloadLength p ≠ 0 ∧ v6PayloadLength q ≠ 0)
    (endpoint : first = true ∨ byteAt q field ≠ 0) :
    ParsedPrefix6 cfg q newLimit position field first := by
  induction parsed generalizing q newLimit with
  | root oldBound oldLong => exact .root bounded room
  | resumedRoot oldBound oldLong nonzero =>
    exact .resumedRoot bounded room (endpoint.elim (fun h => by cases h) id)
  | @routing position field first earlier kind oldRoom segments ih =>
    obtain ⟨long, named, held, received, _⟩ := earlier.bounds
    have low := earlier.field_lower
    have lenEq : byteAt p (position + 1) = byteAt q (position + 1) :=
      bytes.read (by omega) (by omega) (by omega)
    have fieldEq : byteAt p field = byteAt q field := bytes.read (by omega) low (by omega)
    have kindQ : byteAt q field = 43 := fieldEq.symm.trans kind
    have earlierQ := ih q newLimit bounded (by omega)
      (bytes.before position field (by omega) (Nat.le_refl _))
      (fun h => positive (by omega)) (Or.inr (by rw [kindQ]; decide))
    have roomQ : position + (8 + 8 * byteAt q (position + 1)) ≤ newLimit := by rw [← lenEq]; exact room
    have segmentsQ : byteAt q (position + 3) = 0 :=
      (bytes.read (by omega) (by omega) (by omega)).symm.trans segments
    simpa only [lenEq] using (ParsedPrefix6.routing earlierQ kindQ roomQ segmentsQ)
  | @options position field first earlier kind oldRoom normal valid ih =>
    obtain ⟨long, named, held, received, _⟩ := earlier.bounds
    have low := earlier.field_lower
    have lenEq : byteAt p (position + 1) = byteAt q (position + 1) :=
      bytes.read (by omega) (by omega) (by omega)
    have fieldEq : byteAt p field = byteAt q field := bytes.read (by omega) low (by omega)
    have kindQ : (byteAt q field = 0 ∧ first = true) ∨ byteAt q field = 60 := by rwa [fieldEq] at kind
    have current : first = true ∨ byteAt q field ≠ 0 := by
      rcases kindQ with ⟨_, h⟩ | h
      · exact Or.inl h
      · exact Or.inr (by rw [h]; decide)
    have earlierQ := ih q newLimit bounded (by omega)
      (bytes.before position field (by omega) (Nat.le_refl _))
      (fun h => positive (by omega)) current
    have roomQ : position + (8 + 8 * byteAt q (position + 1)) ≤ newLimit := by rw [← lenEq]; exact room
    obtain ⟨baseP, baseQ⟩ := positive (by omega)
    have normalQ : ¬ (first = true ∧ byteAt q field = 0 ∧ v6PayloadLength q = 0 ∧ validJumbo6 q = none) :=
      fun h => baseQ h.2.2.1
    have areaEq : slice p (position + 2) (6 + 8 * byteAt p (position + 1)) =
        slice q (position + 2) (6 + 8 * byteAt p (position + 1)) := by
      apply slice_eq_of_byteAt_eq
      · omega
      · omega
      · intro i inside
        exact bytes.read (by omega) (by omega) (by omega)
    have parsing := walkOptions_nonzero_base (protocolConfig6 cfg) (byteAt p field == 0)
      position (position + 2) (v6PayloadLength p) (v6PayloadLength q) baseP baseQ
      (slice p (position + 2) (6 + 8 * byteAt p (position + 1)))
    have validQ : (walkOptions (protocolConfig6 cfg) (byteAt q field == 0) position
        (v6PayloadLength q) (position + 2) (slice q (position + 2) (6 + 8 * byteAt q (position + 1)))).stop = none := by
      rw [← fieldEq, ← lenEq, ← areaEq, ← parsing]
      exact valid
    simpa only [lenEq] using (ParsedPrefix6.options earlierQ kindQ roomQ normalQ validQ)
  | @atomic position field first earlier kind oldRoom whole notHopByHop ih =>
    obtain ⟨long, named, held, received, _⟩ := earlier.bounds
    have low := earlier.field_lower
    have fieldEq : byteAt p field = byteAt q field := bytes.read (by omega) low (by omega)
    have kindQ : byteAt q field = 44 := fieldEq.symm.trans kind
    have earlierQ := ih q newLimit bounded (by omega)
      (bytes.before position field (by omega) (Nat.le_refl _))
      (fun h => positive (by omega)) (Or.inr (by rw [kindQ]; decide))
    have wordEq : be16 p (position + 2) = be16 q (position + 2) := by
      rw [be16_eq, be16_eq, bytes.read (i := position + 2) (by omega) (by omega) (by omega),
        bytes.read (i := position + 2 + 1) (by omega) (by omega) (by omega)]
    have wholeQ : fragOffset q position = 0 ∧ fragMore q position = false := by
      simpa only [fragOffset, fragMore, wordEq] using whole
    have nextQ : fragNext q position ≠ 0 := endpoint.elim (fun h => by cases h) id
    exact .atomic earlierQ kindQ room wholeQ nextQ

#print axioms ParsedPrefix6.bounds
#print axioms ParsedPrefix6.resume
#print axioms walkOptions_nonzero_base
#print axioms ParsedPrefix6.transplant
#print axioms ParsedPrefix6.fragment

end IpSpec.Interface
