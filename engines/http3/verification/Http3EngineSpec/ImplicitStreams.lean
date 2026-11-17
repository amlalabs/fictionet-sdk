import Std

/-!
Sparse implicit stream identities, RFC 9000 sections 2.1 and 4.6.
An interval stores its first ordinal and count. Only intervals, rather than
one row or one integer per skipped stream, are runtime state. `expand` is a
ghost meaning used to prove identity and credit conservation.
-/

namespace Http3Stream.Boundary.Implicit

abbrev Interval := Nat × Nat

def expand (ranges : List Interval) : List Nat :=
  ranges.flatMap fun range => List.range' range.1 range.2

def size (ranges : List Interval) : Nat := (ranges.map Prod.snd).sum

def Normal (ranges : List Interval) : Prop := ∀ range ∈ ranges, 0 < range.2

def interval (first count : Nat) : List Interval :=
  if count = 0 then [] else [(first, count)]

def take (ordinal : Nat) : List Interval → Option (List Interval)
  | [] => none
  | (first, count) :: rest =>
    if first ≤ ordinal ∧ ordinal < first + count then
      some (interval first (ordinal - first) ++
        interval (ordinal + 1) (first + count - (ordinal + 1)) ++ rest)
    else (take ordinal rest).map ((first, count) :: ·)

theorem expand_append (left right : List Interval) :
    expand (left ++ right) = expand left ++ expand right := by
  simp [expand]

theorem expand_interval (first count : Nat) :
    expand (interval first count) = List.range' first count := by
  by_cases zero : count = 0 <;> simp [interval, zero, expand]

theorem size_expand (ranges : List Interval) : size ranges = (expand ranges).length := by
  simp [size, expand, List.length_flatMap]

theorem interval_normal (first count : Nat) : Normal (interval first count) := by
  by_cases zero : count = 0 <;> simp [Normal, interval, zero]
  omega

theorem normal_append {left right : List Interval} (a : Normal left) (b : Normal right) :
    Normal (left ++ right) := by
  intro range member
  rcases List.mem_append.mp member with h | h
  · exact a range h
  · exact b range h

theorem take_meaning {ranges next : List Interval} {ordinal : Nat}
    (taken : take ordinal ranges = some next) :
    ordinal ∈ expand ranges ∧ expand next = (expand ranges).erase ordinal := by
  induction ranges generalizing next with
  | nil => cases taken
  | cons range rest ih =>
    rcases range with ⟨first, count⟩
    simp only [take] at taken
    split at taken
    · rename_i inside
      cases taken
      have member : ordinal ∈ List.range' first count := by
        simp only [List.mem_range'_1]
        exact inside
      refine ⟨List.mem_append_left _ member, ?_⟩
      rw [expand_append, expand_append, expand_interval, expand_interval]
      change _ = (List.range' first count ++ expand rest).erase ordinal
      rw [List.erase_append_left _ member, List.erase_range']
      have lo : first ≤ ordinal + 1 := by omega
      have hi : ordinal - first ≤ count := by omega
      have minLo : min first (ordinal + 1) = first := Nat.min_eq_left lo
      rw [Nat.min_eq_right hi, Nat.max_eq_right lo, minLo, List.append_assoc]
    · rename_i outside
      cases found : take ordinal rest with
      | none => simp [found] at taken
      | some after =>
        simp only [found, Option.map_some, Option.some.injEq] at taken
        subst next
        obtain ⟨member, meaning⟩ := ih found
        have absent : ordinal ∉ List.range' first count := by
          simpa only [List.mem_range'_1] using outside
        exact ⟨List.mem_append_right _ member, by
          change List.range' first count ++ expand after =
            (List.range' first count ++ expand rest).erase ordinal
          rw [List.erase_append_right _ absent, meaning]⟩

theorem take_complete {ranges : List Interval} {ordinal : Nat}
    (member : ordinal ∈ expand ranges) : (take ordinal ranges).isSome = true := by
  induction ranges with
  | nil => cases member
  | cons range rest ih =>
    rcases range with ⟨first, count⟩
    unfold take
    split
    · rfl
    · rename_i outside
      have absent : ordinal ∉ List.range' first count := by
        simpa only [List.mem_range'_1] using outside
      have member' : ordinal ∈ expand rest :=
        (List.mem_append.mp member).resolve_left absent
      simpa only [Option.isSome_map] using ih member'

theorem take_size {ranges next : List Interval} {ordinal : Nat}
    (taken : take ordinal ranges = some next) : size next + 1 = size ranges := by
  obtain ⟨member, meaning⟩ := take_meaning taken
  rw [size_expand, size_expand, meaning]
  have equal := (List.perm_cons_erase member).length_eq
  simp only [List.length_cons] at equal
  omega

theorem take_normal {ranges next : List Interval} {ordinal : Nat}
    (normal : Normal ranges) (taken : take ordinal ranges = some next) : Normal next := by
  induction ranges generalizing next with
  | nil => cases taken
  | cons range rest ih =>
    rcases range with ⟨first, count⟩
    simp only [take] at taken
    split at taken
    · cases taken
      exact normal_append (normal_append (interval_normal _ _) (interval_normal _ _))
        (fun range member => normal range (List.mem_cons_of_mem _ member))
    · cases found : take ordinal rest with
      | none => simp [found] at taken
      | some after =>
        simp only [found, Option.map_some, Option.some.injEq] at taken
        subst next
        have safe := ih (fun range member => normal range (List.mem_cons_of_mem _ member)) found
        intro range member
        rcases List.mem_cons.mp member with equal | member
        · subst range
          exact normal _ (by simp)
        · exact safe range member

theorem intervals_bound {ranges : List Interval} (normal : Normal ranges) :
    ranges.length ≤ size ranges := by
  induction ranges with
  | nil => simp [size]
  | cons range rest ih =>
    have positive := normal range (by simp)
    have smaller := ih (fun range member => normal range (List.mem_cons_of_mem _ member))
    simp only [size, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

example : take 5 [(0, 10)] = some [(0, 5), (6, 4)] := by decide
example : take 0 [(0, 1)] = some [] := by decide
example : take 5 [(0, 5), (6, 4)] = none := by decide
example : (interval 0 1000000).length = 1 := by decide

end Http3Stream.Boundary.Implicit
