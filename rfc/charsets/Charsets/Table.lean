/-!
# Tables of code points

Two shapes hold every table in this package: a set of code points as a list of
closed ranges, and a map keyed by code point as a list of pages (code point
divided by 256), each page a list of entries. Both are plain lists, so a table
reads like its source, and every lookup is a short structural recursion that
the kernel can run.

Each lookup comes with the theorem that it agrees with membership in the
table, and each whole-table check (`disjoint`, `covers`, `subset`,
`Paged.ordered`) comes with the theorem that makes its result a fact about
every code point.
-/

namespace Charsets

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- A set of code points: closed ranges `(first, last)`. -/
abbrev Ranges := List (Nat × Nat)

namespace Ranges

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- `c` lies in one of the ranges of the table. -/
def Mem (t : Ranges) (c : Nat) : Prop := ∃ r ∈ t, r.1 ≤ c ∧ c ≤ r.2

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- The lookup: whether `c` lies in one of the ranges. -/
def contains (t : Ranges) (c : Nat) : Bool := t.any fun r => r.1 ≤ c && c ≤ r.2

/-- The lookup agrees with the table. -/
theorem contains_iff (t : Ranges) (c : Nat) : t.contains c = true ↔ t.Mem c := by
  simp [contains, Mem, List.any_eq_true]

instance (t : Ranges) (c : Nat) : Decidable (t.Mem c) :=
  decidable_of_iff _ (contains_iff t c)

theorem mem_append (s t : Ranges) (c : Nat) : Mem (s ++ t) c ↔ s.Mem c ∨ t.Mem c := by
  simp only [Mem, List.mem_append]
  constructor
  · rintro ⟨r, hr | hr, h⟩
    · exact .inl ⟨r, hr, h⟩
    · exact .inr ⟨r, hr, h⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨r, .inl hr, h⟩
    · exact ⟨r, .inr hr, h⟩

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- No range of `s` meets a range of `t`. -/
def disjoint (s t : Ranges) : Bool :=
  s.all fun a => t.all fun b => a.2 < b.1 || b.2 < a.1

theorem disjoint_sound {s t : Ranges} (h : disjoint s t = true) (c : Nat) :
    ¬ (s.Mem c ∧ t.Mem c) := by
  rintro ⟨⟨a, ha, ha1, ha2⟩, ⟨b, hb, hb1, hb2⟩⟩
  simp only [disjoint, List.all_eq_true] at h
  have := h a ha b hb
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- Every range of `s` lies inside one range of `t`. -/
def subset (s t : Ranges) : Bool :=
  s.all fun a => t.any fun b => b.1 ≤ a.1 && a.2 ≤ b.2

theorem subset_sound {s t : Ranges} (h : subset s t = true) (c : Nat) :
    s.Mem c → t.Mem c := by
  rintro ⟨a, ha, ha1, ha2⟩
  simp only [subset, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨b, hb, hb'⟩ := h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  exact ⟨b, hb, by omega, by omega⟩

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- Walk from `pos` to `last`: find a range holding `pos`, continue after its
end. `true` when the walk passes `last` within `fuel` steps. -/
def covers (t : Ranges) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, pos, last =>
    if last < pos then true
    else match t.find? fun r => r.1 ≤ pos && pos ≤ r.2 with
      | some r => covers t fuel (r.2 + 1) last
      | none => false

theorem covers_sound {t : Ranges} : ∀ {fuel pos last : Nat}, covers t fuel pos last = true →
    ∀ c, pos ≤ c → c ≤ last → t.Mem c
  | 0, _, _, h => by simp [covers] at h
  | fuel + 1, pos, last, h => by
    intro c hpos hlast
    unfold covers at h
    split at h
    · omega
    · split at h
      · next r hr =>
        have hmem := List.mem_of_find?_eq_some hr
        have hin := List.find?_some hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        by_cases hc : c ≤ r.2
        · exact ⟨r, hmem, by omega, hc⟩
        · exact covers_sound h c (by omega) hlast
      · simp at h

end Ranges

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- Adjacent elements strictly increase. -/
def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && increasing (b :: rest)

theorem increasing_pairwise : ∀ {l : List Nat}, increasing l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := increasing_pairwise h.2
    refine List.pairwise_cons.2 ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 ih).1 x hx)

/-- In a list whose keys strictly increase, looking a member's key up finds
that member. -/
theorem find?_of_increasing {β : Type} (key : β → Nat) :
    ∀ {l : List β}, (l.map key).Pairwise (· < ·) → ∀ {x : β}, x ∈ l →
      l.find? (fun y => key y == key x) = some x
  | [], _, _, hx => by simp at hx
  | a :: l, h, x, hx => by
    simp only [List.map_cons, List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · have hlt : key a < key x := h.1 (key x) (List.mem_map.2 ⟨x, hx, rfl⟩)
      have hne : (key a == key x) = false := by simp; omega
      simp only [List.find?_cons, hne]
      exact find?_of_increasing key h.2 hx

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- A map keyed by code point: pages `(code point / 256, entries)`. -/
abbrev Paged (α : Type) := List (Nat × List (Nat × α))

namespace Paged

variable {α : Type}

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- Every entry of the table. -/
def entries (m : Paged α) : List (Nat × α) := m.flatMap (·.2)

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- The lookup: the value at key `k`, if the table has one. -/
def find? (m : Paged α) (k : Nat) : Option α :=
  match List.find? (fun p => p.1 == k / 256) m with
  | some p => (p.2.find? fun e => e.1 == k).map (·.2)
  | none => none

/- States no RFC rule: a code point set or keyed table and its lookup; the data it holds are named where it is used. -/
/-- Pages ascend, keys ascend within a page, and each key is on its page. So
no key occurs twice. -/
def ordered (m : Paged α) : Bool :=
  increasing (m.map (·.1)) &&
  m.all fun p => increasing (p.2.map (·.1)) && p.2.all fun e => e.1 / 256 == p.1

/-- A found value is an entry of the table. -/
theorem mem_of_find? {m : Paged α} {k : Nat} {v : α} (h : m.find? k = some v) :
    (k, v) ∈ m.entries := by
  unfold find? at h
  split at h
  · next p hp =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    have hk := List.find?_some he
    simp only [beq_iff_eq] at hk
    have hmem := List.mem_of_find?_eq_some he
    simp only [entries, List.mem_flatMap]
    exact ⟨p, List.mem_of_find?_eq_some hp, by rw [← hk]; exact hmem⟩
  · simp at h

/-- The lookup agrees with the table: it finds exactly the table's entries. -/
theorem find?_eq_some_iff {m : Paged α} (h : m.ordered = true) (k : Nat) (v : α) :
    m.find? k = some v ↔ (k, v) ∈ m.entries := by
  refine ⟨mem_of_find?, ?_⟩
  intro hmem
  simp only [entries, List.mem_flatMap] at hmem
  obtain ⟨p, hp, hkv⟩ := hmem
  simp only [ordered, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hpages, hall⟩ := h
  obtain ⟨hkeys, hpage⟩ := hall p hp
  have hk : k / 256 = p.1 := by simpa using hpage (k, v) hkv
  have h1 := find?_of_increasing (fun (q : Nat × List (Nat × α)) => q.1)
    (increasing_pairwise hpages) hp
  have h2 := find?_of_increasing (fun (e : Nat × α) => e.1) (increasing_pairwise hkeys) hkv
  simp only [find?, hk, h1, h2, Option.map_some]

/-- A key with no entry is not found. -/
theorem find?_eq_none_iff {m : Paged α} (h : m.ordered = true) (k : Nat) :
    m.find? k = none ↔ ∀ v, (k, v) ∉ m.entries := by
  constructor
  · intro hn v hv
    rw [(find?_eq_some_iff h k v).2 hv] at hn
    cases hn
  · intro hn
    cases hf : m.find? k with
    | none => rfl
    | some v => exact absurd (mem_of_find? hf) (hn v)

/-- A check that holds of every entry holds of every value found. -/
theorem of_all {m : Paged α} {p : Nat × α → Bool} (h : m.entries.all p = true)
    {k : Nat} {v : α} (hf : m.find? k = some v) : p (k, v) = true :=
  List.all_eq_true.1 h _ (mem_of_find? hf)

end Paged

end Charsets
