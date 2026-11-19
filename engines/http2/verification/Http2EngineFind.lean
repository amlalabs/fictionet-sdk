import Http2EngineFail

/-! # Finding a stream record

`streams::Streams::find` (engines/http2/src) is a binary search over the
order array, whose first `count` slots list the stored records by ascending
identifier (`Slots.sorted`). `find_spec`: for every identifier it returns
either the position of the record stored for it, or the position where a
record for it would go, with every stored identifier before it smaller and
every one from it on larger. The local inputs (`endStream`, `closed`,
`tunnelConnected`) and opening a stream start from it.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable

namespace Http2EngineFind

/-- The identifier stored at position `k` of the order. -/
def keyAt (t : Table) (k : Nat) : Nat := (((order t)[k]?).map (idOf t)).getD 0

/-- What `find` returns for `id`: the position of its record, or the place
where one would go. -/
def Found (t : Table) (id : Nat) : fictionet_engine_http2.streams.Place → Prop
  | .At p => p.val < t.count.val ∧ keyAt t p.val = id
  | .Before p => p.val ≤ t.count.val ∧ (∀ k < p.val, keyAt t k < id) ∧
      ∀ k, p.val ≤ k → k < t.count.val → id < keyAt t k

theorem count_le (t : Table) (hs : Slots t) : t.count.val ≤ t.order.val.length := by
  have := hs.counted; omega

theorem order_get (t : Table) (hs : Slots t) (k : Nat) (hk : k < t.count.val) :
    (order t)[k]? = some (t.order.val[k]'(by have := count_le t hs; omega)) := by
  simp only [order, List.getElem?_take, hk, ↓reduceIte]
  exact List.getElem?_eq_getElem _

/-- A stored slot indexes the identifier vector. -/
theorem slot_lt (t : Table) (hs : Slots t) (s : Usize) (hm : s ∈ order t) :
    s.val < t.ids.val.length := by
  have hp := hs.partition
  have : s.val ∈ List.range t.order.val.length :=
    hp.subset (List.mem_map.mpr ⟨s, List.mem_append_left _ hm, rfl⟩)
  rw [hs.ids]
  simpa using this

/-- Stored identifiers ascend with their position. -/
theorem key_lt (t : Table) (hs : Slots t) {i j : Nat} (hij : i < j) (hj : j < t.count.val) :
    keyAt t i < keyAt t j := by
  have hc := count_le t hs
  have hlen : (order t).length = t.count.val := by
    simp only [order, List.length_take]; omega
  have hi' : i < (order t).length := by omega
  have hj' : j < (order t).length := by omega
  have pw := List.pairwise_iff_getElem.mp hs.sorted i j hi' hj' hij
  simp only [keyAt, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.map_some,
    Option.getD_some]
  exact pw

theorem find_loop_spec (t : Table) (hs : Slots t) (id : U32) :
    ∀ (n : Nat) (lo hi : Usize), hi.val - lo.val ≤ n → lo.val ≤ hi.val → hi.val ≤ t.count.val →
      (∀ k < lo.val, keyAt t k < id.val) →
      (∀ k, hi.val ≤ k → k < t.count.val → id.val < keyAt t k) →
      ∃ p, fictionet_engine_http2.streams.Streams.find_loop t.ids t.order id lo hi = ok p ∧
        Found t id.val p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi hn hlh hhc below above
  have hc := count_le t hs
  rw [fictionet_engine_http2.streams.Streams.find_loop]
  by_cases hlt : lo < hi
  · have hltv : lo.val < hi.val := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := hi) (y := lo) (by omega))
    obtain ⟨h2, hh2, hh2v⟩ := UScalar.div_spec d (y := 2#usize) (by simp)
    have hh2v' : h2.val = (hi.val - lo.val) / 2 := by rw [hh2v, hdv.1]; rfl
    obtain ⟨m, hm, hmv⟩ := usize_add lo h2 (by
      have := hi.hBounds; rw [hh2v']; scalar_tac)
    have hmlt : m.val < hi.val := by rw [hmv, hh2v']; omega
    have hmc : m.val < t.count.val := by omega
    have hmo : m.val < t.order.val.length := by omega
    have hget := order_get t hs m.val hmc
    have hslot := slot_lt t hs _ (List.mem_of_getElem? hget)
    have hkey : keyAt t m.val = (t.ids.val[(t.order.val[m.val]).val]'hslot).val := by
      simp only [keyAt, hget, Option.map_some, Option.getD_some, idOf,
        List.getElem?_eq_getElem hslot]
    simp only [hlt, ↓reduceIte, hd, hh2, hm, bind_ok, index_ok _ _ hmo, index_ok _ _ hslot]
    by_cases hless : t.ids.val[(t.order.val[m.val]).val]'hslot < id
    · have hlv : keyAt t m.val < id.val := by
        rw [hkey]; exact (UScalar.lt_equiv _ _).mp hless
      obtain ⟨m1, hm1, hm1v⟩ := usize_add m 1#usize (by have := hi.hBounds; scalar_tac)
      simp only [hless, ↓reduceIte, hm1, bind_ok]
      apply ih (hi.val - m1.val) (by rw [hm1v]; simp; omega) m1 hi le_rfl
        (by rw [hm1v]; simp; omega) hhc _ above
      intro k hk
      rw [hm1v] at hk
      simp at hk
      rcases Nat.lt_or_ge k m.val with h | h
      · exact (key_lt t hs h hmc).trans hlv
      · have : k = m.val := by omega
        rw [this]; exact hlv
    · simp only [hless, ↓reduceIte]
      by_cases hmore : id < t.ids.val[(t.order.val[m.val]).val]'hslot
      · have hgv : id.val < keyAt t m.val := by
          rw [hkey]; exact (UScalar.lt_equiv _ _).mp hmore
        simp only [hmore, ↓reduceIte]
        apply ih (m.val - lo.val) (by omega) lo m le_rfl (by omega) (by omega) below
        intro k hk hkc
        rcases Nat.lt_or_ge m.val k with h | h
        · exact hgv.trans (key_lt t hs h hkc)
        · have : k = m.val := by omega
          rw [this]; exact hgv
      · simp only [hmore, ↓reduceIte]
        refine ⟨_, rfl, hmc, ?_⟩
        have a := (UScalar.lt_equiv _ _).not.mp hless
        have b := (UScalar.lt_equiv _ _).not.mp hmore
        rw [hkey]
        omega
  · have hge : hi.val ≤ lo.val := by
      have := (UScalar.lt_equiv lo hi).not.mp hlt; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨_, rfl, by omega, below, ?_⟩
    intro k hk hkc
    exact above k (by omega) hkc

/-- RFC 9113 section 5.1.1 (`Lookup`): `find` locates the record stored for
`id`, or the place where one would go. -/
theorem find_spec (t : Table) (hs : Slots t) (id : U32) :
    ∃ p, fictionet_engine_http2.streams.Streams.find t id = ok p ∧ Found t id.val p := by
  unfold fictionet_engine_http2.streams.Streams.find
  exact find_loop_spec t hs id _ 0#usize t.count le_rfl (by simp) le_rfl
    (by intro k hk; simp at hk) (fun k hk hkc => absurd hkc (by omega))

/-- Found at a place: no record is stored for `id`. -/
theorem before_none (t : Table) (hs : Slots t) (id : Nat) (p : Usize)
    (h : Found t id (.Before p)) : slotOf t id = none := by
  obtain ⟨-, lo, hi⟩ := h
  have hc := count_le t hs
  have hlen : (order t).length = t.count.val := by
    simp only [order, List.length_take]; omega
  unfold slotOf
  rw [List.find?_eq_none]
  intro s hm
  obtain ⟨k, hk, hks⟩ := List.getElem_of_mem hm
  have key : keyAt t k = idOf t s := by
    simp [keyAt, List.getElem?_eq_getElem hk, hks]
  rcases Nat.lt_or_ge k p.val with h | h
  · have := lo k h; rw [key] at this; simp; omega
  · have := hi k h (by omega); rw [key] at this; simp; omega

/-- Found at a position: the slot there is the one stored for `id`. -/
theorem at_slot (t : Table) (hs : Slots t) (id : Nat) (p : Usize) (h : Found t id (.At p)) :
    ∃ s, (order t)[p.val]? = some s ∧ t.order.val[p.val]? = some s ∧ idOf t s = id ∧
      slotOf t id = some s := by
  obtain ⟨hp, hk⟩ := h
  have hget := order_get t hs p.val hp
  refine ⟨_, hget, ?_, ?_, ?_⟩
  · exact List.getElem?_eq_getElem _
  · simp only [keyAt, hget, Option.map_some, Option.getD_some] at hk; exact hk
  · have hm := List.mem_of_getElem? hget
    simp only [keyAt, hget, Option.map_some, Option.getD_some] at hk
    rw [← hk]
    exact Http2EngineFail.slotOf_eq t hs _ hm

#print axioms find_spec
#print axioms before_none
#print axioms at_slot

end Http2EngineFind
