import TcpEngineRefines.Receive.RetainText

/-! # The held list after `retain_text` is `retainText`'s

RFC 9293 section 3.10.7.4, step seven, with SHLD-31. `retain_view` takes
the bits and octets `retain_text_spec` gives for `[low, high)` and
`budget` (from `text_bounds_spec`) and states the window's held list after
it as `TcpSpec.retainText` up to order (`WindowView.held` is a
permutation; the spec does not fix the order of `held`). The steps:

- `has_iff`: a spec position is held exactly when its bit is set;
- `admitCount_eq`: the spec's count of free admitted positions before an
  octet is the engine's `freeIn` from `low`;
- `newPos_iff`: so `NewPos` at an octet's position is `newEntries`'
  condition for it;
- both lists hold each position once, and have the same members.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- RFC 9293 section 3.10.7.4 and SHLD-31: after `retain` over the text
bounds, the window holds `retainText` (in window order). -/
theorem retain_view {N WORDS : Usize} (w w' : receive.Window N WORDS) (t : TcpSpec.Tcb)
    (seg : TcpSpec.Segment) (sh : Shape w) (heldP : t.held.Perm (heldList w))
    (next : nextPos w = t.rcvNext) (first low high budget : Nat)
    (hfirst : (first : Int) = segStart t seg + 2 ^ 32)
    (hlow : (low : Int) = max (segStart t seg) t.rcvNext + 2 ^ 32)
    (hhigh : (high : Int) = textHigh t seg + 2 ^ 32)
    (hbud : budget = t.receiveCapacity - t.ready.length - t.held.length)
    (fits : high ≤ w.start.val + N.val)
    (st : w'.start = w.start) (rd : w'.ready = w.ready)
    (bits : ∀ q, w.start.val ≤ q → q < w.start.val + N.val →
      bitOf w'.held.val (q % N.val) = (bitOf w.held.val (q % N.val) || NewPos N.val w.held.val low high budget q))
    (bytes : ∀ q, w.start.val ≤ q → q < w.start.val + N.val →
      octet (w'.bytes.val.getD (q % N.val) 0#u8) =
        if NewPos N.val w.held.val low high budget q = true then seg.data.getD (q - first) 0
        else octet (w.bytes.val.getD (q % N.val) 0#u8)) :
    (TcpSpec.retainText t seg).Perm (heldList w') := by
  have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
  have hrl := sh.ready_le
  obtain ⟨base, hbase⟩ : ∃ b, w.start.val + w.ready.val = b := ⟨_, rfl⟩
  have heldP' : t.held.Perm (heldFrom N.val w.held.val w.bytes.val base (N.val - w.ready.val)) := by
    unfold heldList at heldP; rwa [hbase] at heldP
  have hbv : (base : Int) = t.rcvNext + 2 ^ 32 := by
    rw [← next]; unfold nextPos; rw [hbase]; ring
  have hstart := hfirst
  have hhi : textHigh t seg ≤ segStart t seg + seg.data.length := by
    unfold textHigh; cases t.heldFin <;> dsimp only <;> omega
  -- Held positions are set bits.
  have has_iff : ∀ (q : Int) (Q : Nat), (Q : Int) = q + 2 ^ 32 → base ≤ Q → Q < w.start.val + N.val →
      ByteStream.Held.Has Prod.fst t.held q = bitOf w.held.val (Q % N.val) := by
    intro q Q hQ h1 h2
    unfold ByteStream.Held.Has
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨e, he, hk⟩
      obtain ⟨i, hi, hb, rfl⟩ := (mem_heldFrom _ _ _ _ _ e).mp (heldP'.mem_iff.mp he)
      have hk' : (((base + i : Nat) : Int) - 2 ^ 32) = q := by simpa using hk
      have : base + i = Q := by omega
      rw [← this]; exact hb
    · intro hb
      refine ⟨(((base + (Q - base) : Nat) : Int) - 2 ^ 32,
          octet (w.bytes.val.getD ((base + (Q - base)) % N.val) 0#u8)),
        heldP'.mem_iff.mpr ((mem_heldFrom _ _ _ _ _ _).mpr
          ⟨Q - base, by omega, by rw [show base + (Q - base) = Q by omega]; exact hb, rfl⟩), ?_⟩
      simp only [beq_iff_eq]
      omega
  -- An octet's position is admitted exactly when it lies in `[low, high)`.
  have adm_iff : ∀ j, j < seg.data.length →
      admits t (segStart t seg + j) = decide (low ≤ first + j ∧ first + j < high) := by
    intro j hj
    unfold admits TcpSpec.inWindow
    unfold textHigh at hhigh
    apply Bool.eq_iff_iff.mpr
    cases hf : t.heldFin with
    | none =>
      simp only [hf] at hhigh
      simp only [Option.any_none, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      constructor <;> intro h <;> omega
    | some f =>
      simp only [hf] at hhigh
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, decide_eq_true_eq, not_le]
      constructor <;> intro h <;> omega
  -- The spec's count of free admitted positions is the engine's `freeIn`.
  have cnt : ∀ j, first + j ≤ high →
      admitCount (admits t) t.held (segStart t seg) j = freeIn N.val w.held.val low (max low (first + j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      unfold admitCount freeIn
      have : max low (first + 0) = low := by omega
      rw [this]; simp
    | succ j ih =>
      intro hj
      have hjl : j < seg.data.length := by omega
      unfold admitCount
      rw [Finset.sum_range_succ]
      unfold admitCount at ih
      rw [ih (by omega), adm_iff j hjl]
      by_cases hl : low ≤ first + j
      · have hin : low ≤ first + j ∧ first + j < high := ⟨hl, by omega⟩
        simp only [hin]
        rw [has_iff _ (first + j) (by push_cast; omega) (by omega) (by omega),
          show max low (first + j) = first + j by omega,
          show max low (first + (j + 1)) = first + j + 1 by omega,
          freeIn_split N.val w.held.val low (first + j) (first + j + 1) hl (by omega)]
        unfold freeIn
        simp
      · have hout : ¬ (low ≤ first + j ∧ first + j < high) := fun h => hl h.1
        simp only [hout, decide_false, Bool.false_and, Bool.toNat_false, Nat.add_zero]
        rw [show max low (first + j) = low by omega, show max low (first + (j + 1)) = low by omega]
  -- `NewPos` at an octet's position is `newEntries`' condition for it.
  have np_iff : ∀ j, j < seg.data.length →
      NewPos N.val w.held.val low high budget (first + j) =
        (admits t (segStart t seg + j) && !ByteStream.Held.Has Prod.fst t.held (segStart t seg + j) &&
          decide (admitCount (admits t) t.held (segStart t seg) j <
            t.receiveCapacity - t.ready.length - t.held.length)) := by
    intro j hj
    rw [adm_iff j hj, ← hbud]
    unfold NewPos
    by_cases hin : low ≤ first + j ∧ first + j < high
    · rw [has_iff _ (first + j) (by push_cast; omega) (by omega) (by omega), cnt j (by omega),
        show max low (first + j) = first + j by omega]
    · simp [hin]
  -- Both lists hold each position once.
  obtain ⟨hR, -⟩ := retainText_closed t seg
  rw [hR]
  set NE := newEntries (admits t) t.held (segStart t seg) seg.data
    (t.receiveCapacity - t.ready.length - t.held.length) with hNE
  have ndT : (t.held.map Prod.fst).Nodup := (heldP.map Prod.fst).nodup_iff.mpr (heldList_nodup w)
  have ndNE : NE.Nodup := by
    rw [hNE]
    unfold newEntries
    apply List.Nodup.filterMap _ List.nodup_range
    intro a a' b ha ha'
    split at ha <;> split at ha' <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at ha ha'
    rw [← ha'] at ha
    simp only [Prod.mk.injEq] at ha
    omega
  have disj : ∀ e ∈ t.held, e ∉ NE := by
    intro e he hn
    obtain ⟨j, hj, hc, rfl⟩ := mem_newEntries.mp hn
    have : ByteStream.Held.Has Prod.fst t.held (segStart t seg + j) = true := by
      unfold ByteStream.Held.Has
      rw [List.any_eq_true]
      exact ⟨_, he, by simp⟩
    simp [this] at hc
  have nd : (t.held ++ NE).Nodup :=
    List.nodup_append.mpr ⟨ndT.of_map _, ndNE, fun a ha b hb hab => disj a ha (hab ▸ hb)⟩
  have ndH : (heldList w').Nodup := (heldList_nodup w').of_map _
  apply (List.perm_ext_iff_of_nodup nd ndH).mpr
  intro e
  have hw' : heldList w' = heldFrom N.val w'.held.val w'.bytes.val base (N.val - w.ready.val) := by
    unfold heldList; rw [st, rd, hbase]
  rw [hw', List.mem_append]
  constructor
  · rintro (he | he)
    · obtain ⟨i, hi, hb, rfl⟩ := (mem_heldFrom _ _ _ _ _ e).mp (heldP'.mem_iff.mp he)
      have r1 : w.start.val ≤ base + i := by omega
      have r2 : base + i < w.start.val + N.val := by omega
      have npf : NewPos N.val w.held.val low high budget (base + i) = false := by
        unfold NewPos; simp [hb]
      refine (mem_heldFrom _ _ _ _ _ _).mpr ⟨i, hi, by rw [bits _ r1 r2, hb]; rfl, ?_⟩
      rw [bytes _ r1 r2, npf]
      rfl
    · obtain ⟨j, hj, hc, rfl⟩ := mem_newEntries.mp he
      have np := np_iff j hj
      rw [← np] at hc
      have hin : low ≤ first + j ∧ first + j < high := by
        unfold NewPos at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
      have r1 : w.start.val ≤ first + j := by omega
      have r2 : first + j < w.start.val + N.val := by omega
      refine (mem_heldFrom _ _ _ _ _ _).mpr ⟨first + j - base, by omega, ?_, ?_⟩
      · rw [show base + (first + j - base) = first + j by omega, bits _ r1 r2, hc, Bool.or_true]
      · rw [show base + (first + j - base) = first + j by omega, bytes _ r1 r2, hc]
        simp only [↓reduceIte, show first + j - first = j by omega, Prod.mk.injEq, and_true]
        push_cast
        omega
  · intro he
    obtain ⟨i, hi, hb, rfl⟩ := (mem_heldFrom _ _ _ _ _ e).mp he
    have r1 : w.start.val ≤ base + i := by omega
    have r2 : base + i < w.start.val + N.val := by omega
    rw [bits _ r1 r2] at hb
    rw [bytes _ r1 r2]
    cases h0 : bitOf w.held.val ((base + i) % N.val)
    · rw [h0, Bool.false_or] at hb
      right
      have hin : low ≤ base + i ∧ base + i < high := by
        unfold NewPos at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1.1
      have hj : base + i - first < seg.data.length := by omega
      have np := np_iff (base + i - first) hj
      rw [show first + (base + i - first) = base + i by omega, hb] at np
      refine mem_newEntries.mpr ⟨base + i - first, hj, np.symm, ?_⟩
      simp only [hb, ↓reduceIte, Prod.mk.injEq, and_true]
      push_cast
      omega
    · left
      have npf : NewPos N.val w.held.val low high budget (base + i) = false := by
        unfold NewPos; simp [h0]
      rw [npf]
      exact heldP'.mem_iff.mpr ((mem_heldFrom _ _ _ _ _ _).mpr ⟨i, hi, h0, rfl⟩)

#print axioms retain_view

end TcpEngineRefines
