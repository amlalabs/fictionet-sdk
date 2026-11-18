import TcpEngineRefines.Drain

/-! # The receive window's other operations and the SACK block count

`new`, `clear_held`, `reset` and `next` return normally and keep `Shape`
and `RunsExact`; `report_count_spec` says the number of SACK blocks a
segment carries is the least of the budget and the window's held runs
(RFC 2018 section 4). `two_runs` is a window holding two runs that meets
both predicates.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

theorem bitOf_zeros (k s : Nat) : bitOf (List.replicate k 0#u64) s = false := by
  unfold bitOf
  rw [List.getD_eq_getElem?_getD]
  by_cases h : s / 64 < k
  · rw [List.getElem?_replicate_of_lt h]; simp
  · rw [List.getElem?_eq_none (by simpa using h)]; simp

/-- With no held bit there is no run. -/
theorem runs_of_clear {N WORDS : Usize} (w : receive.Window N WORDS)
    (h : ∀ s, bitOf w.held.val s = false) : heldRuns w = 0 ∧ heldBits w = 0 := by
  constructor
  · unfold heldRuns
    exact startsIn_zero _ _ _ _ (fun p _ _ => by unfold runStart; simp [h])
  · unfold heldBits
    apply Finset.sum_eq_zero
    intro s _; simp [h]

/-- No held bit when the count is zero. -/
theorem clear_of_count {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (h0 : w.held_count.val = 0) (s : Nat) (hs : s < N.val) : bitOf w.held.val s = false := by
  have c := sh.count
  rw [h0] at c
  unfold heldBits at c
  have := (Finset.sum_eq_zero_iff.mp c.symm) s (Finset.mem_range.mpr hs)
  cases hb : bitOf w.held.val s
  · rfl
  · rw [hb] at this; simp at this

/-- Bits of slots past the window are never read: a window's runs and
bits depend only on its `N` slots. -/
theorem held_clear {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (h0 : w.held_count.val = 0) : heldRuns w = 0 := by
  have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
  unfold heldRuns
  apply startsIn_zero
  intro p _ _
  unfold runStart
  rw [clear_of_count w sh h0 _ (Nat.mod_lt _ hNpos)]
  simp

/-- `Window::new`: an empty window with its shape and no runs. -/
theorem new_spec (N WORDS : Usize) (hN : N.val = 64 * WORDS.val) (hW : 0 < WORDS.val) :
    ∃ w, receive.Window.new N WORDS = ok w ∧ Shape w ∧ RunsExact w ∧ w.start.val = 0 ∧
      w.ready.val = 0 ∧ w.held_count.val = 0 := by
  obtain ⟨b, hb, hbv, hbl⟩ := TableProofs.ok_of_spec
    (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 N rfl)
  obtain ⟨h, hh, hhv, hhl⟩ := TableProofs.ok_of_spec
    (alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 WORDS rfl)
  unfold receive.Window.new
  simp only [hb, hh, bind_ok]
  have clear : ∀ s, bitOf h.val s = false := fun s => by rw [hhv]; exact bitOf_zeros _ _
  let w : receive.Window N WORDS :=
    { bytes := b, held := h, held_count := 0#u64, runs := 0#u64, start := 0#u64, ready := 0#u64 }
  obtain ⟨r0, b0⟩ := runs_of_clear w clear
  have nmax : N.val < U64.max := by
    have := usize_le N; rw [U64.max_eq] at this ⊢; omega
  refine ⟨w, rfl, ⟨hN, hW, hbl, hhl, by rw [b0]; rfl, by simp [w], fun p h1 h2 => by simp [w] at h2,
    by simpa [w] using nmax⟩, by unfold RunsExact; rw [r0]; rfl, rfl, rfl, rfl⟩

theorem clear_held_loop_spec (WORDS : Usize) :
    ∀ (d : Nat) (v : alloc.vec.Vec U64) (i : Usize), WORDS.val - i.val = d →
      v.val.length = WORDS.val → i.val ≤ WORDS.val →
      ∃ v', receive.Window.clear_held_loop WORDS v i = ok v' ∧ v'.val.length = WORDS.val ∧
        (∀ j, j < i.val → v'.val.getD j 0#u64 = v.val.getD j 0#u64) ∧
        (∀ j, i.val ≤ j → v'.val.getD j 0#u64 = 0#u64) := by
  intro d
  induction d with
  | zero =>
    intro v i hd hl hi
    unfold receive.Window.clear_held_loop
    have : ¬ i < WORDS := by intro h; have : i.val < WORDS.val := h; omega
    simp only [this, ↓reduceIte]
    refine ⟨v, rfl, hl, fun _ _ => rfl, fun j hj => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  | succ d ih =>
    intro v i hd hl hi
    unfold receive.Window.clear_held_loop
    have hlt : i < WORDS := by show i.val < WORDS.val; omega
    simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_mut_slice_index]
    obtain ⟨p, hp, _, hp2⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_mut_usize_spec v i (by show i.val < v.val.length; omega))
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
      (by have := WORDS.hBounds; scalar_tac))
    simp only [hp, hi1, bind_ok]
    have i1v : i1.val = i.val + 1 := by rw [hi1v]; rfl
    have setv : (p.2 0#u64).val = v.val.set i.val 0#u64 := by rw [hp2, alloc.vec.Vec.set_val_eq]
    obtain ⟨v', hv', hlen, hpre, hzero⟩ := ih (p.2 0#u64) i1 (by omega)
      (by rw [setv]; simp [hl]) (by omega)
    refine ⟨v', hv', hlen, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hpre j (by omega), setv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (by omega)]
    · by_cases hji : j = i.val
      · rw [hpre j (by omega), setv, List.getD_eq_getElem?_getD, hji, List.getElem?_set_self (by omega)]
        rfl
      · exact hzero j (by omega)
/-- `clear_held` drops every held bit and keeps the shape and the count. -/
theorem clear_held_spec {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) :
    ∃ w', receive.Window.clear_held w = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      w'.start = w.start ∧ w'.ready = w.ready ∧ w'.bytes = w.bytes ∧ w'.held_count.val = 0 ∧
      (∀ s, s < N.val → bitOf w'.held.val s = false) := by
  unfold receive.Window.clear_held
  by_cases hc : w.held_count > 0#u64
  · simp only [hc, ↓reduceIte]
    obtain ⟨v, hv, hlen, _, hzero⟩ := clear_held_loop_spec WORDS WORDS.val w.held 0#usize (by simp)
      sh.held_len (by simp)
    rw [hv]
    simp only [bind_ok]
    let w' : receive.Window N WORDS := { w with held := v, held_count := 0#u64, runs := 0#u64 }
    have clear : ∀ s, bitOf w'.held.val s = false := fun s => by
      show bitOf v.val s = false; unfold bitOf; rw [hzero (s / 64) (by simp)]; simp
    obtain ⟨r0, b0⟩ := runs_of_clear w' clear
    refine ⟨w', rfl, ⟨sh.words, sh.some_words, sh.bytes_len, hlen,
      by rw [b0]; rfl, sh.ready_le, fun p _ _ => clear _, sh.room⟩, by unfold RunsExact; rw [r0]; rfl,
      rfl, rfl, rfl, rfl, fun s _ => clear s⟩
  · simp only [hc, ↓reduceIte]
    have h0 : w.held_count.val = 0 := by
      have : ¬ 0 < w.held_count.val := hc; omega
    exact ⟨w, rfl, sh, re, rfl, rfl, rfl, h0, fun s hs => clear_of_count w sh h0 s hs⟩

/-- `reset`: nothing held, the next position at `next`. -/
theorem reset_spec {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) (next : U64) (room : next.val + N.val < U64.max) :
    ∃ w', receive.Window.reset w next = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      w'.start = next ∧ w'.ready.val = 0 ∧ w'.held_count.val = 0 := by
  obtain ⟨w1, h1, sh1, re1, _, _, _, c1, clear1⟩ := clear_held_spec w sh re
  unfold receive.Window.reset
  simp only [h1, bind_ok]
  refine ⟨{ w1 with start := next, ready := 0#u64 }, rfl, ⟨sh1.words, sh1.some_words,
    sh1.bytes_len, sh1.held_len, sh1.count, by simp,
    fun p h1 h2 => by dsimp only at h1 h2; have : (0#u64 : U64).val = 0 := rfl; omega, room⟩,
    re1, rfl, rfl, c1⟩

/-- `next`: the position after the ready text. -/
theorem next_spec {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w) :
    ∃ r, receive.Window.next w = ok r ∧ r.val = w.start.val + w.ready.val := by
  have := sh.room; have := sh.ready_le
  exact TableProofs.ok_of_spec (U64.add_spec (x := w.start) (y := w.ready) (by omega))

/-- RFC 2018 section 4 (`TcpSpec.reportBlocks`' count): with SACK on, a
segment carries as many blocks as the budget allows, at most the number
of held runs; without SACK none. -/
theorem report_count_spec {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (asMut : core.convert.AsMut B (Slice U8))
    (clone : core.clone.Clone B) (services : types.Services S B)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (with_data : Bool)
    (budget : U64)
    (hb : rules.Tcp.report_budget asRef asMut clone services s with_data = ok budget)
    (re : RunsExact s.window) :
    ∃ r, rules.Tcp.report_count asRef asMut clone services s with_data = ok r ∧
      r.val = if s.tcb.sack_peer then min budget.val (heldRuns s.window) else 0 := by
  unfold rules.Tcp.report_count
  by_cases hs : s.tcb.sack_peer
  · simp only [hs, ↓reduceIte, hb, bind_ok, receive.Window.impl.runs]
    obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (min64_spec budget s.window.runs)
    exact ⟨r, hr, by rw [hrv, re]⟩
  · simp only [hs, ↓reduceIte, Bool.false_eq_true]
    exact ⟨0#u64, rfl, rfl⟩

/-! ## A window with two runs -/
/-- Slots 1, 2, 5 and 6 of a 64-slot window held: two runs. -/
def twoRuns : receive.Window 64#usize 1#usize where
  bytes := .from (List.replicate 64 0#u8) (by simp; scalar_tac)
  held := .from [102#u64] (by simp; scalar_tac)
  held_count := 4#u64
  runs := 2#u64
  start := 0#u64
  ready := 0#u64

set_option maxRecDepth 100000 in
theorem twoRuns_held : heldRuns twoRuns = 2 := by decide

set_option maxRecDepth 100000 in
theorem twoRuns_bits : heldBits twoRuns = 4 := by decide

theorem two_runs : Shape twoRuns ∧ RunsExact twoRuns ∧ heldRuns twoRuns = 2 := by
  refine ⟨⟨rfl, by decide, by simp [twoRuns], by simp [twoRuns], by rw [twoRuns_bits]; rfl,
    by simp [twoRuns], fun p h1 h2 => by simp [twoRuns] at h2, by simp [twoRuns, U64.max_eq]⟩,
    ?_, twoRuns_held⟩
  unfold RunsExact; rw [twoRuns_held]; rfl

#print axioms new_spec
#print axioms clear_held_spec
#print axioms reset_spec
#print axioms report_count_spec
#print axioms two_runs

end TcpEngineRefines
