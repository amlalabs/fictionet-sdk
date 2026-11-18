import TcpEngineRefines.Runs

/-! # Changing held bits, and `drain`

General facts about a change of the held bits (`runs_local`: only the
positions it touches and the one after can change their run status),
then `take_run` and `drain`: drain returns normally on every window
with its `Shape`, keeps `Shape` and `RunsExact`, and takes the octets of
one run from the next position.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-! ## Positions and slots -/

/-- Two positions of one window of `n` with the same slot are equal. -/
theorem eq_of_mod_eq (n a q q' : Nat) (h1 : a ≤ q) (h2 : q < a + n) (h3 : a ≤ q')
    (h4 : q' < a + n) (h : q % n = q' % n) : q = q' := by
  rcases Nat.le_total q q' with hle | hle
  · have hd : n ∣ q' - q := (Nat.modEq_iff_dvd' hle).mp h
    have : q' - q = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd : n ∣ q - q' := (Nat.modEq_iff_dvd' hle).mp h.symm
    have : q - q' = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- The slot of a position a few places after another in the same word. -/
theorem mod_add_small (n a i : Nat) (h : a % n + i < n) : (a + i) % n = a % n + i := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show i < n by omega), Nat.mod_eq_of_lt h]

theorem startsIn_rotate (n : Nat) (hn : 0 < n) (l : List U64) (a : Nat) :
    startsIn n l 0 n = startsIn n l a (a + n) := by
  unfold startsIn
  have := sum_rotate n (fun p => (runStart n l p).toNat) a
  simp only [runStart_mod _ _ _ hn] at this
  rw [this, Finset.range_eq_Ico]

/-- Bits changed only at positions `[low, high)` change the run status of
positions in `[low, min (high + 1) (low + n))` alone. -/
theorem runs_local (n : Nat) (hn : 0 < n) (l l' : List U64) (low high : Nat) (hlh : low ≤ high)
    (frame : ∀ q, high ≤ q → q < low + n → bitOf l' (q % n) = bitOf l (q % n)) :
    startsIn n l' 0 n + startsIn n l low (min (high + 1) (low + n)) =
      startsIn n l 0 n + startsIn n l' low (min (high + 1) (low + n)) := by
  rw [startsIn_rotate n hn l low, startsIn_rotate n hn l' low,
    startsIn_split n l low (min (high + 1) (low + n)) (low + n) (by omega) (by omega),
    startsIn_split n l' low (min (high + 1) (low + n)) (low + n) (by omega) (by omega),
    startsIn_congr n l' l (min (high + 1) (low + n)) (low + n) ?_]
  · ring
  · intro p h1 h2
    unfold runStart
    have pred : (p + n - 1) % n = (p - 1) % n := by
      rw [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right]
    rw [pred, frame p (by omega) h2, frame (p - 1) (by omega) (by omega)]

/-- How many positions of `[a, b)` are held. -/
def bitsIn (n : Nat) (l : List U64) (a b : Nat) : Nat :=
  ∑ p ∈ Finset.Ico a b, (bitOf l (p % n)).toNat

theorem heldBits_rotate {N WORDS : Usize} (w : receive.Window N WORDS) (a : Nat) :
    heldBits w = bitsIn N.val w.held.val a (a + N.val) := by
  unfold heldBits bitsIn
  rw [sum_rotate N.val (fun s => (bitOf w.held.val s).toNat) a]

theorem bitsIn_split (n : Nat) (l : List U64) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    bitsIn n l a c = bitsIn n l a b + bitsIn n l b c := by
  unfold bitsIn
  rw [Finset.sum_Ico_consecutive _ h1 h2]

theorem bitsIn_all (n : Nat) (l : List U64) (a b : Nat) (h : ∀ q, a ≤ q → q < b → bitOf l (q % n) = true) :
    bitsIn n l a b = b - a := by
  unfold bitsIn
  calc ∑ q ∈ Finset.Ico a b, (bitOf l (q % n)).toNat = ∑ q ∈ Finset.Ico a b, 1 :=
        Finset.sum_congr rfl (fun q hq => by rw [Finset.mem_Ico] at hq; simp [h q hq.1 hq.2])
    _ = b - a := by simp

theorem bitsIn_none (n : Nat) (l : List U64) (a b : Nat) (h : ∀ q, a ≤ q → q < b → bitOf l (q % n) = false) :
    bitsIn n l a b = 0 := by
  unfold bitsIn
  apply Finset.sum_eq_zero
  intro q hq
  rw [Finset.mem_Ico] at hq
  rw [h q hq.1 hq.2]; rfl

theorem bitsIn_congr (n : Nat) (l l' : List U64) (a b : Nat)
    (h : ∀ q, a ≤ q → q < b → bitOf l (q % n) = bitOf l' (q % n)) :
    bitsIn n l a b = bitsIn n l' a b := by
  unfold bitsIn
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_Ico] at hq
  rw [h q hq.1 hq.2]

/-- A word written into a list of words. -/
theorem bitOf_set (l : List U64) (j : Nat) (v : U64) (s : Nat) (hj : j < l.length) :
    bitOf (l.set j v) s = if s / 64 = j then v.val.testBit (s % 64) else bitOf l s := by
  unfold bitOf
  by_cases h : s / 64 = j
  · subst h; simp [List.getD_eq_getElem?_getD, hj]
  · simp [h, List.getD_eq_getElem?_getD]

/-- A word with the bits `[o, o + r)` cleared. -/
theorem clear_bits (x m : U64) (o r : Nat)
    (hm : ∀ i, m.val.testBit i = decide (o ≤ i ∧ i < o + r)) (i : Nat) (hi : i < 64) :
    (x &&& ~~~m).val.testBit i = (x.val.testBit i && !decide (o ≤ i ∧ i < o + r)) := by
  rw [UScalar.val_and, Nat.testBit_and, not_val, Nat.testBit_two_pow_sub_succ (by scalar_tac), hm]
  simp [hi]

/-! ## `take_run` -/

/-- `w` is `w0` after `take_run` took `k` octets: the bits of the `k`
positions from the next one were set and are now clear, and those
octets moved from held to ready. -/
structure Taken {N WORDS : Usize} (w0 w : receive.Window N WORDS) (k : Nat) : Prop where
  bytes : w.bytes = w0.bytes
  start : w.start = w0.start
  runs : w.runs = w0.runs
  ready : w.ready.val = w0.ready.val + k
  count : w.held_count.val + k = w0.held_count.val
  len : w.held.val.length = w0.held.val.length
  fits : w0.ready.val + k ≤ N.val
  bits : ∀ q, w0.start.val + w0.ready.val ≤ q → q < w0.start.val + w0.ready.val + N.val →
    bitOf w.held.val (q % N.val) =
      (decide (w0.start.val + w0.ready.val + k ≤ q) && bitOf w0.held.val (q % N.val))
  set : ∀ q, w0.start.val + w0.ready.val ≤ q → q < w0.start.val + w0.ready.val + k →
    bitOf w0.held.val (q % N.val) = true

theorem taken_zero {N WORDS : Usize} (w0 : receive.Window N WORDS) (sh : Shape w0) :
    Taken w0 w0 0 := by
  refine ⟨rfl, rfl, rfl, by simp, by simp, rfl, by simpa using sh.ready_le, ?_, ?_⟩
  · intro q h1 _; simp [h1]
  · intro q h1 h2; omega

theorem take_run_loop_spec {N WORDS : Usize} (w0 : receive.Window N WORDS) (sh : Shape w0)
    (fuel : U64) :
    ∀ (d : Nat) (w : receive.Window N WORDS) (k : U64), fuel.val - k.val = d → k.val ≤ fuel.val →
      Taken w0 w k.val →
      ∃ t w', receive.Window.take_run_loop w fuel k = ok (t, w') ∧ k.val ≤ t.val ∧
        t.val ≤ fuel.val ∧ Taken w0 w' t.val ∧
        (t.val < fuel.val →
          bitOf w'.held.val ((w0.start.val + w0.ready.val + t.val) % N.val) = false) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro w k hd hk tk
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  have hl : w.held.val.length = WORDS.val := by rw [tk.len]; exact sh.held_len
  have hl' : w.held.length = WORDS.val := hl
  unfold receive.Window.take_run_loop
  by_cases hlt : k < fuel
  · have hltv : k.val < fuel.val := hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    obtain ⟨at', hat, hatv⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := w.start) (y := w.ready)
        (by rw [tk.start, tk.ready]; have := sh.room; have := tk.fits; omega))
    rw [tk.start, tk.ready] at hatv
    have hNv : (UScalar.cast .U64 N).val = N.val := wide N
    obtain ⟨slot, hslot, hslotv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec at' (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
    rw [hNv] at hslotv
    have slot_lt : slot.val < N.val := by rw [hslotv]; exact Nat.mod_lt _ hNpos
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (U64.div_spec slot (y := 64#u64) (by simp))
    rw [show (64#u64 : U64).val = 64 from rfl] at hi1v
    have word_lt : i1.val < WORDS.val := by rw [hi1v]; omega
    have wordv : (UScalar.cast .Usize i1).val = i1.val :=
      narrow i1 (by have := usize_le WORDS; have := WORDS.hBounds; scalar_tac)
    obtain ⟨offset, hoff, hoffv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec slot (y := 64#u64) (by simp))
    rw [show (64#u64 : U64).val = 64 from rfl] at hoffv
    have off_lt : offset.val < 64 := by rw [hoffv]; exact Nat.mod_lt _ (by norm_num)
    obtain ⟨i2, hi2, hi2v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := 64#u64) (y := offset) (by simp; omega))
    obtain ⟨i3, hi3, hi3v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := fuel) (y := k) (by omega))
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec i2 i3)
    rw [hi2v, hi3v, show (64#u64 : U64).val = 64 from rfl] at hnv
    have hidx : (UScalar.cast .Usize i1).val < w.held.length := by rw [wordv, hl']; exact word_lt
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_usize_spec w.held (UScalar.cast .Usize i1) hidx)
    obtain ⟨bits, hbits, hbitsv, _⟩ := TableProofs.ok_of_spec
      (U64.ShiftRight_spec x offset (by simpa using off_lt))
    obtain ⟨to1, hto1, hto1v⟩ := TableProofs.ok_of_spec (receive.trailing_ones x |> fun _ =>
      trailing_ones_spec bits)
    obtain ⟨run, hrun, hrunv⟩ := TableProofs.ok_of_spec (min64_spec to1 n)
    -- The word read, and the bits of the positions from `at'`.
    have xg : w.held.val.getD i1.val 0#u64 = x := by
      rw [hxv, getD_eq _ _ _ (by rw [hl]; exact word_lt)]
      simp only [wordv]
    have slot_eq : slot.val = 64 * i1.val + offset.val := by omega
    have posbit : ∀ i, i < 64 - offset.val →
        bitOf w.held.val ((at'.val + i) % N.val) = bits.val.testBit i := by
      intro i hi
      rw [mod_add_small N.val at'.val i (by rw [← hslotv]; omega), ← hslotv]
      unfold bitOf
      rw [show (slot.val + i) / 64 = i1.val by omega, show (slot.val + i) % 64 = offset.val + i by omega,
        xg, hbitsv, Nat.testBit_shiftRight]
    have run_le_n : run.val ≤ n.val := by omega
    have run_set : ∀ i, i < run.val → bitOf w.held.val ((at'.val + i) % N.val) = true := by
      intro i hi
      rw [posbit i (by omega)]
      exact hto1v.2.1 i (by omega)
    by_cases hr0 : run = 0#u64
    · simp only [hx, alloc.vec.Vec.index_slice_index, hat, hslot, hi1, hoff, hi2, hi3, hn, hbits,
        hto1, hrun, hr0, ↓reduceIte, bind_ok]
      refine ⟨k, w, rfl, le_rfl, le_of_lt hltv, tk, fun _ => ?_⟩
      -- The loop stopped on a clear bit: the word's bit at the next position.
      have r0 : run.val = 0 := by rw [hr0]; rfl
      have to0 : to1.val = 0 := by omega
      have nb := hto1v.2.2 (by omega)
      rw [to0] at nb
      have pb := posbit 0 (by omega)
      rw [Nat.add_zero, nb] at pb
      rw [show w0.start.val + w0.ready.val + k.val = at'.val by omega]
      exact pb
    · have run_pos : 0 < run.val := by
        rcases Nat.eq_zero_or_pos run.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hr0
        · exact h
      -- The run does not wrap onto the ready text or the positions taken.
      have fits : w0.ready.val + k.val + run.val ≤ N.val := by
        by_contra hc
        have tf := tk.fits
        have p_in : at'.val ≤ w0.start.val + N.val := by omega
        have p_lt : w0.start.val + N.val < at'.val + run.val := by omega
        have hset := run_set (w0.start.val + N.val - at'.val) (by omega)
        rw [show at'.val + (w0.start.val + N.val - at'.val) = w0.start.val + N.val by omega] at hset
        by_cases hr : 0 < w0.ready.val
        · have clear := sh.ready_clear w0.start.val le_rfl (by omega)
          have tb := tk.bits (w0.start.val + N.val) (by omega) (by omega)
          rw [Nat.add_mod_right] at tb hset
          rw [tb, clear] at hset
          simp at hset
        · have k_pos : 0 < k.val := by omega
          have tb := tk.bits (w0.start.val + w0.ready.val) le_rfl (by omega)
          rw [show w0.start.val + N.val = (w0.start.val + w0.ready.val) + N.val by omega,
            Nat.add_mod_right] at hset
          rw [tb] at hset
          simp at hset
          omega
      have taken_set : ∀ q, w0.start.val + w0.ready.val ≤ q →
          q < w0.start.val + w0.ready.val + (k.val + run.val) → bitOf w0.held.val (q % N.val) = true := by
        intro q h1 h2
        by_cases hq : q < w0.start.val + w0.ready.val + k.val
        · exact tk.set q h1 hq
        · have hs := run_set (q - at'.val) (by omega)
          rw [show at'.val + (q - at'.val) = q by omega] at hs
          rw [tk.bits q h1 (by omega)] at hs
          simp only [Bool.and_eq_true] at hs
          exact hs.2
      have count_ge : k.val + run.val ≤ w0.held_count.val := by
        rw [sh.count, heldBits_rotate w0 (w0.start.val + w0.ready.val),
          bitsIn_split N.val w0.held.val (w0.start.val + w0.ready.val)
            (w0.start.val + w0.ready.val + (k.val + run.val)) _ (by omega) (by omega),
          bitsIn_all N.val w0.held.val _ _ taken_set]
        omega
      obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (mask_spec offset run off_lt (by omega))
      obtain ⟨i10, hi10, hi10v, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := w.held_count) (y := run) (by have := tk.count; omega))
      obtain ⟨i11, hi11, hi11v⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := w.ready) (y := run) (by rw [tk.ready]; have := usize_le N; omega))
      obtain ⟨taken1, ht1, ht1v⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := k) (y := run) (by have := usize_le N; omega))
      -- The window after this word.
      let newHeld := w.held.set (UScalar.cast .Usize i1) (x &&& ~~~m)
      let w' : receive.Window N WORDS := { w with held := newHeld, held_count := i10, ready := i11 }
      have tk' : Taken w0 w' taken1.val := by
        refine ⟨tk.bytes, tk.start, tk.runs, ?_, ?_, ?_, by rw [ht1v]; omega, ?_, ?_⟩
        · show i11.val = _; rw [hi11v, tk.ready, ht1v]; ring
        · show i10.val + _ = _; rw [hi10v, ht1v]; have := tk.count; omega
        · show (w.held.set _ _).val.length = _; simp [tk.len]
        · intro q h1 h2
          show bitOf (w.held.set _ _).val (q % N.val) = _
          rw [alloc.vec.Vec.set_val_eq, bitOf_set _ _ _ _ (by rw [wordv, hl]; exact word_lt), wordv,
            ht1v]
          have qlt : q % N.val < N.val := Nat.mod_lt _ hNpos
          by_cases hq : at'.val ≤ q ∧ q < at'.val + run.val
          · have qm : q % N.val = slot.val + (q - at'.val) := by
              rw [show q = at'.val + (q - at'.val) by omega, mod_add_small N.val at'.val _
                (by rw [← hslotv]; omega), ← hslotv]
              congr 1; omega
            rw [qm, show (slot.val + (q - at'.val)) / 64 = i1.val by omega]
            simp only [↓reduceIte]
            rw [clear_bits x m offset.val run.val hmv _ (by omega)]
            have : decide (offset.val ≤ (slot.val + (q - at'.val)) % 64 ∧
                (slot.val + (q - at'.val)) % 64 < offset.val + run.val) = true := by
              simp only [decide_eq_true_eq]; omega
            rw [this]
            simp only [Bool.not_true, Bool.and_false]
            have : decide (w0.start.val + w0.ready.val + (k.val + run.val) ≤ q) = false := by
              simp only [decide_eq_false_iff_not]; omega
            rw [this, Bool.false_and]
          · have same : bitOf (w.held.val.set i1.val (x &&& ~~~m)) (q % N.val) =
                bitOf w.held.val (q % N.val) := by
              rw [bitOf_set _ _ _ _ (by rw [hl]; exact word_lt)]
              split
              · rename_i hw
                rw [clear_bits x m offset.val run.val hmv _ (Nat.mod_lt _ (by norm_num))]
                have notin : ¬ (offset.val ≤ q % N.val % 64 ∧ q % N.val % 64 < offset.val + run.val) := by
                  intro hin
                  have e : q % N.val = (at'.val + (q % N.val % 64 - offset.val)) % N.val := by
                    rw [mod_add_small N.val at'.val _ (by rw [← hslotv]; omega), ← hslotv]
                    omega
                  have := eq_of_mod_eq N.val (w0.start.val + w0.ready.val) q
                    (at'.val + (q % N.val % 64 - offset.val)) h1 h2 (by omega) (by omega)
                    e
                  omega
                simp only [notin, decide_false, Bool.not_false, Bool.and_true]
                unfold bitOf
                rw [hw, xg]
              · rfl
            rw [bitOf_set _ _ _ _ (by rw [hl]; exact word_lt)] at same
            rw [same, tk.bits q h1 h2]
            have : decide (w0.start.val + w0.ready.val + k.val ≤ q) =
                decide (w0.start.val + w0.ready.val + (k.val + run.val) ≤ q) := by
              simp only [decide_eq_decide]; omega
            rw [this]
        · intro q h1 h2; exact taken_set q h1 (by rw [ht1v] at h2; exact h2)
      have hidx' := hidx
      obtain ⟨⟨xm, back⟩, hxm, hxmv⟩ : ∃ p, alloc.vec.Vec.index_mut_usize w.held (UScalar.cast .Usize i1) = ok p ∧
          p.1 = x ∧ p.2 = w.held.set (UScalar.cast .Usize i1) := by
        obtain ⟨p, hp, h1, h2⟩ := TableProofs.ok_of_spec
          (alloc.vec.Vec.index_mut_usize_spec w.held (UScalar.cast .Usize i1) hidx')
        exact ⟨p, hp, by rw [h1, ← hxv], h2⟩
      obtain ⟨hxm1, hback⟩ := hxmv
      simp only at hxm1 hback
      subst hxm1 hback
      by_cases hrn : run < n
      · simp only [hx, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, hat,
          hslot, hi1, hoff, hi2, hi3, hn, hbits, hto1, hrun, hr0, ↓reduceIte, bind_ok, hm, hxm,
          hi10, hi11, ht1, hrn]
        refine ⟨taken1, w', rfl, by omega, by rw [ht1v]; omega, tk', fun _ => ?_⟩
        -- The run ended inside the word: the bit after it is clear, and
        -- clearing the run's bits left it so.
        have run_lt : run.val < n.val := hrn
        have to1_eq : to1.val = run.val := by omega
        have off_run : offset.val + run.val < 64 := by omega
        have qv : w0.start.val + w0.ready.val + taken1.val = at'.val + run.val := by
          rw [ht1v]; omega
        have qm : (at'.val + run.val) % N.val = slot.val + run.val := by
          rw [mod_add_small N.val at'.val run.val (by rw [← hslotv]; omega), ← hslotv]
        have nb := hto1v.2.2 (by omega)
        rw [to1_eq, hbitsv, Nat.testBit_shiftRight] at nb
        show bitOf (w.held.set (UScalar.cast .Usize i1) _).val _ = false
        rw [qv, qm, alloc.vec.Vec.set_val_eq, bitOf_set _ _ _ _ (by rw [hl, wordv]; exact word_lt),
          wordv, show (slot.val + run.val) / 64 = i1.val by omega]
        simp only [↓reduceIte]
        rw [clear_bits _ m offset.val run.val hmv _ (by omega),
          show (slot.val + run.val) % 64 = offset.val + run.val by omega, nb, Bool.false_and]
      · have hrn' : run.val = n.val := by
          have : ¬ run.val < n.val := hrn; omega
        obtain ⟨t, w'', hr, h1, h2, h3, h4⟩ := ih (fuel.val - taken1.val) (by omega) w' taken1 rfl
          (by rw [ht1v]; omega) tk'
        refine ⟨t, w'', ?_, by omega, h2, h3, h4⟩
        simp only [hx, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, hat,
          hslot, hi1, hoff, hi2, hi3, hn, hbits, hto1, hrun, hr0, ↓reduceIte, bind_ok, hm, hxm,
          hi10, hi11, ht1, hrn]
        exact hr
  · simp only [hlt, ↓reduceIte]
    have : ¬ k.val < fuel.val := hlt
    exact ⟨k, w, rfl, le_rfl, by omega, tk, fun h => absurd h (by omega)⟩


#print axioms take_run_loop_spec

/-! ## `drain` -/

theorem startsIn_zero (n : Nat) (l : List U64) (a b : Nat)
    (h : ∀ p, a ≤ p → p < b → runStart n l p = false) : startsIn n l a b = 0 := by
  unfold startsIn
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_Ico] at hp
  rw [h p hp.1 hp.2]; rfl

/-- What `Taken` leaves of the window's shape. -/
theorem shape_of_taken {N WORDS : Usize} (w w' : receive.Window N WORDS) (sh : Shape w) (t : Nat)
    (tk : Taken w w' t) : Shape w' := by
  have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
  refine ⟨sh.words, sh.some_words, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show w'.bytes.val.length = _; rw [tk.bytes]; exact sh.bytes_len
  · show w'.held.val.length = _; rw [tk.len]; exact sh.held_len
  · have c := tk.count
    rw [sh.count, heldBits_rotate w (w.start.val + w.ready.val),
      bitsIn_split N.val w.held.val _ (w.start.val + w.ready.val + t) _ (by omega)
        (by have := tk.fits; omega),
      bitsIn_all N.val w.held.val _ _ tk.set] at c
    rw [heldBits_rotate w' (w.start.val + w.ready.val),
      bitsIn_split N.val w'.held.val _ (w.start.val + w.ready.val + t) _ (by omega)
        (by have := tk.fits; omega),
      bitsIn_none N.val w'.held.val _ _ (fun q h1 h2 => by
        rw [tk.bits q h1 (by have := tk.fits; omega)]; simp; omega),
      bitsIn_congr N.val w'.held.val w.held.val _ _ (fun q h1 h2 => by
        rw [tk.bits q (by omega) h2]; simp; omega)]
    omega
  · rw [tk.ready]; exact tk.fits
  · intro q h1 h2
    rw [tk.start] at h1 h2
    rw [tk.ready] at h2
    by_cases hq : q < w.start.val + w.ready.val
    · have e : (q + N.val) % N.val = q % N.val := Nat.add_mod_right _ _
      have tb := tk.bits (q + N.val) (by have := sh.ready_le; omega) (by omega)
      rw [e, sh.ready_clear q h1 hq] at tb
      rw [tb]; simp
    · rw [tk.bits q (by omega) (by have := tk.fits; omega)]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; omega
  · rw [tk.start]; exact sh.room

/-- The held runs after `Taken`, from the run status of the first
position before and of the position after the taken ones. -/
theorem runs_after_taken {N WORDS : Usize} (w w' : receive.Window N WORDS) (sh : Shape w)
    (t : Nat) (tk : Taken w w' t) (t_pos : 0 < t) :
    heldRuns w' + startsIn N.val w.held.val (w.start.val + w.ready.val) (w.start.val + w.ready.val + 1) =
      heldRuns w + (if t < N.val then
        startsIn N.val w'.held.val (w.start.val + w.ready.val + t) (w.start.val + w.ready.val + t + 1)
        else 0) := by
  have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
  have fits := tk.fits
  set a := w.start.val + w.ready.val with ha
  have loc := runs_local N.val hNpos w.held.val w'.held.val a (a + t) (by omega)
    (fun q h1 h2 => by rw [tk.bits q (by omega) h2]; simp; omega)
  unfold heldRuns
  have before : startsIn N.val w.held.val a (min (a + t + 1) (a + N.val)) =
      startsIn N.val w.held.val a (a + 1) := by
    rw [startsIn_split N.val w.held.val a (a + 1) _ (by omega) (by omega),
      startsIn_zero N.val w.held.val (a + 1) _ (fun p h1 h2 => by
        unfold runStart
        have pred : (p + N.val - 1) % N.val = (p - 1) % N.val := by
          rw [show p + N.val - 1 = (p - 1) + N.val by omega, Nat.add_mod_right]
        rw [pred, tk.set (p - 1) (by omega) (by omega)]
        simp), Nat.add_zero]
  have zero_part : startsIn N.val w'.held.val a (a + t) = 0 :=
    startsIn_zero N.val w'.held.val a (a + t) (fun p h1 h2 => by
      unfold runStart
      rw [tk.bits p h1 (by omega)]
      simp; omega)
  rw [before] at loc
  split
  · rename_i ht
    rw [show min (a + t + 1) (a + N.val) = a + t + 1 by omega,
      startsIn_split N.val w'.held.val a (a + t) (a + t + 1) (by omega) (by omega), zero_part,
      Nat.zero_add] at loc
    exact loc
  · rename_i ht
    have tN : t = N.val := by omega
    have whole : startsIn N.val w'.held.val a (min (a + t + 1) (a + N.val)) = 0 := by
      rw [show min (a + t + 1) (a + N.val) = a + t by omega]
      exact zero_part
    rw [whole, Nat.add_zero] at loc
    exact loc

/-- The held runs are unchanged when no bit is. -/
theorem runs_same {N WORDS : Usize} (w w' : receive.Window N WORDS) (sh : Shape w) (a : Nat)
    (frame : ∀ q, a ≤ q → q < a + N.val → bitOf w'.held.val (q % N.val) = bitOf w.held.val (q % N.val)) :
    heldRuns w' = heldRuns w := by
  have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
  have loc := runs_local N.val hNpos w.held.val w'.held.val a a le_rfl frame
  have one : startsIn N.val w.held.val a (min (a + 1) (a + N.val)) =
      startsIn N.val w'.held.val a (min (a + 1) (a + N.val)) := by
    apply startsIn_congr
    intro p h1 h2
    unfold runStart
    rw [frame p h1 (by omega), frame (p + N.val - 1) (by omega) (by omega)]
  unfold heldRuns
  omega

/-- `drain` returns normally on every window with its shape, takes the
octets of the run at the next position, at most `fuel`, and stops only at
`fuel` or at a position that is not held. It keeps the shape and the count
of runs. `drain_refines` (View/Window.lean) states it against `TcpSpec.drain`. -/
theorem drain_spec {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) (fuel : U64) :
    ∃ (t : U64) (w1 : receive.Window N WORDS) (r : U64),
      receive.Window.drain w fuel = ok (t, { w1 with runs := r }) ∧ t.val ≤ fuel.val ∧
      Taken w w1 t.val ∧
      (t.val < fuel.val →
        bitOf w1.held.val ((w.start.val + w.ready.val + t.val) % N.val) = false) ∧
      Shape ({ w1 with runs := r } : receive.Window N WORDS) ∧
      RunsExact ({ w1 with runs := r } : receive.Window N WORDS) := by
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  have hl : w.held.val.length = WORDS.val := sh.held_len
  have room := sh.room
  have rl := sh.ready_le
  obtain ⟨at', hat, hatv⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := w.start) (y := w.ready) (by omega))
  obtain ⟨at1, hat1, hat1v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := at') (y := 1#u64) (by simp; omega))
  obtain ⟨before, hb, hbv⟩ := starts_loop_spec w hN hW hl at1 (at1.val - at'.val) 0#u64 at' rfl
    (by simp at hat1v; omega) (by simp at hat1v ⊢; omega)
  obtain ⟨t, w1, ht, _, t_le, tk, stop⟩ := take_run_loop_spec w sh fuel fuel.val w 0#u64 (by simp)
    (by simp) (by simpa using taken_zero w sh)
  have sh1 := shape_of_taken w w1 sh t.val tk
  have next_eq : receive.Window.next w = ok at' := by unfold receive.Window.next; exact hat
  unfold receive.Window.drain
  simp only [next_eq, hat1, bind_ok, receive.Window.starts, hb, receive.Window.take_run, ht, lift]
  have hbv' : before.val = startsIn N.val w.held.val (w.start.val + w.ready.val)
      (w.start.val + w.ready.val + 1) := by
    rw [hbv, hat1v, hatv]; simp
  by_cases ht0 : t > 0#u64
  · have t_pos : 0 < t.val := ht0
    have ra := runs_after_taken w w1 sh t.val tk t_pos
    have hNv : (UScalar.cast .U64 N).val = N.val := wide N
    have b_le : before.val ≤ w.runs.val := by
      rw [hbv', re, heldRuns_from w hNpos (w.start.val + w.ready.val),
        startsIn_split N.val w.held.val _ (w.start.val + w.ready.val + 1)
          (w.start.val + w.ready.val + N.val) (by omega) (by omega)]
      omega
    obtain ⟨after, hafter, hafterv⟩ : ∃ after : U64,
        (if t < UScalar.cast .U64 N then
          (do
            let i2 ← at' + t
            let i3 ← i2 + 1#u64
            receive.Window.starts w1 i2 i3)
        else ok 0#u64) = ok after ∧
        after.val = (if t.val < N.val then startsIn N.val w1.held.val
          (w.start.val + w.ready.val + t.val) (w.start.val + w.ready.val + t.val + 1) else 0) := by
      by_cases htn : t < UScalar.cast .U64 N
      · have htn' : t.val < N.val := by rw [← hNv]; exact htn
        simp only [htn, ↓reduceIte, htn']
        have fits := tk.fits
        obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := at') (y := t) (by omega))
        obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := i2) (y := 1#u64) (by simp; omega))
        have hl1 : w1.held.val.length = WORDS.val := sh1.held_len
        obtain ⟨r, hr, hrv⟩ := starts_loop_spec w1 hN hW hl1 i3 (i3.val - i2.val) 0#u64 i2 rfl
          (by simp at hi3v; omega) (by simp at hi3v ⊢; omega)
        refine ⟨r, ?_, ?_⟩
        · simp only [hi2, hi3, bind_ok, receive.Window.starts, hr]
        · rw [hrv, hi3v, hi2v, hatv]; simp
      · have htn' : ¬ t.val < N.val := by rw [← hNv]; exact htn
        simp only [htn, ↓reduceIte, htn']
        exact ⟨0#u64, rfl, rfl⟩
    have runs1 : w1.runs = w.runs := tk.runs
    obtain ⟨i2, hi2, hi2v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := w1.runs) (y := before) (by rw [runs1]; exact b_le))
    have after_le : after.val ≤ 1 := by
      rw [hafterv]; split
      · have := startsIn_le N.val w1.held.val (w.start.val + w.ready.val + t.val)
          (w.start.val + w.ready.val + t.val + 1); omega
      · omega
    obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := i2) (y := after) (by
        rw [hi2v, runs1, re]
        have : heldRuns w ≤ N.val := by
          unfold heldRuns; have := startsIn_le N.val w.held.val 0 N.val; omega
        have := usize_le N; omega))
    refine ⟨t, w1, i3, (by
      show (if t > 0#u64 then _ else _) = _
      simp only [ht0, ↓reduceIte, hafter, hi2, hi3, bind_ok]), t_le, tk, stop, ?_, ?_⟩
    · exact ⟨sh1.words, sh1.some_words, sh1.bytes_len, sh1.held_len, sh1.count, sh1.ready_le,
        sh1.ready_clear, sh1.room⟩
    · unfold RunsExact
      show i3.val = heldRuns w1
      have re' : w.runs.val = heldRuns w := re
      rw [hi3v, hi2v, runs1, hafterv]
      rw [hafterv] at after_le
      omega
  · have t0 : t.val = 0 := by
      have : ¬ 0 < t.val := ht0; omega
    refine ⟨t, w1, w1.runs, (by
      show (if t > 0#u64 then _ else _) = _
      simp only [ht0, ↓reduceIte]), t_le, tk, stop, sh1, ?_⟩
    unfold RunsExact
    rw [tk.runs, re]
    exact (runs_same w w1 sh (w.start.val + w.ready.val) (fun q h1 h2 => by
      rw [tk.bits q h1 h2, t0]; simp [h1])).symm

#print axioms drain_spec

end TcpEngineRefines
