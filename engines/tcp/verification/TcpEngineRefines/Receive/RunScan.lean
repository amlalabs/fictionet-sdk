import TcpEngineRefines.Drain

/-! # The receive window's run scans

`holds` reads the bit of a position's slot. The forward scans find held
runs, the reverse scan finds a run's start, and `run_at` finds the run
containing a held position. SACK blocks are maximal runs of held
positions, as used by RFC 2018 section 4.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {N WORDS : Usize}

/-- `holds`: the bit of the position's slot. -/
theorem window_holds_spec (w : receive.Window N WORDS) (sh : Shape w) (at' : U64) :
    receive.Window.holds w at' = ok (bitOf w.held.val (at'.val % N.val)) := by
  have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
  have hNv := wide N
  have hl : w.held.val.length = WORDS.val := sh.held_len
  obtain ⟨slot, hslot, hslotv⟩ := TableProofs.ok_of_spec
    (U64.rem_spec at' (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
  rw [hNv] at hslotv
  have slot_lt : slot.val < N.val := by rw [hslotv]; exact Nat.mod_lt _ hNpos
  obtain ⟨word, hw, hwv⟩ := TableProofs.ok_of_spec
    (U64.div_spec slot (y := 64#u64) (by simp))
  simp only [show (64#u64 : U64).val = 64 from rfl] at hwv
  have word_lt : word.val < WORDS.val := by have := sh.words; omega
  have wordv : (UScalar.cast .Usize word).val = word.val :=
    narrow word (by have := WORDS.hBounds; scalar_tac)
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
    (alloc.vec.Vec.index_usize_spec w.held (UScalar.cast .Usize word)
      (by rw [wordv, sh.held_len]; exact word_lt))
  obtain ⟨offset, hoff, hoffv⟩ := TableProofs.ok_of_spec
    (U64.rem_spec slot (y := 64#u64) (by simp))
  simp only [show (64#u64 : U64).val = 64 from rfl] at hoffv
  have off_lt : offset.val < 64 := by omega
  obtain ⟨bits, hb, hbv, _⟩ := TableProofs.ok_of_spec
    (U64.ShiftRight_spec x offset (by simpa using off_lt))
  unfold receive.Window.holds
  simp only [lift, bind_ok, hslot, hw, alloc.vec.Vec.index_slice_index, hx, hoff, hb]
  congr 1
  have low : (bits &&& 1#u64).val = bits.val % 2 := by
    rw [UScalar.val_and, show (1#u64 : U64).val = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have : ((bits &&& 1#u64) = 1#u64) ↔ bits.val.testBit 0 = true := by
    have eq : (bits &&& 1#u64 = 1#u64) ↔ (bits &&& 1#u64).val = 1 :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    rw [eq, low, Nat.testBit_eq_decide_div_mod_eq]
    simp
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, this]
  unfold bitOf
  rw [← hslotv, ← hwv, getD_eq _ _ _ (by rw [hl]; exact word_lt)]
  rw [hbv, Nat.testBit_shiftRight, Nat.add_zero, hoffv, hxv]
  simp only [wordv]

/-- `run_end` from `at'`: the first position at or after `at'`, below
`limit`, whose slot's bit is clear, or `limit`. -/
theorem run_end_loop_spec (w : receive.Window N WORDS) (sh : Shape w) (limit : U64) :
    ∀ at' : U64, at'.val ≤ limit.val →
      ∃ r : U64, receive.Window.run_end_loop w limit at' = ok r ∧
        at'.val ≤ r.val ∧ r.val ≤ limit.val ∧
        (∀ q, at'.val ≤ q → q < r.val → bitOf w.held.val (q % N.val) = true) ∧
        (r.val < limit.val → bitOf w.held.val (r.val % N.val) = false) := by
  intro at'
  generalize hd : limit.val - at'.val = d
  induction d using Nat.strong_induction_on generalizing at' with
  | _ d ih =>
  intro hle
  have hl : w.held.val.length = WORDS.val := sh.held_len
  unfold receive.Window.run_end_loop
  by_cases hlt : at' < limit
  · have hltv : at'.val < limit.val := hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
    have hNv := wide N
    obtain ⟨slot, hslot, hslotv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec at' (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
    rw [hNv] at hslotv
    have slot_lt : slot.val < N.val := by rw [hslotv]; exact Nat.mod_lt _ hNpos
    obtain ⟨word, hw, hwv⟩ := TableProofs.ok_of_spec
      (U64.div_spec slot (y := 64#u64) (by simp))
    simp only [show (64#u64 : U64).val = 64 from rfl] at hwv
    have word_lt : word.val < WORDS.val := by have := sh.words; omega
    have wordv : (UScalar.cast .Usize word).val = word.val :=
      narrow word (by have := WORDS.hBounds; scalar_tac)
    obtain ⟨offset, hoff, hoffv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec slot (y := 64#u64) (by simp))
    simp only [show (64#u64 : U64).val = 64 from rfl] at hoffv
    have off_lt : offset.val < 64 := by omega
    obtain ⟨room, hroom, hroomv, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := 64#u64) (y := offset) (by simp; omega))
    obtain ⟨remaining, hrem, hremv, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := limit) (y := at') (by omega))
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec room remaining)
    rw [hroomv, hremv, show (64#u64 : U64).val = 64 from rfl] at hnv
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_usize_spec w.held (UScalar.cast .Usize word)
        (by rw [wordv, sh.held_len]; exact word_lt))
    obtain ⟨bits, hb, hbv, _⟩ := TableProofs.ok_of_spec
      (U64.ShiftRight_spec x offset (by simpa using off_lt))
    obtain ⟨ones, ho, hov⟩ := TableProofs.ok_of_spec (trailing_ones_spec bits)
    obtain ⟨run, hr, hrv⟩ := TableProofs.ok_of_spec (min64_spec ones n)
    have xg : w.held.val.getD word.val 0#u64 = x := by
      rw [hxv, getD_eq _ _ _ (by rw [hl]; exact word_lt)]
      simp only [wordv]
    have posbit : ∀ i, i < 64 - offset.val →
        bitOf w.held.val ((at'.val + i) % N.val) = bits.val.testBit i := by
      intro i hi
      rw [mod_add_small N.val at'.val i (by rw [← hslotv]; have := sh.words; omega), ← hslotv]
      unfold bitOf
      rw [show (slot.val + i) / 64 = word.val by omega,
        show (slot.val + i) % 64 = offset.val + i by omega,
        xg, hbv, Nat.testBit_shiftRight]
    have set : ∀ q, at'.val ≤ q → q < at'.val + run.val →
        bitOf w.held.val (q % N.val) = true := by
      intro q h1 h2
      have := posbit (q - at'.val) (by omega)
      rw [show at'.val + (q - at'.val) = q by omega] at this
      rw [this]; exact hov.2.1 _ (by omega)
    obtain ⟨at1, ha, hav⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := at') (y := run) (by have := limit.hBounds; scalar_tac))
    by_cases hrn : run < n
    · have hrnv : run.val < n.val := hrn
      refine ⟨at1, ?_, by omega, by omega, ?_, ?_⟩
      · simp only [hslot, hw, hoff, hroom, hrem, hn, alloc.vec.Vec.index_slice_index,
          hx, hb, ho, hr, ha, hrn, ↓reduceIte, bind_ok]
      · intro q h1 h2; exact set q h1 (by omega)
      · intro _
        have eq : ones.val = run.val := by omega
        have clear := hov.2.2 (by omega)
        rw [eq] at clear
        rw [hav, posbit run.val (by omega), clear]
    · have hrnv : run.val = n.val := by have : ¬ run.val < n.val := hrn; omega
      obtain ⟨r, he, h1, h2, hs, hc⟩ := ih (limit.val - at1.val) (by omega) at1 rfl (by omega)
      refine ⟨r, ?_, by omega, h2, ?_, hc⟩
      · simp only [hslot, hw, hoff, hroom, hrem, hn, alloc.vec.Vec.index_slice_index,
          hx, hb, ho, hr, ha, hrn, ↓reduceIte, bind_ok, he]
      · intro q hq1 hq2
        by_cases hq : q < at1.val
        · exact set q hq1 (by omega)
        · exact hs q (by omega) hq2
  · have hge : limit.val ≤ at'.val := by have : ¬ at'.val < limit.val := hlt; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨at', rfl, le_rfl, hle, by intros; omega, by omega⟩

/-- `run_from` from `at'`: none when no slot in `[at', limit)` holds a bit;
otherwise the first held position `l` at or after `at'` and the end `r` of
its run. -/
theorem run_from_loop_spec (w : receive.Window N WORDS) (sh : Shape w) (limit : U64) :
    ∀ at' : U64,
      ∃ o, receive.Window.run_from_loop w limit at' = ok o ∧
        (o = none → ∀ q, at'.val ≤ q → q < limit.val → bitOf w.held.val (q % N.val) = false) ∧
        (∀ l r : U64, o = some (l, r) →
          at'.val ≤ l.val ∧ l.val < r.val ∧ r.val ≤ limit.val ∧
          (∀ q, at'.val ≤ q → q < l.val → bitOf w.held.val (q % N.val) = false) ∧
          (∀ q, l.val ≤ q → q < r.val → bitOf w.held.val (q % N.val) = true) ∧
          (r.val < limit.val → bitOf w.held.val (r.val % N.val) = false)) := by
  intro at'
  generalize hd : limit.val - at'.val = d
  induction d using Nat.strong_induction_on generalizing at' with
  | _ d ih =>
  have hl : w.held.val.length = WORDS.val := sh.held_len
  unfold receive.Window.run_from_loop
  by_cases hlt : at' < limit
  · have hltv : at'.val < limit.val := hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
    have hNv := wide N
    obtain ⟨slot, hslot, hslotv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec at' (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
    rw [hNv] at hslotv
    have slot_lt : slot.val < N.val := by rw [hslotv]; exact Nat.mod_lt _ hNpos
    obtain ⟨word, hw, hwv⟩ := TableProofs.ok_of_spec
      (U64.div_spec slot (y := 64#u64) (by simp))
    simp only [show (64#u64 : U64).val = 64 from rfl] at hwv
    have word_lt : word.val < WORDS.val := by have := sh.words; omega
    have wordv : (UScalar.cast .Usize word).val = word.val :=
      narrow word (by have := WORDS.hBounds; scalar_tac)
    obtain ⟨offset, hoff, hoffv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec slot (y := 64#u64) (by simp))
    simp only [show (64#u64 : U64).val = 64 from rfl] at hoffv
    have off_lt : offset.val < 64 := by omega
    obtain ⟨room, hroom, hroomv, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := 64#u64) (y := offset) (by simp; omega))
    obtain ⟨remaining, hrem, hremv, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := limit) (y := at') (by omega))
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec room remaining)
    rw [hroomv, hremv, show (64#u64 : U64).val = 64 from rfl] at hnv
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_usize_spec w.held (UScalar.cast .Usize word)
        (by rw [wordv, sh.held_len]; exact word_lt))
    obtain ⟨shifted, hs, hsv, _⟩ := TableProofs.ok_of_spec
      (U64.ShiftRight_spec x offset (by simpa using off_lt))
    obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec
      (mask_spec 0#u64 n (by decide) (by simp; omega))
    let bits := shifted &&& m
    have xg : w.held.val.getD word.val 0#u64 = x := by
      rw [hxv, getD_eq _ _ _ (by rw [hl]; exact word_lt)]
      simp only [wordv]
    have bitmask : ∀ i, bits.val.testBit i = (shifted.val.testBit i && decide (i < n.val)) := by
      intro i; dsimp [bits]; rw [UScalar.val_and, Nat.testBit_and, hmv]; simp
    have posbit : ∀ i, i < n.val →
        bitOf w.held.val ((at'.val + i) % N.val) = bits.val.testBit i := by
      intro i hi
      rw [bitmask, show decide (i < n.val) = true by simp [hi], Bool.and_true,
        mod_add_small N.val at'.val i (by rw [← hslotv]; have := sh.words; omega), ← hslotv]
      unfold bitOf
      rw [show (slot.val + i) / 64 = word.val by omega,
        show (slot.val + i) % 64 = offset.val + i by omega,
        xg, hsv, Nat.testBit_shiftRight]
    by_cases hbits : bits ≠ 0#u64
    · have nz : bits.val ≠ 0 := by
        intro h; exact hbits (UScalar.eq_of_val_eq h)
      obtain ⟨k, hk, hkv⟩ := TableProofs.ok_of_spec (trailing_zeros_spec bits)
      have k64 : k.val < 64 := by
        by_contra h
        have keq : k.val = 64 := by omega
        have b64 : bits.val < 2 ^ 64 := by scalar_tac
        rw [keq, Nat.mod_eq_of_lt b64] at hkv
        exact nz hkv.2.1
      have kbit : bits.val.testBit k.val = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp [hkv.2.2 k64]
      have kn : k.val < n.val := by
        rw [bitmask, Bool.and_eq_true, decide_eq_true_eq] at kbit
        exact kbit.2
      have before : ∀ i, i < k.val → bits.val.testBit i = false := by
        intro i hi
        have h := Nat.testBit_mod_two_pow bits.val k.val i
        rw [hkv.2.1, Nat.zero_testBit] at h
        simpa [hi] using h.symm
      obtain ⟨left, hleft, hleftv⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := at') (y := k) (by have := limit.hBounds; scalar_tac))
      obtain ⟨right, hend, he1, he2, held, clear⟩ := run_end_loop_spec w sh limit left (by omega)
      have leftbit : bitOf w.held.val (left.val % N.val) = true := by
        rw [hleftv, posbit _ kn]; exact kbit
      have strict : left.val < right.val := by
        by_contra h
        have eq : right.val = left.val := by omega
        have hc := clear (by omega)
        rw [eq, leftbit] at hc
        contradiction
      refine ⟨some (left, right), ?_, by simp, ?_⟩
      · simp only [hslot, hw, hoff, hroom, hrem, hn, alloc.vec.Vec.index_slice_index,
          hx, hs, hm, bind_ok, show shifted &&& m = bits from rfl,
          show (bits != 0#u64) = true by simp [hbits], ↓reduceIte,
          hk, hleft, receive.Window.run_end, hend]
      · intro l r eq
        cases eq
        refine ⟨by omega, strict, he2, ?_, held, clear⟩
        intro q h1 h2
        have pb := posbit (q - at'.val) (by omega)
        rw [show at'.val + (q - at'.val) = q by omega] at pb
        rw [pb]; exact before _ (by omega)
    · have zero : bits = 0#u64 := Classical.not_not.mp hbits
      have empty : ∀ q, at'.val ≤ q → q < at'.val + n.val →
          bitOf w.held.val (q % N.val) = false := by
        intro q h1 h2
        have pb := posbit (q - at'.val) (by omega)
        rw [show at'.val + (q - at'.val) = q by omega, zero] at pb
        simpa using pb
      obtain ⟨at1, ha, hav⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := at') (y := n) (by have := limit.hBounds; scalar_tac))
      obtain ⟨o, he, none, some⟩ := ih (limit.val - at1.val) (by omega) at1 rfl
      refine ⟨o, ?_, ?_, ?_⟩
      · simp only [hslot, hw, hoff, hroom, hrem, hn, alloc.vec.Vec.index_slice_index,
          hx, hs, hm, bind_ok, show shifted &&& m = bits from rfl, zero,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ha, he]
      · intro ho q h1 h2
        by_cases hq : q < at1.val
        · exact empty q h1 (by omega)
        · exact none ho q (by omega) h2
      · intro l r ho
        obtain ⟨h1, h2, h3, pre, held, clear⟩ := some l r ho
        refine ⟨by omega, h2, h3, ?_, held, clear⟩
        intro q hq1 hq2
        by_cases hq : q < at1.val
        · exact empty q hq1 (by omega)
        · exact pre q (by omega) hq2
  · have hge : limit.val ≤ at'.val := by have : ¬ at'.val < limit.val := hlt; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨none, rfl, by intros; omega, by intros; contradiction⟩

private theorem highest_set_bit (x : U64) (hx : x ≠ 0#u64) :
    ∃ k : Nat, k < 64 ∧ (core.num.U64.leading_zeros x).val = 63 - k ∧
      x.val.testBit k = true ∧ (∀ i, k < i → x.val.testBit i = false) := by
  have nz : x.val ≠ 0 := fun h => hx (UScalar.eq_of_val_eq h)
  have x64 : x.val < 2 ^ 64 := by scalar_tac
  let k := Nat.log 2 x.val
  have k64 : k < 64 := Nat.log_lt_of_lt_pow nz x64
  have bit : x.val.testBit k = true := by
    simpa only [Nat.log2_eq_log_two] using Nat.testBit_log2 nz
  refine ⟨k, k64, ?_, bit, ?_⟩
  · have lz : (core.num.U64.leading_zeros x).val = BitVec.leadingZeros x.bv % 2 ^ 32 := by
      unfold core.num.U64.leading_zeros
      simp only [UScalar.val]
      rfl
    have ne : x.bv ≠ 0 := by intro h; apply nz; exact congrArg BitVec.toNat h
    rw [lz]
    unfold BitVec.leadingZeros
    simp only [ne, ↓reduceIte]
    change (64 - k - 1) % 2 ^ 32 = 63 - k
    omega
  · intro i hi
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.val)
      (Nat.pow_le_pow_right (by decide) (by change k + 1 ≤ i; omega))

/-- `run_start` down from `left`: the least `l`, at least `floor`, with
every slot in `[l, left)` held; the slot before `l` is clear unless `l` is
`floor`. -/
theorem run_start_loop_spec (w : receive.Window N WORDS) (sh : Shape w) (floor : U64) :
    ∀ left : U64, floor.val ≤ left.val →
      ∃ l : U64, receive.Window.run_start_loop w floor left = ok l ∧
        floor.val ≤ l.val ∧ l.val ≤ left.val ∧
        (∀ q, l.val ≤ q → q < left.val → bitOf w.held.val (q % N.val) = true) ∧
        (floor.val < l.val → bitOf w.held.val ((l.val - 1) % N.val) = false) := by
  intro left
  generalize hd : left.val - floor.val = d
  induction d using Nat.strong_induction_on generalizing left with
  | _ d ih =>
  intro hle
  have hl : w.held.val.length = WORDS.val := sh.held_len
  unfold receive.Window.run_start_loop
  by_cases hlt : left > floor
  · have hltv : floor.val < left.val := hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    obtain ⟨last, hlast, hlastv, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := left) (y := 1#u64) (by simp; omega))
    simp only [show (1#u64 : U64).val = 1 from rfl] at hlastv
    have hNpos : 0 < N.val := by have := sh.words; have := sh.some_words; omega
    have hNv := wide N
    obtain ⟨slot, hslot, hslotv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec last (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
    rw [hNv] at hslotv
    have slot_lt : slot.val < N.val := by rw [hslotv]; exact Nat.mod_lt _ hNpos
    have slot_le : slot.val ≤ last.val := by rw [hslotv]; exact Nat.mod_le _ _
    obtain ⟨word, hw, hwv⟩ := TableProofs.ok_of_spec
      (U64.div_spec slot (y := 64#u64) (by simp))
    simp only [show (64#u64 : U64).val = 64 from rfl] at hwv
    have word_lt : word.val < WORDS.val := by have := sh.words; omega
    have wordv : (UScalar.cast .Usize word).val = word.val :=
      narrow word (by have := WORDS.hBounds; scalar_tac)
    obtain ⟨offset, hoff, hoffv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec slot (y := 64#u64) (by simp))
    simp only [show (64#u64 : U64).val = 64 from rfl] at hoffv
    have off_lt : offset.val < 64 := by omega
    have off_le : offset.val ≤ last.val := by omega
    obtain ⟨room, hroom, hroomv⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := offset) (y := 1#u64) (by scalar_tac))
    simp only [show (1#u64 : U64).val = 1 from rfl] at hroomv
    obtain ⟨remaining, hrem, hremv, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := left) (y := floor) (by omega))
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec room remaining)
    rw [hroomv, hremv] at hnv
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_usize_spec w.held (UScalar.cast .Usize word)
        (by rw [wordv, sh.held_len]; exact word_lt))
    obtain ⟨low, hlow, hlowv, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := room) (y := n) (by omega))
    obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec
      (mask_spec low n (by omega) (by omega))
    let clear := ~~~x &&& m
    have cb : ∀ i, clear.val.testBit i =
        (!x.val.testBit i && decide (low.val ≤ i ∧ i < low.val + n.val)) := by
      intro i
      dsimp [clear]
      rw [UScalar.val_and, Nat.testBit_and, not_val,
        Nat.testBit_two_pow_sub_succ (by scalar_tac), hmv]
      by_cases hi : low.val ≤ i ∧ i < low.val + n.val
      · simp [hi, show i < 64 by omega]
      · simp [hi]
    have xg : w.held.val.getD word.val 0#u64 = x := by
      rw [hxv, getD_eq _ _ _ (by rw [hl]; exact word_lt)]
      simp only [wordv]
    have posbit : ∀ q, last.val - offset.val ≤ q → q ≤ last.val →
        bitOf w.held.val (q % N.val) = x.val.testBit (q - (last.val - offset.val)) := by
      intro q h1 h2
      have qm : q % N.val = slot.val - (last.val - q) := by
        rw [hslotv, Nat.mod_sub_of_le (show last.val - q ≤ last.val % N.val by rw [← hslotv]; omega)]
        congr 1
        omega
      rw [qm]
      unfold bitOf
      rw [show (slot.val - (last.val - q)) / 64 = word.val by omega,
        show (slot.val - (last.val - q)) % 64 = q - (last.val - offset.val) by omega, xg]
    by_cases hc : clear ≠ 0#u64
    · obtain ⟨k, k64, lz, kb, above⟩ := highest_set_bit clear hc
      have kin : low.val ≤ k ∧ k < low.val + n.val := by
        rw [cb, Bool.and_eq_true, decide_eq_true_eq] at kb
        exact kb.2
      have clearbit : x.val.testBit k = false := by
        rw [cb, Bool.and_eq_true] at kb
        simpa using kb.1
      have castv : (UScalar.cast .U64 (core.num.U64.leading_zeros clear)).val =
          (core.num.U64.leading_zeros clear).val := by
        apply UScalar.cast_val_mod_pow_greater_numBits_eq
        decide
      obtain ⟨high, hhigh, hhighv, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := 63#u64)
          (y := UScalar.cast .U64 (core.num.U64.leading_zeros clear)) (by rw [castv, lz]; exact Nat.sub_le _ _))
      have highv : high.val = k := by rw [hhighv, castv, lz]; simp; omega
      obtain ⟨delta, hdelta, hdeltav, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := offset) (y := high) (by rw [highv]; omega))
      obtain ⟨l, he, hev, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := left) (y := delta) (by rw [hdeltav]; omega))
      have lv : l.val = last.val - offset.val + k + 1 := by rw [hev, hdeltav, highv]; omega
      refine ⟨l, ?_, by omega, by omega, ?_, ?_⟩
      · simp only [hlast, hslot, hw, hoff, hroom, hrem, hn, alloc.vec.Vec.index_slice_index,
          hx, hlow, hm, bind_ok, show ~~~x &&& m = clear from rfl,
          show (clear != 0#u64) = true by simp [hc], ↓reduceIte,
          hhigh, hdelta, he]
      · intro q h1 h2
        rw [posbit q (by omega) (by omega)]
        have ac := above (q - (last.val - offset.val)) (by omega)
        rw [cb] at ac
        have inside : low.val ≤ q - (last.val - offset.val) ∧
            q - (last.val - offset.val) < low.val + n.val := by omega
        simpa [inside] using ac
      · intro _
        rw [posbit (l.val - 1) (by omega) (by omega), show l.val - 1 - (last.val - offset.val) = k by omega]
        exact clearbit
    · have zero : clear = 0#u64 := Classical.not_not.mp hc
      have held : ∀ q, left.val - n.val ≤ q → q < left.val →
          bitOf w.held.val (q % N.val) = true := by
        intro q h1 h2
        rw [posbit q (by omega) (by omega)]
        have h := cb (q - (last.val - offset.val))
        rw [zero] at h
        have inside : low.val ≤ q - (last.val - offset.val) ∧
            q - (last.val - offset.val) < low.val + n.val := by omega
        simpa [inside] using h.symm
      obtain ⟨left1, hleft1, hleft1v, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := left) (y := n) (by omega))
      obtain ⟨l, he, h1, h2, hs, stop⟩ := ih (left1.val - floor.val) (by omega) left1 rfl (by omega)
      refine ⟨l, ?_, h1, by omega, ?_, stop⟩
      · simp only [hlast, hslot, hw, hoff, hroom, hrem, hn, alloc.vec.Vec.index_slice_index,
          hx, hlow, hm, bind_ok, show ~~~x &&& m = clear from rfl, zero,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hleft1, he]
      · intro q hq1 hq2
        by_cases hq : q < left1.val
        · exact hs q hq1 hq
        · exact held q (by omega) hq2
  · have hge : left.val ≤ floor.val := by have : ¬ floor.val < left.val := hlt; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨left, rfl, hle, le_rfl, by intros; omega, by omega⟩

/-- `run_at`: none unless `at'` is in `[floor, limit)` and held; otherwise
the maximal run of held slots containing it, cut at `floor` and `limit`. -/
theorem run_at_spec (w : receive.Window N WORDS) (sh : Shape w) (at' floor limit : U64) :
    ∃ o, receive.Window.run_at w at' floor limit = ok o ∧
      (o = none ↔ ¬ (floor.val ≤ at'.val ∧ at'.val < limit.val ∧
        bitOf w.held.val (at'.val % N.val) = true)) ∧
      ∀ l r : U64, o = some (l, r) →
        floor.val ≤ l.val ∧ l.val ≤ at'.val ∧ at'.val < r.val ∧ r.val ≤ limit.val ∧
        (∀ q, l.val ≤ q → q < r.val → bitOf w.held.val (q % N.val) = true) ∧
        (floor.val < l.val → bitOf w.held.val ((l.val - 1) % N.val) = false) ∧
        (r.val < limit.val → bitOf w.held.val (r.val % N.val) = false) := by
  unfold receive.Window.run_at
  by_cases outside : (at' < floor) || (at' >= limit)
  · have bounds : ¬ (floor.val ≤ at'.val ∧ at'.val < limit.val) := by
      have h := outside
      simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv,
        UScalar.le_equiv] at h
      omega
    refine ⟨none, by rw [ite_eq_left outside], ?_, by intros; contradiction⟩
    simp only [true_iff]
    tauto
  · have bounds : floor.val ≤ at'.val ∧ at'.val < limit.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv,
        UScalar.le_equiv, not_or] at outside
      constructor <;> omega
    rw [ite_eq_right outside, window_holds_spec w sh at', bind_ok]
    by_cases held : bitOf w.held.val (at'.val % N.val) = true
    · rw [ite_eq_left held]
      obtain ⟨l, hl, hfloor, hlat, hleft, hbefore⟩ := run_start_loop_spec w sh floor at' bounds.1
      obtain ⟨r, hr, hatr, hlimit, hright, hafter⟩ := run_end_loop_spec w sh limit at' (by omega)
      have strict : at'.val < r.val := by
        by_contra h
        have eq : r.val = at'.val := by omega
        have hc := hafter (by omega)
        rw [eq, held] at hc
        contradiction
      refine ⟨some (l, r), ?_, by simp [bounds, held], ?_⟩
      · simp only [receive.Window.run_start, receive.Window.run_end, hl, hr, bind_ok]
      · intro l' r' eq
        cases eq
        refine ⟨hfloor, hlat, strict, hlimit, ?_, hbefore, hafter⟩
        intro q hq1 hq2
        by_cases hq : q < at'.val
        · exact hleft q hq1 hq
        · exact hright q (by omega) hq2
    · rw [ite_eq_right held]
      refine ⟨none, rfl, ?_, by intros; contradiction⟩
      simp [held]

#print axioms window_holds_spec
#print axioms run_end_loop_spec
#print axioms run_from_loop_spec
#print axioms run_start_loop_spec
#print axioms run_at_spec

end TcpEngineRefines
