import TcpEngineRefines.WindowOps

/-! # `drop_from`: the held octets at and after a FIN

`drop_from` (the bitmap side of `drop_from_refines`, View/Window.lean) returns
normally on every window with its shape, clears the held bits from the
given position to the end of the window, and keeps `Shape` and
`RunsExact`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- `w` is `w0` with the held bits at positions `[low, at)` cleared. -/
structure Cleared {N WORDS : Usize} (w0 w : receive.Window N WORDS) (low at' : Nat) : Prop where
  bytes : w.bytes = w0.bytes
  start : w.start = w0.start
  runs : w.runs = w0.runs
  ready : w.ready = w0.ready
  len : w.held.val.length = w0.held.val.length
  count : w.held_count.val = heldBits w
  bits : ∀ q, w0.start.val ≤ q → q < w0.start.val + N.val →
    bitOf w.held.val (q % N.val) = (decide (q < low ∨ at' ≤ q) && bitOf w0.held.val (q % N.val))

theorem clear_from_loop_spec {N WORDS : Usize} (w0 : receive.Window N WORDS) (sh : Shape w0)
    (low «end» : U64) (h1 : w0.start.val ≤ low.val) (_h2 : low.val ≤ «end».val)
    (h3 : «end».val ≤ w0.start.val + N.val) :
    ∀ (d : Nat) (w : receive.Window N WORDS) (at' : U64), «end».val - at'.val = d →
      low.val ≤ at'.val → at'.val ≤ «end».val → Cleared w0 w low.val at'.val →
      ∃ w', receive.Window.clear_from_loop w «end» at' = ok w' ∧ Cleared w0 w' low.val «end».val := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro w at' hd hla hae cl
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  have hl : w.held.val.length = WORDS.val := by rw [cl.len]; exact sh.held_len
  have hl' : w.held.length = WORDS.val := hl
  have room := sh.room
  unfold receive.Window.clear_from_loop
  by_cases hlt : at' < «end»
  · have hltv : at'.val < «end».val := hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok]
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
      (U64.sub_spec (x := «end») (y := at') (by omega))
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec i2 i3)
    rw [hi2v, hi3v, show (64#u64 : U64).val = 64 from rfl] at hnv
    obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (mask_spec offset n off_lt (by omega))
    have hidx : (UScalar.cast .Usize i1).val < w.held.length := by rw [wordv, hl']; exact word_lt
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_usize_spec w.held (UScalar.cast .Usize i1) hidx)
    obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec (ones_spec (x &&& m))
    have xg : w.held.val.getD i1.val 0#u64 = x := by
      rw [hxv, getD_eq _ _ _ (by rw [hl]; exact word_lt)]
      simp only [wordv]
    have posbit : ∀ i, i < 64 - offset.val →
        bitOf w.held.val ((at'.val + i) % N.val) = x.val.testBit (offset.val + i) := by
      intro i hi
      rw [mod_add_small N.val at'.val i (by rw [← hslotv]; omega), ← hslotv]
      unfold bitOf
      rw [show (slot.val + i) / 64 = i1.val by omega, show (slot.val + i) % 64 = offset.val + i by omega,
        xg]
    -- The bits counted are the held positions of `[at', at' + n)`.
    have hcount : c.val = bitsIn N.val w.held.val at'.val (at'.val + n.val) := by
      rw [hcv, popcount_window (x &&& m).val offset.val n.val (fun i => x.val.testBit i) (by omega)
        (fun i => by rw [UScalar.val_and, Nat.testBit_and, hmv, Bool.and_comm])]
      unfold bitsIn
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [posbit k (by omega)]
    have s0 := w0.start.val
    have win : ∀ q, w0.start.val ≤ q → q < w0.start.val + N.val →
        heldBits w = bitsIn N.val w.held.val w0.start.val (w0.start.val + N.val) := fun _ _ _ =>
      heldBits_rotate w w0.start.val
    have c_le : c.val ≤ w.held_count.val := by
      rw [cl.count, hcount, heldBits_rotate w w0.start.val,
        bitsIn_split N.val w.held.val w0.start.val at'.val _ (by omega) (by omega),
        bitsIn_split N.val w.held.val at'.val (at'.val + n.val) (w0.start.val + N.val) (by omega) (by omega)]
      omega
    obtain ⟨i7, hi7, hi7v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := w.held_count) (y := c) c_le)
    obtain ⟨at1, hat1, hat1v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := at') (y := n) (by omega))
    obtain ⟨⟨xm, back⟩, hxm, hxm1, hback⟩ : ∃ p,
        alloc.vec.Vec.index_mut_usize w.held (UScalar.cast .Usize i1) = ok p ∧
          p.1 = x ∧ p.2 = w.held.set (UScalar.cast .Usize i1) := by
      obtain ⟨p, hp, e1, e2⟩ := TableProofs.ok_of_spec
        (alloc.vec.Vec.index_mut_usize_spec w.held (UScalar.cast .Usize i1) hidx)
      exact ⟨p, hp, by rw [e1, ← hxv], e2⟩
    simp only at hxm1 hback
    subst hxm1 hback
    let w' : receive.Window N WORDS :=
      { w with held := w.held.set (UScalar.cast .Usize i1) (xm &&& ~~~m), held_count := i7 }
    -- The bits after this word.
    have newbits : ∀ q, w0.start.val ≤ q → q < w0.start.val + N.val →
        bitOf w'.held.val (q % N.val) =
          (decide (¬ (at'.val ≤ q ∧ q < at'.val + n.val)) && bitOf w.held.val (q % N.val)) := by
      intro q q1 q2
      show bitOf (w.held.set _ _).val (q % N.val) = _
      rw [alloc.vec.Vec.set_val_eq, bitOf_set _ _ _ _ (by rw [wordv, hl]; exact word_lt), wordv]
      by_cases hq : at'.val ≤ q ∧ q < at'.val + n.val
      · have qm : q % N.val = slot.val + (q - at'.val) := by
          rw [show q = at'.val + (q - at'.val) by omega, mod_add_small N.val at'.val _
            (by rw [← hslotv]; omega), ← hslotv]
          congr 1; omega
        rw [qm, show (slot.val + (q - at'.val)) / 64 = i1.val by omega]
        simp only [↓reduceIte]
        rw [clear_bits xm m offset.val n.val hmv _ (by omega)]
        have : decide (offset.val ≤ (slot.val + (q - at'.val)) % 64 ∧
            (slot.val + (q - at'.val)) % 64 < offset.val + n.val) = true := by
          simp only [decide_eq_true_eq]; omega
        rw [this]
        simp [hq]
      · simp only [hq, not_false_eq_true, decide_true, Bool.true_and]
        split
        · rename_i hw
          rw [clear_bits xm m offset.val n.val hmv _ (Nat.mod_lt _ (by norm_num))]
          have notin : ¬ (offset.val ≤ q % N.val % 64 ∧ q % N.val % 64 < offset.val + n.val) := by
            intro hin
            have e : q % N.val = (at'.val + (q % N.val % 64 - offset.val)) % N.val := by
              rw [mod_add_small N.val at'.val _ (by rw [← hslotv]; omega), ← hslotv]
              omega
            have := eq_of_mod_eq N.val w0.start.val q (at'.val + (q % N.val % 64 - offset.val))
              q1 q2 (by omega) (by omega) e
            omega
          simp only [notin, decide_false, Bool.not_false, Bool.and_true]
          unfold bitOf
          rw [hw, xg]
        · rfl
    have cl' : Cleared w0 w' low.val at1.val := by
      refine ⟨cl.bytes, cl.start, cl.runs, cl.ready, by simp [w', cl.len], ?_, ?_⟩
      · show i7.val = _
        rw [hi7v, cl.count, hcount, heldBits_rotate w w0.start.val, heldBits_rotate w' w0.start.val,
          bitsIn_split N.val w.held.val w0.start.val at'.val _ (by omega) (by omega),
          bitsIn_split N.val w.held.val at'.val (at'.val + n.val) _ (by omega) (by omega),
          bitsIn_split N.val w'.held.val w0.start.val at'.val _ (by omega) (by omega),
          bitsIn_split N.val w'.held.val at'.val (at'.val + n.val) _ (by omega) (by omega),
          bitsIn_none N.val w'.held.val at'.val (at'.val + n.val) (fun q q1 q2 => by
            rw [newbits q (by omega) (by omega)]; simp; omega),
          bitsIn_congr N.val w'.held.val w.held.val w0.start.val at'.val (fun q q1 q2 => by
            rw [newbits q q1 (by omega)]; simp; omega),
          bitsIn_congr N.val w'.held.val w.held.val (at'.val + n.val) (w0.start.val + N.val)
            (fun q q1 q2 => by rw [newbits q (by omega) q2]; simp; omega)]
        omega
      · intro q q1 q2
        rw [newbits q q1 q2, cl.bits q q1 q2, hat1v]
        by_cases hq : at'.val ≤ q ∧ q < at'.val + n.val
        · simp [hq]; omega
        · simp only [hq, not_false_eq_true, decide_true, Bool.true_and]
          congr 1
          simp only [decide_eq_decide]
          omega
    obtain ⟨w'', hr, hcl⟩ := ih («end».val - at1.val) (by omega) w' at1 rfl (by omega) (by omega) cl'
    refine ⟨w'', ?_, hcl⟩
    simp only [hslot, hi1, hoff, hi2, hi3, hn, hm, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index, hx, hc, hi7, hxm, hat1, bind_ok]
    exact hr
  · have : at'.val = «end».val := by have : ¬ at'.val < «end».val := hlt; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨w, rfl, by rw [← this]; exact cl⟩

/-- `drop_from`: the held positions at and after `from` (and after the
next position) are dropped; the window keeps its shape and its count of
runs. -/
theorem drop_from_spec {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) («from» : U64) (hf : «from».val ≤ w.start.val + N.val) :
    ∃ w', receive.Window.drop_from w «from» = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      w'.start = w.start ∧ w'.ready = w.ready ∧ w'.bytes = w.bytes ∧
      ∀ q, w.start.val ≤ q → q < w.start.val + N.val →
        bitOf w'.held.val (q % N.val) =
          (decide (q < max «from».val (w.start.val + w.ready.val)) && bitOf w.held.val (q % N.val)) := by
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  have room := sh.room
  have rl := sh.ready_le
  unfold receive.Window.drop_from
  by_cases h0 : w.held_count = 0#u64
  · simp only [h0, ↓reduceIte]
    have h0v : w.held_count.val = 0 := by rw [h0]; rfl
    refine ⟨w, rfl, sh, re, rfl, rfl, rfl, fun q _ _ => ?_⟩
    rw [clear_of_count w sh h0v _ (Nat.mod_lt _ hNpos)]
    simp
  · simp only [h0, ↓reduceIte]
    obtain ⟨nx, hnx, hnxv⟩ := next_spec w sh
    simp only [hnx, bind_ok, lift]
    obtain ⟨low, hlow, hlowv⟩ : ∃ low : U64, (if «from» < nx then ok nx else ok «from») = ok low ∧
        low.val = max «from».val (w.start.val + w.ready.val) := by
      by_cases hc : «from» < nx
      · have : «from».val < nx.val := hc
        exact ⟨nx, by simp [hc], by omega⟩
      · have : ¬ «from».val < nx.val := hc
        exact ⟨«from», by simp [hc], by omega⟩
    rw [hlow]
    simp only [bind_ok]
    have hNv : (UScalar.cast .U64 N).val = N.val := wide N
    obtain ⟨en, hen, henv⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := w.start) (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
    rw [hNv] at henv
    obtain ⟨to', hto, htov⟩ : ∃ to' : U64, receive.Window.affected N WORDS low en = ok to' ∧
        to'.val = min (en.val + 1) (low.val + N.val) := by
      unfold receive.Window.affected
      obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec (U64.add_spec (x := en) (y := 1#u64) (by simp; omega))
      obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := low) (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
      obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (min64_spec a b)
      refine ⟨r, by simp only [ha, lift, hb, bind_ok, hr], ?_⟩
      rw [hrv, hav, hbv, hNv]; rfl
    have hl : w.held.val.length = WORDS.val := sh.held_len
    obtain ⟨before, hbe, hbev⟩ := starts_loop_spec w hN hW hl to' (to'.val - low.val) 0#u64 low rfl
      (by omega) (by simp; have := usize_le N; omega)
    obtain ⟨w1, hw1, cl⟩ := clear_from_loop_spec w sh low en (by omega) (by omega) (by omega)
      (en.val - low.val) w low rfl le_rfl (by omega)
      ⟨rfl, rfl, rfl, rfl, rfl, sh.count, fun q _ _ => by simp; omega⟩
    have hl1 : w1.held.val.length = WORDS.val := by rw [cl.len]; exact hl
    obtain ⟨after, haf, hafv⟩ := starts_loop_spec w1 hN hW hl1 to' (to'.val - low.val) 0#u64 low rfl
      (by omega) (by simp; have := usize_le N; omega)
    simp only [hen, hto, receive.Window.starts, hbe, receive.Window.clear_from, hw1, haf, bind_ok]
    -- Only the positions of `[low, en)` changed.
    have frame : ∀ q, en.val ≤ q → q < low.val + N.val →
        bitOf w1.held.val (q % N.val) = bitOf w.held.val (q % N.val) := by
      intro q q1 q2
      have e : q % N.val = (q - N.val) % N.val := by
        rw [show q = (q - N.val) + N.val by omega, Nat.add_mod_right]; congr 1; omega
      rw [e, cl.bits (q - N.val) (by omega) (by omega)]
      have below : q - N.val < low.val := by omega
      simp [below]
    have loc := runs_local N.val hNpos w.held.val w1.held.val low.val en.val (by omega) frame
    rw [← htov] at loc
    have z0 : (0#u64 : U64).val = 0 := rfl
    rw [z0, Nat.zero_add] at hbev hafv
    have hbound : before.val ≤ w1.runs.val := by
      rw [cl.runs, re, heldRuns_from w hNpos low.val, hbev,
        startsIn_split N.val w.held.val low.val to'.val (low.val + N.val) (by omega) (by omega)]
      omega
    obtain ⟨i2, hi2, hi2v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := w1.runs) (y := before) hbound)
    obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := i2) (y := after) (by
        rw [hi2v, hafv]
        have := startsIn_le N.val w1.held.val low.val to'.val
        have rn : w1.runs.val ≤ N.val := by
          rw [cl.runs, re]; unfold heldRuns; have := startsIn_le N.val w.held.val 0 N.val; omega
        have := usize_le N
        omega))
    simp only [hi2, hi3, bind_ok]
    refine ⟨{ w1 with runs := i3 }, rfl, ?_, ?_, cl.start, cl.ready, cl.bytes, ?_⟩
    · refine ⟨hN, hW, by show w1.bytes.val.length = _; rw [cl.bytes]; exact sh.bytes_len, hl1,
        cl.count, by rw [cl.ready]; exact rl, fun q q1 q2 => ?_, by rw [cl.start]; exact room⟩
      show bitOf w1.held.val (q % N.val) = false
      rw [cl.start, cl.ready] at *
      rw [cl.bits q q1 (by omega), sh.ready_clear q q1 q2]
      simp
    · unfold RunsExact
      show i3.val = heldRuns w1
      have re' : w.runs.val = heldRuns w := re
      unfold heldRuns at re' ⊢
      have hb2 : before.val ≤ w.runs.val := by rw [← cl.runs]; exact hbound
      rw [hi3v, hi2v, cl.runs, hafv]
      rw [hbev] at hb2
      omega
    · intro q q1 q2
      show bitOf w1.held.val (q % N.val) = _
      rw [cl.bits q q1 q2, hlowv]
      congr 1
      simp only [decide_eq_decide]
      omega

#print axioms drop_from_spec

end TcpEngineRefines
