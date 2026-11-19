import TcpEngineRefines.View.Window
import TcpEngineRefines.Receive.Accept

/-! # The receive window's delivery side against the spec's lists

`deliver` (RFC 9293 sections 3.8.6.2.2 and 3.10.3, `TcpSpec.deliver`) reads
the first ready octets and then moves the window past them. These are the
two window operations it uses, stated on the abstraction of
`View/Window.lean` (`readyList`, `nextPos`, `heldList`):

- `readable_spec`: the two slices `readable count` returns are, together,
  the first `count` ready octets (`ready.take count`);
- `skip_refines`: `skip count` drops the first `count` ready octets
  (`ready.drop count`), and keeps the next position and the held list. It
  keeps `Shape` and `RunsExact`. Moving the window's start moves its end by
  the same amount; the slots this adds to the held range are the delivered
  ones, which hold no bit (`Shape.ready_clear`), so the held list does not
  change. The new start must leave room for two windows below `2^64`,
  which the receive-position bound gives (`Positions.rcvHigh` with `RECV <
  2^32`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-! ## `heldFrom` over joined and clear ranges -/

theorem heldFrom_append (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ k m base, heldFrom n l bytes base (k + m) =
      heldFrom n l bytes base k ++ heldFrom n l bytes (base + k) m := by
  intro k
  induction k with
  | zero => intro m base; simp [heldFrom]
  | succ k ih =>
    intro m base
    rw [show k + 1 + m = (k + m) + 1 by omega, heldFrom.eq_2, heldFrom.eq_2, ih m (base + 1),
      show base + 1 + k = base + (k + 1) by omega]
    split <;> simp

theorem heldFrom_blank (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ m base, (∀ i, i < m → bitOf l ((base + i) % n) = false) → heldFrom n l bytes base m = [] := by
  intro m
  induction m with
  | zero => intro base _; rfl
  | succ m ih =>
    intro base h
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [heldFrom.eq_2, h0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (base + 1) (fun i hi => by
      have := h (i + 1) (by omega); rwa [show base + (i + 1) = base + 1 + i by omega] at this)

/-! ## `skip` -/

/-- RFC 9293 section 3.10.3 (`TcpSpec.deliver`'s `ready.drop count`): `skip`
drops the first `count` ready octets and keeps the next position and the
held list. -/
theorem skip_refines {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) (count : U64) (room : w.start.val + w.ready.val + 2 * N.val < U64.max) :
    ∃ w', receive.Window.skip w count = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      readyList w' = (readyList w).drop count.val ∧ nextPos w' = nextPos w ∧
      heldList w' = heldList w := by
  have hN := sh.words
  have hW := sh.some_words
  have hle := sh.ready_le
  obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec count w.ready)
  have hnle : n.val ≤ w.ready.val := by rw [hnv]; omega
  obtain ⟨st, hst, hstv⟩ := add_ok w.start n (by scalar_tac)
  obtain ⟨rd, hrd, hrdv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := w.ready) (y := n) hnle)
  refine ⟨{ w with start := st, ready := rd }, ?_, ?_, re, ?_, ?_, ?_⟩
  · unfold receive.Window.skip
    rw [hn, bind_ok, hst, bind_ok, hrd, bind_ok]
  · exact
      { words := sh.words
        some_words := sh.some_words
        bytes_len := sh.bytes_len
        held_len := sh.held_len
        count := sh.count
        ready_le := by show rd.val ≤ N.val; omega
        ready_clear := fun p h1 h2 => sh.ready_clear p (by simp only at h1; omega)
          (by simp only at h2; omega)
        room := by show st.val + 2 * N.val < U64.max; omega }
  · have hlen : (readyList w).length = w.ready.val := by simp [readyList]
    have hdrop : (readyList w).drop count.val = (readyList w).drop n.val := by
      by_cases hc : count.val ≤ w.ready.val
      · congr 1; omega
      · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rw [hdrop]
    apply List.ext_getElem
    · simp [readyList]; omega
    · intro i h1 h2
      simp only [readyList, List.getElem_map, List.getElem_range, List.getElem_drop]
      congr 3
      omega
  · unfold nextPos
    show ((st.val + rd.val : Nat) : Int) - 2 ^ 32 = _
    congr 2
    omega
  · unfold heldList
    show heldFrom N.val w.held.val w.bytes.val (st.val + rd.val) (N.val - rd.val) = _
    rw [show st.val + rd.val = w.start.val + w.ready.val by omega,
      show N.val - rd.val = (N.val - w.ready.val) + n.val by omega,
      heldFrom_append, heldFrom_blank N.val w.held.val w.bytes.val n.val, List.append_nil]
    intro i hi
    have := sh.ready_clear (w.start.val + i) (by omega) (by omega)
    rw [show w.start.val + w.ready.val + (N.val - w.ready.val) + i = w.start.val + i + N.val * 1 by
      omega, Nat.add_mul_mod_self_left]
    exact this

#print axioms skip_refines
/-! ## `readable` -/

/-- A range of a list, as positions read one by one. -/
theorem slice_eq_map (l : List U8) (a b : Nat) (hab : a ≤ b) (h : b ≤ l.length) :
    l.slice a b = (List.range (b - a)).map (fun k => l.getD (a + k) 0#u8) := by
  apply List.ext_getElem
  · simp [List.slice]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [← getD_eq _ _ 0#u8 h1, slice_getD l a b i h (by omega)]
    simp

/-- Reading `m` slots of a ring from `start`: the part up to the ring's end,
then the part from its start, is the slots of `start, start + 1, ...`. -/
theorem ring_read (bytes : List U8) (N start m : Nat) (hb : bytes.length = N) (hm : m ≤ N)
    (hN : 0 < N) :
    bytes.slice (start % N) (start % N + min m (N - start % N)) ++
        bytes.slice 0 (m - min m (N - start % N)) =
      (List.range m).map (fun i => bytes.getD ((start + i) % N) 0#u8) := by
  have hr : start % N < N := Nat.mod_lt _ hN
  generalize hk : min m (N - start % N) = k
  have e1 : bytes.slice (start % N) (start % N + k) =
      (List.range k).map (fun j => bytes.getD (start % N + j) 0#u8) := by
    rw [slice_eq_map _ _ _ (by omega) (by omega), show start % N + k - start % N = k by omega]
  have e2 : bytes.slice 0 (m - k) = (List.range (m - k)).map (fun j => bytes.getD j 0#u8) := by
    rw [slice_eq_map _ _ _ (by omega) (by omega), Nat.sub_zero]
    simp
  rw [e1, e2]
  conv_rhs => rw [show m = k + (m - k) by omega]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro j hj
    simp only [List.mem_range] at hj
    congr 1
    have e : (start + j) % N = start % N + j := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    exact e.symm
  · apply List.map_congr_left
    intro j hj
    simp only [List.mem_range] at hj
    simp only [Function.comp_apply]
    congr 1
    have hmin : k = N - start % N := by omega
    have e : (start + (k + j)) % N = j := by
      rw [Nat.add_mod, hmin, Nat.mod_eq_of_lt (a := N - start % N + j) (by omega),
        show start % N + (N - start % N + j) = j + N * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    exact e.symm

/-- The first `count` ready octets (`TcpSpec.deliver`'s `ready.take count`)
are the two slices `readable count` returns, in order. -/
theorem readable_spec {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (count : U64) :
    ∃ a b, receive.Window.readable w count = ok (a, b) ∧
      (a.val ++ b.val).map octet = (readyList w).take count.val := by
  have hN := sh.words
  have hW := sh.some_words
  have hle := sh.ready_le
  have hb : w.bytes.val.length = N.val := sh.bytes_len
  have hNle := usize_le N
  have hNpos : 0 < N.val := by omega
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (min64_spec count w.ready)
  have mle : m.val ≤ N.val := by rw [hmv]; omega
  have nv : (UScalar.cast .Usize m).val = m.val := narrow m (by have := N.hBounds; scalar_tac)
  have Nv : (UScalar.cast .U64 N).val = N.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; rw [Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (U64.rem_spec w.start (y := UScalar.cast .U64 N) (by rw [Nv]; omega))
  have hrv' : r.val = w.start.val % N.val := by rw [hrv, Nv]
  have hrlt : r.val < N.val := by rw [hrv']; exact Nat.mod_lt _ hNpos
  have hv : (UScalar.cast .Usize r).val = r.val := narrow r (by have := N.hBounds; scalar_tac)
  obtain ⟨room, hroom, hroomv, -⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := N)
    (y := UScalar.cast .Usize r) (by rw [hv]; omega))
  have target : (readyList w).take count.val =
      ((List.range m.val).map (fun i => w.bytes.val.getD ((w.start.val + i) % N.val) 0#u8)).map
        octet := by
    unfold readyList
    rw [← List.map_take, List.take_range, List.map_map]
    rw [show min count.val w.ready.val = m.val by rw [hmv]]
    rfl
  have ring := ring_read w.bytes.val N.val w.start.val m.val hb mle hNpos
  rw [← hrv'] at ring
  unfold receive.Window.readable
  simp only [hm, bind_ok, lift, hr, hroom]
  split
  · rename_i hle'
    have hle2 : m.val ≤ N.val - r.val := by
      have : (UScalar.cast .Usize m).val ≤ room.val := hle'
      rw [nv, hroomv, hv] at this; exact this
    obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec (Usize.add_spec
      (x := UScalar.cast .Usize r) (y := UScalar.cast .Usize m) (by rw [hv, nv]; scalar_tac))
    obtain ⟨a, ha, hav, -⟩ := TableProofs.ok_of_spec (alloc.vec.Vec.index_Range_spec w.bytes
      { start := UScalar.cast .Usize r, «end» := i3 } (by simp only; scalar_tac)
      (by simp only [alloc.vec.Vec.length]; scalar_tac))
    obtain ⟨b, hbb, hbv, -⟩ := TableProofs.ok_of_spec (alloc.vec.Vec.index_Range_spec w.bytes
      { start := 0#usize, «end» := 0#usize } (by simp only; scalar_tac)
      (by simp only [alloc.vec.Vec.length]; scalar_tac))
    refine ⟨a, b, by simp only [hi3, ha, hbb, bind_ok], ?_⟩
    rw [target, ← ring, hav, hbv]
    simp only [hi3v, hv, nv]
    congr 2
    · congr 1; omega
    · congr 1; have : (0#usize : Usize).val = 0 := rfl; omega
  · rename_i hgt
    have hgt2 : N.val - r.val < m.val := by
      have : ¬ (UScalar.cast .Usize m).val ≤ room.val := hgt
      rw [nv, hroomv, hv] at this; omega
    obtain ⟨a, ha, hav, -⟩ := TableProofs.ok_of_spec (alloc.vec.Vec.index_Range_spec w.bytes
      { start := UScalar.cast .Usize r, «end» := N } (by simp only; scalar_tac)
      (by simp only [alloc.vec.Vec.length]; scalar_tac))
    obtain ⟨i3, hi3, hi3v, -⟩ := TableProofs.ok_of_spec (Usize.sub_spec
      (x := UScalar.cast .Usize m) (y := room) (by rw [nv, hroomv, hv]; omega))
    obtain ⟨b, hbb, hbv, -⟩ := TableProofs.ok_of_spec (alloc.vec.Vec.index_Range_spec w.bytes
      { start := 0#usize, «end» := i3 } (by simp only; scalar_tac)
      (by simp only [alloc.vec.Vec.length]; rw [hi3v, nv, hroomv, hv]; omega))
    refine ⟨a, b, by simp only [ha, hi3, hbb, bind_ok], ?_⟩
    rw [target, ← ring, hav, hbv]
    simp only [hi3v, hv, nv, hroomv]
    congr 2
    · congr 1; omega
    · congr 1; omega

#print axioms readable_spec

end TcpEngineRefines
