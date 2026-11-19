import TcpEngineRefines.Receive.Reset
import TcpEngineRefines.Send.Ranges

/-! # The in-order fast path (`Window::append`)

RFC 9293 section 3.10.7.4, steps six and seven, when nothing is held:
`append_text` keeps the segment's octets from the next position on and
takes them at once. `TcpSpec.receiveText` does this as `retainText` then
`drain`; with an empty held list both together put the kept octets at the
end of the ready text and move the next position past them.

`append_refines` states `Window::append` on the abstraction of
`View/Window.lean`: with no octet held, `append data from count` adds the
`count` octets of `data` from `from` to the ready text (`readyList`),
moves the next position (`nextPos`) by `count`, and leaves the held list
empty. It keeps `Shape` and `RunsExact`. The two copies around the ring's
end are fork C's `ring_write`; the ready text read back is its
`gather_append`, which holds for the receive ring as for the gather ring.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

theorem setSlice_nil {α : Type} (l : List α) (i : Nat) : l.setSlice! i [] = l :=
  List.ext_getElem? (fun j => by
    by_cases h : j < i
    · exact List.setSlice!_getElem?_same _ _ _ _ (Or.inl h)
    · exact List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega)))

/-- `gather_append` with an empty source as well: writing nothing keeps
the ring's octets. -/
theorem ring_append (g g2 src : List U8) (head n tail : Nat)
    (hl : g2.length = g.length) (hh : head ≤ g.length)
    (hn : n + src.length ≤ g.length) (ht : tail = (head + n) % g.length)
    (key : ∀ p < g.length, g2[p]? =
      if ahead tail p g.length < src.length then src[ahead tail p g.length]? else g[p]?) :
    (List.range (n + src.length)).map (fun i => octet (g2.getD ((head + i) % g2.length) 0#u8)) =
      (List.range n).map (fun i => octet (g.getD ((head + i) % g.length) 0#u8)) ++
        src.map octet := by
  cases src with
  | nil =>
    have same : g2 = g := by
      apply List.ext_getElem?
      intro p
      by_cases hp : p < g.length
      · rw [key p hp]; simp
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst same
    simp
  | cons a rest =>
    exact gather_append g g2 (a :: rest) head n tail hl hh (by simp) hn ht key

/-- RFC 9293 section 3.10.7.4 with nothing held (`retainText` then
`drain`): `append` puts `count` octets of `data` from `from` after the
ready text and moves the next position past them; nothing is held after. -/
theorem append_refines {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) (h0 : w.held_count.val = 0) (data : Slice U8) (from_ : Usize)
    (count : U64) (hc : w.ready.val + count.val ≤ N.val)
    (hd : from_.val + count.val ≤ data.length) :
    ∃ w', receive.Window.append w data from_ count = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      w'.start = w.start ∧ w'.held_count = w.held_count ∧
      readyList w' = readyList w ++ ((data.val.drop from_.val).take count.val).map octet ∧
      nextPos w' = nextPos w + count.val ∧ heldList w' = [] := by
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  have hbl : w.bytes.val.length = N.val := sh.bytes_len
  have nmax := usize_le N
  have hNmax : N.val ≤ Usize.max := by have := N.hBounds; scalar_tac
  have dlen : data.val.length = data.length := rfl
  have dmax : data.length ≤ Usize.max := by scalar_tac
  obtain ⟨x, hx, hxv⟩ := next_spec w sh
  have Nv : (UScalar.cast .U64 N).val = N.val := wide N
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
    (U64.rem_spec x (y := UScalar.cast .U64 N) (by rw [Nv]; omega))
  have hi2v' : i2.val = (w.start.val + w.ready.val) % N.val := by rw [hi2v, Nv, hxv]
  have hslt : i2.val < N.val := by rw [hi2v']; exact Nat.mod_lt _ hNpos
  have sv : (UScalar.cast .Usize i2).val = i2.val := narrow i2 (by omega)
  have tv : (UScalar.cast .Usize count).val = count.val := narrow count (by omega)
  obtain ⟨room, hroom, hroomv⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := N) (y := UScalar.cast .Usize i2) (by rw [sv]; omega))
  -- `first`: the copy up to the ring's end.
  have efirst : ∃ f : Usize, (if UScalar.cast .Usize count < room then ok (UScalar.cast .Usize count)
      else ok room : Result Usize) = ok f ∧ f.val = min count.val (N.val - i2.val) := by
    by_cases h : UScalar.cast .Usize count < room
    · have h' : count.val < N.val - i2.val := by
        have : (UScalar.cast .Usize count).val < room.val := h
        rw [tv, hroomv.1, sv] at this; exact this
      exact ⟨UScalar.cast .Usize count, by simp only [h, ↓reduceIte], by rw [tv]; omega⟩
    · have h' : N.val - i2.val ≤ count.val := by
        have : ¬ (UScalar.cast .Usize count).val < room.val := h
        rw [tv, hroomv.1, sv] at this; omega
      exact ⟨room, by simp only [h, ↓reduceIte], by rw [hroomv.1, sv]; omega⟩
  obtain ⟨f, hf, hfv⟩ := efirst
  obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := UScalar.cast .Usize i2) (y := f) (by rw [sv, hfv]; omega))
  obtain ⟨⟨s, back⟩, hs, hsv, hsl, hback⟩ := TableProofs.ok_of_spec
    (alloc.vec.Vec.index_mut_Range_spec w.bytes { start := UScalar.cast .Usize i2, «end» := i3 }
      (by simp only; scalar_tac)
      (by simp only [alloc.vec.Vec.length]; rw [hi3v, sv, hfv]; omega))
  obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := from_) (y := f) (by rw [hfv]; omega))
  obtain ⟨s1, hs1, hs1v, hs1l⟩ := TableProofs.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := from_, «end» := i4 } data (by simp only; scalar_tac)
      (by simp only; rw [hi4v, hfv]; omega))
  have copy1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 := by
    obtain ⟨s2, hs2, hs2v⟩ := TableProofs.ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 (by
        rw [hsl, hs1l]; simp only; rw [hi3v, hi4v, sv]; omega))
    rw [hs2, hs2v]
  obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := w.ready) (y := count) (by have := sh.room; omega))
  -- The source: the `count` octets of `data` from `from`.
  set src := (data.val.drop from_.val).take count.val with hsrc
  have srclen : src.length = count.val := by rw [hsrc]; simp; omega
  have s1src : s1.val = src.take f.val := by
    rw [hs1v, hsrc, List.take_take, hi4v]
    unfold List.slice
    rw [show min f.val count.val = f.val by omega, show from_.val + f.val - from_.val = f.val by omega]
  -- The bytes after both copies, in the form of `ring_write`.
  have ebytes : ∃ v : alloc.vec.Vec U8,
      (if f < UScalar.cast .Usize count then do
          let rest ← UScalar.cast .Usize count - f
          let v1 := back s1
          let (s3, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v1
              { start := 0#usize, «end» := rest }
          let i5 ← from_ + UScalar.cast .Usize count
          let s4 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
            { start := i4, «end» := i5 }
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          ok (index_mut_back1 s5)
        else ok (back s1)) = ok v ∧
      v.val = (w.bytes.val.setSlice! i2.val (src.take f.val)).setSlice! 0
        ((src.drop f.val).take (src.length - f.val)) := by
    by_cases hwrap : f < UScalar.cast .Usize count
    · have hw' : f.val < count.val := by
        have : f.val < (UScalar.cast .Usize count).val := hwrap
        rw [tv] at this; exact this
      simp only [hwrap, ↓reduceIte]
      obtain ⟨rest, hrest, hrestv⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := UScalar.cast .Usize count) (y := f) (by rw [tv]; omega))
      have bl : (back s1).length = N.val := by
        rw [hback]; simp only [alloc.vec.Vec.length, vec_setSlice_val, List.length_setSlice!]
        exact hbl
      obtain ⟨⟨s3, back1⟩, hs3, hs3v, hs3l, hback1⟩ := TableProofs.ok_of_spec
        (alloc.vec.Vec.index_mut_Range_spec (back s1) { start := 0#usize, «end» := rest }
          (by simp only; scalar_tac)
          (by simp only; rw [bl, hrestv.1, tv]; omega))
      obtain ⟨i6, hi6, hi6v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := from_) (y := UScalar.cast .Usize count) (by rw [tv]; omega))
      obtain ⟨s4, hs4, hs4v, hs4l⟩ := TableProofs.ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := i4, «end» := i6 } data (by simp only; scalar_tac)
          (by simp only; rw [hi6v, tv]; omega))
      have copy2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4 = ok s4 := by
        obtain ⟨s5, hs5, hs5v⟩ := TableProofs.ok_of_spec
          (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s4 (by
            rw [hs3l, hs4l]; simp only; rw [hi6v, hi4v, hrestv.1, tv]
            have : (0#usize : Usize).val = 0 := rfl
            omega))
        rw [hs5, hs5v]
      refine ⟨back1 s4, ?_, ?_⟩
      · rw [hrest, bind_ok]
        show (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) (back s1)
            { start := 0#usize, «end» := rest } >>= fun (p : Slice U8 × (Slice U8 → alloc.vec.Vec U8)) => _) = _
        rw [hs3]
        simp only [bind_tc_ok]
        show (do
          let i5 ← from_ + UScalar.cast .Usize count
          let s4 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
            { start := i4, «end» := i5 }
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          ok (back1 s5)) = _
        rw [hi6, bind_tc_ok,
          show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
          { start := i4, «end» := i6 } = core.slice.index.SliceIndexRangeUsizeSlice.index
          { start := i4, «end» := i6 } data from rfl, hs4, bind_tc_ok, copy2, bind_tc_ok]
      · rw [hback1, vec_setSlice_val, hback, vec_setSlice_val, hs4v, s1src]
        show ((w.bytes.val.setSlice! (UScalar.cast .Usize i2).val (src.take f.val)).setSlice!
          (0#usize : Usize).val (data.val.slice i4.val i6.val)) = _
        rw [sv]
        congr 1
        apply List.ext_getElem?
        intro k
        rw [srclen, hsrc, hi4v, hi6v, tv]
        simp only [List.slice, List.getElem?_take, List.getElem?_drop]
        by_cases hk : k < count.val - f.val
        · simp only [hk, ↓reduceIte, show k < from_.val + count.val - (from_.val + f.val) by omega,
            show f.val + k < count.val by omega]
          congr 1
          omega
        · simp only [hk, ↓reduceIte, show ¬ k < from_.val + count.val - (from_.val + f.val) by omega]
    · have hw' : count.val ≤ f.val := by
        have : ¬ f.val < (UScalar.cast .Usize count).val := hwrap
        rw [tv] at this; omega
      simp only [hwrap, ↓reduceIte]
      refine ⟨back s1, rfl, ?_⟩
      rw [hback, vec_setSlice_val, s1src, show src.length - f.val = 0 by omega, List.take_zero,
        setSlice_nil]
      exact congrArg (fun i => w.bytes.val.setSlice! i (src.take f.val)) sv
  obtain ⟨v, hv, hvv⟩ := ebytes
  have vlen : v.val.length = N.val := by rw [hvv, List.length_setSlice!, List.length_setSlice!, hbl]
  -- Every held bit is clear.
  have clear : ∀ q, bitOf w.held.val (q % N.val) = false :=
    fun q => clear_of_count w sh h0 _ (Nat.mod_lt _ hNpos)
  refine ⟨{ w with bytes := v, ready := i5 }, ?_, ?_, re, rfl, rfl, ?_, ?_, ?_⟩
  · unfold receive.Window.append
    simp only [hx, lift, hi2, hroom, hf, hi3, bind_ok]
    show (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) w.bytes
        { start := UScalar.cast .Usize i2, «end» := i3 } >>=
        fun (p : Slice U8 × (Slice U8 → alloc.vec.Vec U8)) => _) = _
    rw [hs]
    simp only [bind_tc_ok]
    show (do
      let i4 ← from_ + f
      let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
        { start := from_, «end» := i4 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let v ← (if f < UScalar.cast .Usize count then do
          let rest ← UScalar.cast .Usize count - f
          let v1 := back s2
          let (s3, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v1
              { start := 0#usize, «end» := rest }
          let i5 ← from_ + UScalar.cast .Usize count
          let s4 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
            { start := i4, «end» := i5 }
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          ok (index_mut_back1 s5)
        else ok (back s2))
      let i5 ← w.ready + count
      ok { w with bytes := v, ready := i5 }) = _
    rw [hi4, bind_tc_ok,
      show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
      { start := from_, «end» := i4 } = core.slice.index.SliceIndexRangeUsizeSlice.index
      { start := from_, «end» := i4 } data from rfl, hs1, bind_tc_ok, copy1, bind_tc_ok, hv,
      bind_tc_ok, hi5, bind_tc_ok]
  · exact
      { words := sh.words
        some_words := sh.some_words
        bytes_len := vlen
        held_len := sh.held_len
        count := sh.count
        ready_le := by show i5.val ≤ N.val; omega
        ready_clear := fun p _ _ => clear p
        room := sh.room }
  · -- The ready text read back is the old one, then the source.
    have key : ∀ p < w.bytes.val.length, v.val[p]? =
        if ahead i2.val p w.bytes.val.length < src.length
        then src[ahead i2.val p w.bytes.val.length]? else w.bytes.val[p]? := by
      intro p hp
      rw [hvv]
      exact ring_write w.bytes.val src i2.val f.val (by rw [hbl]; exact hslt) (by rw [srclen, hbl]; omega)
        (by rw [hfv, srclen, hbl]) p hp
    have ra := ring_append w.bytes.val v.val src (w.start.val % N.val) w.ready.val i2.val
      (by rw [vlen, hbl]) (by rw [hbl]; exact Nat.le_of_lt (Nat.mod_lt _ hNpos))
      (by rw [srclen, hbl]; exact hc)
      (by rw [hi2v', hbl, Nat.mod_add_mod]) key
    unfold readyList
    show (List.range i5.val).map (fun i => octet (v.val.getD ((w.start.val + i) % N.val) 0#u8)) = _
    rw [show i5.val = w.ready.val + src.length by rw [hi5v, srclen]]
    have e1 : ∀ i, (w.start.val % N.val + i) % N.val = (w.start.val + i) % N.val :=
      fun i => Nat.mod_add_mod _ _ _
    simp only [vlen, hbl, e1] at ra
    exact ra
  · unfold nextPos
    show ((w.start.val + i5.val : Nat) : Int) - 2 ^ 32 = _
    rw [hi5v]
    push_cast
    ring
  · unfold heldList
    exact heldFrom_blank _ _ _ _ _ (fun i _ => clear _)

#print axioms ring_append
#print axioms append_refines

end TcpEngineRefines
