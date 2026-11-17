import FictionetCore
import Table
import ByteStream
import ReceiveBufferFacts
import CreditProofs

/-! # The reassembly buffer

Theorems about the Aeneas translation of `ReceiveBuffer` in
`core/src/byte_stream.rs`, one per translated function, each for every input
that meets its stated conditions, and at the end `obligations`: the translation
meets `ByteStream.ReceiveBuffer.Obligations`.

A buffer `b` is seen through `view`: slot `j` of the spec's buffer is the byte
in ring slot `pos N b.head j` when that slot is held. `Valid b` is what every
buffer the code makes satisfies: a head inside the ring, the right edge `N`
past the base, and `readable_len` the length of the leading run. Spec-only
facts are in `ReceiveBufferFacts`. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open ReceiveBufferFacts (pos HeadOk overlapOf)

namespace ReceiveBufferProofs

variable {N : Usize}

/-! ## The view -/

/-- The code's byte as the spec's. -/
def conv (x : U8) : UInt8 := UInt8.ofBitVec x.bv

theorem conv_inj {x y : U8} (h : conv x = conv y) : x = y := by
  cases x; cases y
  simp only [conv, UInt8.ofBitVec.injEq] at h
  subst h; rfl

/-- The spec's byte as the code's. -/
def unconv (u : UInt8) : U8 := ⟨u.toBitVec⟩

theorem conv_unconv (u : UInt8) : conv (unconv u) = u := by
  cases u; rfl

/-- The byte the spec's slot `j` holds: ring slot `pos N head j`, if held. -/
def cell (b : byte_stream.ReceiveBuffer N) (j : Nat) : Option UInt8 :=
  if b.held.val.getD (pos N.val b.head.val j) false then
    some (conv (b.bytes.val.getD (pos N.val b.head.val j) 0#u8))
  else none

/-- The buffer the code holds, as the spec's. -/
def view (b : byte_stream.ReceiveBuffer N) : ByteStream.ReceiveBuffer UInt8 :=
  ⟨b.base.val, (List.range N.val).map (cell b)⟩

/-- What every buffer the code makes satisfies. -/
structure Valid (b : byte_stream.ReceiveBuffer N) : Prop where
  head : HeadOk N.val b.head.val
  edge : b.right_edge.val = b.base.val + N.val
  ready : b.readable_len.val = (view b).readableLength

theorem view_base (b : byte_stream.ReceiveBuffer N) : (view b).base = b.base.val := rfl

theorem view_capacity (b : byte_stream.ReceiveBuffer N) : (view b).capacity = N.val := by
  simp [view, ByteStream.ReceiveBuffer.capacity]

theorem view_slot (b : byte_stream.ReceiveBuffer N) (j : Nat) :
    (view b).slots[j]? = if j < N.val then some (cell b j) else none := by
  simp only [view, List.getElem?_map]
  by_cases hj : j < N.val
  · rw [List.getElem?_range hj, ite_eq_left hj]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), ite_eq_right hj]; rfl

theorem ready_le (b : byte_stream.ReceiveBuffer N) (hv : Valid b) : b.readable_len.val ≤ N.val := by
  rw [hv.ready, ← view_capacity b]
  exact (view b).readableLength_le_capacity

theorem head_le (b : byte_stream.ReceiveBuffer N) (hv : Valid b) : b.head.val ≤ N.val := by
  have := hv.head; unfold HeadOk at this; omega

/-- A slot before the end of the leading run holds a byte. -/
theorem cell_of_lt_ready (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (j : Nat) (hj : j < b.readable_len.val) :
    ∃ x, cell b j = some x := by
  have hl : j < (ByteStream.ReceiveBuffer.leadingRun (view b).slots).length := by
    rw [← ReceiveBufferFacts.readableLength_eq, ← hv.ready]; exact hj
  have h := ReceiveBufferFacts.getElem?_of_lt_leadingRun _ j hl
  rw [view_slot, ite_eq_left (by have := ready_le b hv; omega)] at h
  exact ⟨_, Option.some.inj h⟩

/-! ## Scalars, arrays and results -/

theorem wide (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

theorem narrow (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  have hs := UScalar.cast_inBounds_spec .Usize x (by rw [UScalar.max_USize_eq]; exact h)
  simpa [lift] using hs

theorem usize_le (x : Usize) : x.val ≤ U64.max := by
  have := x.hBounds
  rcases Usize.bounds_eq with h | h <;> scalar_tac

theorem getD_eq {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem index_ok {α : Type} [Inhabited α] (a : Array α N) (i : Usize) (h : i.val < N.val) (d : α) :
    Array.index_usize a i = ok (a.val.getD i.val d) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  rw [getD_eq _ _ _ hl]
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

theorem update_ok {α : Type} (a : Array α N) (i : Usize) (h : i.val < N.val) (x : α) :
    Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.update, List.getElem?_eq_getElem hl]
  rfl

theorem getD_set {α : Type} (l : List α) (i j : Nat) (x d : α) (h : i < l.length) :
    (l.set i x).getD j d = if i = j then x else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij]

theorem slice_ok (s : Slice U8) (i : Usize) (h : i.val < s.length) (d : U8) :
    Slice.index_usize s i = ok (s.val.getD i.val d) := by
  rw [getD_eq _ _ _ h]
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-- A bind that returns ran its first step to a value. -/
theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {r : β} (h : Aeneas.Std.bind x f = ok r) :
    ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem add_ok_bound {x y z : U64} (h : x + y = ok z) : x.val + y.val ≤ U64.max := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp only [Result.match.ok] at this
  scalar_tac

/-! ## One theorem per translated function -/

theorem slot_spec (b : byte_stream.ReceiveBuffer N) (hh : b.head.val ≤ N.val) (j : Usize) :
    ∃ p, byte_stream.ReceiveBuffer.slot b j = ok p ∧ p.val = pos N.val b.head.val j.val := by
  unfold byte_stream.ReceiveBuffer.slot
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.head) hh)
  simp only [hr, bind_ok]
  split
  · rename_i h
    have hlt : j.val < room.val := by scalar_tac
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (Usize.add_spec (x := b.head) (y := j) (by scalar_tac))
    exact ⟨p, hp, by rw [hpv]; unfold pos; rw [ite_eq_left (by omega)]⟩
  · rename_i h
    have hge : room.val ≤ j.val := by scalar_tac
    obtain ⟨p, hp, hpv, _⟩ := ok_of_spec (Usize.sub_spec (x := j) (y := room) hge)
    exact ⟨p, hp, by rw [hpv]; unfold pos; rw [ite_eq_right (by omega)]; omega⟩

/-- A buffer with no slot held is the empty buffer at its base. -/
theorem view_of_unheld (b : byte_stream.ReceiveBuffer N) (h : b.held = Array.repeat N false) :
    view b = ByteStream.ReceiveBuffer.empty N.val b.base.val := by
  have hcell : ∀ j, cell b j = none := by
    intro j
    simp only [cell, h, Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  simp only [view, ByteStream.ReceiveBuffer.empty, ByteStream.ReceiveBuffer.mk.injEq, true_and]
  apply List.ext_getElem (by simp)
  intro j _ _
  simp [hcell]

theorem new_spec (N : Usize) (base : U64) (h : base.val + N.val ≤ U64.max) :
    ∃ b, byte_stream.ReceiveBuffer.new N base = ok b ∧ Valid b ∧
      view b = ByteStream.ReceiveBuffer.empty N.val base.val := by
  unfold byte_stream.ReceiveBuffer.new
  obtain ⟨e, he, hev⟩ := ok_of_spec (U64.add_spec (x := base) (y := UScalar.cast .U64 N) (by rw [wide]; exact h))
  simp only [lift, bind_ok, he]
  refine ⟨_, rfl, ?_⟩
  have hview := view_of_unheld (N := N)
    { bytes := Array.repeat N 0#u8, held := Array.repeat N false,
      head := 0#usize, base := base, right_edge := e, readable_len := 0#usize } rfl
  refine ⟨⟨Or.inr rfl, by rw [hev, wide], ?_⟩, hview⟩
  rw [hview]
  simp [ByteStream.ReceiveBuffer.readableLength, ByteStream.ReceiveBuffer.readable,
    ByteStream.ReceiveBuffer.empty, ByteStream.ReceiveBuffer.leadingRun_replicate_none]

theorem frontier_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (h : b.base.val + N.val ≤ U64.max) :
    ∃ f, byte_stream.ReceiveBuffer.frontier b = ok f ∧ f.val = (view b).frontier := by
  unfold byte_stream.ReceiveBuffer.frontier
  have := ready_le b hv
  obtain ⟨f, hf, hfv⟩ := ok_of_spec (U64.add_spec (x := b.base) (y := UScalar.cast .U64 b.readable_len)
    (by rw [wide]; omega))
  refine ⟨f, by simp only [lift, bind_ok, hf], ?_⟩
  rw [hfv, wide, hv.ready]
  rfl

theorem right_edge_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) :
    byte_stream.ReceiveBuffer.impl.right_edge b = ok b.right_edge ∧ b.right_edge.val = (view b).rightEdge := by
  refine ⟨rfl, ?_⟩
  rw [hv.edge]
  simp only [ByteStream.ReceiveBuffer.rightEdge, view_capacity, view_base]

theorem window_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) :
    ∃ w, byte_stream.ReceiveBuffer.window b = ok w ∧ w.val = (view b).window := by
  unfold byte_stream.ReceiveBuffer.window
  have := ready_le b hv
  obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.readable_len) this)
  refine ⟨UScalar.cast .U64 d, by simp only [hd, bind_ok], ?_⟩
  rw [wide, hdv]
  simp only [ByteStream.ReceiveBuffer.window, ByteStream.ReceiveBuffer.rightEdge, ByteStream.ReceiveBuffer.frontier,
    view_capacity, view_base, ← hv.ready]
  omega

theorem get_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (p : U64) :
    ∃ o, byte_stream.ReceiveBuffer.get b p = ok o ∧ o.map conv = (view b).get p.val := by
  unfold byte_stream.ReceiveBuffer.get
  rw [ReceiveBufferFacts.get_eq, view_base]
  split
  · rename_i h
    have : ¬ b.base.val ≤ p.val := by scalar_tac
    exact ⟨none, rfl, by simp [this]⟩
  · rename_i h
    have hlo : b.base.val ≤ p.val := by scalar_tac
    rw [ite_eq_left hlo]
    split
    · rename_i h2
      have : N.val ≤ p.val - b.base.val := by have := hv.edge; scalar_tac
      refine ⟨none, rfl, ?_⟩
      rw [view_slot, ite_eq_right (by omega)]
      rfl
    · rename_i h2
      have hj : p.val - b.base.val < N.val := by have := hv.edge; scalar_tac
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.sub_spec (x := p) (y := b.base) hlo)
      have hiu : (UScalar.cast .Usize i).val = p.val - b.base.val := by
        rw [narrow i (by rw [hiv]; have := N.hBounds; scalar_tac), hiv]
      obtain ⟨place, hp, hpv⟩ := slot_spec b (head_le b hv) (UScalar.cast .Usize i)
      have hplace : place.val = pos N.val b.head.val (p.val - b.base.val) := by rw [hpv, hiu]
      have hpl : place.val < N.val := by rw [hplace]; exact ReceiveBufferFacts.pos_lt hj
      simp only [hi, lift, bind_ok, hp, index_ok b.held place hpl false, hplace]
      rw [view_slot, ite_eq_left hj, Option.getD_some]
      unfold cell
      by_cases hh : b.held.val.getD (pos N.val b.head.val (p.val - b.base.val)) false = true
      · simp only [hh, ↓reduceIte, index_ok b.bytes place hpl 0#u8, bind_ok, hplace]
        exact ⟨_, rfl, rfl⟩
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, rfl, rfl⟩

theorem overflows_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (offset length : U64) :
    byte_stream.ReceiveBuffer.overflows b offset length =
      ok (decide (length.val ≠ 0 ∧ b.base.val + N.val < offset.val + length.val)) := by
  unfold byte_stream.ReceiveBuffer.overflows
  have he := hv.edge
  split
  · rename_i h
    have : length.val = 0 := by rw [h]; rfl
    simp [this]
  · rename_i h
    have hn : length.val ≠ 0 := fun h0 => h (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    split
    · rename_i h2
      have : b.base.val + N.val ≤ offset.val := by scalar_tac
      simp only [Result.ok.injEq]
      symm; rw [decide_eq_true_iff]; omega
    · rename_i h2
      have hlt : offset.val < b.right_edge.val := by scalar_tac
      obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (U64.sub_spec (x := b.right_edge) (y := offset) (by omega))
      simp only [hd, bind_ok, Result.ok.injEq]
      have : (length > d) ↔ d.val < length.val := by simp [UScalar.lt_equiv]
      apply decide_eq_decide.mpr
      rw [this, hdv]
      omega

theorem overlap_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (offset length : U64)
    (hlen : length.val ≤ Usize.max) :
    ∃ s f c : Usize, byte_stream.ReceiveBuffer.overlap b offset length = ok (s, f, c) ∧
      (s.val, f.val, c.val) = overlapOf b.base.val N.val offset.val length.val := by
  unfold byte_stream.ReceiveBuffer.overlap overlapOf
  have he := hv.edge
  have hN := usize_le N
  have h0 : (0#usize).val = 0 := rfl
  split
  · rename_i h
    have : b.base.val + N.val ≤ offset.val := by scalar_tac
    exact ⟨_, _, _, rfl, by rw [ite_eq_left this]; rfl⟩
  · rename_i h
    have h1 : ¬ b.base.val + N.val ≤ offset.val := by scalar_tac
    rw [ite_eq_right h1]
    split
    · rename_i h2
      have hb : b.base.val ≤ offset.val := by scalar_tac
      rw [ite_eq_left hb]
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.sub_spec (x := offset) (y := b.base) hb)
      have hf : (UScalar.cast .Usize i).val = offset.val - b.base.val := by
        rw [narrow i (by rw [hiv]; have := N.hBounds; scalar_tac), hiv]
      obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := UScalar.cast .Usize i) (by omega))
      simp only [hi, lift, bind_ok, hr]
      split
      · rename_i h3
        have hl : length.val < room.val := by have := (UScalar.lt_equiv _ _).mp h3; rw [wide] at this; exact this
        refine ⟨_, _, _, rfl, ?_⟩
        rw [narrow length hlen, hf]
        simp only [Prod.mk.injEq, h0, true_and]
        rw [hrv, hf] at hl
        omega
      · rename_i h3
        have hl : room.val ≤ length.val := by
          have : ¬ length.val < (UScalar.cast .U64 room).val := fun h4 => h3 ((UScalar.lt_equiv _ _).mpr h4)
          rw [wide] at this; omega
        refine ⟨_, _, _, rfl, ?_⟩
        rw [hf]
        simp only [Prod.mk.injEq, h0, true_and]
        rw [hrv, hf] at hl ⊢
        omega
    · rename_i h2
      have hb : ¬ b.base.val ≤ offset.val := by scalar_tac
      rw [ite_eq_right hb]
      obtain ⟨gap, hg, hgv, _⟩ := ok_of_spec (U64.sub_spec (x := b.base) (y := offset) (by omega))
      simp only [hg, bind_ok]
      split
      · rename_i h3
        have : length.val ≤ b.base.val - offset.val := by scalar_tac
        exact ⟨_, _, _, rfl, by rw [ite_eq_left this]; rfl⟩
      · rename_i h3
        have hgl : b.base.val - offset.val < length.val := by scalar_tac
        rw [ite_eq_right (by omega)]
        obtain ⟨rest, hrs, hrsv, _⟩ := ok_of_spec (U64.sub_spec (x := length) (y := gap) (by omega))
        have hgap : (UScalar.cast .Usize gap).val = b.base.val - offset.val := by
          rw [narrow gap (by omega), hgv]
        simp only [hrs, lift, bind_ok]
        split
        · rename_i h4
          have hr : rest.val < N.val := by have := (UScalar.lt_equiv _ _).mp h4; rw [wide] at this; exact this
          refine ⟨_, _, _, rfl, ?_⟩
          rw [hgap, narrow rest (by omega)]
          simp only [Prod.mk.injEq, h0, true_and]
          rw [hrsv, hgv] at hr ⊢
          omega
        · rename_i h4
          have hr : N.val ≤ rest.val := by
            have : ¬ rest.val < (UScalar.cast .U64 N).val := fun h5 => h4 ((UScalar.lt_equiv _ _).mpr h5)
            rw [wide] at this; omega
          refine ⟨_, _, _, rfl, ?_⟩
          rw [hgap]
          simp only [Prod.mk.injEq, h0, true_and]
          rw [hrsv, hgv] at hr
          omega

/-! ## The loops -/

/-- The segment's byte for slot `first + i`, at `skip + i` in `data`, differs
from the byte held in that slot. -/
def Differs (b : byte_stream.ReceiveBuffer N) (data : List U8) (skip first i : Nat) : Prop :=
  ∃ x, cell b (first + i) = some x ∧ x ≠ conv (data.getD (skip + i) 0#u8)

theorem one_val : (1#usize).val = 1 := rfl

open Classical in
theorem conflicts_loop_spec (b : byte_stream.ReceiveBuffer N) (hh : b.head.val ≤ N.val) (data : Slice U8)
    (skip first count : Usize) (hb : first.val + count.val ≤ N.val) (hd : skip.val + count.val ≤ data.length) :
    ∀ (m : Nat) (k : Usize), count.val - k.val = m → k.val ≤ count.val →
      byte_stream.ReceiveBuffer.conflicts_loop b data skip first count k =
        ok (decide (∃ i, k.val ≤ i ∧ i < count.val ∧ Differs b data.val skip.val first.val i)) := by
  intro m
  induction m with
  | zero =>
    intro k hk hle
    unfold byte_stream.ReceiveBuffer.conflicts_loop
    rw [loop]
    have hn : ¬ k < count := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [byte_stream.ReceiveBuffer.conflicts_loop.body, hn, ↓reduceIte, bind_ok]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨i, h1, h2, _⟩
    omega
  | succ m ih =>
    intro k hk hle
    have hlt : k.val < count.val := by omega
    have hlt' : k < count := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := first) (y := k) (by scalar_tac))
    obtain ⟨place, hp, hpv⟩ := slot_spec b hh i
    have hpl : place.val < N.val := by rw [hpv]; exact ReceiveBufferFacts.pos_lt (by omega)
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hk1v
    have hrest := ih k1 (by omega) (by omega)
    have hcell : cell b (first.val + k.val) =
        if b.held.val.getD place.val false then some (conv (b.bytes.val.getD place.val 0#u8)) else none := by
      simp only [cell, hpv, hiv]
    /- Later slots: the same question from `k + 1` on. -/
    have hlater : ∀ held : Bool, (held = false ∨
        b.bytes.val.getD place.val 0#u8 = data.val.getD (skip.val + k.val) 0#u8) →
        b.held.val.getD place.val false = held →
        ((∃ i', k1.val ≤ i' ∧ i' < count.val ∧ Differs b data.val skip.val first.val i') ↔
          (∃ i', k.val ≤ i' ∧ i' < count.val ∧ Differs b data.val skip.val first.val i')) := by
      intro held hsame hheld
      constructor
      · rintro ⟨i', h1, h2, h3⟩; exact ⟨i', by omega, h2, h3⟩
      · rintro ⟨i', h1, h2, h3⟩
        by_cases hik : i' = k.val
        · subst hik
          exfalso
          obtain ⟨x, hx, hxne⟩ := h3
          rw [hcell, hheld] at hx
          rcases hsame with hf | heq
          · subst hf; simp at hx
          · cases held
            · simp at hx
            · simp only [↓reduceIte, Option.some.injEq] at hx
              exact hxne (by rw [← hx, heq])
        · exact ⟨i', by omega, h2, h3⟩
    unfold byte_stream.ReceiveBuffer.conflicts_loop at hrest ⊢
    rw [loop]
    by_cases hheld : b.held.val.getD place.val false = true
    · obtain ⟨j2, hj2, hj2v⟩ := ok_of_spec (Usize.add_spec (x := skip) (y := k) (by scalar_tac))
      have hdl : j2.val < data.length := by omega
      by_cases hne : b.bytes.val.getD place.val 0#u8 = data.val.getD j2.val 0#u8
      · have hbody : byte_stream.ReceiveBuffer.conflicts_loop.body b data skip first count k =
            ok (ControlFlow.cont k1) := by
          simp only [byte_stream.ReceiveBuffer.conflicts_loop.body, hlt', ↓reduceIte, hi, hp, bind_ok,
            index_ok b.held place hpl false, hheld, index_ok b.bytes place hpl 0#u8, hj2,
            slice_ok data j2 hdl 0#u8, hne, bne_self_eq_false, Bool.false_eq_true, hk1]
        simp only [hbody, bind_ok]
        rw [hrest]
        congr 1
        apply decide_eq_decide.mpr
        exact hlater true (Or.inr (by rw [hne, hj2v])) hheld
      · have hb' : (b.bytes.val.getD place.val 0#u8 != data.val.getD j2.val 0#u8) = true := by
          exact bne_iff_ne.mpr hne
        have hbody : byte_stream.ReceiveBuffer.conflicts_loop.body b data skip first count k =
            ok (ControlFlow.done true) := by
          simp only [byte_stream.ReceiveBuffer.conflicts_loop.body, hlt', ↓reduceIte, hi, hp, bind_ok,
            index_ok b.held place hpl false, hheld, index_ok b.bytes place hpl 0#u8, hj2,
            slice_ok data j2 hdl 0#u8, hb']
        simp only [hbody, bind_ok]
        congr 1
        symm
        rw [decide_eq_true_iff]
        refine ⟨k.val, le_refl _, hlt, _, by rw [hcell, hheld]; rfl, ?_⟩
        intro heq
        apply hne
        rw [hj2v]
        exact conv_inj heq
    · have hbody : byte_stream.ReceiveBuffer.conflicts_loop.body b data skip first count k =
          ok (ControlFlow.cont k1) := by
        simp only [byte_stream.ReceiveBuffer.conflicts_loop.body, hlt', ↓reduceIte, hi, hp, bind_ok,
          index_ok b.held place hpl false, hheld, Bool.false_eq_true, hk1]
      simp only [hbody, bind_ok]
      rw [hrest]
      congr 1
      apply decide_eq_decide.mpr
      exact hlater false (Or.inl rfl) (by simpa using hheld)

open Classical in
theorem conflicts_spec (b : byte_stream.ReceiveBuffer N) (hh : b.head.val ≤ N.val) (data : Slice U8)
    (skip first count : Usize) (hb : first.val + count.val ≤ N.val) (hd : skip.val + count.val ≤ data.length) :
    byte_stream.ReceiveBuffer.conflicts b data skip first count =
      ok (decide (∃ i, i < count.val ∧ Differs b data.val skip.val first.val i)) := by
  unfold byte_stream.ReceiveBuffer.conflicts
  rw [conflicts_loop_spec b hh data skip first count hb hd _ 0#usize rfl (by simp)]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, _, h2, h3⟩; exact ⟨i, h2, h3⟩
  · rintro ⟨i, h2, h3⟩; exact ⟨i, by simp, h2, h3⟩

/-- Slot `j` after `count` bytes of `data` from `skip` were put in the slots
from `first` on: held bytes stay, empty slots in range take the segment's. -/
def stored (b : byte_stream.ReceiveBuffer N) (data : List U8) (skip first count j : Nat) : Option UInt8 :=
  if first ≤ j ∧ j < first + count then
    match cell b j with
    | some x => some x
    | none => some (conv (data.getD (skip + (j - first)) 0#u8))
  else cell b j

/-- Writing a byte into ring slot `pos N head m` changes slot `m` alone. -/
theorem cell_write (b : byte_stream.ReceiveBuffer N) (m : Nat) (hm : m < N.val) (p : Usize)
    (hp : p.val = pos N.val b.head.val m) (x : U8) (j : Nat) (hj : j < N.val) :
    cell { b with bytes := b.bytes.set p x, held := b.held.set p true } j =
      if j = m then some (conv x) else cell b j := by
  have hpl : p.val < N.val := by rw [hp]; exact ReceiveBufferFacts.pos_lt hm
  have hbl : p.val < b.bytes.val.length := by rw [b.bytes.property]; exact hpl
  have hhl : p.val < b.held.val.length := by rw [b.held.property]; exact hpl
  simp only [cell, Array.set_val_eq, getD_set _ _ _ _ _ hbl, getD_set _ _ _ _ _ hhl]
  by_cases hjm : j = m
  · subst hjm; simp [hp]
  · have hne : p.val ≠ pos N.val b.head.val j := by
      rw [hp]; intro h; exact hjm (ReceiveBufferFacts.pos_inj hj hm h.symm)
    simp [hne, hjm]

theorem store_loop_spec (b : byte_stream.ReceiveBuffer N) (hh : b.head.val ≤ N.val) (data : Slice U8)
    (skip first count : Usize) (hb : first.val + count.val ≤ N.val) (hd : skip.val + count.val ≤ data.length) :
    ∀ (m : Nat) (s : byte_stream.ReceiveBuffer N) (k : Usize), count.val - k.val = m → k.val ≤ count.val →
      s.head = b.head → s.base = b.base → s.right_edge = b.right_edge → s.readable_len = b.readable_len →
      (∀ j, j < N.val → cell s j = stored b data.val skip.val first.val k.val j) →
      ∃ r, byte_stream.ReceiveBuffer.store_loop s data skip first count k = ok r ∧
        r.head = b.head ∧ r.base = b.base ∧ r.right_edge = b.right_edge ∧ r.readable_len = b.readable_len ∧
        ∀ j, j < N.val → cell r j = stored b data.val skip.val first.val count.val j := by
  intro m
  induction m with
  | zero =>
    intro s k hk hle hhead hbase hedge hready hcells
    unfold byte_stream.ReceiveBuffer.store_loop
    rw [loop]
    have hn : ¬ k < count := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [byte_stream.ReceiveBuffer.store_loop.body, hn, ↓reduceIte, bind_ok]
    have hkc : k.val = count.val := by omega
    exact ⟨s, rfl, hhead, hbase, hedge, hready, fun j hj => by rw [hcells j hj, hkc]⟩
  | succ m ih =>
    intro s k hk hle hhead hbase hedge hready hcells
    have hlt : k.val < count.val := by omega
    have hlt' : k < count := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := first) (y := k) (by scalar_tac))
    obtain ⟨place, hp, hpv⟩ := slot_spec s (by rw [hhead]; exact hh) i
    rw [hhead] at hpv
    have hm : first.val + k.val < N.val := by omega
    have hpl : place.val < N.val := by rw [hpv, hiv]; exact ReceiveBufferFacts.pos_lt hm
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hk1v
    have hnow : cell s (first.val + k.val) = cell b (first.val + k.val) := by
      rw [hcells _ hm]; unfold stored; rw [ite_eq_right (by omega)]
    have hcellnow : cell s (first.val + k.val) =
        if s.held.val.getD place.val false then some (conv (s.bytes.val.getD place.val 0#u8)) else none := by
      simp only [cell, hpv, hiv, hhead]
    by_cases hheld : s.held.val.getD place.val false = true
    · have hbody : byte_stream.ReceiveBuffer.store_loop.body data skip first count s k =
          ok (ControlFlow.cont (s, k1)) := by
        simp only [byte_stream.ReceiveBuffer.store_loop.body, hlt', ↓reduceIte, hi, hp, bind_ok,
          index_ok s.held place hpl false, hheld, hk1]
      obtain ⟨r, hr, rest⟩ := ih s k1 (by omega) (by omega) hhead hbase hedge hready (by
        intro j hj
        rw [hcells j hj]
        unfold stored
        by_cases hjk : j = first.val + k.val
        · subst hjk
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [← hnow, hcellnow, hheld]
          rfl
        · by_cases hin : first.val ≤ j ∧ j < first.val + k.val
          · rw [ite_eq_left hin, ite_eq_left (by omega)]
          · rw [ite_eq_right hin, ite_eq_right (by omega)])
      refine ⟨r, ?_, rest⟩
      unfold byte_stream.ReceiveBuffer.store_loop at hr ⊢
      rw [loop]
      simp only [hbody, bind_ok]
      exact hr
    · obtain ⟨j2, hj2, hj2v⟩ := ok_of_spec (Usize.add_spec (x := skip) (y := k) (by scalar_tac))
      have hdl : j2.val < data.length := by omega
      have hheld' : s.held.val.getD place.val false = false := by simpa using hheld
      have hbody : byte_stream.ReceiveBuffer.store_loop.body data skip first count s k =
          ok (ControlFlow.cont
            ({ s with bytes := s.bytes.set place (data.val.getD j2.val 0#u8),
                      held := s.held.set place true }, k1)) := by
        simp only [byte_stream.ReceiveBuffer.store_loop.body, hlt', ↓reduceIte, hi, hp, bind_ok,
          index_ok s.held place hpl false, hheld', Bool.false_eq_true, hj2, slice_ok data j2 hdl 0#u8,
          update_ok s.bytes place hpl, update_ok s.held place hpl, hk1]
      have hempty : cell b (first.val + k.val) = none := by
        rw [← hnow, hcellnow, hheld']; rfl
      have hpos : place.val = pos N.val s.head.val (first.val + k.val) := by rw [hpv, hiv, hhead]
      obtain ⟨r, hr, rest⟩ := ih
        { s with bytes := s.bytes.set place (data.val.getD j2.val 0#u8),
                 held := s.held.set place true }
        k1 (by omega) (by omega) hhead hbase hedge hready (by
        intro j hj
        rw [cell_write s (first.val + k.val) hm place hpos _ j hj]
        unfold stored
        by_cases hjk : j = first.val + k.val
        · subst hjk
          rw [ite_eq_left rfl, ite_eq_left (by omega), hempty]
          simp only [Option.some.injEq]
          rw [hj2v]
          congr 3
          omega
        · rw [ite_eq_right hjk, hcells j hj]
          unfold stored
          by_cases hin : first.val ≤ j ∧ j < first.val + k.val
          · rw [ite_eq_left hin, ite_eq_left (by omega)]
          · rw [ite_eq_right hin, ite_eq_right (by omega)])
      refine ⟨r, ?_, rest⟩
      unfold byte_stream.ReceiveBuffer.store_loop at hr ⊢
      rw [loop]
      simp only [hbody, bind_ok]
      exact hr

theorem store_spec (b : byte_stream.ReceiveBuffer N) (hh : b.head.val ≤ N.val) (data : Slice U8)
    (skip first count : Usize) (hb : first.val + count.val ≤ N.val) (hd : skip.val + count.val ≤ data.length) :
    ∃ r, byte_stream.ReceiveBuffer.store b data skip first count = ok r ∧
      r.head = b.head ∧ r.base = b.base ∧ r.right_edge = b.right_edge ∧ r.readable_len = b.readable_len ∧
      ∀ j, j < N.val → cell r j = stored b data.val skip.val first.val count.val j := by
  unfold byte_stream.ReceiveBuffer.store
  exact store_loop_spec b hh data skip first count hb hd _ b 0#usize rfl (by simp) rfl rfl rfl rfl (by
    intro j hj
    unfold stored
    rw [ite_eq_right (by simp)])

/-- `cell` reads only the bytes, the held flags and the head. -/
theorem cell_ready (b : byte_stream.ReceiveBuffer N) (r : Usize) (j : Nat) :
    cell { b with readable_len := r } j = cell b j := rfl

theorem view_ready (b : byte_stream.ReceiveBuffer N) (r : Usize) :
    view { b with readable_len := r } = view b := rfl

theorem advance_loop_spec (b : byte_stream.ReceiveBuffer N) (hh : b.head.val ≤ N.val) :
    ∀ (m : Nat) (r : Usize), N.val - r.val = m → r.val ≤ N.val → (∀ j, j < r.val → ∃ x, cell b j = some x) →
      ∃ e : Usize, byte_stream.ReceiveBuffer.advance_loop { b with readable_len := r } =
        ok (b.bytes, b.held, b.head, b.base, b.right_edge, e) ∧
        e.val = (ByteStream.ReceiveBuffer.leadingRun (view b).slots).length := by
  intro m
  induction m with
  | zero =>
    intro r hm hle hsome
    have hrN : r.val = N.val := by omega
    unfold byte_stream.ReceiveBuffer.advance_loop
    rw [loop]
    have hn : ¬ r < N := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [byte_stream.ReceiveBuffer.advance_loop.body, hn, ↓reduceIte, bind_ok]
    refine ⟨r, rfl, ?_⟩
    symm
    apply ReceiveBufferFacts.leadingRun_length_eq
    · rw [← ByteStream.ReceiveBuffer.capacity, view_capacity]; omega
    · intro j hj
      obtain ⟨x, hx⟩ := hsome j hj
      exact ⟨x, by rw [view_slot, ite_eq_left (by omega), hx]⟩
    · intro h
      rw [← ByteStream.ReceiveBuffer.capacity, view_capacity] at h
      omega
  | succ m ih =>
    intro r hm hle hsome
    have hlt : r.val < N.val := by omega
    have hlt' : r < N := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨place, hp, hpv⟩ := slot_spec { b with readable_len := r } hh r
    have hpl : place.val < N.val := by rw [hpv]; exact ReceiveBufferFacts.pos_lt hlt
    have hcellr : cell b r.val =
        if b.held.val.getD place.val false then some (conv (b.bytes.val.getD place.val 0#u8)) else none := by
      simp only [cell, hpv]
    by_cases hheld : b.held.val.getD place.val false = true
    · obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hr1v
      have hbody : byte_stream.ReceiveBuffer.advance_loop.body { b with readable_len := r } =
          ok (ControlFlow.cont { b with readable_len := r1 }) := by
        simp only [byte_stream.ReceiveBuffer.advance_loop.body, hlt', ↓reduceIte, hp, bind_ok,
          index_ok b.held place hpl false, hheld, hr1]
      obtain ⟨e, he, hev⟩ := ih r1 (by omega) (by omega) (by
        intro j hj
        by_cases hjr : j = r.val
        · subst hjr; rw [hcellr, hheld]; exact ⟨_, rfl⟩
        · exact hsome j (by omega))
      refine ⟨e, ?_, hev⟩
      unfold byte_stream.ReceiveBuffer.advance_loop at he ⊢
      rw [loop]
      simp only [hbody, bind_ok]
      exact he
    · have hheld' : b.held.val.getD place.val false = false := by simpa using hheld
      have hbody : byte_stream.ReceiveBuffer.advance_loop.body { b with readable_len := r } =
          ok (ControlFlow.done (b.bytes, b.held, b.head, b.base, b.right_edge, r)) := by
        simp only [byte_stream.ReceiveBuffer.advance_loop.body, hlt', ↓reduceIte, hp, bind_ok,
          index_ok b.held place hpl false, hheld', Bool.false_eq_true]
      refine ⟨r, ?_, ?_⟩
      · unfold byte_stream.ReceiveBuffer.advance_loop
        rw [loop]
        simp only [hbody, bind_ok]
      symm
      apply ReceiveBufferFacts.leadingRun_length_eq
      · rw [← ByteStream.ReceiveBuffer.capacity, view_capacity]; omega
      · intro j hj
        obtain ⟨x, hx⟩ := hsome j hj
        exact ⟨x, by rw [view_slot, ite_eq_left (by omega), hx]⟩
      · intro _
        rw [view_slot, ite_eq_left hlt, hcellr]
        rw [hheld']; rfl

theorem advance_spec (b : byte_stream.ReceiveBuffer N) (hh : b.head.val ≤ N.val) (hr : b.readable_len.val ≤ N.val)
    (hsome : ∀ j, j < b.readable_len.val → ∃ x, cell b j = some x) :
    ∃ e : Usize, byte_stream.ReceiveBuffer.advance b = ok { b with readable_len := e } ∧
      e.val = (view b).readableLength := by
  obtain ⟨e, he, hev⟩ := advance_loop_spec b hh _ b.readable_len rfl hr hsome
  refine ⟨e, ?_, hev⟩
  unfold byte_stream.ReceiveBuffer.advance
  have hb : ({ b with readable_len := b.readable_len } : byte_stream.ReceiveBuffer N) = b := rfl
  rw [hb] at he
  simp only [he, bind_ok]
  rfl

/-! ## Inserting a segment -/

/-- The code's segment argument, the offset and the bytes, as the spec's. -/
def segment (offset : U64) (data : Slice U8) : ByteStream.OffsetData UInt8 := ⟨offset.val, data.val.map conv⟩

/-- The code's choices as the spec's. -/
def choice (c : byte_stream.Choice) : ByteStream.ReceiveBuffer.Choice :=
  ⟨match c.conflict with
    | .KeepFirst => .keepFirst
    | .Refuse => .refuse,
   match c.overflow with
    | .Trim => .trim
    | .Refuse => .refuse⟩

/-- The code's refusal as the spec's. -/
def refusal : byte_stream.Refusal → ByteStream.ReceiveBuffer.Refusal
  | .Overflow => .overflow
  | .Conflict => .conflict

/-- The refusal the code returned, if any. -/
def outcome : core.result.Result Unit byte_stream.Refusal → Option byte_stream.Refusal
  | .Ok _ => none
  | .Err e => some e

theorem rb_ext {x y : ByteStream.ReceiveBuffer UInt8} (hb : x.base = y.base) (hs : x.slots = y.slots) : x = y := by
  cases x; cases y; simp_all

theorem segment_length (offset : U64) (data : Slice U8) : (segment offset data).data.length = data.length := by
  simp [segment]

/-- Slot `j` after the store is the spec's: held bytes stay, empty slots take
the segment's byte. -/
theorem stored_eq (b : byte_stream.ReceiveBuffer N) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val N.val offset.val data.length) (j : Nat) (hj : j < N.val) :
    stored b data.val s.val f.val k.val j =
      match cell b j with
      | some x => some x
      | none => (segment offset data).get (b.base.val + j) := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val N.val offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val N.val j hj
  rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
  simp only at hg
  unfold stored
  rw [hg]
  by_cases hin : f.val ≤ j ∧ j < f.val + k.val
  · rw [ite_eq_left hin, ite_eq_left hin]
    have hlt : s.val + (j - f.val) < data.length := by omega
    have hd : (segment offset data).data[s.val + (j - f.val)]? = some (conv (data.val.getD (s.val + (j - f.val)) 0#u8)) := by
      simp only [segment, List.getElem?_map, getD_eq _ _ _ hlt, List.getElem?_eq_getElem hlt, Option.map_some]
    rw [hd]
  · rw [ite_eq_right hin, ite_eq_right hin]
    cases cell b j <;> rfl

/-- Storing and moving the frontier is the spec's `store`. -/
theorem commit_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val N.val offset.val data.length) :
    ∃ b1 b2, byte_stream.ReceiveBuffer.store b data s f k = ok b1 ∧ byte_stream.ReceiveBuffer.advance b1 = ok b2 ∧
      Valid b2 ∧ view b2 = (view b).store (segment offset data) := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val N.val offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  obtain ⟨b1, hst, hhead, hbase, hedge, hready, hcells⟩ := store_spec b (head_le b hv) data s f k hbd.1 hbd.2
  have hview1 : view b1 = (view b).store (segment offset data) := by
    apply rb_ext (by simp only [view_base, hbase]; rfl)
    apply List.ext_getElem?
    intro j
    rw [view_slot, ByteStream.ReceiveBuffer.slots_store, view_slot]
    by_cases hj : j < N.val
    · rw [ite_eq_left hj, ite_eq_left hj, Option.map_some, hcells j hj, stored_eq b offset data s f k ho j hj]
      cases cell b j <;> rfl
    · rw [ite_eq_right hj, ite_eq_right hj]
      rfl
  have hsome : ∀ j, j < b1.readable_len.val → ∃ x, cell b1 j = some x := by
    intro j hj
    rw [hready] at hj
    have hjN : j < N.val := by have := ready_le b hv; omega
    obtain ⟨x, hx⟩ := cell_of_lt_ready b hv j hj
    refine ⟨x, ?_⟩
    rw [hcells j hjN]
    unfold stored
    split
    · rw [hx]
    · exact hx
  obtain ⟨e, had, hev⟩ := advance_spec b1 (by rw [hhead]; exact head_le b hv)
    (by rw [hready]; exact ready_le b hv) hsome
  refine ⟨b1, _, hst, had, ⟨?_, ?_, ?_⟩, by rw [view_ready, hview1]⟩
  · show HeadOk N.val b1.head.val
    rw [hhead]; exact hv.head
  · show b1.right_edge.val = b1.base.val + N.val
    rw [hedge, hbase]; exact hv.edge
  · show e.val = (view { b1 with readable_len := e }).readableLength
    rw [view_ready]; exact hev

open Classical in
/-- The code's conflict question is the spec's `Conflicts`. -/
theorem conflicts_iff_differs (b : byte_stream.ReceiveBuffer N) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val N.val offset.val data.length) :
    (view b).Conflicts (segment offset data) ↔ ∃ i, i < k.val ∧ Differs b data.val s.val f.val i := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val N.val offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  rw [ReceiveBufferFacts.conflicts_iff_slots, view_base]
  constructor
  · rintro ⟨j, x, y, hjs, hjg, hne⟩
    rw [view_slot] at hjs
    split at hjs
    · rename_i hj
      simp only [Option.some.injEq] at hjs
      have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val N.val j hj
      rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
      simp only at hg
      rw [hg] at hjg
      split at hjg
      · rename_i hin
        have hlt : s.val + (j - f.val) < data.length := by omega
        simp only [segment, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
          Option.some.injEq] at hjg
        refine ⟨j - f.val, by omega, x, by rw [show f.val + (j - f.val) = j by omega, hjs], ?_⟩
        rw [getD_eq _ _ _ hlt, hjg]
        exact hne
      · cases hjg
    · cases hjs
  · rintro ⟨i, hi, x, hx, hne⟩
    have hj : f.val + i < N.val := by omega
    have hlt : s.val + i < data.length := by omega
    refine ⟨f.val + i, x, conv (data.val.getD (s.val + i) 0#u8), ?_, ?_, hne⟩
    · rw [view_slot, ite_eq_left hj, hx]
    · have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val N.val (f.val + i) hj
      rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
      simp only at hg
      rw [hg, ite_eq_left (by omega), show f.val + i - f.val = i by omega]
      simp only [segment, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, getD_eq _ _ _ hlt]

theorem overflows_iff_view (b : byte_stream.ReceiveBuffer N) (offset : U64) (data : Slice U8) :
    (view b).Overflows (segment offset data) ↔
      data.length ≠ 0 ∧ b.base.val + N.val < offset.val + data.length := by
  rw [ReceiveBufferFacts.overflows_iff_length, segment_length, view_capacity, view_base]
  rfl

theorem insert_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (c : byte_stream.Choice) (offset : U64)
    (data : Slice U8) :
    ∃ r b', byte_stream.ReceiveBuffer.insert b c offset data = ok (r, b') ∧ Valid b' ∧
      match (view b).insert (choice c) (segment offset data) with
      | .ok v => outcome r = none ∧ view b' = v
      | .error e => (outcome r).map refusal = some e ∧ view b' = view b := by
  have hlenv : (UScalar.cast .U64 (Slice.len data)).val = data.length := by rw [wide, Slice.len_val]
  obtain ⟨s, f, k, ho, hov⟩ := overlap_spec b hv offset (UScalar.cast .U64 (Slice.len data))
    (by rw [hlenv]; exact data.property)
  rw [hlenv] at hov
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val N.val offset.val data.length
  rw [← hov] at hbd
  simp only at hbd
  obtain ⟨b1, b2, hst, had, hv2, hview2⟩ := commit_spec b hv offset data s f k hov
  have hconf := conflicts_spec b (head_le b hv) data s f k hbd.1 hbd.2
  have hover := overflows_spec b hv offset (UScalar.cast .U64 (Slice.len data))
  rw [hlenv] at hover
  have hciff := conflicts_iff_differs b offset data s f k hov
  have hoiff := overflows_iff_view b offset data
  unfold byte_stream.ReceiveBuffer.insert ByteStream.ReceiveBuffer.insert
  simp only [lift, bind_ok]
  obtain ⟨cc, co⟩ := c
  cases co <;> cases cc
  · -- trim, keepFirst
    simp only [ho, bind_ok, choice]
    simp only [uncurry_apply_pair]
    simp only [hst, had, bind_ok]
    refine ⟨_, _, rfl, hv2, ?_⟩
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    exact ⟨rfl, hview2⟩
  · -- trim, refuse
    simp only [ho, bind_ok, choice]
    simp only [uncurry_apply_pair]
    simp only [hconf, bind_ok]
    by_cases hC : ∃ i, i < k.val ∧ Differs b data.val s.val f.val i
    · simp only [hC, decide_true, ↓reduceIte]
      refine ⟨_, _, rfl, hv, ?_⟩
      simp only [reduceCtorEq, false_and, ↓reduceIte, true_and, hciff.mpr hC]
      simp [outcome, refusal]
    · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte, hst, had, bind_ok]
      refine ⟨_, _, rfl, hv2, ?_⟩
      simp only [reduceCtorEq, false_and, ↓reduceIte, true_and, show ¬ (view b).Conflicts (segment offset data)
        from fun h => hC (hciff.mp h)]
      exact ⟨rfl, hview2⟩
  · -- refuse, keepFirst
    simp only [hover, bind_ok, choice]
    by_cases hO : data.length ≠ 0 ∧ b.base.val + N.val < offset.val + data.length
    · simp only [decide_eq_true hO, ↓reduceIte]
      refine ⟨_, _, rfl, hv, ?_⟩
      simp only [true_and, hoiff.mpr hO, ↓reduceIte]
      simp [outcome, refusal]
    · simp only [decide_eq_false hO, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
      simp only [uncurry_apply_pair]
      simp only [hst, had, bind_ok]
      refine ⟨_, _, rfl, hv2, ?_⟩
      simp only [true_and, show ¬ (view b).Overflows (segment offset data) from fun h => hO (hoiff.mp h),
        ↓reduceIte, reduceCtorEq, false_and]
      exact ⟨rfl, hview2⟩
  · -- refuse, refuse
    simp only [hover, bind_ok, choice]
    by_cases hO : data.length ≠ 0 ∧ b.base.val + N.val < offset.val + data.length
    · simp only [decide_eq_true hO, ↓reduceIte]
      refine ⟨_, _, rfl, hv, ?_⟩
      simp only [true_and, hoiff.mpr hO, ↓reduceIte]
      simp [outcome, refusal]
    · simp only [decide_eq_false hO, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
      simp only [uncurry_apply_pair]
      simp only [hconf, bind_ok]
      have hnO : ¬ (view b).Overflows (segment offset data) := fun h => hO (hoiff.mp h)
      by_cases hC : ∃ i, i < k.val ∧ Differs b data.val s.val f.val i
      · simp only [hC, decide_true, ↓reduceIte]
        refine ⟨_, _, rfl, hv, ?_⟩
        simp only [true_and, hnO, hciff.mpr hC, ↓reduceIte]
        simp [outcome, refusal]
      · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte, hst, had, bind_ok]
        refine ⟨_, _, rfl, hv2, ?_⟩
        simp only [true_and, hnO, show ¬ (view b).Conflicts (segment offset data) from fun h => hC (hciff.mp h),
          ↓reduceIte]
        exact ⟨rfl, hview2⟩

/-! ## Reading and taking -/

/-- How many bytes a read of `n` covers: `min n readable_len`. -/
theorem count_spec (b : byte_stream.ReceiveBuffer N) (n : U64) :
    ∃ c : Usize, (if n < UScalar.cast .U64 b.readable_len then ok (UScalar.cast .Usize n) else ok b.readable_len) =
      ok c ∧ c.val = min n.val b.readable_len.val := by
  split
  · rename_i h
    have hlt : n.val < b.readable_len.val := by have := (UScalar.lt_equiv _ _).mp h; rw [wide] at this; exact this
    refine ⟨_, rfl, ?_⟩
    rw [narrow n (by have := b.readable_len.hBounds; scalar_tac)]
    omega
  · rename_i h
    have hge : b.readable_len.val ≤ n.val := by
      have : ¬ n.val < (UScalar.cast .U64 b.readable_len).val := fun h2 => h ((UScalar.lt_equiv _ _).mpr h2)
      rw [wide] at this; omega
    exact ⟨_, rfl, by omega⟩

theorem cell_some_eq (b : byte_stream.ReceiveBuffer N) (j : Nat) (x : UInt8) (h : cell b j = some x) :
    x = conv (b.bytes.val.getD (pos N.val b.head.val j) 0#u8) := by
  unfold cell at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- The first `k` readable bytes are the bytes in the ring slots from the head
on. -/
theorem run_take (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (k : Nat) (hk : k ≤ b.readable_len.val) :
    (ByteStream.ReceiveBuffer.leadingRun (view b).slots).take k =
      (List.range k).map fun j => conv (b.bytes.val.getD (pos N.val b.head.val j) 0#u8) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_map]
  by_cases hj : j < k
  · rw [ite_eq_left hj, List.getElem?_range hj, Option.map_some]
    have hlt : j < (ByteStream.ReceiveBuffer.leadingRun (view b).slots).length := by
      rw [← ReceiveBufferFacts.readableLength_eq, ← hv.ready]; omega
    have h := ReceiveBufferFacts.getElem?_of_lt_leadingRun (view b).slots j hlt
    obtain ⟨x, hx⟩ := cell_of_lt_ready b hv j (by omega)
    rw [view_slot, ite_eq_left (by have := ready_le b hv; omega), hx] at h
    simp only [Option.some.injEq] at h
    rw [List.getElem?_eq_getElem hlt, ← h, cell_some_eq b j x hx]
  · rw [ite_eq_right hj, List.getElem?_eq_none (by simp; omega)]
    rfl

theorem slice_eq_range (l : List U8) (start stop : Nat) (h1 : start ≤ stop) (h2 : stop ≤ l.length) :
    l.slice start stop = (List.range (stop - start)).map fun j => l.getD (start + j) 0#u8 := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases hj : j < stop - start
  · rw [List.getElem?_range hj, List.getElem?_slice _ _ _ _ ⟨h2, by omega⟩, Option.map_some,
      List.getElem?_eq_getElem (by omega), getD_eq _ _ _ (by omega)]
  · have h3 : (List.range (stop - start))[j]? = none := List.getElem?_eq_none (by simp; omega)
    have h4 : (l.slice start stop)[j]? = none := List.getElem?_eq_none (by rw [List.slice_length]; omega)
    rw [h3, h4]
    rfl

theorem readable_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (n : U64) :
    ∃ x y, byte_stream.ReceiveBuffer.readable b n = ok (x, y) ∧
      (x.val ++ y.val).map conv = ((view b).take n.val).1 := by
  rw [ReceiveBufferFacts.take_fst, ← hv.ready]
  obtain ⟨c, hc, hcv⟩ := count_spec b n
  rw [← hcv, run_take b hv c.val (by omega)]
  have hr := ready_le b hv
  have hh := head_le b hv
  have hbl : b.bytes.val.length = N.val := b.bytes.property
  unfold byte_stream.ReceiveBuffer.readable
  simp only [lift, bind_ok, hc]
  obtain ⟨room, hroom, hroomv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.head) hh)
  simp only [hroom, bind_ok]
  split
  · rename_i hle
    have hcr : c.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := b.head) (y := c) (by scalar_tac))
    obtain ⟨x, hx, hxv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := b.head, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    obtain ⟨y, hy, hyv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := 0#usize, «end» := 0#usize } ((UScalar.le_equiv _ _).mpr (le_refl _))
      ((UScalar.le_equiv _ _).mpr (by simp)))
    refine ⟨x, y, by simp only [he, hx, hy, bind_ok], ?_⟩
    simp only at hxv hyv
    rw [hxv, hyv, slice_eq_range _ _ _ (by omega) (by omega), slice_eq_range _ _ _ (le_refl _) (by simp)]
    simp only [Nat.sub_self, List.range_zero, List.map_nil, List.append_nil, List.map_map]
    rw [show e.val - b.head.val = c.val by omega]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [Function.comp, pos]
    rw [ite_eq_left (by omega)]
  · rename_i hle
    have hcr : room.val < c.val := by
      have : ¬ c.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    obtain ⟨x, hx, hxv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := b.head, «end» := N } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (le_refl _)))
    obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := c) (y := room) (by omega))
    obtain ⟨y, hy, hyv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := 0#usize, «end» := d } ((UScalar.le_equiv _ _).mpr (by simp))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    refine ⟨x, y, by simp only [hx, hd, hy, bind_ok], ?_⟩
    simp only at hxv hyv
    rw [hxv, hyv, slice_eq_range _ _ _ (by omega) (by omega), slice_eq_range _ _ _ (by simp) (by simp; omega)]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hj1 : j < room.val
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range (by omega),
        List.getElem?_range (by omega)]
      simp only [Option.map_some, pos]
      rw [ite_eq_left (by omega)]
    · by_cases hj2 : j < c.val
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map, List.getElem?_range (by simp; omega),
          List.getElem?_range hj2]
        simp only [Option.map_some, List.length_map, List.length_range, pos]
        rw [ite_eq_right (by omega)]
        congr 3
        simp only [show (0#usize).val = 0 from rfl]
        omega
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        rfl

theorem skip_loop_spec (bytes : Array U8 N) (held : Array Bool N) (head : Usize) (hh : head.val ≤ N.val)
    (base edge : U64) (ready cnt : Usize) (hc : cnt.val ≤ N.val) :
    ∀ (m : Nat) (h' : Array Bool N) (k : Usize), cnt.val - k.val = m → k.val ≤ cnt.val →
      (∀ j, j < N.val → h'.val.getD (pos N.val head.val j) false =
        if j < k.val then false else held.val.getD (pos N.val head.val j) false) →
      ∃ r, byte_stream.ReceiveBuffer.skip_loop bytes h' head base edge ready cnt k = ok r ∧
        ∀ j, j < N.val → r.val.getD (pos N.val head.val j) false =
          if j < cnt.val then false else held.val.getD (pos N.val head.val j) false := by
  intro m
  induction m with
  | zero =>
    intro h' k hk hle hinv
    unfold byte_stream.ReceiveBuffer.skip_loop
    rw [loop]
    have hn : ¬ k < cnt := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [byte_stream.ReceiveBuffer.skip_loop.body, hn, ↓reduceIte, bind_ok]
    have hkc : k.val = cnt.val := by omega
    exact ⟨h', rfl, fun j hj => by rw [hinv j hj, hkc]⟩
  | succ m ih =>
    intro h' k hk hle hinv
    have hlt : k.val < cnt.val := by omega
    have hlt' : k < cnt := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨place, hp, hpv⟩ := slot_spec
      ({ bytes := bytes, held := h', head := head, base := base, right_edge := edge, readable_len := ready } :
        byte_stream.ReceiveBuffer N) hh k
    have hpl : place.val < N.val := by rw [hpv]; exact ReceiveBufferFacts.pos_lt (by omega)
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hk1v
    have hbody : byte_stream.ReceiveBuffer.skip_loop.body bytes head base edge ready cnt h' k =
        ok (ControlFlow.cont (h'.set place false, k1)) := by
      simp only [byte_stream.ReceiveBuffer.skip_loop.body, hlt', ↓reduceIte, hp, update_ok h' place hpl, hk1,
        bind_ok]
    have hhl : place.val < h'.val.length := by rw [h'.property]; exact hpl
    obtain ⟨r, hr, hrv⟩ := ih (h'.set place false) k1 (by omega) (by omega) (by
      intro j hj
      rw [Array.set_val_eq, getD_set _ _ _ _ _ hhl]
      by_cases hjk : j = k.val
      · subst hjk
        rw [ite_eq_left (by rw [hpv]), ite_eq_left (by omega)]
      · have hne : place.val ≠ pos N.val head.val j := by
          rw [hpv]; intro h; exact hjk (ReceiveBufferFacts.pos_inj hj (by omega) h.symm)
        rw [ite_eq_right hne, hinv j hj]
        by_cases hjl : j < k.val
        · rw [ite_eq_left hjl, ite_eq_left (by omega)]
        · rw [ite_eq_right hjl, ite_eq_right (by omega)])
    refine ⟨r, ?_, hrv⟩
    unfold byte_stream.ReceiveBuffer.skip_loop at hr ⊢
    rw [loop]
    simp only [hbody, bind_ok]
    exact hr

theorem skip_spec (b : byte_stream.ReceiveBuffer N) (hv : Valid b) (n : U64)
    (fits : b.right_edge.val + min n.val b.readable_len.val ≤ U64.max) :
    ∃ b', byte_stream.ReceiveBuffer.skip b n = ok b' ∧ Valid b' ∧ view b' = ((view b).take n.val).2 := by
  have hr := ready_le b hv
  have hh := head_le b hv
  have he := hv.edge
  obtain ⟨c, hc, hcv⟩ := count_spec b n
  have hcN : c.val ≤ N.val := by omega
  obtain ⟨e2, he2, he2v⟩ := ok_of_spec (U64.add_spec (x := b.right_edge) (y := UScalar.cast .U64 c)
    (by rw [wide, hcv]; exact fits))
  rw [wide] at he2v
  obtain ⟨a, ha, hav⟩ := skip_loop_spec b.bytes b.held b.head hh b.base e2 b.readable_len c hcN _ b.held 0#usize
    rfl (by simp) (fun j _ => by simp)
  obtain ⟨h3, hs3, hs3v⟩ := slot_spec { b with held := a, right_edge := e2 } hh c
  obtain ⟨b5, hb5, hb5v⟩ := ok_of_spec (U64.add_spec (x := b.base) (y := UScalar.cast .U64 c)
    (by rw [wide]; omega))
  rw [wide] at hb5v
  obtain ⟨r6, hr6, hr6v, _⟩ := ok_of_spec (Usize.sub_spec (x := b.readable_len) (y := c) (by omega))
  unfold byte_stream.ReceiveBuffer.skip
  simp only [lift, bind_ok, hc, he2, ha, hs3, hb5, hr6]
  refine ⟨_, rfl, ?_⟩
  have hview : view { b with held := a, head := h3, base := b5, right_edge := e2, readable_len := r6 } =
      ((view b).take n.val).2 := by
    rw [ReceiveBufferFacts.take_snd, ← hv.ready, ← hcv]
    apply rb_ext (by simp only [view, hb5v])
    apply List.ext_getElem?
    intro j
    rw [view_slot]
    have hdl : ((view b).slots.drop c.val).length = N.val - c.val := by
      rw [List.length_drop, ← ByteStream.ReceiveBuffer.capacity, view_capacity]
    by_cases hj : j < N.val
    · rw [ite_eq_left hj]
      have hcell : cell { b with held := a, head := h3, base := b5, right_edge := e2, readable_len := r6 } j =
          cell b (if c.val + j < N.val then c.val + j else c.val + j - N.val) ∨ c.val + j ≥ N.val := by
        by_cases hw : c.val + j < N.val
        · left
          simp only [cell, hs3v, ReceiveBufferFacts.pos_pos hv.head hcN hj, hw, ↓reduceIte]
          rw [hav _ hw, ite_eq_right (show ¬ (c.val + j < c.val) by omega)]
        · right; omega
      by_cases hw : c.val + j < N.val
      · rw [List.getElem?_append_left (by omega), List.getElem?_drop, view_slot, ite_eq_left hw]
        rcases hcell with hcell | hcell
        · rw [hcell, ite_eq_left hw]
        · omega
      · rw [List.getElem?_append_right (by omega), hdl, List.getElem?_replicate, ite_eq_left (by omega)]
        simp only [cell, hs3v, ReceiveBufferFacts.pos_pos hv.head hcN hj, hw, ↓reduceIte]
        rw [hav (c.val + j - N.val) (by omega), ite_eq_left (show c.val + j - N.val < c.val by omega)]
        rfl
    · rw [ite_eq_right hj, List.getElem?_eq_none]
      rw [List.length_append, hdl, List.length_replicate]
      omega
  refine ⟨⟨?_, ?_, ?_⟩, hview⟩
  · show HeadOk N.val h3.val
    rw [hs3v]; exact ReceiveBufferFacts.headOk_pos hv.head hcN
  · show e2.val = b5.val + N.val
    omega
  · show r6.val = _
    rw [hview, ReceiveBufferFacts.readableLength_take, ← hv.ready, hr6v]
    omega

/-- A skip that returns stayed within the right edge's range. -/
theorem skip_fits (b : byte_stream.ReceiveBuffer N) (n : U64) (r : byte_stream.ReceiveBuffer N)
    (h : byte_stream.ReceiveBuffer.skip b n = ok r) :
    b.right_edge.val + min n.val b.readable_len.val ≤ U64.max := by
  obtain ⟨c, hc, hcv⟩ := count_spec b n
  unfold byte_stream.ReceiveBuffer.skip at h
  simp only [lift, bind_ok, hc] at h
  obtain ⟨e2, he2, _⟩ := bind_ok_inv h
  have := add_ok_bound he2
  rw [wide, hcv] at this
  exact this

/-! ## Derived functions -/

theorem on_conflict_clone_spec (c : byte_stream.OnConflict) :
    byte_stream.OnConflict.Insts.CoreCloneClone.clone c = ok c := rfl

theorem on_conflict_eq_spec (a c : byte_stream.OnConflict) :
    byte_stream.OnConflict.Insts.CoreCmpPartialEqOnConflict.eq a c = ok (decide ((choice ⟨a, .Trim⟩).conflict = (choice ⟨c, .Trim⟩).conflict)) := by
  unfold byte_stream.OnConflict.Insts.CoreCmpPartialEqOnConflict.eq
  cases a <;> cases c <;> simp [choice, byte_stream.OnConflict.read_discriminant]

theorem on_overflow_clone_spec (o : byte_stream.OnOverflow) :
    byte_stream.OnOverflow.Insts.CoreCloneClone.clone o = ok o := rfl

theorem on_overflow_eq_spec (a o : byte_stream.OnOverflow) :
    byte_stream.OnOverflow.Insts.CoreCmpPartialEqOnOverflow.eq a o = ok (decide ((choice ⟨.KeepFirst, a⟩).overflow = (choice ⟨.KeepFirst, o⟩).overflow)) := by
  unfold byte_stream.OnOverflow.Insts.CoreCmpPartialEqOnOverflow.eq
  cases a <;> cases o <;> simp [choice, byte_stream.OnOverflow.read_discriminant]

theorem choice_clone_spec (c : byte_stream.Choice) : byte_stream.Choice.Insts.CoreCloneClone.clone c = ok c := rfl

theorem choice_eq_spec (a c : byte_stream.Choice) :
    byte_stream.Choice.Insts.CoreCmpPartialEqChoice.eq a c = ok (decide (choice a = choice c)) := by
  obtain ⟨ac, ao⟩ := a
  obtain ⟨cc, co⟩ := c
  unfold byte_stream.Choice.Insts.CoreCmpPartialEqChoice.eq
  rw [on_conflict_eq_spec]
  cases ac <;> cases cc <;> cases ao <;> cases co <;> simp [choice, on_overflow_eq_spec]

theorem choice_assert_fields_are_eq_spec (c : byte_stream.Choice) :
    byte_stream.Choice.Insts.CoreCmpEq.assert_fields_are_eq c = ok () := rfl

theorem refusal_clone_spec (r : byte_stream.Refusal) : byte_stream.Refusal.Insts.CoreCloneClone.clone r = ok r := rfl

theorem refusal_eq_spec (a r : byte_stream.Refusal) :
    byte_stream.Refusal.Insts.CoreCmpPartialEqRefusal.eq a r = ok (decide (refusal a = refusal r)) := by
  unfold byte_stream.Refusal.Insts.CoreCmpPartialEqRefusal.eq
  cases a <;> cases r <;> simp [refusal, byte_stream.Refusal.read_discriminant]

/-! ## The obligations -/

/-- The translation as a `ByteStream.ReceiveBuffer.Implementation` over
`UInt8`: each operation is the translated function, its numbers converted to
the code's words; a take is `readable` then `skip`. -/
abbrev implementation (N : Usize) : ByteStream.ReceiveBuffer.Implementation UInt8 where
  Machine := byte_stream.ReceiveBuffer N
  Input := U64 × Slice U8
  ChoiceInput := byte_stream.Choice
  RefusalOutput := byte_stream.Refusal
  Output := Slice U8 × Slice U8
  Byte := U8
  capacity := N.val
  bound := 2 ^ 62
  create base := (CreditProofs.word base).bind fun x => Option.ofResult (byte_stream.ReceiveBuffer.new N x)
  insert c s x := (Option.ofResult (byte_stream.ReceiveBuffer.insert s c x.1 x.2)).map fun p => (outcome p.1, p.2)
  take s n := (CreditProofs.word n).bind fun x =>
    (Option.ofResult (byte_stream.ReceiveBuffer.readable s x)).bind fun out =>
      (Option.ofResult (byte_stream.ReceiveBuffer.skip s x)).map fun s' => (out, s')
  frontier s := (Option.ofResult (byte_stream.ReceiveBuffer.frontier s)).map (·.val)
  rightEdge s := (Option.ofResult (byte_stream.ReceiveBuffer.impl.right_edge s)).map (·.val)
  window s := (Option.ofResult (byte_stream.ReceiveBuffer.window s)).map (·.val)
  get s p := (CreditProofs.word p).bind fun x => Option.ofResult (byte_stream.ReceiveBuffer.get s x)
  view := view
  segment x := segment x.1 x.2
  choice := choice
  refusal := refusal
  bytes out := (out.1.val ++ out.2.val).map conv
  byte := conv

theorem ofResult_some {α : Type} {r : Result α} {a : α} (h : Option.ofResult r = some a) : r = ok a := by
  unfold Option.ofResult at h
  split at h
  · rename_i x hx
    simp only [Option.some.injEq] at h
    subst h
    exact Result.match.isOk.mp hx
  · cases h

/-- Every buffer the code reaches is `Valid`. -/
theorem reachable_valid (N : Usize) (s : (implementation N).Machine) (h : (implementation N).Reachable s) :
    Valid s := by
  induction h with
  | create hc =>
    rename_i base s
    cases hw : CreditProofs.word base with
    | none => simp [hw] at hc
    | some x =>
      simp only [hw, Option.bind_some] at hc
      have hok := ofResult_some hc
      have hbound : x.val + N.val ≤ U64.max := by
        have hok' := hok
        unfold byte_stream.ReceiveBuffer.new at hok'
        simp only [lift, bind_ok] at hok'
        obtain ⟨e, he, _⟩ := bind_ok_inv hok'
        have := add_ok_bound he
        rw [wide] at this
        exact this
      obtain ⟨b, hb, hvb, _⟩ := new_spec N x hbound
      rw [hb] at hok
      simp only [Result.ok.injEq] at hok
      rw [← hok]; exact hvb
  | insert hr hi ih =>
    rename_i c s x r s'
    obtain ⟨r0, b', hins, hvb, _⟩ := insert_spec s ih c x.1 x.2
    simp only [hins, CreditProofs.ofResult_ok, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]; exact hvb
  | take hr ht ih =>
    rename_i s n out s'
    cases hw : CreditProofs.word n with
    | none => simp [hw] at ht
    | some x =>
      simp only [hw, Option.bind_some] at ht
      cases hrd : Option.ofResult (byte_stream.ReceiveBuffer.readable s x) with
      | none => simp [hrd] at ht
      | some o =>
        simp only [hrd, Option.bind_some] at ht
        cases hsk : Option.ofResult (byte_stream.ReceiveBuffer.skip s x) with
        | none => simp [hsk] at ht
        | some s2 =>
          simp only [hsk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
          have hok := ofResult_some hsk
          obtain ⟨b', hb', hvb, _⟩ := skip_spec s ih x (skip_fits s x s2 hok)
          rw [hb'] at hok
          simp only [Result.ok.injEq] at hok
          rw [← ht.2, ← hok]; exact hvb

theorem obligations (N : Usize) : ByteStream.ReceiveBuffer.Obligations (implementation N) where
  bound_large := le_refl _
  segments_cover s hstop hlen := by
    simp only [ByteStream.OffsetData.stop] at hstop
    have hoff : s.offset < 2 ^ 64 := by omega
    have hsl : (s.data.map unconv).length ≤ Usize.max := by
      rw [List.length_map]
      unfold ByteStream.ReceiveBuffer.segmentMaximum at hlen
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max_eq, U64.max_eq] <;> omega
    refine ⟨(UScalar.ofNatCore s.offset hoff, Slice.from (s.data.map unconv) hsl), ?_⟩
    show segment _ _ = s
    simp only [segment, Slice.from_val, List.map_map]
    have hid : (conv ∘ unconv) = id := funext conv_unconv
    rw [hid, List.map_id]
    rfl
  choices_cover c := by
    obtain ⟨cc, co⟩ := c
    refine ⟨⟨match cc with | .keepFirst => .KeepFirst | .refuse => .Refuse,
      match co with | .trim => .Trim | .refuse => .Refuse⟩, ?_⟩
    cases cc <;> cases co <;> rfl
  create base h := by
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := base) (by simp only at h; omega)
    obtain ⟨b, hb, _, hview⟩ := new_spec N x (by rw [hxv, U64.max_eq]; simp only at h; omega)
    refine ⟨b, by simp [hx, hb], ?_⟩
    show view b = _
    rw [hview, hxv]
  capacity s _ := view_capacity s
  insert c s x hr _ _ := by
    obtain ⟨r, b', hins, _, hm⟩ := insert_spec s (reachable_valid N s hr) c x.1 x.2
    refine ⟨outcome r, b', by simp [hins], ?_⟩
    split
    · rename_i v heq; rw [heq] at hm; exact hm
    · rename_i e heq; rw [heq] at hm; exact hm
  take s n hr hrange hn := by
    have hv := reachable_valid N s hr
    simp only at hrange hn
    have hfr : (view s).frontier = s.base.val + s.readable_len.val := by
      rw [hv.ready]; rfl
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := n) (by omega)
    obtain ⟨o1, o2, hrd, hbytes⟩ := readable_spec s hv x
    obtain ⟨b', hsk, _, hview⟩ := skip_spec s hv x (by
      rw [hv.edge, U64.max_eq]; omega)
    refine ⟨(o1, o2), b', by simp [hx, hrd, hsk], ?_, ?_⟩
    · show (o1.val ++ o2.val).map conv = _
      rw [hbytes, hxv]
    · show view b' = _
      rw [hview, hxv]
  frontier s hr hrange := by
    have hv := reachable_valid N s hr
    simp only at hrange
    have hfr : (view s).frontier = s.base.val + s.readable_len.val := by
      rw [hv.ready]; rfl
    obtain ⟨f, hf, hfv⟩ := frontier_spec s hv (by rw [U64.max_eq]; omega)
    simp [hf, hfv]
  rightEdge s hr _ := by
    obtain ⟨he, hev⟩ := right_edge_spec s (reachable_valid N s hr)
    simp [he, hev]
  window s hr _ := by
    obtain ⟨w, hw, hwv⟩ := window_spec s (reachable_valid N s hr)
    simp [hw, hwv]
  get s p hr _ hp := by
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := p) (by simp only at hp; omega)
    obtain ⟨o, ho, hov⟩ := get_spec s (reachable_valid N s hr) x
    refine ⟨o, by simp [hx, ho], ?_⟩
    show o.map conv = _
    rw [hov, hxv]

/-- With at least 4096 slots the code meets RFC 9000 section 7.5 under the
span reading, the one this buffer can meet (`ByteStream.ReceiveBuffer.not_meetsCrypto_count`). -/
theorem crypto_obligations (N : Usize) (h : ByteStream.ReceiveBuffer.cryptoMinimum ≤ N.val) :
    ByteStream.ReceiveBuffer.CryptoObligations .span (implementation N) :=
  { obligations N with meetsCrypto := ByteStream.ReceiveBuffer.meetsCrypto_span N.val h }

#print axioms obligations
#print axioms crypto_obligations

end ReceiveBufferProofs
