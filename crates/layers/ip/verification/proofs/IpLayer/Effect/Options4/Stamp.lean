import Ipv4Encode
import IpLayer.Lemmas.Wire

/-! # `options4::stamp`, the one place proofs read it

`stamp` is the originating host's step on a Timestamp option in which nothing is recorded yet (RFC 1122 3.2.1.8 (e)):
it takes the step of RFC 791 (`TimestampStep`), or there is none for any host and any time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip IpLayerWire

set_option autoImplicit false

namespace IpEffect

/-- The Timestamp option at `front.length`, with its pointer, its overflow and flag octet, and its data. -/
def stampAt (front : List U8) (size pointer flags : U8) (data back : List U8) : List U8 :=
  front ++ 68#u8 :: size :: pointer :: flags :: (data ++ back)

private theorem read {n : Usize} {a : Std.Array U8 n} {front rest : List U8} {x : U8} {i : Usize}
    (shape : a.val = front ++ x :: rest) (place : i.val = front.length) : Array.index_usize a i = ok x := by
  simp [Array.index_usize, shape, place]

private theorem write {n : Usize} {a : Std.Array U8 n} {front rest : List U8} {x y : U8} {i : Usize}
    (shape : a.val = front ++ x :: rest) (place : i.val = front.length) :
    ∃ b, Array.update a i y = ok b ∧ b.val = front ++ y :: rest := by
  obtain ⟨b, ran, value⟩ := ok_of_spec (Array.update_spec a i y (by simp [shape, place]))
  exact ⟨b, ran, by rw [value, Array.set_val_eq, shape, place]; simp⟩

private theorem put {a : Std.Array U8 60#usize} {front old rest : List U8} {i j : Usize} (new : Slice U8)
    (shape : a.val = front ++ (old ++ rest)) (place : i.val = front.length) (size : old.length = new.val.length)
    (stop : j.val = i.val + old.length) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) a { start := i, «end» := j } = ok (s, back) ∧
      s.length = new.length ∧ (back new).val = front ++ (new.val ++ rest) := by
  have whole : front.length + (old.length + rest.length) = 60 := by
    rw [← List.length_append, ← List.length_append, ← shape]; simp
  obtain ⟨⟨s, back⟩, ran, value, length, after⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
    a { start := i, «end» := j } (by scalar_tac) (by scalar_tac))
  refine ⟨s, back, ran, by simp only [Slice.length] at length ⊢; omega, ?_⟩
  rw [after, shape, place, Ipv4Encode.setSlice_right _ _ _ (by simp; omega), List.drop_left' size]

/-- The step that the code takes when there is room for a time, and for an address where the flag asks for one. -/
private theorem stepped {flag : Nat} {overflow : BitVec 4} {area area' : Bytes} {me ts : BitVec 32} {pointer : Nat}
    (short : area.length + 4 ≤ 40) (kind : flag = 0 ∨ flag = 1 ∨ flag = 3)
    (room : (if flag = 0 then 4 else 8) ≤ area.length)
    (value : if flag = 0 then area' = overwrite area 0 (natBytes 4 ts.toNat) ∧ pointer = 9
      else if flag = 1 then area' = overwrite area 0 (natBytes 4 me.toNat ++ natBytes 4 ts.toNat) ∧ pointer = 13
      else if be32 area 0 = me.toNat then area' = overwrite area 4 (natBytes 4 ts.toNat) ∧ pointer = 13
      else area' = area ∧ pointer = 5) :
    TimestampStep 5 overflow flag area me ts pointer overflow area' := by
  have : ¬ 5 > area.length + 4 := by split at room <;> omega
  exact ⟨le_refl _, by omega, short, kind, by
    simp only [this, ↓reduceIte, Nat.sub_self, Nat.zero_mod, true_and]
    exact ⟨by omega, value⟩⟩

/-- A time that is no standard value: "the high order bit of the timestamp field is set to one" (RFC 791 3.1). -/
private theorem late (now : U32) : 2 ^ 31 ≤ (now ||| 2147483648#u32).bv.toNat := by
  have : (now ||| 2147483648#u32).bv.toNat = now.val ||| 2147483648 := UScalar.val_or now 2147483648#u32
  rw [this]
  exact Nat.right_le_or

theorem stamp_spec {header : Std.Array U8 60#usize} {at_ : Usize} {front data back : List U8} {size flags : U8}
    (me : Std.Array U8 4#usize) (now : U64) (shape : header.val = stampAt front size 5#u8 flags data back)
    (place : at_.val = front.length) (long : size.val = data.length + 4) (short : data.length + 4 ≤ 40)
    (kind : flags.val % 16 = 0 ∨ flags.val % 16 = 1 ∨ flags.val % 16 = 3) :
    options4.stamp header at_ me now ⦃ r =>
      (r.1 = true ∧ ∃ pointer flags' data' ts, data'.length = data.length ∧
        r.2.val = stampAt front size pointer flags' data' back ∧ flags'.val % 16 = flags.val % 16 ∧
        2 ^ 31 ≤ ts.toNat ∧ TimestampStep 5 (BitVec.ofNat 4 (flags.val / 16)) (flags.val % 16) (wire data)
          (core.num.U32.from_be_bytes me).bv ts pointer.val (BitVec.ofNat 4 (flags'.val / 16)) (wire data')) ∨
      (r.1 = false ∧ ∀ me ts pointer overflow data',
        ¬ TimestampStep 5 (BitVec.ofNat 4 (flags.val / 16)) (flags.val % 16) (wire data) me ts pointer overflow data') ⦄ := by
  have fits : front.length + (data.length + 4 + back.length) = 60 := by
    have := congrArg List.length shape
    simp [stampAt] at this; omega
  have at1 : header.val = (front ++ [68#u8]) ++ size :: 5#u8 :: flags :: (data ++ back) := by simp [shape, stampAt]
  have at3 : header.val = (front ++ [68#u8, size, 5#u8]) ++ flags :: (data ++ back) := by simp [shape, stampAt]
  have low := Ipv4Options.and15 flags
  unfold options4.stamp
  step as ⟨i1, h1⟩
  rw [read at1 (by simp; omega)]
  step as ⟨i3, h3⟩
  rw [read at3 (by simp; omega)]
  simp only [bind_ok, lift]
  split
  · have none : data = [] := List.eq_nil_of_length_eq_zero (by simp_all)
    subst none
    step as ⟨high, value⟩
    have shifted : high.val = flags.val / 16 := by simp [value, Nat.shiftRight_eq_div_pow]
    have small : flags.val / 16 < 16 := by have := flags.hBounds; simp at this; omega
    split
    · rename_i full
      have : flags.val / 16 = 15 := by simp [← shifted, full]
      simp [TimestampStep, this]
    · rename_i room
      have : flags.val / 16 ≠ 15 := fun h => room (UScalar.eq_of_val_eq (by simp [shifted, h]))
      step as ⟨more, sum⟩
      obtain ⟨b, ran, new⟩ := write (y := more) at3 (i := i3) (by simp; omega)
      rw [ran]
      rw [bind_ok, WP.spec_ok]
      refine Or.inl ⟨rfl, 5#u8, more, [], 2 ^ 31, rfl, by simp [new, stampAt], by omega, by decide, ?_⟩
      simp [TimestampStep, sum, kind]
      rw [Nat.add_mod, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : flags.val / 16 + 1 % 16 < 16)]
      omega
  · rename_i some
    have some : data.length ≠ 0 := fun h => some (UScalar.eq_of_val_eq (by simp [long, h]))
    split
    · rename_i zero
      have zero : flags.val % 16 = 0 := by rw [← low, zero]; rfl
      split
      · rename_i less
        have : data.length < 4 := by scalar_tac
        rw [WP.spec_ok]
        refine Or.inr ⟨rfl, fun _ _ _ _ _ => ?_⟩
        simp only [TimestampStep, wire_length, show ¬ 5 > data.length + 4 by omega, zero, ↓reduceIte]
        omega
      · rename_i enough
        have : 4 ≤ data.length := by scalar_tac
        have at4 : header.val = (front ++ [68#u8, size, 5#u8, flags]) ++ (data.take 4 ++ (data.drop 4 ++ back)) := by
          simp [shape, stampAt, ← List.append_assoc (data.take 4)]
        generalize hts : UScalar.cast .U32 now ||| 2147483648#u32 = ts
        have after := late (UScalar.cast .U32 now)
        rw [hts] at after
        step as ⟨i4, h4⟩
        step as ⟨i8, h8⟩
        obtain ⟨old, back1, ran, length, new⟩ := put (i := i4) (j := i8) (core.num.U32.to_be_bytes ts).to_slice at4
          (by simp; omega) (by simp; omega) (by simp; omega)
        simp only [ran, bind_ok]
        step as ⟨_, same⟩
        rw [same]
        step as ⟨i2, h2⟩
        obtain ⟨b, ran, new⟩ := write (a := back1 (core.num.U32.to_be_bytes ts).to_slice) (front := front ++ [68#u8, size])
          (x := 5#u8) (rest := flags :: ((core.num.U32.to_be_bytes ts).val ++ (data.drop 4 ++ back))) (y := 9#u8) (i := i2)
          (by rw [new]; simp) (by simp; omega)
        rw [ran, bind_ok, WP.spec_ok]
        refine Or.inl ⟨rfl, 9#u8, flags, (core.num.U32.to_be_bytes ts).val ++ data.drop 4, ts.bv, by simp; omega,
          by simp [new, stampAt], rfl, after, stepped (by simp; omega) kind (by simp [zero]; omega) ?_⟩
        simp [zero, overwrite, u32_to_be_bytes_wire]
    · rename_i zero
      have zero : flags.val % 16 ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by rw [low, h]; rfl))
      split
      · rename_i less
        have : data.length < 8 := by scalar_tac
        rw [WP.spec_ok]
        refine Or.inr ⟨rfl, fun _ _ _ _ _ => ?_⟩
        simp only [TimestampStep, wire_length, show ¬ 5 > data.length + 4 by omega, zero, ↓reduceIte]
        omega
      · rename_i enough
        have : 8 ≤ data.length := by scalar_tac
        generalize hts : UScalar.cast .U32 now ||| 2147483648#u32 = ts
        have after := late (UScalar.cast .U32 now)
        rw [hts] at after
        have eight : data ++ back = data.take 4 ++ ((data.drop 4).take 4 ++ (data.drop 8 ++ back)) := by
          rw [show data.drop 8 = (data.drop 4).drop 4 by simp]
          simp only [← List.append_assoc, List.take_append_drop]
        split
        · rename_i one
          have one : flags.val % 16 = 1 := by rw [← low, one]; rfl
          step as ⟨i4, h4⟩
          step as ⟨i8, h8⟩
          obtain ⟨old, back1, ran, length, new⟩ := put (a := header) (i := i4) (j := i8) me.to_slice
            (front := front ++ [68#u8, size, 5#u8, flags]) (old := data.take 4)
            (rest := (data.drop 4).take 4 ++ (data.drop 8 ++ back)) (by rw [shape, stampAt, eight]; simp)
            (by simp; omega) (by simp; omega) (by simp; omega)
          simp only [ran, bind_ok]
          step as ⟨_, same⟩
          rw [same]
          step as ⟨i12, h12⟩
          obtain ⟨old, back2, ran, length, new⟩ := put (a := back1 me.to_slice) (i := i8) (j := i12)
            (core.num.U32.to_be_bytes ts).to_slice (front := front ++ 68#u8 :: size :: 5#u8 :: flags :: me.val)
            (old := (data.drop 4).take 4) (rest := data.drop 8 ++ back) (by rw [new]; simp)
            (by simp; omega) (by simp; omega) (by simp; omega)
          simp only [ran, bind_ok]
          step as ⟨_, same⟩
          rw [same]
          step as ⟨i2, h2⟩
          obtain ⟨b, ran, new⟩ := write (a := back2 (core.num.U32.to_be_bytes ts).to_slice)
            (front := front ++ [68#u8, size]) (x := 5#u8) (y := 13#u8) (i := i2)
            (rest := flags :: (me.val ++ ((core.num.U32.to_be_bytes ts).val ++ (data.drop 8 ++ back))))
            (by rw [new]; simp) (by simp; omega)
          rw [ran, bind_ok, WP.spec_ok]
          refine Or.inl ⟨rfl, 13#u8, flags, me.val ++ ((core.num.U32.to_be_bytes ts).val ++ data.drop 8), ts.bv,
            by simp; omega, by simp [new, stampAt], rfl, after,
            stepped (by simp; omega) kind (by simp [one]; omega) ?_⟩
          simp [one, overwrite, u32_to_be_bytes_wire, u32_from_be_bytes_wire]
        · rename_i one
          have one : flags.val % 16 = 3 := by
            have : flags.val % 16 ≠ 1 := fun h => one (UScalar.eq_of_val_eq (by rw [low, h]; rfl))
            omega
          have at4 : header.val = front ++ 68#u8 :: size :: 5#u8 :: flags :: (data ++ back) := shape
          obtain ⟨d0, d1, d2, d3, more, rfl⟩ : ∃ d0 d1 d2 d3 more, data = d0 :: d1 :: d2 :: d3 :: more := by
            match data, this with
            | d0 :: d1 :: d2 :: d3 :: more, _ => exact ⟨_, _, _, _, _, rfl⟩
          step as ⟨i4, h4⟩
          rw [read (front := front ++ [68#u8, size, 5#u8, flags]) (i := i4) (by rw [at4]; simp; exact ⟨rfl, rfl⟩) (by simp; omega)]
          step as ⟨i5, h5⟩
          rw [read (front := front ++ [68#u8, size, 5#u8, flags, d0]) (i := i5) (by rw [at4]; simp; exact ⟨rfl, rfl⟩) (by simp; omega)]
          step as ⟨i6, h6⟩
          rw [read (front := front ++ [68#u8, size, 5#u8, flags, d0, d1]) (i := i6) (by rw [at4]; simp; exact ⟨rfl, rfl⟩)
            (by simp; omega)]
          step as ⟨i7, h7⟩
          rw [read (front := front ++ [68#u8, size, 5#u8, flags, d0, d1, d2]) (i := i7) (by rw [at4]; simp; exact ⟨rfl, rfl⟩)
            (by simp; omega)]
          simp only [bind_ok]
          have first : be32 (wire (d0 :: d1 :: d2 :: d3 :: more)) 0 =
              (core.num.U32.from_be_bytes (Std.Array.make 4#usize [d0, d1, d2, d3])).val := by
            rw [u32_from_be_bytes_val]; rfl
          split
          · rename_i other
            rw [WP.spec_ok]
            refine Or.inl ⟨rfl, 5#u8, flags, _, 2 ^ 31, rfl, shape, rfl, by decide,
              stepped (by simpa using short) kind (by simp [one] at this ⊢; omega) ?_⟩
            have : be32 (wire (d0 :: d1 :: d2 :: d3 :: more)) 0 ≠ (core.num.U32.from_be_bytes me).bv.toNat := by
              rw [first]
              exact fun same => (bne_iff_ne.mp other) (UScalar.eq_of_val_eq same)
            simp only [one, this]
            simp
          · rename_i same
            have same : core.num.U32.from_be_bytes (Std.Array.make 4#usize [d0, d1, d2, d3]) =
                core.num.U32.from_be_bytes me := UScalar.eq_of_val_eq (by simpa using same)
            rw [same] at first
            step as ⟨i8, h8⟩
            step as ⟨i12, h12⟩
            obtain ⟨old, back1, ran, length, new⟩ := put (a := header) (i := i8) (j := i12)
              (core.num.U32.to_be_bytes ts).to_slice (front := front ++ [68#u8, size, 5#u8, flags, d0, d1, d2, d3])
              (old := more.take 4) (rest := more.drop 4 ++ back)
              (by rw [at4]; simp [← List.append_assoc (more.take 4)])
              (by simp; omega) (by simp at this ⊢; omega) (by simp at this ⊢; omega)
            simp only [ran, bind_ok]
            step as ⟨_, copied⟩
            rw [copied]
            step as ⟨i2, h2⟩
            obtain ⟨b, ran, new⟩ := write (a := back1 (core.num.U32.to_be_bytes ts).to_slice)
              (front := front ++ [68#u8, size]) (x := 5#u8) (y := 13#u8) (i := i2)
              (rest := flags :: d0 :: d1 :: d2 :: d3 :: ((core.num.U32.to_be_bytes ts).val ++ (more.drop 4 ++ back)))
              (by rw [new]; simp) (by simp; omega)
            rw [ran, bind_ok, WP.spec_ok]
            refine Or.inl ⟨rfl, 13#u8, flags, d0 :: d1 :: d2 :: d3 :: ((core.num.U32.to_be_bytes ts).val ++ more.drop 4),
              ts.bv, by simp at this ⊢; omega, by simp [new, stampAt], rfl, after,
              stepped (by simpa using short) kind (by simp [one] at this ⊢; omega) ?_⟩
            simp only [one, first]
            simp [overwrite, u32_to_be_bytes_wire]

end IpEffect
