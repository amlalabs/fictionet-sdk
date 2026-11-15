import FictionetProtocols

/-! What the proofs of both integers share: results that are values, counts
that saturate, and bytes written into a slice. -/

open Aeneas Aeneas.Std Result

namespace Feed

/-- Two programs that start with the same step and agree after it are equal. -/
theorem bind_ext {α β : Type} {x : Result α} {f g : α → Result β} (h : ∀ a, f a = g a) :
    Std.bind x f = Std.bind x g := by
  rw [funext h]

/-- A program that meets a specification returns a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

theorem usize_sat_val (x y : Usize) :
    (core.num.Usize.saturating_add x y).val = min Usize.max (x.val + y.val) := by
  have hmax : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [UScalar.max]
  have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
  rw [← UScalar.max_USize_eq]
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

theorem usize_eq {x y : Usize} (h : x.val = y.val) : x = y := by
  scalar_tac

theorem u8_eq {x y : U8} (h : x.val = y.val) : x = y := by
  scalar_tac

theorem u64_eq {x y : U64} (h : x.val = y.val) : x = y := by
  scalar_tac

theorem u8_sat_add_val (x y : U8) :
    (core.num.U8.saturating_add x y).val = min 255 (x.val + y.val) := by
  simp only [core.num.U8.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  have hmax : UScalar.max .U8 = 255 := by simp [U8.max, U8.numBits]
  rw [hmax]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.numBits]
  omega

theorem u8_sat_sub_val (x y : U8) :
    (core.num.U8.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 8 := by scalar_tac
  simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.numBits, UScalar.val] at hx ⊢
  omega

theorem u64_sat_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.numBits, UScalar.val] at hx ⊢
  omega

theorem usize_sat_zero (x : Usize) : core.num.Usize.saturating_add x 0#usize = x := by
  apply usize_eq
  rw [usize_sat_val]
  scalar_tac

theorem usize_zero_sat (x : Usize) : core.num.Usize.saturating_add 0#usize x = x := by
  apply usize_eq
  rw [usize_sat_val]
  scalar_tac

theorem usize_sat_assoc (x y z : Usize) :
    core.num.Usize.saturating_add x (core.num.Usize.saturating_add y z) =
      core.num.Usize.saturating_add (core.num.Usize.saturating_add x y) z := by
  apply usize_eq
  simp only [usize_sat_val]
  omega

/-! ## Writing

Both emitters have a `next`, which gives the next byte to write, and a loop
that puts those bytes into a slice from its start. -/

section Writing

variable {S : Type}

/-- The bytes an emitter in state `p` has left to write: what `next` gives,
call after call, until it gives none and stays as it is. -/
inductive Writes (next : S → Result (Option U8 × S)) : S → List U8 → Prop
  | done {p : S} : next p = ok (none, p) → Writes next p []
  | byte {p p1 : S} {b : U8} {l : List U8} :
    next p = ok (some b, p1) → Writes next p1 l → Writes next p (b :: l)

/-- An emitter has one list of bytes left to write. -/
theorem Writes.unique {next : S → Result (Option U8 × S)} {p : S} {l1 l2 : List U8}
    (h1 : Writes next p l1) (h2 : Writes next p l2) : l1 = l2 := by
  induction h1 generalizing l2 with
  | done hn =>
    cases h2 with
    | done _ => rfl
    | byte hn2 _ => rw [hn] at hn2; simp at hn2
  | byte hn _ ih =>
    cases h2 with
    | done hn2 => rw [hn] at hn2; simp at hn2
    | byte hn2 hw2 =>
      rw [hn] at hn2
      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at hn2
      obtain ⟨ hb, hp ⟩ := hn2
      subst hb hp
      rw [ih hw2]

/-- One turn of the writing loop, the same in both emitters. -/
def writeBody (next : S → Result (Option U8 × S)) (p : S) (out : Slice U8) (written : Usize) :
    Result (ControlFlow (S × Slice U8 × Usize) (S × Slice U8 × Usize)) := do
  let i := Slice.len out
  if written < i
  then
    let (o, p1) ← next p
    match o with
    | none => ok (ControlFlow.done (p1, out, written))
    | some byte =>
      let s ← Slice.update out written byte
      let written1 ← lift (core.num.Usize.saturating_add written 1#usize)
      ok (ControlFlow.cont (p1, s, written1))
  else ok (ControlFlow.done (p, out, written))

/-- The writing loop over `writeBody`. -/
def writeLoop (next : S → Result (Option U8 × S)) (x : S × Slice U8 × Usize) :
    Result (S × Slice U8 × Usize) :=
  loop (fun (x : S × Slice U8 × Usize) => writeBody next x.1 x.2.1 x.2.2) x

theorem writeLoop_done {next : S → Result (Option U8 × S)} {p : S} {out : Slice U8}
    {written : Usize} {y : S × Slice U8 × Usize}
    (h : writeBody next p out written = ok (ControlFlow.done y)) :
    writeLoop next (p, out, written) = ok y := by
  unfold writeLoop
  rw [loop]
  simp [h]

theorem writeLoop_cont {next : S → Result (Option U8 × S)} {p : S} {out : Slice U8}
    {written : Usize} {x : S × Slice U8 × Usize}
    (h : writeBody next p out written = ok (ControlFlow.cont x)) :
    writeLoop next (p, out, written) = writeLoop next x := by
  unfold writeLoop
  rw [loop]
  simp [h]

/-- The writing loop puts the bytes left into the room after what is
written, as many as fit, and leaves the emitter with the others. -/
theorem writeLoop_spec (next : S → Result (Option U8 × S)) (p : S) (out : Slice U8)
    (written : Usize) (l pre room : List U8) (hw : Writes next p l)
    (hout : out.val = pre ++ room) (hpre : pre.length = written.val) :
    ∃ p1 out1 written1,
      writeLoop next (p, out, written) = ok (p1, out1, written1) ∧
      written1.val = written.val + min l.length room.length ∧
      out1.val = pre ++ l.take room.length ++ room.drop l.length ∧
      Writes next p1 (l.drop room.length) := by
  induction room generalizing p out written l pre with
  | nil =>
    have hlen : ¬ written.val < out.val.length := by
      rw [hout]; simp; omega
    have hbody : writeBody next p out written = ok (ControlFlow.done (p, out, written)) := by
      simp [writeBody, hlen]
    refine ⟨ p, out, written, writeLoop_done hbody, by simp, by simpa using hout,
      by simpa using hw ⟩
  | cons r0 room ih =>
    have hlen : written.val < out.val.length := by
      rw [hout]; simp; omega
    have hmax : out.val.length ≤ Usize.max := out.property
    cases hw with
    | done hn =>
      have hbody : writeBody next p out written = ok (ControlFlow.done (p, out, written)) := by
        simp [writeBody, hlen, hn]
      exact ⟨ p, out, written, writeLoop_done hbody, by simp, by simpa using hout,
        Writes.done hn ⟩
    | byte hn hw1 =>
      rename_i p1 b l1
      obtain ⟨ out2, hup, hout2 ⟩ :=
        ok_of_spec (Slice.update_spec out written b (by simpa using hlen))
      have hval : out2.val = (pre ++ [b]) ++ room := by
        rw [hout2, Slice.set_val_eq, hout, ← hpre]
        simp
      have hsat : (core.num.Usize.saturating_add written 1#usize).val = written.val + 1 := by
        rw [usize_sat_val]
        have h1 : (1#usize).val = 1 := by simp
        omega
      have hbody : writeBody next p out written =
          ok (ControlFlow.cont (p1, out2, core.num.Usize.saturating_add written 1#usize)) := by
        simp [writeBody, hlen, hn, hup, lift]
      obtain ⟨ p2, out3, written3, hloop, hw3, hout3, hrest ⟩ :=
        ih p1 out2 (core.num.Usize.saturating_add written 1#usize) l1 (pre ++ [b]) hw1 hval
          (by simp [hsat, hpre])
      refine ⟨ p2, out3, written3, ?_, ?_, ?_, ?_ ⟩
      · rw [writeLoop_cont hbody, hloop]
      · rw [hw3, hsat]
        simp only [List.length_cons]
        omega
      · rw [hout3]
        simp
      · simpa using hrest

end Writing

end Feed
