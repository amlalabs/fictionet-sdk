import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `Message::name_is`, the one place proofs read it

`name_is` compares the name at `at` in the message, following compression
pointers (RFC 1035 section 4.1.4), with our name `nm`, label by label with
`label_is`. The walk spends one unit of fuel per label or pointer, and starts
with as many units as the message has octets. `NameWalk` is that walk, one
constructor per step; `name_is_effect` is the only proof that reads the
function or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- The position a compression pointer names: the low six bits of its first
octet, then its second octet. -/
private theorem pointer_val (tag lo : Std.U8) (hi : Std.Usize)
    (h : hi.val = (UScalar.cast .Usize (tag &&& 63#u8)).val <<< 8 % Usize.size) :
    (hi ||| UScalar.cast .Usize lo).val = tag.val % 64 * 256 + lo.val := by
  have hc : (UScalar.cast .Usize (tag &&& 63#u8)).val = tag.val % 64 := by
    have h1 : (UScalar.cast .Usize (tag &&& 63#u8)).val = (tag &&& 63#u8).val := by scalar_tac
    rw [h1, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod tag.val 6
  have hl : (UScalar.cast .Usize lo).val = lo.val := by scalar_tac
  have hlo := lo.hBounds
  simp only [UScalarTy.numBits] at hlo
  have hsize : 65536 ≤ Usize.size := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
  have hm : tag.val % 64 < 64 := Nat.mod_lt _ (by omega)
  rw [UScalar.val_or, h, hc, hl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.val < 2 ^ 8),
    Nat.shiftLeft_eq]

/-- The walk of `name_is` from `here` in the message (octets `bytes`) and
`mine` in our name, with `fuel` units left. -/
inductive NameWalk (inst : message.Octets B) (self : message.Message B R) (nm : names.Name)
    (bytes : Slice Std.U8) : Std.Usize → Std.Usize → Std.Usize → Bool → Prop
  /-- No fuel left. -/
  | spent {here mine fuel : Std.Usize} (zero : fuel.val = 0) :
      NameWalk inst self nm bytes here mine fuel false
  /-- A compression pointer: the walk goes on where it points. -/
  | pointer {here mine fuel fuel' lowAt target : Std.Usize} {tag lo : Std.U8} {r : Bool}
      (spend : fuel'.val + 1 = fuel.val) (read : message.octet bytes here = ok tag)
      (ptr : 192 ≤ tag.val) (atLow : lowAt.val = here.val + 1)
      (readLow : message.octet bytes lowAt = ok lo)
      (jump : target.val = tag.val % 64 * 256 + lo.val)
      (rest : NameWalk inst self nm bytes target mine fuel' r) :
      NameWalk inst self nm bytes here mine fuel r
  /-- A label that differs from ours. -/
  | differ {here mine fuel : Std.Usize} {tag : Std.U8} (live : 0 < fuel.val)
      (read : message.octet bytes here = ok tag) (label : tag.val < 192)
      (other : message.Message.label_is inst self here nm mine = ok false) :
      NameWalk inst self nm bytes here mine fuel false
  /-- The root label, the same as ours: the names are the same. -/
  | root {here mine fuel : Std.Usize} (live : 0 < fuel.val)
      (read : message.octet bytes here = ok 0#u8)
      (same : message.Message.label_is inst self here nm mine = ok true) :
      NameWalk inst self nm bytes here mine fuel true
  /-- A label of `tag` octets, the same as ours: the walk goes on after it in both. -/
  | next {here mine fuel fuel' here' mine' : Std.Usize} {tag : Std.U8} {r : Bool}
      (spend : fuel'.val + 1 = fuel.val) (read : message.octet bytes here = ok tag)
      (label : tag.val < 192) (nonzero : tag ≠ 0#u8)
      (same : message.Message.label_is inst self here nm mine = ok true)
      (skip : here'.val = here.val + tag.val + 1) (skipMine : mine'.val = mine.val + tag.val + 1)
      (rest : NameWalk inst self nm bytes here' mine' fuel' r) :
      NameWalk inst self nm bytes here mine fuel r

private theorem loop_iff (inst : message.Octets B) (self : message.Message B R)
    (nm : names.Name) (bytes : Slice Std.U8) :
    ∀ (n : Nat) (here mine fuel : Std.Usize), fuel.val = n → ∀ r,
      message.Message.name_is_loop inst self.octets self.question_at self.question_end
          self.records self.answers self.authorities self.additionals nm bytes here mine fuel =
          ok r ↔ NameWalk inst self nm bytes here mine fuel r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro here mine fuel hn r
  unfold message.Message.name_is_loop
  simp only [lift, bind_ok]
  by_cases hf : fuel > 0#usize
  · have hpos : 0 < fuel.val := by scalar_tac
    simp only [hf, ↓reduceIte]
    constructor
    · intro e
      obtain ⟨fuel', hfuel', e⟩ := Library.bind_eq_ok.mp e
      have hsp : fuel'.val + 1 = fuel.val := by have := (usize_sub_iff _ _ _).mp hfuel'; simp at this; omega
      obtain ⟨tag, ht, e⟩ := Library.bind_eq_ok.mp e
      by_cases hp : tag >= 192#u8
      · simp only [hp, ↓reduceIte] at e
        obtain ⟨hi, hhi, e⟩ := Library.bind_eq_ok.mp e
        obtain ⟨lowAt, hla, e⟩ := Library.bind_eq_ok.mp e
        obtain ⟨lo, hlo, e⟩ := Library.bind_eq_ok.mp e
        obtain ⟨hi', hhi', hhiv⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
          (x := UScalar.cast .Usize (tag &&& 63#u8)) (y := 8#i32) (size := UScalar.size .Usize)
          (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [h]) rfl)
        rw [hhi, ok.injEq] at hhi'
        subst hhi'
        have hpv := pointer_val tag lo hi (by simpa using hhiv.1)
        exact .pointer hsp ht (by scalar_tac) (by simpa using (Library.add_iff _ _ _).mp hla) hlo hpv
          ((ih fuel'.val (by omega) _ mine fuel' rfl r).mp e)
      · simp only [hp, ↓reduceIte] at e
        have hlt : tag.val < 192 := by scalar_tac
        obtain ⟨b, hb, e⟩ := Library.bind_eq_ok.mp e
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at e
          subst e
          exact .differ hpos ht hlt hb
        | true =>
          simp only [↓reduceIte] at e
          by_cases hz : tag = 0#u8
          · subst hz
            simp only [↓reduceIte, ok.injEq] at e
            subst e
            exact .root hpos ht hb
          · simp only [hz, ↓reduceIte] at e
            obtain ⟨i6, hi6, e⟩ := Library.bind_eq_ok.mp e
            obtain ⟨here', hh', e⟩ := Library.bind_eq_ok.mp e
            obtain ⟨i8, hi8, e⟩ := Library.bind_eq_ok.mp e
            obtain ⟨mine', hm', e⟩ := Library.bind_eq_ok.mp e
            have v6 := (Library.add_iff _ _ _).mp hi6
            have v8 := (Library.add_iff _ _ _).mp hi8
            have vh := (Library.add_iff _ _ _).mp hh'
            have vm := (Library.add_iff _ _ _).mp hm'
            have hc : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
            exact .next hsp ht hlt hz hb (by rw [vh, v6, hc]; rfl) (by rw [vm, v8, hc]; rfl)
              ((ih fuel'.val (by omega) here' mine' fuel' rfl r).mp e)
    · intro w
      obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (UScalar.sub_spec (x := fuel) (y := 1#usize)
        (by scalar_tac))
      cases w with
      | spent zero => omega
      | @pointer _ _ _ fuel' lowAt target tag lo _ spend read ptr atLow readLow jump rest =>
        have hp : tag >= 192#u8 := by scalar_tac
        obtain ⟨hi, hhi, hhiv⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
          (x := UScalar.cast .Usize (tag &&& 63#u8)) (y := 8#i32) (size := UScalar.size .Usize)
          (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [h]) rfl)
        have htgt : (hi ||| UScalar.cast .Usize lo) = target :=
          UScalar.eq_of_val_eq (by rw [pointer_val tag lo hi (by simpa using hhiv.1), jump])
        rw [Library.bind_eq_ok]
        refine ⟨fuel', (usize_sub_iff _ _ _).mpr (by simp; omega), ?_⟩
        rw [read, bind_ok]
        simp only [hp, ↓reduceIte]
        rw [hhi, bind_ok, Library.bind_eq_ok]
        refine ⟨lowAt, (Library.add_iff _ _ _).mpr (by simpa using atLow), ?_⟩
        rw [readLow, bind_ok, htgt]
        exact (ih fuel'.val (by omega) target mine fuel' rfl r).mpr rest
      | @differ _ _ _ tag live read label other =>
        have hp : ¬ tag >= 192#u8 := by scalar_tac
        rw [hf1, bind_ok, read, bind_ok]
        simp only [hp, ↓reduceIte]
        rw [Library.bind_eq_ok]
        exact ⟨false, other, by simp⟩
      | root live read same =>
        have hp : ¬ (0#u8 : Std.U8) >= 192#u8 := by decide
        rw [hf1, bind_ok, read, bind_ok]
        simp only [hp, ↓reduceIte]
        rw [Library.bind_eq_ok]
        exact ⟨true, same, by simp⟩
      | @next _ _ _ fuel' here' mine' tag _ spend read label nonzero same skip skipMine rest =>
        have hp : ¬ tag >= 192#u8 := by scalar_tac
        have hc : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
        obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (UScalar.add_spec
          (x := UScalar.cast .Usize tag) (y := 1#usize) (by scalar_tac))
        rw [Library.bind_eq_ok]
        refine ⟨fuel', (usize_sub_iff _ _ _).mpr (by simp; omega), ?_⟩
        rw [read, bind_ok]
        simp only [hp, ↓reduceIte]
        rw [Library.bind_eq_ok]
        refine ⟨true, same, ?_⟩
        simp only [↓reduceIte, nonzero]
        rw [hi6, bind_ok, Library.bind_eq_ok]
        refine ⟨here', (Library.add_iff _ _ _).mpr (by simp at hi6v; omega), ?_⟩
        rw [bind_ok, Library.bind_eq_ok]
        refine ⟨mine', (Library.add_iff _ _ _).mpr (by simp at hi6v; omega), ?_⟩
        exact (ih fuel'.val (by omega) here' mine' fuel' rfl r).mpr rest
  · have hz : fuel.val = 0 := by scalar_tac
    simp only [hf, ↓reduceIte, ok.injEq]
    constructor
    · intro e; subst e; exact .spent hz
    · intro w
      cases w with
      | spent _ => rfl
      | pointer spend => omega
      | differ live => omega
      | root live => omega
      | next spend => omega

/-- The effect lemma of `Message::name_is`: it answers when the octets do,
and then what the walk from `at` and our name's start answers, with as many
units of fuel as the message has octets. -/
theorem name_is_effect (inst : message.Octets B) (self : message.Message B R)
    (at_ : Std.Usize) (nm : names.Name) (r : Bool) :
    message.Message.name_is inst self at_ nm = ok r ↔ ∃ bytes,
      inst.octets self.octets = ok bytes ∧
      NameWalk inst self nm bytes at_ 0#usize (Slice.len bytes) r := by
  unfold message.Message.name_is
  rw [Library.bind_eq_ok]
  constructor
  · rintro ⟨bytes, hb, e⟩
    exact ⟨bytes, hb, (loop_iff inst self nm bytes _ at_ 0#usize (Slice.len bytes) rfl r).mp e⟩
  · rintro ⟨bytes, hb, w⟩
    exact ⟨bytes, hb, (loop_iff inst self nm bytes _ at_ 0#usize (Slice.len bytes) rfl r).mpr w⟩

end DnsEffect.Message
