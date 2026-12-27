module

public import FictionetCore
public import Table
public import ByteStream
import all FictionetCore.Groups.byte_stream_Credit
import all FictionetCore.Groups.byte_stream_Credit_Insts_CoreCmpEq_assert_fields_are_eq
import all FictionetCore.Groups.byte_stream_Credit_Insts_CoreCmpPartialEqCredit_eq
import all FictionetCore.Groups.byte_stream_Credit_allows
import all FictionetCore.Groups.byte_stream_Credit_available
import all FictionetCore.Groups.byte_stream_Credit_awaits_positive
import all FictionetCore.Groups.byte_stream_Credit_charge
import all FictionetCore.Groups.byte_stream_Credit_charge_stream
import all FictionetCore.Groups.byte_stream_Credit_charge_to
import all FictionetCore.Groups.byte_stream_Credit_exceeded_by
import all FictionetCore.Groups.byte_stream_Credit_grant
import all FictionetCore.Groups.byte_stream_Credit_impl_limit
import all FictionetCore.Groups.byte_stream_Credit_impl_used
import all FictionetCore.Groups.byte_stream_Credit_may_send
import all FictionetCore.Groups.byte_stream_Credit_new
import all FictionetCore.Groups.byte_stream_Credit_raise
import all FictionetCore.Groups.byte_stream_Credit_set_limit
import all FictionetCore.Groups.byte_stream_Credit_shift
import all FictionetCore.Groups.byte_stream_Credit_usable
import all FictionetCore.Groups.byte_stream_Credit_violated
import all FictionetCore.Groups.byte_stream_EmptyEndStream
import all FictionetCore.Groups.byte_stream_EmptyEndStream_Insts_CoreCmpPartialEqEmptyEndStream_eq

@[expose] public section

/-! # The credit window

Theorems about the Aeneas translation of `Credit` in
`crates/base/core/src/byte_stream.rs`, one per translated function, each for every input,
and at the end `obligations`: the translation meets
`ByteStream.Credit.Obligations`. An account is seen through `view`, which
reads its two fields by value. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)

namespace CreditProofs

/-- The account the code holds, as the spec's. -/
def view (c : byte_stream.Credit) : ByteStream.Credit := ⟨c.limit.val, c.used.val⟩

/-- The code's reading of RFC 9113 sections 6.9.1 and 6.9.2, as the spec's. -/
def reading : byte_stream.EmptyEndStream → ByteStream.Credit.EmptyEndStream
  | .Allowed => .allowed
  | .Blocked => .blocked

theorem wide (x : I64) : (IScalar.cast .I128 x).val = x.val := by simp

theorem wide_word (x : U64) : (UScalar.hcast .I128 x).val = (x.val : Int) := by
  have h := UScalar.hcast_inBounds_spec .I128 x (by scalar_tac)
  simpa [lift] using h

theorem signed_bounds (x : I64) : -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 := by
  constructor <;> scalar_tac

theorem word_bound (x : U64) : x.val ≤ 18446744073709551615 := by scalar_tac

/-! ## Derived functions -/

theorem clone_spec (c : byte_stream.Credit) : byte_stream.Credit.Insts.CoreCloneClone.clone c = ok c := by rfl

theorem eq_spec (a b : byte_stream.Credit) :
    byte_stream.Credit.Insts.CoreCmpPartialEqCredit.eq a b = ok (decide (view a = view b)) := by
  obtain ⟨al, au⟩ := a
  obtain ⟨bl, bu⟩ := b
  unfold byte_stream.Credit.Insts.CoreCmpPartialEqCredit.eq
  have hl' : al = bl ↔ al.val = bl.val := ⟨fun h => h ▸ rfl, fun h => IScalar.eq_of_val_eq h⟩
  have hu' : au = bu ↔ au.val = bu.val := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  by_cases hl : al = bl <;> by_cases hu : au = bu <;> simp [view, hl, hu, ← hl', ← hu']

theorem assert_fields_are_eq_spec (c : byte_stream.Credit) :
    byte_stream.Credit.Insts.CoreCmpEq.assert_fields_are_eq c = ok () := by rfl

theorem reading_clone_spec (r : byte_stream.EmptyEndStream) :
    byte_stream.EmptyEndStream.Insts.CoreCloneClone.clone r = ok r := by rfl

theorem reading_eq_spec (a b : byte_stream.EmptyEndStream) :
    byte_stream.EmptyEndStream.Insts.CoreCmpPartialEqEmptyEndStream.eq a b = ok (decide (reading a = reading b)) := by
  unfold byte_stream.EmptyEndStream.Insts.CoreCmpPartialEqEmptyEndStream.eq
  cases a <;> cases b <;> simp [reading, byte_stream.EmptyEndStream.read_discriminant]

/-! ## One theorem per translated function -/

theorem new_spec (limit : I64) : byte_stream.Credit.new limit = ok ⟨limit, 0#u64⟩ := by rfl

theorem limit_spec (c : byte_stream.Credit) : byte_stream.Credit.impl.limit c = ok c.limit := by rfl

theorem used_spec (c : byte_stream.Credit) : byte_stream.Credit.impl.used c = ok c.used := by rfl

theorem available_spec (c : byte_stream.Credit) :
    ∃ a, byte_stream.Credit.available c = ok a ∧ a.val = (view c).available := by
  unfold byte_stream.Credit.available
  obtain ⟨a, ha, hav⟩ := ok_of_spec (I128.sub_spec (x := IScalar.cast .I128 c.limit)
    (y := UScalar.hcast .I128 c.used) (by rw [wide, wide_word]; scalar_tac) (by rw [wide, wide_word]; scalar_tac))
  refine ⟨a, by simp only [lift, bind_ok, ha], ?_⟩
  rw [hav, wide, wide_word]; rfl

theorem usable_spec (c : byte_stream.Credit) :
    ∃ u, byte_stream.Credit.usable c = ok u ∧ u.val = (view c).usable := by
  obtain ⟨a, ha, hav⟩ := available_spec c
  unfold byte_stream.Credit.usable
  simp only [ha, bind_ok]
  have hl := signed_bounds c.limit
  split
  · rename_i h
    have : a.val ≤ 0 := by scalar_tac
    have h0 : (0#u64).val = 0 := rfl
    exact ⟨0#u64, rfl, by rw [h0]; unfold ByteStream.Credit.usable; omega⟩
  · rename_i h
    have hpos : 0 < a.val := by scalar_tac
    have hbound : a.val ≤ 9223372036854775807 := by
      rw [hav]; unfold view ByteStream.Credit.available; simp only; scalar_tac
    refine ⟨_, rfl, ?_⟩
    rw [IScalar.hcast_val_eq]
    unfold ByteStream.Credit.usable
    rw [← hav, Int.emod_eq_of_lt (by omega) (by simp; omega)]

theorem allows_spec (c : byte_stream.Credit) (n : U64) :
    byte_stream.Credit.allows c n = ok (decide ((view c).Allows n.val)) := by
  unfold byte_stream.Credit.allows
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (I128.add_spec (x := UScalar.hcast .I128 c.used)
    (y := UScalar.hcast .I128 n) (by rw [wide_word, wide_word]; scalar_tac) (by rw [wide_word, wide_word]; scalar_tac))
  simp only [lift, bind_ok, hs]
  congr 1
  apply decide_eq_decide.mpr
  unfold view ByteStream.Credit.Allows
  rw [IScalar.le_equiv, hsv, wide_word, wide_word, wide]

theorem charge_spec (c : byte_stream.Credit) (n : U64) :
    ∃ r, byte_stream.Credit.charge c n = ok r ∧
      r.map view = if c.used.val + n.val ≤ U64.max then some ((view c).charge n.val) else none := by
  unfold byte_stream.Credit.charge
  have hmax : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (U64.sub_spec (x := core.num.U64.MAX) (y := c.used)
    (by rw [hmax]; scalar_tac))
  simp only [hr, bind_ok]
  split
  · rename_i h
    have : ¬ c.used.val + n.val ≤ U64.max := by scalar_tac
    exact ⟨none, rfl, by simp [this]⟩
  · rename_i h
    have hle : c.used.val + n.val ≤ U64.max := by scalar_tac
    obtain ⟨u, hu, huv⟩ := ok_of_spec (U64.add_spec (x := c.used) (y := n) hle)
    refine ⟨some { c with used := u }, by simp only [hu, bind_ok], ?_⟩
    simp only [hle, ↓reduceIte, Option.map_some, view, ByteStream.Credit.charge, huv]

theorem charge_to_spec (c : byte_stream.Credit) (stop : U64) :
    ∃ r, byte_stream.Credit.charge_to c stop = ok r ∧ view r = (view c).chargeTo stop.val := by
  unfold byte_stream.Credit.charge_to
  split
  · rename_i h
    refine ⟨_, rfl, ?_⟩
    unfold view ByteStream.Credit.chargeTo
    have : c.used.val < stop.val := by scalar_tac
    simp only [ByteStream.Credit.mk.injEq, true_and]
    omega
  · rename_i h
    refine ⟨_, rfl, ?_⟩
    unfold view ByteStream.Credit.chargeTo
    have : stop.val ≤ c.used.val := by scalar_tac
    simp only [ByteStream.Credit.mk.injEq, true_and]
    omega

theorem charge_stream_spec (conn stream : byte_stream.Credit) (stop : U64) :
    ∃ r, byte_stream.Credit.charge_stream conn stream stop = ok r ∧
      r.map (fun p => (view p.1, view p.2)) =
        if conn.used.val + (stop.val - stream.used.val) ≤ U64.max then
          some (ByteStream.Credit.chargeStream (view conn) (view stream) stop.val)
        else none := by
  unfold byte_stream.Credit.charge_stream
  have hgrowth : ∃ g : U64, (if stop > stream.used then stop - stream.used else ok 0#u64) = ok g ∧
      g.val = stop.val - stream.used.val := by
    split
    · rename_i h
      obtain ⟨g, hg, hgv, _⟩ := ok_of_spec (U64.sub_spec (x := stop) (y := stream.used) (by scalar_tac))
      exact ⟨g, hg, hgv⟩
    · rename_i h
      have : stop.val ≤ stream.used.val := by scalar_tac
      exact ⟨0#u64, rfl, by simp; omega⟩
  obtain ⟨g, hg, hgv⟩ := hgrowth
  obtain ⟨o, ho, hov⟩ := charge_spec conn g
  obtain ⟨t, ht, htv⟩ := charge_to_spec stream stop
  simp only [hg, ho, bind_ok]
  rw [hgv] at hov
  cases o with
  | none => exact ⟨none, rfl, by split at hov <;> simp_all⟩
  | some c' =>
    refine ⟨some (c', t), by simp only [ht, bind_ok], ?_⟩
    split at hov
    · rename_i h
      simp only [Option.map_some, Option.some.injEq] at hov
      simp only [h, ↓reduceIte, Option.map_some, hov, htv]
      rfl
    · simp at hov

theorem violated_spec (c : byte_stream.Credit) :
    byte_stream.Credit.violated c = ok (decide (view c).Violated) := by
  unfold byte_stream.Credit.violated
  simp only [lift, bind_ok]
  congr 1
  apply decide_eq_decide.mpr
  unfold view ByteStream.Credit.Violated
  rw [IScalar.lt_equiv, wide, wide_word]

theorem raise_spec (c : byte_stream.Credit) (limit : I64) :
    ∃ r, byte_stream.Credit.raise c limit = ok r ∧ view r = ⟨max c.limit.val limit.val, c.used.val⟩ := by
  unfold byte_stream.Credit.raise
  split
  · rename_i h
    refine ⟨_, rfl, ?_⟩
    have : c.limit.val < limit.val := by scalar_tac
    unfold view; simp only [ByteStream.Credit.mk.injEq, and_true]; omega
  · rename_i h
    refine ⟨_, rfl, ?_⟩
    have : limit.val ≤ c.limit.val := by scalar_tac
    unfold view; simp only [ByteStream.Credit.mk.injEq, and_true]; omega

theorem set_limit_spec (c : byte_stream.Credit) (limit : I64) :
    ∃ r, byte_stream.Credit.set_limit c limit = ok r ∧ view r = (view c).setLimit limit.val :=
  ⟨_, rfl, rfl⟩

/-- A new limit the code holds: inside the range of `i64`. -/
def limitInRange (w : ByteStream.Credit) : Bool :=
  decide (-9223372036854775808 ≤ w.limit ∧ w.limit ≤ 9223372036854775807)

theorem max_wide : (IScalar.cast .I128 core.num.I64.MAX).val = 9223372036854775807 := by
  simp [core.num.I64.MAX, I64.rMax]

theorem min_wide : (IScalar.cast .I128 core.num.I64.MIN).val = -9223372036854775808 := by
  simp [core.num.I64.MIN, I64.rMin]

theorem narrow (l : I128) (h : -9223372036854775808 ≤ l.val ∧ l.val ≤ 9223372036854775807) :
    (IScalar.cast .I64 l).val = l.val := by
  have hs := IScalar.cast_inBounds_spec .I64 l (by constructor <;> scalar_tac)
  simpa [lift] using hs

/-- The account with a new limit, kept when the code holds it. -/
theorem filter_limit (c : byte_stream.Credit) (L : Int) :
    (some ({ view c with limit := L } : ByteStream.Credit)).filter limitInRange =
      if -9223372036854775808 ≤ L ∧ L ≤ 9223372036854775807 then some { view c with limit := L } else none := by
  rw [Option.filter_some]
  unfold limitInRange
  simp only [decide_eq_true_eq]

/-- The tail both `grant` and `shift` share: with the new limit `l` computed
wide, a limit past `i64::MAX` is refused, and one inside is the answer. -/
theorem narrow_limit_spec (c : byte_stream.Credit) (l : I128) (L : Int) (hl : l.val = L)
    (low : -9223372036854775808 ≤ L) :
    (if l > IScalar.cast .I128 core.num.I64.MAX then ok none
      else ok (some { c with limit := IScalar.cast .I64 l })) ⦃ r =>
      r.map view = if -9223372036854775808 ≤ L ∧ L ≤ 9223372036854775807 then
        some { view c with limit := L } else none ⦄ := by
  split
  · rename_i h
    have big : 9223372036854775807 < L := by
      have := (IScalar.lt_equiv _ _).mp h; rw [max_wide] at this; omega
    simp only [WP.spec_ok, Option.map_none]
    rw [ite_eq_right (by omega)]
  · rename_i h
    have small : L ≤ 9223372036854775807 := by
      have : ¬ (IScalar.cast .I128 core.num.I64.MAX).val < l.val := fun h3 => h ((IScalar.lt_equiv _ _).mpr h3)
      rw [max_wide] at this; omega
    simp only [WP.spec_ok, Option.map_some]
    rw [ite_eq_left ⟨low, small⟩]
    simp only [view, Option.some.injEq, ByteStream.Credit.mk.injEq, and_true]
    rw [narrow l (by omega), hl]

theorem grant_spec (c : byte_stream.Credit) (more max : U64) :
    ∃ r, byte_stream.Credit.grant c more max = ok r ∧
      r.map view = ((view c).grant more.val max.val).filter limitInRange := by
  unfold byte_stream.Credit.grant
  obtain ⟨a, ha, hav⟩ := available_spec c
  have hl := signed_bounds c.limit
  have hu := word_bound c.used
  have hm := word_bound more
  have havail : (view c).available = c.limit.val - c.used.val := rfl
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (I128.add_spec (x := a) (y := UScalar.hcast .I128 more)
    (by rw [wide_word, hav, havail]; scalar_tac) (by rw [wide_word, hav, havail]; scalar_tac))
  simp only [lift, ha, hs, bind_ok]
  rw [wide_word, hav] at hsv
  split
  · rename_i h
    have hgt : (max.val : Int) < (view c).available + more.val := by
      have := (IScalar.lt_equiv _ _).mp h; rw [wide_word] at this; omega
    refine ⟨none, rfl, ?_⟩
    unfold ByteStream.Credit.grant
    simp [hgt]
  · rename_i h
    have hle : ¬ (max.val : Int) < (view c).available + more.val := by
      intro h3; apply h; apply (IScalar.lt_equiv _ _).mpr; rw [wide_word]; omega
    obtain ⟨l, hlc, hlv⟩ := ok_of_spec (I128.add_spec (x := IScalar.cast .I128 c.limit) (y := UScalar.hcast .I128 more)
      (by rw [wide, wide_word]; scalar_tac) (by rw [wide, wide_word]; scalar_tac))
    rw [wide, wide_word] at hlv
    simp only [hlc, bind_ok]
    have hspec : (view c).grant more.val max.val = some { view c with limit := (view c).limit + more.val } := by
      unfold ByteStream.Credit.grant; simp [hle]
    rw [hspec, filter_limit]
    exact ok_of_spec (narrow_limit_spec c l ((view c).limit + more.val) hlv
      (by show -9223372036854775808 ≤ c.limit.val + (more.val : Int); omega))

theorem shift_spec (c : byte_stream.Credit) (old new max : U64) :
    ∃ r, byte_stream.Credit.shift c old new max = ok r ∧
      r.map view = ((view c).shift old.val new.val max.val).filter limitInRange := by
  unfold byte_stream.Credit.shift
  obtain ⟨a, ha, hav⟩ := available_spec c
  have hl := signed_bounds c.limit
  have hu := word_bound c.used
  have hn := word_bound new
  have ho := word_bound old
  have havail : (view c).available = c.limit.val - c.used.val := rfl
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (I128.sub_spec (x := UScalar.hcast .I128 new) (y := UScalar.hcast .I128 old)
    (by rw [wide_word, wide_word]; scalar_tac) (by rw [wide_word, wide_word]; scalar_tac))
  rw [wide_word, wide_word] at hdv
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (I128.add_spec (x := a) (y := d)
    (by rw [hdv, hav, havail]; scalar_tac) (by rw [hdv, hav, havail]; scalar_tac))
  rw [hdv, hav] at hsv
  simp only [lift, ha, hd, hs, bind_ok]
  split
  · rename_i h
    have hgt : (max.val : Int) < (view c).available + new.val - old.val := by
      have := (IScalar.lt_equiv _ _).mp h; rw [wide_word] at this; omega
    refine ⟨none, rfl, ?_⟩
    unfold ByteStream.Credit.shift
    simp [hgt]
  · rename_i h
    have hle : ¬ (max.val : Int) < (view c).available + new.val - old.val := by
      intro h3; apply h; apply (IScalar.lt_equiv _ _).mpr; rw [wide_word]; omega
    obtain ⟨l, hlc, hlv⟩ := ok_of_spec (I128.add_spec (x := IScalar.cast .I128 c.limit) (y := d)
      (by rw [wide, hdv]; scalar_tac) (by rw [wide, hdv]; scalar_tac))
    rw [wide, hdv] at hlv
    simp only [hlc, bind_ok]
    have hspec : (view c).shift old.val new.val max.val =
        some { view c with limit := (view c).limit + new.val - old.val } := by
      unfold ByteStream.Credit.shift; simp [hle]
    rw [hspec, filter_limit]
    split
    · rename_i h2
      have big : 9223372036854775807 < l.val := by
        have := (IScalar.lt_equiv _ _).mp h2; rw [max_wide] at this; omega
      refine ⟨none, rfl, ?_⟩
      rw [Option.map_none, ite_eq_right (by simp only [view]; omega)]
    · rename_i h2
      split
      · rename_i h3
        have low : l.val < -9223372036854775808 := by
          have := (IScalar.lt_equiv _ _).mp h3; rw [min_wide] at this; omega
        refine ⟨none, rfl, ?_⟩
        rw [Option.map_none, ite_eq_right (by simp only [view]; omega)]
      · rename_i h3
        have high : -9223372036854775808 ≤ l.val := by
          have : ¬ l.val < (IScalar.cast .I128 core.num.I64.MIN).val := fun h4 => h3 ((IScalar.lt_equiv _ _).mpr h4)
          rw [min_wide] at this; omega
        have small : l.val ≤ 9223372036854775807 := by
          have : ¬ (IScalar.cast .I128 core.num.I64.MAX).val < l.val := fun h4 => h2 ((IScalar.lt_equiv _ _).mpr h4)
          rw [max_wide] at this; omega
        refine ⟨_, rfl, ?_⟩
        rw [Option.map_some, ite_eq_left (by simp only [view]; omega)]
        simp only [view, Option.some.injEq, ByteStream.Credit.mk.injEq, and_true]
        have hn := narrow l ⟨high, small⟩
        omega

theorem awaits_positive_spec (c : byte_stream.Credit) (was windowUpdate : Bool) :
    byte_stream.Credit.awaits_positive c was windowUpdate =
      ok (ByteStream.Credit.awaitsPositive was windowUpdate (view c)) := by
  obtain ⟨a, ha, hav⟩ := available_spec c
  unfold byte_stream.Credit.awaits_positive ByteStream.Credit.awaitsPositive
  simp only [ha, bind_ok]
  congr 1
  have h1 : (a < 0#i128) = ((view c).available < 0) := by
    rw [← hav]; simp [IScalar.lt_equiv]
  have h2 : (0#i128 < a) = (0 < (view c).available) := by
    rw [← hav]; simp [IScalar.lt_equiv]
  cases was <;> cases windowUpdate <;> simp [h1, h2, ← decide_not]

theorem may_send_spec (c : byte_stream.Credit) (r : byte_stream.EmptyEndStream) (st : Bool) (n : U64)
    (last : Bool) :
    byte_stream.Credit.may_send c r st n last = ok (decide ((view c).MaySend (reading r) st n.val last)) := by
  obtain ⟨a, ha, hav⟩ := available_spec c
  unfold byte_stream.Credit.may_send ByteStream.Credit.MaySend
  rw [allows_spec]
  simp only [bind_ok]
  have hz : (n = 0#u64) ↔ n.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  cases r <;> cases st <;> cases last <;> simp [reading, hz, ha, hav]

theorem exceeded_by_spec (c : byte_stream.Credit) (n : U64) (last : Bool) :
    byte_stream.Credit.exceeded_by c n last = ok (decide ((view c).ExceededBy n.val last)) := by
  obtain ⟨a, ha, hav⟩ := available_spec c
  unfold byte_stream.Credit.exceeded_by ByteStream.Credit.ExceededBy
  simp only [ha, lift, bind_ok]
  have hz : (n = 0#u64) ↔ n.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  have hlt : (a < UScalar.hcast .I128 n) ↔ (view c).available < (n.val : Int) := by
    rw [IScalar.lt_equiv, wide_word, hav]
  cases last <;> simp [hz, hlt]

/-! ## The obligations -/

/-- A natural number as the code's word, when it fits. -/
def word (n : Nat) : Option U64 := if h : n < 2 ^ 64 then some (UScalar.ofNatCore n h) else none

/-- An integer as the code's signed word, when it fits. -/
def signed (l : Int) : Option I64 :=
  if h : -2 ^ 63 ≤ l ∧ l < 2 ^ 63 then some (IScalar.ofIntCore l h) else none

theorem word_of_lt {n : Nat} (h : n < 2 ^ 64) : ∃ x, word n = some x ∧ x.val = n :=
  ⟨UScalar.ofNatCore n h, by simp only [word, dite_eq_left h], rfl⟩

theorem signed_of_bounds {l : Int} (h : -2 ^ 63 ≤ l ∧ l < 2 ^ 63) : ∃ x, signed l = some x ∧ x.val = l :=
  ⟨IScalar.ofIntCore l h, by simp only [signed, dite_eq_left h], IScalar.ofInt_val_eq h⟩

/-- A refused grant or shift (`None` from the code) leaves the account. -/
def answer (s : byte_stream.Credit) : Option byte_stream.Credit → Bool × byte_stream.Credit
  | some w => (true, w)
  | none => (false, s)

/-- The translation as a `ByteStream.Credit.Implementation`: each operation is
the translated function, its arguments converted to the code's words. -/
abbrev implementation : ByteStream.Credit.Implementation where
  Machine := byte_stream.Credit
  ReadingInput := byte_stream.EmptyEndStream
  bound := 2 ^ 62
  create l := (signed l).bind fun x => Option.ofResult (byte_stream.Credit.new x)
  charge s n := (word n).bind fun x => (Option.ofResult (byte_stream.Credit.charge s x)).join
  chargeTo s n := (word n).bind fun x => Option.ofResult (byte_stream.Credit.charge_to s x)
  chargeStream c t n := (word n).bind fun x => (Option.ofResult (byte_stream.Credit.charge_stream c t x)).join
  raise s l := (signed l).bind fun x => Option.ofResult (byte_stream.Credit.raise s x)
  setLimit s l := (signed l).bind fun x => Option.ofResult (byte_stream.Credit.set_limit s x)
  grant s more max := (word more).bind fun a => (word max).bind fun b =>
    (Option.ofResult (byte_stream.Credit.grant s a b)).map (answer s)
  shift s old new max := (word old).bind fun a => (word new).bind fun b => (word max).bind fun m =>
    (Option.ofResult (byte_stream.Credit.shift s a b m)).map (answer s)
  available s := (Option.ofResult (byte_stream.Credit.available s)).map (·.val)
  usable s := (Option.ofResult (byte_stream.Credit.usable s)).map (·.val)
  allows s n := (word n).bind fun x => Option.ofResult (byte_stream.Credit.allows s x)
  awaitsPositive was windowUpdate s := Option.ofResult (byte_stream.Credit.awaits_positive s was windowUpdate)
  maySend s c st n last := (word n).bind fun x => Option.ofResult (byte_stream.Credit.may_send s c st x last)
  exceededBy s n last := (word n).bind fun x => Option.ofResult (byte_stream.Credit.exceeded_by s x last)
  violated s := Option.ofResult (byte_stream.Credit.violated s)
  view := view
  reading := reading

@[simp] theorem ofResult_ok {α : Type} (a : α) : Option.ofResult (ok a) = some a := by
  simp [Option.ofResult]

theorem obligations : ByteStream.Credit.Obligations implementation where
  bound_large := le_refl _
  readings_cover c := by cases c; exacts [⟨.Allowed, rfl⟩, ⟨.Blocked, rfl⟩]
  create l h := by
    obtain ⟨x, hx, hxv⟩ := signed_of_bounds (l := l) (by
      unfold ByteStream.Credit.Implementation.Representable at h; simp only at h; omega)
    refine ⟨⟨x, 0#u64⟩, by simp [implementation, hx, new_spec], ?_⟩
    show view ⟨x, 0#u64⟩ = _
    simp only [view, hxv]
    rfl
  charge s n _ hs hr := by
    simp only [ByteStream.Credit.Implementation.Representable, view,
      ByteStream.Credit.charge] at hs hr
    obtain ⟨x, hx, hxv⟩ := word_of_lt (n := n) (by omega)
    obtain ⟨r, hrc, hrv⟩ := charge_spec s x
    have hle : s.used.val + x.val ≤ U64.max := by rw [hxv, U64.max_eq]; omega
    rw [ite_eq_left hle] at hrv
    cases r with
    | none => simp at hrv
    | some s' =>
      simp only [Option.map_some, Option.some.injEq] at hrv
      refine ⟨s', by simp [implementation, hx, hrc], ?_⟩
      show view s' = (view s).charge n
      rw [hrv, hxv]
  chargeTo s n _ hs hr := by
    simp only [ByteStream.Credit.Implementation.Representable, view,
      ByteStream.Credit.chargeTo] at hs hr
    obtain ⟨x, hx, hxv⟩ := word_of_lt (n := n) (by omega)
    obtain ⟨r, hrc, hrv⟩ := charge_to_spec s x
    refine ⟨r, by simp [implementation, hx, hrc], ?_⟩
    show view r = (view s).chargeTo n
    rw [hrv, hxv]
  chargeStream c t n _ _ hc ht hr1 hr2 := by
    simp only [ByteStream.Credit.Implementation.Representable, view,
      ByteStream.Credit.chargeStream, ByteStream.Credit.chargeTo, ByteStream.Credit.charge] at hc ht hr1 hr2
    obtain ⟨x, hx, hxv⟩ := word_of_lt (n := n) (by omega)
    obtain ⟨r, hrc, hrv⟩ := charge_stream_spec c t x
    have hle : c.used.val + (x.val - t.used.val) ≤ U64.max := by rw [hxv, U64.max_eq]; omega
    rw [ite_eq_left hle] at hrv
    cases r with
    | none => simp at hrv
    | some p =>
      simp only [Option.map_some, Option.some.injEq] at hrv
      refine ⟨p.1, p.2, by simp [implementation, hx, hrc], ?_⟩
      show (view p.1, view p.2) = ByteStream.Credit.chargeStream (view c) (view t) n
      rw [hrv, hxv]
  raise s l _ hs hr := by
    simp only [ByteStream.Credit.Implementation.Representable, view,
      ByteStream.Credit.raise] at hs hr
    obtain ⟨x, hx, hxv⟩ := signed_of_bounds (l := (l : Int)) (by omega)
    obtain ⟨r, hrc, hrv⟩ := raise_spec s x
    refine ⟨r, by simp [implementation, hx, hrc], ?_⟩
    show view r = (view s).raise l
    rw [hrv, hxv]; rfl
  setLimit s l _ hs hr := by
    simp only [ByteStream.Credit.Implementation.Representable, view,
      ByteStream.Credit.setLimit] at hs hr
    obtain ⟨x, hx, hxv⟩ := signed_of_bounds (l := l) (by omega)
    obtain ⟨r, hrc, hrv⟩ := set_limit_spec s x
    refine ⟨r, by simp [implementation, hx, hrc], ?_⟩
    show view r = (view s).setLimit l
    rw [hrv, hxv]
  grant s more max _ hs hmore hmax := by
    simp only [ByteStream.Credit.Implementation.Representable, view] at hs hmore hmax
    obtain ⟨a, ha, hav⟩ := word_of_lt (n := more) (by omega)
    obtain ⟨b, hb, hbv⟩ := word_of_lt (n := max) (by omega)
    obtain ⟨r, hrc, hrv⟩ := grant_spec s a b
    rw [hav, hbv] at hrv
    rw [show implementation.view = view from rfl]
    cases hg : (view s).grant more max with
    | none =>
      rw [hg] at hrv
      cases r with
      | some _ => simp at hrv
      | none => exact ⟨false, s, by simp [implementation, ha, hb, hrc, answer], rfl, rfl⟩
    | some w =>
      have hfits : limitInRange w = true := by
        obtain ⟨hle, rfl⟩ := (ByteStream.Credit.grant_eq_some _ _ _ _).mp hg
        simp only [view, ByteStream.Credit.available] at hle
        show decide (-9223372036854775808 ≤ s.limit.val + (more : Int) ∧ s.limit.val + (more : Int) ≤ 9223372036854775807) = true
        rw [decide_eq_true_eq]
        omega
      rw [hg, Option.filter_some, ite_eq_left hfits] at hrv
      cases r with
      | none => simp at hrv
      | some w' =>
        simp only [Option.map_some, Option.some.injEq] at hrv
        exact ⟨true, w', by simp [implementation, ha, hb, hrc, answer], rfl, hrv⟩
  shift s old new max _ hs hold hnew hmax := by
    simp only [ByteStream.Credit.Implementation.Representable, view] at hs hold hnew hmax
    obtain ⟨a, ha, hav⟩ := word_of_lt (n := old) (by omega)
    obtain ⟨b, hb, hbv⟩ := word_of_lt (n := new) (by omega)
    obtain ⟨m, hm, hmv⟩ := word_of_lt (n := max) (by omega)
    obtain ⟨r, hrc, hrv⟩ := shift_spec s a b m
    rw [hav, hbv, hmv] at hrv
    rw [show implementation.view = view from rfl]
    cases hg : (view s).shift old new max with
    | none =>
      rw [hg] at hrv
      cases r with
      | some _ => simp at hrv
      | none => exact ⟨false, s, by simp [implementation, ha, hb, hm, hrc, answer], rfl, rfl⟩
    | some w =>
      have hfits : limitInRange w = true := by
        obtain ⟨hle, rfl⟩ := (ByteStream.Credit.shift_eq_some _ _ _ _ _).mp hg
        simp only [view, ByteStream.Credit.available] at hle
        show decide (-9223372036854775808 ≤ s.limit.val + (new : Int) - old ∧ s.limit.val + (new : Int) - old ≤ 9223372036854775807) = true
        rw [decide_eq_true_eq]
        omega
      rw [hg, Option.filter_some, ite_eq_left hfits] at hrv
      cases r with
      | none => simp at hrv
      | some w' =>
        simp only [Option.map_some, Option.some.injEq] at hrv
        exact ⟨true, w', by simp [implementation, ha, hb, hm, hrc, answer], rfl, hrv⟩
  available s _ _ := by
    obtain ⟨a, ha, hav⟩ := available_spec s
    simp [ha, hav]
  usable s _ _ := by
    obtain ⟨u, hu, huv⟩ := usable_spec s
    simp [hu, huv]
  allows s n _ _ hn := by
    obtain ⟨x, hx, hxv⟩ := word_of_lt (n := n) (by simp only at hn; omega)
    simp [hx, allows_spec, hxv]
  awaitsPositive was windowUpdate s _ _ := by
    simp [awaits_positive_spec]
  maySend s c st n last _ _ hn := by
    obtain ⟨x, hx, hxv⟩ := word_of_lt (n := n) (by simp only at hn; omega)
    simp [hx, may_send_spec, hxv]
  exceededBy s n last _ _ hn := by
    obtain ⟨x, hx, hxv⟩ := word_of_lt (n := n) (by simp only at hn; omega)
    simp [hx, exceeded_by_spec, hxv]
  violated s _ _ := by
    simp [violated_spec]

#print axioms obligations

end CreditProofs
