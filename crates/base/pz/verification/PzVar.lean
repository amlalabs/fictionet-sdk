module

public import PzBe
import all FictionetPz.Groups.All
import all FictionetPz.Groups.Choice
import all FictionetPz.Groups.FromWire
import all FictionetPz.Groups.Items
import all FictionetPz.Groups.Items_Insts_CoreIterTraitsIteratorIteratorResult_next
import all FictionetPz.Groups.U8_Insts_Fictionet_pzFromWire1_from_wire
import all FictionetPz.Groups.U8_Insts_Fictionet_pzLength1_count
import all FictionetPz.Groups.byteorder_U16
import all FictionetPz.Groups.byteorder_U16_Insts_Fictionet_pzLength2_count
import all FictionetPz.Groups.byteorder_U16_get
import all FictionetPz.Groups.byteorder_U24
import all FictionetPz.Groups.byteorder_U24_Insts_Fictionet_pzLength3_count
import all FictionetPz.Groups.byteorder_U24_get
import all FictionetPz.Groups.byteorder_U32
import all FictionetPz.Groups.byteorder_U32_Insts_Fictionet_pzLength4_count
import all FictionetPz.Groups.byteorder_U32_get
import all FictionetPz.Groups.count_loop
import all FictionetPz.Groups.cover
import all FictionetPz.Groups.take

/-! # The variable-size combinators, proved once for any value type

Every theorem here is about the Aeneas translation of `pz/src/lib.rs`, and
quantifies over the trait instance the combinator calls: a length field
(`Counts`), a reader (`Reads`), a choice (`Chooses`). A protocol crate
discharges those hypotheses once for its own types, and the combinators'
theorems apply to them.

* `take_prefixed_eq`: a length field, then exactly the octets it counts.
* `cover_eq`: the inner reader gets exactly `count` octets and must use all
  of them.
* `next_eq`, `next_consumes`, `count_eq`: a list read one item at a time in
  place. Each step yields the reader's next item and uses at least one
  octet, or ends, or yields the item's error and ends; draining the list
  gives exactly `items`, the list the reader's model gives, and terminates.
* `choose_eq`: the tag at a fixed width, then the arm it selects.
* `all_reads`, `u8_counts`, `u16_counts`, `u24_counts`, `u32_counts`: the
  instances `fictionet-pz` itself provides. -/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result

namespace Pz

/-! ## Slices of a slice -/

/-- The first `n` octets of `s` (all of them when it is shorter). -/
def front (s : Slice U8) (n : Nat) : Slice U8 :=
  Slice.from (s.val.take n) (by have := s.property; simp only [List.length_take]; omega)

/-- The octets of `s` after the first `n`. -/
def after (s : Slice U8) (n : Nat) : Slice U8 :=
  Slice.from (s.val.drop n) (by have := s.property; simp only [List.length_drop]; omega)

@[simp] theorem front_val (s : Slice U8) (n : Nat) : (front s n).val = s.val.take n := by simp [front]
@[simp] theorem after_val (s : Slice U8) (n : Nat) : (after s n).val = s.val.drop n := by simp [after]

theorem drop_after (s : Slice U8) (n : Usize) : s.drop n = after s n.val := rfl

/-- `take(s, n)` as an equation. -/
theorem take_eq (s : Slice U8) (n : Usize) :
    fictionet_pz.take s n =
      ok (if s.length < n.val then none else some (front s n.val, after s n.val)) := by
  unfold fictionet_pz.take
  by_cases h : s.length < n.val
  · have : Slice.len s < n := by simpa [Slice.len, UScalar.lt_equiv] using h
    simp [this, h]
  · have : ¬ Slice.len s < n := by simpa [Slice.len, UScalar.lt_equiv] using h
    have hle : n.val ≤ s.length := by omega
    simp only [this, h, ↓reduceIte, core.slice.Slice.split_at, hle, ↓reduceDIte, bind_ok]
    simp [List.splitAt_eq, Slice.eq_iff]

/-! ## Readers -/

/-- What a reader modeled by `m` gives on `s`: the value and the octets
after the `n` it used, or the error. -/
def lift {T E : Type} (s : Slice U8) : core.result.Result (T × Nat) E → core.result.Result (T × Slice U8) E
  | .Ok (v, n) => .Ok (v, after s n)
  | .Err e => .Err e

/-- The reader `I` is modeled by `rd`: on any slice it gives what `rd`
gives, and a value never uses more octets than there are. -/
structure Reads {T E : Type} (I : fictionet_pz.Read T E)
    (rd : Slice U8 → core.result.Result (T × Nat) E) : Prop where
  read_eq : ∀ s : Slice U8, I.read s = ok (lift s (rd s))
  within : ∀ s v n, rd s = .Ok (v, n) → n ≤ s.length

/-- Every value `rd` reads from a nonempty input uses at least one octet:
what makes a list of such values end. -/
def Progress {T E : Type} (rd : Slice U8 → core.result.Result (T × Nat) E) : Prop :=
  ∀ s v n, s.length ≠ 0 → rd s = .Ok (v, n) → 0 < n

/-- `All` takes every octet and never fails. -/
theorem all_reads (E : Type) :
    Reads (fictionet_pz.All.Insts.Fictionet_pzRead E)
      (fun s => .Ok ({ octets := s, error := () }, s.length)) := by
  constructor
  · intro s
    have hle : (Slice.len s).val ≤ s.length := by simp [Slice.len]
    simp only [fictionet_pz.All.Insts.Fictionet_pzRead, fictionet_pz.All.Insts.Fictionet_pzRead.read,
      core.slice.Slice.split_at, hle, ↓reduceDIte, bind_ok, lift]
    simp [List.splitAt_eq, Slice.len, Slice.eq_iff]
  · intro s v n h
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]

/-! ## Length-prefixed values -/

/-- The length field `I` of `N` octets counts `octetsOf` of them. -/
structure Counts {L : Type} {N : Usize} (I : fictionet_pz.Length L N) (octetsOf : List U8 → Nat) :
    Prop where
  count : ∀ a : Std.Array U8 N, ∃ x, I.FromWireInst.from_wire a = ok x ∧
    ∃ c : Usize, I.count x = ok c ∧ c.val = octetsOf a.val

/-- `take_prefixed`: `None` when the field or the octets it counts are cut
short; else exactly those octets, and the rest. -/
theorem take_prefixed_eq {L : Type} {N : Usize} (I : fictionet_pz.Length L N)
    (octetsOf : List U8 → Nat) (hI : Counts I octetsOf) (s : Slice U8) :
    fictionet_pz.take_prefixed I s = ok (
      if s.length < N.val then none
      else if s.length < N.val + octetsOf (s.val.take N.val) then none
      else some (front (after s N.val) (octetsOf (s.val.take N.val)),
        after s (N.val + octetsOf (s.val.take N.val)))) := by
  unfold fictionet_pz.take_prefixed
  rw [split_eq]
  by_cases h : s.length < N.val
  · simp [h]
  · obtain ⟨x, hx, c, hc, hcv⟩ := hI.count (headOf N s h)
    rw [headOf_val] at hcv
    simp only [h, ↓reduceDIte, bind_ok]
    show (do
      let t ← I.FromWireInst.from_wire (headOf N s h)
      let i ← I.count t
      fictionet_pz.take (s.drop N) i) = _
    rw [hx]
    simp only [bind_tc_ok, hc, take_eq, drop_after, h, ↓reduceIte]
    have hl : (after s N.val).length = s.length - N.val := by
      simp [Slice.length]
    by_cases h2 : s.length < N.val + octetsOf (s.val.take N.val)
    · have : (after s N.val).length < c.val := by rw [hl, hcv]; omega
      simp only [this, h2, ↓reduceIte]
    · have : ¬ (after s N.val).length < c.val := by rw [hl, hcv]; omega
      simp only [this, h2, ↓reduceIte]
      rw [hcv]
      congr 3
      rw [Slice.eq_iff]
      simp [List.drop_drop, Nat.add_comm]

/-! ## Covered values -/

/-- `cover`: `short` when fewer than `count` octets are left; else what
the reader gives on exactly those octets, `extra` when it leaves some. -/
theorem cover_eq {T E : Type} (I : fictionet_pz.Read T E)
    (rd : Slice U8 → core.result.Result (T × Nat) E)
    (hI : Reads I rd) (s : Slice U8) (count : Usize) (short extra : E) :
    fictionet_pz.cover I s count short extra = ok (
      if s.length < count.val then .Err short
      else match rd (front s count.val) with
        | .Ok (v, m) => if m = count.val then .Ok (v, after s count.val) else .Err extra
        | .Err e => .Err e) := by
  unfold fictionet_pz.cover
  rw [take_eq]
  by_cases h : s.length < count.val
  · simp [h]
  · simp only [h, ↓reduceIte, bind_ok, hI.read_eq]
    have hlen : (front s count.val).length = count.val := by
      simp [Slice.length] at h ⊢; omega
    cases hr : rd (front s count.val) with
    | Err e => simp [lift, hr]
    | Ok p =>
      obtain ⟨v, m⟩ := p
      have hm := hI.within _ v m hr
      rw [hlen] at hm
      by_cases hmc : m = count.val
      · have : (after (front s count.val) m).val = [] := by
          simp [Slice.length] at hlen ⊢; omega
        simp [lift, hr, this, hmc]
      · have : ¬ (after (front s count.val) m).val = [] := by
          simp [Slice.length] at hlen ⊢; omega
        simp [lift, hr, this, hmc]; simp [Slice.length] at h; omega

/-- `cover` with `All`: `short` when fewer than `count` octets are left;
else exactly those octets, and the rest. -/
theorem cover_all_eq (E : Type) (s : Slice U8) (count : Usize) (short extra : E) :
    fictionet_pz.cover (fictionet_pz.All.Insts.Fictionet_pzRead E) s count short extra = ok (
      if s.length < count.val then .Err short
      else .Ok ({ octets := front s count.val, error := () }, after s count.val)) := by
  rw [cover_eq _ _ (all_reads E)]
  by_cases h : s.length < count.val
  · simp [h]
  · have : (front s count.val).length = count.val := by
      simp [Slice.length] at h ⊢; omega
    simp [h, this]

/-! ## Lists -/

/-- The list `rd` gives for `s`: items read one after another until no
octet is left, or the first item's error. -/
def items {T E : Type} (rd : Slice U8 → core.result.Result (T × Nat) E) (s : Slice U8) :
    core.result.Result (List T) E :=
  if _h0 : s.length = 0 then .Ok []
  else match rd s with
    | .Ok (v, n) =>
      if _hn : 0 < n then
        match items rd (after s n) with
        | .Ok vs => .Ok (v :: vs)
        | .Err e => .Err e
      else .Ok [v]
    | .Err e => .Err e
termination_by s.val.length
decreasing_by
  rw [after_val, List.length_drop]
  have h0' : s.val.length ≠ 0 := _h0
  omega

/-- One step of the list: none when no octet is left; else the reader's
next item and the octets after it, or its error and no octets. -/
theorem next_eq {T E : Type} (I : fictionet_pz.Read T E)
    (rd : Slice U8 → core.result.Result (T × Nat) E)
    (hI : Reads I rd) (it : fictionet_pz.Items T) :
    fictionet_pz.Items.Insts.CoreIterTraitsIteratorIteratorResult.next I it = ok (
      if it.rest.length = 0 then (none, it)
      else match rd it.rest with
        | .Ok (v, n) => (some (.Ok v), { it with rest := after it.rest n })
        | .Err e => (some (.Err e), { it with rest := after it.rest it.rest.length })) := by
  unfold fictionet_pz.Items.Insts.CoreIterTraitsIteratorIteratorResult.next
  by_cases h0 : it.rest.length = 0
  · simp [h0]
  · simp only [core.slice.Slice.is_empty, h0, decide_false, bind_ok, ↓reduceIte, hI.read_eq]
    cases hr : rd it.rest with
    | Ok p => obtain ⟨v, n⟩ := p; simp [lift]
    | Err e =>
      have hle : (Slice.len it.rest).val ≤ it.rest.length := by simp [Slice.len]
      simp only [lift, core.slice.Slice.split_at, hle, ↓reduceDIte, bind_ok]
      simp [List.splitAt_eq, Slice.eq_iff, Slice.len]

/-- Each step that yields an item uses at least one octet. -/
theorem next_consumes {T E : Type} (rd : Slice U8 → core.result.Result (T × Nat) E)
    (hp : Progress rd) (s : Slice U8) (v : T) (n : Nat) (h0 : s.length ≠ 0)
    (hr : rd s = .Ok (v, n)) : (after s n).length < s.length := by
  have := hp s v n h0 hr
  have h0' : s.val.length ≠ 0 := h0
  show (after s n).val.length < s.val.length
  rw [after_val, List.length_drop]; omega

/-- A list never has more items than octets. -/
theorem items_length {T E : Type} (rd : Slice U8 → core.result.Result (T × Nat) E) :
    ∀ (k : Nat) (s : Slice U8) (vs : List T), s.length = k → items rd s = .Ok vs →
      vs.length ≤ s.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s vs hk h
    unfold items at h
    by_cases h0 : s.length = 0
    · simp only [h0, ↓reduceDIte, core.result.Result.Ok.injEq] at h; subst h; simp
    · simp only [h0, ↓reduceDIte] at h
      split at h
      · rename_i v n _
        by_cases hn : 0 < n
        · simp only [hn, ↓reduceDIte] at h
          split at h
          · rename_i ws hw
            simp only [core.result.Result.Ok.injEq] at h; subst h
            have hlt : (after s n).length < k := by
              rw [← hk]
              have h0' : s.val.length ≠ 0 := h0
              show (after s n).val.length < s.val.length
              rw [after_val, List.length_drop]; omega
            have := ih _ hlt (after s n) ws rfl hw
            have ha : (after s n).val.length = s.val.length - n := by simp
            have h0' : s.val.length ≠ 0 := h0
            have hw' : ws.length ≤ (after s n).val.length := this
            show (v :: ws).length ≤ s.val.length
            rw [List.length_cons]; omega
          · simp at h
        · simp only [hn, ↓reduceDIte, core.result.Result.Ok.injEq] at h; subst h
          have h0' : s.val.length ≠ 0 := h0
          show [v].length ≤ s.val.length
          rw [List.length_singleton]; omega
      · simp at h

theorem usize_mod (x : Nat) (h : x < 2 ^ UScalarTy.Usize.numBits) : x % UScalar.size .Usize = x := by
  rw [UScalar.size_def]; exact Nat.mod_eq_of_lt h

/-- The loop of `count`, from any point of the list. -/
theorem count_loop_eq {T E : Type} (I : fictionet_pz.Read T E)
    (rd : Slice U8 → core.result.Result (T × Nat) E) (hI : Reads I rd) (hp : Progress rd) :
    ∀ (k : Nat) (it : fictionet_pz.Items T) (n : Usize), it.rest.length = k →
      ∃ r, fictionet_pz.count_loop I it n = ok r ∧
        match items rd it.rest with
        | .Ok vs => ∃ m : Usize, r = .Ok m ∧ m.val = (n.val + vs.length) % UScalar.size .Usize
        | .Err e => r = .Err e := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro it n hk
    rw [fictionet_pz.count_loop, next_eq I rd hI]
    unfold items
    by_cases h0 : it.rest.length = 0
    · refine ⟨.Ok n, by simp [h0], ?_⟩
      simp only [h0, ↓reduceDIte]
      refine ⟨n, rfl, ?_⟩
      simp [usize_mod _ n.hBounds]
    · simp only [h0, ↓reduceIte, ↓reduceDIte, bind_ok]
      cases hr : rd it.rest with
      | Err e => exact ⟨.Err e, by simp, rfl⟩
      | Ok p =>
        obtain ⟨v, m⟩ := p
        have hm : 0 < m := hp it.rest v m h0 hr
        have hc := next_consumes rd hp it.rest v m h0 hr
        obtain ⟨r, hr', hspec⟩ :=
          ih _ (by rw [← hk]; exact hc) { it with rest := after it.rest m }
            (core.num.Usize.wrapping_add n 1#usize) rfl
        refine ⟨r, by simp only [Std.lift, bind_ok]; exact hr', ?_⟩
        simp only [hm, ↓reduceDIte]
        cases hv : items rd (after it.rest m) with
        | Ok vs =>
          simp only [hv] at hspec
          obtain ⟨m', hr1, hm'⟩ := hspec
          refine ⟨m', hr1, ?_⟩
          rw [hm']
          simp only [core.num.Usize.wrapping_add, UScalar.wrapping_add_val_eq]
          rw [Nat.mod_add_mod]
          have h1 : (1#usize : Usize).val = 1 := by simp
          rw [h1, List.length_cons]
          congr 1
          omega
        | Err e =>
          simp only [hv] at hspec
          exact hspec

/-- `count`: the number of items `items` gives, or its error. The loop
ends: every item uses at least one octet. -/
theorem count_eq {T E : Type} (I : fictionet_pz.Read T E)
    (rd : Slice U8 → core.result.Result (T × Nat) E) (hI : Reads I rd) (hp : Progress rd)
    (s : Slice U8) :
    ∃ r, fictionet_pz.count I s = ok r ∧
      match items rd s with
      | .Ok vs => ∃ m : Usize, r = .Ok m ∧ m.val = vs.length
      | .Err e => r = .Err e := by
  obtain ⟨r, hr, hspec⟩ := count_loop_eq I rd hI hp s.length ⟨s, ()⟩ 0#usize rfl
  refine ⟨r, by simpa [fictionet_pz.count, fictionet_pz.Items.new] using hr, ?_⟩
  split at hspec
  · rename_i vs hvs
    simp only [hvs]
    obtain ⟨m, hm, hmv⟩ := hspec
    refine ⟨m, hm, ?_⟩
    have hl : vs.length ≤ s.val.length := items_length rd _ s vs rfl hvs
    have hs : s.val.length < 2 ^ UScalarTy.Usize.numBits := by
      have h3 := (Slice.len s).hBounds
      have h4 : (Slice.len s).val = s.val.length := by simp [Slice.len]
      rw [h4] at h3; exact h3
    have h00 : (0#usize : Usize).val = 0 := by simp
    rw [hmv, h00, Nat.zero_add]
    exact usize_mod _ (by omega)
  · rename_i e hvs
    simp [hvs, hspec]

/-! ## Choices -/

/-- The choice `I` reads its tag with `tagOf` and gives `sh` for a cut tag. -/
structure Chooses {C Tag E : Type} {N : Usize} (I : fictionet_pz.Choice C Tag E N)
    (tagOf : Std.Array U8 N → Tag) (sh : E) : Prop where
  from_wire : ∀ a, I.FromWireInst.from_wire a = ok (tagOf a)
  short : I.short = ok sh

/-- `choose`: `sh` when the tag is cut short; else the arm the tag selects,
on the octets after it. -/
theorem choose_eq {C Tag E : Type} {N : Usize} (I : fictionet_pz.Choice C Tag E N)
    (tagOf : Std.Array U8 N → Tag) (sh : E) (hI : Chooses I tagOf sh) (s : Slice U8) :
    fictionet_pz.choose I s =
      if h : s.length < N.val then ok (.Err sh) else I.arm (tagOf (headOf N s h)) (after s N.val) := by
  unfold fictionet_pz.choose
  rw [split_eq]
  by_cases h : s.length < N.val
  · simp [h, hI.short]
  · simp [h, hI.from_wire, drop_after]

/-! ## The length fields -/

theorem u8_counts : Counts fictionet_pz.U8.Insts.Fictionet_pzLength1 (fun l => l[0]!.val) := by
  refine ⟨fun a => ⟨a.val[0]!, ?_, ?_⟩⟩
  · simp [fictionet_pz.U8.Insts.Fictionet_pzLength1, fictionet_pz.U8.Insts.Fictionet_pzFromWire1,
      fictionet_pz.U8.Insts.Fictionet_pzFromWire1.from_wire, arr_index]
  · refine ⟨core.convert.num.FromUsizeU8.from a.val[0]!, rfl, ?_⟩
    simp [core.convert.num.FromUsizeU8.from_val_eq]

theorem u16_counts :
    Counts fictionet_pz.byteorder.U16.Insts.Fictionet_pzLength2
      (fun l => l[0]!.val * 256 + l[1]!.val) := by
  refine ⟨fun a => ⟨a, rfl, ?_⟩⟩
  refine ⟨core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes a), ?_, ?_⟩
  · simp [fictionet_pz.byteorder.U16.Insts.Fictionet_pzLength2,
      fictionet_pz.byteorder.U16.Insts.Fictionet_pzLength2.count, u16_get]
  · rw [core.convert.num.FromUsizeU16.from_val_eq]
    have hl := a.property
    match h : a.val, hl with
    | [x, y], _ =>
      have ha : a = Std.Array.make 2#usize [x, y] := Std.Array.ext _ _ (by simp [h])
      rw [ha, be16_val]
      simp

theorem u24_counts :
    Counts fictionet_pz.byteorder.U24.Insts.Fictionet_pzLength3
      (fun l => (l[0]!.val * 256 + l[1]!.val) * 256 + l[2]!.val) := by
  refine ⟨fun a => ⟨a, rfl, ?_⟩⟩
  have hl := a.property
  match h : a.val, hl with
  | [x, y, z], _ =>
    have ha : a = Std.Array.make 3#usize [x, y, z] := Std.Array.ext _ _ (by simp [h])
    subst ha
    refine ⟨UScalar.cast .Usize (core.num.U32.from_be_bytes (Std.Array.make 4#usize [0#u8, x, y, z])),
      ?_, ?_⟩
    · simp (disch := simp) only [fictionet_pz.byteorder.U24.Insts.Fictionet_pzLength3,
        fictionet_pz.byteorder.U24.Insts.Fictionet_pzLength3.count, fictionet_pz.byteorder.U24.get,
        arr_index, bind_ok]
      simp
    · have hb := be32_val 0#u8 x y z
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
      · rw [hb]; simp
      · rw [hb]
        have hx := x.hBounds; have hy := y.hBounds; have hz := z.hBounds
        have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) (by simp [UScalarTy.numBits, System.Platform.le_numBits])
        have h0 : (0#u8 : U8).val = 0 := rfl
        simp [UScalarTy.numBits] at hx hy hz
        omega

theorem u32_counts :
    Counts fictionet_pz.byteorder.U32.Insts.Fictionet_pzLength4
      (fun l => ((l[0]!.val * 256 + l[1]!.val) * 256 + l[2]!.val) * 256 + l[3]!.val) := by
  refine ⟨fun a => ⟨a, rfl, ?_⟩⟩
  have hl := a.property
  match h : a.val, hl with
  | [w, x, y, z], _ =>
    have ha : a = Std.Array.make 4#usize [w, x, y, z] := Std.Array.ext _ _ (by simp [h])
    subst ha
    refine ⟨UScalar.cast .Usize (core.num.U32.from_be_bytes (Std.Array.make 4#usize [w, x, y, z])),
      ?_, ?_⟩
    · simp [fictionet_pz.byteorder.U32.Insts.Fictionet_pzLength4,
        fictionet_pz.byteorder.U32.Insts.Fictionet_pzLength4.count, u32_get]
    · have hb := be32_val w x y z
      rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
      · rw [hb]; simp
      · simp [UScalarTy.numBits, System.Platform.le_numBits]

end Pz
