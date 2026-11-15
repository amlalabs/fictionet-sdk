import Feed

/-! The prefix integer of HPACK and QPACK (RFC 7541 section 5.1), proved on
the translation of `protocols/src/prefix_int.rs`. -/

open Aeneas Aeneas.Std Result

namespace PrefixInt

open Feed
open fictionet_protocols
open fictionet_protocols.prefix_int
open fictionet_codec.parse (Fed)

/-- What one call of the reader gives. -/
abbrev Read := core.result.Result (Usize × Fed U64) prefix_int.Error

/-! ## The mask -/

/-- A byte whose low one to eight bits are set, and no others. -/
def IsMask (m : U8) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ m.val = 2 ^ k - 1

theorem mask_spec (p : U8) : ∃ m, mask p = ok m ∧ IsMask m := by
  apply ok_of_spec
  unfold mask IsMask
  split
  · exact (WP.spec_ok _).mpr ⟨ 1, by omega, by omega, by simp ⟩
  · exact (WP.spec_ok _).mpr ⟨ 1, by omega, by omega, by simp ⟩
  · split
    · split
      · rename_i h2 h7
        step as ⟨ i, hval, hbv ⟩
        have hp : p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 ∨ p.val = 6 ∨ p.val = 7 := by
          scalar_tac
        have hsub := core.num.U8.wrapping_sub_val_eq i 1#u8
        refine ⟨ p.val, by omega, by omega, ?_ ⟩
        rw [hsub, hval]
        rcases hp with hp | hp | hp | hp | hp | hp <;>
          simp [hp, U8.size, U8.numBits]
      · exact (WP.spec_ok _).mpr ⟨ 8, by omega, by omega, by simp ⟩
    · exact (WP.spec_ok _).mpr ⟨ 8, by omega, by omega, by simp ⟩

/-! ## Reading -/

/-- No byte makes the reader panic, in any state. -/
theorem take_spec (s : Integer) (byte : U8) :
    Integer.take s byte ⦃ x => x.1 = .Ok none → x.2.given = s.given ⦄ := by
  unfold Integer.take
  split
  · obtain ⟨ m, hm, _ ⟩ := mask_spec s.prefix
    simp only [hm, bind_ok, lift]
    split <;> simp
  · rename_i shift _
    split
    · simp
    · have hs : shift.val < 64 := by scalar_tac
      simp only [lift, bind_ok]
      step as ⟨ placed, _, _ ⟩
      step as ⟨ back, _, _ ⟩
      split
      · simp
      · split
        · simp
        · split <;> simp_all

theorem take_total (s : Integer) (byte : U8) : ∃ r s1, Integer.take s byte = ok (r, s1) := by
  obtain ⟨ ⟨ r, s1 ⟩, h, _ ⟩ := ok_of_spec (take_spec s byte)
  exact ⟨ r, s1, h ⟩

/-- A byte that does not end the integer leaves the reader still reading. -/
theorem take_none {s s1 : Integer} {byte : U8} (h : Integer.take s byte = ok (.Ok none, s1)) :
    s1.given = s.given := by
  obtain ⟨ x, hx, hp ⟩ := ok_of_spec (take_spec s byte)
  rw [h] at hx
  simp only [ok.injEq] at hx
  subst hx
  exact hp rfl

/-- The reading loop, as a walk over the bytes that are left. -/
def readList : List U8 → Integer → Usize → Result (Read × Integer)
  | [], s, used => ok (.Ok (used, .Nothing), s)
  | byte :: rest, s, used => do
    let (r, s1) ← Integer.take s byte
    match r with
    | .Ok none => readList rest s1 (core.num.Usize.saturating_add used 1#usize)
    | .Ok (some value) =>
      ok (.Ok (core.num.Usize.saturating_add used 1#usize, .Last value), s1)
    | .Err e => ok (.Err e, s1)

theorem read_loop_step (it : core.slice.iter.Iter U8) (s : Integer) (used : Usize) :
    Integer.read_loop it s used = (do
      let r ← Integer.read_loop.body it s used
      match r with
      | .cont (it1, s1, used1) => Integer.read_loop it1 s1 used1
      | .done x => ok x) := by
  conv_lhs => unfold Integer.read_loop; rw [loop]
  dsimp only
  congr 1
  funext r
  rcases r with ⟨it1, s1, used1⟩ | x <;> simp [Integer.read_loop]

theorem read_loop_eq (slice : Slice U8) (i : Nat) (s : Integer) (used : Usize) :
    Integer.read_loop ⟨slice, i⟩ s used = readList (slice.val.drop i) s used := by
  generalize hk : slice.val.length - i = k
  induction k generalizing i s used with
  | zero =>
    have h : slice.val.drop i = [] := by simp; omega
    have hi : ¬ i < slice.val.length := by omega
    rw [h, read_loop_step]
    simp [Integer.read_loop.body, core.slice.iter.IteratorSliceIter.next, readList, hi]
  | succ k ih =>
    have hi : i < slice.val.length := by omega
    rw [List.drop_eq_getElem_cons hi, read_loop_step]
    simp [Integer.read_loop.body, core.slice.iter.IteratorSliceIter.next, readList, hi, lift]
    refine bind_ext fun ⟨ r, s1 ⟩ => ?_
    rcases r with (_ | value) | e <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    exact ih (i + 1) s1 _ (by omega)

/-- `read` on a reader that has given its integer uses nothing. -/
theorem read_given (s : Integer) (input : Slice U8) (h : s.given = true) :
    Integer.read s input = ok (.Ok (0#usize, .Nothing), s) := by
  simp [Integer.read, h]

theorem read_eq (s : Integer) (input : Slice U8) (h : s.given = false) :
    Integer.read s input = readList input.val s 0#usize := by
  simp [Integer.read, h,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, read_loop_eq]

theorem readList_none {byte : U8} {rest : List U8} {s s1 : Integer} {used : Usize}
    (h : Integer.take s byte = ok (.Ok none, s1)) :
    readList (byte :: rest) s used =
      readList rest s1 (core.num.Usize.saturating_add used 1#usize) := by
  simp [readList, h]

theorem readList_some {byte : U8} {rest : List U8} {s s1 : Integer} {used : Usize} {value : U64}
    (h : Integer.take s byte = ok (.Ok (some value), s1)) :
    readList (byte :: rest) s used =
      ok (.Ok (core.num.Usize.saturating_add used 1#usize, .Last value), s1) := by
  simp [readList, h]

theorem readList_err {byte : U8} {rest : List U8} {s s1 : Integer} {used : Usize}
    {e : prefix_int.Error} (h : Integer.take s byte = ok (.Err e, s1)) :
    readList (byte :: rest) s used = ok (.Err e, s1) := by
  simp [readList, h]

/-- No input makes the reader panic, in any state. -/
theorem readList_total (l : List U8) (s : Integer) (used : Usize) :
    ∃ r s1, readList l s used = ok (r, s1) := by
  induction l generalizing s used with
  | nil => exact ⟨ _, _, rfl ⟩
  | cons byte rest ih =>
    obtain ⟨ r, s1, h ⟩ := take_total s byte
    rcases r with (_ | value) | e
    · rw [readList_none h]
      exact ih s1 _
    · exact ⟨ _, _, readList_some h ⟩
    · exact ⟨ _, _, readList_err h ⟩

/-- What follows a first input: the second input, if the first ended inside
the integer. -/
def andThen (second : List U8) : Read × Integer → Result (Read × Integer)
  | (.Ok (n, .Nothing), s1) => readList second s1 n
  | x => ok x

theorem readList_append (first second : List U8) (s : Integer) (used : Usize) :
    readList (first ++ second) s used = Std.bind (readList first s used) (andThen second) := by
  induction first generalizing s used with
  | nil => simp [readList, andThen]
  | cons byte rest ih =>
    obtain ⟨ r, s1, ht ⟩ := take_total s byte
    rcases r with (_ | value) | e
    · rw [List.cons_append, readList_none ht, readList_none ht]
      exact ih s1 _
    · rw [List.cons_append, readList_some ht, readList_some ht]
      simp [andThen]
    · rw [List.cons_append, readList_err ht, readList_err ht]
      simp [andThen]

/-- A count that started at `used` instead of zero. -/
def bump (used : Usize) : Read → Read
  | .Ok (n, found) => .Ok (core.num.Usize.saturating_add used n, found)
  | .Err e => .Err e

/-- A result whose count started at `used` instead of zero. -/
def bumped (used : Usize) (x : Read × Integer) : Result (Read × Integer) :=
  ok (bump used x.1, x.2)

theorem readList_bump (l : List U8) (s : Integer) (used : Usize) :
    readList l s used = Std.bind (readList l s 0#usize) (bumped used) := by
  induction l generalizing s used with
  | nil => simp [readList, bump, bumped, usize_sat_zero]
  | cons byte rest ih =>
    obtain ⟨ r, s1, ht ⟩ := take_total s byte
    rcases r with (_ | value) | e
    · rw [readList_none ht, readList_none ht,
        ih s1 (core.num.Usize.saturating_add used 1#usize),
        ih s1 (core.num.Usize.saturating_add 0#usize 1#usize)]
      obtain ⟨ r2, s2, h2 ⟩ := readList_total rest s1 0#usize
      rw [h2]
      rcases r2 with ⟨ n, found ⟩ | e <;>
        simp [bump, bumped, usize_sat_assoc, usize_zero_sat]
    · rw [readList_some ht, readList_some ht]
      simp [bump, bumped, usize_zero_sat]
    · rw [readList_err ht, readList_err ht]
      simp [bump, bumped]

/-- The count never passes the bytes there were, and a reader still inside
its integer has used them all. -/
theorem readList_used (l : List U8) (s s1 : Integer) (n : Usize) (found : Fed U64)
    (h : readList l s 0#usize = ok (.Ok (n, found), s1)) (hl : l.length ≤ Usize.max) :
    n.val ≤ l.length ∧ (found = .Nothing → n.val = l.length) := by
  induction l generalizing s s1 n found with
  | nil =>
    simp only [readList, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨ ⟨ hn, _ ⟩, _ ⟩ := h
    subst hn
    simp
  | cons byte rest ih =>
    obtain ⟨ r, s2, ht ⟩ := take_total s byte
    simp only [List.length_cons] at hl ⊢
    have h1 : (1#usize).val = 1 := by simp
    have h0 : (0#usize).val = 0 := by simp
    rcases r with (_ | value) | e
    · rw [readList_none ht, readList_bump] at h
      obtain ⟨ r3, s3, h3 ⟩ := readList_total rest s2 0#usize
      rw [h3] at h
      simp only [bind_ok, bumped, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ hb, _ ⟩ := h
      rcases r3 with ⟨ m, found3 ⟩ | e
      · simp only [bump, core.result.Result.Ok.injEq, Prod.mk.injEq] at hb
        obtain ⟨ hn, hf ⟩ := hb
        have ⟨ hle, hall ⟩ := ih s2 s3 m found3 h3 (by omega)
        have hv := usize_sat_val (core.num.Usize.saturating_add 0#usize 1#usize) m
        rw [usize_zero_sat] at hn hv
        rw [hn] at hv
        subst hf
        constructor
        · omega
        · intro hnothing
          have := hall hnothing
          omega
      · simp [bump] at hb
    · rw [readList_some ht] at h
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨ ⟨ hn, hf ⟩, _ ⟩ := h
      have hv := usize_sat_val 0#usize 1#usize
      rw [hn] at hv
      subst hf
      constructor
      · omega
      · intro hnothing
        cases hnothing
    · rw [readList_err ht] at h
      simp at h

/-- A reader still inside its integer has not given it. -/
theorem readList_nothing (l : List U8) (s s1 : Integer) (used n : Usize)
    (h : readList l s used = ok (.Ok (n, .Nothing), s1)) : s1.given = s.given := by
  induction l generalizing s used with
  | nil =>
    simp only [readList, ok.injEq, Prod.mk.injEq] at h
    rw [h.2]
  | cons byte rest ih =>
    obtain ⟨ r, s2, ht ⟩ := take_total s byte
    rcases r with (_ | value) | e
    · rw [readList_none ht] at h
      rw [ih s2 _ h, take_none ht]
    · rw [readList_some ht] at h
      simp at h
    · rw [readList_err ht] at h
      simp at h

/-! ## Reading: the theorems -/

/-- **No panic.** In every state and on every input, `read` returns: it gives
a result or one of its own errors, and never panics. -/
theorem read_total (s : Integer) (input : Slice U8) :
    ∃ r s1, Integer.read s input = ok (r, s1) := by
  by_cases h : s.given = true
  · exact ⟨ _, _, read_given s input h ⟩
  · rw [read_eq s input (by simpa using h)]
    exact readList_total _ _ _

/-- **Any split.** Feed a reader, in any state, an input cut in two at any
place. An error or the integer found in the first part is what the whole
input gives. Otherwise the first part is used up, and the whole input gives
what the second part then gives, its count added to the first part's. -/
theorem read_split (s : Integer) (first second whole : Slice U8)
    (hwhole : whole.val = first.val ++ second.val) (hs : s.given = false) :
    ∃ r1 s1, Integer.read s first = ok (r1, s1) ∧
      match r1 with
      | .Err e => Integer.read s whole = ok (.Err e, s1)
      | .Ok (n, .Nothing) =>
        n.val = first.val.length ∧ s1.given = false ∧
        ∃ r2 s2, Integer.read s1 second = ok (r2, s2) ∧
          match r2 with
          | .Err e => Integer.read s whole = ok (.Err e, s2)
          | .Ok (m, found) =>
            ∃ k : Usize, k.val = n.val + m.val ∧
              Integer.read s whole = ok (.Ok (k, found), s2)
      | .Ok (n, found) => Integer.read s whole = ok (.Ok (n, found), s1) := by
  rw [read_eq s first hs, read_eq s whole hs, hwhole, readList_append]
  obtain ⟨ r1, s1, h1 ⟩ := readList_total first.val s 0#usize
  refine ⟨ r1, s1, h1, ?_ ⟩
  rw [h1]
  have hlen : first.val.length + second.val.length ≤ Usize.max := by
    have := whole.property
    rw [hwhole, List.length_append] at this
    exact this
  rcases r1 with ⟨ n, found ⟩ | e
  · rcases found with _ | value | value
    · have hgiven : s1.given = false := by
        rw [readList_nothing _ _ _ _ _ h1, hs]
      have hn := (readList_used _ _ _ _ _ h1 (by omega)).2 rfl
      refine ⟨ hn, hgiven, ?_ ⟩
      rw [read_eq s1 second hgiven]
      obtain ⟨ r2, s2, h2 ⟩ := readList_total second.val s1 0#usize
      refine ⟨ r2, s2, h2, ?_ ⟩
      simp only [bind_ok, andThen]
      rw [readList_bump, h2]
      rcases r2 with ⟨ m, found2 ⟩ | e
      · have hm := (readList_used _ _ _ _ _ h2 (by omega)).1
        refine ⟨ core.num.Usize.saturating_add n m, ?_, ?_ ⟩
        · rw [usize_sat_val]
          omega
        · simp [bumped, bump]
      · simp [bumped, bump]
    · simp [andThen]
    · simp [andThen]
  · simp [andThen]

/-! ## Writing -/

/-- The bytes an emitter has left to write: what `next` gives, call after
call, until it gives none. -/
abbrev Wire := Writes PutInteger.next

theorem write_loop_eq (p : PutInteger) (out : Slice U8) (written : Usize) :
    PutInteger.write_loop p out written = writeLoop PutInteger.next (p, out, written) := by
  rfl

theorem next_first {p : PutInteger} {b : U8} (h : p.first = some b) :
    PutInteger.next p = ok (some b, { p with first := none }) := by
  simp [PutInteger.next, h]

theorem next_done {p : PutInteger} (h1 : p.first = none) (h2 : p.rest = none) :
    PutInteger.next p = ok (none, p) := by
  obtain ⟨ first, rest ⟩ := p
  simp only at h1 h2
  subst h1 h2
  simp [PutInteger.next]

theorem next_small {p : PutInteger} {r : U64} (h1 : p.first = none) (h2 : p.rest = some r)
    (hr : r.val < 128) :
    PutInteger.next p = ok (some (UScalar.cast .U8 r), { first := none, rest := none }) := by
  have hge : ¬ r ≥ 128#u64 := by scalar_tac
  simp [PutInteger.next, h1, h2, hge, lift]

theorem next_big {p : PutInteger} {r : U64} (h1 : p.first = none) (h2 : p.rest = some r)
    (hr : 128 ≤ r.val) :
    ∃ r1 : U64, r1.val = r.val / 128 ∧
      PutInteger.next p =
        ok (some (UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8),
          { first := none, rest := some r1 }) := by
  have hge : r ≥ 128#u64 := by scalar_tac
  obtain ⟨ r1, hshift, hval, _ ⟩ :=
    ok_of_spec (U64.ShiftRight_IScalar_spec r 7#i32 (by simp) (by simp))
  refine ⟨ r1, ?_, ?_ ⟩
  · rw [hval]
    simp [Nat.shiftRight_eq_div_pow]
  · simp [PutInteger.next, h1, h2, hge, hshift, lift]

/-- An emitter has nothing left to write exactly when both its parts are
gone, which is when `write` says it is done. -/
theorem wire_done_iff {p : PutInteger} {l : List U8} (hw : Wire p l) :
    (p.first = none ∧ p.rest = none) ↔ l = [] := by
  constructor
  · rintro ⟨ h1, h2 ⟩
    exact Writes.unique hw (Writes.done (next_done h1 h2))
  · intro hl
    subst hl
    cases hw with
    | done hn =>
      cases hfirst : p.first with
      | some b =>
        rw [next_first hfirst] at hn
        simp at hn
      | none =>
        cases hrest : p.rest with
        | none => exact ⟨ rfl, rfl ⟩
        | some r =>
          by_cases hr : r.val < 128
          · rw [next_small hfirst hrest hr] at hn
            simp at hn
          · obtain ⟨ r1, _, hnext ⟩ := next_big hfirst hrest (by omega)
            rw [hnext] at hn
            simp at hn

/-- **Writing, in any room.** `write` puts the bytes the emitter has left at
the start of the room, as many as fit. It says it is done exactly when all
of them fit, and it is left with the ones that did not. -/
theorem write_spec (p : PutInteger) (out : Slice U8) (l : List U8) (hw : Wire p l) :
    ∃ n p1 out1,
      PutInteger.write p out = ok ((n, decide (l.length ≤ out.val.length)), p1, out1) ∧
      n.val = min l.length out.val.length ∧
      out1.val = l.take out.val.length ++ out.val.drop l.length ∧
      Wire p1 (l.drop out.val.length) := by
  obtain ⟨ p1, out1, n, hloop, hn, hout, hrest ⟩ :=
    writeLoop_spec PutInteger.next p out 0#usize l [] out.val hw (by simp) (by simp)
  refine ⟨ n, p1, out1, ?_, by simpa using hn, by simpa using hout, hrest ⟩
  have hdone := wire_done_iff hrest
  rw [List.drop_eq_nil_iff] at hdone
  unfold PutInteger.write
  rw [write_loop_eq, hloop]
  cases hfirst : p1.first <;> cases hrest2 : p1.rest <;> simp_all

/-! ## Bytes -/

/-- The low seven bits of a byte. -/
theorem low7 (b : U8) : (b &&& 127#u8).val = b.val % 128 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

/-- The top bit of a byte is clear exactly when the byte is under 128. -/
theorem top_clear (b : U8) : b &&& 128#u8 = 0#u8 ↔ b.val < 128 := by
  have hbits : ∀ n, n < 256 → (n &&& 128 = 0 ↔ n < 128) := by decide +kernel
  have hb : b.val < 256 := by scalar_tac
  have h128 : (128#u8).val = 128 := by simp
  have h0 : (0#u8).val = 0 := by simp
  constructor
  · intro h
    have hv := congrArg UScalar.val h
    rw [UScalar.val_and, h128, h0] at hv
    exact (hbits b.val hb).mp hv
  · intro h
    apply u8_eq
    rw [UScalar.val_and, h128, h0]
    exact (hbits b.val hb).mpr h

/-- The byte the emitter writes when more follow: seven bits under a set
top bit. -/
theorem big_byte (r : U64) :
    (UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8).val = r.val % 128 + 128 := by
  have h1 : (r &&& 127#u64).val = r.val % 128 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod r.val 7
  have h2 : (UScalar.cast .U8 (r &&& 127#u64)).val = r.val % 128 := by
    rw [UScalar.cast_val_eq, h1]
    simp only [UScalarTy.numBits]
    omega
  have h3 : (128#u8).val = 2 ^ 7 := by simp
  have h4 := Nat.two_pow_add_eq_or_of_lt (by omega : r.val % 128 < 2 ^ 7) 1
  rw [Nat.mul_one] at h4
  rw [UScalar.val_or, h2, h3, Nat.or_comm, ← h4]
  omega

/-- The byte the emitter writes last. -/
theorem small_byte (r : U64) (hr : r.val < 128) : (UScalar.cast .U8 r).val = r.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  omega

/-- Flags clear of a mask of `k` bits have their low `k` bits clear. -/
theorem flags_clear (flags m : U8) (k : Nat) (hk : m.val = 2 ^ k - 1)
    (hf : flags &&& m = 0#u8) : flags.val % 2 ^ k = 0 := by
  have hv := congrArg UScalar.val hf
  have h0 : (0#u8).val = 0 := by simp
  rw [UScalar.val_and, hk, Nat.and_two_pow_sub_one_eq_mod, h0] at hv
  exact hv

/-- Under a mask, flags clear of the mask leave a number below the mask as
it is. -/
theorem first_small (flags v m : U8) (hm : IsMask m) (hf : flags &&& m = 0#u8)
    (hv : v.val < m.val) : (flags ||| v) &&& m = v := by
  obtain ⟨ k, _, _, hk ⟩ := hm
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hflags := flags_clear flags m k hk hf
  apply u8_eq
  rw [UScalar.val_and, UScalar.val_or, hk, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow,
    hflags, Nat.zero_or]
  exact Nat.mod_eq_of_lt (by omega)

/-- Under a mask, flags clear of the mask leave the mask itself as it is. -/
theorem first_big (flags m : U8) (hm : IsMask m) (hf : flags &&& m = 0#u8) :
    (flags ||| m) &&& m = m := by
  obtain ⟨ k, _, _, hk ⟩ := hm
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hflags := flags_clear flags m k hk hf
  apply u8_eq
  rw [UScalar.val_and, UScalar.val_or, hk, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow,
    hflags, Nat.zero_or]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## One byte after the prefix byte -/

theorem take_first (s : Integer) (b m : U8) (hs : s.shift = none)
    (hm : mask s.prefix = ok m) :
    Integer.take s b = ok (
      if (b &&& m) != m
      then (.Ok (some (core.convert.num.FromU64U8.from (b &&& m))),
        { s with value := core.convert.num.FromU64U8.from (b &&& m), given := true })
      else (.Ok none,
        { s with value := core.convert.num.FromU64U8.from (b &&& m), shift := some 0#u8 })) := by
  unfold Integer.take
  simp only [hs, hm, bind_ok, lift]
  split <;> rfl

/-- A byte after the prefix byte adds its seven bits above the ones read,
and ends the integer if its top bit is clear. -/
theorem take_more (s : Integer) (sh b : U8) (hs : s.shift = some sh) (hsh : sh.val ≤ 63)
    (hsum : s.value.val + b.val % 128 * 2 ^ sh.val < 2 ^ 64) :
    ∃ v : U64, v.val = s.value.val + b.val % 128 * 2 ^ sh.val ∧
      Integer.take s b = ok (
        if b.val < 128
        then (.Ok (some v), { s with value := v, given := true })
        else (.Ok none,
          { s with value := v, shift := some (core.num.U8.saturating_add sh 7#u8) })) := by
  have hnot : ¬ sh > 63#u8 := by scalar_tac
  have hlow : (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = b.val % 128 := by
    rw [core.convert.num.FromU64U8.from_val_eq, low7]
  generalize hlowdef : core.convert.num.FromU64U8.from (b &&& 127#u8) = low at hlow
  have hpow : 0 < 2 ^ sh.val := Nat.two_pow_pos _
  have hfit : low.val * 2 ^ sh.val < 2 ^ 64 := by
    rw [hlow]
    omega
  obtain ⟨ placed, hplaced, hpv, _ ⟩ := ok_of_spec (U64.ShiftLeft_spec low sh (by scalar_tac))
  have hpv' : placed.val = low.val * 2 ^ sh.val := by
    rw [hpv, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    simpa [U64.size, U64.numBits] using hfit
  obtain ⟨ back, hback, hbv, _ ⟩ := ok_of_spec (U64.ShiftRight_spec placed sh (by scalar_tac))
  have hback' : back = low := by
    apply u64_eq
    rw [hbv, hpv', Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ hpow]
  have hadd := U64.checked_add_bv_spec s.value placed
  cases hc : U64.checked_add s.value placed with
  | none =>
    rw [hc] at hadd
    have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    simp only at hadd
    rw [hpv', hlow] at hadd
    omega
  | some v =>
    rw [hc] at hadd
    obtain ⟨ _, hv, _ ⟩ := hadd
    refine ⟨ v, by rw [hv, hpv', hlow], ?_ ⟩
    have htop := top_clear b
    unfold Integer.take
    simp only [hs, hnot, hlowdef, lift, bind_ok, hplaced, hback, hback', hc]
    by_cases hb : b.val < 128
    · simp [hb, htop.mpr hb]
    · have : ¬ (b &&& 128#u8 = 0#u8) := fun h => hb (htop.mp h)
      simp [hb, this]

/-! ## The bytes after the prefix byte -/

theorem size_loop_small (r : U64) (c : Usize) (hr : r.val < 128) :
    PutInteger.size_loop r c = ok c := by
  have hge : ¬ r ≥ 128#u64 := by scalar_tac
  unfold PutInteger.size_loop
  rw [loop]
  simp [PutInteger.size_loop.body, hge]

theorem size_loop_big (r r1 : U64) (c : Usize) (hr : 128 ≤ r.val) (hshift : r >>> 7#i32 = ok r1) :
    PutInteger.size_loop r c =
      PutInteger.size_loop r1 (core.num.Usize.saturating_add c 1#usize) := by
  have hge : r ≥ 128#u64 := by scalar_tac
  unfold PutInteger.size_loop
  conv_lhs => rw [loop]
  simp [PutInteger.size_loop.body, hge, hshift, lift]

/-- The emitter with only `r` left writes bytes that the reader, `i` bytes
past the prefix byte, adds to its number as `r` times 128 to the `i`, ending
on the last of them. `size_loop` counts those bytes. -/
theorem tail_spec (n : Nat) : ∀ (r : U64) (p : PutInteger) (i : Nat), r.val = n →
    p.first = none → p.rest = some r → r.val * 2 ^ (7 * i) < 2 ^ 64 → (1 ≤ r.val ∨ i = 0) →
    ∃ l, Wire p l ∧ l.length + i ≤ 10 ∧ 1 ≤ l.length ∧
      (∀ c : Usize, c.val + l.length ≤ Usize.max →
        ∃ c1, PutInteger.size_loop r c = ok c1 ∧ c1.val + 1 = c.val + l.length) ∧
      (∀ (s : Integer) (sh : U8) (tail : List U8), s.shift = some sh → sh.val = 7 * i →
        s.value.val + r.val * 2 ^ (7 * i) < 2 ^ 64 →
        ∃ (v : U64) (c : Usize) (s1 : Integer),
          v.val = s.value.val + r.val * 2 ^ (7 * i) ∧ c.val = l.length ∧
          readList (l ++ tail) s 0#usize = ok (.Ok (c, .Last v), s1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r p i hn h1 h2 hfit hpos
  have h0 : (0#usize).val = 0 := by simp
  have h1u : (1#usize).val = 1 := by simp
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hi : i ≤ 9 := by
    rcases hpos with hpos | hpos
    · by_contra hcon
      have hp : 2 ^ 70 ≤ 2 ^ (7 * i) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : 2 ^ (7 * i) ≤ r.val * 2 ^ (7 * i) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · omega
  by_cases hr : r.val < 128
  · refine ⟨ [UScalar.cast .U8 r],
      Writes.byte (next_small h1 h2 hr) (Writes.done (next_done rfl rfl)),
      by simp only [List.length_singleton]; omega, by simp, ?_, ?_ ⟩
    · intro c hc
      exact ⟨ c, size_loop_small r c hr, by simp ⟩
    · intro s sh tail hs hsh hsum
      have hb := small_byte r hr
      have hmod : (UScalar.cast .U8 r).val % 128 = r.val := by rw [hb]; omega
      obtain ⟨ v, hv, htake ⟩ := take_more s sh (UScalar.cast .U8 r) hs (by omega)
        (by rw [hmod, hsh]; exact hsum)
      rw [ite_pos (by rw [hb]; exact hr)] at htake
      refine ⟨ v, core.num.Usize.saturating_add 0#usize 1#usize,
        { s with value := v, given := true }, ?_, ?_, ?_ ⟩
      · rw [hv, hmod, hsh]
      · rw [usize_sat_val]
        simp only [List.length_singleton]
        omega
      · rw [List.singleton_append, readList_some htake]
  · obtain ⟨ r1, hr1, hnext ⟩ := next_big h1 h2 (by omega)
    have hshift : r >>> 7#i32 = ok r1 := by
      obtain ⟨ r2, hshift, hval, _ ⟩ :=
        ok_of_spec (U64.ShiftRight_IScalar_spec r 7#i32 (by simp) (by simp))
      have : r2 = r1 := by
        apply u64_eq
        rw [hval, hr1]
        simp [Nat.shiftRight_eq_div_pow]
      rw [hshift, this]
    have hpow : 2 ^ (7 * (i + 1)) = 2 ^ (7 * i) * 128 := by
      rw [show 7 * (i + 1) = 7 * i + 7 by ring, pow_add]
      norm_num
    have hsplit : r.val % 128 * 2 ^ (7 * i) + r1.val * 2 ^ (7 * (i + 1)) = r.val * 2 ^ (7 * i) := by
      rw [hpow, hr1]
      have hd := Nat.div_add_mod r.val 128
      conv_rhs => rw [← hd]
      ring
    obtain ⟨ l, hw, hlen, hpos1, hsize, hread ⟩ :=
      ih r1.val (by omega) r1 { first := none, rest := some r1 } (i + 1) rfl rfl rfl
        (by omega) (Or.inl (by omega))
    refine ⟨ (UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8) :: l, Writes.byte hnext hw,
      by simp only [List.length_cons]; omega, by simp, ?_, ?_ ⟩
    · intro c hc
      simp only [List.length_cons] at hc ⊢
      have hsat := usize_sat_val c 1#usize
      obtain ⟨ c1, hloop, hc1 ⟩ := hsize (core.num.Usize.saturating_add c 1#usize) (by omega)
      exact ⟨ c1, by rw [size_loop_big r r1 c (by omega) hshift, hloop], by omega ⟩
    · intro s sh tail hs hsh hsum
      have hb := big_byte r
      have hmod : (UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8).val % 128 = r.val % 128 := by
        rw [hb]; omega
      obtain ⟨ v, hv, htake ⟩ := take_more s sh _ hs (by omega)
        (by rw [hmod, hsh]; omega)
      rw [ite_neg (by rw [hb]; omega)] at htake
      have hsh1 := u8_sat_add_val sh 7#u8
      have h7 : (7#u8).val = 7 := by simp
      obtain ⟨ v2, c2, s2, hv2, hc2, hlist ⟩ :=
        hread { s with value := v, shift := some (core.num.U8.saturating_add sh 7#u8) }
          (core.num.U8.saturating_add sh 7#u8) tail rfl (by omega)
          (by simp only; rw [hv, hmod, hsh]; omega)
      refine ⟨ v2, core.num.Usize.saturating_add (core.num.Usize.saturating_add 0#usize 1#usize) c2,
        s2, ?_, ?_, ?_ ⟩
      · rw [hv2]
        simp only
        rw [hv, hmod, hsh]
        omega
      · rw [usize_sat_val, usize_sat_val]
        simp only [List.length_cons]
        omega
      · rw [List.cons_append, readList_none htake, readList_bump, hlist]
        simp [bumped, bump]

/-! ## What is written reads back -/

theorem new_spec (pfx flags : U8) (value : U64) (m : U8) (hm : mask pfx = ok m) :
    PutInteger.new pfx flags value = ok (
      if flags &&& m != 0#u8 then .Err .Flags
      else if value < UScalar.cast .U64 m
      then .Ok { first := some (flags ||| UScalar.cast .U8 value), rest := none }
      else .Ok ⟨ some (flags ||| m),
        some (core.num.U64.saturating_sub value (UScalar.cast .U64 m)) ⟩) := by
  unfold PutInteger.new
  simp only [hm, bind_ok, lift]
  split
  · rfl
  · split <;> rfl

/-- **Flags.** `PutInteger::new` refuses exactly the flags that have a bit
inside the prefix, and never panics. -/
theorem new_flags (pfx flags : U8) (value : U64) :
    ∃ m, mask pfx = ok m ∧
      ((flags &&& m ≠ 0#u8 ∧ PutInteger.new pfx flags value = ok (.Err .Flags)) ∨
       (flags &&& m = 0#u8 ∧ ∃ p, PutInteger.new pfx flags value = ok (.Ok p))) := by
  obtain ⟨ m, hm, _ ⟩ := mask_spec pfx
  refine ⟨ m, hm, ?_ ⟩
  rw [new_spec pfx flags value m hm]
  by_cases hf : flags &&& m = 0#u8
  · right
    refine ⟨ hf, ?_ ⟩
    simp only [hf, bne_self_eq_false, Bool.false_eq_true, ite_false]
    split <;> exact ⟨ _, rfl ⟩
  · left
    exact ⟨ hf, by simp [hf] ⟩

/-- **Round trip, on the bytes.** An emitter made for `value` has between one
and eleven bytes to write, `size` counts them, and a new reader for the same
prefix, fed those bytes and anything after them, gives back `value` and has
used exactly those bytes. -/
theorem wire_read (pfx flags : U8) (value : U64) (p : PutInteger)
    (hnew : PutInteger.new pfx flags value = ok (.Ok p)) :
    ∃ l, Wire p l ∧ 1 ≤ l.length ∧ l.length ≤ 11 ∧
      (∃ n, PutInteger.size pfx value = ok n ∧ n.val = l.length) ∧
      ∀ (tail : List U8) (input : Slice U8), input.val = l ++ tail →
        ∃ (n : Usize) (s0 s1 : Integer), Integer.new pfx = ok s0 ∧ n.val = l.length ∧
          Integer.read s0 input = ok (.Ok (n, .Last value), s1) := by
  obtain ⟨ m, hm, hmask ⟩ := mask_spec pfx
  have h0 : (0#usize).val = 0 := by simp
  have h1u : (1#usize).val = 1 := by simp
  have h2u : (2#usize).val = 2 := by simp
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hcast : (UScalar.cast .U64 m).val = m.val := by simp
  have hvalue : value.val < 2 ^ 64 := by scalar_tac
  rw [new_spec pfx flags value m hm] at hnew
  by_cases hf : flags &&& m = 0#u8
  swap
  · simp [hf] at hnew
  simp only [hf, bne_self_eq_false, Bool.false_eq_true, ite_false, ok.injEq] at hnew
  have hstart : Integer.new pfx = ok { «prefix» := pfx, value := 0#u64, shift := none, given := false } := rfl
  by_cases hlt : value < UScalar.cast .U64 m
  · have hv : value.val < m.val := by scalar_tac
    simp only [hlt, ite_true, core.result.Result.Ok.injEq] at hnew
    subst hnew
    have hbyte : (UScalar.cast .U8 value).val = value.val := by
      rw [UScalar.cast_val_eq]
      simp only [UScalarTy.numBits]
      have : m.val < 256 := by scalar_tac
      omega
    have hand := first_small flags (UScalar.cast .U8 value) m hmask hf (by rw [hbyte]; exact hv)
    refine ⟨ [flags ||| UScalar.cast .U8 value],
      Writes.byte (next_first rfl) (Writes.done (next_done rfl rfl)), by simp, by simp, ?_, ?_ ⟩
    · refine ⟨ 1#usize, ?_, by simp ⟩
      have hnot : ¬ m.val ≤ value.val := by omega
      simp [PutInteger.size, hm, lift, hnot]
    · intro tail input hinput
      refine ⟨ core.num.Usize.saturating_add 0#usize 1#usize, _,
        { «prefix» := pfx, value := value, shift := none, given := true }, hstart, ?_, ?_ ⟩
      · rw [usize_sat_val]
        simp only [List.length_singleton]
        omega
      · have hne : ((flags ||| UScalar.cast .U8 value) &&& m != m) = true := by
          rw [hand]
          simp only [bne_iff_ne, ne_eq]
          intro heq
          rw [← heq, hbyte] at hv
          omega
        have hfrom : core.convert.num.FromU64U8.from
            ((flags ||| UScalar.cast .U8 value) &&& m) = value := by
          apply u64_eq
          rw [hand, core.convert.num.FromU64U8.from_val_eq, hbyte]
        have htake := take_first
          { «prefix» := pfx, value := 0#u64, shift := none, given := false }
          (flags ||| UScalar.cast .U8 value) m rfl hm
        rw [ite_pos hne, hfrom] at htake
        rw [read_eq _ _ rfl, hinput, List.singleton_append, readList_some htake]
  · have hv : m.val ≤ value.val := by scalar_tac
    simp only [hlt, ite_false, core.result.Result.Ok.injEq] at hnew
    subst hnew
    have hr := u64_sat_sub_val value (UScalar.cast .U64 m)
    rw [hcast] at hr
    obtain ⟨ l, hw, hlen, hpos, hsize, hread ⟩ :=
      tail_spec _ (core.num.U64.saturating_sub value (UScalar.cast .U64 m))
        { first := none,
          rest := some (core.num.U64.saturating_sub value (UScalar.cast .U64 m)) }
        0 rfl rfl rfl (by rw [hr]; omega) (Or.inr rfl)
    refine ⟨ (flags ||| m) :: l, Writes.byte (next_first rfl) hw, by simp,
      by simp only [List.length_cons]; omega, ?_, ?_ ⟩
    · obtain ⟨ c1, hloop, hc1 ⟩ := hsize 2#usize (by omega)
      refine ⟨ c1, ?_, by simp only [List.length_cons]; omega ⟩
      simp [PutInteger.size, hm, lift, hloop, hv]
    · intro tail input hinput
      have hand := first_big flags m hmask hf
      have htake := take_first
        { «prefix» := pfx, value := 0#u64, shift := none, given := false }
        (flags ||| m) m rfl hm
      rw [ite_neg (by rw [hand]; simp)] at htake
      have hmval : (core.convert.num.FromU64U8.from ((flags ||| m) &&& m)).val = m.val := by
        rw [hand, core.convert.num.FromU64U8.from_val_eq]
      have hz : (0#u8).val = 0 := by simp
      obtain ⟨ v, c, s1, hvv, hc, hlist ⟩ :=
        hread
          { «prefix» := pfx, value := core.convert.num.FromU64U8.from ((flags ||| m) &&& m),
            shift := some 0#u8, given := false }
          0#u8 tail rfl (by simp) (by simp only; rw [hmval, hr]; omega)
      have hveq : v = value := by
        apply u64_eq
        rw [hvv]
        simp only
        rw [hmval, hr]
        omega
      subst hveq
      refine ⟨ core.num.Usize.saturating_add (core.num.Usize.saturating_add 0#usize 1#usize) c,
        _, s1, hstart, ?_, ?_ ⟩
      · rw [usize_sat_val, usize_sat_val]
        simp only [List.length_cons]
        omega
      · rw [read_eq _ _ rfl, hinput, List.cons_append, readList_none htake, readList_bump, hlist]
        simp [bumped, bump]

/-- **Round trip.** Make an emitter for any prefix, flags and value, and let
it write into any room. `size` gives how many bytes the integer takes, one
to eleven. `write` says it is done exactly when the room holds that many,
and then a new reader for the same prefix, fed the bytes written and
anything after them, gives back the value and has used exactly the bytes
written. -/
theorem write_then_read (pfx flags : U8) (value : U64) (p : PutInteger)
    (hnew : PutInteger.new pfx flags value = ok (.Ok p)) (out : Slice U8) :
    ∃ (size n : Usize) (done : Bool) (p1 : PutInteger) (out1 : Slice U8),
      PutInteger.size pfx value = ok size ∧ 1 ≤ size.val ∧ size.val ≤ 11 ∧
      PutInteger.write p out = ok ((n, done), p1, out1) ∧
      n.val = min size.val out.val.length ∧
      (done = true ↔ size.val ≤ out.val.length) ∧
      (done = true → ∀ (input : Slice U8) (tail : List U8),
        input.val = out1.val.take n.val ++ tail →
        ∃ s0 s1, Integer.new pfx = ok s0 ∧
          Integer.read s0 input = ok (.Ok (n, .Last value), s1)) := by
  obtain ⟨ l, hw, hpos, hlen, ⟨ size, hsize, hsizev ⟩, hread ⟩ := wire_read pfx flags value p hnew
  obtain ⟨ n, p1, out1, hwrite, hn, hout, _ ⟩ := write_spec p out l hw
  refine ⟨ size, n, _, p1, out1, hsize, by omega, by omega, hwrite, by omega, by simp [hsizev],
    ?_ ⟩
  intro hdone input tail hinput
  have hfit : l.length ≤ out.val.length := by simpa using hdone
  have htake : out1.val.take n.val = l := by
    rw [hout, hn, Nat.min_eq_left hfit, List.take_of_length_le hfit, List.take_left']
    rfl
  rw [htake] at hinput
  obtain ⟨ n2, s0, s1, hs0, hn2, hres ⟩ := hread tail input hinput
  have : n2 = n := by
    apply usize_eq
    omega
  subst this
  exact ⟨ s0, s1, hs0, hres ⟩

end PrefixInt
