import Feed

/-! The variable-length integer of QUIC (RFC 9000 section 16), proved on the
translation of the `varint` module of `protocols/src/quic.rs`. -/

open Aeneas Aeneas.Std Result

namespace QuicVarint

open Feed
open fictionet_proto_quic
open fictionet_proto_quic.quic.varint
open fictionet_codec.parse (Fed)
open fictionet_codec.error (Flaw)

/-! ## Reading -/

/-- What the first byte of an integer starts: its low six bits are the top
of the number, and its top two bits say how many bytes the integer has. -/
theorem take_first (s : Integer) (b : U8) (h : s.have = 0#u8) :
    ∃ (w : U8) (v0 : U64), w.val = 2 ^ (b.val / 64) % 256 ∧
      v0.val = b.val % 64 ∧
      Integer.take s b = ok (
        if w = 1#u8
        then (some ⟨ v0, w ⟩, ⟨ v0, 1#u8, w, true, s.out ⟩)
        else (none, ⟨ v0, 1#u8, w, s.given, s.out ⟩)) := by
  obtain ⟨ top, htop, htopv, htopbv ⟩ :=
    ok_of_spec (U8.ShiftRight_IScalar_spec b 6#i32 (by simp) (by simp))
  have htoplt : top.val < 8 := by
    rw [htopv]
    have : b.val < 256 := by scalar_tac
    simp [Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨ w, hw, hwv, _ ⟩ := ok_of_spec (U8.ShiftLeft_spec 1#u8 top htoplt)
  have hsat : core.num.U8.saturating_add 0#u8 1#u8 = 1#u8 := by
    apply u8_eq
    rw [u8_sat_add_val]
    simp
  have h6 : (6#i32).toNat = 6 := by rfl
  have h1 : (1#u8).val = 1 := by simp
  have hsize : U8.size = 256 := by simp [U8.size, U8.numBits]
  rw [h6, Nat.shiftRight_eq_div_pow] at htopv
  refine ⟨ w, core.convert.num.FromU64U8.from (b &&& 63#u8), ?_, ?_, ?_ ⟩
  · rw [hwv, htopv, h1, Nat.shiftLeft_eq, Nat.one_mul, hsize]
  · rw [core.convert.num.FromU64U8.from_val_eq, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.val 6
  · unfold Integer.take
    simp only [h, ite_true, htop, hw, bind_ok, lift, hsat]
    by_cases hone : w = 1#u8
    · simp [hone]
    · have hv : ¬ w.val = 1 := fun h => hone (u8_eq (by rw [h]; simp))
      simp [hone, hv]

/-- What a later byte does: it goes under the bytes read so far, and ends
the integer if it is the last the first byte promised. -/
theorem take_next (s : Integer) (b : U8) (h : s.have ≠ 0#u8) :
    ∃ v : U64, (s.value.val < 2 ^ 56 → v.val = s.value.val * 256 + b.val) ∧
      Integer.take s b = ok (
        if core.num.U8.saturating_add s.have 1#u8 = s.width
        then (some { value := v, width := s.width },
          { value := v, «have» := core.num.U8.saturating_add s.have 1#u8, width := s.width,
            given := true, out := s.out })
        else (none,
          { s with value := v, «have» := core.num.U8.saturating_add s.have 1#u8 })) := by
  obtain ⟨ up, hup, hupv, _ ⟩ :=
    ok_of_spec (U64.ShiftLeft_IScalar_spec s.value 8#i32 (by simp) (by simp))
  refine ⟨ up ||| core.convert.num.FromU64U8.from b, ?_, ?_ ⟩
  · intro hroom
    have h8 : (8#i32).toNat = 8 := by rfl
    have hsize : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    have hb : b.val < 2 ^ 8 := by scalar_tac
    rw [h8, Nat.shiftLeft_eq, hsize, Nat.mod_eq_of_lt (by omega)] at hupv
    rw [UScalar.val_or, core.convert.num.FromU64U8.from_val_eq, hupv, Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt hb]
  · unfold Integer.take
    simp only [h, ite_false, hup, bind_ok, lift]
    by_cases hlast : core.num.U8.saturating_add s.have 1#u8 = s.width
    · simp [hlast]
    · have : (core.num.U8.saturating_add s.have 1#u8 != s.width) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact hlast
      have hv : ¬ (core.num.U8.saturating_add s.have 1#u8).val = s.width.val := fun h => hlast (u8_eq h)
      simp [hlast, hv]

/-- No byte makes the reader panic, in any state, and a byte that does not
end the integer leaves the reader still reading. -/
theorem take_total (s : Integer) (b : U8) :
    ∃ o s1, Integer.take s b = ok (o, s1) ∧ (o = none → s1.given = s.given) := by
  by_cases h : s.have = 0#u8
  · obtain ⟨ w, v0, _, _, htake ⟩ := take_first s b h
    rw [htake]
    split <;> exact ⟨ _, _, rfl, by simp ⟩
  · obtain ⟨ v, _, htake ⟩ := take_next s b h
    rw [htake]
    split <;> exact ⟨ _, _, rfl, by simp ⟩

/-- A byte-list specification of transitions, including the consumed count. -/
abbrev Read := Usize × Option VarInt × Integer
/-- The reading loop, as a walk over the bytes that are left. -/
def readList : List U8 → Integer → Usize → Result Read
  | [], s, used => ok (used, none, s)
  | byte :: rest, s, used => do
    let (o, s1) ← Integer.take s byte
    match o with
    | none => readList rest s1 (core.num.Usize.saturating_add used 1#usize)
    | some found => ok (core.num.Usize.saturating_add used 1#usize, some found, s1)

theorem readList_none {byte : U8} {rest : List U8} {s s1 : Integer} {used : Usize}
    (h : Integer.take s byte = ok (none, s1)) :
    readList (byte :: rest) s used =
      readList rest s1 (core.num.Usize.saturating_add used 1#usize) := by
  simp [readList, h]

theorem readList_some {byte : U8} {rest : List U8} {s s1 : Integer} {used : Usize}
    {found : VarInt} (h : Integer.take s byte = ok (some found, s1)) :
    readList (byte :: rest) s used =
      ok (core.num.Usize.saturating_add used 1#usize, some found, s1) := by
  simp [readList, h]

/-- No input makes the reader panic, in any state. -/
theorem readList_total (l : List U8) (s : Integer) (used : Usize) :
    ∃ r, readList l s used = ok r := by
  induction l generalizing s used with
  | nil => exact ⟨ _, rfl ⟩
  | cons byte rest ih =>
    obtain ⟨ o, s1, h, _ ⟩ := take_total s byte
    rcases o with _ | found
    · rw [readList_none h]
      exact ih s1 _
    · exact ⟨ _, readList_some h ⟩

/-- What follows a first input: the second input, if the first ended inside
the integer. -/
def andThen (second : List U8) : Read → Result Read
  | (n, none, s1) => readList second s1 n
  | x => ok x

theorem readList_append (first second : List U8) (s : Integer) (used : Usize) :
    readList (first ++ second) s used = Std.bind (readList first s used) (andThen second) := by
  induction first generalizing s used with
  | nil => simp [readList, andThen]
  | cons byte rest ih =>
    obtain ⟨ o, s1, ht, _ ⟩ := take_total s byte
    rcases o with _ | found
    · rw [List.cons_append, readList_none ht, readList_none ht]
      exact ih s1 _
    · rw [List.cons_append, readList_some ht, readList_some ht]
      simp [andThen]

/-- A result whose count started at `used` instead of zero. -/
def bumped (used : Usize) (x : Read) : Result Read :=
  ok (core.num.Usize.saturating_add used x.1, x.2)

theorem readList_bump (l : List U8) (s : Integer) (used : Usize) :
    readList l s used = Std.bind (readList l s 0#usize) (bumped used) := by
  induction l generalizing s used with
  | nil => simp [readList, bumped, usize_sat_zero]
  | cons byte rest ih =>
    obtain ⟨ o, s1, ht, _ ⟩ := take_total s byte
    rcases o with _ | found
    · rw [readList_none ht, readList_none ht,
        ih s1 (core.num.Usize.saturating_add used 1#usize),
        ih s1 (core.num.Usize.saturating_add 0#usize 1#usize)]
      obtain ⟨ r2, h2 ⟩ := readList_total rest s1 0#usize
      rw [h2]
      simp [bumped, usize_sat_assoc, usize_zero_sat]
    · rw [readList_some ht, readList_some ht]
      simp [bumped, usize_zero_sat]

/-- The count never passes the bytes there were, and a reader still inside
its integer has used them all and has not given it. -/
theorem readList_used (l : List U8) (s s1 : Integer) (n : Usize) (found : Option VarInt)
    (h : readList l s 0#usize = ok (n, found, s1)) (hl : l.length ≤ Usize.max) :
    n.val ≤ l.length ∧ (found = none → n.val = l.length ∧ s1.given = s.given) := by
  induction l generalizing s s1 n found with
  | nil =>
    simp only [readList, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨ hn, _, hs ⟩ := h
    subst hn hs
    simp
  | cons byte rest ih =>
    obtain ⟨ o, s2, ht, hgiven ⟩ := take_total s byte
    simp only [List.length_cons] at hl ⊢
    have h1 : (1#usize).val = 1 := by simp
    have h0 : (0#usize).val = 0 := by simp
    rcases o with _ | value
    · rw [readList_none ht, readList_bump] at h
      obtain ⟨ ⟨ m, found3, s3 ⟩, h3 ⟩ := readList_total rest s2 0#usize
      rw [h3] at h
      simp only [bind_ok, bumped, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ hn, hf, hs ⟩ := h
      have ⟨ hle, hall ⟩ := ih s2 s3 m found3 h3 (by omega)
      have hv := usize_sat_val (core.num.Usize.saturating_add 0#usize 1#usize) m
      rw [usize_zero_sat] at hn hv
      rw [hn] at hv
      subst hf hs
      constructor
      · omega
      · intro hnothing
        have ⟨ hm, hg ⟩ := hall hnothing
        exact ⟨ by omega, by rw [hg, hgiven rfl] ⟩
    · rw [readList_some ht] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ hn, hf, _ ⟩ := h
      have hv := usize_sat_val 0#usize 1#usize
      rw [hn] at hv
      subst hf
      constructor
      · omega
      · intro hnothing
        cases hnothing

theorem read_total (l : List U8) (s : Integer) (used : Usize) :
 ∃ r, readList l s used = ok r := readList_total l s used

theorem read_split (first second : List U8) (s : Integer) (used : Usize) :
 readList (first ++ second) s used = Std.bind (readList first s used) (andThen second) :=
 readList_append first second s used

/-! ## Writing -/

/-- The bytes an emitter has left to write: what `next` gives, call after
call, until it gives none. -/
abbrev Wire := Writes PutInteger.next

theorem write_loop_eq (p : PutInteger) (out : Slice U8) (written : Usize) :
    PutInteger.write_loop p out written = writeLoop PutInteger.next (p, out, written) := by
  rfl

theorem next_done {p : PutInteger} (h : p.left = 0#u8) : PutInteger.next p = ok (none, p) := by
  simp [PutInteger.next, h]

/-- The next byte is the top byte of what is left, and the others move up. -/
theorem next_byte {p : PutInteger} (h : p.left ≠ 0#u8) :
    PutInteger.next p = ok (some ⟨ (p.bytes.bv >>> 56).setWidth 8 ⟩,
      ⟨ ⟨ p.bytes.bv <<< 8 ⟩, core.num.U8.saturating_sub p.left 1#u8 ⟩) := by
  obtain ⟨ top, htop, _, htopbv ⟩ :=
    ok_of_spec (U64.ShiftRight_IScalar_spec p.bytes 56#i32 (by simp) (by simp))
  obtain ⟨ up, hup, _, hupbv ⟩ :=
    ok_of_spec (U64.ShiftLeft_IScalar_spec p.bytes 8#i32 (by simp) (by simp))
  have h56 : (56#i32).toNat = 56 := by rfl
  have h8 : (8#i32).toNat = 8 := by rfl
  rw [h56] at htopbv
  rw [h8] at hupbv
  have hbyte : UScalar.cast .U8 top = ⟨ (p.bytes.bv >>> 56).setWidth 8 ⟩ := by
    simp [UScalar.cast, htopbv]
  have hrest : up = ⟨ p.bytes.bv <<< 8 ⟩ := by
    cases up
    simp_all
  simp [PutInteger.next, h, htop, hup, lift, hbyte, hrest]

/-- The bytes left when `n` bytes are still to write: the top byte, then
the bytes under it. -/
def wire : Nat → BitVec 64 → List U8
  | 0, _ => []
  | n + 1, bytes => ⟨ (bytes >>> 56).setWidth 8 ⟩ :: wire n (bytes <<< 8)

theorem wire_length (n : Nat) (bytes : BitVec 64) : (wire n bytes).length = n := by
  induction n generalizing bytes with
  | zero => rfl
  | succ n ih => simp [wire, ih]

theorem wire_spec (n : Nat) : ∀ p : PutInteger, p.left.val = n → Wire p (wire n p.bytes.bv) := by
  induction n with
  | zero =>
    intro p hp
    exact Writes.done (next_done (u8_eq (by rw [hp]; simp)))
  | succ n ih =>
    intro p hp
    have hne : p.left ≠ 0#u8 := by
      intro h
      rw [h] at hp
      simp at hp
    have hleft : (core.num.U8.saturating_sub p.left 1#u8).val = n := by
      rw [u8_sat_sub_val, hp]
      simp
    exact Writes.byte (next_byte hne) (ih ⟨ ⟨ p.bytes.bv <<< 8 ⟩, _ ⟩ hleft)

/-- An emitter has nothing left to write exactly when its count is zero,
which is when `write` says it is done. -/
theorem wire_done_iff {p : PutInteger} {l : List U8} (hw : Wire p l) :
    p.left = 0#u8 ↔ l = [] := by
  have hl := Writes.unique hw (wire_spec p.left.val p rfl)
  constructor
  · intro h
    rw [hl, h]
    rfl
  · intro h
    rw [h] at hl
    have hlen := wire_length p.left.val p.bytes.bv
    rw [← hl] at hlen
    exact u8_eq (by rw [← hlen]; simp)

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
  by_cases hleft : p1.left = 0#u8
  · simp [hleft, hdone.mp hleft]
  · have : ¬ l.length ≤ out.val.length := fun h => hleft (hdone.mpr h)
    simp [hleft, this]

/-! ## The widths -/

/-- A width RFC 9000 has, and a value that fits it under the two bits that
say the width. -/
def Valid (v : VarInt) : Prop :=
  (v.width = 1#u8 ∧ v.value.val < 2 ^ 6) ∨ (v.width = 2#u8 ∧ v.value.val < 2 ^ 14) ∨
  (v.width = 4#u8 ∧ v.value.val < 2 ^ 30) ∨ (v.width = 8#u8 ∧ v.value.val < 2 ^ 62)

theorem valid_spec (v : VarInt) : ∃ b : Bool, VarInt.valid v = ok b ∧ (b = true ↔ Valid v) := by
  obtain ⟨ value, width ⟩ := v
  have h1 : (1#u8).val = 1 := by simp
  have h2 : (2#u8).val = 2 := by simp
  have h4 : (4#u8).val = 4 := by simp
  have h8 : (8#u8).val = 8 := by simp
  obtain ⟨ t6, ht6, ht6v, _ ⟩ :=
    ok_of_spec (U64.ShiftLeft_IScalar_spec 1#u64 6#i32 (by simp) (by simp))
  obtain ⟨ t14, ht14, ht14v, _ ⟩ :=
    ok_of_spec (U64.ShiftLeft_IScalar_spec 1#u64 14#i32 (by simp) (by simp))
  obtain ⟨ t30, ht30, ht30v, _ ⟩ :=
    ok_of_spec (U64.ShiftLeft_IScalar_spec 1#u64 30#i32 (by simp) (by simp))
  obtain ⟨ t62, ht62, ht62v, _ ⟩ :=
    ok_of_spec (U64.ShiftLeft_IScalar_spec 1#u64 62#i32 (by simp) (by simp))
  have e6 : t6.val = 2 ^ 6 := by rw [ht6v]; simp [U64.size, U64.numBits]
  have e14 : t14.val = 2 ^ 14 := by rw [ht14v]; simp [U64.size, U64.numBits]
  have e30 : t30.val = 2 ^ 30 := by rw [ht30v]; simp [U64.size, U64.numBits]
  have e62 : t62.val = 2 ^ 62 := by rw [ht62v]; simp [U64.size, U64.numBits]
  unfold VarInt.valid Valid
  simp only
  split
  · refine ⟨ _, by rw [ht6, bind_ok], ?_ ⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro h; left; exact ⟨ rfl, by scalar_tac ⟩
    · rintro (⟨ hw, h ⟩ | ⟨ hw, h ⟩ | ⟨ hw, h ⟩ | ⟨ hw, h ⟩) <;>
        first
        | (exfalso; revert hw; decide)
        | scalar_tac
  · refine ⟨ _, by rw [ht14, bind_ok], ?_ ⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro h; right; left; exact ⟨ rfl, by scalar_tac ⟩
    · rintro (⟨ hw, h ⟩ | ⟨ hw, h ⟩ | ⟨ hw, h ⟩ | ⟨ hw, h ⟩) <;>
        first
        | (exfalso; revert hw; decide)
        | scalar_tac
  · refine ⟨ _, by rw [ht30, bind_ok], ?_ ⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro h; right; right; left; exact ⟨ rfl, by scalar_tac ⟩
    · rintro (⟨ hw, h ⟩ | ⟨ hw, h ⟩ | ⟨ hw, h ⟩ | ⟨ hw, h ⟩) <;>
        first
        | (exfalso; revert hw; decide)
        | scalar_tac
  · refine ⟨ _, by rw [ht62, bind_ok], ?_ ⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro h; right; right; right; exact ⟨ rfl, by scalar_tac ⟩
    · rintro (⟨ hw, h ⟩ | ⟨ hw, h ⟩ | ⟨ hw, h ⟩ | ⟨ hw, h ⟩) <;>
        first
        | (exfalso; revert hw; decide)
        | scalar_tac
  · rename_i n1 n2 n4 n8
    refine ⟨ false, rfl, ?_ ⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro (⟨ hw, _ ⟩ | ⟨ hw, _ ⟩ | ⟨ hw, _ ⟩ | ⟨ hw, _ ⟩)
    · exact n1 hw
    · exact n2 hw
    · exact n4 hw
    · exact n8 hw

/-- Settles a match on a width that is known: the arm for that width holds
as written, and every other arm is ruled out by the width. -/
macro "width_match" : tactic =>
  `(tactic| (split <;> first
    | rfl
    | (exfalso; rename_i h; revert h; decide; done)
    | (exfalso; rename_i h1 h2 h4; first | exact h1 rfl | exact h2 rfl | exact h4 rfl)))

/-- **Widths.** `PutInteger::new` takes exactly the integers whose width is
one RFC 9000 has and holds the value, refuses the others with `Size`, and
never panics. What it has to write is the value under the two bits that say
the width (0, 1, 2 or 3 for 1, 2, 4 or 8 bytes), at the top of 64 bits. -/
theorem new_spec (v : VarInt) :
    (Valid v → ∃ p, PutInteger.new v = ok (.Ok p) ∧ p.left = v.width ∧
      ((v.width = 1#u8 ∧ p.bytes.val = v.value.val * 2 ^ 56) ∨
       (v.width = 2#u8 ∧ p.bytes.val = (v.value.val + 1 * 2 ^ 14) * 2 ^ 48) ∨
       (v.width = 4#u8 ∧ p.bytes.val = (v.value.val + 2 * 2 ^ 30) * 2 ^ 32) ∨
       (v.width = 8#u8 ∧ p.bytes.val = v.value.val + 3 * 2 ^ 62))) ∧
    (¬ Valid v → PutInteger.new v = ok (.Err .Size)) := by
  obtain ⟨ b, hb, hiff ⟩ := valid_spec v
  constructor
  · intro hv
    have hbt : b = true := hiff.mpr hv
    subst hbt
    obtain ⟨ value, width ⟩ := v
    have h56 : (56#i32).toNat = 56 := by rfl
    have h48 : (48#i32).toNat = 48 := by rfl
    have h32 : (32#i32).toNat = 32 := by rfl
    have hsize : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    rcases hv with ⟨ hw, hlt ⟩ | ⟨ hw, hlt ⟩ | ⟨ hw, hlt ⟩ | ⟨ hw, hlt ⟩
    · simp only at hw hlt
      subst hw
      obtain ⟨ up, hup, hupv, _ ⟩ :=
        ok_of_spec (U64.ShiftLeft_IScalar_spec value 56#i32 (by simp) (by simp))
      rw [h56, Nat.shiftLeft_eq, hsize, Nat.mod_eq_of_lt (by omega)] at hupv
      refine ⟨ ⟨ up, 1#u8 ⟩, ?_, rfl, Or.inl ⟨ rfl, hupv ⟩ ⟩
      simp [PutInteger.new, hb, hup]
      width_match
    · simp only at hw hlt
      subst hw
      obtain ⟨ up, hup, hupv, _ ⟩ :=
        ok_of_spec (U64.ShiftLeft_IScalar_spec (value ||| 16384#u64) 48#i32 (by simp) (by simp))
      have htag : (value ||| 16384#u64).val = value.val + 1 * 2 ^ 14 := by
        have h := Nat.two_pow_add_eq_or_of_lt hlt 1
        have hc : (16384#u64).val = 2 ^ 14 * 1 := by simp
        rw [UScalar.val_or, hc, Nat.or_comm, ← h]
        omega
      rw [h48, Nat.shiftLeft_eq, hsize, htag, Nat.mod_eq_of_lt (by omega)] at hupv
      refine ⟨ ⟨ up, 2#u8 ⟩, ?_, rfl, Or.inr (Or.inl ⟨ rfl, hupv ⟩) ⟩
      simp [PutInteger.new, hb, hup, lift]
      width_match
    · simp only at hw hlt
      subst hw
      obtain ⟨ up, hup, hupv, _ ⟩ :=
        ok_of_spec
          (U64.ShiftLeft_IScalar_spec (value ||| 2147483648#u64) 32#i32 (by simp) (by simp))
      have htag : (value ||| 2147483648#u64).val = value.val + 2 * 2 ^ 30 := by
        have h := Nat.two_pow_add_eq_or_of_lt hlt 2
        have hc : (2147483648#u64).val = 2 ^ 30 * 2 := by simp
        rw [UScalar.val_or, hc, Nat.or_comm, ← h]
        omega
      rw [h32, Nat.shiftLeft_eq, hsize, htag, Nat.mod_eq_of_lt (by omega)] at hupv
      refine ⟨ ⟨ up, 4#u8 ⟩, ?_, rfl, Or.inr (Or.inr (Or.inl ⟨ rfl, hupv ⟩)) ⟩
      simp [PutInteger.new, hb, hup, lift]
      width_match
    · simp only at hw hlt
      subst hw
      have htag : (value ||| 13835058055282163712#u64).val = value.val + 3 * 2 ^ 62 := by
        have h := Nat.two_pow_add_eq_or_of_lt hlt 3
        have hc : (13835058055282163712#u64).val = 2 ^ 62 * 3 := by simp
        rw [UScalar.val_or, hc, Nat.or_comm, ← h]
        omega
      refine ⟨ ⟨ value ||| 13835058055282163712#u64, 8#u8 ⟩, ?_, rfl,
        Or.inr (Or.inr (Or.inr ⟨ rfl, htag ⟩)) ⟩
      simp [PutInteger.new, hb, lift]
      width_match
  · intro hv
    have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (hiff.mp rfl) hv
    subst hbf
    simp [PutInteger.new, hb]

/-! ## What is written reads back -/

/-- The next byte to write is the top byte of the 64 bits. -/
theorem top_val (bytes : BitVec 64) :
    (⟨ (bytes >>> 56).setWidth 8 ⟩ : U8).val = bytes.toNat / 2 ^ 56 := by
  have hlt := bytes.isLt
  show ((bytes >>> 56).setWidth 8).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  omega

/-- After a byte is written the others move up by one byte. -/
theorem up_val (bytes : BitVec 64) : (bytes <<< 8).toNat = bytes.toNat * 256 % 2 ^ 64 := by
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- The emitter with `m` bytes left, which are the number `r`, writes bytes
that a reader past the first byte puts under the number it has read, ending
on the last of them. -/
theorem read_rest (m : Nat) : ∀ (bytes : BitVec 64) (r : Nat) (s : Integer) (tail : List U8),
    1 ≤ m → m ≤ 7 → bytes.toNat = r * 2 ^ (64 - 8 * m) → r < 2 ^ (8 * m) →
    s.have ≠ 0#u8 → s.have.val + m = s.width.val → s.value.val * 2 ^ (8 * m) + r < 2 ^ 64 →
    ∃ (v : U64) (c : Usize) (s1 : Integer), v.val = s.value.val * 2 ^ (8 * m) + r ∧ c.val = m ∧
      readList (wire m bytes ++ tail) s 0#usize = ok (c, some ⟨ v, s.width ⟩, s1) := by
  induction m with
  | zero =>
    intro _ _ _ _ hpos
    omega
  | succ m ih =>
    intro bytes r s tail _ hm hbytes hr hne hlen hsum
    have hwidth : s.width.val ≤ 255 := by scalar_tac
    have hmax : 4294967295 ≤ Usize.max := by scalar_tac
    have h0 : (0#usize).val = 0 := by simp
    have h1 : (1#usize).val = 1 := by simp
    have h0b : (0#u8).val = 0 := by simp
    have h1b : (1#u8).val = 1 := by simp
    -- The powers of two in play: `p` for the bytes after this one, `q` for
    -- the room under them.
    obtain ⟨ p, hp ⟩ : ∃ p, p = 2 ^ (8 * m) := ⟨ _, rfl ⟩
    obtain ⟨ q, hq ⟩ : ∃ q, q = 2 ^ (56 - 8 * m) := ⟨ _, rfl ⟩
    have hppos : 0 < p := by rw [hp]; exact Nat.two_pow_pos _
    have hqpos : 0 < q := by rw [hq]; exact Nat.two_pow_pos _
    have hpq : p * q = 2 ^ 56 := by
      rw [hp, hq, ← pow_add]
      congr 1
      omega
    have hp1 : 2 ^ (8 * (m + 1)) = 256 * p := by
      rw [hp, show 8 * (m + 1) = 8 + 8 * m by ring, pow_add]
      norm_num
    have hq1 : 2 ^ (64 - 8 * (m + 1)) = q := by
      rw [hq]
      congr 1
      omega
    rw [hq1] at hbytes
    rw [hp1] at hr hsum
    -- The byte written now is the top byte of `r`.
    have hbyte : (⟨ (bytes >>> 56).setWidth 8 ⟩ : U8).val = r / p := by
      rw [top_val, hbytes, ← hpq, Nat.mul_div_mul_right _ _ hqpos]
    have hdiv : r / p < 256 := by
      rw [Nat.div_lt_iff_lt_mul hppos]
      exact hr
    have hmod : r % p < p := Nat.mod_lt _ hppos
    have hsplit := Nat.div_add_mod r p
    have hroom : s.value.val < 2 ^ 56 := by
      by_contra hcon
      have : 2 ^ 56 * (256 * p) ≤ s.value.val * (256 * p) :=
        Nat.mul_le_mul_right _ (by omega)
      have hone : 256 ≤ 256 * p := Nat.le_mul_of_pos_right _ hppos
      have : 2 ^ 56 * 256 ≤ 2 ^ 56 * (256 * p) := Nat.mul_le_mul_left _ hone
      omega
    obtain ⟨ v, hv, htake ⟩ := take_next s ⟨ (bytes >>> 56).setWidth 8 ⟩ hne
    have hvv := hv hroom
    rw [hbyte] at hvv
    have hsat := u8_sat_add_val s.have 1#u8
    have hkey : (s.value.val * 256 + r / p) * p + r % p = s.value.val * (256 * p) + r := by
      have : (s.value.val * 256 + r / p) * p = s.value.val * (256 * p) + p * (r / p) := by ring
      omega
    rw [show wire (m + 1) bytes = ⟨ (bytes >>> 56).setWidth 8 ⟩ :: wire m (bytes <<< 8) from rfl]
    by_cases hm0 : m = 0
    · subst hm0
      have hp' : p = 1 := by rw [hp]; rfl
      have hlast : core.num.U8.saturating_add s.have 1#u8 = s.width := u8_eq (by omega)
      rw [ite_pos hlast] at htake
      refine ⟨ v, core.num.Usize.saturating_add 0#usize 1#usize,
        ⟨ v, core.num.U8.saturating_add s.have 1#u8, s.width, true, s.out ⟩, ?_, ?_, ?_ ⟩
      · rw [hvv, hp1, hp']
        rw [hp'] at hsplit hmod
        omega
      · rw [usize_sat_val]
        omega
      · rw [show wire 0 (bytes <<< 8) = [] from rfl, List.singleton_append, readList_some htake]
    · have hnot : ¬ core.num.U8.saturating_add s.have 1#u8 = s.width := by
        intro h
        have := congrArg UScalar.val h
        omega
      rw [ite_neg hnot] at htake
      have hq2 : 2 ^ (64 - 8 * m) = 256 * q := by
        rw [hq, show 64 - 8 * m = 8 + (56 - 8 * m) by omega, pow_add]
        norm_num
      have hup : (bytes <<< 8).toNat = r % p * 2 ^ (64 - 8 * m) := by
        rw [up_val, hbytes, hq2, show (2 : Nat) ^ 64 = p * (256 * q) by
          rw [show p * (256 * q) = 256 * (p * q) by ring, hpq]; norm_num,
          show r * q * 256 = r * (256 * q) by ring, Nat.mul_mod_mul_right]
      obtain ⟨ v2, c2, s2, hv2, hc2, hlist ⟩ :=
        ih (bytes <<< 8) (r % p) ⟨ v, core.num.U8.saturating_add s.have 1#u8, s.width, s.given, s.out ⟩
          tail (by omega) (by omega) hup (by rw [← hp]; exact hmod)
          (by
            intro h
            have := congrArg UScalar.val h
            simp only at this
            omega)
          (by simp only; omega)
          (by simp only; rw [← hp, hvv, hkey]; exact hsum)
      refine ⟨ v2, core.num.Usize.saturating_add (core.num.Usize.saturating_add 0#usize 1#usize) c2,
        s2, ?_, ?_, ?_ ⟩
      · rw [hv2]
        simp only
        rw [← hp, hvv, hkey, hp1]
      · rw [usize_sat_val, usize_sat_val]
        omega
      · rw [List.cons_append, readList_none htake, readList_bump, hlist]
        simp [bumped]

/-- **Round trip, on the bytes.** An emitter made for an integer has as
many bytes to write as the integer's width, and a reader at the start of an
integer, fed those bytes and anything after them, gives back the integer,
value and width, and has used exactly those bytes. -/
theorem wire_read (v : VarInt) (p : PutInteger) (hnew : PutInteger.new v = ok (.Ok p)) :
    Valid v ∧ ∃ l, Wire p l ∧ l.length = v.width.val ∧
      ∀ (s0 : Integer) (tail : List U8) (input : Slice U8), s0.have = 0#u8 →
        s0.given = false → input.val = l ++ tail →
        ∃ (n : Usize) (s1 : Integer), n.val = l.length ∧
          readList input.val s0 0#usize = ok (n, some v, s1) := by
  have hvalid : Valid v := by
    by_contra hnot
    rw [(new_spec v).2 hnot] at hnew
    simp at hnew
  refine ⟨ hvalid, ?_ ⟩
  obtain ⟨ p2, hnew2, hleft, hbytes ⟩ := (new_spec v).1 hvalid
  rw [hnew] at hnew2
  simp only [ok.injEq, core.result.Result.Ok.injEq] at hnew2
  subst hnew2
  obtain ⟨ value, width ⟩ := v
  obtain ⟨ bytes, left ⟩ := p
  simp only at hleft hbytes
  subst hleft
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have h0 : (0#usize).val = 0 := by simp
  have h1 : (1#usize).val = 1 := by simp
  have h1b : (1#u8).val = 1 := by simp
  have h2b : (2#u8).val = 2 := by simp
  have h4b : (4#u8).val = 4 := by simp
  have h8b : (8#u8).val = 8 := by simp
  refine ⟨ wire left.val bytes.bv, wire_spec left.val ⟨ bytes, left ⟩ rfl, wire_length _ _, ?_ ⟩
  intro s0 tail input hhave hgiven hinput
  rw [hinput, wire_length]
  obtain ⟨ w, v0, hwv, hv0, htake ⟩ := take_first s0 ⟨ (bytes.bv >>> 56).setWidth 8 ⟩ hhave
  have hb0 := top_val bytes.bv
  have hbv : bytes.bv.toNat = bytes.val := rfl
  have hupv := up_val bytes.bv
  rw [hbv] at hb0 hupv
  rw [hb0] at hwv hv0
  rcases hvalid with ⟨ hw, hlt ⟩ | ⟨ hw, hlt ⟩ | ⟨ hw, hlt ⟩ | ⟨ hw, hlt ⟩ <;>
    rcases hbytes with ⟨ hw2, hb ⟩ | ⟨ hw2, hb ⟩ | ⟨ hw2, hb ⟩ | ⟨ hw2, hb ⟩ <;>
    simp only at hw hlt hw2 hb <;>
    (try (exfalso; rw [hw] at hw2; revert hw2; decide)) <;>
    subst hw
  · -- One byte.
    have htag : bytes.val / 2 ^ 56 / 64 = 0 := by omega
    have hone : w = 1#u8 := by
      apply u8_eq
      rw [hwv, htag, h1b]
      norm_num
    have hvalue : v0 = value := by
      apply u64_eq
      rw [hv0]
      omega
    subst hone hvalue
    rw [ite_pos rfl] at htake
    simp only [h1b]
    rw [show wire 1 bytes.bv = [⟨ (bytes.bv >>> 56).setWidth 8 ⟩] from rfl,
      List.singleton_append, readList_some htake]
    refine ⟨ core.num.Usize.saturating_add 0#usize 1#usize, ⟨ v0, 1#u8, 1#u8, true, s0.out ⟩, ?_,
      by simp  ⟩
    rw [usize_sat_val]
    omega
  · -- Two bytes.
    have htag : bytes.val / 2 ^ 56 / 64 = 1 := by omega
    have hwidth : w = 2#u8 := by
      apply u8_eq
      rw [hwv, htag, h2b]
      norm_num
    subst hwidth
    rw [ite_neg (by decide)] at htake
    simp only [h2b]
    rw [show wire 2 bytes.bv =
      ⟨ (bytes.bv >>> 56).setWidth 8 ⟩ :: wire 1 (bytes.bv <<< 8) from rfl,
      List.cons_append, readList_none htake, readList_bump]
    obtain ⟨ v2, c, s1, hv2, hc, hlist ⟩ :=
      read_rest 1 (bytes.bv <<< 8) (value.val % 2 ^ 8) ⟨ v0, 1#u8, 2#u8, s0.given, s0.out ⟩ tail
        (by omega) (by omega) (by rw [hupv]; omega) (by omega)
        (by show (1#u8 : U8) ≠ 0#u8; decide) (by simp only [h1b, h2b])
        (by simp only; omega)
    have hvalue : v2 = value := by
      apply u64_eq
      rw [hv2]
      simp only
      omega
    subst hvalue
    rw [hlist]
    refine ⟨ core.num.Usize.saturating_add (core.num.Usize.saturating_add 0#usize 1#usize) c, s1,
      ?_, by simp [bumped] ⟩
    rw [usize_sat_val, usize_sat_val]
    omega
  · -- Four bytes.
    have htag : bytes.val / 2 ^ 56 / 64 = 2 := by omega
    have hwidth : w = 4#u8 := by
      apply u8_eq
      rw [hwv, htag, h4b]
      norm_num
    subst hwidth
    rw [ite_neg (by decide)] at htake
    simp only [h4b]
    rw [show wire 4 bytes.bv =
      ⟨ (bytes.bv >>> 56).setWidth 8 ⟩ :: wire 3 (bytes.bv <<< 8) from rfl,
      List.cons_append, readList_none htake, readList_bump]
    obtain ⟨ v2, c, s1, hv2, hc, hlist ⟩ :=
      read_rest 3 (bytes.bv <<< 8) (value.val % 2 ^ 24) ⟨ v0, 1#u8, 4#u8, s0.given, s0.out ⟩ tail
        (by omega) (by omega) (by rw [hupv]; omega) (by omega)
        (by show (1#u8 : U8) ≠ 0#u8; decide) (by simp only [h1b, h4b])
        (by simp only; omega)
    have hvalue : v2 = value := by
      apply u64_eq
      rw [hv2]
      simp only
      omega
    subst hvalue
    rw [hlist]
    refine ⟨ core.num.Usize.saturating_add (core.num.Usize.saturating_add 0#usize 1#usize) c, s1,
      ?_, by simp [bumped] ⟩
    rw [usize_sat_val, usize_sat_val]
    omega
  · -- Eight bytes.
    have htag : bytes.val / 2 ^ 56 / 64 = 3 := by omega
    have hwidth : w = 8#u8 := by
      apply u8_eq
      rw [hwv, htag, h8b]
      norm_num
    subst hwidth
    rw [ite_neg (by decide)] at htake
    simp only [h8b]
    rw [show wire 8 bytes.bv =
      ⟨ (bytes.bv >>> 56).setWidth 8 ⟩ :: wire 7 (bytes.bv <<< 8) from rfl,
      List.cons_append, readList_none htake, readList_bump]
    obtain ⟨ v2, c, s1, hv2, hc, hlist ⟩ :=
      read_rest 7 (bytes.bv <<< 8) (value.val % 2 ^ 56) ⟨ v0, 1#u8, 8#u8, s0.given, s0.out ⟩ tail
        (by omega) (by omega) (by rw [hupv]; omega) (by omega)
        (by show (1#u8 : U8) ≠ 0#u8; decide) (by simp only [h1b, h8b])
        (by simp only; omega)
    have hvalue : v2 = value := by
      apply u64_eq
      rw [hv2]
      simp only
      omega
    subst hvalue
    rw [hlist]
    refine ⟨ core.num.Usize.saturating_add (core.num.Usize.saturating_add 0#usize 1#usize) c, s1,
      ?_, by simp [bumped] ⟩
    rw [usize_sat_val, usize_sat_val]
    omega

/-- **Round trip.** Make an emitter for an integer and let it write into any
room. `write` says it is done exactly when the room holds as many bytes as
the integer's width, and then a reader at the start of an integer, fed the
bytes written and anything after them, gives back the integer, value and
width, and has used exactly the bytes written. -/
theorem write_then_read (v : VarInt) (p : PutInteger) (hnew : PutInteger.new v = ok (.Ok p))
    (out : Slice U8) :
    ∃ (n : Usize) (done : Bool) (p1 : PutInteger) (out1 : Slice U8),
      PutInteger.write p out = ok ((n, done), p1, out1) ∧
      n.val = min v.width.val out.val.length ∧
      (done = true ↔ v.width.val ≤ out.val.length) ∧
      (done = true → ∀ (s0 : Integer) (input : Slice U8) (tail : List U8),
        s0.have = 0#u8 → s0.given = false → input.val = out1.val.take n.val ++ tail →
        ∃ s1, readList input.val s0 0#usize = ok (n, some v, s1)) := by
  obtain ⟨ _, l, hw, hlen, hread ⟩ := wire_read v p hnew
  obtain ⟨ n, p1, out1, hwrite, hn, hout, _ ⟩ := write_spec p out l hw
  refine ⟨ n, _, p1, out1, hwrite, by omega, by simp [hlen], ?_ ⟩
  intro hdone s0 input tail hhave hgiven hinput
  have hfit : l.length ≤ out.val.length := by simpa using hdone
  have htake : out1.val.take n.val = l := by
    rw [hout, hn, Nat.min_eq_left hfit, List.take_of_length_le hfit, List.take_left']
    rfl
  rw [htake] at hinput
  obtain ⟨ n2, s1, hn2, hres ⟩ := hread s0 tail input hhave hgiven hinput
  have : n2 = n := by
    apply usize_eq
    omega
  subst this
  exact ⟨ s1, hres ⟩

/-- A new reader has no input and no pending output. -/
theorem default_start :
 Integer.Insts.CoreDefaultDefault.default = ok ⟨0#u64,0#u8,0#u8,false,none⟩ := by rfl

/-! ## The shortest width -/

theorem varint_len_spec (value : U64) :
    varint_len value = ok (
      if value.val < 2 ^ 6 then some 1#usize
      else if value.val < 2 ^ 14 then some 2#usize
      else if value.val < 2 ^ 30 then some 4#usize
      else if value.val < 2 ^ 62 then some 8#usize
      else none) := by
  unfold varint_len
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

/-- **Shortest.** `VarInt::new` gives every value under 2 to the 62 the
least width that holds it: no valid integer with the same value is
narrower. It refuses the other values with `Size`, and never panics. The
emitter then writes exactly that many bytes (`write_then_read`). -/
theorem new_shortest (value : U64) :
    (value.val < 2 ^ 62 → ∃ v, VarInt.new value = ok (.Ok v) ∧ v.value = value ∧ Valid v ∧
      ∀ v' : VarInt, v'.value = value → Valid v' → v.width.val ≤ v'.width.val) ∧
    (2 ^ 62 ≤ value.val → VarInt.new value = ok (.Err .Size)) := by
  have h1 : (1#u8).val = 1 := by simp
  have h2 : (2#u8).val = 2 := by simp
  have h4 : (4#u8).val = 4 := by simp
  have h8 : (8#u8).val = 8 := by simp
  have c1 : UScalar.cast .U8 1#usize = 1#u8 := by apply u8_eq; simp
  have c2 : UScalar.cast .U8 2#usize = 2#u8 := by apply u8_eq; simp
  have c4 : UScalar.cast .U8 4#usize = 4#u8 := by apply u8_eq; simp
  have c8 : UScalar.cast .U8 8#usize = 8#u8 := by apply u8_eq; simp
  have hnew : ∀ (n : Usize), varint_len value = ok (some n) →
      VarInt.new value = ok (.Ok ⟨ value, UScalar.cast .U8 n ⟩) := by
    intro n hn
    simp [VarInt.new, hn, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      lift]
  have hlen := varint_len_spec value
  constructor
  · intro hlt
    by_cases h6 : value.val < 2 ^ 6
    · rw [ite_pos h6] at hlen
      refine ⟨ ⟨ value, 1#u8 ⟩, by rw [hnew _ hlen, c1], rfl, Or.inl ⟨ rfl, h6 ⟩, ?_ ⟩
      rintro ⟨ value', width' ⟩ hv' (⟨ hw, hl ⟩ | ⟨ hw, hl ⟩ | ⟨ hw, hl ⟩ | ⟨ hw, hl ⟩) <;>
        simp only at hw <;> subst hw <;> simp
    · rw [ite_neg h6] at hlen
      by_cases h14 : value.val < 2 ^ 14
      · rw [ite_pos h14] at hlen
        refine ⟨ ⟨ value, 2#u8 ⟩, by rw [hnew _ hlen, c2], rfl, Or.inr (Or.inl ⟨ rfl, h14 ⟩), ?_ ⟩
        rintro ⟨ value', width' ⟩ hv' (⟨ hw, hl ⟩ | ⟨ hw, hl ⟩ | ⟨ hw, hl ⟩ | ⟨ hw, hl ⟩) <;>
          simp only at hw hv' hl <;> subst hw <;> subst hv' <;> first | omega | simp
      · rw [ite_neg h14] at hlen
        by_cases h30 : value.val < 2 ^ 30
        · rw [ite_pos h30] at hlen
          refine ⟨ ⟨ value, 4#u8 ⟩, by rw [hnew _ hlen, c4], rfl,
            Or.inr (Or.inr (Or.inl ⟨ rfl, h30 ⟩)), ?_ ⟩
          rintro ⟨ value', width' ⟩ hv' (⟨ hw, hl ⟩ | ⟨ hw, hl ⟩ | ⟨ hw, hl ⟩ | ⟨ hw, hl ⟩) <;>
            simp only at hw hv' hl <;> subst hw <;> subst hv' <;> first | omega | simp
        · rw [ite_neg h30, ite_pos hlt] at hlen
          refine ⟨ ⟨ value, 8#u8 ⟩, by rw [hnew _ hlen, c8], rfl,
            Or.inr (Or.inr (Or.inr ⟨ rfl, hlt ⟩)), ?_ ⟩
          rintro ⟨ value', width' ⟩ hv' (⟨ hw, hl ⟩ | ⟨ hw, hl ⟩ | ⟨ hw, hl ⟩ | ⟨ hw, hl ⟩) <;>
            simp only at hw hv' hl <;> subst hw <;> subst hv' <;> omega
  · intro hge
    rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)] at hlen
    simp [VarInt.new, hlen, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]



/-- A conforming source exposes a finite byte sequence without changing it. -/
def SourceLaw {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) : Prop :=
  ∀ input, ∃ item rest, source.next input = ok (item, rest) ∧
    match bytes input with
    | [] => item = none ∧ bytes rest = []
    | byte :: tail => item = some byte ∧ bytes rest = tail

/-- Completion adds the one output slot to the byte transition's state. -/
def queued (found : Option VarInt) (s : Integer) : Integer :=
  match found with
  | none => s
  | some value => { s with given := true, out := some (.Ok (.Last value)) }

theorem step_loop_unfold {I : Type} (source : fictionet_core.Source I U8)
    (input : I) (s : Integer) (did : Bool) :
    Integer.Insts.Fictionet_coreSMU8.step_loop source input s did = (do
      let r ← Integer.Insts.Fictionet_coreSMU8.step_loop.body source input s did
      match r with
      | .cont (input1, s1, did1) =>
        Integer.Insts.Fictionet_coreSMU8.step_loop source input1 s1 did1
      | .done x => ok x) := by
  conv_lhs => unfold Integer.Insts.Fictionet_coreSMU8.step_loop; rw [loop]
  dsimp only
  congr 1
  funext r
  rcases r with ⟨input1, s1, did1⟩ | x <;>
    simp [Integer.Insts.Fictionet_coreSMU8.step_loop]

/-- The translated loop implements the byte-list specification for any
source satisfying its law. This includes totality and output backpressure. -/
theorem step_loop_refines {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : SourceLaw source bytes)
    (wire : List U8) (input : I) (hinput : bytes input = wire)
    (s : Integer) (did : Bool) :
    ∃ n found s1 input1,
      readList wire s 0#usize = ok (n, found, s1) ∧
      Integer.Insts.Fictionet_coreSMU8.step_loop source input s did =
        ok (queued found s1, input1, did || !wire.isEmpty) := by
  induction wire generalizing input s did with
  | nil =>
    obtain ⟨item, rest, hn, hp⟩ := law input
    rw [hinput] at hp
    obtain ⟨rfl, _⟩ := hp
    refine ⟨0#usize, none, s, rest, rfl, ?_⟩
    rw [step_loop_unfold]
    simp [Integer.Insts.Fictionet_coreSMU8.step_loop.body, hn, queued]
  | cons byte tail ih =>
    obtain ⟨item, rest, hn, hp⟩ := law input
    rw [hinput] at hp
    obtain ⟨rfl, hrest⟩ := hp
    obtain ⟨found, s1, ht, _⟩ := take_total s byte
    rw [step_loop_unfold]
    cases found with
    | none =>
      obtain ⟨n, found1, s2, input1, hr, hl⟩ := ih rest hrest s1 true
      refine ⟨core.num.Usize.saturating_add (core.num.Usize.saturating_add 0#usize 1#usize) n,
        found1, s2, input1, ?_, ?_⟩
      · rw [readList_none ht, readList_bump, hr]
        simp [bumped]
      · simpa [Integer.Insts.Fictionet_coreSMU8.step_loop.body, hn, Integer.byte, ht] using hl
    | some value =>
      refine ⟨core.num.Usize.saturating_add 0#usize 1#usize, some value, s1, rest,
        readList_some ht, ?_⟩
      simp [Integer.Insts.Fictionet_coreSMU8.step_loop.body, hn, Integer.byte, ht, queued]

/-- A pending integer is not overwritten and its input is untouched. -/
theorem step_given {I : Type} (source : fictionet_core.Source I U8)
    (s : Integer) (now : fictionet_core.Time) (input : I) (h : s.given = true) :
    Integer.Insts.Fictionet_coreSMU8.step source s now input = ok (none, s, input) := by
  simp [Integer.Insts.Fictionet_coreSMU8.step, h]

/-- The actual state machine never panics on a conforming finite source. -/
theorem step_refines {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : SourceLaw source bytes)
    (s : Integer) (now : fictionet_core.Time) (input : I) (h : s.given = false) :
    ∃ n found s1 input1,
      readList (bytes input) s 0#usize = ok (n, found, s1) ∧
      Integer.Insts.Fictionet_coreSMU8.step source s now input =
        ok ((if (bytes input).isEmpty then none else some now), queued found s1, input1) := by
  obtain ⟨n, found, s1, input1, hr, hl⟩ :=
    step_loop_refines source bytes law (bytes input) input rfl s false
  refine ⟨n, found, s1, input1, hr, ?_⟩
  simp only [Integer.Insts.Fictionet_coreSMU8.step, h, Bool.false_eq_true, ite_false, hl, bind_ok]
  cases (bytes input).isEmpty <;> rfl

theorem step_total {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : SourceLaw source bytes)
    (s : Integer) (now : fictionet_core.Time) (input : I) :
    ∃ progress s1 input1,
      Integer.Insts.Fictionet_coreSMU8.step source s now input = ok (progress, s1, input1) := by
  cases hg : s.given with
  | true => exact ⟨none, s, input, step_given source s now input hg⟩
  | false =>
    obtain ⟨_, _, _, _, _, hs⟩ := step_refines source bytes law s now input hg
    exact ⟨_, _, _, hs⟩

/-- Pulling an output clears exactly the output slot. -/
theorem next_clears (s : Integer) :
    Integer.Insts.Fictionet_coreSourceResultFedVarIntFlaw.next s =
      ok (s.out, {s with out := none}) := by rfl


/-- Encoding and then stepping the actual parser returns the original value,
for every source obeying the byte-order law, even with following input. -/
theorem step_wire_read (v : VarInt) (p : PutInteger)
    (hnew : PutInteger.new v = ok (.Ok p)) :
    ∃ wire, Wire p wire ∧ wire.length = v.width.val ∧
      ∀ {I : Type} (source : fictionet_core.Source I U8) (bytes : I → List U8),
      SourceLaw source bytes →
      ∀ (input : I) (whole : Slice U8) (tail : List U8)
        (s : Integer) (now : fictionet_core.Time),
      bytes input = whole.val → whole.val = wire ++ tail →
      s.have = 0#u8 → s.given = false →
      ∃ s1 input1,
        Integer.Insts.Fictionet_coreSMU8.step source s now input =
          ok (some now, queued (some v) s1, input1) := by
  obtain ⟨hv, wire, hw, hlen, hread⟩ := wire_read v p hnew
  refine ⟨wire, hw, hlen, ?_⟩
  intro I source bytes law input whole tail s now hbytes hwhole hhave hgiven
  obtain ⟨n, s1, _, hr⟩ := hread s tail whole hhave hgiven hwhole
  obtain ⟨n2, found, s2, input1, hr2, hs⟩ :=
    step_refines source bytes law s now input hgiven
  rw [hbytes, hr] at hr2
  simp only [ok.injEq, Prod.mk.injEq] at hr2
  obtain ⟨_, rfl, rfl⟩ := hr2
  have hpos : 0 < v.width.val := by
    rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have hnonempty : (bytes input).isEmpty = false := by
    rw [hbytes, hwhole]
    cases hw : wire with
    | nil => simp [hw] at hlen; omega
    | cons byte rest => simp
  refine ⟨s1, input1, ?_⟩
  simpa [hnonempty] using hs

end QuicVarint
