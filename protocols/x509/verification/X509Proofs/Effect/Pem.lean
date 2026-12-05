import X509Proofs.Effect.Names
import FictionetProtoX509.Groups.x509_valid_label_loop
import FictionetProtoX509.Groups.x509_PemBlocks_label_dash
import FictionetProtoX509.Groups.x509_PemBlocks_base64_digit

open Aeneas Aeneas.Std Result fictionet_proto_x509

set_option linter.unusedSimpArgs false

namespace X509Proofs.Effect

/-! ## `valid_label` -/

/-- Pure byte check for a PEM label character (`0x21..0x7E`, excluding `-`). -/
def isLabelCharByte (c : UInt8) : Prop :=
  33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c.toNat ≠ 45

instance (c : UInt8) : Decidable (isLabelCharByte c) := by
  unfold isLabelCharByte; infer_instance

/-- Pure joining character test (`-` or space). -/
def isJoinByte (c : UInt8) : Bool :=
  c == 0x2D || c == 0x20

/-- Pure automaton executed by `valid_label_loop`. -/
def labelRun : Bool → List UInt8 → Bool
  | s, [] => !s
  | s, c :: r =>
    if decide (isLabelCharByte c) then labelRun false r
    else if isJoinByte c && !s then labelRun true r
    else false

theorem toNat_u8 (b : U8) : (UInt8.ofNat b.val).toNat = b.val := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem label_char_eq (b : U8) :
    (((b >= 33#u8) && (b <= 126#u8)) && (b != 45#u8)) = decide (isLabelCharByte (UInt8.ofNat b.val)) := by
  have hb : b.val < 256 := by scalar_tac
  have e1 : (33#u8 ≤ b) ↔ 33 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e2 : (b ≤ 126#u8) ↔ b.val ≤ 126 := by constructor <;> intro h <;> scalar_tac
  have e3 : (b = 45#u8) ↔ b.val = 45 :=
    ⟨fun h => by subst h; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, e1, e2, e3,
    isLabelCharByte, toNat_u8]
  omega

theorem join_byte_eq (b : U8) :
    ((b = 32#u8) || (b = 45#u8)) = isJoinByte (UInt8.ofNat b.val) := by
  have h32 : b = 32#u8 ↔ b.val = 32 :=
    ⟨fun h => by subst h; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  have h45 : b = 45#u8 ↔ b.val = 45 :=
    ⟨fun h => by subst h; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  have u32 : UInt8.ofNat b.val = 32 ↔ b.val = 32 := by
    rw [← UInt8.toNat_inj, toNat_u8]
    exact Iff.rfl
  have u45 : UInt8.ofNat b.val = 45 ↔ b.val = 45 := by
    rw [← UInt8.toNat_inj, toNat_u8]
    exact Iff.rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, isJoinByte, beq_iff_eq, h32, h45, u32, u45]
  constructor <;> intro h <;> omega

def sliceBytes (l : Slice U8) : List UInt8 :=
  l.val.map fun b => UInt8.ofNat b.val

theorem valid_label_loop_effect (l : Slice U8) (i : Usize) (s : Bool) (hi : i.val ≤ l.val.length) :
    x509.valid_label_loop i l s =
      ok (if l.val = [] then true else labelRun s ((sliceBytes l).drop i.val)) := by
  generalize hk : l.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i s with
  | _ k ih =>
    rw [x509.valid_label_loop]
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
    by_cases h : i.val < l.val.length
    · rw [List.getElem?_eq_getElem h]
      have hne : l.val ≠ [] := by
        intro e
        simp [e] at h
      have hdrop : (sliceBytes l).drop i.val =
          UInt8.ofNat l.val[i.val].val :: (sliceBytes l).drop (i.val + 1) := by
        have hl : i.val < (sliceBytes l).length := by simp [sliceBytes, h]
        rw [List.drop_eq_getElem_cons hl]
        simp [sliceBytes]
      have hj : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
        have := Library.usize_sat_add_val i 1#usize
        have : l.val.length ≤ Usize.max := Slice.property l
        scalar_tac
      have next (s' : Bool) :
          x509.valid_label_loop (core.num.Usize.saturating_add i 1#usize) l s' =
            ok (labelRun s' ((sliceBytes l).drop (i.val + 1))) := by
        rw [ih (l.val.length - (core.num.Usize.saturating_add i 1#usize).val) (by omega) _ s'
          (by omega) rfl, hj]
        simp [hne]
      simp only [hne, ↓reduceIte, hdrop, label_char_eq, join_byte_eq, lift, bind_ok]
      by_cases hc : isLabelCharByte (UInt8.ofNat l.val[i.val].val)
      · simp only [hc, decide_true, ↓reduceIte, decide_false, not_true_eq_false, next, labelRun]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, labelRun]
        cases hjn : isJoinByte (UInt8.ofNat l.val[i.val].val) <;> cases s <;>
          simp [hjn, next]
    · have hz : i.val = l.val.length := by omega
      have hd : (sliceBytes l).drop i.val = [] := by simp [sliceBytes, hz]
      simp only [List.getElem?_eq_none (by omega : l.val.length ≤ i.val), hd, labelRun,
        core.slice.Slice.is_empty, Slice.length, bind_ok]
      by_cases he : l.val = [] <;> simp [he]

theorem valid_label_effect (l : Slice U8) :
    x509.valid_label l = ok (if l.val = [] then true else labelRun true (sliceBytes l)) := by
  unfold x509.valid_label
  simpa using valid_label_loop_effect l 0#usize true (by simp)

/-! ## Base64 digit -/

/-- The base64 table code for `v < 64`. -/
def b64SymNat (v : Nat) : Nat :=
  if v < 26 then 65 + v else if v < 52 then 97 + (v - 26) else if v < 62 then 48 + (v - 52)
  else if v = 62 then 43 else 47

/-- Pure base64 character predicate on byte values. -/
def isB64Nat (n : Nat) : Prop :=
  (65 ≤ n ∧ n ≤ 90) ∨ (97 ≤ n ∧ n ≤ 122) ∨ (48 ≤ n ∧ n ≤ 57) ∨ n = 43 ∨ n = 47

/-- Pure result specification of `fictionet_codec.base64.digit`. -/
def DigitOk (n : Nat) : Option U8 → Prop
  | some v => v.val < 64 ∧ b64SymNat v.val = n
  | none => ¬ isB64Nat n

theorem base64_digit_raw_effect (b : U8) :
    ∃ o, fictionet_codec.base64.digit b = ok o ∧ DigitOk b.val o := by
  have hb : b.val < 256 := by scalar_tac
  have e65 : 65#u8 ≤ b ↔ 65 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e90 : b ≤ 90#u8 ↔ b.val ≤ 90 := by constructor <;> intro h <;> scalar_tac
  have e97 : 97#u8 ≤ b ↔ 97 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e122 : b ≤ 122#u8 ↔ b.val ≤ 122 := by constructor <;> intro h <;> scalar_tac
  have e48 : 48#u8 ≤ b ↔ 48 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e57 : b ≤ 57#u8 ↔ b.val ≤ 57 := by constructor <;> intro h <;> scalar_tac
  unfold fictionet_codec.base64.digit
  simp only [e65, e90, e97, e122, e48, e57, lift, bind_ok]
  split_ifs
  all_goals first
    | (refine ⟨_, rfl, ?_⟩
       simp only [DigitOk, core.num.U8.wrapping_sub_val_eq, core.num.U8.wrapping_add_val_eq,
         UScalar.size_UScalarTyU8, U8.size, U8.numBits, b64SymNat, isB64Nat]
       split_ifs <;> scalar_tac)
    | (split
       · exact ⟨_, rfl, by simp [DigitOk, b64SymNat]; try rfl⟩
       · exact ⟨_, rfl, by simp [DigitOk, b64SymNat]; try rfl⟩
       · refine ⟨_, rfl, ?_⟩
         rename_i h1 h2
         have n43 : b.val ≠ 43 := fun e => h1 ((litU _ _).mpr e)
         have n47 : b.val ≠ 47 := fun e => h2 ((litU _ _).mpr e)
         simp only [DigitOk, isB64Nat]
         omega)

theorem pem_base64_digit_effect (s : x509.PemBlocks) (b : U8) (hp : s.pads = 0#u8) (hb : b ≠ 61#u8) :
    ∃ o, DigitOk b.val o ∧
      x509.PemBlocks.base64_digit s b =
        ok ((match o with | some w => .Ok w | none => .Err .Pem), s) := by
  have hne : (b != 61#u8) = true := by simpa using hb
  obtain ⟨o, ho, hok⟩ := base64_digit_raw_effect b
  refine ⟨o, hok, ?_⟩
  cases o <;> simp [x509.PemBlocks.base64_digit, hne, hp, ho]

/-! ## Boundary parser step -/

/-- Abstract boundary parser state. -/
structure AS where
  len : Nat
  dashes : Nat
  sep : Bool
  suffix : Bool

def dash (σ : AS) : Option AS :=
  if σ.dashes ≠ 1 then some σ
  else if σ.len = 0 then none
  else if σ.sep then none
  else some { σ with len := σ.len + 1, dashes := 0, sep := true }

def char (σ : AS) (c : UInt8) : Option (Bool × AS) :=
  if (σ.len = 0 ∧ c.toNat = 32) ∨ (σ.sep = true ∧ c.toNat = 32) ∨ c.toNat ≤ 31 ∨ 127 ≤ c.toNat then
    none
  else some (false, { σ with len := σ.len + 1, sep := decide (c.toNat = 32) })

def astep (σ : AS) (c : UInt8) : Option (Bool × AS) :=
  if σ.suffix then
    if c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 11 ∨ c.toNat = 12 then some (false, σ) else none
  else if c.toNat = 45 then
    if σ.dashes + 1 = 5 then
      if σ.sep then none else some (true, { σ with dashes := 5, suffix := true })
    else some (false, { σ with dashes := σ.dashes + 1 })
  else if 1 < σ.dashes then none
  else match dash σ with
    | none => none
    | some σ₁ => char σ₁ c

def Inv (σ : AS) : Prop := σ.suffix = true ∨ σ.dashes ≤ 4

def Done (s : x509.PemBlocks) : Prop :=
  (s.state = 2#u8 ∧ s.boundary.«prefix» = 9#usize) ∨ (s.state ≠ 2#u8 ∧ s.boundary.«prefix» = 11#usize)

def α (s : x509.PemBlocks) : AS :=
  ⟨s.boundary.label_len.val, s.boundary.dashes.val, s.boundary.separator, s.boundary.suffix⟩

theorem prefix_byte_effect (s : x509.PemBlocks) (h : Done s) :
    ∃ n, x509.PemBlocks.prefix_byte s = ok (none, n) := by
  unfold x509.PemBlocks.prefix_byte x509.byte_at
  rcases h with ⟨hs, hp⟩ | ⟨hs, hp⟩
  · have hl : x509.PEM_END.val.length = 9 := x509.PEM_END.property
    simp only [hs, ↓reduceIte, lift, Array.to_slice, bind_ok, hp]
    have : ¬ (9#usize < Slice.len (Slice.from x509.PEM_END.val (by scalar_tac))) := by
      have := Slice.len_val (Slice.from x509.PEM_END.val (by scalar_tac))
      simp only [Slice.length, Slice.from_val, hl] at this
      scalar_tac
    simp only [this, ↓reduceIte, bind_ok]
    exact ⟨_, rfl⟩
  · have hl : x509.PEM_BEGIN.val.length = 11 := x509.PEM_BEGIN.property
    simp only [hs, ↓reduceIte, lift, Array.to_slice, bind_ok, hp]
    have : ¬ (11#usize < Slice.len (Slice.from x509.PEM_BEGIN.val (by scalar_tac))) := by
      have := Slice.len_val (Slice.from x509.PEM_BEGIN.val (by scalar_tac))
      simp only [Slice.length, Slice.from_val, hl] at this
      scalar_tac
    simp only [this, ↓reduceIte, bind_ok]
    exact ⟨_, rfl⟩

theorem add_one (x : Usize) (h : x.val < Usize.max) :
    ∃ z : Usize, Usize.checked_add x 1#usize = some z ∧ z.val = x.val + 1 := by
  have spec := Usize.checked_add_bv_spec x 1#usize
  cases e : Usize.checked_add x 1#usize with
  | none =>
    rw [e] at spec
    simp only at spec
    have : (1#usize).val = 1 := rfl
    omega
  | some z =>
    rw [e] at spec
    exact ⟨z, rfl, by simpa using spec.2.1⟩

theorem label_byte_refused_effect (len : Usize) (sep : Bool) (b : U8) :
    x509.label_byte_refused len sep b =
      ok (decide ((len.val = 0 ∧ b.val = 32) ∨ (sep = true ∧ b.val = 32) ∨ b.val ≤ 31 ∨
        127 ≤ b.val)) := by
  have e31 : b ≤ 31#u8 ↔ b.val ≤ 31 := by constructor <;> intro h <;> scalar_tac
  have e127 : b ≥ 127#u8 ↔ 127 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e0 : len = 0#usize ↔ len.val = 0 := litU len 0#usize
  have e32 : b = 32#u8 ↔ b.val = 32 := litU b 32#u8
  unfold x509.label_byte_refused
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e31, e127, e0, e32]
  tauto

theorem label_dash_effect (s : x509.PemBlocks) (hl : s.boundary.label_len.val < Usize.max) :
    ∃ r s₁, x509.PemBlocks.label_dash s = ok (r, s₁) ∧
      match dash (α s) with
      | none => ∃ e, r = .Err e
      | some σ₁ => r = .Ok () ∧ α s₁ = σ₁ ∧ s₁.state = s.state ∧
          s₁.boundary.«prefix» = s.boundary.«prefix» := by
  unfold x509.PemBlocks.label_dash
  by_cases h1 : s.boundary.dashes = 1#usize
  · have h1' : s.boundary.dashes.val = 1 := by rw [h1]; rfl
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : s.boundary.label_len = 0#usize
    · have h0' : s.boundary.label_len.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte]
      exact ⟨_, _, rfl, by simp [dash, α, h1', h0']⟩
    · have h0' : s.boundary.label_len.val ≠ 0 := fun e => h0 ((litU _ _).mpr e)
      simp only [h0, ↓reduceIte]
      by_cases hs : s.boundary.separator = true
      · simp only [hs, ↓reduceIte]
        exact ⟨_, _, rfl, by simp [dash, α, h1', h0', hs]⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨z, hz, hzv⟩ := add_one s.boundary.label_len (by omega)
        simp only [lift, hz, bind_ok, core.option.Option.ok_or_some, Library.result_branch_ok]
        refine ⟨_, _, rfl, ?_⟩
        simp only [dash, α, h1', h0', ne_eq, not_true_eq_false, ↓reduceIte, hs,
          Bool.false_eq_true, Option.some.injEq, true_and, hzv]
        trivial
  · have h1' : s.boundary.dashes.val ≠ 1 := fun e => h1 ((litU _ _).mpr e)
    have : (s.boundary.dashes != 1#usize) = true := by simpa using h1
    simp only [this, ↓reduceIte]
    exact ⟨_, _, rfl, by simp [dash, α, h1']⟩

theorem dash_len (σ σ₁ : AS) (h : dash σ = some σ₁) : σ₁.len ≤ σ.len + σ.dashes := by
  revert h
  unfold dash
  split_ifs <;> intro h <;>
    first
      | (simp only [Option.some.injEq] at h
         subst h
         first | omega | (dsimp only; omega))
      | cases h

def R (o : Option (Bool × AS)) (r : core.result.Result Bool x509.Error) (s' : x509.PemBlocks) :
    Prop :=
  match o with
  | none => ∃ e, r = .Err e
  | some (t, σ) => r = .Ok t ∧ α s' = σ ∧ Done s'

theorem R_some {t : Bool} {σ : AS} {r : core.result.Result Bool x509.Error}
    {s' : x509.PemBlocks} (h1 : r = .Ok t) (h2 : α s' = σ) (h3 : Done s') :
    R (some (t, σ)) r s' := ⟨h1, h2, h3⟩

theorem boundary_effect (s : x509.PemBlocks) (b : U8) («at» : Usize) (hd : Done s) (hi : Inv (α s))
    (hm : (α s).len + (α s).dashes < Usize.max) :
    ∃ r s', x509.PemBlocks.impl.boundary s b «at» = ok (r, s') ∧
      R (astep (α s) (UInt8.ofNat b.val)) r s' := by
  obtain ⟨n, hn⟩ := prefix_byte_effect s hd
  have hdash : s.boundary.suffix = true ∨ s.boundary.dashes.val ≤ 4 := hi
  have hlen : s.boundary.label_len.val < Usize.max := by simp only [α] at hm; omega
  simp only [α] at hm
  have hc := toNat_u8 b
  by_cases hsuf : s.boundary.suffix = true
  · by_cases hbl : b.val = 32 ∨ b.val = 9 ∨ b.val = 11 ∨ b.val = 12
    · have hpb : x509.pem_blank b = ok true := by
        rw [pem_blank_effect]
        simp only [isPemBlankNat, decide_eq_true hbl]
      have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Ok false, s) := by
        simp [x509.PemBlocks.impl.boundary, hn, hsuf, hpb]
      have hst : astep (α s) (UInt8.ofNat b.val) = some (false, α s) := by
        rw [astep, ite_eq_left (show (α s).suffix = true from hsuf), hc, ite_eq_left hbl]
      exact ⟨_, _, hb, by rw [hst]; exact R_some rfl rfl hd⟩
    · have hpb : x509.pem_blank b = ok false := by
        rw [pem_blank_effect]
        simp only [isPemBlankNat, decide_eq_false hbl]
      have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Err .Pem, s) := by
        simp [x509.PemBlocks.impl.boundary, hn, hsuf, hpb]
      have hst : astep (α s) (UInt8.ofNat b.val) = none := by
        rw [astep, ite_eq_left (show (α s).suffix = true from hsuf), hc, ite_eq_right hbl]
      exact ⟨_, _, hb, by rw [hst]; exact ⟨_, rfl⟩⟩
  · have hsuf' : s.boundary.suffix = false := by simpa using hsuf
    have hd4 : s.boundary.dashes.val ≤ 4 := by simpa [hsuf'] using hdash
    by_cases h45 : b.val = 45
    · have hb45 : b = 45#u8 := (litU _ _).mpr h45
      have hc45 : (UInt8.ofNat b.val).toNat = 45 := by rw [hc, h45]
      obtain ⟨z, hz, hzv⟩ := add_one s.boundary.dashes (by omega)
      by_cases h5 : s.boundary.dashes.val + 1 = 5
      · have hz5 : z = 5#usize := (litU _ _).mpr (by rw [hzv, h5]; rfl)
        by_cases hs : s.boundary.separator = true
        · have hb : x509.PemBlocks.impl.boundary s b «at» =
              ok (.Err .Pem, { s with boundary := { s.boundary with dashes := z } }) := by
            simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, lift, hz, hz5, hs,
              Library.result_branch_ok]
          have hst : astep (α s) (UInt8.ofNat b.val) = none := by
            rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_left hc45,
              ite_eq_left (show (α s).dashes + 1 = 5 from h5),
              ite_eq_left (show (α s).sep = true from hs)]
          exact ⟨_, _, hb, by rw [hst]; exact ⟨_, rfl⟩⟩
        · have hb : x509.PemBlocks.impl.boundary s b «at» =
              ok (.Ok true,
                { s with boundary := { s.boundary with dashes := z, suffix := true } }) := by
            simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, lift, hz, hz5, hs,
              Library.result_branch_ok]
          have hst : astep (α s) (UInt8.ofNat b.val) =
              some (true, { α s with dashes := 5, suffix := true }) := by
            rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_left hc45,
              ite_eq_left (show (α s).dashes + 1 = 5 from h5),
              ite_eq_right (show ¬ (α s).sep = true from hs)]
          exact ⟨_, _, hb, by rw [hst]; exact R_some rfl (by simp [α, hzv, h5]) hd⟩
      · have hz5 : ¬ z = 5#usize := fun e => h5 (by rw [← hzv, e]; rfl)
        have hb : x509.PemBlocks.impl.boundary s b «at» =
            ok (.Ok false, { s with boundary := { s.boundary with dashes := z } }) := by
          simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, lift, hz, hz5,
            Library.result_branch_ok]
        have hst : astep (α s) (UInt8.ofNat b.val) =
            some (false, { α s with dashes := (α s).dashes + 1 }) := by
          rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_left hc45,
            ite_eq_right (show ¬ (α s).dashes + 1 = 5 from h5)]
        exact ⟨_, _, hb, by rw [hst]; exact R_some rfl (by simp [α, hzv]) hd⟩
    · have hb45 : ¬ b = 45#u8 := fun e => h45 ((litU _ _).mp e)
      have hc45 : ¬ (UInt8.ofNat b.val).toNat = 45 := by rw [hc]; exact h45
      by_cases h2 : 1 < s.boundary.dashes.val
      · have hgt : s.boundary.dashes > 1#usize := by scalar_tac
        have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Err .Pem, s) := by
          simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt]
        have hst : astep (α s) (UInt8.ofNat b.val) = none := by
          rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_right hc45,
            ite_eq_left (show 1 < (α s).dashes from h2)]
        exact ⟨_, _, hb, by rw [hst]; exact ⟨_, rfl⟩⟩
      · have hgt : ¬ s.boundary.dashes > 1#usize := by scalar_tac
        have hst : astep (α s) (UInt8.ofNat b.val) =
            match dash (α s) with
            | none => none
            | some σ₁ => char σ₁ (UInt8.ofNat b.val) := by
          rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_right hc45,
            ite_eq_right (show ¬ 1 < (α s).dashes from h2)]
        obtain ⟨r, s₁, hr, hrel⟩ := label_dash_effect s hlen
        rw [hst]
        generalize hda : dash (α s) = o at hrel ⊢
        cases o with
        | none =>
          obtain ⟨e, rfl⟩ := hrel
          have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Err e, s₁) := by
            simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt, hr,
              Library.result_branch_err, Library.result_residual_same]
          exact ⟨_, _, hb, ⟨e, rfl⟩⟩
        | some σ₁ =>
          obtain ⟨rfl, hα, hst₁, hpre⟩ := hrel
          have hd₁ : Done s₁ := by
            unfold Done
            rw [hst₁, hpre]
            exact hd
          have hlen₁ : s₁.boundary.label_len.val < Usize.max := by
            have h1 := dash_len _ _ hda
            have e1 : s₁.boundary.label_len.val = σ₁.len := by rw [← hα]; rfl
            simp only [α] at h1
            omega
          subst hα
          have v32 : (32#u8).val = 32 := rfl
          by_cases hbad : (s₁.boundary.label_len.val = 0 ∧ b.val = 32) ∨
              (s₁.boundary.separator = true ∧ b.val = 32) ∨ b.val ≤ 31 ∨ 127 ≤ b.val
          · have href : x509.label_byte_refused s₁.boundary.label_len s₁.boundary.separator b =
                ok true := by
              rw [label_byte_refused_effect]
              simp only [decide_eq_true hbad]
            have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Err .Pem, s₁) := by
              simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt, hr,
                Library.result_branch_ok, href]
            have hch : char (α s₁) (UInt8.ofNat b.val) = none := by
              simp only [char, α, hc]
              rw [ite_eq_left hbad]
            exact ⟨_, _, hb, by
              show R (char (α s₁) (UInt8.ofNat b.val)) _ _
              rw [hch]
              exact ⟨_, rfl⟩⟩
          · have href : x509.label_byte_refused s₁.boundary.label_len s₁.boundary.separator b =
                ok false := by
              rw [label_byte_refused_effect]
              simp only [decide_eq_false hbad]
            obtain ⟨z, hz, hzv⟩ := add_one s₁.boundary.label_len (by omega)
            have hb : x509.PemBlocks.impl.boundary s b «at» =
                ok (.Ok false, { s₁ with boundary :=
                  { s₁.boundary with label_len := z, separator := decide (b = 32#u8) } }) := by
              simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt, hr,
                Library.result_branch_ok, href, lift, hz]
            have hch : char (α s₁) (UInt8.ofNat b.val) =
                some (false, ⟨s₁.boundary.label_len.val + 1, s₁.boundary.dashes.val,
                  decide (b.val = 32), s₁.boundary.suffix⟩) := by
              simp only [char, α, hc]
              rw [ite_eq_right hbad]
            refine ⟨_, _, hb, ?_⟩
            show R (char (α s₁) (UInt8.ofNat b.val)) _ _
            rw [hch]
            exact R_some rfl (by simp [α, hzv, litU b 32#u8, v32]) hd₁

end X509Proofs.Effect
