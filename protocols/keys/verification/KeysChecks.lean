import Library
import FictionetProtoKeys
import KeysProtoSpec
import KeysProperties

/-!
# The key parser's checks on one value's contents

The translated key parser reads the contents octets of each value through
`Frame::advance_byte`, which counts them and keeps the first two, whether
any is nonzero (INTEGER) and their big-endian value (OBJECT IDENTIFIER).
`Frame::finish` then checks the value, and `Frame::is_oid` compares an
identifier with a known one. The theorems here feed the contents of a value
through `advance_byte` exactly as the parser does and state what the checks
decide against `rfc/keys` (`Keys`) and `rfc/asn1` (`Asn1Spec`).
-/

open Aeneas Aeneas.Std Result fictionet_proto_keys

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KeysChecks

deriving instance DecidableEq for keys.Kind

/-! ## Reading contents octets -/

/-- The big-endian value of an identifier's contents as the parser keeps
it: `none` once it no longer fits in 128 bits. -/
def accNat (o : Option Nat) (b : Nat) : Option Nat :=
  match o with
  | none => none
  | some v => if v * 256 + b < 2 ^ 128 then some (v * 256 + b) else none

/-- `accNat` over a list of octets, from zero. -/
def accList (c : List U8) : Option Nat := c.foldl (fun o b => accNat o b.val) (some 0)

theorem oid_step_spec (o : Option U128) (b : U8) :
    ∃ o', keys.oid_step o b = ok o' ∧ o'.map (·.val) = accNat (o.map (·.val)) b.val := by
  cases o with
  | none => exact ⟨none, by simp [keys.oid_step], by simp [accNat]⟩
  | some v =>
    have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]
    have hb : b.val < 256 := b.bv.isLt
    have hcast : (UScalar.cast .U128 b).val = b.val := by
      simp [UScalar.cast_val_eq, UScalarTy.numBits]
      omega
    have hmul := U128.checked_mul_bv_spec v 256#u128
    cases hm : U128.checked_mul v 256#u128 with
    | none =>
      rw [hm] at hmul
      simp at hmul
      refine ⟨none, by simp [keys.oid_step, lift, hm], ?_⟩
      simp only [Option.map, accNat]
      split
      · rename_i h
        exact absurd h (by omega)
      · rfl
    | some s =>
      rw [hm] at hmul
      have hs : s.val = v.val * 256 := by simpa using hmul.2.1
      have hadd := U128.checked_add_bv_spec s (UScalar.cast .U128 b)
      cases ha : U128.checked_add s (UScalar.cast .U128 b) with
      | none =>
        rw [ha] at hadd
        simp at hadd
        refine ⟨none, by simp [keys.oid_step, lift, hm, ha], ?_⟩
        simp only [Option.map, accNat]
        split
        · rename_i h
          exact absurd h (by omega)
        · rfl
      | some w =>
        rw [ha] at hadd
        have hw : w.val = s.val + (UScalar.cast .U128 b).val := by simpa using hadd.2.1
        refine ⟨some w, by simp [keys.oid_step, lift, hm, ha], ?_⟩
        simp only [Option.map, accNat]
        split
        · simp only [Option.some.injEq]
          omega
        · rename_i h
          exact absurd (by omega) h

theorem kind_eq_integer (a : keys.Kind) :
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a .Integer = ok (decide (a = .Integer)) := by
  cases a <;> simp [keys.Kind.Insts.CoreCmpPartialEqKind.eq, keys.Kind.read_discriminant]

theorem kind_eq_oid (a : keys.Kind) :
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a .Oid = ok (decide (a = .Oid)) := by
  cases a <;> simp [keys.Kind.Insts.CoreCmpPartialEqKind.eq, keys.Kind.read_discriminant]

/-- One contents octet. -/
theorem advance_byte_spec (f : keys.Frame) (b : U8) (h : f.length.val < Usize.max) :
    ∃ n : Usize, ∃ o : Option U128, n.val = f.length.val + 1 ∧
      o.map (·.val) = (if f.kind = .Oid then accNat (f.oid.map (·.val)) b.val
        else f.oid.map (·.val)) ∧
      keys.Frame.advance_byte f b = ok (.Ok (),
        { f with first := if f.length = 0#usize then b else f.first,
                 second := if f.length = 1#usize then b else f.second,
                 nonzero := if f.kind = .Integer then (f.nonzero || b != 0#u8) else f.nonzero,
                 length := n, oid := o }) := by
  have hadd := Usize.checked_add_bv_spec f.length 1#usize
  obtain ⟨n, hn, hv⟩ : ∃ n : Usize, Usize.checked_add f.length 1#usize = some n ∧
      n.val = f.length.val + 1 := by
    split at hadd
    · rename_i z hz
      exact ⟨z, hz, by simpa using hadd.2.1⟩
    · simp at hadd
      omega
  obtain ⟨o', ho', hov⟩ := oid_step_spec f.oid b
  by_cases hk : f.kind = .Oid
  · refine ⟨n, o', hv, by simp [hk, hov], ?_⟩
    simp only [keys.Frame.advance_byte, kind_eq_integer, kind_eq_oid, hk, ho', lift, hn,
      core.option.Option.ok_or, Library.result_branch_ok, bind_ok, decide_true, decide_false,
      reduceCtorEq, ↓reduceIte]
    split_ifs <;> simp_all
  · refine ⟨n, f.oid, hv, by simp [hk], ?_⟩
    simp only [keys.Frame.advance_byte, kind_eq_integer, kind_eq_oid, hk, lift, hn,
      core.option.Option.ok_or, Library.result_branch_ok, bind_ok, decide_false,
      ↓reduceIte]
    split_ifs <;> simp_all

/-- What the parser's frame holds after reading the octets `c` of a value
of kind `kind`, from a fresh frame. -/
structure Read (knd : keys.Kind) (slt : Usize) (c : List U8) (f : keys.Frame) : Prop where
  kind : f.kind = knd
  slot : f.slot = slt
  result : f.result = .Ok ()
  out : f.out = none
  fields : f.fields = Array.repeat 10#usize fictionet_codec.parse.Span.EMPTY
  next : f.next = 0#usize
  version : f.version = 0#u8
  algorithm : f.algorithm = 0#u8
  curve_len : f.curve_len = 0#usize
  length : f.length.val = c.length
  first : f.first = c.headD 0#u8
  second : f.second = (c.drop 1).headD 0#u8
  nonzero : f.nonzero = (decide (knd = .Integer) && c.any (· != 0#u8))
  oid : f.oid.map (·.val) = if knd = .Oid then accList c else some 0

/-- The parser's step on one contents octet, as `Frame::step` takes it:
the frame after `advance_byte`, with its result. -/
def feedStep (f : keys.Frame) (b : U8) : Result keys.Frame := do
  let (r, f') ← keys.Frame.advance_byte f b
  ok { f' with result := r }

theorem read_nil (kind : keys.Kind) (slot : Usize) :
    ∃ f, keys.Frame.new kind slot = ok f ∧ Read kind slot [] f := by
  refine ⟨_, rfl, ?_⟩
  constructor <;> first | rfl | simp [accList]

theorem read_snoc {kind : keys.Kind} {slot : Usize} {pre : List U8} {f : keys.Frame}
    (h : Read kind slot pre f) (b : U8) (hl : pre.length < Usize.max) :
    ∃ f', feedStep f b = ok f' ∧ Read kind slot (pre ++ [b]) f' := by
  obtain ⟨n, o, hn, ho, hstep⟩ := advance_byte_spec f b (by rw [h.length]; exact hl)
  let f' : keys.Frame :=
    { f with result := .Ok (), first := if f.length = 0#usize then b else f.first,
             second := if f.length = 1#usize then b else f.second,
             nonzero := if f.kind = .Integer then (f.nonzero || b != 0#u8) else f.nonzero,
             length := n, oid := o }
  refine ⟨f', by simp [feedStep, hstep, f'], ?_⟩
  have hlen := h.length
  constructor
  · exact h.kind
  · exact h.slot
  · rfl
  · exact h.out
  · exact h.fields
  · exact h.next
  · exact h.version
  · exact h.algorithm
  · exact h.curve_len
  · show n.val = (pre ++ [b]).length
    simp [hn, hlen]
  · show (if f.length = 0#usize then b else f.first) = (pre ++ [b]).headD 0#u8
    rw [h.first]
    by_cases hp : pre = []
    · subst hp
      simp at hlen
      have : f.length = 0#usize := by
        apply UScalar.eq_of_val_eq; simpa using hlen
      simp [this]
    · have : f.length ≠ 0#usize := by
        intro he
        have := congrArg UScalar.val he
        simp [hlen] at this
        exact hp this
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
      simp [this]
  · show (if f.length = 1#usize then b else f.second) = ((pre ++ [b]).drop 1).headD 0#u8
    rw [h.second]
    match pre, hlen with
    | [], hlen =>
      have : f.length ≠ 1#usize := by
        intro he; have := congrArg UScalar.val he; simp [hlen] at this
      simp [this]
    | [x], hlen =>
      have : f.length = 1#usize := by
        apply UScalar.eq_of_val_eq; simpa using hlen
      simp [this]
    | x :: y :: ys, hlen =>
      have : f.length ≠ 1#usize := by
        intro he; have := congrArg UScalar.val he; simp [hlen] at this
      simp [this]
  · show (if f.kind = .Integer then (f.nonzero || b != 0#u8) else f.nonzero) =
      (decide (kind = .Integer) && (pre ++ [b]).any (· != 0#u8))
    rw [h.nonzero, h.kind]
    by_cases hk : kind = .Integer <;> simp [hk, List.any_append]
  · show o.map (·.val) = if kind = .Oid then accList (pre ++ [b]) else some 0
    rw [ho, h.kind]
    by_cases hk : kind = .Oid
    · simp only [hk, ite_true]
      rw [h.oid]
      simp [hk, accList, List.foldl_append]
    · simp only [hk, ite_false]
      rw [h.oid]
      simp [hk]

theorem read_all {kind : keys.Kind} {slot : Usize} :
    ∀ (c pre : List U8) (f : keys.Frame), Read kind slot pre f →
      pre.length + c.length ≤ Usize.max →
      ∃ f', c.foldlM feedStep f = ok f' ∧ Read kind slot (pre ++ c) f'
  | [], pre, f, h, _ => ⟨f, rfl, by simpa using h⟩
  | b :: c, pre, f, h, hl => by
    obtain ⟨f1, h1, hr1⟩ := read_snoc h b (by simp at hl; omega)
    obtain ⟨f2, h2, hr2⟩ := read_all c (pre ++ [b]) f1 hr1 (by simp at hl ⊢; omega)
    refine ⟨f2, ?_, by simpa using hr2⟩
    simp [List.foldlM, h1, h2]

/-- The frame of a value of kind `kind` after its contents `c`. -/
theorem read (kind : keys.Kind) (slot : Usize) (c : List U8) (hl : c.length ≤ Usize.max) :
    ∃ f, (do let f ← keys.Frame.new kind slot; c.foldlM feedStep f) = ok f ∧
      Read kind slot c f := by
  obtain ⟨f0, h0, hr0⟩ := read_nil kind slot
  obtain ⟨f, hf, hr⟩ := read_all c [] f0 hr0 (by simpa using hl)
  exact ⟨f, by simp [h0, hf], by simpa using hr⟩

/-! ## RFC 8410 Section 7: the Ed25519 private key -/

/-- The octet of the translation for an octet of the spec. -/
abbrev octet (b : UInt8) : U8 := ⟨b.toBitVec⟩

/-- RFC 8410 Section 7: `CurvePrivateKey ::= OCTET STRING`, which for
Ed25519 holds the 32-octet seed. The translated parser, reading the
contents `c` of the CurvePrivateKey of an Ed25519 key (its root kind
`Ed25519PrivateKey`) octet by octet as `Frame::step` does, accepts them
exactly when they break no MUST rule of `Keys.CurveKeyMust .ed25519`, and
otherwise reports its length error, exactly when `c` breaks the length
rule. -/
theorem ed25519_private_key_rfc (c : Asn1Spec.Bytes) (slot : Usize)
    (hl : c.length ≤ Usize.max) :
    ∃ f, (do
        let f ← keys.Frame.new .Ed25519PrivateKey slot
        (c.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      (keys.Frame.finish f = ok (.Ok ()) ↔ ∀ e, ¬ Keys.CurveKeyMust .ed25519 c e) ∧
      (keys.Frame.finish f = ok (.Err .Length) ↔
        Keys.CurveKeyMust .ed25519 c .privateKeyLength) := by
  obtain ⟨f, hf, hr⟩ := read .Ed25519PrivateKey slot (c.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  have hlen : f.length.val = c.length := by simpa using hr.length
  have hmust : ∀ e, Keys.CurveKeyMust .ed25519 c e ↔ e = .privateKeyLength ∧ c.length ≠ 32 := by
    intro e
    cases e <;> simp [Keys.CurveKeyMust, Keys.CurveAlg.keyLength]
  have hfin : keys.Frame.finish f =
      ok (if c.length ≠ 32 then .Err .Length else .Ok ()) := by
    have h32 : (f.length != 32#usize) = decide (c.length ≠ 32) := by
      by_cases hc : c.length = 32
      · have : f.length = 32#usize := by apply UScalar.eq_of_val_eq; simpa [hc] using hlen
        simp [this, hc]
      · have : f.length ≠ 32#usize := by
          intro he; have := congrArg UScalar.val he; simp [hlen] at this; exact hc this
        simp [this, hc]
    simp only [keys.Frame.finish, hr.kind, h32]
    by_cases hc : c.length = 32 <;> simp [hc]
  rw [hfin]
  by_cases hc : c.length = 32
  · simp [hc, hmust]
  · simp [hc, hmust]

/-! ## Identifiers -/

theorem usize_max_ge' : 4294967295 ≤ Usize.max := by
  have h := Usize.max_succ_eq_pow
  rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] at h <;> omega

/-- The big-endian value of octets from a running value `a`. -/
def be (a : Nat) (c : List UInt8) : Nat := c.foldl (fun acc b => acc * 256 + b.toNat) a

theorem octet_val (b : UInt8) : (octet b).val = b.toNat := rfl

theorem be_ge (a : Nat) : ∀ c : List UInt8, a ≤ be a c
  | [] => le_refl _
  | b :: c => by
    have := be_ge (a * 256 + b.toNat) c
    simp only [be, List.foldl] at this ⊢
    omega

theorem be_none : ∀ c : List UInt8,
    c.foldl (fun o b => accNat o (octet b).val) none = none
  | [] => rfl
  | b :: c => by simpa [accNat] using be_none c

theorem acc_be : ∀ (c : List UInt8) (a : Nat), a < 2 ^ 128 →
    c.foldl (fun o b => accNat o (octet b).val) (some a) =
      if be a c < 2 ^ 128 then some (be a c) else none
  | [], a, h => by
    simp only [List.foldl, be]
    exact (if_pos h).symm
  | b :: c, a, h => by
    rw [List.foldl_cons]
    have hstep : accNat (some a) (octet b).val =
        if a * 256 + b.toNat < 2 ^ 128 then some (a * 256 + b.toNat) else none := rfl
    have hbe : be a (b :: c) = be (a * 256 + b.toNat) c := rfl
    rw [hstep, hbe]
    by_cases hb : a * 256 + b.toNat < 2 ^ 128
    · rw [if_pos hb]
      exact acc_be c _ hb
    · rw [if_neg hb, be_none]
      have := be_ge (a * 256 + b.toNat) c
      rw [if_neg (by omega)]

theorem accList_be (c : List UInt8) :
    accList (c.map octet) = if Asn1Spec.bigEndian c < 2 ^ 128 then some (Asn1Spec.bigEndian c)
      else none := by
  have := acc_be c 0 (by decide)
  simp only [accList, List.foldl_map]
  exact this

theorem be_lt (a : Nat) : ∀ c : List UInt8, be a c < (a + 1) * 256 ^ c.length
  | [] => by simp [be]
  | b :: c => by
    have h := be_lt (a * 256 + b.toNat) c
    have hb : b.toNat < 256 := b.toNat_lt
    have hbe : be a (b :: c) = be (a * 256 + b.toNat) c := rfl
    rw [hbe]
    calc be (a * 256 + b.toNat) c < (a * 256 + b.toNat + 1) * 256 ^ c.length := h
      _ ≤ ((a + 1) * 256) * 256 ^ c.length := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * 256 ^ (b :: c).length := by simp [pow_succ]; ring

theorem be_snoc (a : Nat) (c : List UInt8) (b : UInt8) :
    be a (c ++ [b]) = be a c * 256 + b.toNat := by
  simp [be, List.foldl_append]

theorem be_inj : ∀ (c d : List UInt8), c.length = d.length → be 0 c = be 0 d → c = d := by
  intro c
  induction c using List.reverseRecOn with
  | nil =>
    intro d hl _
    cases d with
    | nil => rfl
    | cons _ _ => simp at hl
  | append_singleton c x ih =>
    intro d hl he
    induction d using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton d y _ =>
      rw [be_snoc, be_snoc] at he
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      have h1 : be 0 c = be 0 d := by omega
      have h2 : x.toNat = y.toNat := by omega
      have hcd := ih d (by simpa using hl) h1
      subst hcd
      have : x = y := UInt8.toNat_inj.mp h2
      rw [this]

/-- The identifier comparison, as a loop from position `i`. -/
theorem is_oid_loop_spec (f : keys.Frame) (e : Slice U8) :
    ∀ (k : Nat) (acc : Option U128) (i : Usize), e.val.length - i.val = k →
      i.val ≤ e.val.length →
      ∃ b, keys.Frame.is_oid_loop f e acc i = ok b ∧
        (b = true ↔ f.length.val = e.val.length ∧ ∃ v, f.oid.map (·.val) = some v ∧
          (e.val.drop i.val).foldl (fun o b => accNat o b.val) (acc.map (·.val)) = some v) := by
  intro k
  induction k with
  | zero =>
    intro acc i hk hle
    have hi : i.val = e.val.length := by omega
    rw [keys.Frame.is_oid_loop]
    have hnlt : ¬ (i < Slice.len e) := by
      intro h; have : i.val < (Slice.len e).val := h; simp at this; omega
    simp only [hnlt, ↓reduceIte, hi, List.drop_length, List.foldl_nil]
    by_cases hl : f.length.val = e.val.length
    · have hlen : ¬ (f.length != Slice.len e) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]
        apply UScalar.eq_of_val_eq; simp [hl]
      simp only [hlen, Bool.false_eq_true, ↓reduceIte]
      cases ho : f.oid with
      | none => exact ⟨false, by simp, by simp⟩
      | some r =>
        cases acc with
        | none => exact ⟨false, by simp, by simp⟩
        | some w =>
          refine ⟨decide (r = w), by simp, ?_⟩
          simp only [decide_eq_true_eq, Option.map_some, Option.some.injEq, hl, true_and]
          constructor
          · rintro rfl; exact ⟨_, rfl, rfl⟩
          · rintro ⟨v, rfl, h⟩; exact UScalar.eq_of_val_eq h.symm
    · have hlen : (f.length != Slice.len e) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro he; apply hl; have := congrArg UScalar.val he; simpa using this
      simp only [hlen, ↓reduceIte]
      exact ⟨false, rfl, by simp [hl]⟩
  | succ k ih =>
    intro acc i hk hle
    have hi : i.val < e.val.length := by omega
    rw [keys.Frame.is_oid_loop]
    have hlt : i < Slice.len e := by
      have : i.val < (Slice.len e).val := by simp; omega
      exact this
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) e i =
        ok (some e.val[i.val]) := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
        Slice.getElem?_Usize_eq, hi]; rfl
    obtain ⟨o', ho', hov⟩ := oid_step_spec acc e.val[i.val]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by have := e.property; scalar_tac))
    have hi1v' : i1.val = i.val + 1 := by scalar_tac
    simp only [hlt, ↓reduceIte, hget, ho', hi1, bind_ok]
    obtain ⟨b, hb, hbv⟩ := ih o' i1 (by omega) (by omega)
    refine ⟨b, hb, ?_⟩
    rw [hbv]
    have hdrop : e.val.drop i.val = e.val[i.val] :: e.val.drop i1.val := by
      rw [hi1v']; exact List.drop_eq_getElem_cons hi
    rw [hdrop, List.foldl_cons, hov]

/-- After the contents `c` of an OBJECT IDENTIFIER, the frame's comparison
with an identifier `d` of at most 16 octets is the equality of the octets. -/
theorem is_oid_read {slot : Usize} {c : List UInt8} {f : keys.Frame}
    (hr : Read .Oid slot (c.map octet) f) (e : Slice U8) (d : List UInt8)
    (he : e.val = d.map octet) (hd : d.length ≤ 16) :
    keys.Frame.is_oid f e = ok (decide (c = d)) := by
  obtain ⟨b, hb, hbv⟩ := is_oid_loop_spec f e _ (some 0#u128) 0#usize rfl (by simp)
  simp only [keys.Frame.is_oid, hb]
  congr 1
  have hlen : f.length.val = c.length := by simpa using hr.length
  have hoid : f.oid.map (·.val) = accList (c.map octet) := by simpa using hr.oid
  have hacc : (e.val.drop (0#usize).val).foldl (fun o b => accNat o b.val) ((some 0#u128).map (·.val)) =
      accList (d.map octet) := by
    simp [accList, he]
  rw [hacc, hoid, he, accList_be, accList_be] at hbv
  have hdl : Asn1Spec.bigEndian d < 2 ^ 128 := by
    have := be_lt 0 d
    have : (256 : Nat) ^ d.length ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) hd
    have h16 : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num
    simp only [Asn1Spec.bigEndian] at *
    unfold be at *
    omega
  have hbe : ∀ x : List UInt8, Asn1Spec.bigEndian x = be 0 x := fun _ => rfl
  rw [if_pos hdl] at hbv
  by_cases hcd : c = d
  · subst hcd
    simp only [decide_true]
    apply hbv.mpr
    refine ⟨by simp [hlen], _, ?_, rfl⟩
    rw [if_pos hdl]
  · simp only [hcd, decide_false]
    cases b with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hl, v, hv, hv'⟩ := hbv.mp rfl
      simp at hl
      have hv'' := Option.some.inj hv'
      split at hv
      · have := Option.some.inj hv
        apply hcd
        apply be_inj c d (by omega)
        rw [← hbe, ← hbe]; omega
      · simp at hv

/-- The octets of a translated slice constant. -/
abbrev octets (e : Slice U8) : List UInt8 := e.val.map (fun b => UInt8.ofNat b.val)

/-! ## RFC 5480 Section 2.1.1.1: the named curves -/

/-- RFC 5480 Section 2.1.1.1: secp256r1 and secp384r1 by their OBJECT
IDENTIFIER. After the contents `c` of an identifier, read as the parser
reads them, the translated comparison with the crate's two curve
identifiers matches exactly the ECParameters that `Keys.curveOfParams`
names P-256 and P-384. -/
theorem named_curve_rfc (c : Asn1Spec.Bytes) (slot : Usize) (hl : c.length ≤ Usize.max) :
    ∃ f, (do
        let f ← keys.Frame.new .Oid slot
        (c.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.PRIME256V1 = ok true ↔
        Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c)) = some .p256) ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.SECP384R1 = ok true ↔
        Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c)) = some .p384) := by
  obtain ⟨f, hf, hr⟩ := read .Oid slot (c.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_, ?_⟩
  · rw [is_oid_read hr _ [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07] (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES]; decide) (by decide)]
    have : Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c)) = some .p256 ↔
        c = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07] := by
      constructor
      · intro h
        obtain ⟨p, hp, ho⟩ := Keys.curveOfParams_some h
        cases hp
        obtain ⟨-, cc, he, hc⟩ := ho
        cases he
        rw [Keys.oidContent_canonical hc]
        decide +kernel
      · rintro rfl
        decide +kernel
    simp [this]
  · rw [is_oid_read hr _ [0x2b, 0x81, 0x04, 0x00, 0x22] (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES]; decide) (by decide)]
    have : Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c)) = some .p384 ↔
        c = [0x2b, 0x81, 0x04, 0x00, 0x22] := by
      constructor
      · intro h
        obtain ⟨p, hp, ho⟩ := Keys.curveOfParams_some h
        cases hp
        obtain ⟨-, cc, he, hc⟩ := ho
        cases he
        rw [Keys.oidContent_canonical hc]
        decide +kernel
      · rintro rfl
        decide +kernel
    simp [this]

/-! ## RFC 8017 A.1, RFC 5480 Section 2.1.1, RFC 8410 Section 3: the algorithms -/

/-- An identifier whose contents are `d` is the one whose arcs `d` encodes. -/
theorem oid_of_content {c : List UInt8} {o : Asn1Spec.Oid}
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) c) o) (o' : Asn1Spec.Oid)
    (hv : o'.valid) : c = o'.content ↔ o = o' := by
  constructor
  · rintro rfl
    exact Keys.oidNode_fun ho ⟨hv, _, rfl, Keys.oidContent_content o' hv⟩
  · rintro rfl
    obtain ⟨-, cc, he, hc⟩ := ho
    cases he
    exact Keys.oidContent_canonical hc

/-- RFC 8017 A.1 (rsaEncryption), RFC 5480 Section 2.1.1 (id-ecPublicKey)
and RFC 8410 Section 3 (id-Ed25519). After the contents `c` of the
algorithm OBJECT IDENTIFIER `o`, read as the parser reads them, the
translated comparisons with the crate's three algorithm identifiers match
exactly the identifiers `Keys.classify` puts in those classes. -/
theorem algorithm_rfc (c : Asn1Spec.Bytes) (o : Asn1Spec.Oid) (slot : Usize)
    (hl : c.length ≤ Usize.max) (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) c) o) :
    ∃ f, (do
        let f ← keys.Frame.new .Oid slot
        (c.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.RSA_ENCRYPTION = ok true ↔
        Keys.classify o = .rsa) ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY = ok true ↔
        Keys.classify o = .ec .ecPublicKey) ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.ED25519 = ok true ↔
        Keys.classify o = .curve .ed25519) := by
  obtain ⟨f, hf, hr⟩ := read .Oid slot (c.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [is_oid_read hr _ [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01] (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES]; decide) (by decide)]
    have hc := oid_of_content ho Keys.oidRsaEncryption (by simp [Keys.oidRsaEncryption, Asn1Spec.Oid.valid])
    have hcontent : Keys.oidRsaEncryption.content =
        [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01] := by decide +kernel
    rw [hcontent] at hc
    have hcl : Keys.classify o = .rsa ↔ o = Keys.oidRsaEncryption := by
      unfold Keys.classify; split_ifs <;> simp_all
    simp [hc, hcl]
  · rw [is_oid_read hr _ [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01] (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES]; decide) (by decide)]
    have hc := oid_of_content ho Keys.oidEcPublicKey (by simp [Keys.oidEcPublicKey, Asn1Spec.Oid.valid])
    have hcontent : Keys.oidEcPublicKey.content = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01] := by
      decide +kernel
    rw [hcontent] at hc
    have hcl : Keys.classify o = .ec .ecPublicKey ↔ o = Keys.oidEcPublicKey := by
      unfold Keys.classify; split_ifs <;> simp_all <;> decide
    simp [hc, hcl]
  · rw [is_oid_read hr _ [0x2b, 0x65, 0x70] (by simp only [fictionet_proto_x509.x509.oid.PRIME256V1, fictionet_proto_x509.x509.oid.SECP384R1, fictionet_proto_x509.x509.oid.RSA_ENCRYPTION, fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES, fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES]; decide) (by decide)]
    have hc := oid_of_content ho Keys.oidEd25519 (by simp [Keys.oidEd25519, Asn1Spec.Oid.valid])
    have hcontent : Keys.oidEd25519.content = [0x2b, 0x65, 0x70] := by decide +kernel
    rw [hcontent] at hc
    have hcl : Keys.classify o = .curve .ed25519 ↔ o = Keys.oidEd25519 := by
      unfold Keys.classify; split_ifs <;> simp_all <;> decide
    simp [hc, hcl]

/-! ## RFC 5480 Section 2.2: the EC public key -/

/-- Reduce a `match` on a scalar literal: the arms whose pattern differs
are refuted by evaluation. -/
macro "match_lit" : tactic => `(tactic| (split <;> first
  | rfl
  | (rename_i h; exact absurd h (by decide))
  | (rename_i h _; exact absurd h (by decide))
  | (rename_i h _ _; exact absurd h (by decide))
  | simp))

theorem add2 (w : Usize) (hw : w.val ≤ 10000) :
    ∃ z : Usize, Usize.checked_add w 2#usize = some z ∧ z.val = w.val + 2 := by
  have h := Usize.checked_add_bv_spec w 2#usize
  have := usize_max_ge'
  split at h
  · rename_i z hz
    exact ⟨z, hz, by simpa using h.2.1⟩
  · simp at h
    omega

theorem point_length_other (w : Usize) (x : U8) (h2 : x ≠ 2#u8) (h3 : x ≠ 3#u8)
    (h4 : x ≠ 4#u8) : keys.point_length w x = ok (.Err .Bits) := by
  unfold keys.point_length
  split
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · rfl

theorem point_length_spec (w : Usize) (x : U8) (hw : w.val ≤ 1000) :
    ∃ r, keys.point_length w x = ok r ∧ ∀ n : Usize, r = .Ok n ↔
      (((x.val = 2 ∨ x.val = 3) ∧ n.val = w.val + 2) ∨ (x.val = 4 ∧ n.val = 2 * w.val + 2)) := by
  have := usize_max_ge'
  by_cases h2 : x = 2#u8
  · subst h2
    obtain ⟨z, hz, hzv⟩ := add2 w (by omega)
    refine ⟨.Ok z, by simp only [keys.point_length, lift, hz, bind_ok]; match_lit, fun n => ?_⟩
    have hx : (2#u8).val = 2 := rfl
    rw [hx]
    constructor
    · intro he; cases he; left; exact ⟨Or.inl rfl, hzv⟩
    · rintro (⟨-, hn⟩ | ⟨hx4, -⟩)
      · have : z = n := UScalar.eq_of_val_eq (by omega)
        rw [this]
      · omega
  by_cases h3 : x = 3#u8
  · subst h3
    obtain ⟨z, hz, hzv⟩ := add2 w (by omega)
    refine ⟨.Ok z, by simp only [keys.point_length, lift, hz, bind_ok]; match_lit, fun n => ?_⟩
    have hx : (3#u8).val = 3 := rfl
    rw [hx]
    constructor
    · intro he; cases he; left; exact ⟨Or.inr rfl, hzv⟩
    · rintro (⟨-, hn⟩ | ⟨hx4, -⟩)
      · have : z = n := UScalar.eq_of_val_eq (by omega)
        rw [this]
      · omega
  by_cases h4 : x = 4#u8
  · subst h4
    have hm := Usize.checked_mul_bv_spec w 2#usize
    obtain ⟨m, hm', hmv⟩ : ∃ m : Usize, Usize.checked_mul w 2#usize = some m ∧
        m.val = w.val * 2 := by
      split at hm
      · rename_i z hz
        exact ⟨z, hz, by simpa using hm.2.1⟩
      · simp at hm
        omega
    obtain ⟨z, hz, hzv⟩ := add2 m (by omega)
    refine ⟨.Ok z, by simp only [keys.point_length, lift, hm', hz, bind_ok]; match_lit, fun n => ?_⟩
    have hx : (4#u8).val = 4 := rfl
    rw [hx]
    constructor
    · intro he; cases he; right; exact ⟨rfl, by omega⟩
    · rintro (⟨hx23, -⟩ | ⟨-, hn⟩)
      · omega
      · have : z = n := UScalar.eq_of_val_eq (by omega)
        rw [this]
  refine ⟨.Err .Bits, point_length_other w x h2 h3 h4, fun n => ?_⟩
  simp only [reduceCtorEq, false_iff]
  have n2 : x.val ≠ 2 := fun he => h2 (UScalar.eq_of_val_eq (by rw [he]; rfl))
  have n3 : x.val ≠ 3 := fun he => h3 (UScalar.eq_of_val_eq (by rw [he]; rfl))
  have n4 : x.val ≠ 4 := fun he => h4 (UScalar.eq_of_val_eq (by rw [he]; rfl))
  omega

/-- The bits of whole octets read back as the octets. -/
theorem bitsToBytes_octets : ∀ l : List UInt8, Keys.bitsToBytes (l.flatMap Asn1Spec.octetBits) = l
  | [] => rfl
  | b :: l => by
    have hb : ∀ b : UInt8,
        (([7, 6, 5, 4, 3, 2, 1, 0].map (fun i => b.toNat / 2 ^ i % 2 == 1)).foldl
          (fun (acc : Nat) (x : Bool) => acc * 2 + (if x = true then 1 else 0)) 0).toUInt8 = b := by
      decide
    have := bitsToBytes_octets l
    simp only [List.flatMap_cons, Asn1Spec.octetBits, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, Keys.bitsToBytes] at this ⊢
    rw [this]
    have := hb b
    simp only [List.map_cons, List.map_nil] at this
    rw [this]

theorem octetBits_length (l : List UInt8) : (l.flatMap Asn1Spec.octetBits).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, Asn1Spec.octetBits, ih]; ring

/-- The BIT STRING check of `Frame::finish` on contents `u :: rest`: at
least one octet after the unused-bits octet, and no unused bits. -/
theorem bits_fin {knd : keys.Kind} {slot : Usize} {u : UInt8} {rest : List UInt8} {f : keys.Frame}
    (hk : knd = .Bits ∨ knd = .ImplicitBits) (hr : Read knd slot ((u :: rest).map octet) f) :
    keys.Frame.finish f = ok (if rest = [] ∨ u.toNat ≠ 0 then .Err .Bits else .Ok ()) := by
  have hlen : f.length.val = rest.length + 1 := by simpa using hr.length
  have hfirst : f.first = octet u := by simpa using hr.first
  have hk' := hr.kind
  rcases hk with rfl | rfl
  all_goals
    simp only [keys.Frame.finish, hk']
    by_cases hr0 : rest = []
    · have : f.length < 2#usize := by
        show f.length.val < 2
        rw [hlen, hr0]; simp
      simp [this, hr0]
    · have : ¬ f.length < 2#usize := by
        show ¬ f.length.val < 2
        rw [hlen]
        cases rest with
        | nil => exact absurd rfl hr0
        | cons _ _ => simp
      simp only [this, ↓reduceIte, hr0, false_or]
      by_cases hu : u.toNat = 0
      · have : f.first = 0#u8 := by
          rw [hfirst]; apply UScalar.eq_of_val_eq; rw [octet_val]; simpa using hu
        simp [this, hu]
      · have : f.first ≠ 0#u8 := by
          rw [hfirst]; intro he; apply hu; have := congrArg UScalar.val he
          rw [octet_val] at this; simpa using this
        simp [this, hu]

/-- The EC point checks on the frame of a BIT STRING whose DER contents
`bc` hold `bits`. -/
theorem point_core {knd : keys.Kind} {slot : Usize} {bc : List UInt8} {bits : List Bool}
    {f : keys.Frame} (hk : knd = .Bits ∨ knd = .ImplicitBits)
    (hr : Read knd slot (bc.map octet) f) (hc : Asn1Spec.BitStringContent false bc bits)
    (curve : Keys.Curve) (w : Usize) (hw : w.val = curve.fieldBytes) :
    (keys.Frame.finish f = ok (.Ok ()) ∧ keys.point_length w f.second = ok (.Ok f.length)) ↔
      ∀ e, ¬ Keys.EcPublicMust (some curve) bits e := by
  have hfb : curve.fieldBytes ≤ 66 := by cases curve <;> decide
  obtain ⟨r, hpl, hrv⟩ := point_length_spec w f.second (by omega)
  have hmust : (∀ e, ¬ Keys.EcPublicMust (some curve) bits e) ↔
      Keys.EcPointPrefixOk bits ∧ Keys.EcPointLengthOk curve bits := by
    constructor
    · intro h
      have := h .publicKeyFormat
      simp only [Keys.EcPublicMust, not_or, not_exists, not_and, not_not] at this
      exact ⟨this.1, this.2 curve rfl⟩
    · rintro ⟨hp, hlk⟩ e
      cases e <;> simp [Keys.EcPublicMust, hp, hlk]
  rw [hmust, hpl]
  obtain ⟨u, rest, rfl, hu7, hu0, -, hbits, -⟩ := hc
  have hlen : f.length.val = rest.length + 1 := by simpa using hr.length
  have hsecond : f.second = (rest.map octet).headD 0#u8 := by simpa using hr.second
  rw [bits_fin hk hr]
  by_cases hr0 : rest = []
  · subst hr0
    simp only [true_or, ↓reduceIte]
    constructor
    · rintro ⟨h, -⟩
      simp at h
    · rintro ⟨hp, -⟩
      exfalso
      obtain ⟨-, x, xs, hx, -⟩ := hp
      have hu' := hu0 rfl
      rw [hbits] at hx
      simp [Keys.bitsToBytes] at hx
  · by_cases hu : u.toNat = 0
    · have hcond : ¬ (rest = [] ∨ u.toNat ≠ 0) := by simp [hr0, hu]
      simp only [hcond, ↓reduceIte, true_and, Result.ok.injEq]
      rw [hrv f.length]
      have hbits' : bits = rest.flatMap Asn1Spec.octetBits := by
        rw [hbits, hu, Nat.sub_zero, ← octetBits_length]; exact List.take_length
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hr0
      have hbb : Keys.bitsToBytes bits = x :: xs := by rw [hbits', bitsToBytes_octets]
      have hbl : bits.length % 8 = 0 := by rw [hbits', octetBits_length]; omega
      have hsec : f.second.val = x.toNat := by rw [hsecond]; rfl
      have hP : Keys.EcPointPrefixOk bits ↔ (x = 2 ∨ x = 3 ∨ x = 4) := by
        unfold Keys.EcPointPrefixOk
        rw [hbb]
        constructor
        · rintro ⟨-, a, r, h, hx⟩
          injection h with h1 h2
          subst h1
          exact hx
        · intro hx
          exact ⟨hbl, x, xs, rfl, hx⟩
      have hL : Keys.EcPointLengthOk curve bits ↔
          ((x = 4 ∧ xs.length = 2 * curve.fieldBytes) ∨
            ((x = 2 ∨ x = 3) ∧ xs.length = curve.fieldBytes)) := by
        unfold Keys.EcPointLengthOk
        rw [hbb]
        constructor
        · rintro ⟨a, r, h, hx⟩
          injection h with h1 h2
          subst h1
          subst h2
          exact hx
        · intro hx
          exact ⟨x, xs, rfl, hx⟩
      rw [hP, hL, hsec, hlen, hw]
      have e2 : x = 2 ↔ x.toNat = 2 := ⟨by rintro rfl; rfl, fun h => UInt8.toNat_inj.mp h⟩
      have e3 : x = 3 ↔ x.toNat = 3 := ⟨by rintro rfl; rfl, fun h => UInt8.toNat_inj.mp h⟩
      have e4 : x = 4 ↔ x.toNat = 4 := ⟨by rintro rfl; rfl, fun h => UInt8.toNat_inj.mp h⟩
      rw [e2, e3, e4]
      simp only [List.length_cons]
      omega
    · have hcond : rest = [] ∨ u.toNat ≠ 0 := Or.inr hu
      simp only [hcond, ↓reduceIte]
      constructor
      · rintro ⟨h, -⟩
        simp at h
      · rintro ⟨hp, -⟩
        exfalso
        obtain ⟨hl8, -⟩ := hp
        rw [hbits, List.length_take, octetBits_length] at hl8
        have hrl : rest.length ≥ 1 := by
          cases rest with
          | nil => exact absurd rfl hr0
          | cons _ _ => simp
        have := u.toNat_lt
        omega

/-- RFC 5480 Section 2.2 and RFC 5915 Section 3: the publicKey of an
ECPrivateKey is the ECPoint as a BIT STRING; its first octet is 2, 3 or 4
and its length is that of a point on the key's curve. For the DER BIT
STRING contents `bc` holding the bits `bits`, read as the parser reads
them, the translated checks (the BIT STRING check of `Frame::finish`, then
`point_length` on the curve's coordinate width and the point's first
octet, against the contents length, as `Get::finish_close` applies them)
accept exactly when `bits` break no MUST rule of `Keys.EcPublicMust` on
that curve. -/
theorem ec_point_rfc (bc : Asn1Spec.Bytes) (bits : List Bool) (curve : Keys.Curve) (w : Usize)
    (slot : Usize) (hl : bc.length ≤ Usize.max) (hw : w.val = curve.fieldBytes)
    (hb : Asn1Spec.BitStr .der .universal 3 (.prim ⟨.universal, 3⟩ bc) bits) :
    ∃ f, (do
        let f ← keys.Frame.new .Bits slot
        (bc.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      ((keys.Frame.finish f = ok (.Ok ()) ∧ keys.point_length w f.second = ok (.Ok f.length)) ↔
        ∀ e, ¬ Keys.EcPublicMust (some curve) bits e) := by
  obtain ⟨f, hf, hr⟩ := read .Bits slot (bc.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  cases hb with
  | prim hc => exact point_core (Or.inl rfl) hr hc curve w hw

theorem public_key_check_ec (w len : Usize) (x : U8) (hw : w.val ≤ 1000) :
    keys.public_key_check 2#u8 w len x = ok (.Ok ()) ↔ keys.point_length w x = ok (.Ok len) := by
  have h2 : keys.public_key_check 2#u8 w len x = (do
      let r ← keys.point_length w x
      match r with
      | .Ok wanted => if len != wanted then ok (.Err .Length) else ok (.Ok ())
      | .Err error => ok (.Err error)) := by
    unfold keys.public_key_check
    match_lit
  rw [h2]
  obtain ⟨r, hp, -⟩ := point_length_spec w x hw
  rw [hp]
  cases r with
  | Ok wanted =>
    by_cases hw : len = wanted
    · subst hw
      simp
    · have hw' : wanted ≠ len := Ne.symm hw
      simp [hw, hw']
      exact fun h => hw (UScalar.eq_of_val_eq h)
  | Err e => simp

/-- RFC 5958 Section 2 with RFC 5480 Section 2.2: the publicKey of a
OneAsymmetricKey whose algorithm is id-ecPublicKey is the ECPoint of the
key, on the curve its parameters name (`[1] PublicKey`, a BIT STRING with
an IMPLICIT tag). For the DER contents `bc` holding the bits `bits`, read
as the parser reads them, the translated checks (the BIT STRING check of
`Frame::finish`, then `public_key_check` for id-ecPublicKey on the curve's
coordinate width, as `Get::finish_close` applies it) accept exactly when
`bits` break no MUST rule of `Keys.EcPublicMust` on that curve. -/
theorem ec_public_key_rfc (bc : Asn1Spec.Bytes) (bits : List Bool) (curve : Keys.Curve) (w : Usize)
    (slot : Usize) (hl : bc.length ≤ Usize.max) (hw : w.val = curve.fieldBytes)
    (hb : Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits) :
    ∃ f, (do
        let f ← keys.Frame.new .ImplicitBits slot
        (bc.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      ((keys.Frame.finish f = ok (.Ok ()) ∧
          keys.public_key_check 2#u8 w f.length f.second = ok (.Ok ())) ↔
        ∀ e, ¬ Keys.EcPublicMust (some curve) bits e) := by
  obtain ⟨f, hf, hr⟩ := read .ImplicitBits slot (bc.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  have hfb : curve.fieldBytes ≤ 66 := by cases curve <;> decide
  rw [public_key_check_ec _ _ _ (by omega)]
  cases hb with
  | prim hc => exact point_core (Or.inr rfl) hr hc curve w hw

theorem public_key_check_ed25519 (w len : Usize) (x : U8) :
    keys.public_key_check 3#u8 w len x = ok (.Ok ()) ↔ len.val = 33 := by
  have h3 : keys.public_key_check 3#u8 w len x =
      (if len != 33#usize then ok (.Err .Length) else ok (.Ok ())) := by
    unfold keys.public_key_check
    match_lit
  rw [h3]
  by_cases h : len = 33#usize
  · subst h
    simp
  · have : len.val ≠ 33 := by
      intro he; apply h; apply UScalar.eq_of_val_eq; simpa using he
    simp [h, this]

/-- RFC 8410 Section 7: the publicKey of a OneAsymmetricKey whose algorithm
is id-Ed25519 is the 32-octet public key (`[1] PublicKey`, a BIT STRING
with an IMPLICIT tag). For the DER contents `bc` holding the bits `bits`,
read as the parser reads them, the translated checks (the BIT STRING check
of `Frame::finish`, then `public_key_check` for id-Ed25519, as
`Get::finish_close` applies it) accept exactly when `bits` break no MUST
rule of `Keys.CurvePublicMust .ed25519`. -/
theorem ed25519_public_key_rfc (bc : Asn1Spec.Bytes) (bits : List Bool) (w : Usize)
    (slot : Usize) (hl : bc.length ≤ Usize.max)
    (hb : Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits) :
    ∃ f, (do
        let f ← keys.Frame.new .ImplicitBits slot
        (bc.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      ((keys.Frame.finish f = ok (.Ok ()) ∧
          keys.public_key_check 3#u8 w f.length f.second = ok (.Ok ())) ↔
        ∀ e, ¬ Keys.CurvePublicMust .ed25519 bits e) := by
  obtain ⟨f, hf, hr⟩ := read .ImplicitBits slot (bc.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  rw [public_key_check_ed25519]
  have hmust : (∀ e, ¬ Keys.CurvePublicMust .ed25519 bits e) ↔ bits.length = 256 := by
    constructor
    · intro h
      have := h .publicKeyFormat
      simp only [Keys.CurvePublicMust, Keys.CurveAlg.publicKeyLength, ne_eq, not_not] at this
      omega
    · intro h e
      cases e <;> simp [Keys.CurvePublicMust, Keys.CurveAlg.publicKeyLength, h]
  rw [hmust]
  cases hb with
  | prim hc =>
  obtain ⟨u, rest, rfl, hu7, hu0, -, hbits, -⟩ := hc
  have hlen : f.length.val = rest.length + 1 := by simpa using hr.length
  rw [bits_fin (Or.inr rfl) hr, hlen, hbits, List.length_take, octetBits_length]
  have := u.toNat_lt
  by_cases hr0 : rest = []
  · subst hr0
    simp
  · have hrl : rest.length ≥ 1 := by
      cases rest with
      | nil => exact absurd rfl hr0
      | cons _ _ => simp
    by_cases hu : u.toNat = 0
    · simp only [hr0, hu, ne_eq, not_true_eq_false, or_self, ↓reduceIte, true_and]
      omega
    · simp only [hr0, hu, ne_eq, not_false_eq_true, or_true, ↓reduceIte, Result.ok.injEq,
        reduceCtorEq, false_and, false_iff]
      generalize rest.length = R at hrl ⊢
      generalize u.toNat = U at hu hu7 ⊢
      rw [Nat.min_def]
      split <;> omega

/-! ## RFC 8017 Appendix A.1.2: the RSA private key versions -/

/-- X.690 8.3: a minimal INTEGER encoding of 0 or 1 is the single octet
0 or 1. -/
theorem version_contents {c : List UInt8} (hc : Asn1Spec.IntegerContentOk c) :
    (Asn1Spec.twosComplement c = 0 ∨ Asn1Spec.twosComplement c = 1) ↔
      ∃ a, c = [a] ∧ a.toNat ≤ 1 := by
  obtain ⟨hne, hmin⟩ := hc
  match c, hne, hmin with
  | [a], _, _ =>
    have ha := a.toNat_lt
    simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton,
      List.cons.injEq, and_true, exists_eq_left']
    by_cases h : a.toNat ≥ 128
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  | a :: b :: rest, _, hmin =>
    have hm := hmin a b rest rfl
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hge := be_ge (a.toNat * 256 + b.toNat) rest
    have hlt := be_lt 0 (a :: b :: rest)
    have hbe : Asn1Spec.bigEndian (a :: b :: rest) = be (a.toNat * 256 + b.toNat) rest := by
      simp [Asn1Spec.bigEndian, be, List.foldl]
    have hbe0 : be 0 (a :: b :: rest) = be (a.toNat * 256 + b.toNat) rest := by
      simp [be, List.foldl]
    simp only [Asn1Spec.twosComplement, hbe, List.cons.injEq, reduceCtorEq, and_false,
      false_and, exists_false, iff_false]
    have hpow : (2 : Nat) ^ (8 * (a :: b :: rest).length) = 256 ^ (a :: b :: rest).length := by
      rw [pow_mul]; norm_num
    have hcast : ((2 : Int) ^ (8 * (a :: b :: rest).length)) =
        ((256 ^ (a :: b :: rest).length : Nat) : Int) := by
      rw [← hpow]; push_cast; rfl
    rw [hbe0] at hlt
    generalize 256 ^ (a :: b :: rest).length = P at hlt hcast
    generalize be (a.toNat * 256 + b.toNat) rest = V at hge hlt ⊢
    by_cases h : a.toNat ≥ 128
    · simp only [h, ↓reduceIte, hcast]
      omega
    · simp only [h, ↓reduceIte]
      omega

/-- RFC 8017 Appendix A.1.2: RSAPrivateKey `version` is 0 for two primes and
1 for more, otherPrimeInfos is present exactly when the version is 1, and is
not empty. The translated checks: `Frame::finish` on the version INTEGER
(contents `c`, read as the parser reads them); on the RSAPrivateKey frame
`p`, whose version `Get::finish_close` sets from the version's first octet
and whose ninth field records whether otherPrimeInfos is present; and on
the otherPrimeInfos frame `q`, which counts its elements. They accept
exactly when the key breaks no MUST rule of `Keys.RsaKeyMust`. -/
theorem rsa_versions_rfc (k : Keys.RsaPrivateKey) (c : Asn1Spec.Bytes) (p q : keys.Frame)
    (slot : Usize) (b9 : Bool) (hl : c.length ≤ Usize.max)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) c) k.version)
    (hp : p.kind = .RsaPrivateKey)
    (h8 : keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call p 8#usize = ok true)
    (h9 : keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call p 9#usize = ok b9)
    (hb9 : b9 = true ↔ k.otherPrimeInfos ≠ none)
    (hq : q.kind = .OtherPrimeInfos)
    (hqn : ∀ os, k.otherPrimeInfos = some os → q.next.val = os.length) :
    ∃ f, (do
        let f ← keys.Frame.new .Version slot
        (c.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      ((keys.Frame.finish f = ok (.Ok ()) ∧
          keys.Frame.finish { p with version := f.first } = ok (.Ok ()) ∧
          (k.otherPrimeInfos ≠ none → keys.Frame.finish q = ok (.Ok ()))) ↔
        ∀ e, ¬ Keys.RsaKeyMust k e) := by
  obtain ⟨f, hf, hr⟩ := read .Version slot (c.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  obtain ⟨cc, he, hok, htc⟩ := hv
  cases he
  have hlen : f.length.val = c.length := by simpa using hr.length
  have hfirst : f.first = (c.map octet).headD 0#u8 := hr.first
  have hmust : (∀ e, ¬ Keys.RsaKeyMust k e) ↔
      ((k.version = 0 ∨ k.version = 1) ∧
        ¬ ((k.version = 0 ∧ k.otherPrimeInfos ≠ none) ∨ (k.version = 1 ∧ k.otherPrimeInfos = none) ∨
          k.otherPrimeInfos = some [])) := by
    constructor
    · intro h
      have h1 := h .unsupportedVersion
      have h2 := h .rsaOtherPrimes
      simp only [Keys.RsaKeyMust] at h1 h2
      refine ⟨?_, h2⟩
      by_cases h0 : k.version = 0
      · exact Or.inl h0
      · exact Or.inr (by by_contra h1'; exact h1 ⟨h0, h1'⟩)
    · rintro ⟨h1, h2⟩ e
      cases e <;> simp only [Keys.RsaKeyMust, not_false_eq_true]
      · omega
      · exact h2
  rw [hmust]
  have hcall : ∀ n, keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call
      { p with version := f.first } n =
      keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call p n := fun _ => rfl
  have hfinq : keys.Frame.finish q =
      ok (if q.next = 0#usize then .Err .Shape else .Ok ()) := by
    simp only [keys.Frame.finish, hq]
    split <;> rfl
  have hfinp : keys.Frame.finish { p with version := f.first } =
      ok (if (f.first = 1#u8) = b9 then .Ok () else .Err .Version) := by
    have hcall' : ∀ (g : keys.Frame) (n : Usize), g.fields = p.fields →
        keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call g n =
        keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call p n := by
      intro g n hg
      simp only [keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call, hg]
    cases b9 <;> by_cases h1 : f.first = 1#u8 <;>
      simp [keys.Frame.finish, hp, hcall', h8, h9, h1]
  rw [hfinp, hfinq]
  have hver := version_contents hok
  rw [htc] at hver
  by_cases hgood : ∃ a, c = [a] ∧ a.toNat ≤ 1
  · obtain ⟨a, rfl, ha⟩ := hgood
    have hfv : f.first = octet a := by rw [hfirst]; rfl
    have hfinf : keys.Frame.finish f = ok (.Ok ()) := by
      have hk := hr.kind
      have h1 : ¬ (f.length != 1#usize) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]
        apply UScalar.eq_of_val_eq; simp [hlen]
      have h2 : ¬ f.first > 1#u8 := by
        rw [hfv]; show ¬ (1 < (octet a).val); rw [octet_val]; omega
      simp only [keys.Frame.finish, hk, h1, h2, Bool.false_eq_true, ↓reduceIte]
    have hva : k.version = a.toNat := by
      rw [← htc]; simp [Asn1Spec.twosComplement, Asn1Spec.bigEndian]; omega
    have hf1 : f.first = 1#u8 ↔ k.version = 1 := by
      rw [hfv, hva]
      constructor
      · intro h; have := congrArg UScalar.val h; rw [octet_val] at this; simp at this; omega
      · intro h; apply UScalar.eq_of_val_eq; rw [octet_val]; simp; omega
    rw [hfinf]
    simp only [true_and, Result.ok.injEq]
    have hb9' := hb9
    constructor
    · rintro ⟨hpv, hqv⟩
      refine ⟨hver.mpr ⟨a, rfl, ha⟩, ?_⟩
      have hpv' : (f.first = 1#u8) = b9 := by
        by_contra hn; simp [hn] at hpv
      rintro (⟨h0, hn⟩ | ⟨h1, hn⟩ | hn)
      · have : b9 = true := hb9.mpr hn
        rw [this] at hpv'
        have := hf1.mp (by simp [hpv'])
        simp_all
      · have hb : b9 = false := by
          cases hb : b9
          · rfl
          · exact absurd (hb9.mp hb) (by simp [hn])
        rw [hb] at hpv'
        exact (by rw [hpv'] at *; simp_all : False)
      · have := hqv (by simp [hn])
        have hqz := hqn [] hn
        simp at hqz
        have : q.next = 0#usize := UScalar.eq_of_val_eq (by simp [hqz])
        simp [this] at *
    · rintro ⟨hv01, hno⟩
      simp only [not_or, not_and] at hno
      obtain ⟨hn0, hn1, hne⟩ := hno
      refine ⟨?_, ?_⟩
      · have : (f.first = 1#u8) = b9 := by
          apply propext
          rw [hf1]
          constructor
          · intro h1
            have := hn1 h1
            exact hb9.mpr this
          · intro hb
            have hs := hb9.mp hb
            rcases hv01 with h0 | h1
            · exact absurd hs (hn0 h0)
            · exact h1
        simp [this]
      · intro hs
        obtain ⟨os, hos⟩ := Option.ne_none_iff_exists'.mp hs
        have hqv := hqn os hos
        have : os ≠ [] := fun h => hne (by rw [hos, h])
        have : q.next ≠ 0#usize := by
          intro h; have := congrArg UScalar.val h; simp at this
          rw [hqv] at this
          exact (by simp_all : False)
        simp [this]
  · have hbad : ¬ (k.version = 0 ∨ k.version = 1) := fun h => hgood (hver.mp h)
    have hfinf : keys.Frame.finish f ≠ ok (.Ok ()) := by
      have hk := hr.kind
      simp only [keys.Frame.finish, hk]
      by_cases h1 : f.length = 1#usize
      · have hc1 : c.length = 1 := by rw [← hlen, h1]; rfl
        obtain ⟨a, rfl⟩ : ∃ a, c = [a] := by
          match c, hc1 with
          | [a], _ => exact ⟨a, rfl⟩
        have hfv : f.first = octet a := by rw [hfirst]; rfl
        have h2 : f.first > 1#u8 := by
          rw [hfv]; show 1 < (octet a).val; rw [octet_val]
          by_contra hn; exact hgood ⟨a, rfl, by omega⟩
        simp [h1, h2]
      · simp [h1]
    constructor
    · rintro ⟨h, -⟩; exact absurd h hfinf
    · rintro ⟨h, -⟩; exact absurd h hbad

/-! ## RFC 5958 Section 2: the OneAsymmetricKey version -/

/-- A `versionMismatch` in `Keys.OakMust` is only the RFC 5958 Section 2
rule: version v1 with a publicKey. -/
theorem oak_version_mismatch (r : Asn1Spec.Rules) (k : Keys.RawOak) :
    Keys.OakMust r k .versionMismatch ↔ k.version = 0 ∧ k.publicKey ≠ none := by
  unfold Keys.OakMust
  have halg : ¬ Keys.AlgMust r k.privateKeyAlgorithm .versionMismatch := by
    simp [Keys.AlgMust]
  cases hc : Keys.classify k.privateKeyAlgorithm.algorithm <;>
    simp [halg, Keys.LayerMust, Keys.RsaKeyMust, Keys.EcKeyMust, Keys.EcPublicMust,
      Keys.CurveKeyMust, Keys.CurvePublicMust]

/-- RFC 5958 Section 2 and Appendix A: `Version ::= INTEGER { v1(0), v2(1) }`,
and a publicKey needs v2. The translated checks: `Frame::finish` on the
version INTEGER (contents `c`, read as the parser reads them), then on the
OneAsymmetricKey frame `p`, whose version `Get::finish_close` sets from the
version's first octet, whose third field (privateKey) is recorded, and
whose fifth field records whether publicKey is present. They accept exactly
the versions v1 and v2 that break no `versionMismatch` rule of
`Keys.OakMust`. -/
theorem oak_version_rfc (r : Asn1Spec.Rules) (k : Keys.RawOak) (c : Asn1Spec.Bytes)
    (p : keys.Frame) (slot : Usize) (b4 : Bool) (hl : c.length ≤ Usize.max)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) c) k.version)
    (hp : p.kind = .PrivateKeyInfo)
    (h2 : keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call p 2#usize = ok true)
    (h4 : keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call p 4#usize = ok b4)
    (hb4 : b4 = true ↔ k.publicKey ≠ none) :
    ∃ f, (do
        let f ← keys.Frame.new .Version slot
        (c.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      ((keys.Frame.finish f = ok (.Ok ()) ∧
          keys.Frame.finish { p with version := f.first } = ok (.Ok ())) ↔
        (k.version = 0 ∨ k.version = 1) ∧ ¬ Keys.OakMust r k .versionMismatch) := by
  obtain ⟨f, hf, hr⟩ := read .Version slot (c.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  obtain ⟨cc, he, hok, htc⟩ := hv
  cases he
  rw [oak_version_mismatch]
  have hlen : f.length.val = c.length := by simpa using hr.length
  have hfirst : f.first = (c.map octet).headD 0#u8 := hr.first
  have hcall' : ∀ (g : keys.Frame) (n : Usize), g.fields = p.fields →
      keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call g n =
      keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call p n := by
    intro g n hg
    simp only [keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call, hg]
  have hfinp : keys.Frame.finish { p with version := f.first } =
      ok (if f.first = 0#u8 ∧ b4 = true then .Err .Version else .Ok ()) := by
    cases b4 <;> by_cases h0 : f.first = 0#u8 <;>
      simp [keys.Frame.finish, hp, hcall', h2, h4, h0]
  rw [hfinp]
  have hver := version_contents hok
  rw [htc] at hver
  by_cases hgood : ∃ a, c = [a] ∧ a.toNat ≤ 1
  · obtain ⟨a, rfl, ha⟩ := hgood
    have hfv : f.first = octet a := by rw [hfirst]; rfl
    have hfinf : keys.Frame.finish f = ok (.Ok ()) := by
      have hk := hr.kind
      have h1 : ¬ (f.length != 1#usize) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]
        apply UScalar.eq_of_val_eq; simp [hlen]
      have h2 : ¬ f.first > 1#u8 := by
        rw [hfv]; show ¬ (1 < (octet a).val); rw [octet_val]; omega
      simp only [keys.Frame.finish, hk, h1, h2, Bool.false_eq_true, ↓reduceIte]
    have hva : k.version = a.toNat := by
      rw [← htc]; simp [Asn1Spec.twosComplement, Asn1Spec.bigEndian]; omega
    have hf0 : f.first = 0#u8 ↔ k.version = 0 := by
      rw [hfv, hva]
      constructor
      · intro h; have := congrArg UScalar.val h; rw [octet_val] at this; simp at this; omega
      · intro h; apply UScalar.eq_of_val_eq; rw [octet_val]; simp; omega
    rw [hfinf]
    simp only [true_and]
    have h01 : k.version = 0 ∨ k.version = 1 := hver.mpr ⟨a, rfl, ha⟩
    simp only [h01, true_and]
    rw [← hf0, ← hb4]
    by_cases h0 : f.first = 0#u8 <;> cases b4 <;> simp [h0]
  · have hbad : ¬ (k.version = 0 ∨ k.version = 1) := fun h => hgood (hver.mp h)
    have hfinf : keys.Frame.finish f ≠ ok (.Ok ()) := by
      have hk := hr.kind
      simp only [keys.Frame.finish, hk]
      by_cases h1 : f.length = 1#usize
      · have hc1 : c.length = 1 := by rw [← hlen, h1]; rfl
        obtain ⟨a, rfl⟩ : ∃ a, c = [a] := by
          match c, hc1 with
          | [a], _ => exact ⟨a, rfl⟩
        have hfv : f.first = octet a := by rw [hfirst]; rfl
        have h2 : f.first > 1#u8 := by
          rw [hfv]; show 1 < (octet a).val; rw [octet_val]
          by_contra hn; exact hgood ⟨a, rfl, by omega⟩
        simp [h1, h2]
      · simp [h1]
    constructor
    · rintro ⟨h, -⟩; exact absurd h hfinf
    · rintro ⟨h, -⟩; exact absurd h hbad

/-! ## RFC 5915 Section 3: the ECPrivateKey parameters and private key length -/

/-- RFC 5915 Section 3: an ECPrivateKey "MUST always include the parameters
field", and its privateKey "is an octet string of length ceiling
(log2(n)/8)" for the order n of its curve. The translated `Frame::finish`
on a stand-alone ECPrivateKey frame `p`: its third field records whether
parameters is present; its second field is the privateKey OCTET STRING of
the key, a short-form TLV two octets longer than the key; and the curve
width `Get::finish_close` sets from the parameters is that of the curve
they name, which is P-256 or P-384 (the parser refuses any other curve
before). It accepts exactly when the key breaks neither rule of
`Keys.EcKeyMust .standalone`. -/
theorem ec_private_key_rfc (k : Keys.EcPrivateKey) (p : keys.Frame) (b2 : Bool)
    (sp : fictionet_codec.parse.Span) (size : Usize)
    (hp : p.kind = .EcPrivateKey)
    (h2 : keys.Frame.finish.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call p 2#usize = ok b2)
    (hb2 : b2 = true ↔ k.parameters ≠ none)
    (h1 : p.fields.val[1]? = some sp) (hsz : fictionet_codec.parse.Span.len sp = ok size)
    (hs : size.val = k.privateKey.length + 2)
    (hcurve : k.parameters ≠ none → ∃ c, Keys.ecKeyCurve .standalone k = some c ∧
      c ≠ .p521 ∧ p.curve_len.val = c.fieldBytes) :
    keys.Frame.finish p = ok (.Ok ()) ↔
      ¬ Keys.EcKeyMust .standalone k .missingParameters ∧
        ¬ Keys.EcKeyMust .standalone k .privateKeyLength := by
  have hmiss : Keys.EcKeyMust .standalone k .missingParameters ↔ k.parameters = none := by
    simp [Keys.EcKeyMust]
  rw [hmiss]
  cases b2 with
  | false =>
    have hnone : k.parameters = none := by
      by_contra h; exact absurd (hb2.mpr h) (by simp)
    have : keys.Frame.finish p = ok (.Err .Shape) := by
      simp [keys.Frame.finish, hp, h2]
    simp [this, hnone]
  | true =>
    have hsome : k.parameters ≠ none := hb2.mp rfl
    obtain ⟨c, hc, hc521, hcl⟩ := hcurve hsome
    have hlen : Keys.EcKeyMust .standalone k .privateKeyLength ↔
        k.privateKey.length ≠ c.privateKeyLength := by
      simp only [Keys.EcKeyMust, hc]
      constructor
      · rintro ⟨c', hc', hne⟩; cases hc'; exact hne
      · intro hne; exact ⟨c, rfl, hne⟩
    rw [hlen]
    have hfb : c.fieldBytes = c.privateKeyLength ∧ (c.fieldBytes = 32 ∨ c.fieldBytes = 48) := by
      cases c
      · exact ⟨by decide +kernel, Or.inl rfl⟩
      · exact ⟨by decide +kernel, Or.inr rfl⟩
      · exact absurd rfl hc521
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice fictionet_codec.parse.Span)
        (Array.to_slice p.fields) 1#usize = ok (some sp) := by
      simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
        Array.to_slice] using h1
    have hsat : (core.num.Usize.saturating_add p.curve_len 2#usize).val = p.curve_len.val + 2 := by
      rw [Library.usize_sat_add_val]
      have := usize_max_ge'
      simp
      omega
    simp only [keys.Frame.finish, hp, h2, bind_ok, ↓reduceIte, lift, hget,
      core.option.Option.ok_or, Library.result_branch_ok, hsz, hsome, not_false_eq_true, true_and]
    obtain ⟨hfbl, hfb'⟩ := hfb
    split
    · rename_i hB
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        UScalar.eq_equiv, hsat, Bool.not_eq_true', decide_eq_false_iff_not] at hB
      simp only [Result.ok.injEq, reduceCtorEq, false_iff, not_not]
      simp at hB
      omega
    · rename_i hB
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        UScalar.eq_equiv, hsat, Bool.not_eq_true', decide_eq_false_iff_not] at hB
      simp only [true_iff]
      simp at hB
      omega

end KeysChecks
