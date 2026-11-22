import Library
import FictionetProtoKeys
import KeysProtoSpec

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

end KeysChecks
