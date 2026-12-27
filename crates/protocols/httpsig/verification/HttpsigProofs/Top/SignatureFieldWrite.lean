module

public import HttpsigProofs.Top.FieldRfc
public import HttpsigProofs.Lemmas.SignatureBuffer
public import SignatureBase
public import FictionetProtoHttpsig.Groups.signature_valid_key_loop
public import FictionetProtoHttpsig.Groups.signature_write_signature
import all FictionetProtoHttpsig.Groups.signature_valid_key_loop
import all FictionetProtoHttpsig.Groups.signature_write_signature

@[expose] public section

/-! # The public Signature field writer against RFC 9421 §4.2

`signature::write_signature` writes a Signature field value with one
member, the RFC's `SignatureBase.renderSignature [(label, signature)]`, and
refuses a label that is not a Structured Fields key (`SignatureBase.sfKey`). -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

theorem reducesTo_ok {α : Type} [BEq α] [LawfulBEq α] {r : Result α} {expected : α}
    (h : r.reducesTo expected = true) : r = .ok expected := by
  unfold Result.reducesTo at h
  split at h
  · rename_i x matched
    have same : x = expected := by simpa using h
    subst same
    exact Result.match.isOk.mp matched
  · simp at h

/-- The classifier `valid_key` applies to every octet after the first. -/
def keyCharClass (b : U8) : Result Bool :=
  if 97#u8 <= b
  then
    if b <= 122#u8
    then ok true
    else
      if 48#u8 <= b
      then
        if b <= 57#u8
        then ok true
        else
          match b with
          | 95#uscalar => ok true
          | 45#uscalar => ok true
          | 46#uscalar => ok true
          | 42#uscalar => ok true
          | _ => ok false
      else
        match b with
        | 95#uscalar => ok true
        | 45#uscalar => ok true
        | 46#uscalar => ok true
        | 42#uscalar => ok true
        | _ => ok false
  else
    if 48#u8 <= b
    then
      if b <= 57#u8
      then ok true
      else
        match b with
        | 95#uscalar => ok true
        | 45#uscalar => ok true
        | 46#uscalar => ok true
        | 42#uscalar => ok true
        | _ => ok false
    else
      match b with
      | 95#uscalar => ok true
      | 45#uscalar => ok true
      | 46#uscalar => ok true
      | 42#uscalar => ok true
      | _ => ok false

/-- The classifier `valid_key` applies to the first octet. -/
def keyStartClass (first : U8) : Result Bool :=
  if 97#u8 <= first
  then
    if first <= 122#u8
    then ok true
    else match first with
         | 42#uscalar => ok true
         | _ => ok false
  else match first with
       | 42#uscalar => ok true
       | _ => ok false

private theorem classes (b : U8) :
    keyCharClass b = ok (StructuredFields.keyChar (charOf b)) ∧
      keyStartClass b = ok (StructuredFields.keyStart (charOf b)) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      (keyCharClass (octet i)).reducesTo (StructuredFields.keyChar (charOf (octet i))) = true ∧
        (keyStartClass (octet i)).reducesTo (StructuredFields.keyStart (charOf (octet i))) = true := by
    decide +kernel
  let i : Fin 256 := ⟨b.val, by scalar_tac⟩
  have eq : octet i = b := by
    apply UScalar.eq_imp
    simp [octet, i]
  obtain ⟨chars, starts⟩ := checked i
  rw [eq] at chars starts
  exact ⟨reducesTo_ok chars, reducesTo_ok starts⟩

private theorem key_loop (key : Slice U8) (n : Nat) :
    ∀ index : Usize, key.val.length - index.val = n → index.val ≤ key.val.length →
      signature.valid_key_loop key index =
        ok (((key.val.drop index.val).map charOf).all StructuredFields.keyChar) := by
  induction n with
  | zero =>
    intro index remaining bound
    have stop : ¬ index < Slice.len key := by scalar_tac
    have dropped : key.val.drop index.val = [] := by simp; omega
    rw [signature.valid_key_loop]
    simp [stop, dropped]
  | succ n ih =>
    intro index remaining bound
    have inside : index.val < key.val.length := by omega
    have more : index < Slice.len key := by scalar_tac
    obtain ⟨b, read, bEq⟩ := returns (Slice.index_usize_spec key index inside)
    have split : key.val.drop index.val = b :: key.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, bEq]
    obtain ⟨next, increment, nextEq⟩ := returns
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = index.val + 1 := nextEq
    rw [signature.valid_key_loop]
    simp only [more, ↓reduceIte, read, bind_ok]
    change (keyCharClass b >>= _) = _
    rw [(classes b).1]
    simp only [bind_tc_ok]
    rw [split, List.map_cons, List.all_cons]
    by_cases good : StructuredFields.keyChar (charOf b) = true
    · simp only [good, ↓reduceIte, Bool.true_and, increment, bind_ok]
      rw [ih next (by omega) (by omega), nextVal]
    · simp only [good, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

theorem valid_key_eq (key : Slice U8) (nonempty : key.val ≠ []) :
    signature.valid_key key = ok (StructuredFields.serializeKey (key.val.map charOf)).isSome := by
  obtain ⟨first, rest, shape⟩ := List.exists_cons_of_ne_nil nonempty
  have inside : (0#usize : Usize).val < key.val.length := by rw [shape]; simp
  obtain ⟨b, read, bEq⟩ := returns (Slice.index_usize_spec key 0#usize inside)
  have bFirst : b = first := by rw [bEq]; simp [shape]
  subst bFirst
  unfold signature.valid_key
  simp only [read, bind_ok]
  change (keyStartClass b >>= _) = _
  rw [(classes b).2]
  simp only [bind_tc_ok]
  rw [shape]
  simp only [List.map_cons, StructuredFields.serializeKey]
  by_cases good : StructuredFields.keyStart (charOf b) = true
  · have loop := key_loop key (key.val.length - 1) 1#usize (by simp) (by rw [shape]; simp)
    rw [shape] at loop
    simp only [good, ↓reduceIte, loop, Bool.true_and]
    cases h : ((rest.map charOf).all StructuredFields.keyChar) <;> simp [h]
  · simp only [good, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    simp

private theorem signature_try_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := signature.Error) (.Ok x) = .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := signature.Error) x)
  exact run

private theorem bytes_try_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) = .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

/-- The public Signature field writer (RFC 9421 §4.2) emits the one-member
    Signature field value `SignatureBase.renderSignature [(label, bytes)]`,
    the label read as ASCII, and leaves the rest of the output as it was;
    it refuses with `Invalid`, writing nothing, a label that is not a
    Structured Fields key. -/
theorem write_signature_rfc (label bytes out : Slice U8) :
    (SignatureBase.sfKey (String.ofList (label.val.map fun b => Char.ofNat b.val)) = false →
      signature.write_signature label bytes out = .ok (.Err .Invalid, out)) ∧
    (SignatureBase.sfKey (String.ofList (label.val.map fun b => Char.ofNat b.val)) = true →
      (SignatureBase.renderSignature [(String.ofList (label.val.map fun b => Char.ofNat b.val),
        bytes.val.map fun b => UInt8.ofNat b.val)]).toList.length ≤ out.val.length →
      ∃ written encoded, signature.write_signature label bytes out = .ok (.Ok written, encoded) ∧
        encoded.val.length = out.val.length ∧
        (encoded.val.take written.val).map (fun b => Char.ofNat b.val) =
          (SignatureBase.renderSignature [(String.ofList (label.val.map fun b => Char.ofNat b.val),
            bytes.val.map fun b => UInt8.ofNat b.val)]).toList ∧
        encoded.val.drop written.val = out.val.drop written.val) := by
  have chars : (label.val.map fun b => Char.ofNat b.val) = label.val.map charOf := rfl
  have rendered : (SignatureBase.renderSignature [(String.ofList (label.val.map charOf),
      bytes.val.map fun b => UInt8.ofNat b.val)]).toList =
      label.val.map charOf ++ '=' :: ':' ::
        StructuredFields.encode64 (bytes.val.map fun b => UInt8.ofNat b.val) ++ [':'] := by
    simp [SignatureBase.renderSignature, SignatureBase.joinWith, SignatureBase.byteSequence,
      String.toList_ofList, String.toList_append]
  rw [chars, rendered]
  simp only [SignatureBase.sfKey, String.toList_ofList]
  refine ⟨fun refused => ?_, fun accepted room => ?_⟩
  · by_cases empty : label.val = []
    · simp [signature.write_signature, core.slice.Slice.is_empty, empty]
    · have notEmpty : ¬ (Slice.length label = 0) := by simpa using empty
      simp [signature.write_signature, core.slice.Slice.is_empty, notEmpty, valid_key_eq label empty,
        refused]
  · have empty : label.val ≠ [] := by
      intro e
      simp [e, StructuredFields.serializeKey] at accepted
    have notEmpty : ¬ (Slice.length label = 0) := by simpa using empty
    simp only [List.length_append, List.length_cons, List.length_map] at room
    obtain ⟨o1, pos, append1, posVal, layout1⟩ := signature_append_refines out label 0#usize (by simp; omega)
    have equalsBytes : (Array.to_slice (Array.make 1#usize [61#u8] (by simp))).val = [61#u8] := by decide
    obtain ⟨o2, pos1, append2, pos1Val, layout2⟩ :=
      signature_append_refines o1 (Array.to_slice (Array.make 1#usize [61#u8] (by simp))) pos (by rw [layout1.1, equalsBytes, posVal]; simp; omega)
    rw [equalsBytes] at pos1Val layout2
    obtain ⟨⟨suffix, restore⟩, opened, suffixBytes, _, restored⟩ := returns
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨pos1⟩ o2
        (by simp; rw [layout2.1, layout1.1, pos1Val, posVal]; simp; omega))
    change suffix.val = o2.val.drop pos1.val at suffixBytes
    obtain ⟨written, encoded, octets, encodedRun, size, layout, named⟩ :=
      write_raw_byte_sequence_refines bytes suffix (by
        rw [suffixBytes, List.length_drop, layout2.1, layout1.1, pos1Val, posVal]
        simp
        omega)
    have octetsLength : octets.length =
        (StructuredFields.encode64 (bytes.val.map fun b => UInt8.ofNat b.val)).length + 2 := by
      have := congrArg List.length named
      simpa using this
    have max := Slice.length_ineq out
    obtain ⟨stop, advance, stopVal⟩ :=
      returns (Usize.add_spec (x := pos1) (y := written) (by
        rw [pos1Val, posVal, size, octetsLength]
        simp
        omega))
    have tail := signature_suffix_output o2 suffix encoded pos1 restore octets suffixBytes restored
      (by rw [layout2.1, layout1.1, octetsLength, pos1Val, posVal]; simp; omega) layout
    have first := outputAt_append layout1 (by rw [← posVal]; exact layout2)
    have whole := outputAt_append first (by
      rw [List.length_append, ← Nat.add_assoc, ← posVal, ← pos1Val]
      exact tail)
    have zero : (0#usize : Usize).val = 0 := rfl
    rw [zero] at whole
    have flat := outputAt_zero out (restore encoded) _ whole
    have stopEq : stop.val = (label.val ++ [61#u8] ++ octets).length := by
      rw [stopVal, pos1Val, posVal, size]
      simp
      omega
    refine ⟨stop, restore encoded, ?_, whole.1, ?_, ?_⟩
    · simp [signature.write_signature, core.slice.Slice.is_empty, notEmpty, valid_key_eq label empty,
        accepted, append1, signature_try_ok, lift, append2, opened, encodedRun, bytes_try_ok, advance]
    · rw [flat, stopEq, List.take_left]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [show (fun b : U8 => Char.ofNat b.val) = charOf from rfl, named]
      simp
    · rw [flat, stopEq, List.drop_left]

end HttpsigInterface
