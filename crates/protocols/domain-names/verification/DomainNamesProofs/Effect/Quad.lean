module

public import DomainNamesProofs.Effect.Uri
import all FictionetProtoDomainNames.Groups.Class_Insts_CoreCloneClone_clone
import all FictionetProtoDomainNames.Groups.all_in_loop_body
import all FictionetProtoDomainNames.Groups.digits
import all FictionetProtoDomainNames.Groups.dotted_quad_loop_body
import all FictionetProtoDomainNames.Groups.host_identity
import all FictionetProtoDomainNames.Groups.member
import all FictionetProtoDomainNames.Groups.quad_part
import all FictionetProtoDomainNames.Groups.sni_host_name

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamesProofs.Effect

set_option backward.isDefEq.respectTransparency false

/-! ## Octet classes, dotted quads, SNI host names, and host identity -/

def isFutureChar (b : U8) : Bool :=
  isRegNameChar b || b.val == 58

def classPred : fictionet_proto_domain_names.Class → (U8 → Bool)
  | .Hex => isHex
  | .Digit => isDigit
  | .Future => isFutureChar

def isDigits (s : List U8) : Bool :=
  !s.isEmpty && s.all isDigit

def quadPred : fictionet_proto_domain_names.Quad → (List U8 → Bool)
  | .Address => isDecimalLabel
  | .UriOctet => isDecOctet
  | .Form => isDigits

def isDottedQuad (quad : fictionet_proto_domain_names.Quad) (s : List U8) : Bool :=
  (splitByte 46#u8 s).length == 4 && (splitByte 46#u8 s).all (quadPred quad)

def isSniHostName (s : List U8) : Bool :=
  isHostName s && !isDottedQuad .Address s

def hostIdResult (s : List U8) : fictionet_proto_domain_names.HostIdentity :=
  if isDottedQuad .Form s then
    if isDottedQuad .Address s then .Address else .Neither
  else
    let stripped := stripRootDot s
    if isHostName stripped && !isDottedQuad .Form stripped then .Name else .Neither

theorem class_clone_effect (c : fictionet_proto_domain_names.Class) :
    fictionet_proto_domain_names.Class.Insts.CoreCloneClone.clone c = ok c := by rfl

theorem member_effect (b : U8) (c : fictionet_proto_domain_names.Class) :
    fictionet_proto_domain_names.member b c = ok (classPred c b) := by
  cases c with
  | Hex => simp only [fictionet_proto_domain_names.member, classPred, hex_effect]
  | Digit => simp only [fictionet_proto_domain_names.member, classPred, digit_effect]
  | Future =>
    simp only [fictionet_proto_domain_names.member, classPred, reg_name_character_effect, bind_ok,
      isFutureChar]
    have h : decide (b = 58#u8) = (b.val == 58) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq]
      scalar_tac
    rw [h]

theorem all_in_loop_body_effect (s : Slice U8) (c : fictionet_proto_domain_names.Class) (i : Usize) :
    fictionet_proto_domain_names.all_in_loop.body s c i =
      if h : i.val < s.val.length then
        if classPred c s.val[i.val] then do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.all_in_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, index_at s i h, bind_ok, member_effect]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem all_in_loop_effect (s : Slice U8) (c : fictionet_proto_domain_names.Class) (i : Usize)
    (hi : i.val ≤ s.val.length) :
    fictionet_proto_domain_names.all_in_loop s c i = ok ((s.val.drop i.val).all (classPred c)) := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.all_in_loop, loop, all_in_loop_body_effect]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons h]
      by_cases hv : classPred c s.val[i.val] = true
      · simp only [hv, ↓reduceIte, List.all_cons, Bool.true_and]
        obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
        simp only [hj, bind_ok]
        rw [← fictionet_proto_domain_names.all_in_loop,
          ih (s.val.length - j.val) (by omega) j (by omega) rfl, hjv]
      · have hf := Bool.eq_false_iff.mpr hv
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, List.all_cons, Bool.false_and]
    · have hz : i.val = s.val.length := by omega
      simp [hz]

theorem all_in_effect (s : Slice U8) (c : fictionet_proto_domain_names.Class) :
    fictionet_proto_domain_names.all_in s c = ok (s.val.all (classPred c)) := by
  simpa [fictionet_proto_domain_names.all_in] using all_in_loop_effect s c 0#usize (by simp)

theorem digits_effect (s : Slice U8) :
    fictionet_proto_domain_names.digits s = ok (isDigits s.val) := by
  unfold fictionet_proto_domain_names.digits isDigits
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    simp [he]
  · have he : s.val.isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      simpa [List.isEmpty_iff_length_eq_zero] using h0
    simp [h0, he, all_in_effect, classPred]

theorem quad_part_effect (s : Slice U8) (quad : fictionet_proto_domain_names.Quad) :
    fictionet_proto_domain_names.quad_part s quad = ok (quadPred quad s.val) := by
  cases quad with
  | Address => simp only [fictionet_proto_domain_names.quad_part, quadPred, decimal_label_effect]
  | UriOctet => simp only [fictionet_proto_domain_names.quad_part, quadPred, dec_octet_effect]
  | Form => simp only [fictionet_proto_domain_names.quad_part, quadPred, digits_effect]

theorem dotted_quad_loop_body_effect (s : Slice U8) (quad : fictionet_proto_domain_names.Quad)
    (start groups : Usize) (hstart : start.val ≤ s.val.length) :
    ∃ last, last.val = start.val + ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length ∧
      fictionet_proto_domain_names.dotted_quad_loop.body s quad start groups =
        if quadPred quad ((s.val.drop start.val).takeWhile (fun b => b.val != 46)) then
          if last = Slice.len s then ok (done (decide (groups = 3#usize)))
          else if groups = 3#usize then ok (done false)
          else do let n ← groups + 1#usize
                  let j ← last + 1#usize
                  ok (cont (j, n))
        else ok (done false) := by
  obtain ⟨b⟩ := boundary_effect s start 46#u8 hstart
  obtain ⟨part, hp, hpv⟩ := range_index s start b.last b.geStart b.leLen
  have hpart : part.val = (s.val.drop start.val).takeWhile (fun b => b.val != 46) := by
    rw [hpv, b.sliceEq]; rfl
  refine ⟨b.last, by simpa using b.lastVal, ?_⟩
  simp only [fictionet_proto_domain_names.dotted_quad_loop.body, b.call, bind_ok,
    Slice.index_SliceIndexRangeUsizeSliceInst, hp, quad_part_effect, hpart]

theorem dotted_quad_loop_effect (s : Slice U8) (quad : fictionet_proto_domain_names.Quad)
    (start groups : Usize) (hstart : start.val ≤ s.val.length) (hgroups : groups.val ≤ 3) :
    fictionet_proto_domain_names.dotted_quad_loop s quad start groups =
      ok (decide ((splitByte 46#u8 (s.val.drop start.val)).length + groups.val = 4) &&
        (splitByte 46#u8 (s.val.drop start.val)).all (quadPred quad)) := by
  generalize hk : s.val.length - start.val = k
  induction k using Nat.strong_induction_on generalizing start groups with
  | _ k ih =>
    obtain ⟨last, hlv, hb⟩ := dotted_quad_loop_body_effect s quad start groups hstart
    have hlen := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
      (l := s.val.drop start.val)).length_le
    have hr : start.val ≤ last.val ∧ last.val ≤ s.val.length := by
      simp only [List.length_drop] at hlen; omega
    rw [fictionet_proto_domain_names.dotted_quad_loop, loop]
    simp only []
    rw [hb, splitByte_step]
    simp only [show (46#u8).val = 46 from rfl]
    by_cases he : last = Slice.len s
    · have heq : last.val = s.val.length := by scalar_tac
      have hp : (s.val.drop start.val).takeWhile (fun b => b.val != 46) = s.val.drop start.val := by
        apply (List.takeWhile_prefix _).eq_of_length
        simp only [List.length_drop]; omega
      simp only [he, ↓reduceIte, hp]
      by_cases hd : quadPred quad (s.val.drop start.val) = true <;> simp [hd]
      scalar_tac
    · have hlast : last.val < s.val.length := by
        have hn : last.val ≠ s.val.length := fun heq => he (UScalar.eq_of_val_eq (by scalar_tac))
        omega
      have hn : ((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length <
          (s.val.drop start.val).length := by simp only [List.length_drop]; omega
      simp only [he, hn, ↓reduceIte, List.length_cons, List.all_cons]
      by_cases hd : quadPred quad ((s.val.drop start.val).takeWhile (fun b => b.val != 46)) = true
      · simp only [hd, ↓reduceIte, Bool.true_and]
        by_cases hg : groups = 3#usize
        · have hgval : groups.val = 3 := by scalar_tac
          have hnz := splitByte_nonempty 46#u8
            ((s.val.drop start.val).drop (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1))
          have hcount : ¬ (splitByte 46#u8
              ((s.val.drop start.val).drop (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1))).length + 1 + groups.val = 4 := by
            have hp : 0 < (splitByte 46#u8
                ((s.val.drop start.val).drop (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1))).length :=
              List.length_pos_iff.mpr hnz
            omega
          subst groups
          simp only [↓reduceIte, bind_ok, decide_eq_false hcount, Bool.false_and]
        · simp only [hg, ↓reduceIte]
          have hgval : groups.val < 3 := by
            have hh : groups.val ≠ 3 := fun hv => hg (UScalar.eq_of_val_eq (by scalar_tac))
            omega
          obtain ⟨n, hn, hnv⟩ := add_one groups (by scalar_tac)
          obtain ⟨j, hj, hjv⟩ := add_one last (by scalar_tac)
          simp only [hn, hj, bind_ok]
          rw [← fictionet_proto_domain_names.dotted_quad_loop,
            ih (s.val.length - j.val) (by omega) j n (by omega) (by omega) rfl]
          have hdrop : (s.val.drop start.val).drop
              (((s.val.drop start.val).takeWhile (fun b => b.val != 46)).length + 1) = s.val.drop j.val := by
            rw [List.drop_drop]; congr 1; omega
          rw [hdrop, hnv]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · have hf := Bool.eq_false_iff.mpr hd
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and, Bool.and_false]

theorem dotted_quad_effect (quad : fictionet_proto_domain_names.Quad) (s : Slice U8) :
    fictionet_proto_domain_names.dotted_quad s quad = ok (isDottedQuad quad s.val) := by
  rw [fictionet_proto_domain_names.dotted_quad,
    dotted_quad_loop_effect s quad 0#usize 0#usize (by simp) (by decide)]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.add_zero, isDottedQuad]
  have hc : decide ((splitByte 46#u8 s.val).length = 4) = ((splitByte 46#u8 s.val).length == 4) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
  rw [hc]

theorem sni_host_name_effect (s : Slice U8) :
    fictionet_proto_domain_names.sni_host_name s = ok (isSniHostName s.val) := by
  simp only [fictionet_proto_domain_names.sni_host_name, host_name_effect,
    dotted_quad_effect, bind_ok, isSniHostName]
  cases isHostName s.val <;> simp

theorem host_identity_effect (s : Slice U8) :
    fictionet_proto_domain_names.host_identity s = ok (hostIdResult s.val) := by
  obtain ⟨i, hi, hle, htake⟩ := root_dot_start_effect s
  obtain ⟨host, hh, hhv⟩ := to_index s i hle
  rw [htake] at hhv
  simp only [fictionet_proto_domain_names.host_identity, dotted_quad_effect, bind_ok, hi,
    Slice.index_SliceIndexRangeToUsizeSliceInst, hh, host_name_effect, hhv, hostIdResult]
  cases isDottedQuad .Form s.val <;> cases isDottedQuad .Address s.val <;>
    cases isHostName (stripRootDot s.val) <;> cases isDottedQuad .Form (stripRootDot s.val) <;> rfl

end DomainNamesProofs.Effect
