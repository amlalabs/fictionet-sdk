import SshProofs.Lemmas.Readers

/-! # Effect lemmas for the writers of `crates/protocols/ssh/src/ssh.rs`

`put`, `put_byte`, `put_uint32`, `put_string`, `put_field`, and
`Boolean.write`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshWriters

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders

/-- `out'` is `out` with the bytes `X` written at `a`, ending at `n`. -/
def Wrote (out : Slice U8) (a : Usize) (X : Bytes) (n : Usize) (out' : Slice U8) : Prop :=
  n.val = a.val + X.length ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
    octs out'.val = (octs out.val).take a.val ++ X ++ (octs out.val).drop n.val

theorem octs_len (s : Slice U8) : (octs s.val).length = s.length := by
  simp [octs_length, Slice.length]

/-- Two writes, one after the other, are one write of both. -/
theorem wrote_trans {out out1 out2 : Slice U8} {a n1 n2 : Usize} {X Y : Bytes}
    (h1 : Wrote out a X n1 out1) (h2 : Wrote out1 n1 Y n2 out2) : Wrote out a (X ++ Y) n2 out2 := by
  obtain ⟨e1, l1, s1, o1⟩ := h1
  obtain ⟨e2, l2, s2, o2⟩ := h2
  have hl := octs_len out
  refine ⟨by simp only [List.length_append]; omega, by omega, by omega, ?_⟩
  rw [o2, o1]
  have hlen : ((octs out.val).take a.val ++ X).length = n1.val := by
    simp only [List.length_append, List.length_take]; omega
  rw [List.take_left' hlen]
  rw [List.drop_append, hlen, List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.drop_drop, show n1.val + (n2.val - n1.val) = n2.val by omega]
  simp only [List.append_assoc]

/-- The bytes a write put at `a`. -/
theorem wrote_bytes {out out' : Slice U8} {a n : Usize} {X : Bytes} (h : Wrote out a X n out') :
    ((octs out'.val).drop a.val).take (n.val - a.val) = X := by
  obtain ⟨e, l, s, o⟩ := h
  have hl := octs_len out
  rw [o, List.append_assoc, List.drop_left' (by simp only [List.length_take]; omega)]
  exact List.take_left' (by omega)

/-! ## Octets -/

theorem octs_setSlice (l d : List U8) (a : Nat) (h : a + d.length ≤ l.length) :
    octs (l.setSlice! a d) = (octs l).take a ++ octs d ++ (octs l).drop (a + d.length) := by
  unfold List.setSlice!
  simp only [octs, List.map_append, List.map_take, List.map_drop]
  have ht : (List.map oct d).take d.length = List.map oct d := List.take_of_length_le (by simp)
  rw [Nat.min_eq_left (by omega), ht]

theorem put_spec (out : Slice U8) (a : Usize) (data : Slice U8) :
    ssh.put out a data ⦃ r out' => match r with
      | .Ok n => Wrote out a (octs data.val) n out'
      | .Err e => e = .Room ∧ out' = out ∧ out.length < a.val + data.length ⦄ := by
  unfold ssh.put
  by_cases h1 : a > Slice.len out
  · simp only [h1, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair, true_and]
    scalar_tac
  · simp only [h1, ↓reduceIte]
    step as ⟨d, hd⟩
    by_cases h2 : d < Slice.len data
    · simp only [h2, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair, true_and]
      scalar_tac
    · simp only [h2, ↓reduceIte]
      step*
      · scalar_tac
      · have hl := octs_len out
        have hdl : data.length ≤ out.length - a.val := by scalar_tac
        have he : «end».val = a.val + data.length := by scalar_tac
        have hdl' : data.val.length = data.length := rfl
        have hol : out.val.length = out.length := rfl
        simp only [Wrote]
        refine ⟨by rw [he, octs_length], by scalar_tac, by rw [s_post2]; simp, ?_⟩
        have hend : a.val + data.val.length ≤ out.val.length := by scalar_tac
        rw [s_post2, s1_post, Slice.setSlice!_val, octs_setSlice _ _ _ hend, he, hdl']

theorem to_slice_val {n : Usize} (v : Std.Array U8 n) : (Std.Array.to_slice v).val = v.val :=
  Std.Array.val_to_slice v

theorem put_byte_spec (out : Slice U8) (a : Usize) (x : U8) :
    ssh.put_byte out a x ⦃ r out' => match r with
      | .Ok n => Wrote out a [oct x] n out'
      | .Err e => e = .Room ∧ out' = out ∧ out.length < a.val + 1 ⦄ := by
  unfold ssh.put_byte
  simp only [lift, bind_ok]
  apply WP.spec_mono (put_spec out a _)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · simpa [to_slice_val, octs] using h
  · simp only [Slice.length, to_slice_val] at h
    simpa [Slice.length] using h

/-- The four octets `to_be_bytes` gives are `encU32` of the value. -/
theorem to_be_bytes_enc (v : U32) :
    octs (core.num.U32.to_be_bytes v).val = encU32 (UInt32.ofNat v.val) := by
  obtain ⟨l, hl⟩ : ∃ l, (core.num.U32.to_be_bytes v).val = l := ⟨_, rfl⟩
  have hlen : l.length = 4 := by rw [← hl]; simp
  match l, hlen with
  | [x0, x1, x2, x3], _ =>
    have harr : core.num.U32.to_be_bytes v = Std.Array.make 4#usize [x0, x1, x2, x3] (by simp) := by
      apply Std.Array.ext; rw [hl]; rfl
    have hval := congrArg UScalar.val (Pz.be32_from_to v)
    rw [harr, Pz.be32_val] at hval
    rw [hl, ← hval, encU32_bytes]
    rfl

theorem put_uint32_spec (out : Slice U8) (a : Usize) (v : U32) :
    ssh.put_uint32 out a v ⦃ r out' => match r with
      | .Ok n => Wrote out a (encU32 (UInt32.ofNat v.val)) n out'
      | .Err e => e = .Room ∧ out' = out ∧ out.length < a.val + 4 ⦄ := by
  unfold ssh.put_uint32
  simp only [lift, bind_ok]
  apply WP.spec_mono (put_spec out a _)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · simp only at h ⊢
    rw [to_slice_val, to_be_bytes_enc] at h
    exact h
  · simp only at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, ?_⟩
    have : (Std.Array.to_slice (core.num.U32.to_be_bytes v)).length = 4 := by
      simp [Slice.length, to_slice_val]
    omega

theorem boolean_write_spec (b : ssh.Boolean) (out : Slice U8) (a : Usize) :
    ssh.Boolean.write b out a ⦃ r out' => match r with
      | .Ok n => Wrote out a (encBool (oct b.value != 0)) n out'
      | .Err e => e = .Room ∧ out' = out ∧ out.length < a.val + 1 ⦄ := by
  unfold ssh.Boolean.write ssh.Boolean.is_true
  simp only [lift, bind_ok, core.convert.num.FromU8Bool.from]
  apply WP.spec_mono (put_byte_spec out a _)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · simp only at h ⊢
    have e1 : (oct (if (b.value != 0#u8) = true then 1#u8 else 0#u8) :: []) =
        encBool (oct b.value != 0) := by
      have : (oct b.value != 0) = (b.value != 0#u8) := by
        have := oct_beq b.value 0#u8
        simp only [bne, this]
        rfl
      rw [this]
      cases (b.value != 0#u8) <;> rfl
    rw [← e1]
    exact h
  · exact h

/-- What `put_string` writes: a string of its kind. -/
def StrWrote (out : Slice U8) (a : Usize) (k : ssh.Content) (d : Bytes) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => Wrote out a (encStr d) n out' ∧ d.length ≤ climit k ∧ contentRule k d = true
  | .Err _, _ => ¬ (d.length ≤ climit k ∧ contentRule k d = true ∧ a.val + 4 + d.length ≤ out.length)

theorem put_string_spec (out : Slice U8) (a : Usize) (data : Slice U8) (k : ssh.Content) :
    ssh.put_string out a data k ⦃ r out' => StrWrote out a k (octs data.val) r out' ⦄ := by
  unfold ssh.put_string
  obtain ⟨l, hl, hlv⟩ := content_limit_eq k
  rw [hl, bind_ok]
  have hdl : data.val.length = data.length := rfl
  by_cases h1 : Slice.len data > l
  · simp only [h1, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair, StrWrote]
    rintro ⟨hx, -, -⟩
    simp only [octs_length] at hx
    scalar_tac
  · simp only [h1, ↓reduceIte]
    apply WP.spec_bind (content_check_spec k data)
    intro rc hrc
    by_cases hc : contentRule k (octs data.val) = true
    · rw [ite_pos' hc] at hrc
      subst hrc
      tryok
      have hcl : data.length < 2 ^ 32 := by
        have : l.val ≤ 32768 := by rw [hlv]; cases k <;> simp [climit]
        scalar_tac
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = data.length := by rw [hi3]; scalar_tac
      apply WP.spec_bind (put_uint32_spec out a i3)
      rintro ⟨r1, out1⟩ h1
      simp only [WP.uncurry'_pair] at h1
      simp only [uncurry_apply_pair]
      rcases r1 with n1 | e1
      · tryok
        apply WP.spec_mono (put_spec out1 n1 data)
        rintro ⟨r2, out2⟩ h2
        simp only [WP.uncurry'_pair] at h2 ⊢
        rcases r2 with n2 | e2
        · simp only [StrWrote]
          have hw := wrote_trans h1 h2
          have he : encU32 (UInt32.ofNat i3.val) ++ octs data.val = encStr (octs data.val) := by
            rw [encU32_ofNat _ (by omega), hi3v, encStr, octs_length]
          rw [he] at hw
          refine ⟨hw, by rw [octs_length]; scalar_tac, hc⟩
        · simp only [StrWrote]
          rintro ⟨-, -, hroom⟩
          obtain ⟨-, -, hlt⟩ := h2
          obtain ⟨hn1, -, hl1, -⟩ := h1
          rw [octs_length] at hroom
          simp only [encU32_length] at hn1
          omega
      · tryerr
        simp only [WP.uncurry'_pair, StrWrote]
        rintro ⟨-, -, hroom⟩
        obtain ⟨-, -, hlt⟩ := h1
        omega
    · rw [ite_neg' hc] at hrc
      subst hrc
      tryerr
      simp only [WP.uncurry'_pair, StrWrote]
      rintro ⟨-, hc', -⟩
      exact hc hc'

/-- Postcondition of a successful `ssh.put_field` write. -/
structure FieldWroteOk (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8)
    (a : Usize) (k : ssh.Content) (n : Usize) (out' : Slice U8) : Prop where
  span_ordered : sp.start.val ≤ sp.end.val
  span_in_bounds : sp.end.val ≤ input.length
  wrote : Wrote out a (encStr (spb input.val sp)) n out'
  len_le : (spb input.val sp).length ≤ climit k
  rule_ok : contentRule k (spb input.val sp) = true

/-- Preconditions sufficient for `ssh.put_field` to succeed. -/
structure FieldWriteReq (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8)
    (a : Usize) (k : ssh.Content) : Prop where
  span_ordered : sp.start.val ≤ sp.end.val
  span_in_bounds : sp.end.val ≤ input.length
  len_le : (spb input.val sp).length ≤ climit k
  rule_ok : contentRule k (spb input.val sp) = true
  has_room : a.val + 4 + (spb input.val sp).length ≤ out.length

/-- What `put_field` writes: the string of its kind a span of `input`
covers. -/
def FieldWrote (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8) (a : Usize)
    (k : ssh.Content) : core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => FieldWroteOk input sp out a k n out'
  | .Err _, _ => ¬ FieldWriteReq input sp out a k

theorem put_field_spec (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8)
    (a : Usize) (k : ssh.Content) :
    ssh.put_field input sp out a k ⦃ r out' => FieldWrote input sp out a k r out' ⦄ := by
  unfold ssh.put_field
  apply WP.spec_bind (part_spec input sp)
  intro r h
  rcases r with d | e <;> simp only at h
  · obtain ⟨h1, h2, hd⟩ := h
    tryok
    have hspb : octs d.val = spb input.val sp := by rw [hd]; rfl
    apply WP.spec_mono (put_string_spec out a d k)
    rintro ⟨r2, out2⟩ h2'
    simp only [WP.uncurry'_pair] at h2' ⊢
    rw [hspb] at h2'
    rcases r2 with n | e2
    · obtain ⟨hw, hl, hc⟩ := h2'
      exact {
        span_ordered := h1
        span_in_bounds := h2
        wrote := hw
        len_le := hl
        rule_ok := hc
      }
    · intro req
      exact h2' ⟨req.len_le, req.rule_ok, req.has_room⟩
  · obtain ⟨-, hbad⟩ := h
    tryerr
    simp only [WP.uncurry'_pair, FieldWrote]
    intro req
    exact hbad ⟨req.span_ordered, req.span_in_bounds⟩

end SshWriters
