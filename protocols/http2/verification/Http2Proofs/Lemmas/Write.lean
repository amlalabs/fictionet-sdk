import Http2Proofs.Lemmas.Read
import Library
import CodecMeaning.Emit

/-! # The frame writer, step by step

What the translated `Frame::emitter` does on each frame: the Pad Length
octet and padding (`emit_padding`), the fixed fields (`emit_payload`), the
header (`finish_emitter`), and what the `PutFrame` it builds writes. Nothing
here is about RFC 9113 yet: this is the writer's own behaviour, read off its
translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-! ## Spans of the storage -/

/-- Whether a span lies inside the octets `b`. -/
def Inside (s : fictionet_codec.parse.Span) (b : List U8) : Prop :=
  s.start.val ≤ s.end.val ∧ s.end.val ≤ b.length

instance (s : fictionet_codec.parse.Span) (b : List U8) : Decidable (Inside s b) := by
  unfold Inside; infer_instance

/-- The octets of `b` a span names. -/
def bytesOf (s : fictionet_codec.parse.Span) (b : List U8) : List U8 :=
  (b.drop s.start.val).take (s.end.val - s.start.val)

theorem span_of_eq (s : fictionet_codec.parse.Span) (st : Slice U8) :
    ∃ o, fictionet_codec.parse.Span.of s st = ok o ∧
      match o with
      | some v => Inside s st.val ∧ v.val = bytesOf s st.val
      | none => ¬ Inside s st.val := by
  unfold fictionet_codec.parse.Span.of
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases h : s.start ≤ s.end ∧ s.end ≤ Slice.length st
  · simp only [h, and_self, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := h
      constructor <;> scalar_tac
    · simp [List.slice, bytesOf]
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rintro ⟨h1, h2⟩
    apply h
    constructor <;> scalar_tac

theorem bytesOf_length (s : fictionet_codec.parse.Span) (b : List U8) (h : Inside s b) :
    (bytesOf s b).length = s.end.val - s.start.val := by
  unfold bytesOf
  obtain ⟨h1, h2⟩ := h
  simp
  omega

/-! ## The padding check -/

theorem iter_next_some (sl : Slice U8) (i : Nat) (hi : i < sl.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨sl, i⟩ = ok (some (sl.val[i]'hi), ⟨sl, i + 1⟩) := by
  have : i < sl.len.val := by simpa [Slice.len] using hi
  simp only [core.slice.iter.IteratorSliceIter.next, this, ↓reduceDIte]
  rfl

theorem padding_loop (sl : Slice U8) : ∀ (n i : Nat) (acc : Bool), sl.val.length - i = n →
    http2.Frame.emit_padding_loop ⟨sl, i⟩ acc =
      ok (acc || (sl.val.drop i).any (fun b => b != 0#u8)) := by
  intro n
  induction n with
  | zero =>
    intro i acc hn
    rw [http2.Frame.emit_padding_loop]
    have : ¬ i < sl.len.val := by simp [Slice.len]; omega
    simp only [core.slice.iter.IteratorSliceIter.next, this, ↓reduceDIte, bind_ok]
    have hd : sl.val.drop i = [] := by simp; omega
    simp [hd]
  | succ n ih =>
    intro i acc hn
    rw [http2.Frame.emit_padding_loop]
    have hi : i < sl.val.length := by omega
    rw [iter_next_some sl i hi, bind_ok]
    show http2.Frame.emit_padding_loop ⟨sl, i + 1⟩ (acc || sl.val[i] != 0#u8) = _
    rw [ih (i + 1) _ (by omega)]
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.any_cons, Bool.or_assoc]

/-! ## The fixed fields -/

theorem get_mut_range_spec (s : Slice U8) (r : core.ops.range.Range Usize)
    (h : r.start ≤ r.end ∧ r.end.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s r ⦃ o back =>
      ∃ out : Slice U8, o = some out ∧ out.val.length = r.end.val - r.start.val ∧
        ∀ t : Slice U8, t.val.length = r.end.val - r.start.val →
          (back (some t)).val = s.val.setSlice! r.start.val t.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut, h,
    and_self, ↓reduceIte, WP.spec_ok]
  refine ⟨_, rfl, ?_, fun t ht => ?_⟩
  · simp [List.slice]; scalar_tac
  · simp only
    rw [dite_eq_left_of_eq_true (by simp; scalar_tac)]
    simp

theorem take_setSlice (l d : List U8) (a : Nat) (h : a + d.length ≤ l.length) :
    (l.setSlice! a d).take (a + d.length) = l.take a ++ d := by
  unfold List.setSlice!
  have hm : min d.length (l.length - a) = d.length := by omega
  simp only [hm, List.take_of_length_le (Nat.le_refl d.length)]
  have ha : (l.take a).length = a := by simp; omega
  rw [List.append_assoc, List.take_append, ha, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.take_append, List.take_of_length_le (le_refl _), Nat.sub_self,
    List.take_zero, List.append_nil]

theorem put_fields_spec (fields : Std.Array U8 8#usize) (len : Usize) (bytes : Slice U8)
    (h : len.val + bytes.val.length ≤ 8) :
    http2.put_fields fields len bytes ⦃ r fields' N =>
      r = .Ok () ∧ N.val = len.val + bytes.val.length ∧
      fields'.val.take N.val = fields.val.take len.val ++ bytes.val ⦄ := by
  unfold http2.put_fields
  step as ⟨o, ho⟩
  rcases o with _ | z
  · simp only at ho; scalar_tac
  · obtain ⟨-, hz, -⟩ := ho
    have hzl : z.val = len.val + bytes.val.length := by rw [hz]; simp [Slice.len]
    simp only [ok_or_some]
    step*
    step with get_mut_range_spec as ⟨o1, back, out, ho1, hol, hback⟩
    subst ho1
    have hvz : val.val = z.val := by simp_all
    step*
    · scalar_tac
    · have hbl : bytes.val.length = val.val - len.val := by omega
      refine ⟨by omega, ?_⟩
      rw [output1_post, to_slice_mut_back_post, Array.from_slice_val _ _ (by
        rw [hback bytes hbl, List.length_setSlice!, s_post]; simp), hback bytes hbl, s_post, hvz, hzl]
      exact take_setSlice _ _ _ (by simp; omega)

/-! ## The Pad Length octet and the padding -/

/-- The padding span of a payload that can be padded (DATA, HEADERS,
PUSH_PROMISE), `none` for the others. -/
def padSpanOf : http2.Payload → Option (Option fictionet_codec.parse.Span)
  | .Data _ p => some p
  | .Headers _ _ p => some p
  | .PushPromise _ _ p => some p
  | _ => none

/-- What `emit_padding` accepts, from the storage `st`: the fixed fields so
far (the Pad Length octet) and the padding, or `none` for a refusal. -/
def padN (f : http2.Frame) (st : List U8) : Option (List U8 × List U8) :=
  match padSpanOf f.payload with
  | none => some ([], [])
  | some p =>
    if p.isSome = bitN f.flags.val 3 then
      match p with
      | none => some ([], [])
      | some sp =>
        if Inside sp st then
          if 255 < (bytesOf sp st).length then none
          else if (bytesOf sp st).any (fun b => b != 0#u8) then none
          else some ([u8 (bytesOf sp st).length], bytesOf sp st)
        else none
    else none

theorem empty_index_eq :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      (Std.Array.empty U8) () = ok (Array.to_slice (Std.Array.empty U8)) := rfl

theorem empty_arr_val : (Std.Array.empty U8).val = [] := by
  simp [Std.Array.empty]

theorem empty_val : (Array.to_slice (Std.Array.empty U8)).val = [] := by
  simp [Array.val_to_slice, Std.Array.empty]

theorem u8_max_usize : core.convert.num.FromUsizeU8.from core.num.U8.MAX = 255#usize := by
  rw [from_u8_uz]
  apply UScalar.eq_of_val_eq
  rw [uz_val_lt _ (by simp [core.num.U8.MAX, U8.rMax])]
  simp [core.num.U8.MAX, U8.rMax]

theorem emit_padding_spec (f : http2.Frame) (st : Slice U8) (fields : Std.Array U8 8#usize) :
    http2.Frame.emit_padding f st fields 0#usize ⦃ r fields' len =>
      match padN f st.val, r with
      | some (fb, pad), .Ok v => v.val = pad ∧ len.val = fb.length ∧ fields'.val.take len.val = fb
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  obtain ⟨stream, flags, payload⟩ := f
  unfold http2.Frame.emit_padding
  cases payload <;> simp only [padN, padSpanOf]
  all_goals simp only [empty_index_eq, bind_ok, bind_tc_ok]
  all_goals try (simp only [WP.spec_ok, WP.uncurry'_pair]; refine ⟨empty_val, ?_, ?_⟩ <;> simp; done)
  all_goals step as ⟨i, hi⟩
  all_goals rename_i pad _
  all_goals have hi' : i = flags &&& 8#u8 := UScalar.eq_of_val_eq hi
  all_goals subst hi'
  all_goals simp only [bne8]
  all_goals by_cases hb : bitN flags.val 3 = true
  all_goals rcases pad with _ | sp
  all_goals try (simp_all [WP.spec_ok, WP.uncurry'_pair, empty_val, empty_arr_val]; done)
  all_goals simp only [hb, Option.isSome_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  all_goals obtain ⟨o, ho, hm⟩ := span_of_eq sp st
  all_goals simp only [ho, bind_ok]
  all_goals rcases o with _ | v
  all_goals try (simp only at hm; simp [hm, ok_or_none, branch_err, residual_err, bind_ok, WP.spec_ok,
    WP.uncurry'_pair]; done)
  all_goals obtain ⟨hin, hv⟩ := hm
  all_goals simp only [ok_or_some, branch_ok, bind_ok, hin, ↓reduceIte, lift, u8_max_usize]
  all_goals have hvl : v.val.length = (bytesOf sp st.val).length := by rw [hv]
  all_goals by_cases hl : 255 < (bytesOf sp st.val).length
  all_goals try (have hgt : v.len > 255#usize := by scalar_tac
                 simp [hgt, hl, WP.spec_ok, WP.uncurry'_pair]; done)
  all_goals have hng : ¬ (v.len > 255#usize) := by scalar_tac
  all_goals have hpl := padding_loop v (v.val.length - 0) 0 false rfl
  all_goals simp only [hng, hl, ↓reduceIte, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok, hpl, Bool.false_or, List.drop_zero, hv]
  all_goals by_cases hz : (bytesOf sp st.val).any (fun b => b != 0#u8) = true
  all_goals try (simp [hz, WP.spec_ok, WP.uncurry'_pair]; done)
  all_goals have hcast : UScalar.cast .U8 v.len = u8 (bytesOf sp st.val).length := (by apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, u8_val]; simp [Slice.len, hvl])
  all_goals simp only [hz, Bool.false_eq_true, ↓reduceIte, hcast]
  all_goals step with put_fields_spec as ⟨r1, fields1, len1, hr1, hlen1, htake⟩
  all_goals subst hr1
  all_goals simp only [Array.val_to_slice, Array.make, List.length_singleton, zero_add,
    List.take_zero, List.nil_append] at hlen1 htake
  all_goals simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  all_goals exact ⟨hv, by rw [hlen1]; rfl, by rw [hlen1] at htake ⊢; exact htake⟩

/-! ## The settings check -/

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

theorem decode_split (l : List U8) (h : 6 ≤ l.length) :
    Http2.decodeSettings (octs l) =
      Http2.decodeSettings (octs (l.take 6)) ++ Http2.decodeSettings (octs (l.drop 6)) := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: r, _ =>
    simp [Http2.decodeSettings]

/-- The spec's role for a writer's `Role`. -/
def roleOf : http2.Role → Http2.Role
  | .Client => .client
  | .Server => .server

/-- Whether a writer's `Role` is the server's. -/
def isServer : http2.Role → Bool
  | .Client => false
  | .Server => true

/-- `server_enables_push`, on the setting's numbers. -/
theorem server_push_eq (role : http2.Role) (st : http2.Setting) :
    http2.server_enables_push role st = ok (isServer role &&
      decide ((core.num.U16.from_be_bytes st.id).val = 2) &&
      decide ((core.num.U32.from_be_bytes st.value).val ≠ 0)) := by
  unfold http2.server_enables_push
  simp only [Pz.u16_get, Pz.u32_get, bind_ok]
  have e1 : ∀ x : U16, decide (x = 2#u16) = decide (x.val = 2) := by
    intro x
    by_cases h : x.val = 2
    · have : x = 2#u16 := UScalar.eq_of_val_eq (by simp [h])
      simp [this]
    · have : x ≠ 2#u16 := fun e => h (by rw [e]; rfl)
      simp [this, h]
  cases role <;> simp [isServer, e1, bne_u32]

/-- §6.5.1, §6.5.2: a setting a `role` writer may send, on a setting in its
fields' widths: one the value rules of a server receiver allow
(`Setting::parse`), and not ENABLE_PUSH other than 0 from a server
(`server_enables_push`). -/
theorem send_iff (role : http2.Role) (p : Http2.Setting) (hi : p.id < 2 ^ 16) (hv : p.value < 2 ^ 32) :
    Http2.settingSendViolations (roleOf role) p = [] ↔
      Http2.settingValueViolations .server p = [] ∧ ¬ (isServer role = true ∧ p.id = 2 ∧ p.value ≠ 0) := by
  have hi' : p.id < 65536 := hi
  have hv' : p.value < 4294967296 := hv
  unfold Http2.settingValueViolations Http2.settingSendViolations
  cases h : Http2.SettingId.ofNat p.id with
  | enablePush =>
    have h2 := ofNat_push h
    cases role <;> simp [roleOf, isServer, hi', hv', h2] <;> omega
  | _ =>
    have h2 : p.id ≠ 2 := by
      intro e
      rw [e] at h
      simp [Http2.SettingId.ofNat] at h
    cases role <;> simp [roleOf, isServer, hi', hv', h2]

/-- The settings octets `b` and count `c` that `check_settings` accepts from
a writer of role `r`: whole settings, each one §6.5.1 and §6.5.2 let a `r`
endpoint send, `c` of them. -/
def SettingsOk (r : Http2.Role) (b : List U8) (c : Nat) : Prop :=
  b.length % 6 = 0 ∧ (∀ p ∈ Http2.decodeSettings (octs b), Http2.settingSendViolations r p = []) ∧
    b.length / 6 = c

instance (r : Http2.Role) (b : List U8) (c : Nat) : Decidable (SettingsOk r b c) := by
  unfold SettingsOk; infer_instance

theorem decode_bounds6 : ∀ (bs : Http2.Bytes), ∀ p ∈ Http2.decodeSettings bs,
    p.id < 2 ^ 16 ∧ p.value < 2 ^ 32
  | i0 :: i1 :: v0 :: v1 :: v2 :: v3 :: rest, p, hp => by
    simp only [Http2.decodeSettings, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨by have := Http2.Properties.beNat_lt [i0, i1]; simpa using this,
        by have := Http2.Properties.beNat_lt [v0, v1, v2, v3]; simpa using this⟩
    · exact decode_bounds6 rest p hp
  | [], p, hp | [_], p, hp | [_, _], p, hp | [_, _, _], p, hp | [_, _, _, _], p, hp
  | [_, _, _, _, _], p, hp => by simp [Http2.decodeSettings] at hp

theorem check_loop_spec (count : Usize) (role : http2.Role) : ∀ (n : Nat) (left : Slice U8) (found : Usize),
    left.val.length = n → found.val + left.val.length / 6 ≤ Usize.max →
    http2.check_settings_loop count role left found ⦃ r =>
      (r = .Ok () ↔ left.val.length % 6 = 0 ∧
        (∀ p ∈ Http2.decodeSettings (octs left.val), Http2.settingSendViolations (roleOf role) p = []) ∧
        found.val + left.val.length / 6 = count.val) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro left found hn hf
  rw [http2.check_settings_loop]
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases h0 : left.length = 0
  · have hl : left.val = [] := List.length_eq_zero_iff.mp h0
    simp only [h0, decide_true, ↓reduceIte]
    by_cases hc : found = count
    · simp [hc, hl, Http2.decodeSettings]
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      simp only [hl, List.length_nil, Nat.zero_mod, Nat.zero_div, Nat.add_zero, true_and, List.map_nil]
      constructor
      · intro h; cases h
      · intro ⟨_, h⟩; exact absurd (UScalar.eq_of_val_eq h) hc
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr, hm⟩ := setting_parse_rfc left
    rw [hr, bind_ok]
    rcases r with ⟨st, after⟩ | e
    · obtain ⟨h6, hafter, hdec, hval⟩ := hm
      have hb := decode_bounds6 (octs (left.val.take 6))
        ⟨(core.num.U16.from_be_bytes st.id).val, (core.num.U32.from_be_bytes st.value).val⟩
        (by rw [hdec]; simp)
      simp only [lift, bind_ok, server_push_eq]
      show WP.spec (if (isServer role && decide ((core.num.U16.from_be_bytes st.id).val = 2) &&
          decide ((core.num.U32.from_be_bytes st.value).val ≠ 0)) = true then
          ok (core.result.Result.Err http2.Error.Setting)
        else http2.check_settings_loop count role after (core.num.Usize.saturating_add found 1#usize)) _
      by_cases hsp : isServer role = true ∧ (core.num.U16.from_be_bytes st.id).val = 2 ∧
          (core.num.U32.from_be_bytes st.value).val ≠ 0
      · obtain ⟨hs1, hs2, hs3⟩ := hsp
        have hcond : (isServer role && decide ((core.num.U16.from_be_bytes st.id).val = 2) &&
            decide ((core.num.U32.from_be_bytes st.value).val ≠ 0)) = true := by
          simp [hs1, hs2, hs3]
        simp only [hcond, ↓reduceIte]
        rw [WP.spec_ok]
        constructor
        · intro h
          cases h
        rintro ⟨-, h2, -⟩
        have := h2 ⟨(core.num.U16.from_be_bytes st.id).val, (core.num.U32.from_be_bytes st.value).val⟩
          (by rw [decode_split left.val h6, hdec]; simp)
        rw [send_iff role _ hb.1 hb.2] at this
        exact (this.2 ⟨hs1, hs2, hs3⟩).elim
      · have hsp' : (isServer role && decide ((core.num.U16.from_be_bytes st.id).val = 2) &&
            decide ((core.num.U32.from_be_bytes st.value).val ≠ 0)) = false := by
          rw [Bool.eq_false_iff]
          intro hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hsp ⟨hc.1.1, hc.1.2, hc.2⟩
        have hhead := (send_iff role _ hb.1 hb.2).mpr ⟨hval, hsp⟩
        simp only [hsp', Bool.false_eq_true, ↓reduceIte]
        have hsv : (core.num.Usize.saturating_add found 1#usize).val = found.val + 1 := by
          rw [Library.usize_sat_add_val]
          have : 1 ≤ left.val.length / 6 := by omega
          scalar_tac
        apply WP.spec_mono (ih (left.val.length - 6) (by omega) after _ (by rw [hafter]; simp)
          (by rw [hafter, hsv]; simp only [List.length_drop]; omega))
        intro r hr'
        rw [hafter, hsv] at hr'
        rw [decode_split left.val h6, hdec]
        simp only [List.length_drop, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp,
          hhead, true_and] at hr' ⊢
        exact hr'.trans ⟨fun ⟨a, b, c⟩ => ⟨by omega, b, by omega⟩, fun ⟨a, b, c⟩ => ⟨by omega, b, by omega⟩⟩
    · simp only [WP.spec_ok]
      have hl0 : left.val.length ≠ 0 := h0
      cases e <;> simp only at hm
      all_goals refine ⟨(fun h => by cases h), ?_⟩
      · rintro ⟨h1, -, -⟩; omega
      all_goals rintro ⟨-, h2, -⟩
      all_goals obtain ⟨h6, p, hp, hw⟩ := hm
      all_goals obtain ⟨w, hw1, -⟩ := hw .server
      all_goals have hb := decode_bounds6 _ p (by rw [hp]; simp)
      all_goals have hp2 := h2 p (by rw [decode_split _ h6, hp]; simp)
      all_goals rw [send_iff role p hb.1 hb.2] at hp2
      all_goals rw [hp2.1] at hw1
      all_goals cases hw1

/-! ## The fixed fields of each payload -/

theorem max_window_val : (http2.MAX_WINDOW).val = 2147483647 := by simp [http2.MAX_WINDOW]

theorem put_dependency_spec (fields : Std.Array U8 8#usize) (len : Usize) (d : http2.Dependency)
    (h : len.val + 5 ≤ 8) :
    http2.put_dependency fields len d ⦃ r fields' N =>
      r = .Ok () ∧ N.val = len.val + 5 ∧
      fields'.val.take N.val = fields.val.take len.val ++ http2.Dependency.bytes d ⦄ := by
  unfold http2.put_dependency
  simp only [http2.Dependency.pz_write_eq, bind_ok, lift]
  apply WP.spec_mono (put_fields_spec fields len _ (by simp [Array.val_to_slice]; omega))
  rintro ⟨r, fields', N⟩ ⟨h1, h2, h3⟩
  simp only [Array.val_to_slice, http2.Dependency.toBytes_val] at h2 h3
  exact ⟨h1, by rw [h2]; simp, h3⟩

/-- What `emit_payload` accepts, from the storage `st` and the fixed fields
`fb` so far: the frame type, the content span, and the fixed fields. -/
def payN (role : http2.Role) (f : http2.Frame) (st : List U8) (fb : List U8) :
    Option (Nat × Option fictionet_codec.parse.Span × List U8) :=
  match f.payload with
  | .Data d _ => some (0, some d, fb)
  | .Headers frag pri _ =>
    if pri.isSome = bitN f.flags.val 5 then
      some (1, some frag, fb ++ (match pri with | some d => http2.Dependency.bytes d | none => []))
    else none
  | .Priority d => some (2, none, fb ++ http2.Dependency.bytes d)
  | .Reset c => some (3, none, fb ++ (core.num.U32.to_be_bytes c).val)
  | .Settings l =>
    if Inside l.span st ∧ SettingsOk (roleOf role) (bytesOf l.span st) l.count.val then
      some (4, some l.span, fb)
    else none
  | .PushPromise pr frag _ =>
    if pr.val = 0 ∨ 2147483647 < pr.val then none
    else some (5, some frag, fb ++ (core.num.U32.to_be_bytes pr).val)
  | .Ping a => some (6, none, fb ++ a.val)
  | .GoAway last code dbg =>
    if 2147483647 < last.val then none
    else some (7, some dbg, fb ++ (core.num.U32.to_be_bytes last).val ++ (core.num.U32.to_be_bytes code).val)
  | .WindowUpdate n =>
    if n.val = 0 ∨ 2147483647 < n.val then none
    else some (8, none, fb ++ (core.num.U32.to_be_bytes n).val)
  | .Continuation sp => some (9, some sp, fb)
  | .Unknown k b => if k.val ≤ 9 then none else some (k.val, some b, fb)

theorem emit_payload_spec (role : http2.Role) (f : http2.Frame) (st : Slice U8)
    (fields : Std.Array U8 8#usize)
    (len : Usize) (hlen : len.val ≤ (if padSpanOf f.payload = none then 0 else 1)) :
    http2.Frame.emit_payload f role st fields len ⦃ r fields' len' =>
      match payN role f st.val (fields.val.take len.val), r with
      | some (kind, sp, fb), .Ok (k, sp') => k.val = kind ∧ sp' = sp ∧ len'.val = fb.length ∧
          fields'.val.take len'.val = fb
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  obtain ⟨stream, flags, payload⟩ := f
  unfold http2.Frame.emit_payload
  cases payload <;> simp only [payN, padSpanOf, reduceCtorEq, ↓reduceIte] at hlen ⊢
  case Data d pad =>
    simp only [WP.spec_ok, WP.uncurry'_pair]
    simp <;> omega
  case Continuation sp =>
    simp only [WP.spec_ok, WP.uncurry'_pair]
    simp <;> omega
  case Unknown k b =>
    by_cases hk : k.val ≤ 9
    · have hk' : k ≤ 9#u8 := by scalar_tac
      simp [hk, hk', WP.spec_ok, WP.uncurry'_pair]
    · have hk' : ¬ k ≤ 9#u8 := by scalar_tac
      simp only [hk, hk', ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      simp <;> omega
  case Priority d =>
    step with put_dependency_spec as ⟨r, fields1, len1, hr, hl1, ht1⟩
    subst hr
    simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    rw [ht1]
    simp [hl1] <;> omega
  case Reset c =>
    simp only [lift, bind_ok]
    step with put_fields_spec as ⟨r, fields1, len1, hr, hl1, ht1⟩
    subst hr
    simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    rw [ht1]
    simp [hl1, Array.val_to_slice] <;> omega
  case Ping a =>
    simp only [lift, bind_ok]
    step with put_fields_spec as ⟨r, fields1, len1, hr, hl1, ht1⟩
    subst hr
    simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    rw [ht1]
    simp [hl1, Array.val_to_slice] <;> omega
  case WindowUpdate n =>
    have hmw := max_window_val
    by_cases h0 : n.val = 0 ∨ 2147483647 < n.val
    · have : n = 0#u32 ∨ n > http2.MAX_WINDOW := by
        rcases h0 with h0 | h0
        · exact Or.inl (by scalar_tac)
        · exact Or.inr (by scalar_tac)
      rcases this with h | h
      · simp [h, WP.spec_ok]
      · have hn : ¬ n = 0#u32 := by scalar_tac
        simp [h, hn, h0, WP.spec_ok]
    · have hn : ¬ n = 0#u32 := by scalar_tac
      have hm : ¬ n > http2.MAX_WINDOW := by scalar_tac
      simp only [hn, hm, h0, ↓reduceIte, lift, bind_ok]
      step with put_fields_spec as ⟨r, fields1, len1, hr, hl1, ht1⟩
      subst hr
      simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      rw [ht1]
      simp [hl1, Array.val_to_slice] <;> omega
  case Headers frag pri pad =>
    step as ⟨i, hi⟩
    have hi' : i = flags &&& 32#u8 := UScalar.eq_of_val_eq hi
    subst hi'
    simp only [bne32, Library.option_is_some]
    by_cases hb : pri.isSome = bitN flags.val 5
    · have hb' : (pri.isSome != bitN flags.val 5) = false := by rw [hb]; simp
      simp only [hb', hb, Bool.false_eq_true, ↓reduceIte]
      rcases pri with _ | d
      · simp only [WP.spec_ok, WP.uncurry'_pair]
        simp <;> omega
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step with put_dependency_spec as ⟨r, fields1, len1, hr, hl1, ht1⟩
        subst hr
        simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
        rw [ht1]
        simp [hl1] <;> omega
    · have hb' : (pri.isSome != bitN flags.val 5) = true := bne_iff_ne.mpr hb
      simp [hb', hb, WP.spec_ok]
  case PushPromise pr frag pad =>
    have hmw := max_window_val
    by_cases h0 : pr.val = 0 ∨ 2147483647 < pr.val
    · have : pr = 0#u32 ∨ pr > http2.MAX_WINDOW := by
        rcases h0 with h0 | h0
        · exact Or.inl (by scalar_tac)
        · exact Or.inr (by scalar_tac)
      rcases this with h | h
      · simp [h, WP.spec_ok]
      · have hn : ¬ pr = 0#u32 := by scalar_tac
        simp [h, hn, h0, WP.spec_ok]
    · have hn : ¬ pr = 0#u32 := by scalar_tac
      have hm : ¬ pr > http2.MAX_WINDOW := by scalar_tac
      simp only [hn, hm, h0, ↓reduceIte, lift, bind_ok]
      step with put_fields_spec as ⟨r, fields1, len1, hr, hl1, ht1⟩
      subst hr
      simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      rw [ht1]
      simp [hl1, Array.val_to_slice] <;> omega
  case GoAway last code dbg =>
    have hmw := max_window_val
    by_cases h0 : 2147483647 < last.val
    · have h : last > http2.MAX_WINDOW := by scalar_tac
      simp [h, h0, WP.spec_ok]
    · have hm : ¬ last > http2.MAX_WINDOW := by scalar_tac
      simp only [hm, h0, ↓reduceIte, lift, bind_ok]
      step with put_fields_spec as ⟨r, fields1, len1, hr, hl1, ht1⟩
      subst hr
      simp only [branch_ok, bind_ok, lift]
      step with put_fields_spec as ⟨r2, fields2, len2, hr2, hl2, ht2⟩
      subst hr2
      simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      rw [ht2, ht1]
      simp [hl1, hl2, Array.val_to_slice] <;> omega
  case Settings l =>
    obtain ⟨o, ho, hm⟩ := span_of_eq l.span st
    simp only [ho, bind_ok]
    rcases o with _ | v
    · simp only at hm
      simp [hm, ok_or_none, branch_err, residual_err, bind_ok, WP.spec_ok]
    · obtain ⟨hin, hv⟩ := hm
      simp only [ok_or_some, branch_ok, bind_ok, http2.check_settings]
      have hvl : v.val.length ≤ Usize.max := by scalar_tac
      step with check_loop_spec l.count role v.val.length v 0#usize rfl (by simp; omega) as ⟨r1, hr1⟩
      rcases r1 with _ | e
      · have hc := hr1.mp rfl
        simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
        have hok : SettingsOk (roleOf role) (bytesOf l.span st.val) l.count.val := by
          rw [← hv]; simpa [SettingsOk] using hc
        simp only [hin, hok, and_self, ↓reduceIte]
        simp <;> omega
      · have hc : ¬ SettingsOk (roleOf role) (bytesOf l.span st.val) l.count.val := by
          rw [← hv]; intro h; have := hr1.mpr (by simpa [SettingsOk] using h); cases this
        simp [hc, branch_err, residual_err, bind_ok, WP.spec_ok]
  all_goals done

/-! ## The header -/

/-- The header `finish_emitter` accepts: the reader's fixed-field rules on
it (`fieldsN`) and the sender's (`sendValid`, the largest
SETTINGS_MAX_FRAME_SIZE, the reserved bit unset). -/
def HdrOk (l k fl s : Nat) : Prop :=
  (∃ w, fieldsN 16777215 l k fl s = .Ok w) ∧ Http2.FrameHeader.sendValid Http2.maxMaxFrameSize ⟨l, k, fl, false, s⟩ = true

theorem hdrOk_small {l k fl s : Nat} (h : HdrOk l k fl s) : l ≤ 16777215 := by
  obtain ⟨⟨w, hw⟩, -⟩ := h
  unfold fieldsN at hw
  split_ifs at hw <;> first | omega | cases hw

theorem max_frame_cast : (UScalar.cast .U32 http2.MAX_FRAME_SIZE).val = 16777215 := by
  unfold http2.MAX_FRAME_SIZE
  simp [UScalar.cast_val_eq]

theorem finish_spec (f : http2.Frame) (kind : U8) (fields : Std.Array U8 8#usize) (len : Usize)
    (content padding : Slice U8) :
    http2.Frame.finish_emitter f kind fields len content padding ⦃ r =>
      match r with
      | .Ok e =>
        HdrOk (len.val + content.val.length + padding.val.length) kind.val f.flags.val f.stream.val ∧
        octs e.header.bytes.val = Http2.encodeHeader
          ⟨len.val + content.val.length + padding.val.length, kind.val, f.flags.val, false, f.stream.val⟩ ∧
        e.header.at.val = 0 ∧ e.fields = fields ∧ e.len = len ∧ e.at.val = 0 ∧
        e.content.rest = content ∧ e.padding.rest = padding
      | .Err _ => ¬ HdrOk (len.val + content.val.length + padding.val.length) kind.val f.flags.val
          f.stream.val ⦄ := by
  have hmb := max_big
  unfold http2.Frame.finish_emitter
  by_cases h1 : len.val + content.val.length ≤ Usize.max
  · simp only [lift, checked_add_some len (Slice.len content) (by simp [Slice.len]; omega), bind_ok]
    by_cases h2 : len.val + content.val.length + padding.val.length ≤ Usize.max
    · have hv1 : (uz (len.val + (Slice.len content).val)).val = len.val + content.val.length := by
        rw [uz_val_of _ (by simp [Slice.len]; omega)]; simp [Slice.len]
      simp only [checked_add_some (uz (len.val + (Slice.len content).val)) (Slice.len padding)
        (by rw [hv1]; simp [Slice.len]; omega), bind_ok]
      have hv2 : (uz ((uz (len.val + (Slice.len content).val)).val + (Slice.len padding).val)).val =
          len.val + content.val.length + padding.val.length := by
        rw [hv1, uz_val_of _ (by simp [Slice.len]; omega)]; simp [Slice.len]
      step as ⟨r0, hr0a, hr0b⟩
      rw [hv2] at hr0a hr0b
      by_cases h3 : len.val + content.val.length + padding.val.length ≤ U32.max
      · obtain ⟨x, rfl, hx⟩ := hr0a h3
        simp only [core.result.Result.map_err, bind_ok, branch_ok, fields_eq, max_frame_cast]
        cases hfN : fieldsN 16777215 x.val kind.val f.flags.val f.stream.val with
        | Err e =>
          simp only [fieldsR, hfN, branch_err, residual_err, bind_ok, WP.spec_ok]
          rintro ⟨⟨w, hw⟩, -⟩
          rw [← hx, hfN] at hw
          cases hw
        | Ok w =>
          simp only [fieldsR, hfN, branch_ok, bind_ok]
          obtain ⟨r3, he, hm⟩ := header_emitter_rfc ⟨x, kind, f.flags, f.stream⟩
          simp only [he, bind_ok]
          rcases r3 with put | e
          · obtain ⟨hsv, hat, hbytes⟩ := hm
            simp only [branch_ok, bind_ok, fictionet_codec.emit.PutBytes.new, WP.spec_ok]
            rw [hx] at hsv hbytes hfN
            refine ⟨⟨⟨w, hfN⟩, hsv⟩, hbytes, hat, ?_⟩
            simp
          · simp only [branch_err, residual_err, bind_ok, WP.spec_ok]
            rw [hx] at hm
            rintro ⟨-, hsv⟩
            rw [hsv] at hm
            cases hm
      · have := hr0b (by omega)
        subst this
        simp only [core.result.Result.map_err, bind_ok,
          http2.Frame.finish_emitter.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
          branch_err, residual_err, WP.spec_ok, bind_tc_ok]
        intro hh
        have := hdrOk_small hh
        scalar_tac
    · have hv1 : (uz (len.val + (Slice.len content).val)).val = len.val + content.val.length := by
        rw [uz_val_of _ (by simp [Slice.len]; omega)]; simp [Slice.len]
      simp only [checked_add_none (uz (len.val + (Slice.len content).val)) (Slice.len padding)
        (by rw [hv1]; simp [Slice.len]; omega), bind_ok, WP.spec_ok]
      intro hh
      have := hdrOk_small hh
      omega
  · simp only [lift, checked_add_none len (Slice.len content) (by simp [Slice.len]; omega), bind_ok,
      WP.spec_ok]
    intro hh
    have := hdrOk_small hh
    omega

/-! ## What the `PutFrame` writes -/

theorem spec_of_eq {α : Type} {m : Result α} {v : α} (h : m = ok v) : m ⦃ x => x = v ⦄ := by
  rw [h]; simp [WP.spec_ok]

theorem lift_eq {α : Type} (x : α) : lift x = ok x := rfl

theorem sat_add_val (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.saturating_add a b).val = a.val + b.val := by
  rw [Library.usize_sat_add_val]; omega

theorem writes_all {S : Type} {I : fictionet_codec.emit.Emit S} {e : S} {W : List U8}
    (h : CodecMeaning.Writes I e W) (out : Slice U8) (hr : W.length ≤ out.val.length) :
    ∃ n e' out', I.emit e out = ok ((n, true), e', out') ∧ n.val = W.length ∧
      out'.val = W ++ out.val.drop W.length := by
  obtain ⟨n, done, e', out', h1, h2, h3, h4, -⟩ := h.step out
  have hn : n.val = W.length := by rw [h2]; omega
  have hd : done = true := h4.mpr hn
  subst hd
  refine ⟨n, e', out', h1, hn, ?_⟩
  rw [h3, hn, List.take_of_length_le (le_refl _)]

theorem get_range_eq (s : Slice U8) (a b : Usize) (h : a ≤ b ∧ b.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨a, b⟩ =
      ok (some (Slice.from (s.val.slice a.val b.val) (by scalar_tac))) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, h, and_self,
    ↓reduceIte]

theorem putFrame_emit (e : http2.PutFrame) (hha : e.header.at.val = 0) (hat : e.at.val = 0)
    (hlen : e.len.val ≤ 8) (out : Slice U8)
    (hroom : 9 + e.len.val + e.content.rest.val.length + e.padding.rest.val.length ≤ out.val.length) :
    ∃ n e' out', http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit e out = ok ((n, true), e', out') ∧
      out'.val.take n.val = e.header.bytes.val ++ e.fields.val.take e.len.val ++
        e.content.rest.val ++ e.padding.rest.val := by
  obtain ⟨⟨hb, ha⟩, fields, len, at_, content, padding⟩ := e
  simp only at hha hat hlen hroom ⊢
  have ha0 : ha = 0#usize := UScalar.eq_of_val_eq hha
  have hat0 : at_ = 0#usize := UScalar.eq_of_val_eq hat
  subst ha0 hat0
  have hb9 : hb.val.length = 9 := by simp
  obtain ⟨n1, pa, out1, he1, hn1, hout1⟩ := writes_all
    (CodecMeaning.putArray_writes hb ⟨hb, 0#usize⟩ rfl) out (by omega)
  have he1' : fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit.emit ⟨hb, 0#usize⟩ out =
      ok ((n1, true), pa, out1) := he1
  have hfl : fields.val.length = 8 := by simp
  have hget := get_range_eq (Array.to_slice fields) 0#usize len
    ⟨by scalar_tac, by rw [Array.length_to_slice]; scalar_tac⟩
  generalize hx : (Slice.from (List.slice (0#usize).val len.val (Array.to_slice fields).val)
    (by scalar_tac) : Slice U8) = x at hget
  have hxv : x.val = fields.val.take len.val := by
    rw [← hx] <;> simp [List.slice, Array.val_to_slice]
  have hr1 : n1.val ≤ out1.val.length := by rw [hn1, hout1]; simp
  obtain ⟨rest1, back1, hroom1, hrest1, hback1⟩ := CodecMeaning.room_eq out1 n1 hr1
  have hrest1l : rest1.val.length = out.val.length - 9 := by rw [hrest1, hn1, hout1, hb9]; simp <;> omega
  obtain ⟨c1, pbx, s3, he2, hc1, hs3⟩ := writes_all
    (CodecMeaning.putBytes_writes x ⟨x⟩ rfl) rest1 (by rw [hxv, hrest1l]; simp; omega)
  have he2' : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit ⟨x⟩ rest1 =
      ok ((c1, true), pbx, s3) := he2
  suffices key : http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit
      ⟨⟨hb, 0#usize⟩, fields, len, 0#usize, content, padding⟩ out ⦃ r e' out' =>
        r.2 = true ∧ out'.val.take r.1.val = hb.val ++ fields.val.take len.val ++
          content.rest.val ++ padding.rest.val ⦄ by
    obtain ⟨⟨⟨n, d⟩, e', out'⟩, h1, h2, h3⟩ := Library.ok_of_spec key
    simp only at h2 h3
    subst h2
    exact ⟨n, e', out', h1, h3⟩
  unfold http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit
  step with spec_of_eq he1' as ⟨nd, pa', o1, h1⟩
  rename_i hpa ho1
  subst h1 hpa ho1
  step*
  subst s_post
  step with spec_of_eq hget as ⟨o, ho⟩
  subst ho
  step as ⟨s1, hs1⟩
  step as ⟨f1, hf1⟩
  simp only [core.option.Option.unwrap_or] at hf1
  subst hf1
  step with spec_of_eq (CodecMeaning.putBytes_new _) as ⟨pb, hpb⟩
  subst hpb
  step with spec_of_eq hroom1 as ⟨s2, rb, hs2, hrb⟩
  subst hs2 hrb
  step with spec_of_eq he2' as ⟨cd, pbx', s3', hcd, hpbx, hs3'⟩
  subst hcd hpbx hs3'
  step*
  step with spec_of_eq (lift_eq _) as ⟨i, hi⟩
  step with spec_of_eq (lift_eq _) as ⟨w1, hw1⟩
  have hmb := max_big
  have hf1l : f1.val.length = len.val := by rw [hxv]; simp; omega
  have hw1v : w1.val = 9 + len.val := by
    rw [hw1, sat_add_val _ _ (by rw [hn1, hb9, hc1, hf1l]; omega), hn1, hb9, hc1, hf1l]
  have hs3l : s3'.val.length = s2.val.length := by rw [hs3]; simp; omega
  have hrb : (rb s3').val = hb.val ++ fields.val.take len.val ++ s2.val.drop len.val := by
    rw [hback1 s3' hs3l, hs3, hout1, hn1, List.take_left, hf1l, hxv, List.append_assoc]
  step*
  have hrbl : (rb s3').val.length = out.val.length := by rw [hrb]; simp; omega
  obtain ⟨s4, rb1, hroom2, hs4, hback2⟩ := CodecMeaning.room_eq (rb s3') w1 (by rw [hw1v, hrbl]; omega)
  step with spec_of_eq hroom2 as ⟨s4', rb1', h4a, h4b⟩
  subst h4a h4b
  have hs4v : s4'.val = s2.val.drop len.val := by
    rw [hs4, hrb, hw1v]
    rw [show 9 + len.val = (hb.val ++ List.take len.val fields.val).length by simp [hb9]; omega]
    simp only [List.drop_left]
  have hs4l : s4'.val.length = out.val.length - 9 - len.val := by rw [hs4v]; simp; omega
  obtain ⟨c2, pb1, s5, he3, hc2, hs5⟩ := writes_all
    (CodecMeaning.putBytes_writes content.rest content rfl) s4' (by rw [hs4l]; omega)
  have he3' : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit content s4' =
      ok ((c2, true), pb1, s5) := he3
  step with spec_of_eq he3' as ⟨cd2, pb1', s5', h5a, h5b, h5c⟩
  subst h5a h5b h5c
  step with spec_of_eq (lift_eq _) as ⟨w2, hw2⟩
  have hol : out.val.length ≤ Usize.max := out.property
  have hw2v : w2.val = 9 + len.val + content.rest.val.length := by
    rw [hw2, sat_add_val _ _ (by rw [hw1v, hc2]; omega), hw1v, hc2]
  step*
  have hs5l : s5'.val.length = s4'.val.length := by
    rw [hs5, List.length_append, List.length_drop]; omega
  have hrb1 : (rb1' s5').val = hb.val ++ fields.val.take len.val ++ content.rest.val ++
      s4'.val.drop content.rest.val.length := by
    rw [hback2 s5' hs5l, hs5, hrb, hw1v]
    rw [show 9 + len.val = (hb.val ++ List.take len.val fields.val).length by simp [hb9]; omega]
    rw [List.take_left]
    simp only [List.append_assoc]
  have hrb1l : (rb1' s5').val.length = out.val.length := by rw [hrb1]; simp; omega
  obtain ⟨s6, rb2, hroom3, hs6, hback3⟩ := CodecMeaning.room_eq (rb1' s5') w2
    (by rw [hw2v, hrb1l]; omega)
  step with spec_of_eq hroom3 as ⟨s6', rb2', h6a, h6b⟩
  subst h6a h6b
  have hs6v : s6'.val = s4'.val.drop content.rest.val.length := by
    rw [hs6, hrb1, hw2v]
    rw [show 9 + len.val + content.rest.val.length =
      (hb.val ++ List.take len.val fields.val ++ content.rest.val).length by simp [hb9]; omega]
    simp only [List.drop_left]
  have hs6l : s6'.val.length = out.val.length - 9 - len.val - content.rest.val.length := by
    rw [hs6v]; simp; omega
  obtain ⟨c3, pb2, s7, he4, hc3, hs7⟩ := writes_all
    (CodecMeaning.putBytes_writes padding.rest padding rfl) s6' (by rw [hs6l]; omega)
  have he4' : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit padding s6' =
      ok ((c3, true), pb2, s7) := he4
  step with spec_of_eq he4' as ⟨cd3, pb2', s7', h7a, h7b, h7c⟩
  subst h7a h7b h7c
  step with spec_of_eq (lift_eq _) as ⟨i1, hi1⟩
  have hi1v : i1.val = 9 + len.val + content.rest.val.length + padding.rest.val.length := by
    rw [hi1, sat_add_val _ _ (by rw [hw2v, hc3]; omega), hw2v, hc3]
  have hs7l : s7'.val.length = s6'.val.length := by
    rw [hs7, List.length_append, List.length_drop]; omega
  rw [hback3 s7' hs7l, hs7, hrb1, hw2v, hi1v]
  rw [show 9 + len.val + content.rest.val.length =
    (hb.val ++ List.take len.val fields.val ++ content.rest.val).length by simp [hb9]; omega]
  rw [List.take_left]
  rw [show (hb.val ++ List.take len.val fields.val ++ content.rest.val).length +
      padding.rest.val.length =
    (hb.val ++ List.take len.val fields.val ++ content.rest.val ++ padding.rest.val).length by
      simp only [List.length_append]]
  rw [← List.append_assoc, List.take_left]

/-! ## The whole writer -/

instance (l k fl s : Nat) : Decidable (HdrOk l k fl s) := by
  unfold HdrOk
  cases h : fieldsN 16777215 l k fl s with
  | Ok w =>
    exact if hs : Http2.FrameHeader.sendValid Http2.maxMaxFrameSize ⟨l, k, fl, false, s⟩ = true
      then isTrue ⟨⟨w, rfl⟩, hs⟩ else isFalse (fun ⟨_, h2⟩ => hs h2)
  | Err e => exact isFalse (fun ⟨⟨w, hw⟩, _⟩ => by cases hw)

/-- The content octets a span names, or none outside the storage. -/
def contentN (sp : Option fictionet_codec.parse.Span) (st : List U8) : Option (List U8) :=
  match sp with
  | none => some []
  | some s => if Inside s st then some (bytesOf s st) else none

/-- What `Frame::emitter` writes for a frame from the storage `st`: its
type, fixed fields, content and padding, or `none` for a refusal. -/
def writeN (role : http2.Role) (f : http2.Frame) (st : List U8) :
    Option (Nat × List U8 × List U8 × List U8) :=
  match padN f st with
  | none => none
  | some (fb, pad) =>
    match payN role f st fb with
    | none => none
    | some (kind, sp, fb') =>
      match contentN sp st with
      | none => none
      | some c =>
        if HdrOk (fb'.length + c.length + pad.length) kind f.flags.val f.stream.val then
          some (kind, fb', c, pad)
        else none

theorem padN_len {f : http2.Frame} {st fb pad : List U8} (h : padN f st = some (fb, pad)) :
    fb.length ≤ (if padSpanOf f.payload = none then 0 else 1) := by
  unfold padN at h
  split at h
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  · rename_i p hp
    rw [hp]
    simp only [reduceCtorEq, ↓reduceIte]
    split_ifs at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp
      · split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
        obtain ⟨rfl, -⟩ := h
        simp

theorem finish_post (role : http2.Role) (f : http2.Frame) (st : List U8) (k : U8)
    (fields2 : Std.Array U8 8#usize)
    (len1 : Usize) (content v : Slice U8) (fb pad fb' c : List U8) (kind : Nat)
    (sp : Option fictionet_codec.parse.Span)
    (hpad : padN f st = some (fb, pad)) (hpay : payN role f st fb = some (kind, sp, fb'))
    (hc : contentN sp st = some c) (hk : k.val = kind) (hl1 : len1.val = fb'.length)
    (hf2 : fields2.val.take len1.val = fb') (hcv : content.val = c) (hv : v.val = pad) :
    http2.Frame.finish_emitter f k fields2 len1 content v ⦃ r =>
      match writeN role f st, r with
      | some (kind, fb, c, pad), .Ok e =>
        HdrOk (fb.length + c.length + pad.length) kind f.flags.val f.stream.val ∧
        octs e.header.bytes.val =
          Http2.encodeHeader ⟨fb.length + c.length + pad.length, kind, f.flags.val, false, f.stream.val⟩ ∧
        e.header.at.val = 0 ∧ e.at.val = 0 ∧ e.len.val = fb.length ∧ e.fields.val.take e.len.val = fb ∧
        e.content.rest.val = c ∧ e.padding.rest.val = pad
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  apply WP.spec_mono (finish_spec f k fields2 len1 content v)
  intro r hr
  have hw : writeN role f st = if HdrOk (fb'.length + c.length + pad.length) kind f.flags.val f.stream.val
      then some (kind, fb', c, pad) else none := by
    simp only [writeN, hpad, hpay, hc]
  have hL : len1.val + content.val.length + v.val.length = fb'.length + c.length + pad.length := by
    rw [hl1, hcv, hv]
  rw [hL, hk] at hr
  rcases r with e | err
  · obtain ⟨hok, hb, hha, hfe, hle, hat, hcc, hpd⟩ := hr
    rw [hw, ite_eq_left_of_eq_true _ _ (eq_true hok)]
    refine ⟨hok, hb, hha, hat, by rw [hle, hl1], by rw [hle, hfe, hf2], by rw [hcc, hcv], by rw [hpd, hv]⟩
  · rw [hw, ite_eq_right_of_eq_false _ _ (eq_false hr)]
    trivial

theorem emitter_spec (role : http2.Role) (f : http2.Frame) (st : Slice U8) :
    http2.Frame.emitter f role st ⦃ r =>
      match writeN role f st.val, r with
      | some (kind, fb, c, pad), .Ok e =>
        HdrOk (fb.length + c.length + pad.length) kind f.flags.val f.stream.val ∧
        octs e.header.bytes.val =
          Http2.encodeHeader ⟨fb.length + c.length + pad.length, kind, f.flags.val, false, f.stream.val⟩ ∧
        e.header.at.val = 0 ∧ e.at.val = 0 ∧ e.len.val = fb.length ∧ e.fields.val.take e.len.val = fb ∧
        e.content.rest.val = c ∧ e.padding.rest.val = pad
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  unfold http2.Frame.emitter
  step with emit_padding_spec f st (Array.repeat 8#usize 0#u8) as ⟨r, fields1, len, hp⟩
  cases hpad : padN f st.val with
  | none =>
    simp only [hpad] at hp
    rcases r with v | e
    · exact hp.elim
    · simp only [branch_err, residual_err, bind_ok, WP.spec_ok, writeN, hpad]
  | some fp =>
    obtain ⟨fb, pad⟩ := fp
    simp only [hpad] at hp
    rcases r with v | e
    · obtain ⟨hv, hlen, hfb⟩ := hp
      simp only [branch_ok, bind_ok]
      step with emit_payload_spec role f st fields1 len (by rw [hlen]; exact padN_len hpad) as
        ⟨r1, fields2, len1, hq⟩
      rw [hfb] at hq
      cases hpay : payN role f st.val fb with
      | none =>
        simp only [hpay] at hq
        rcases r1 with v1 | e1
        · exact hq.elim
        · simp only [branch_err, residual_err, bind_ok, WP.spec_ok, writeN, hpad, hpay]
      | some kq =>
        obtain ⟨kind, sp, fb'⟩ := kq
        simp only [hpay] at hq
        rcases r1 with ⟨k, sp'⟩ | e1
        · obtain ⟨hk, hsp, hl1, hf2⟩ := hq
          subst hsp
          simp only [branch_ok, bind_ok]
          rcases sp' with _ | sp
          · step*
            exact finish_post role f st.val k fields2 len1 content v fb pad fb' [] kind none hpad hpay rfl hk hl1 hf2
              (by rw [content_post]; exact empty_val) hv
          · obtain ⟨o, ho, hm⟩ := span_of_eq sp st
            step*
            rcases o with _ | cv
            · step with spec_of_eq ho as ⟨o', ho'⟩
              subst ho'
              simp only at hm
              simp only [ok_or_none, branch_err, residual_err, bind_ok, WP.spec_ok]
              simp only [writeN, hpad, hpay, contentN, hm, ↓reduceIte]
            · step with spec_of_eq ho as ⟨o', ho'⟩
              subst ho'
              obtain ⟨hin, hcv⟩ := hm
              simp only [ok_or_some, branch_ok, bind_ok]
              exact finish_post role f st.val k fields2 len1 cv v fb pad fb' (bytesOf sp st.val) kind (some sp)
                hpad hpay (by simp [contentN, hin]) hk hl1 hf2 hcv hv
        · exact hq.elim
    · exact hp.elim

end ProtoHttp2
