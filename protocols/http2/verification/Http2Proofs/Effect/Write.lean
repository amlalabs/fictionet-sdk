import Http2Proofs.Effect.Header
import CodecMeaning.Emit

/-! # Pure effect lemmas for the frame writer

Owns `Frame::emit_padding_loop`, `put_fields`, `Frame::emit_padding`,
`server_enables_push`, `check_settings_loop`, `check_settings`,
`put_dependency`, `Frame::emit_payload`, `Frame::finish_emitter`, and
`Frame::emitter`. No RFC specifications are imported here. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2


namespace ProtoHttp2

/-! ## The padding check -/

theorem iter_next_some (sl : Slice U8) (i : Nat) (hi : i < sl.val.length) :
    core.slice.iter.IteratorSliceIter.next (core.slice.iter.Iter.mk sl i) =
      ok (some (sl.val[i]'hi), core.slice.iter.Iter.mk sl (i + 1)) := by
  have : i < sl.len.val := by simpa [Slice.len] using hi
  simp only [core.slice.iter.IteratorSliceIter.next, this, ↓reduceDIte]
  rfl

theorem padding_loop (sl : Slice U8) : ∀ (n i : Nat) (acc : Bool), sl.val.length - i = n →
    http2.Frame.emit_padding_loop (core.slice.iter.Iter.mk sl i) acc =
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
    show http2.Frame.emit_padding_loop (core.slice.iter.Iter.mk sl (i + 1)) (acc || sl.val[i] != 0#u8) = _
    rw [ih (i + 1) _ (by omega)]
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.any_cons, Bool.or_assoc]

/-! ## The fixed fields -/

/-- Result of mutable range slice indexing. -/
structure GetMutRangeOut (s : Slice U8) (r : core.ops.range.Range Usize)
    (o : Option (Slice U8)) (back : Option (Slice U8) → Slice U8) where
  out : Slice U8
  eq : o = some out
  lenEq : out.val.length = r.end.val - r.start.val
  backEq : ∀ t : Slice U8, t.val.length = r.end.val - r.start.val →
    (back (some t)).val = s.val.setSlice! r.start.val t.val

/-- Result of `put_fields` or `put_dependency`. -/
structure PutFieldsOut (fields : Std.Array U8 8#usize) (len : Usize) (bytes : List U8)
    (r : core.result.Result Unit http2.Error) (fields' : Std.Array U8 8#usize) (N : Usize) : Prop where
  okEq : r = .Ok ()
  lenEq : N.val = len.val + bytes.length
  takeEq : fields'.val.take N.val = fields.val.take len.val ++ bytes

theorem get_mut_range_spec (s : Slice U8) (r : core.ops.range.Range Usize)
    (h : r.start ≤ r.end ∧ r.end.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s r ⦃ o back =>
      Nonempty (GetMutRangeOut s r o back) ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut, h,
    and_self, ↓reduceIte, WP.spec_ok]
  refine ⟨{ out := _, eq := rfl, lenEq := ?_, backEq := fun t ht => ?_ }⟩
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
      PutFieldsOut fields len bytes.val r fields' N ⦄ := by
  unfold http2.put_fields
  step as ⟨o, ho⟩
  rcases o with _ | z
  · simp only at ho; scalar_tac
  · obtain ⟨-, hz, -⟩ := ho
    have hzl : z.val = len.val + bytes.val.length := by rw [hz]; simp [Slice.len]
    simp only [ok_or_some]
    step*
    step with get_mut_range_spec as ⟨o1, back, hgm⟩
    obtain ⟨gm⟩ := hgm
    have hol := gm.lenEq
    rw [gm.eq]
    have hvz : val.val = z.val := by simp_all
    step*
    · scalar_tac
    · have hbl : bytes.val.length = val.val - len.val := by omega
      refine { okEq := rfl, lenEq := by omega, takeEq := ?_ }
      rw [output1_post, to_slice_mut_back_post, Array.from_slice_val _ _ (by
        rw [gm.backEq bytes hbl, List.length_setSlice!, s_post]; simp), gm.backEq bytes hbl, s_post, hvz, hzl]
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
  all_goals simp only [empty_index_eq, bind_ok]
  all_goals try (simp only [WP.spec_ok, WP.uncurry'_pair]; refine ⟨empty_val, ?_, ?_⟩ <;> simp)
  all_goals step as ⟨i, hi⟩
  all_goals rename_i pad _
  all_goals have hi' : i = flags &&& 8#u8 := UScalar.eq_of_val_eq hi
  all_goals subst hi'
  all_goals simp only [bne8]
  all_goals by_cases hb : bitN flags.val 3 = true
  all_goals rcases pad with _ | sp
  all_goals try (simp_all [WP.spec_ok, WP.uncurry'_pair, empty_arr_val]; done)
  all_goals simp only [hb, Option.isSome_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  all_goals obtain ⟨o, ho, hm⟩ := span_of_eq sp st
  all_goals simp only [ho, bind_ok]
  all_goals rcases o with _ | v
  all_goals try (simp only at hm; simp [hm, branch_err, residual_err, bind_ok, WP.spec_ok,
    WP.uncurry'_pair]; done)
  all_goals obtain ⟨hin, hv⟩ := hm
  all_goals simp only [ok_or_some, branch_ok, bind_ok, hin, ↓reduceIte, lift, u8_max_usize]
  all_goals have hvl : v.val.length = (bytesOf sp st.val).length := by rw [hv]
  all_goals by_cases hl : 255 < (bytesOf sp st.val).length
  all_goals try (have hgt : v.len > 255#usize := by scalar_tac
                 simp [hgt, hl, WP.spec_ok, WP.uncurry'_pair])
  all_goals have hng : ¬ (v.len > 255#usize) := by scalar_tac
  all_goals have hpl := padding_loop v (v.val.length - 0) 0 false rfl
  all_goals simp only [hng, hl, ↓reduceIte, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok, hpl, Bool.false_or, List.drop_zero, hv]
  all_goals by_cases hz : (bytesOf sp st.val).any (fun b => b != 0#u8) = true
  all_goals try (simp [hz, WP.spec_ok, WP.uncurry'_pair]; done)
  all_goals have hcast : UScalar.cast .U8 v.len = u8 (bytesOf sp st.val).length := (by apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, u8_val]; simp [Slice.len, hvl])
  all_goals simp only [hz, Bool.false_eq_true, ↓reduceIte, hcast]
  all_goals step with put_fields_spec as ⟨r1, fields1, len1, hpf⟩
  all_goals have hr1 := hpf.okEq
  all_goals have hlen1 := hpf.lenEq
  all_goals have htake := hpf.takeEq
  all_goals subst hr1
  all_goals simp only [Array.val_to_slice, Array.make] at hlen1 htake
  all_goals simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  all_goals exact ⟨hv, by rw [hlen1]; rfl, by rw [hlen1] at htake ⊢; exact htake⟩

/-! ## The settings check (pure) -/

/-- Whether a writer's `Role` is the server's. -/
def isServer : http2.Role → Bool
  | .Client => false
  | .Server => true

theorem role_is_client (role : http2.Role) :
    http2.Role.Insts.CoreCmpPartialEqRole.eq role .Client = ok (!isServer role) := by
  cases role <;> simp [http2.Role.Insts.CoreCmpPartialEqRole.eq, http2.Role.read_discriminant, isServer]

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

/-- Pure acceptance of one 6-byte setting entry by `check_settings_loop`. -/
def settingOkB (role : http2.Role) (id val : Nat) : Bool :=
  (faultOf id val).isNone && !(isServer role && decide (id = 2) && decide (val ≠ 0))

/-- Pure acceptance of every 6-byte chunk in a settings byte list. -/
def allSettingsOkB (role : http2.Role) : List U8 → Bool
  | a0 :: a1 :: b0 :: b1 :: b2 :: b3 :: rest =>
    settingOkB role (Wire.beNat [a0, a1]) (Wire.beNat [b0, b1, b2, b3]) &&
      allSettingsOkB role rest
  | _ => true

/-- Pure settings validity check (`check_settings`). -/
def settingsRawOkB (role : http2.Role) (b : List U8) (c : Nat) : Bool :=
  decide (b.length % 6 = 0) && allSettingsOkB role b && decide (b.length / 6 = c)

theorem check_loop_effect (count : Usize) (role : http2.Role) :
    ∀ (n : Nat) (left : Slice U8) (found : Usize),
    left.val.length = n → found.val + left.val.length / 6 ≤ Usize.max →
    http2.check_settings_loop count role left found ⦃ r =>
      (r = .Ok () ↔ left.val.length % 6 = 0 ∧
        allSettingsOkB role left.val = true ∧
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
    · simp [hc, hl, allSettingsOkB]
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      simp only [hl, Nat.zero_div, Nat.add_zero, allSettingsOkB,
        true_and]
      constructor
      · intro h; cases h
      · intro h; exact absurd (UScalar.eq_of_val_eq h) hc
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr, hm⟩ := setting_parse_effect left
    rw [hr, bind_ok]
    by_cases hlt : left.val.length < 6
    · simp only [hlt, ↓reduceIte] at hm
      subst hm
      simp only [WP.spec_ok]
      constructor
      · intro h; cases h
      · rintro ⟨hmod, -, -⟩
        have : left.length = left.val.length := rfl
        omega
    · simp only [hlt, ↓reduceIte] at hm
      obtain ⟨l, hlv⟩ : ∃ l, left.val = l := ⟨_, rfl⟩
      have hl6 : 6 ≤ l.length := by rw [← hlv]; omega
      match l, hlv, hl6 with
      | a0 :: a1 :: b0 :: b1 :: b2 :: b3 :: rest, hlv, _ =>
        have ht2 : left.val.take 2 = [a0, a1] := by rw [hlv]; rfl
        have hd2 : (left.val.drop 2).take 4 = [b0, b1, b2, b3] := by rw [hlv]; rfl
        have hdrop6 : left.val.drop 6 = rest := by rw [hlv]; rfl
        rw [ht2, hd2] at hm
        cases hft : faultOf (Wire.beNat [a0, a1]) (Wire.beNat [b0, b1, b2, b3]) with
        | some e =>
          rw [hft] at hm
          subst hm
          simp only [WP.spec_ok, hlv, allSettingsOkB, settingOkB, hft, Option.isNone_some,
            Bool.false_and, Bool.false_eq_true]
          constructor
          · intro h; cases h
          · rintro ⟨-, hc, -⟩; exact hc.elim
        | none =>
          rw [hft] at hm
          obtain ⟨sp⟩ := hm
          rw [sp.eq]
          have hid := sp.idEq
          have hval := sp.valEq
          have hafter := sp.afterEq
          rw [hdrop6] at hafter
          simp only [lift, bind_ok, server_push_eq]
          change WP.spec (if (isServer role && decide ((core.num.U16.from_be_bytes sp.st.id).val = 2) &&
              decide ((core.num.U32.from_be_bytes sp.st.value).val ≠ 0)) = true then
              ok (core.result.Result.Err http2.Error.Setting)
            else http2.check_settings_loop count role sp.after (core.num.Usize.saturating_add found 1#usize)) _
          simp only [hid, hval]
          show WP.spec (if (isServer role && decide (Wire.beNat [a0, a1] = 2) &&
              decide (Wire.beNat [b0, b1, b2, b3] ≠ 0)) = true then
              ok (core.result.Result.Err http2.Error.Setting)
            else http2.check_settings_loop count role sp.after (core.num.Usize.saturating_add found 1#usize)) _
          by_cases hsp : (isServer role && decide (Wire.beNat [a0, a1] = 2) &&
              decide (Wire.beNat [b0, b1, b2, b3] ≠ 0)) = true
          · simp only [hsp, ↓reduceIte, WP.spec_ok, hlv, allSettingsOkB, settingOkB, hft,
              Option.isNone_none, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true]
            constructor
            · intro h; cases h
            · rintro ⟨-, hc, -⟩; exact hc.elim
          · have hsp' : (isServer role && decide (Wire.beNat [a0, a1] = 2) &&
                decide (Wire.beNat [b0, b1, b2, b3] ≠ 0)) = false := by
              cases hb : (isServer role && decide (Wire.beNat [a0, a1] = 2) &&
                decide (Wire.beNat [b0, b1, b2, b3] ≠ 0)) <;> simp_all
            simp only [hsp', Bool.false_eq_true, ↓reduceIte]
            have hsv : (core.num.Usize.saturating_add found 1#usize).val = found.val + 1 := by
              rw [Library.usize_sat_add_val]
              have : 1 ≤ left.val.length / 6 := by omega
              scalar_tac
            apply WP.spec_mono (ih rest.length (by rw [hlv] at hn; simp at hn; omega) sp.after _
              (by rw [hafter]) (by rw [hafter, hsv]; rw [hlv] at hf; simp at hf ⊢; omega))
            intro r hr'
            rw [hafter, hsv] at hr'
            simp only [hlv, allSettingsOkB, settingOkB, hft, Option.isNone_none, hsp',
              Bool.not_false, Bool.and_true, Bool.true_and, List.length_cons] at hr' ⊢
            exact hr'.trans ⟨fun ⟨a, b, c⟩ => ⟨by omega, b, by omega⟩, fun ⟨a, b, c⟩ => ⟨by omega, b, by omega⟩⟩
      | [], _, h | [_], _, h | [_, _], _, h | [_, _, _], _, h | [_, _, _, _], _, h
      | [_, _, _, _, _], _, h => simp at h

theorem check_settings_effect (bytes : Slice U8) (count : Usize) (role : http2.Role) :
    http2.check_settings bytes count role ⦃ r =>
      r = .Ok () ↔ settingsRawOkB role bytes.val count.val = true ⦄ := by
  unfold http2.check_settings
  have hvl : bytes.val.length ≤ Usize.max := by scalar_tac
  apply WP.spec_mono (check_loop_effect count role bytes.val.length bytes 0#usize rfl (by simp; omega))
  intro r hr
  simp only [settingsRawOkB, Bool.and_eq_true, decide_eq_true_eq]
  exact hr.trans ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, by simpa using h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, by simpa using h3⟩⟩

/-! ## The fixed fields of each payload -/

theorem put_dependency_spec (fields : Std.Array U8 8#usize) (len : Usize) (d : http2.Dependency)
    (h : len.val + 5 ≤ 8) :
    http2.put_dependency fields len d ⦃ r fields' N =>
      PutFieldsOut fields len (http2.Dependency.bytes d) r fields' N ⦄ := by
  unfold http2.put_dependency
  simp only [http2.Dependency.pz_write_eq, bind_ok, lift]
  apply WP.spec_mono (put_fields_spec fields len _ (by simp [Array.val_to_slice]; omega))
  rintro ⟨r, fields', N⟩ hp
  have h1 := hp.okEq
  have h2 := hp.lenEq
  have h3 := hp.takeEq
  simp only [Array.val_to_slice, http2.Dependency.toBytes_val] at h2 h3
  exact { okEq := h1, lenEq := h2, takeEq := h3 }

/-- Pure `emit_payload` model: frame type, optional content span, and fixed fields. -/
def payRawN (role : http2.Role) (f : http2.Frame) (st : List U8) (fb : List U8) :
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
    if Inside l.span st ∧ settingsRawOkB role (bytesOf l.span st) l.count.val = true then
      some (4, some l.span, fb)
    else none
  | .PushPromise pr frag _ =>
    if isServer role = false ∨ pr.val = 0 ∨ 2147483647 < pr.val then none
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

theorem emit_payload_effect (role : http2.Role) (f : http2.Frame) (st : Slice U8)
    (fields : Std.Array U8 8#usize)
    (len : Usize) (hlen : len.val ≤ (if padSpanOf f.payload = none then 0 else 1)) :
    http2.Frame.emit_payload f role st fields len ⦃ r fields' len' =>
      match payRawN role f st.val (fields.val.take len.val), r with
      | some (kind, sp, fb), .Ok (k, sp') => k.val = kind ∧ sp' = sp ∧ len'.val = fb.length ∧
          fields'.val.take len'.val = fb
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  obtain ⟨stream, flags, payload⟩ := f
  unfold http2.Frame.emit_payload
  cases payload <;> simp only [payRawN, padSpanOf, reduceCtorEq, ↓reduceIte] at hlen ⊢
  case Data d pad =>
    simp only [WP.spec_ok, WP.uncurry'_pair]
    simp
    omega
  case Continuation sp =>
    simp only [WP.spec_ok, WP.uncurry'_pair]
    simp
    omega
  case Unknown k b =>
    by_cases hk : k.val ≤ 9
    · have hk' : k ≤ 9#u8 := by scalar_tac
      simp [hk, hk', WP.spec_ok, WP.uncurry'_pair]
    · have hk' : ¬ k ≤ 9#u8 := by scalar_tac
      simp only [hk, hk', ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      simp
      omega
  case Priority d =>
    step with put_dependency_spec as ⟨r, fields1, len1, hp⟩
    have hr := hp.okEq; have hl1 := hp.lenEq; have ht1 := hp.takeEq
    subst hr
    simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    rw [ht1]
    simp [hl1]
    omega
  case Reset c =>
    simp only [lift, bind_ok]
    step with put_fields_spec as ⟨r, fields1, len1, hp⟩
    have hr := hp.okEq; have hl1 := hp.lenEq; have ht1 := hp.takeEq
    subst hr
    simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    rw [ht1]
    simp [hl1, Array.val_to_slice]
    omega
  case Ping a =>
    simp only [lift, bind_ok]
    step with put_fields_spec as ⟨r, fields1, len1, hp⟩
    have hr := hp.okEq; have hl1 := hp.lenEq; have ht1 := hp.takeEq
    subst hr
    simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    rw [ht1]
    simp [hl1, Array.val_to_slice]
    omega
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
      step with put_fields_spec as ⟨r, fields1, len1, hp⟩
      have hr := hp.okEq; have hl1 := hp.lenEq; have ht1 := hp.takeEq
      subst hr
      simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      rw [ht1]
      simp [hl1, Array.val_to_slice]
      omega
  case Headers frag pri pad =>
    step as ⟨i, hi⟩
    have hi' : i = flags &&& 32#u8 := UScalar.eq_of_val_eq hi
    subst hi'
    simp only [bne32]
    by_cases hb : pri.isSome = bitN flags.val 5
    · have hb' : (pri.isSome != bitN flags.val 5) = false := by rw [hb]; simp
      simp only [hb, ↓reduceIte]
      rcases pri with _ | d
      · simp only
        simp
        omega
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step with put_dependency_spec as ⟨r, fields1, len1, hp⟩
        have hr := hp.okEq; have hl1 := hp.lenEq; have ht1 := hp.takeEq
        subst hr
        simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
        rw [ht1]
        simp [hl1]
        omega
    · have hb' : (pri.isSome != bitN flags.val 5) = true := bne_iff_ne.mpr hb
      simp [hb', hb, WP.spec_ok]
  case PushPromise pr frag pad =>
    cases role with
    | Client => simp [role_is_client, isServer]
    | Server =>
    simp only [role_is_client, isServer, Bool.not_true, bind_ok, Bool.true_eq_false, false_or,
      Bool.false_eq_true, ↓reduceIte]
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
      step with put_fields_spec as ⟨r, fields1, len1, hp⟩
      have hr := hp.okEq; have hl1 := hp.lenEq; have ht1 := hp.takeEq
      subst hr
      simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      rw [ht1]
      simp [hl1, Array.val_to_slice]
      omega
  case GoAway last code dbg =>
    have hmw := max_window_val
    by_cases h0 : 2147483647 < last.val
    · have h : last > http2.MAX_WINDOW := by scalar_tac
      simp [h, h0, WP.spec_ok]
    · have hm : ¬ last > http2.MAX_WINDOW := by scalar_tac
      simp only [hm, h0, ↓reduceIte, lift, bind_ok]
      step with put_fields_spec as ⟨r, fields1, len1, hp1⟩
      have hr := hp1.okEq; have hl1 := hp1.lenEq; have ht1 := hp1.takeEq
      subst hr
      simp only [branch_ok, bind_ok]
      step with put_fields_spec as ⟨r2, fields2, len2, hp2⟩
      have hr2 := hp2.okEq; have hl2 := hp2.lenEq; have ht2 := hp2.takeEq
      subst hr2
      simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      rw [ht2, ht1]
      simp [hl1, hl2, Array.val_to_slice]
      omega
  case Settings l =>
    obtain ⟨o, ho, hm⟩ := span_of_eq l.span st
    simp only [ho, bind_ok]
    rcases o with _ | v
    · simp only at hm
      simp [hm, branch_err, residual_err, bind_ok, WP.spec_ok]
    · obtain ⟨hin, hv⟩ := hm
      simp only [ok_or_some, branch_ok, bind_ok]
      step with check_settings_effect v l.count role as ⟨r1, hr1⟩
      rcases r1 with _ | e
      · have hc := hr1.mp rfl
        rw [hv] at hc
        simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair, hin, hc, and_self, ↓reduceIte]
        simp
        omega
      · have hc : settingsRawOkB role (bytesOf l.span st.val) l.count.val ≠ true := by
          rw [← hv]; intro h; have := hr1.mpr h; cases this
        simp [hc, branch_err, residual_err, bind_ok, WP.spec_ok]

/-! ## Finishing the emitter (pure) -/

/-- Pure acceptance predicate of `finish_emitter`. -/
def hdrRawOkB (l k fl s : Nat) : Bool :=
  (match fieldsN 16777215 l k fl s with | .Ok _ => true | .Err _ => false) &&
  hdrEmitOk l k fl s

theorem hdrRawOkB_small {l k fl s : Nat} (h : hdrRawOkB l k fl s = true) : l ≤ 16777215 := by
  simp only [hdrRawOkB, hdrEmitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1.1

/-- Properties of the `PutFrame` returned by `finish_emitter`. -/
structure FinishRawOut (f : http2.Frame) (kind : U8) (fields : Std.Array U8 8#usize) (len : Usize)
    (content padding : Slice U8) (e : http2.PutFrame) : Prop where
  hdrOk : hdrRawOkB (len.val + content.val.length + padding.val.length) kind.val f.flags.val f.stream.val = true
  headerBytes : e.header.bytes.val =
    hdrWireBytes (len.val + content.val.length + padding.val.length) kind f.flags f.stream.val
  headerAt : e.header.at.val = 0
  fieldsEq : e.fields = fields
  lenEq : e.len = len
  atEq : e.at.val = 0
  contentEq : e.content.rest = content
  paddingEq : e.padding.rest = padding

theorem finish_emitter_effect (f : http2.Frame) (kind : U8) (fields : Std.Array U8 8#usize) (len : Usize)
    (content padding : Slice U8) :
    http2.Frame.finish_emitter f kind fields len content padding ⦃ r =>
      match r with
      | .Ok e => FinishRawOut f kind fields len content padding e
      | .Err _ => hdrRawOkB (len.val + content.val.length + padding.val.length) kind.val f.flags.val
          f.stream.val = false ⦄ := by
  have hmb := max_big
  unfold http2.Frame.finish_emitter
  by_cases h1 : len.val + content.val.length ≤ Usize.max
  · simp only [lift, checked_add_some len (Slice.len content) (by simp [Slice.len]; omega), bind_ok]
    by_cases h2 : len.val + content.val.length + padding.val.length ≤ Usize.max
    · have hv1 : (uz (len.val + (Slice.len content).val)).val = len.val + content.val.length := by
        rw [uz_val_of _ (by simp [Slice.len]; omega)]; simp [Slice.len]
      simp only [checked_add_some (uz (len.val + (Slice.len content).val)) (Slice.len padding)
        (by rw [hv1]; simp [Slice.len]; omega)]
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
          simp [hdrRawOkB, ← hx, hfN]
        | Ok w =>
          simp only [fieldsR, hfN, branch_ok, bind_ok]
          obtain ⟨r3, he, hm⟩ := header_emitter_effect (http2.FrameHeader.mk x kind f.flags f.stream)
          simp only [he, bind_ok]
          rcases r3 with put | e
          · have hem := hm.1
            have hat := hm.2.1
            have hbytes := hm.2.2
            simp only [branch_ok, bind_ok, putBytes_new_eq, WP.spec_ok]
            rw [hx] at hem hbytes hfN
            refine { hdrOk := by simp [hdrRawOkB, hfN, hem],
                     headerBytes := hbytes, headerAt := hat,
                     fieldsEq := rfl, lenEq := rfl, atEq := rfl,
                     contentEq := rfl, paddingEq := rfl }
          · simp only [branch_err, residual_err, bind_ok, WP.spec_ok]
            rw [hx] at hm hfN
            simp [hdrRawOkB, hfN, hm]
      · have := hr0b (by omega)
        subst this
        simp only [core.result.Result.map_err, bind_ok,
          http2.Frame.finish_emitter.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
          branch_err, residual_err, WP.spec_ok, bind_tc_ok]
        cases hb : hdrRawOkB (len.val + content.val.length + padding.val.length) kind.val f.flags.val f.stream.val
        · rfl
        · have := hdrRawOkB_small hb; scalar_tac
    · have hv1 : (uz (len.val + (Slice.len content).val)).val = len.val + content.val.length := by
        rw [uz_val_of _ (by simp [Slice.len]; omega)]; simp [Slice.len]
      simp only [checked_add_none (uz (len.val + (Slice.len content).val)) (Slice.len padding)
        (by rw [hv1]; simp [Slice.len]; omega), WP.spec_ok]
      cases hb : hdrRawOkB (len.val + content.val.length + padding.val.length) kind.val f.flags.val f.stream.val
      · rfl
      · have := hdrRawOkB_small hb; omega
  · simp only [lift, checked_add_none len (Slice.len content) (by simp [Slice.len]; omega), bind_ok,
      WP.spec_ok]
    cases hb : hdrRawOkB (len.val + content.val.length + padding.val.length) kind.val f.flags.val f.stream.val
    · rfl
    · have := hdrRawOkB_small hb; omega

/-! ## The whole writer (pure) -/

/-- The content octets a span names, or none outside the storage. -/
def contentN (sp : Option fictionet_codec.parse.Span) (st : List U8) : Option (List U8) :=
  match sp with
  | none => some []
  | some s => if Inside s st then some (bytesOf s st) else none

/-- Pure model of `Frame::emitter`. -/
def writeRawN (role : http2.Role) (f : http2.Frame) (st : List U8) :
    Option (Nat × List U8 × List U8 × List U8) :=
  match padN f st with
  | none => none
  | some (fb, pad) =>
    match payRawN role f st fb with
    | none => none
    | some (kind, sp, fb') =>
      match contentN sp st with
      | none => none
      | some c =>
        if hdrRawOkB (fb'.length + c.length + pad.length) kind f.flags.val f.stream.val then
          some (kind, fb', c, pad)
        else none

theorem padN_len {f : http2.Frame} {st fb pad : List U8} (h : padN f st = some (fb, pad)) :
    fb.length ≤ (if padSpanOf f.payload = none then 0 else 1) := by
  unfold padN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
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
      · split_ifs at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp

/-- Properties of the `PutFrame` returned by `Frame::emitter`. -/
structure EmitRawOut (f : http2.Frame) (kind : Nat) (fb c pad : List U8) (e : http2.PutFrame) : Prop where
  hdrOk : hdrRawOkB (fb.length + c.length + pad.length) kind f.flags.val f.stream.val = true
  headerBytes : e.header.bytes.val =
    hdrWireBytes (fb.length + c.length + pad.length) (u8 kind) f.flags f.stream.val
  headerAt : e.header.at.val = 0
  atEq : e.at.val = 0
  lenEq : e.len.val = fb.length
  fieldsEq : e.fields.val.take e.len.val = fb
  contentEq : e.content.rest.val = c
  paddingEq : e.padding.rest.val = pad

theorem finish_post_raw (role : http2.Role) (f : http2.Frame) (st : List U8) (k : U8)
    (fields2 : Std.Array U8 8#usize)
    (len1 : Usize) (content v : Slice U8) (fb pad fb' c : List U8) (kind : Nat)
    (sp : Option fictionet_codec.parse.Span)
    (hpad : padN f st = some (fb, pad)) (hpay : payRawN role f st fb = some (kind, sp, fb'))
    (hc : contentN sp st = some c) (hk : k.val = kind) (hl1 : len1.val = fb'.length)
    (hf2 : fields2.val.take len1.val = fb') (hcv : content.val = c) (hv : v.val = pad) :
    http2.Frame.finish_emitter f k fields2 len1 content v ⦃ r =>
      match writeRawN role f st, r with
      | some (kind, fb, c, pad), .Ok e => EmitRawOut f kind fb c pad e
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  apply WP.spec_mono (finish_emitter_effect f k fields2 len1 content v)
  intro r hr
  have hw : writeRawN role f st =
      if hdrRawOkB (fb'.length + c.length + pad.length) kind f.flags.val f.stream.val
      then some (kind, fb', c, pad) else none := by
    simp only [writeRawN, hpad, hpay, hc]
  have hL : len1.val + content.val.length + v.val.length = fb'.length + c.length + pad.length := by
    rw [hl1, hcv, hv]
  have hk_eq : k = u8 kind := by rw [← hk]; exact u8_eq k
  rcases r with e | err
  · have hok := hr.hdrOk
    rw [hL, hk] at hok
    rw [hw, hok]
    simp only [↓reduceIte]
    have hhb := hr.headerBytes
    rw [hL, hk_eq] at hhb
    refine { hdrOk := hok, headerBytes := hhb, headerAt := hr.headerAt, atEq := hr.atEq,
             lenEq := by rw [hr.lenEq, hl1],
             fieldsEq := by rw [hr.lenEq, hr.fieldsEq, hf2],
             contentEq := by rw [hr.contentEq, hcv],
             paddingEq := by rw [hr.paddingEq, hv] }
  · rw [hL, hk] at hr
    rw [hw, hr]
    simp only [Bool.false_eq_true, ↓reduceIte]

theorem emitter_effect (role : http2.Role) (f : http2.Frame) (st : Slice U8) :
    http2.Frame.emitter f role st ⦃ r =>
      match writeRawN role f st.val, r with
      | some (kind, fb, c, pad), .Ok e => EmitRawOut f kind fb c pad e
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  unfold http2.Frame.emitter
  step with emit_padding_spec f st (Array.repeat 8#usize 0#u8) as ⟨r, fields1, len, hp⟩
  cases hpad : padN f st.val with
  | none =>
    simp only [hpad] at hp
    rcases r with v | e
    · exact hp.elim
    · simp only [branch_err, residual_err, bind_ok, WP.spec_ok, writeRawN, hpad]
  | some fp =>
    obtain ⟨fb, pad⟩ := fp
    simp only [hpad] at hp
    rcases r with v | e
    · obtain ⟨hv, hlen, hfb⟩ := hp
      simp only [branch_ok, bind_ok]
      step with emit_payload_effect role f st fields1 len (by rw [hlen]; exact padN_len hpad) as
        ⟨r1, fields2, len1, hq⟩
      rw [hfb] at hq
      cases hpay : payRawN role f st.val fb with
      | none =>
        simp only [hpay] at hq
        rcases r1 with v1 | e1
        · exact hq.elim
        · simp only [branch_err, residual_err, bind_ok, WP.spec_ok, writeRawN, hpad, hpay]
      | some kq =>
        obtain ⟨kind, sp, fb'⟩ := kq
        simp only [hpay] at hq
        rcases r1 with ⟨k, sp'⟩ | e1
        · obtain ⟨hk, hsp, hl1, hf2⟩ := hq
          subst hsp
          simp only [branch_ok, bind_ok]
          rcases sp' with _ | sp
          · step*
            exact finish_post_raw role f st.val k fields2 len1 content v fb pad fb' [] kind none hpad hpay rfl hk hl1 hf2
              (by rw [content_post]; exact empty_val) hv
          · obtain ⟨o, ho, hm⟩ := span_of_eq sp st
            step*
            rcases o with _ | cv
            · step with spec_of_eq ho as ⟨o', ho'⟩
              subst ho'
              simp only at hm
              simp only [ok_or_none, branch_err, residual_err, bind_ok, WP.spec_ok]
              simp only [writeRawN, hpad, hpay, contentN, hm, ↓reduceIte]
            · step with spec_of_eq ho as ⟨o', ho'⟩
              subst ho'
              obtain ⟨hin, hcv⟩ := hm
              simp only [ok_or_some, branch_ok, bind_ok]
              exact finish_post_raw role f st.val k fields2 len1 cv v fb pad fb' (bytesOf sp st.val) kind (some sp)
                hpad hpay (by simp [contentN, hin]) hk hl1 hf2 hcv hv
        · exact hq.elim
    · exact hp.elim

end ProtoHttp2
