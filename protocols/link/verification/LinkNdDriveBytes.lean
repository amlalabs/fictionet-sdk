import LinkNdDrive

/-! # One option's octets, as a caller feeds them

The byte path through one option of a received ND message
(`LinkNdRun` proves the octets the checks take): here the octets the
checks refuse (`byte_kind_err`, `byte_length_err`, `byte_body_err`,
`byte_body_last_err`), an option that the input cuts short
(`fold_trunc`), and the octets of a whole option before its last
(`feed_upto_last`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning LinkNdRun

namespace LinkNdDriveBytes

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same

section

variable {R : Type} (inst : ndp.ReceiverView R)

/-- An option's type octet that `option_started` refuses: the message ends
with the refusal. -/
theorem byte_kind_err (s : ndp.Message R) (k : U8) (e : ndp.Error)
    (hnf : s.done = false) (hout : s.out = none) (hhd : s.header_done = true)
    (hhave : s.option_have = 0#usize) (hroom : s.total.val < MAX)
    (hstart : ndp.option_started s.envelope.source s.header k = ok (.Err e)) :
    ∃ t, mbyte inst s k = ok t ∧ t.out = some (.Err e) := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst s k hnf hout hroom
  have hsub : Usize.checked_sub t 1#usize = some s.total := by
    have hc := Usize.checked_sub_bv_spec t 1#usize
    cases h : Usize.checked_sub t 1#usize with
    | none => rw [h] at hc; simp at hc; omega
    | some c =>
      rw [h] at hc
      congr 1
      apply UScalar.eq_of_val_eq
      have := hc.2.1
      simp at this
      omega
  rw [hb]
  simp only [hhd, ↓reduceIte]
  unfold ndp.Message.option_byte
  simp only [counted, hhave]
  unfold ndp.Message.option_kind
  simp only [ndp.option_fixed.Fields.start, bind_ok, lift, hsub, core.option.Option.ok_or,
    Library.result_branch_ok]
  simp only [ndp.Message.option_started, hstart, bind_ok, Library.result_branch_err,
    Library.result_residual_same]
  simp

/-- An option's length octet that `option_sized` refuses. -/
theorem byte_length_err (u : ndp.Message R) (b k : U8) (e : ndp.Error)
    (hnf : u.done = false) (hout : u.out = none) (hhd : u.header_done = true)
    (hhave : u.option_have = 1#usize) (hfields : u.option_fields = .Kind k)
    (hroom : u.total.val < MAX)
    (hsized : ndp.option_sized u.sending u.header u.option u.option_start k b = ok (.Err e)) :
    ∃ t, mbyte inst u b = ok t ∧ t.out = some (.Err e) := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst u b hnf hout hroom
  rw [hb]
  simp only [hhd, ↓reduceIte]
  unfold ndp.Message.option_byte
  simp only [counted, hhave]
  unfold ndp.Message.option_length
  simp only [hfields, ndp.option_fixed.Fields.header, bind_ok, Library.result_branch_ok,
    ndp.Message.option_sized]
  simp [hsized]

/-- A body octet that the fixed fields refuse. -/
theorem byte_body_err (v : ndp.Message R) (b : U8) (e : ndp.Error) (f : ndp.option_fixed.Fields)
    (hnf : v.done = false) (hout : v.out = none) (hhd : v.header_done = true)
    (hh2 : 2 ≤ v.option_have.val) (hroom : v.total.val < MAX)
    (hF : ndp.option_fixed.Fields.byte v.option_fields v.option b v.sending = ok (.Err e, f)) :
    ∃ t, mbyte inst v b = ok t ∧ t.out = some (.Err e) := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst v b hnf hout hroom
  rw [hb]
  simp only [hhd, ↓reduceIte]
  unfold ndp.Message.option_byte
  simp only [counted]
  split
  · omega
  · omega
  unfold ndp.Message.option_body
  simp [hF]

/-- The last body octet of an option that `delivered` refuses. -/
theorem byte_body_last_err (v : ndp.Message R) (b : U8)
    (r : Option ndp.NdOption) (f : ndp.option_fixed.Fields) (e : ndp.Error)
    (hnf : v.done = false) (hout : v.out = none) (hhd : v.header_done = true)
    (hh2 : 2 ≤ v.option_have.val) (hlast : v.option_have.val + 1 = v.option_size.val)
    (hroom : v.total.val < MAX)
    (hF : ndp.option_fixed.Fields.byte v.option_fields v.option b v.sending = ok (.Ok r, f))
    (hd : ndp.delivered inst v.receiver v.header (r.getD v.option) = ok (.Err e)) :
    ∃ t, mbyte inst v b = ok t ∧ t.out = some (.Err e) := by
  obtain ⟨t, ht, hb⟩ := byte_spec inst v b hnf hout hroom
  have hc : Usize.checked_add v.option_have 1#usize = some v.option_size :=
    checked_add_eq _ _ _ (by simpa using hlast)
  rw [hb]
  simp only [hhd, ↓reduceIte]
  unfold ndp.Message.option_byte
  simp only [counted]
  split
  · omega
  · omega
  have hs2 : 2 ≤ v.option_size.val := by omega
  unfold ndp.Message.option_body
  cases r <;>
    simp [hF, lift, hc, core.option.Option.ok_or, hs2, ndp.Message.finish_option,
      ndp.Message.delivered] <;> simp_all

/-- The states the fixed fields of an option `o` are in while its body is
read: done, or gathering before the last fixed octet. -/
def FieldsOk (o : ndp.NdOption) (f : ndp.option_fixed.Fields) : Prop :=
  f = .Ignore ∨ ∃ a arr fl, f = .Body a arr ∧ ndp.option_fixed.fixed_len o = ok fl ∧
    a.val < fl.val

/-- `Fields::byte` returns on those states, and the fields stay in them. -/
theorem fields_byte_ok (f : ndp.option_fixed.Fields) (o : ndp.NdOption) (b : U8) (snd : Bool)
    (hf : FieldsOk o f) :
    ∃ r f2, ndp.option_fixed.Fields.byte f o b snd = ok (r, f2) ∧
      ∀ r1, r = .Ok r1 → FieldsOk (r1.getD o) f2 := by
  rcases hf with rfl | ⟨a, arr, fl, rfl, hfl, hlt⟩
  · exact ⟨_, _, ignore_byte o b snd, fun r1 h => by
      simp only [core.result.Result.Ok.injEq] at h; subst h; exact Or.inl rfl⟩
  obtain ⟨fl', hfl', h30, -⟩ := fixed_len_spec o
  rw [hfl] at hfl'
  simp only [ok.injEq] at hfl'
  subst hfl'
  by_cases hlt2 : a.val + 1 < fl.val
  · obtain ⟨c, hc, h⟩ := gather_byte o b snd a fl arr hfl hlt2 h30
    refine ⟨_, _, h, fun r1 hr => ?_⟩
    simp only [core.result.Result.Ok.injEq] at hr
    subst hr
    exact Or.inr ⟨c, _, fl, rfl, hfl, by omega⟩
  · obtain ⟨sl, -, h⟩ := gather_last o b snd a fl arr hfl (by omega) h30
    obtain ⟨w, hw⟩ := option_whole_returns o sl snd
    rw [hw, bind_ok] at h
    rcases w with _ | (_ | _)
    · exact ⟨_, _, h, fun r1 hr => by simp at hr⟩
    · exact ⟨_, _, h, fun r1 hr => by
        simp only [core.result.Result.Ok.injEq] at hr; subst hr; exact Or.inl rfl⟩
    · exact ⟨_, _, h, fun r1 hr => by simp at hr⟩

/-- The fields `Fields::body` starts an option's body with. -/
theorem fields_body_ok (o : ndp.NdOption) (f : ndp.option_fixed.Fields)
    (h : ndp.option_fixed.Fields.body o = ok f) : FieldsOk o f := by
  obtain ⟨fl, hfl, -, -⟩ := fixed_len_spec o
  unfold ndp.option_fixed.Fields.body at h
  rw [hfl, bind_ok] at h
  split at h
  · simp only [ok.injEq] at h; subst h; exact Or.inl rfl
  · simp only [ok.injEq] at h
    subst h
    rename_i hz
    refine Or.inr ⟨_, _, fl, rfl, hfl, ?_⟩
    have : fl ≠ 0#usize := hz
    have : fl.val ≠ 0 := fun h => this (UScalar.eq_of_val_eq (by simpa using h))
    simp
    omega

/-- Body octets of an option the input cuts short: the run ends refused,
or with the option unfinished. -/
theorem fold_trunc (l : List U8) : ∀ (evs : List ndp.Event) (v : ndp.Message R),
    v.done = false → v.out = none → v.header_done = true → 2 ≤ v.option_have.val →
    v.option_have.val + l.length < v.option_size.val → v.total.val + l.length ≤ MAX →
    FieldsOk v.option v.option_fields →
    ∃ a, l.foldl (LinkNdDrive.step inst) (ok (.ok (evs, v))) = ok a ∧
      match a with
      | .error _ => True
      | .ok (_, w) => w.done = false ∧ w.option_have ≠ 0#usize := by
  induction l with
  | nil =>
    intro evs v hnf _ _ hh2 _ _ _
    refine ⟨.ok (evs, v), rfl, hnf, fun h => ?_⟩
    rw [h] at hh2
    simp at hh2
  | cons b l ih =>
    intro evs v hnf hout hhd hh2 hlt hroom hok
    obtain ⟨r, f, hF, hok2⟩ := fields_byte_ok v.option_fields v.option b v.sending hok
    rcases r with r1 | e
    · obtain ⟨t, c, ht, hc, hbyte⟩ := byte_body_mid inst v b r1 f hnf hout hhd hh2
        (by simp at hlt; omega) (by simp at hroom; omega) hF
      have hstep := LinkNdDrive.step_quiet inst evs v _ b hbyte (by simp [afterBody, counted, hnf])
        (by simp [afterBody, counted, hout])
      simp only [List.foldl_cons, hstep]
      exact ih evs _ hnf hout hhd (by simp [afterBody, counted]; omega)
        (by simp [afterBody, counted] at *; omega) (by simp [afterBody, counted] at *; omega)
        (hok2 r1 rfl)
    · obtain ⟨t, hb, hto⟩ := byte_body_err inst v b e f hnf hout hhd hh2
        (by simp at hroom; omega) hF
      refine ⟨.error e, ?_, trivial⟩
      simp only [List.foldl_cons, LinkNdDrive.step_refuse inst evs v t b e hb hto,
        LinkNdDrive.fold_error]

/-- The octets of a whole option before its last, when the checks take its
type and length: no event and no refusal yet, and the fixed fields take
the last octet to the option `whole` reads. -/
theorem feed_upto_last (s : ndp.Message R) (k u last : U8) (init : List U8)
    (started sized found : ndp.NdOption) (size fl : Usize) (fields : Slice U8)
    (hnf : s.done = false) (hout : s.out = none) (hhd : s.header_done = true)
    (hhave : s.option_have = 0#usize) (hroom : s.total.val + size.val ≤ MAX)
    (hstart : ndp.option_started s.envelope.source s.header k = ok (.Ok started))
    (hsized : ndp.option_sized s.sending s.header started s.total k u = ok (.Ok (sized, size)))
    (hbig : 8 ≤ size.val) (hlen : init.length + 3 = size.val)
    (hfl : ndp.option_fixed.fixed_len sized = ok fl) (hle : fl.val ≤ init.length + 1)
    (hfields : fields.val = (init ++ [last]).take fl.val)
    (hwhole : ndp.option_fixed.whole sized fields s.sending = ok (some (.Ok found))) :
    ∃ (v : ndp.Message R) (r : Option ndp.NdOption) (f2 : ndp.option_fixed.Fields), feed inst s (k :: u :: init) = ok v ∧ v.done = false ∧
      v.out = none ∧ v.header_done = true ∧ 2 ≤ v.option_have.val ∧
      v.option_have.val + 1 = v.option_size.val ∧ v.total.val = s.total.val + init.length + 2 ∧
      v.receiver = s.receiver ∧ v.header = s.header ∧ v.sending = s.sending ∧
      v.envelope = s.envelope ∧ v.sum = (k :: u :: init).foldl ibyte s.sum ∧
      ndp.option_fixed.Fields.byte v.option_fields v.option last v.sending = ok (.Ok r, f2) ∧
      r.getD v.option = found := by
  obtain ⟨fl2, hfl2, h30, -⟩ := fixed_len_spec sized
  rw [hfl] at hfl2
  simp only [ok.injEq] at hfl2
  subst hfl2
  have two : (2#usize : Usize).val = 2 := rfl
  obtain ⟨t1, ht1, hk⟩ := byte_kind inst s k started hnf hout hhd hhave (by omega) hstart
  obtain ⟨f0, hbody⟩ := body_spec sized
  obtain ⟨t2, ht2, hu⟩ := byte_length inst (afterKind s k t1 started) u k sized size f0
    hnf hout hhd rfl rfl (by show t1.val < MAX; omega)
    (by simpa [afterKind, counted] using hsized) hbig hbody
  have e2 : t2.val = t1.val + 1 := ht2
  obtain ⟨f1, o1, r, f2, hrun, hlastb, hr⟩ :=
    fields_whole s.sending sized found fl f0 init last hfl h30 hbody hle fields hfields hwhole
  obtain ⟨t3, c3, ht3, hc3, hmid⟩ := feed_mid inst init
    (afterLength (afterKind s k t1 started) u t2 sized size f0) f1 o1 hnf hout hhd
    (by show 2 ≤ (2#usize : Usize).val; omega)
    (by show (2#usize : Usize).val + init.length < size.val; omega)
    (by show t2.val + init.length ≤ MAX; omega)
    (by simpa [afterLength, afterKind, counted] using hrun)
  have e3 : t3.val = t2.val + init.length := ht3
  have f3 : c3.val = 2 + init.length := by rw [hc3]; rfl
  refine ⟨{ (afterLength (afterKind s k t1 started) u t2 sized size f0) with
      sum := init.foldl ibyte (afterLength (afterKind s k t1 started) u t2 sized size f0).sum
      total := t3
      option_have := c3
      option := o1
      option_fields := f1 }, r, f2, ?_, hnf, hout, hhd, by simp; omega,
    by simp [afterLength]; omega, by simp; omega, rfl, rfl, rfl, rfl, ?_,
    by simpa [afterLength, afterKind, counted] using hlastb, by simpa using hr⟩
  · rw [feed_cons, hk, bind_ok, feed_cons, hu, bind_ok, hmid]
  · simp [afterLength, afterKind, counted]

end

end LinkNdDriveBytes
