import LinkNdRun.FixedAndOpts

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning

namespace LinkNdRun

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same

section

variable {R : Type} (inst : ndp.ReceiverView R)

/-! ### The fixed fields of a body -/

/-- The fixed fields, octet by octet through `Fields::byte`, with the option
each octet leaves. A refusal ends the run with it. -/
def frun (snd : Bool) : ndp.option_fixed.Fields → ndp.NdOption → List U8 →
    Result (core.result.Result (ndp.option_fixed.Fields × ndp.NdOption) ndp.Error)
  | f, o, [] => ok (.Ok (f, o))
  | f, o, b :: l => do
    let (r, f1) ← ndp.option_fixed.Fields.byte f o b snd
    match r with
    | .Ok r1 => frun snd f1 (r1.getD o) l
    | .Err e => ok (.Err e)

theorem fixed_max : ndp.option_fixed.FIXED_MAX = 30#usize := by
  unfold ndp.option_fixed.FIXED_MAX; rfl

theorem ignore_byte (o : ndp.NdOption) (b : U8) (snd : Bool) :
    ndp.option_fixed.Fields.byte .Ignore o b snd = ok (.Ok none, .Ignore) := by
  simp [ndp.option_fixed.Fields.byte]

theorem ignore_run (snd : Bool) (o : ndp.NdOption) (l : List U8) :
    frun snd .Ignore o l = ok (.Ok (.Ignore, o)) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [frun, ignore_byte, ih]

theorem take_set_succ (l : List U8) (a : Nat) (b : U8) (h : a < l.length) :
    (l.set a b).take (a + 1) = l.take a ++ [b] := by
  rw [List.take_add_one]
  simp [h, List.take_set_of_le]

theorem take_set_le (l : List U8) (a k : Nat) (b : U8) (h : k ≤ a) :
    (l.set a b).take k = l.take k := by
  simp [List.take_set_of_le, h]

/-- One octet into the fixed fields before the last of them. -/
theorem gather_byte (o : ndp.NdOption) (b : U8) (snd : Bool) (a fl : Usize)
    (arr : Array U8 30#usize) (hfl : ndp.option_fixed.fixed_len o = ok fl)
    (hlt : a.val + 1 < fl.val) (h30 : fl.val ≤ 30) :
    ∃ c : Usize, c.val = a.val + 1 ∧
      ndp.option_fixed.Fields.byte (.Body a arr) o b snd =
        ok (.Ok none, .Body c (arr.set a b)) := by
  obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize)
    (by have := fl.hBounds; scalar_tac))
  refine ⟨c, by simpa using hcv, ?_⟩
  have hna : ¬ (a ≥ 30#usize) := by intro h; have : 30 ≤ a.val := h; omega
  have hlt2 : c < fl := by show c.val < fl.val; simp at hcv; omega
  simp only [ndp.option_fixed.Fields.byte, fixed_max, hna, ↓reduceIte,
    Array.index_mut_usize, bind_ok, hc, hfl, hlt2]
  have hidx : Array.index_usize arr a = ok (arr.val[a.val]!) := by
    simp [Array.index_usize, show a.val < 30 by omega]
  simp [hidx]

/-- The last octet of the fixed fields: `whole` reads them all. -/
theorem gather_last (o : ndp.NdOption) (b : U8) (snd : Bool) (a fl : Usize)
    (arr : Array U8 30#usize) (hfl : ndp.option_fixed.fixed_len o = ok fl)
    (hlast : a.val + 1 = fl.val) (h30 : fl.val ≤ 30) :
    ∃ sl : Slice U8, sl.val = (arr.val.set a.val b).take (a.val + 1) ∧
      ndp.option_fixed.Fields.byte (.Body a arr) o b snd = (do
        let found ← ndp.option_fixed.whole o sl snd
        ok (match found with
          | none => (.Err .Cut, .Ignore)
          | some (.Ok o1) => (.Ok (some o1), .Ignore)
          | some (.Err e) => (.Err e, .Ignore))) := by
  obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize)
    (by have := fl.hBounds; scalar_tac))
  have hcf : c = fl := UScalar.eq_of_val_eq (by simp at hcv; omega)
  subst hcf
  have hna : ¬ (a ≥ 30#usize) := by intro h; have : 30 ≤ a.val := h; omega
  have ha30 : a.val < 30 := by omega
  have hsl : ((arr.val.set a.val b).take (a.val + 1)).length ≤ Usize.max := by
    have h1 := List.length_take_le (a.val + 1) (arr.val.set a.val b)
    have h2 : (arr.val.set a.val b).length = 30 := by simp
    scalar_tac
  refine ⟨Slice.from ((arr.val.set a.val b).take (a.val + 1)) hsl, Slice.from_val _ _, ?_⟩
  have hidx : Array.index_usize arr a = ok (arr.val[a.val]!) := by
    simp [Array.index_usize, ha30]
  have hslice : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := c }
      (arr.set a b).to_slice =
      ok (Slice.from ((arr.val.set a.val b).take (a.val + 1)) hsl) := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, List.slice, hcv, ha30]
  simp [ndp.option_fixed.Fields.byte, fixed_max, hna, Array.index_mut_usize, hc, hfl,
    hidx, hslice]
  try (apply congrArg (Std.bind _); funext found; rcases found with _ | (_ | _) <;> rfl)

/-- Octets into the fixed fields that leave them open. -/
theorem gather_run (o : ndp.NdOption) (snd : Bool) (fl : Usize)
    (hfl : ndp.option_fixed.fixed_len o = ok fl) (h30 : fl.val ≤ 30) :
    ∀ (l : List U8) (a : Usize) (arr : Array U8 30#usize), a.val + l.length < fl.val →
      ∃ (a1 : Usize) (arr1 : Array U8 30#usize), a1.val = a.val + l.length ∧
        arr1.val.take a1.val = arr.val.take a.val ++ l ∧
        frun snd (.Body a arr) o l = ok (.Ok (.Body a1 arr1, o)) := by
  intro l
  induction l with
  | nil => intro a arr _; exact ⟨a, arr, by simp, by simp, rfl⟩
  | cons b l ih =>
    intro a arr hlt
    obtain ⟨c, hcv, hb⟩ := gather_byte o b snd a fl arr hfl (by simp at hlt; omega) h30
    obtain ⟨a1, arr1, ha1, harr1, hrun⟩ := ih c (arr.set a b) (by simp at hlt; omega)
    refine ⟨a1, arr1, by simp; omega, ?_, ?_⟩
    · rw [harr1, hcv]
      have hl : a.val < arr.val.length := by simp; simp at hlt; omega
      simp only [Array.set_val_eq]
      rw [take_set_succ _ _ _ hl]
      simp
    · simp [frun, hb, hrun]

theorem frun_append (snd : Bool) (f : ndp.option_fixed.Fields) (o : ndp.NdOption)
    (a c : List U8) :
    frun snd f o (a ++ c) = (do
      let r ← frun snd f o a
      match r with
      | .Ok (f1, o1) => frun snd f1 o1 c
      | .Err e => ok (.Err e)) := by
  induction a generalizing f o with
  | nil => simp [frun]
  | cons b a ih =>
    simp only [List.cons_append, frun, Std.bind_assoc]
    apply congrArg (Std.bind _)
    funext x
    obtain ⟨r, f1⟩ := x
    cases r with
    | Ok r1 => exact ih f1 (r1.getD o)
    | Err e => simp

theorem fixed_len_spec (o : ndp.NdOption) :
    ∃ fl : Usize, ndp.option_fixed.fixed_len o = ok fl ∧ fl.val ≤ 30 ∧
      (fl.val = 0 → ∃ k sp, o = .Unknown k sp) := by
  cases o <;> simp [ndp.option_fixed.fixed_len, fixed_max]

theorem whole_unknown (k : U8) (sp : parse.Span) (body : Slice U8) (snd : Bool) :
    ndp.option_fixed.whole (.Unknown k sp) body snd = ok (some (.Ok (.Unknown k sp))) := by
  simp [ndp.option_fixed.whole]

/-- The fixed fields of a body of `L` (at least one octet, and at least the
fixed fields): taken through `Fields::byte`, all but the last octet leave
the run going, and the last leaves the option `whole` reads from them. -/
theorem fields_whole (snd : Bool) (sized found : ndp.NdOption) (fl : Usize)
    (f0 : ndp.option_fixed.Fields) (init : List U8) (last : U8)
    (hfl : ndp.option_fixed.fixed_len sized = ok fl) (h30 : fl.val ≤ 30)
    (hbody : ndp.option_fixed.Fields.body sized = ok f0)
    (hle : fl.val ≤ init.length + 1)
    (fields : Slice U8) (hfields : fields.val = (init ++ [last]).take fl.val)
    (hwhole : ndp.option_fixed.whole sized fields snd = ok (some (.Ok found))) :
    ∃ f1 o1 r f2, frun snd f0 sized init = ok (.Ok (f1, o1)) ∧
      ndp.option_fixed.Fields.byte f1 o1 last snd = ok (.Ok r, f2) ∧ r.getD o1 = found := by
  by_cases hz : fl.val = 0
  · obtain ⟨_, hfl2, -, hunk⟩ := fixed_len_spec sized
    rw [hfl] at hfl2
    simp only [ok.injEq] at hfl2
    subst hfl2
    obtain ⟨k, sp, rfl⟩ := hunk hz
    have hf0 : f0 = .Ignore := by
      have hz2 : fl = 0#usize := UScalar.eq_of_val_eq (by simpa using hz)
      simp [ndp.option_fixed.Fields.body, hfl, hz2] at hbody
      exact hbody.symm
    subst hf0
    rw [whole_unknown] at hwhole
    simp only [ok.injEq, Option.some.injEq, core.result.Result.Ok.injEq] at hwhole
    exact ⟨.Ignore, _, none, .Ignore, ignore_run snd _ init, ignore_byte _ _ _, by simp [hwhole]⟩
  · have hf0 : f0 = .Body 0#usize (Array.repeat 30#usize 0#u8) := by
      have hz2 : ¬ (fl = 0#usize) := fun h => hz (by simp [h])
      simp [ndp.option_fixed.Fields.body, hfl, hz2] at hbody
      exact hbody.symm
    subst hf0
    by_cases hend : fl.val = init.length + 1
    · obtain ⟨a1, arr1, ha1, harr1, hrun⟩ :=
        gather_run sized snd fl hfl h30 init 0#usize _ (by simp; omega)
      obtain ⟨sl, hsl, hlast⟩ := gather_last sized last snd a1 fl arr1 hfl (by simp at ha1; omega) h30
      have hsl2 : sl = fields := by
        apply Slice.ext
        rw [hsl, hfields, take_set_succ _ _ _ (by simp at ha1 ⊢; omega), harr1]
        simp [← hend]
      subst hsl2
      refine ⟨_, _, some found, .Ignore, hrun, ?_, rfl⟩
      rw [hlast, hwhole]
      simp
    · -- the fixed fields end before the last octet
      have hlt : fl.val < init.length + 1 := by omega
      have hsplit : init = init.take (fl.val - 1) ++ [init.getD (fl.val - 1) 0#u8] ++ init.drop fl.val := by
        rw [List.append_assoc]
        have h1 := take_snoc init (fl.val - 1) (by omega)
        rw [show fl.val - 1 + 1 = fl.val by omega] at h1
        rw [← List.append_assoc, ← h1, List.take_append_drop]
      obtain ⟨a1, arr1, ha1, harr1, hrun⟩ :=
        gather_run sized snd fl hfl h30 (init.take (fl.val - 1)) 0#usize _ (by simp; omega)
      obtain ⟨sl, hsl, hlast⟩ := gather_last sized (init.getD (fl.val - 1) 0#u8) snd a1 fl arr1 hfl
        (by simp at ha1; omega) h30
      have hsl2 : sl = fields := by
        apply Slice.ext
        have h1 := take_snoc init (fl.val - 1) (by omega)
        rw [show fl.val - 1 + 1 = fl.val by omega] at h1
        rw [hsl, hfields, take_set_succ _ _ _ (by simp at ha1 ⊢; omega), harr1,
          List.take_append_of_le_length (by omega), h1]
        simp
      subst hsl2
      refine ⟨.Ignore, found, none, .Ignore, ?_, ignore_byte _ _ _, rfl⟩
      rw [hsplit, frun_append, frun_append, hrun]
      simp only [bind_ok]
      simp only [frun, hlast, hwhole, bind_ok]
      simp [ignore_run]

/-- Body octets before the last: counted, summed, and through the fixed
fields as `frun` takes them. -/
theorem feed_mid (l : List U8) : ∀ (v : ndp.Message R) (f1 : ndp.option_fixed.Fields)
    (o1 : ndp.NdOption),
    v.done = false → v.out = none → v.header_done = true → 2 ≤ v.option_have.val →
    v.option_have.val + l.length < v.option_size.val → v.total.val + l.length ≤ MAX →
    frun v.sending v.option_fields v.option l = ok (.Ok (f1, o1)) →
    ∃ t c : Usize, t.val = v.total.val + l.length ∧ c.val = v.option_have.val + l.length ∧
      feed inst v l = ok { v with
        sum := l.foldl ibyte v.sum
        total := t
        option_have := c
        option := o1
        option_fields := f1 } := by
  induction l with
  | nil =>
    intro v f1 o1 _ _ _ _ _ _ hrun
    simp only [frun, ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨v.total, v.option_have, by simp, by simp, rfl⟩
  | cons b l ih =>
    intro v f1 o1 hnf hout hhd hh2 hlt hroom hrun
    simp only [frun] at hrun
    cases hb : ndp.option_fixed.Fields.byte v.option_fields v.option b v.sending with
    | ret pair =>
      obtain ⟨r, f⟩ := pair
      rw [hb, bind_ok] at hrun
      cases r with
      | Err e => simp at hrun
      | Ok r1 =>
        obtain ⟨t, c, ht, hc, hbyte⟩ := byte_body_mid inst v b r1 f hnf hout hhd hh2
          (by simp at hlt; omega) (by simp at hroom; omega) hb
        obtain ⟨t2, c2, ht2, hc2, hfeed⟩ := ih (afterBody v b t c (r1.getD v.option) f) f1 o1
          hnf hout hhd (by simp [afterBody, counted]; omega)
          (by simp [afterBody, counted] at *; omega) (by simp [afterBody, counted] at *; omega)
          hrun
        refine ⟨t2, c2, by simp [afterBody, counted] at ht2; simp; omega,
          by simp [afterBody, counted] at hc2; simp; omega, ?_⟩
        rw [feed_cons, hbyte, bind_ok, hfeed]
        rfl
    | vis e k => rw [hb] at hrun; simp at hrun
    | div => rw [hb] at hrun; simp at hrun

theorem body_spec (o : ndp.NdOption) : ∃ f, ndp.option_fixed.Fields.body o = ok f := by
  obtain ⟨fl, hfl, -, -⟩ := fixed_len_spec o
  unfold ndp.option_fixed.Fields.body
  rw [hfl, bind_ok]
  split <;> exact ⟨_, rfl⟩

/-- A whole option through the byte path, when its octets are all there and
the checks take it: the state `run_option` leaves. -/
theorem feed_option (s : ndp.Message R) (k u last : U8) (init : List U8)
    (started sized found o2 : ndp.NdOption) (size fl : Usize) (deliver : Bool)
    (fields : Slice U8)
    (hnf : s.done = false) (hout : s.out = none) (hhd : s.header_done = true)
    (hhave : s.option_have = 0#usize) (hroom : s.total.val + size.val ≤ MAX)
    (hstart : ndp.option_started s.envelope.source s.header k = ok (.Ok started))
    (hsized : ndp.option_sized s.sending s.header started s.total k u = ok (.Ok (sized, size)))
    (hbig : 8 ≤ size.val) (hlen : init.length + 3 = size.val)
    (hfl : ndp.option_fixed.fixed_len sized = ok fl) (hle : fl.val ≤ init.length + 1)
    (hfields : fields.val = (init ++ [last]).take fl.val)
    (hwhole : ndp.option_fixed.whole sized fields s.sending = ok (some (.Ok found)))
    (hdel : ndp.delivered inst s.receiver s.header found = ok (.Ok (o2, deliver))) :
    ∃ t : Usize, t.val = s.total.val + size.val ∧
      feed inst s (k :: u :: (init ++ [last])) = ok { s with
        sum := (k :: u :: (init ++ [last])).foldl ibyte s.sum
        total := t
        option := o2
        option_have := 0#usize
        option_size := size
        option_start := s.total
        option_fields := .Ignore
        out := if deliver then some (.Ok (.More (.Option o2))) else s.out } := by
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
  obtain ⟨t4, ht4, hl⟩ := byte_body_last inst
    { afterLength (afterKind s k t1 started) u t2 sized size f0 with
      sum := init.foldl ibyte (afterLength (afterKind s k t1 started) u t2 sized size f0).sum
      total := t3
      option_have := c3
      option := o1
      option_fields := f1 }
    last r f2 o2 deliver hnf hout hhd
    (by show 2 ≤ c3.val; omega) (by show c3.val + 1 = size.val; omega)
    (by show t3.val < MAX; omega)
    (by simpa [afterLength, afterKind, counted] using hlastb)
    (by simpa [afterLength, afterKind, counted, hr] using hdel)
  have e4 : t4.val = t3.val + 1 := ht4
  refine ⟨t4, by omega, ?_⟩
  rw [feed_cons, hk, bind_ok, feed_cons, hu, bind_ok, feed_append, hmid, bind_ok, feed_cons,
    hl, bind_ok, feed_nil]
  simp [afterLength, afterKind, counted, List.foldl_append]

/-- What `deliver_option` needs from the receiver: its role and MTU
answer. -/
def Answers (receiver : Option R) : Prop :=
  ∀ v, receiver = some v → (∃ r, inst.role v = ok r) ∧ ∃ m, inst.configured_mtu v = ok m

theorem deliver_option_total (header : ndp.Header) (option : ndp.NdOption) (role : ndp.Role)
    (mtu : Option U32) : ∃ b, ndp.deliver_option header option role mtu = ok b := by
  obtain ⟨t, ht, -⟩ := LinkNdOptions.option_type_spec option
  unfold ndp.deliver_option
  rw [ht, bind_ok, LinkNdOptions.uses_option_spec, bind_ok]
  split
  · cases option with
    | PrefixInformation info =>
      obtain ⟨e, he⟩ := LinkNdDerived.role_eq role .Host |>.imp fun _ h => h.1
      obtain ⟨v, hv, -⟩ := Library.ok_of_spec (U128.ShiftRight_IScalar_spec info.prefix
        (118#i32 : I32) (by decide) (by decide))
      simp only [he, hv, bind_ok]
      split <;> exact ⟨_, rfl⟩
    | Mtu m =>
      obtain ⟨e, he⟩ := LinkNdDerived.role_eq role .Host |>.imp fun _ h => h.1
      cases mtu <;> simp only [he, bind_ok, core.option.Option.unwrap_or, lift] <;>
        split <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem delivered_total (receiver : Option R) (hans : Answers inst receiver)
    (header : ndp.Header) (o : ndp.NdOption) :
    ∃ r, ndp.delivered inst receiver header o = ok r := by
  unfold ndp.delivered
  cases hr : receiver with
  | none => exact ⟨_, rfl⟩
  | some v =>
    obtain ⟨⟨role, hrole⟩, ⟨m, hm⟩⟩ := hans v hr
    obtain ⟨res, hres⟩ := LinkNdPrefix.received_option_total header o
    simp only [hres, bind_ok]
    cases res with
    | Err e => exact ⟨.Err e, by simp⟩
    | Ok o1 =>
      obtain ⟨b, hb⟩ := deliver_option_total header o1 role m
      exact ⟨.Ok (o1, b), by simp [hrole, hm, hb]⟩

theorem option_started_total (src : U128) (h : ndp.Header) (k : U8) :
    ∃ r, ndp.option_started src h k = ok r := by
  unfold ndp.option_started
  split
  · cases h <;> simp only [bind_ok] <;> split <;> exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

theorem option_sized_total (snd : Bool) (h : ndp.Header) (o : ndp.NdOption) (start : Usize)
    (k u : U8) : ∃ r, ndp.option_sized snd h o start k u = ok r := by
  unfold ndp.option_sized
  cases hm : Usize.checked_mul (core.convert.num.FromUsizeU8.from u) 8#usize with
  | none =>
    cases snd <;> simp [hm, LinkNdOptions.option_shape_spec, LinkNdOptions.receive_option_spec,
      lift, core.option.Option.ok_or] <;> split_ifs <;> simp
  | some m =>
    cases ha : Usize.checked_add start m <;>
    cases ha8 : Usize.checked_add start 8#usize <;>
    cases ha2 : Usize.checked_add start 2#usize <;>
    cases snd <;> cases o <;>
    simp [hm, ha, LinkNdOptions.option_shape_spec, LinkNdOptions.receive_option_spec,
      lift, core.option.Option.ok_or] <;> split_ifs <;> simp

/-! ### The fixed-field reads of the option bodies return -/

theorem prefix_total (wire : ndp.option_fixed.PrefixBody) (snd : Bool) :
    ∃ r, ndp.option_fixed.prefix wire snd = ok r := by
  unfold ndp.option_fixed.prefix
  obtain ⟨r, hr⟩ := LinkNdSender.sent_prefix_total wire
  cases snd
  · simp [lift, Pz.u32_get]
  · cases r <;> simp [hr, lift, Pz.u32_get]

theorem mtu_total (wire : ndp.option_fixed.MtuBody) (snd : Bool) :
    ∃ r, ndp.option_fixed.mtu wire snd = ok r := by
  unfold ndp.option_fixed.mtu
  cases snd <;> simp only [Pz.u16_get, Pz.u32_get, bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    (try split_ifs) <;> exact ⟨_, rfl⟩

theorem redirect_total (wire : ndp.option_fixed.RedirectBody) (snd : Bool) :
    ∃ r, ndp.option_fixed.redirect wire snd = ok r := by
  unfold ndp.option_fixed.redirect
  cases snd <;> simp only [Pz.u16_get, Pz.u32_get, bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    (try split_ifs) <;> exact ⟨_, rfl⟩

/-- `whole` returns on every body. -/
theorem option_whole_returns (o : ndp.NdOption) (body : Slice U8) (snd : Bool) :
    ∃ r, ndp.option_fixed.whole o body snd = ok r := by
  unfold ndp.option_fixed.whole
  cases o with
  | SourceLinkLayer a =>
    simp only [ndp.option_fixed.LinkBody.read_from_prefix_eq, bind_ok]
    split
    · rename_i q _
      obtain ⟨w, d⟩ := q
      simp [ndp.option_fixed.link]
    · simp
  | TargetLinkLayer a =>
    simp only [ndp.option_fixed.LinkBody.read_from_prefix_eq, bind_ok]
    split
    · rename_i q _
      obtain ⟨w, d⟩ := q
      simp [ndp.option_fixed.link]
    · simp
  | PrefixInformation p =>
    simp only [ndp.option_fixed.PrefixBody.read_from_prefix_eq, bind_ok]
    split
    · rename_i q _
      obtain ⟨w, d⟩ := q
      obtain ⟨r2, hr2⟩ := prefix_total w snd
      simp [hr2]
    · simp
  | RedirectedHeader sp =>
    simp only [ndp.option_fixed.RedirectBody.read_from_prefix_eq, bind_ok]
    split
    · rename_i q _
      obtain ⟨w, d⟩ := q
      obtain ⟨r2, hr2⟩ := redirect_total w snd
      rcases r2 with _ | _ <;> simp [hr2]
    · simp
  | Mtu m =>
    simp only [ndp.option_fixed.MtuBody.read_from_prefix_eq, bind_ok]
    split
    · rename_i q _
      obtain ⟨w, d⟩ := q
      obtain ⟨r2, hr2⟩ := mtu_total w snd
      simp [hr2]
    · simp
  | Unknown k sp => exact ⟨_, rfl⟩

/-- What the run loop needs of the state a step leaves. -/
def Continues (s u : ndp.Message R) : Prop :=
  u.done = false ∧ u.receiver = s.receiver ∧
    (u.out.isSome = true ∨
      (u.out = none ∧ u.header_done = true ∧ u.option_have = 0#usize))

/-- `run_option` takes nothing, or exactly the octets of one option that the
byte path takes to read it and that the checks accept, and leaves the same
state. -/
theorem run_option_spec (s : ndp.Message R) (bytes : Slice U8)
    (hans : Answers inst s.receiver)
    (hnf : s.done = false) (hout : s.out = none) (hhd : s.header_done = true)
    (hhave : s.option_have = 0#usize) :
    ∃ o u, ndp.Message.run_option inst s bytes = ok (o, u) ∧ (o = none → u = s) ∧
      ∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok u ∧ Continues s u := by
  have none_case : ndp.Message.run_option inst s bytes = ok (none, s) →
      ∃ o u, ndp.Message.run_option inst s bytes = ok (o, u) ∧ (o = none → u = s) ∧
      ∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok u ∧ Continues s u :=
    fun h => ⟨none, s, h, fun _ => rfl, by simp⟩
  by_cases hshort : bytes.val.length < 2
  · apply none_case
    have : Slice.len bytes < 2#usize := by scalar_tac
    simp [ndp.Message.run_option, this]
  have hlong : ¬ (Slice.len bytes < 2#usize) := by scalar_tac
  obtain ⟨k, u, rest, hb⟩ : ∃ k u rest, bytes.val = k :: u :: rest := by
    match h : bytes.val with
    | [] => simp [h] at hshort
    | [_] => simp [h] at hshort
    | k :: u :: rest => exact ⟨k, u, rest, rfl⟩
  have hk : Slice.index_usize bytes 0#usize = ok k := by simp [Slice.index_usize, hb]
  have hu : Slice.index_usize bytes 1#usize = ok u := by simp [Slice.index_usize, hb]
  obtain ⟨rs, hst⟩ := option_started_total s.envelope.source s.header k
  rcases rs with started | e
  swap
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst]
  obtain ⟨rz, hsz⟩ := option_sized_total s.sending s.header started s.total k u
  rcases rz with ⟨sized, size⟩ | e
  swap
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz]
  by_cases hsmall : size.val < 8
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall]
  have hbig : 8 ≤ size.val := by omega
  cases hadd : Usize.checked_add s.total size with
  | none =>
    apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall, lift, hadd]
  | some total =>
  have htotal := checked_add_some _ _ _ hadd
  have hr : U32.rMax = MAX := rfl
  by_cases hmax : MAX < total.val
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall, lift, hadd, max_message, hr, hmax]
  have hfits : total.val ≤ MAX := by omega
  by_cases hlen : bytes.val.length < size.val
  · apply none_case
    have : ¬ (size ≤ bytes.length) := by scalar_tac
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall, lift, hadd, max_message, hr,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, this]
  have hlen' : size.val ≤ bytes.val.length := by omega
  obtain ⟨whole, hwv⟩ : ∃ w : Slice U8, w.val = bytes.val.take size.val :=
    ⟨Slice.from (bytes.val.take size.val) (by have := bytes.property; simp),
      Slice.from_val _ _⟩
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
      { «end» := size } = ok (some whole) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      show size ≤ bytes.length by scalar_tac, ↓reduceIte]
    congr 2
    apply Slice.ext
    simp [hwv, List.slice]
  have hb2 : bytes.val.take size.val = k :: u :: (rest.take (size.val - 2)) := by
    rw [hb]
    obtain ⟨m, hm⟩ : ∃ m, size.val = m + 2 := ⟨size.val - 2, by omega⟩
    rw [hm]
    simp
  obtain ⟨body, hbv⟩ : ∃ b : Slice U8, b.val = rest.take (size.val - 2) :=
    ⟨Slice.from (rest.take (size.val - 2)) (by
      have := bytes.property; simp [hb] at this ⊢; omega), Slice.from_val _ _⟩
  have hbl : body.val.length = size.val - 2 := by
    rw [hbv]
    have : rest.length + 2 = bytes.val.length := by simp [hb]
    simp; omega
  have hget2 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) whole
      { start := 2#usize } = ok (some body) := by
    have h2 : (2#usize : Usize) ≤ whole.length := by
      show 2 ≤ whole.val.length
      rw [hwv]; simp; omega
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, h2,
      ↓reduceIte]
    congr 2
    apply Slice.ext
    simp [Slice.drop, hwv, hbv, hb2]
  obtain ⟨fl, hfl, h30, -⟩ := fixed_len_spec sized
  by_cases hfit : size.val - 2 < fl.val
  · apply none_case
    have hnone : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) body
        { «end» := fl } = ok none := by
      have : ¬ (fl ≤ body.length) := by
        intro h; have : fl.val ≤ body.val.length := h; omega
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, this]
    have hbigv : ¬ (size.val < 8) := by omega
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
      hfl, hnone]
  have hfit' : fl.val ≤ size.val - 2 := by omega
  obtain ⟨fields, hfv⟩ : ∃ f : Slice U8, f.val = body.val.take fl.val :=
    ⟨Slice.from (body.val.take fl.val) (by simp), Slice.from_val _ _⟩
  have hget3 : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) body
      { «end» := fl } = ok (some fields) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      show fl ≤ body.length by (show fl.val ≤ body.val.length; omega), ↓reduceIte]
    congr 2
    apply Slice.ext
    simp [hfv, List.slice]
  have hbigv : ¬ (size.val < 8) := by omega
  obtain ⟨ow, how⟩ := option_whole_returns sized fields s.sending
  rcases ow with _ | (found | e)
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
      hfl, hget3, how]
  swap
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
      hfl, hget3, how]
  obtain ⟨rd, hrd⟩ := delivered_total inst s.receiver hans s.header found
  rcases rd with ⟨o2, deliver⟩ | e
  swap
  · apply none_case
    simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
      hfl, hget3, how, ndp.Message.delivered, hrd]
  obtain ⟨cnt, hrun⟩ := LinkNdChecksum.run_ok s.sum whole
  rw [hwv] at hrun
  let final : ndp.Message R := { s with
    sum := (bytes.val.take size.val).foldl ibyte s.sum
    total := total
    option := o2
    option_have := 0#usize
    option_size := size
    option_start := s.total
    option_fields := .Ignore
    out := if deliver then some (.Ok (.More (.Option o2))) else s.out }
  refine ⟨some size, final, ?_, by simp, ?_⟩
  · cases deliver <;>
      simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hfits, hget, hget2,
        hfl, hget3, how, ndp.Message.delivered, hrd, hrun, final, hout]
  rintro n ⟨⟩
  refine ⟨by omega, hlen', ?_, ?_⟩
  · -- the octets of the option, as the byte path takes them
    have h1 := take_snoc body.val (size.val - 3) (by omega)
    rw [show size.val - 3 + 1 = size.val - 2 by omega, List.take_of_length_le (by omega)] at h1
    have hsplit : bytes.val.take size.val =
        k :: u :: ((body.val.take (size.val - 3)) ++ [body.val.getD (size.val - 3) 0#u8]) := by
      rw [hb2, ← h1, hbv]
    have hinit : (body.val.take (size.val - 3)).length + 3 = size.val := by
      simp; omega
    have hfields : fields.val =
        ((body.val.take (size.val - 3)) ++ [body.val.getD (size.val - 3) 0#u8]).take fl.val := by
      rw [← h1, hfv]
    obtain ⟨t, ht, hfeed⟩ := feed_option inst s k u (body.val.getD (size.val - 3) 0#u8)
      (body.val.take (size.val - 3)) started sized found o2 size fl deliver fields
      hnf hout hhd hhave (by omega) hst hsz hbig hinit hfl (by simp; omega) hfields how hrd
    rw [hsplit, hfeed]
    have htt : t = total := UScalar.eq_of_val_eq (by omega)
    subst htt
    rw [← hsplit]
  · refine ⟨hnf, rfl, ?_⟩
    cases deliver
    · exact Or.inr ⟨by simp [final, hout], by simp [final, hhd], rfl⟩
    · exact Or.inl (by simp [final])

/-! ## The run loop -/

theorem take_add_drop (l : List U8) (a n : Nat) :
    l.take (a + n) = l.take a ++ (l.drop a).take n := by
  rw [List.take_add]

/-- The loop of `run`: from any state the byte path reaches on a prefix of
`bytes`, it stops after a longer prefix, and leaves the state the byte
path reaches on it. -/
theorem loop_spec (rx : Link.Nd.Receiver) (s : ndp.Message R) (bytes : Slice U8)
    (hrx : ∀ v, s.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx)
    (hans : Answers inst s.receiver) :
    ∀ (m : Nat) (u : ndp.Message R) (taken : Usize), bytes.val.length - taken.val = m →
      taken.val ≤ bytes.val.length → feed inst s (bytes.val.take taken.val) = ok u →
      u.receiver = s.receiver →
      ∃ n t, ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u bytes taken =
        ok (n, t) ∧ taken.val ≤ n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro u taken hm hle hfeed hrec
  rw [ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop]
  rw [full_spec]
  cases hfull : (u.done || u.out.isSome)
  swap
  · exact ⟨taken, u, by simp, le_refl _, hle, hfeed⟩
  have hnf : u.done = false := by simp at hfull; exact hfull.1
  have hout : u.out = none := by
    simp at hfull
    cases h : u.out with
    | none => rfl
    | some x => simp [h] at hfull
  have hrest : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
      { start := taken } =
      ok (some (bytes.drop taken)) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      show taken ≤ bytes.length by (show taken.val ≤ bytes.val.length; exact hle)]
  have hdrop : (bytes.drop taken).val = bytes.val.drop taken.val := by simp [Slice.drop]
  -- after a step that takes `size` octets
  have next : ∀ (size : Usize) (u' : ndp.Message R), 0 < size.val →
      size.val ≤ (bytes.drop taken).val.length →
      feed inst u ((bytes.drop taken).val.take size.val) = ok u' → u'.receiver = s.receiver →
      ∃ t1 : Usize, taken + size = ok t1 ∧ ∃ n t,
        ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u' bytes t1 = ok (n, t) ∧
        taken.val ≤ n.val ∧ n.val ≤ bytes.val.length ∧
        feed inst s (bytes.val.take n.val) = ok t := by
    intro size u' hpos hlen hf hr
    rw [hdrop] at hlen hf
    simp at hlen
    obtain ⟨t1, ht1, hv⟩ := Library.ok_of_spec (UScalar.add_spec (x := taken) (y := size)
      (by have := bytes.property; scalar_tac))
    have hfeed1 : feed inst s (bytes.val.take t1.val) = ok u' := by
      rw [hv, take_add_drop, feed_append, hfeed, bind_ok, hf]
    obtain ⟨n, t, hrun, hn1, hn2, hn3⟩ := ih (bytes.val.length - t1.val) (by omega) u' t1 rfl
      (by omega) hfeed1 hr
    exact ⟨t1, ht1, n, t, hrun, by omega, hn2, hn3⟩
  by_cases hhd : u.header_done
  · by_cases hhave : u.option_have = 0#usize
    · obtain ⟨o, u', hro, hnone, hsome⟩ :=
        run_option_spec inst u (bytes.drop taken) (hrec ▸ hans) hnf hout hhd hhave
      cases o with
      | none =>
        have hu := hnone rfl
        subst hu
        exact ⟨taken, u', by simp [hrest, hhd, hhave, hro], le_refl _, hle, hfeed⟩
      | some size =>
        obtain ⟨hpos, hlen, hf, ⟨-, hr, -⟩⟩ := hsome size rfl
        obtain ⟨t1, ht1, n, t, hrun, h1, h2, h3⟩ := next size u' hpos hlen hf (hr.trans hrec)
        exact ⟨n, t, by simp [hrest, hhd, hhave, hro, ht1, hrun], h1, h2, h3⟩
    · exact ⟨taken, u, by simp [hrest, hhd, hhave], le_refl _, hle, hfeed⟩
  · have hhd' : u.header_done = false := by simpa using hhd
    cases hfix : u.fixed with
    | Start =>
      obtain ⟨o, u', hro, hnone, hsome⟩ := run_header_spec inst rx u (bytes.drop taken)
        (hrec ▸ hrx) hnf hout hhd' hfix
      cases o with
      | none =>
        have hu' := hnone rfl
        subst hu'
        exact ⟨taken, u', by simp [hrest, hhd', hro, ndp.fixed.Fixed.is_start], le_refl _, hle, hfeed⟩
      | some size =>
        obtain ⟨hpos, hlen, hf, -, hr⟩ := hsome size rfl
        obtain ⟨t1, ht1, n, t, hrun, h1, h2, h3⟩ := next size u' hpos hlen hf (hr.trans hrec)
        exact ⟨n, t, by simp [hrest, hhd', hro, ht1, hrun, ndp.fixed.Fixed.is_start], h1, h2, h3⟩
    | Body a arr =>
      exact ⟨taken, u, by simp [hrest, hhd', ndp.fixed.Fixed.is_start], le_refl _, hle, hfeed⟩

/-- `Message::run` is the byte path: it takes a prefix of `bytes`, and the
state it leaves is the state `Bytewise::byte` leaves taking that prefix one
octet at a time, for a receiver whose methods answer (`ReceiverCalls`, and
its configured MTU). -/
theorem run_spec (rx : Link.Nd.Receiver) (s : ndp.Message R) (bytes : Slice U8)
    (hrx : ∀ v, s.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx)
    (hans : Answers inst s.receiver) :
    ∃ n t, ndp.Message.Insts.Fictionet_codecParseBytewise.run inst s bytes = ok (n, t) ∧
      n.val ≤ bytes.val.length ∧ feed inst s (bytes.val.take n.val) = ok t := by
  obtain ⟨n, t, h, -, h2, h3⟩ := loop_spec inst rx s bytes hrx hans _ s 0#usize rfl
    (by simp) (by simp [feed]) rfl
  exact ⟨n, t, h, h2, h3⟩

end

end LinkNdRun
