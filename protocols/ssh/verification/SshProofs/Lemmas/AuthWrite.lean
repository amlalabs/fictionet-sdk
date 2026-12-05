import SshProofs.Lemmas.RfcWrite

/-! # The user authentication message writer against the RFC spec

`ssh.authentication.Message.write` (RFC 4252 sections 5 and 5.1,
`protocols/ssh/src/ssh/authentication.rs`) against `encodeMsg`,
`Msg.SendValid` and `MaySendIn` of the RFC spec (`rfc/ssh`). A failure
report and a success are written as `encodeMsg` of the message, one the
server may send; a request is written as its user name, service name and
method name strings, each of its kind, then its method's octets. When the
writer fails, the message breaks a sender rule, makes more than a payload,
does not fit in `out`, or has a span outside `input` or a name-list span
that does not hold its list. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshAuthWrite

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshMessageWriters
open SshRfcMessages SshRfcWrite

theorem nm_none : nm "none" = [110, 111, 110, 101] := by decide

theorem oct_is (b : U8) (k : U8) : (oct b = oct k) ↔ b = k := oct_eq_iff b k

theorem getElem_idx {l : List U8} {i j : Nat} (h : i = j) (hi : i < l.length) :
    l[i] = l[j]'(h ▸ hi) := by
  subst h
  rfl

/-- `names_none` tells whether the octets from `s` to `e` are `none`. -/
theorem names_none_spec (names : Slice U8) (s e : Usize) (hs : s.val ≤ e.val)
    (he : e.val ≤ names.length) :
    ssh.authentication.names_none names s e ⦃ b =>
      b = decide (((octs names.val).drop s.val).take (e.val - s.val) = nm "none") ⦄ := by
  unfold ssh.authentication.names_none
  have hl : names.val.length = names.length := rfl
  step as ⟨d, hd⟩
  by_cases h4 : e.val - s.val = 4
  · have hd4 : d = 4#usize := UScalar.eq_of_val_eq (by rw [hd]; scalar_tac)
    have hb : (d != 4#usize) = false := by simp [hd4]
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hT : ((octs names.val).drop s.val).take (e.val - s.val) =
        [oct names.val[s.val], oct names.val[s.val + 1], oct names.val[s.val + 2],
          oct names.val[s.val + 3]] := by
      rw [h4, drop_cons4 names.val s.val (by omega)]
      rfl
    rw [hT, nm_none]
    have l4 : ∀ x0 x1 x2 x3 : U8, ([oct x0, oct x1, oct x2, oct x3] = [110, 111, 110, 101]) ↔
        (x0 = 110#u8 ∧ x1 = 111#u8 ∧ x2 = 110#u8 ∧ x3 = 101#u8) := by
      intro x0 x1 x2 x3
      simp only [List.cons.injEq, and_true]
      rw [show (110 : UInt8) = oct 110#u8 from rfl, show (111 : UInt8) = oct 111#u8 from rfl,
        show (101 : UInt8) = oct 101#u8 from rfl, oct_is, oct_is, oct_is, oct_is]
    simp only [l4]
    step as ⟨b0, hb0⟩
    by_cases c0 : b0 = 110#u8
    · rw [show (b0 != 110#u8) = false by simp [c0]]
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨s1, hs1⟩
      step as ⟨b1, hb1⟩
      have hb1' : b1 = names.val[s.val + 1]'(by omega) := hb1.trans (getElem_idx hs1 _)
      by_cases c1 : b1 = 111#u8
      · rw [show (b1 != 111#u8) = false by simp [c1]]
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨s2, hs2⟩
        step as ⟨b2, hb2⟩
        have hb2' : b2 = names.val[s.val + 2]'(by omega) := hb2.trans (getElem_idx hs2 _)
        by_cases c2 : b2 = 110#u8
        · rw [show (b2 != 110#u8) = false by simp [c2]]
          simp only [Bool.false_eq_true, ↓reduceIte]
          step as ⟨s3, hs3⟩
          step as ⟨b3, hb3⟩
          have hb3' : b3 = names.val[s.val + 3]'(by omega) := hb3.trans (getElem_idx hs3 _)
          try simp only [WP.spec_ok]
          have hiff : b3 = 101#u8 ↔ (names.val[s.val]'(by omega) = 110#u8 ∧
              names.val[s.val + 1]'(by omega) = 111#u8 ∧ names.val[s.val + 2]'(by omega) = 110#u8 ∧
              names.val[s.val + 3]'(by omega) = 101#u8) := by
            rw [← hb0, ← hb1', ← hb2', ← hb3']
            exact ⟨fun h => ⟨c0, c1, c2, h⟩, fun h => h.2.2.2⟩
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          exact hiff
        · rw [show (b2 != 110#u8) = true by simp [c2]]
          simp only [↓reduceIte]
          try simp only [WP.spec_ok]
          rw [eq_comm, decide_eq_false_iff_not, ← hb2']
          exact fun h => c2 h.2.2.1
      · rw [show (b1 != 111#u8) = true by simp [c1]]
        simp only [↓reduceIte]
        try simp only [WP.spec_ok]
        rw [eq_comm, decide_eq_false_iff_not, ← hb1']
        exact fun h => c1 h.2.1
    · rw [show (b0 != 110#u8) = true by simp [c0]]
      simp only [↓reduceIte]
      try simp only [WP.spec_ok]
      rw [eq_comm, decide_eq_false_iff_not, ← hb0]
      exact fun h => c0 h.1
  · have hb : (d != 4#usize) = true := by
      have : d ≠ 4#usize := fun e => h4 (by rw [← hd, e]; rfl)
      simpa using this
    simp only [hb, ↓reduceIte, WP.spec_ok]
    symm
    simp only [decide_eq_false_iff_not]
    intro h
    have := congrArg List.length h
    rw [nm_none, List.length_take, List.length_drop, octs_length] at this
    simp only [List.length_cons, List.length_nil] at this
    omega

/-- The loop of `lists_none` tells whether the name-list from `start`
lists `none`, the octets from `start` to `at` holding no comma. -/
theorem lists_none_loop_spec (names : Slice U8) (start a : Usize) (X : Bytes)
    (hs : start.val ≤ a.val) (ha : a.val ≤ names.length)
    (hX : (octs names.val).drop start.val = X ++ (octs names.val).drop a.val)
    (hXl : X.length = a.val - start.val) (h44 : (44 : UInt8) ∉ X) :
    ssh.authentication.lists_none_loop names start a ⦃ b =>
      b = decide (nm "none" ∈ splitOnByte 44 ((octs names.val).drop start.val)) ⦄ := by
  have hl : names.val.length = names.length := rfl
  have hol : (octs names.val).length = names.length := by simp [octs_length, Slice.length]
  generalize hk : names.length - a.val = k
  induction k using Nat.strong_induction_on generalizing start a X with
  | _ k ih =>
  have hX' : ((octs names.val).drop start.val).take (a.val - start.val) = X := by
    rw [hX]; exact List.take_left' hXl
  rw [ssh.authentication.lists_none_loop]
  split
  · rename_i hend
    have hend' : a.val = names.length := by
      have := congrArg UScalar.val hend
      simpa using this
    apply WP.spec_mono (names_none_spec names start a hs ha)
    intro b hb
    rw [hb, hX']
    rw [hX, List.drop_eq_nil_of_le (by omega), List.append_nil, splitOnByte_noSep 44 X h44]
    simp [eq_comm]
  · rename_i hend
    have hlt : a.val < names.length := by
      have : a.val ≠ names.length := fun e => hend (UScalar.eq_of_val_eq (by simpa using e))
      omega
    step as ⟨c, hc⟩
    have hdi := drop_index names.val a.val (by omega)
    split
    · rename_i hcomma
      have hc44 : oct names.val[a.val] = 44 := by rw [← hc, hcomma]; rfl
      rw [hc44] at hdi
      have hsplit : splitOnByte 44 ((octs names.val).drop start.val) =
          X :: splitOnByte 44 ((octs names.val).drop (a.val + 1)) := by
        rw [hX, hdi]
        exact splitOnByte_sep 44 X _ h44
      apply WP.spec_bind (names_none_spec names start a hs ha)
      intro b hb
      rw [hX'] at hb
      by_cases hn : X = nm "none"
      · rw [hb, decide_eq_true hn]
        simp only [↓reduceIte, WP.spec_ok]
        rw [hsplit, hn]
        simp
      · rw [hb, decide_eq_false hn]
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨s1, hs1⟩
        apply WP.spec_mono (ih (names.length - s1.val) (by omega) s1 s1 [] (le_refl _) (by omega)
          (by simp) (by simp) (by simp) (by simp))
        intro r hr
        rw [hr, hsplit, show s1.val = a.val + 1 by omega]
        simp [List.mem_cons, Ne.symm hn]
    · rename_i hcomma
      have hc44 : oct names.val[a.val] ≠ 44 := by
        intro e
        apply hcomma
        rw [hc]
        exact (oct_is _ 44#u8).mp (by rw [e]; rfl)
      step as ⟨a1, ha1⟩
      apply WP.spec_mono (ih (names.length - a1.val) (by omega) start a1 (X ++ [oct names.val[a.val]])
        (by omega) (by omega)
        (by rw [hX, hdi, show a1.val = a.val + 1 by omega]; simp)
        (by simp [hXl]; omega)
        (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h44, fun e => hc44 e.symm⟩)
        rfl)
      intro r hr
      exact hr

theorem lists_none_spec (names : Slice U8) :
    ssh.authentication.lists_none names ⦃ b =>
      b = decide (nm "none" ∈ splitOnByte 44 (octs names.val)) ⦄ := by
  unfold ssh.authentication.lists_none
  have h := lists_none_loop_spec names 0#usize 0#usize [] (le_refl _) (by simp) (by simp)
    (by simp) (by simp)
  simpa using h

/-! ## The writers -/

/-- The list a name-list that `check_names` accepts splits into. -/
theorem names_getD (d : Bytes) (hc : contentRule .Names d = true) :
    (splitNameList d).getD [] = if d = [] then [] else splitOnByte 44 d := by
  by_cases hd : d = []
  · subst hd
    rfl
  · rw [ite_neg' hd]
    have hs := getD_some _ (nm_listName d hc) []
    have he : d.isEmpty = false := by cases d <;> simp_all
    unfold splitNameList at hs ⊢
    rw [he] at hs ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    split_ifs at hs ⊢ with h
    rfl

/-- What `Failure::write` gives. -/
def FailWrote (input : Slice U8) (f : ssh.authentication.Failure) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input f.methods ∧ contentRule .Names (spb input.val f.methods) = true ∧
      nm "none" ∉ splitOnByte 44 (spb input.val f.methods) ∧ (spb input.val f.methods).length ≤ 32768 ∧
      Wrote out a (encStr (spb input.val f.methods) ++ encBool (oct f.partial.value != 0)) n out'
  | .Err _, _ => ¬ (SpanIn input f.methods ∧ contentRule .Names (spb input.val f.methods) = true ∧
      nm "none" ∉ splitOnByte 44 (spb input.val f.methods) ∧ (spb input.val f.methods).length ≤ 32768 ∧
      a.val + 5 + (spb input.val f.methods).length ≤ out.length)

theorem failure_write_spec (f : ssh.authentication.Failure) (input out : Slice U8) (a : Usize) :
    ssh.authentication.Failure.write f input out a ⦃ r out' => FailWrote input f out a r out' ⦄ := by
  unfold ssh.authentication.Failure.write
  apply WP.spec_bind (part_spec input f.methods)
  intro r h
  rcases r with d | e <;> simp only at h
  · obtain ⟨h1, h2, hd⟩ := h
    have hspb : octs d.val = (spb input.val f.methods) := by rw [hd]; rfl
    tryok
    apply WP.spec_bind (lists_none_spec d)
    intro b hb
    rw [hspb] at hb
    by_cases hn : nm "none" ∈ splitOnByte 44 (spb input.val f.methods)
    · rw [hb, decide_eq_true hn]
      simp only [↓reduceIte, WP.spec_ok, WP.uncurry'_pair, FailWrote]
      rintro ⟨-, -, hn', -⟩
      exact hn' hn
    · rw [hb, decide_eq_false hn]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (put_field_spec input f.methods out a .Names)
      rintro ⟨r1, o1⟩ h1'
      simp only [WP.uncurry'_pair] at h1'
      simp only [uncurry_apply_pair]
      rcases r1 with n1 | e1
      · obtain ⟨s1, s1', w1, l1, c1⟩ := h1'
        tryok
        apply WP.spec_mono (boolean_write_spec f.partial o1 n1)
        rintro ⟨r2, o2⟩ h2
        simp only [WP.uncurry'_pair] at h2 ⊢
        rcases r2 with n2 | e2
        · exact ⟨⟨s1, s1'⟩, c1, hn, by simpa [climit] using l1, wrote_trans w1 h2⟩
        · rintro ⟨-, -, -, -, hr⟩
          obtain ⟨-, -, hlt⟩ := h2
          obtain ⟨hn1, -, hol, -⟩ := w1
          simp only [encStr_length] at hn1
          omega
      · tryerr
        simp only [WP.uncurry'_pair, FailWrote]
        rintro ⟨sp, c, -, hl, hr⟩
        exact h1' ⟨sp.1, sp.2, by simpa [climit] using hl, c, by omega⟩
  · obtain ⟨-, hbad⟩ := h
    tryerr
    simp only [WP.uncurry'_pair, FailWrote]
    rintro ⟨sp, -⟩
    exact hbad sp

theorem fits4_eq (k : Nat) (x : Usize) (hx : x.val = k) (hk : k ≤ 32) (l1 l2 l3 l4 : Usize) :
    (core.num.Usize.saturating_add (core.num.Usize.saturating_add (core.num.Usize.saturating_add
      (core.num.Usize.saturating_add l1 l2) l3) l4) x).val ≤ 32768 ↔
      l1.val + l2.val + l3.val + l4.val + k ≤ 32768 := by
  simp only [core.num.Usize.saturating_add_val_eq]
  have := usize_max_ge
  omega

/-- What `Request::write` gives. -/
def ReqWrote (input : Slice U8) (q : ssh.authentication.Request) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input q.user ∧ SpanIn input q.service ∧ SpanIn input q.method ∧
      SpanIn input q.data ∧ validUtf8 (spb input.val q.user) = true ∧ validAlgName (spb input.val q.service) = true ∧
      validAlgName (spb input.val q.method) = true ∧ 13 + (spb input.val q.user).length + (spb input.val q.service).length + (spb input.val q.method).length + (spb input.val q.data).length ≤ 32768 ∧
      Wrote out a (encStr (spb input.val q.user) ++ encStr (spb input.val q.service) ++ encStr (spb input.val q.method) ++ (spb input.val q.data)) n out'
  | .Err _, _ => ¬ (SpanIn input q.user ∧ SpanIn input q.service ∧ SpanIn input q.method ∧
      SpanIn input q.data ∧ validUtf8 (spb input.val q.user) = true ∧ validAlgName (spb input.val q.service) = true ∧
      validAlgName (spb input.val q.method) = true ∧ 13 + (spb input.val q.user).length + (spb input.val q.service).length + (spb input.val q.method).length + (spb input.val q.data).length ≤ 32768 ∧
      a.val + 12 + (spb input.val q.user).length + (spb input.val q.service).length + (spb input.val q.method).length + (spb input.val q.data).length ≤ out.length)

theorem request_write_spec (q : ssh.authentication.Request) (input out : Slice U8) (a : Usize) :
    ssh.authentication.Request.write q input out a ⦃ r out' => ReqWrote input q out a r out' ⦄ := by
  unfold ssh.authentication.Request.write ssh.authentication.Request.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq q.user
  obtain ⟨l2, hl2, hl2v⟩ := span_len_eq q.service
  obtain ⟨l3, hl3, hl3v⟩ := span_len_eq q.method
  obtain ⟨l4, hl4, hl4v⟩ := span_len_eq q.data
  simp only [hl1, hl2, hl3, hl4, bind_ok, lift]
  rw [fits_eq]
  by_cases hfit : l1.val + l2.val + l3.val + l4.val + 13 ≤ 32768
  · rw [ite_pos' ((fits4_eq 13 13#usize rfl (by norm_num) l1 l2 l3 l4).mpr hfit), bind_ok]
    tryok
    apply WP.spec_bind (put_field_spec input q.user out a .Utf8)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1
    simp only [uncurry_apply_pair]
    rcases r1 with n1 | e1
    · obtain ⟨s1, s1', w1, b1, c1⟩ := h1
      tryok
      apply WP.spec_bind (put_field_spec input q.service o1 n1 .Name)
      rintro ⟨r2, o2⟩ h2
      simp only [WP.uncurry'_pair] at h2
      simp only [uncurry_apply_pair]
      rcases r2 with n2 | e2
      · obtain ⟨s2, s2', w2, b2, c2⟩ := h2
        tryok
        apply WP.spec_bind (put_field_spec input q.method o2 n2 .Name)
        rintro ⟨r3, o3⟩ h3
        simp only [WP.uncurry'_pair] at h3
        simp only [uncurry_apply_pair]
        rcases r3 with n3 | e3
        · obtain ⟨s3, s3', w3, b3, c3⟩ := h3
          tryok
          apply WP.spec_bind (part_spec input q.data)
          intro r4 h4
          rcases r4 with dd | e4 <;> simp only at h4
          · obtain ⟨s4, s4', hdd⟩ := h4
            have hspb : octs dd.val = (spb input.val q.data) := by rw [hdd]; rfl
            tryok
            apply WP.spec_mono (put_spec o3 n3 dd)
            rintro ⟨r5, o5⟩ h5
            simp only [WP.uncurry'_pair] at h5 ⊢
            rcases r5 with n5 | e5
            · rw [hspb] at h5
              have W := wrote_trans (wrote_trans (wrote_trans w1 w2) w3) h5
              refine ⟨⟨s1, s1'⟩, ⟨s2, s2'⟩, ⟨s3, s3'⟩, ⟨s4, s4'⟩, c1, c2, c3, ?_, W⟩
              rw [spanIn_length ⟨s1, s1'⟩, spanIn_length ⟨s2, s2'⟩, spanIn_length ⟨s3, s3'⟩,
                spanIn_length ⟨s4, s4'⟩]
              omega
            · rintro ⟨-, -, -, sp4, -, -, -, -, hr⟩
              obtain ⟨-, -, hlt⟩ := h5
              obtain ⟨m1, -, o1l, -⟩ := w1
              obtain ⟨m2, -, o2l, -⟩ := w2
              obtain ⟨m3, -, o3l, -⟩ := w3
              have : dd.length = (spb input.val q.data).length := by rw [← hspb, octs_length]
              simp only [encStr_length] at m1 m2 m3
              omega
          · obtain ⟨-, hbad⟩ := h4
            tryerr
            simp only [WP.uncurry'_pair, ReqWrote]
            rintro ⟨-, -, -, sp4, -⟩
            exact hbad sp4
        · tryerr
          simp only [WP.uncurry'_pair, ReqWrote]
          rintro ⟨-, -, sp3, -, -, -, v3, -, hr⟩
          obtain ⟨m1, -, o1l, -⟩ := w1
          obtain ⟨m2, -, o2l, -⟩ := w2
          simp only [encStr_length] at m1 m2
          exact h3 ⟨sp3.1, sp3.2, by simp only [climit]; exact validAlgName_length _ v3, v3, by omega⟩
      · tryerr
        simp only [WP.uncurry'_pair, ReqWrote]
        rintro ⟨-, sp2, -, -, -, v2, -, -, hr⟩
        obtain ⟨m1, -, o1l, -⟩ := w1
        simp only [encStr_length] at m1
        exact h2 ⟨sp2.1, sp2.2, by simp only [climit]; exact validAlgName_length _ v2, v2, by omega⟩
    · tryerr
      simp only [WP.uncurry'_pair, ReqWrote]
      rintro ⟨sp1, -, -, -, v1, -, -, hsum, hr⟩
      exact h1 ⟨sp1.1, sp1.2, by simp only [climit]; omega, v1, by omega⟩
  · rw [ite_neg' (fun h => hfit ((fits4_eq 13 13#usize rfl (by norm_num) l1 l2 l3 l4).mp h)), bind_ok]
    tryerr
    simp only [WP.uncurry'_pair, ReqWrote]
    rintro ⟨sp1, sp2, sp3, sp4, -, -, -, hsum, -⟩
    rw [spanIn_length sp1, spanIn_length sp2, spanIn_length sp3, spanIn_length sp4] at hsum
    omega

/-- What `Message::write` gives. -/
def AuthPost (m : ssh.authentication.Message) (input out : Slice U8) (a : Usize)
    (r : core.result.Result Usize ssh.Error) (out' : Slice U8) : Prop :=
  match r with
      | .Ok n => Frame out a n out' ∧
        match m with
        | .Request q => Ssh.validUtf8 (spb input.val q.user) = true ∧ Ssh.validAlgName (spb input.val q.service) = true ∧
            Ssh.validAlgName (spb input.val q.method) = true ∧
            ((octs out'.val).drop a.val).take (n.val - a.val) = [50] ++ Ssh.encStr (spb input.val q.user) ++ Ssh.encStr (spb input.val q.service) ++ Ssh.encStr (spb input.val q.method) ++ (spb input.val q.data)
        | .Failure f => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) ∧
            ∀ ctx, Ssh.MaySendIn ctx .server (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))
        | .Success => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .userauthSuccess ∧
            ∀ ctx, Ssh.MaySendIn ctx .server .userauthSuccess
      | .Err _ =>
        match m with
        | .Request q => ¬ (SpanIn input q.user ∧ SpanIn input q.service ∧ SpanIn input q.method ∧ SpanIn input q.data ∧
            Ssh.validUtf8 (spb input.val q.user) = true ∧ Ssh.validAlgName (spb input.val q.service) = true ∧ Ssh.validAlgName (spb input.val q.method) = true ∧
            13 + (spb input.val q.user).length + (spb input.val q.service).length + (spb input.val q.method).length + (spb input.val q.data).length ≤ 32768 ∧ a.val + 13 + (spb input.val q.user).length + (spb input.val q.service).length + (spb input.val q.method).length + (spb input.val q.data).length ≤ out.length)
        | .Failure f => ¬ (SpanIn input f.methods ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val f.methods)).getD []) = (spb input.val f.methods) ∧
            Ssh.Msg.SendValid (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) ∧ (Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length ≤ out.length)
        | .Success => ¬ (a.val + (Ssh.encodeMsg .userauthSuccess).length ≤ out.length)

theorem failure_ok (input : Slice U8) (f : ssh.authentication.Failure) (out o0 o1 : Slice U8)
    (a n0 n1 : Usize) (h0 : Wrote out a [oct 51#u8] n0 o0) (sp : SpanIn input f.methods)
    (c : contentRule .Names (spb input.val f.methods) = true) (hn : nm "none" ∉ splitOnByte 44 (spb input.val f.methods))
    (hl : (spb input.val f.methods).length ≤ 32768)
    (w : Wrote o0 n0 (encStr (spb input.val f.methods) ++ encBool (oct f.partial.value != 0)) n1 o1) :
    AuthPost (.Failure f) input out a (.Ok n1) o1 := by
  have W := wrote_trans h0 w
  have hg := names_getD _ c
  have hj : joinWith 44 ((Ssh.splitNameList (spb input.val f.methods)).getD []) = (spb input.val f.methods) := by
    by_cases hd : (spb input.val f.methods) = []
    · rw [hg, ite_pos' hd, hd]
      rfl
    · exact (names_split _ hd c).1
  have hv : Msg.SendValid (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) := by
    refine ⟨?_, ?_⟩
    · by_cases hd : (spb input.val f.methods) = []
      · rw [hg, ite_pos' hd]
        simp
      · exact (names_split _ hd c).2.2
    · rw [hg]
      split_ifs
      · simp
      · exact hn
  have hlen : (encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length =
      6 + (spb input.val f.methods).length := by
    simp only [encodeMsg, encNameList, hj, List.length_append, encStr_length, encBool_length,
      List.length_singleton]
    omega
  refine ⟨frame_of W, ?_, fun ctx => ⟨⟨Or.inr rfl, hv⟩, decode_encode ctx _ hv trivial (by omega)⟩⟩
  rw [wrote_bytes W]
  simp only [encodeMsg, encNameList, hj, List.append_assoc]
  rfl

theorem failure_err (input : Slice U8) (f : ssh.authentication.Failure) (out o0 o1 : Slice U8)
    (a n0 : Usize) (e : ssh.Error) (h0 : Wrote out a [oct 51#u8] n0 o0)
    (h1 : FailWrote input f o0 n0 (.Err e) o1) :
    AuthPost (.Failure f) input out a (.Err e) o1 := by
  rintro ⟨sp, hj, ⟨hv, hnone⟩, hl, hr⟩
  have hc : contentRule .Names (spb input.val f.methods) = true := by
    by_cases hL : ((Ssh.splitNameList (spb input.val f.methods)).getD []) = []
    · rw [hL] at hj
      rw [← hj]
      rfl
    · have := (names_join _ hL hv).1
      rwa [hj] at this
  have hn : nm "none" ∉ splitOnByte 44 (spb input.val f.methods) := by
    have hg := names_getD _ hc
    by_cases hd : (spb input.val f.methods) = []
    · rw [hd]
      simp [splitOnByte, nm_none]
    · rw [hg, ite_neg' hd] at hnone
      exact hnone
  have hlen : (encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length =
      6 + (spb input.val f.methods).length := by
    simp only [encodeMsg, encNameList, hj, List.length_append, encStr_length, encBool_length,
      List.length_singleton]
    omega
  obtain ⟨hn0, -, hol, -⟩ := h0
  simp only [List.length_singleton] at hn0
  exact h1 ⟨sp, hc, hn, by omega, by omega⟩

theorem w_failure (f : ssh.authentication.Failure) (input out : Slice U8) (a : Usize) :
    ssh.authentication.Message.write (.Failure f) input out a ⦃ r out' =>
      AuthPost (.Failure f) input out a r out' ⦄ := by
  simp only [ssh.authentication.Message.write]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (failure_write_spec f input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨sp, c, hn, hl, w⟩ := h1
      exact failure_ok input f out o0 o1 a n0 n1 h0 sp c hn hl w
    · exact failure_err input f out o0 o1 a n0 e1 h0 h1
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, -, -, hr⟩
    have : 1 ≤ (encodeMsg (.userauthFailure ((Ssh.splitNameList (spb input.val f.methods)).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length := by
      simp only [encodeMsg, List.length_append, List.length_singleton]
      omega
    omega

theorem w_success (input out : Slice U8) (a : Usize) :
    ssh.authentication.Message.write .Success input out a ⦃ r out' =>
      AuthPost .Success input out a r out' ⦄ := by
  simp only [ssh.authentication.Message.write]
  apply WP.spec_mono (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0 ⊢
  rcases r0 with n0 | e0
  · refine ⟨frame_of h0, ?_, fun ctx => ⟨⟨Or.inr rfl, trivial⟩,
      decode_encode ctx _ trivial trivial (by simp [encodeMsg])⟩⟩
    rw [wrote_bytes h0]
    rfl
  · obtain ⟨-, -, hlt⟩ := h0
    intro hr
    simp only [encodeMsg, List.length_singleton] at hr
    omega

theorem w_request (q : ssh.authentication.Request) (input out : Slice U8) (a : Usize) :
    ssh.authentication.Message.write (.Request q) input out a ⦃ r out' =>
      AuthPost (.Request q) input out a r out' ⦄ := by
  simp only [ssh.authentication.Message.write]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (request_write_spec q input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨-, -, -, -, c1, c2, c3, -, w⟩ := h1
      have W := wrote_trans h0 w
      refine ⟨frame_of W, c1, c2, c3, ?_⟩
      rw [wrote_bytes W]
      simp only [List.append_assoc]
      rfl
    · rintro ⟨s1, s2, s3, s4, c1, c2, c3, hsum, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [List.length_singleton] at hn
      exact h1 ⟨s1, s2, s3, s4, c1, c2, c3, hsum, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, -, -, -, -, -, -, hr⟩
    omega

theorem auth_write_spec (m : ssh.authentication.Message) (input out : Slice U8) (a : Usize) :
    ssh.authentication.Message.write m input out a ⦃ r out' => AuthPost m input out a r out' ⦄ := by
  cases m with
  | Request q => exact w_request q input out a
  | Failure f => exact w_failure f input out a
  | Success => exact w_success input out a

/-- The user authentication message writer against RFC 4252 sections 4, 5
and 5.1: when `Message::write` succeeds, it changed only the bytes from `a`
to `n` of `out`; a failure report and a success are `encodeMsg` of the
message, which the server may send in every context and which reads back as
itself, so a failure report never lists "none" ("MUST NOT be listed as
supported"); a request is its user name in UTF-8, its service and method
names, then the octets of its method. When it fails, the message breaks a
sender rule, makes more than a payload of 32768 bytes, does not fit in
`out`, or has a span outside `input` or a name-list span that does not hold
its list. -/
theorem auth_write_rfc (m : ssh.authentication.Message) (input out : Slice U8) (a : Usize) :
    ssh.authentication.Message.write m input out a ⦃ r out' =>
      match r with
      | .Ok n => (a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val) ∧
        match m with
        | .Request q => Ssh.validUtf8 ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧ Ssh.validAlgName ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
            Ssh.validAlgName ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
            ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = [50] ++ Ssh.encStr ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)) ++ Ssh.encStr ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)) ++ Ssh.encStr ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)) ++ ((input.val.slice q.data.start.val q.data.end.val).map (fun b => UInt8.ofBitVec b.bv))
        | .Failure f => ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) ∧
            ∀ ctx, Ssh.MaySendIn ctx .server (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))
        | .Success => ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .userauthSuccess ∧
            ∀ ctx, Ssh.MaySendIn ctx .server .userauthSuccess
      | .Err _ =>
        match m with
        | .Request q => ¬ ((q.user.start.val ≤ q.user.end.val ∧ q.user.end.val ≤ input.length) ∧ (q.service.start.val ≤ q.service.end.val ∧ q.service.end.val ≤ input.length) ∧ (q.method.start.val ≤ q.method.end.val ∧ q.method.end.val ≤ input.length) ∧ (q.data.start.val ≤ q.data.end.val ∧ q.data.end.val ≤ input.length) ∧
            Ssh.validUtf8 ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧ Ssh.validAlgName ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧ Ssh.validAlgName ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
            13 + ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.data.start.val q.data.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧ a.val + 13 + ((input.val.slice q.user.start.val q.user.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.service.start.val q.service.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.method.start.val q.method.end.val).map (fun b => UInt8.ofBitVec b.bv)).length + ((input.val.slice q.data.start.val q.data.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ out.length)
        | .Failure f => ¬ ((f.methods.start.val ≤ f.methods.end.val ∧ f.methods.end.val ≤ input.length) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            Ssh.Msg.SendValid (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0)) ∧ (Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.userauthFailure ((Ssh.splitNameList ((input.val.slice f.methods.start.val f.methods.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) (UInt8.ofBitVec f.partial.value.bv != 0))).length ≤ out.length)
        | .Success => ¬ (a.val + (Ssh.encodeMsg .userauthSuccess).length ≤ out.length) ⦄ :=
  auth_write_spec m input out a


end SshAuthWrite
