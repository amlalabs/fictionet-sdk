import SshProofs.Effect.Ident.Recv

/-! # Identification line writing effects (`comments_len`, `ident_line`) -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshIdent

open Ssh SshPacket SshIdentFacts


/-- The identification a call of `ident_line` names. -/
def identArgs (proto software : Slice U8) (comments : Option (Slice U8)) : Ssh.Ident :=
  ⟨octs proto.val, octs software.val, comments.map (fun t => octs t.val)⟩

/-- What `ident_line` gives: `out` keeps its length; a line it reports is
an identification that follows the sender rules, written exactly as
`identLine` at the front of `out`; and every identification that follows
them is written when `out` has room for a line of 255 bytes. -/
def LinePost (proto software : Slice U8) (comments : Option (Slice U8)) (out : Slice U8)
    (r : Option Usize) (out' : Slice U8) : Prop :=
  out'.length = out.length ∧
  (∀ n, r = some n → (identArgs proto software comments).SendValid ∧
    (octs out'.val).take n.val = Ssh.identLine (identArgs proto software comments)) ∧
  ((identArgs proto software comments).SendValid → 255 ≤ out.length → r.isSome = true)

/-- No line, for an identification that breaks a sender rule. -/
theorem line_none {proto software : Slice U8} {comments : Option (Slice U8)} {out : Slice U8}
    (h : ¬ (identArgs proto software comments).SendValid) :
    (ok (none, out) : Result (Option Usize × Slice U8)) ⦃ r out' =>
      LinePost proto software comments out r out' ⦄ := by
  simp only [WP.spec_ok, WP.uncurry']
  exact ⟨rfl, fun _ e => (by cases e), fun hv => absurd hv h⟩

/-- No line, for an `out` shorter than 255 bytes. -/
theorem line_short {proto software : Slice U8} {comments : Option (Slice U8)} {out : Slice U8}
    (h : out.length < 255) :
    (ok (none, out) : Result (Option Usize × Slice U8)) ⦃ r out' =>
      LinePost proto software comments out r out' ⦄ := by
  simp only [WP.spec_ok, WP.uncurry']
  exact ⟨rfl, fun _ e => (by cases e), fun _ h255 => absurd h255 (by omega)⟩

/-- `run` reaches the end of its slice exactly when every byte is in its
class. -/
theorem run_all {C : Type} (CI : fictionet_codec.ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (s : Slice U8) :
    ident.run CI s ⦃ n => (n.val = s.length ↔ s.val.all pc = true) ⦄ := by
  apply WP.spec_mono (run_spec CI pc hC s)
  intro n hn
  rw [hn, CodecInputProofs.cnt, ← takeWhile_length_iff]

theorem oct_eq_iff (a b : U8) : oct a = oct b ↔ a = b :=
  ⟨oct_inj, fun h => h ▸ rfl⟩

/-- The comments test of `CommentByte` is the sender rule on comments. -/
theorem comment_all_iff (t : List U8) :
    t.all (fun b => (b != 0#u8) && (b != 10#u8)) = true ↔
      (¬ (octs t).contains 0 ∧ ¬ (octs t).contains 10) := by
  have h0 : (0 : UInt8) = oct 0#u8 := rfl
  have h10 : (10 : UInt8) = oct 10#u8 := rfl
  rw [h0, h10]
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem, octs,
    List.mem_map, oct_eq_iff, exists_eq_right]
  constructor
  · intro h
    exact ⟨fun hm => (h _ hm).1 rfl, fun hm => (h _ hm).2 rfl⟩
  · intro ⟨h1, h2⟩ b hb
    exact ⟨fun e => h1 (e ▸ hb), fun e => h2 (e ▸ hb)⟩

/-- A count that is not the slice's length. -/
theorem ne_len {n : Usize} {s : Slice U8} (h : (n != Slice.len s) = true) : n.val ≠ s.length := by
  intro e
  simp only [bne_iff_ne, ne_eq] at h
  exact h (UScalar.eq_of_val_eq (by rw [e, Slice.len_val]))

/-- A count that is the slice's length. -/
theorem eq_len {n : Usize} {s : Slice U8} (h : ¬ (n != Slice.len s) = true) : n.val = s.length := by
  simp only [bne_iff_ne, ne_eq, not_not] at h
  rw [h, Slice.len_val]

/-- `comments_len`: the bytes the comments add to the line, space included,
when they hold no null character or LF and are shorter than a line. -/
theorem comments_len_spec (comments : Option (Slice U8)) :
    ident.comments_len comments ⦃ r => match comments with
      | none => r = some 0#usize
      | some t => (r.isSome = true ↔ (t.length < 255 ∧ ¬ (octs t.val).contains 0 ∧
          ¬ (octs t.val).contains 10)) ∧ ∀ n, r = some n → n.val = t.length + 1 ⦄ := by
  unfold ident.comments_len
  have hmax : ident.MAX_LINE.val = 255 := by simp [ident.MAX_LINE]
  cases comments with
  | none => simp only [WP.spec_ok]
  | some t =>
    dsimp only
    split
    · rename_i hge
      have : t.length ≥ 255 := by scalar_tac
      simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, reduceCtorEq,
        false_implies, implies_true, and_true]
      intro h
      omega
    · rename_i hlt
      have htl : t.length < 255 := by scalar_tac
      step with run_all ident.CommentByte.Insts.Fictionet_codecAsciiClass
        (fun b => (b != 0#u8) && (b != 10#u8))
        (fun b => by
          change (if b != 0#u8 then ok (b != 10#u8) else ok false) = _
          cases b != 0#u8 <;> simp) t as ⟨i1, hi1⟩
      rw [comment_all_iff] at hi1
      split
      · rename_i hne
        simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, reduceCtorEq,
          false_implies, implies_true, and_true]
        intro ⟨_, hc⟩
        exact ne_len hne (hi1.mpr hc)
      · rename_i heq
        step as ⟨n, hn⟩
        simp only [Option.isSome_some, true_iff, Option.some.injEq]
        refine ⟨⟨htl, hi1.mp (eq_len heq)⟩, ?_⟩
        intro m hm
        rw [← hm, hn, Slice.len_val]

/-- One byte written right after a written prefix of `out`. -/
theorem set_step {out o : Slice U8} {p : List U8} {i : Usize} (x : U8)
    (hv : o.val = p ++ out.val.drop p.length) (hi : i.val = p.length)
    (hl : p.length < out.length) :
    (o.set i x).val = (p ++ [x]) ++ out.val.drop (p ++ [x]).length := by
  rw [Slice.set_val_eq, hv, hi]
  exact set_after p out.val x hl

/-- A slice that is a prefix followed by the rest of `out` has `out`'s length. -/
theorem len_of_prefix {out o : Slice U8} {p : List U8} (hv : o.val = p ++ out.val.drop p.length)
    (hl : p.length ≤ out.length) : o.length = out.length := by
  show o.val.length = out.val.length
  rw [hv, List.length_append, List.length_drop]
  have : out.val.length = out.length := rfl
  omega

/-- A block written right after a written prefix of `out`. -/
theorem setSlice_step {out o : Slice U8} {p : List U8} (s : List U8)
    (hv : o.val = p ++ out.val.drop p.length) (hl : p.length + s.length ≤ out.length) :
    (o.setSlice! p.length s).val = (p ++ s) ++ out.val.drop (p ++ s).length := by
  rw [Slice.setSlice!_val, hv]
  exact setSlice_after p s out.val hl

/-- The line `ident_line` writes before its comments: "SSH-2.0-". -/
def lineHead : List U8 := [83#u8, 83#u8, 72#u8, 45#u8, 50#u8, 46#u8, 48#u8, 45#u8]

theorem octs_lineHead : octs lineHead = nm "SSH-2.0-" := by decide

/-- The line without comments, as written, is `identLine`. -/
theorem line_bytes_none {proto software : Slice U8} (hp : octs proto.val = nm "2.0") :
    octs (((lineHead ++ software.val) ++ [13#u8]) ++ [10#u8]) =
      Ssh.identLine (identArgs proto software none) := by
  simp only [identArgs, hp, identLine_two, Option.map_none, octs_append, octs_lineHead,
    List.append_nil, List.append_assoc]
  rfl

/-- The line with comments, as written, is `identLine`. -/
theorem line_bytes_some {proto software text : Slice U8} (hp : octs proto.val = nm "2.0") :
    octs (((((lineHead ++ software.val) ++ [32#u8]) ++ text.val) ++ [13#u8]) ++ [10#u8]) =
      Ssh.identLine (identArgs proto software (some text)) := by
  simp only [identArgs, hp, identLine_two, Option.map_some, octs_append, octs_lineHead,
    List.append_assoc]
  rfl

/-- The line written at the front of `out`, as `ident_line` returns it. -/
theorem line_some {proto software : Slice U8} {comments : Option (Slice U8)} {out o : Slice U8}
    {total : Usize} (P : List U8) (hv : o.val = P ++ out.val.drop P.length)
    (hP : P.length = total.val) (hroom : total.val ≤ out.length)
    (hvalid : (identArgs proto software comments).SendValid)
    (hline : octs P = Ssh.identLine (identArgs proto software comments)) :
    LinePost proto software comments out (some total) o := by
  have hlo : out.val.length = out.length := rfl
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · show o.val.length = out.length
    rw [hv, List.length_append, List.length_drop]
    omega
  · intro n hn
    simp only [Option.some.injEq] at hn
    refine ⟨hvalid, ?_⟩
    rw [← hn, hv, octs_append, ← hP, List.take_left' (octs_length P), hline]

/-- The bytes the comments add to a line, space included. -/
def tailLen : Option (Slice U8) → Nat
  | none => 0
  | some t => t.length + 1

/-- `identLineSound` and `identLineComplete` for `ident_line`, with
`LinePost`: a line it writes follows the sender rules and is exactly
`identLine` at the front of `out`, and every identification that follows
them is written when `out` has room for a line of 255 bytes. -/
theorem ident_line_spec (proto software : Slice U8) (comments : Option (Slice U8))
    (out : Slice U8) :
    ident.ident_line proto software comments out ⦃ r out' =>
      LinePost proto software comments out r out' ⦄ := by
  have hmax : ident.MAX_LINE.val = 255 := by simp [ident.MAX_LINE]
  have hlenI : (identLine (identArgs proto software comments)).length =
      7 + proto.length + software.length +
        tailLen comments := by
    rw [identLine_length]
    cases comments <;> simp [identArgs, tailLen]
  unfold ident.ident_line
  step with is_two_spec proto 0#usize (Slice.len proto) (by simp) (by simp) as ⟨b, hb⟩
  have hsl : proto.val.slice 0 (Slice.len proto).val = proto.val := by
    simp only [Slice.len_val, List.slice, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (by simp [Slice.length])
  rw [hsl] at hb
  have hpro : b = true ↔ octs proto.val = nm "2.0" := by
    rw [hb]; simp [serverAccepts]
  split
  · rename_i hbt
    have hp : octs proto.val = nm "2.0" := hpro.mp hbt
    have hplen : proto.length = 3 := by
      have := congrArg List.length hp
      simpa [octs_length, nm] using this
    split
    · rename_i hge
      have : software.length ≥ 255 := by scalar_tac
      apply line_none
      intro ⟨_, _, _, hl⟩
      rw [hlenI] at hl
      omega
    · rename_i hlt
      have hswl : software.length < 255 := by scalar_tac
      step with run_all ident.VersionChar.Insts.Fictionet_codecAsciiClass
        (fun b => versionChar (oct b)) version_has software as ⟨i2, hi2⟩
      have hvall : (octs software.val).all versionChar = software.val.all
          (fun b => versionChar (oct b)) := by
        simp only [octs, List.all_map]; rfl
      split
      · rename_i hne
        apply line_none
        intro ⟨_, hv, _, _⟩
        exact ne_len hne (hi2.mpr (by rw [← hvall]; exact hv))
      · rename_i heq
        have hswv : (octs software.val).all versionChar = true := by
          rw [hvall]; exact hi2.mp (eq_len heq)
        step with comments_len_spec comments as ⟨o, ho⟩
        rcases o with _ | tail
        · apply line_none
          intro ⟨_, _, hc, hl⟩
          cases comments with
          | none => simp at ho
          | some t =>
            simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at ho
            apply ho.1
            refine ⟨?_, hc (octs t.val) (by simp [identArgs])⟩
            rw [hlenI] at hl
            simp only [tailLen] at hl
            omega
        · dsimp only
          have htail : tail.val = tailLen comments := by
            cases comments with
            | none => simp only [Option.some.injEq] at ho; rw [ho]; rfl
            | some t => rw [ho.2 tail rfl]; rfl
          have hcomm : ∀ c, (identArgs proto software comments).comments = some c →
              ¬ c.contains 0 ∧ ¬ c.contains 10 := by
            intro c hc
            cases comments with
            | none => simp [identArgs] at hc
            | some t =>
              simp only [identArgs, Option.map_some, Option.some.injEq] at hc
              rw [← hc]
              exact (ho.1.mp (by simp)).2
          have htl : tail.val ≤ 255 := by
            cases comments with
            | none => rw [htail]; simp only [tailLen]; omega
            | some t =>
              have := (ho.1.mp (by simp)).1
              rw [htail]; simp only [tailLen]; omega
          step as ⟨i5, hi5⟩
          step as ⟨total, htot⟩
          have hlineLen : (identLine (identArgs proto software comments)).length = total.val := by
            rw [hlenI, hplen, htot, hi5, Slice.len_val, htail]
          have hvalid : total.val ≤ 255 → (identArgs proto software comments).SendValid := by
            intro h
            exact ⟨by simpa [identArgs] using hp, by simpa [identArgs] using hswv, hcomm,
              by rw [hlineLen]; exact h⟩
          split
          · rename_i hgt
            have : total.val > 255 := by scalar_tac
            apply line_none
            intro ⟨_, _, _, hl⟩
            omega
          · rename_i hle
            have htot255 : total.val ≤ 255 := by scalar_tac
            split
            · rename_i hsmall
              have : out.length < total.val := by scalar_tac
              exact line_short (by omega)
            · rename_i hroom
              have hroom' : total.val ≤ out.length := by scalar_tac
              have hlo : out.val.length = out.length := rfl
              have h10 : 10 ≤ total.val := by omega
              have e0 : out.val = ([] : List U8) ++ out.val.drop ([] : List U8).length := by simp
              step as ⟨out1, h1⟩
              have e1 := set_step 83#u8 e0 (i := 0#usize) (by simp) (by simp; omega)
              rw [← h1] at e1
              step as ⟨out2, h2⟩
              have e2 := set_step 83#u8 e1 (i := 1#usize) (by simp) (by simp; omega)
              rw [← h2] at e2
              step as ⟨out3, h3⟩
              have e3 := set_step 72#u8 e2 (i := 2#usize) (by simp) (by simp; omega)
              rw [← h3] at e3
              step as ⟨out4, h4⟩
              have e4 := set_step 45#u8 e3 (i := 3#usize) (by simp) (by simp; omega)
              rw [← h4] at e4
              step as ⟨out5, h5⟩
              have e5 := set_step 50#u8 e4 (i := 4#usize) (by simp) (by simp; omega)
              rw [← h5] at e5
              step as ⟨out6, h6⟩
              have e6 := set_step 46#u8 e5 (i := 5#usize) (by simp) (by simp; omega)
              rw [← h6] at e6
              step as ⟨out7, h7⟩
              have e7 := set_step 48#u8 e6 (i := 6#usize) (by simp) (by simp; omega)
              rw [← h7] at e7
              step as ⟨out8, h8⟩
              have e8 := set_step 45#u8 e7 (i := 7#usize) (by simp) (by simp; omega)
              rw [← h8] at e8
              have e8' : out8.val = lineHead ++ out.val.drop lineHead.length := e8
              have hl8 : out8.length = out.length := by
                show out8.val.length = out.val.length
                rw [e8', List.length_append, List.length_drop]
                simp only [lineHead, List.length_cons, List.length_nil]
                omega
              have hswl' : software.val.length = software.length := rfl
              step as ⟨swe, hswe⟩
              step as ⟨s, back, hs, hsl', hback⟩
              have hcopy : s.length = software.length := by rw [hsl', hswe, Slice.len_val]; omega
              step as ⟨s1, hs1⟩
              subst s1
              have e9 := setSlice_step software.val e8' (by
                simp only [lineHead, List.length_cons, List.length_nil]; omega)
              have hb9 : back software = out8.setSlice! lineHead.length software.val := by
                rw [hback]; rfl
              rw [← hb9] at e9
              rcases comments with _ | text
              · have htv : tail.val = 0 := by rw [htail]; rfl
                step as ⟨i8, hi8⟩
                have e10 := set_step 13#u8 e9 (i := i8)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨out10, h10'⟩
                rw [← h10'] at e10
                step as ⟨i9, hi9⟩
                have e11 := set_step 10#u8 e10 (i := i9)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                have hl10n := len_of_prefix e10 (by
                  simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨out11, h11⟩
                rw [← h11] at e11
                exact line_some _ e11
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  hroom' (hvalid htot255) (line_bytes_none hp)
              · have htv : tail.val = text.length + 1 := by rw [htail]; rfl
                have htxl : text.val.length = text.length := rfl
                step as ⟨out10, h10'⟩
                have e10 := set_step 32#u8 e9 (i := swe)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                rw [← h10'] at e10
                step as ⟨i8, hi8⟩
                step as ⟨i10, hi10⟩
                have hl10 : out10.length = out.length := len_of_prefix e10 (by
                  simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨p2, hs2, hsl2, hback1⟩
                rcases p2 with ⟨s2, back1⟩
                dsimp only at hs2 hsl2 hback1 ⊢
                have hcopy2 : s2.length = text.length := by
                  rw [hsl2, hi10, hi8, Slice.len_val]; omega
                step as ⟨s3, hs3⟩
                subst s3
                have e11 := setSlice_step text.val e10 (by
                  simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                have hb11 : back1 text = out10.setSlice!
                    (((lineHead ++ software.val) ++ [32#u8])).length text.val := by
                  rw [hback1]
                  congr 1
                  simp only [lineHead, List.length_append, List.length_cons, List.length_nil]
                  omega
                rw [← hb11] at e11
                step as ⟨i11, hi11⟩
                have e12 := set_step 13#u8 e11 (i := i11)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨out12, h12⟩
                rw [← h12] at e12
                step as ⟨i12, hi12⟩
                have e13 := set_step 10#u8 e12 (i := i12)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                have hl12 := len_of_prefix e12 (by
                  simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨out13, h13⟩
                rw [← h13] at e13
                exact line_some _ e13
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  hroom' (hvalid htot255) (line_bytes_some hp)
  · rename_i hbf
    apply line_none
    intro ⟨hp, _⟩
    exact hbf (hpro.mpr (by simpa [identArgs] using hp))

#print axioms find_lf_spec
#print axioms recv_client_ident_spec
#print axioms recv_server_line_spec
#print axioms recv_server_ident_loop_spec
#print axioms recv_server_ident_spec
#print axioms comments_len_spec
#print axioms ident_line_spec

end SshIdent
