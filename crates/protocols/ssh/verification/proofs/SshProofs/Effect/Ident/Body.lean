import SshProofs.Effect.Ident.Scan

/-! # Identification body parsing effects (`parse_body`, `quick_body`) -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshIdent

open Ssh SshPacket SshIdentFacts

theorem parse_body_spec (bytes : Slice U8) (e : Usize) (client : Bool) (h4 : 4 ≤ e.val)
    (he : e.val ≤ bytes.length) :
    ident.parse_body bytes e client ⦃ r => match r with
      | .Ok i => parseIdentBody (acceptsOf client) ((octs bytes.val).take e.val) =
          .ok (identOf bytes.val i) ∧ IdentIn e.val i
      | .Err er => parseIdentBody (acceptsOf client) ((octs bytes.val).take e.val) =
          .error (errOf bytes.val er) ∧ ErrIn e.val er ⦄ := by
  have hlen : bytes.val.length = bytes.length := rfl
  have hB : ((octs bytes.val).take e.val).length = e.val := by simp; omega
  rw [parseIdentBody_eq, body_drop]
  unfold ident.parse_body
  step
  step with leading_run ident.NotNul.Insts.Fictionet_codecAsciiClass 0#u8 notnul_has
  have hbody : octs body.val = (octs bytes.val).take e.val := by
    rw [body_post, List.slice_zero_j, octs_take]
  rw [hbody] at i_post
  have hz : oct 0#u8 = 0 := rfl
  rw [hz] at i_post
  have hle0 := runBefore_le 0 ((octs bytes.val).take e.val)
  split
  · rename_i hne
    have hnull : runBefore 0 ((octs bytes.val).take e.val) < ((octs bytes.val).take e.val).length := by
      have : i.val ≠ e.val := by simpa using hne
      omega
    simp only [WP.spec_ok, hnull, ↓reduceIte, errOf, ErrIn, and_true]
  · rename_i heq
    have hnull : ¬ runBefore 0 ((octs bytes.val).take e.val) <
        ((octs bytes.val).take e.val).length := by
      have : i.val = e.val := by simpa using heq
      omega
    simp only [hnull, ↓reduceIte]
    step
    step with leading_run ident.NotMinus.Insts.Fictionet_codecAsciiClass 45#u8 notminus_has
    rw [rest_post] at proto_len_post
    have h45 : oct 45#u8 = 45 := rfl
    rw [h45] at proto_len_post
    have hrl : (octs (bytes.val.slice 4 e.val)).length = e.val - 4 := by
      simp [List.slice]; omega
    have hlem := runBefore_le 45 (octs (bytes.val.slice 4 e.val))
    split
    · rename_i hmal
      have : runBefore 45 (octs (bytes.val.slice 4 e.val)) =
          (octs (bytes.val.slice 4 e.val)).length := by
        rw [← proto_len_post, hmal, Slice.len_val]; scalar_tac
      simp only [WP.spec_ok, this, ↓reduceIte, errOf, ErrIn, and_true]
    · rename_i hmal
      have hp : ¬ runBefore 45 (octs (bytes.val.slice 4 e.val)) =
          (octs (bytes.val.slice 4 e.val)).length := by
        intro h; apply hmal; apply UScalar.eq_of_val_eq
        rw [Slice.len_val]; scalar_tac
      simp only [hp, ↓reduceIte]
      have hplt : proto_len.val < e.val - 4 := by omega
      have hproto : (octs (bytes.val.slice 4 e.val)).take
          (runBefore 45 (octs (bytes.val.slice 4 e.val))) =
          octs (bytes.val.slice 4 (4 + proto_len.val)) := by
        rw [← proto_len_post]
        have := slice_take bytes.val 4 (4 + proto_len.val) e.val (by omega) (by omega)
        simpa using this
      have hafter : (octs (bytes.val.slice 4 e.val)).drop
          (runBefore 45 (octs (bytes.val.slice 4 e.val)) + 1) =
          octs (bytes.val.slice (5 + proto_len.val) e.val) := by
        rw [← proto_len_post, slice_drop]
        congr 2
        omega
      rw [hproto, hafter]
      step
      step
      step
      step with leading_run ident.NotSpace.Insts.Fictionet_codecAsciiClass 32#u8 notspace_has
      have h32 : oct 32#u8 = 32 := rfl
      rw [s_post, h32] at software_len_post
      have hafter_v : after.val = 5 + proto_len.val := by scalar_tac
      rw [hafter_v] at software_len_post
      have hal : (octs (bytes.val.slice (5 + proto_len.val) e.val)).length =
          e.val - (5 + proto_len.val) := by simp [List.slice]; omega
      have hwle := runBefore_le 32 (octs (bytes.val.slice (5 + proto_len.val) e.val))
      have hsw : (octs (bytes.val.slice (5 + proto_len.val) e.val)).take
          (runBefore 32 (octs (bytes.val.slice (5 + proto_len.val) e.val))) =
          octs (bytes.val.slice (5 + proto_len.val) (5 + proto_len.val + software_len.val)) := by
        rw [← software_len_post]
        have := slice_take bytes.val (5 + proto_len.val) (5 + proto_len.val + software_len.val)
          e.val (by omega) (by omega)
        simpa using this
      have hcm : (octs (bytes.val.slice (5 + proto_len.val) e.val)).drop
          (runBefore 32 (octs (bytes.val.slice (5 + proto_len.val) e.val)) + 1) =
          octs (bytes.val.slice (5 + proto_len.val + software_len.val + 1) e.val) := by
        rw [← software_len_post, slice_drop]
        congr 2
      rw [hsw, hcm, ← software_len_post, hal]
      step
      have hswe : software_end.val = 5 + proto_len.val + software_len.val := by scalar_tac
      have hpe : proto_end.val = 4 + proto_len.val := by scalar_tac
      have hsle : software_end.val ≤ e.val := by omega
      split
      on_goal 2 => step
      all_goals
        try simp only [bind_ok]
        step
        step with leading_version
        rw [s1_post, s1_post1, hpe, Nat.add_sub_cancel_left] at i2_post
        split
        · rename_i hbad
          have hn : ¬ (octs (bytes.val.slice 4 (4 + proto_len.val))).all versionChar = true := by
            intro h
            have := i2_post.mpr h
            simp only [bne_iff_ne, ne_eq] at hbad
            exact hbad (UScalar.eq_of_val_eq this)
          simp only [WP.spec_ok, hn, Bool.false_and, Bool.not_false, ↓reduceIte, errOf, ErrIn, and_true]
        · rename_i hok
          have hy : (octs (bytes.val.slice 4 (4 + proto_len.val))).all versionChar = true := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hok
            exact i2_post.mp (by rw [hok])
          step
          step with leading_version
          rw [s2_post, s2_post1, hafter_v, hswe, Nat.add_sub_cancel_left] at i3_post
          split
          · rename_i hbad
            have hn : ¬ (octs (bytes.val.slice (5 + proto_len.val)
                (5 + proto_len.val + software_len.val))).all versionChar = true := by
              intro h
              have := i3_post.mpr h
              simp only [bne_iff_ne, ne_eq] at hbad
              exact hbad (UScalar.eq_of_val_eq this)
            simp only [WP.spec_ok, hy, hn, Bool.true_and, Bool.not_false, ↓reduceIte, errOf, ErrIn, and_true]
          · rename_i hok2
            have hy2 : (octs (bytes.val.slice (5 + proto_len.val)
                (5 + proto_len.val + software_len.val))).all versionChar = true := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hok2
              exact i3_post.mp (by rw [hok2])
            step with accepts_spec bytes 4#usize proto_end client
              (by have : (4#usize).val = 4 := rfl; omega) (by omega)
            rw [hpe] at b_post
            simp only [hy, hy2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h4u : (4#usize).val = 4 := rfl
            split
            · rename_i htwo
              rw [htwo] at b_post
              simp only [WP.spec_ok, ← b_post, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, ?_⟩
              · simp only [identOf, spanOf, hpe, hafter_v, hswe]
                rw [h4u]
                split_ifs with hc
                · first
                  | rfl
                  | (exfalso
                     have hne : ¬ software_end = e := ‹_›
                     exact hne (UScalar.eq_of_val_eq (by omega)))
                · first
                  | (exfalso
                     have heq : software_end = e := ‹_›
                     have := congrArg UScalar.val heq
                     omega)
                  | (have hcv : comments.val = 5 + proto_len.val + software_len.val + 1 := by
                       scalar_tac
                     simp only [Option.map_some, spanOf, hcv])
              · refine ⟨⟨by simp only [h4u, hpe]; omega, by simp only [hpe]; omega⟩,
                  ⟨by simp only [hafter_v, hswe]; omega, by simp only [hswe]; omega⟩, ?_⟩
                intro c hc
                first
                | (cases hc; done)
                | cases hc; exact ⟨by
                  have : software_end.val ≠ e.val := fun h =>
                    ‹¬ software_end = e› (UScalar.eq_of_val_eq h)
                  scalar_tac, le_refl _⟩
            · rename_i htwo
              have hf : (acceptsOf client).contains (octs (bytes.val.slice 4 (4 + proto_len.val))) =
                  false := by rw [← b_post]; exact Bool.eq_false_iff.mpr htwo
              simp only [WP.spec_ok, hf, Bool.not_false, ↓reduceIte, errOf, spanOf, hpe, ErrIn,
                SpanIn, h4u]
              exact ⟨trivial, by omega, by omega⟩

/-! ## Bounds -/

theorem identIn_mono {m n : Nat} (h : m ≤ n) {i : ident.Ident} (hi : IdentIn m i) : IdentIn n i :=
  ⟨⟨hi.1.1, by have := hi.1.2; omega⟩, ⟨hi.2.1.1, by have := hi.2.1.2; omega⟩,
    fun c hc => ⟨(hi.2.2 c hc).1, by have := (hi.2.2 c hc).2; omega⟩⟩

theorem errIn_mono {m n : Nat} (h : m ≤ n) {er : ident.IdentError} (he : ErrIn m er) :
    ErrIn n er := by
  cases er <;> simp only [ErrIn] at he ⊢
  exact ⟨he.1, by have := he.2; omega⟩

/-! ## Slices -/

theorem slice_split (l : List U8) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    l.slice a c = l.slice a b ++ l.slice b c := by
  simp only [List.slice]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop]
  congr 3
  omega

theorem slice_cons (l : List U8) (a c : Nat) (hac : a < c) (hc : c ≤ l.length) :
    l.slice a c = l[a]'(by omega) :: l.slice (a + 1) c := by
  simp only [List.slice]
  rw [List.drop_eq_getElem_cons (by omega)]
  rw [show c - a = (c - (a + 1)) + 1 by omega, List.take_succ_cons]

theorem slice_take_run (l : List U8) (a e k : Nat) (hk : k ≤ e - a) :
    (l.slice a e).take k = l.slice a (a + k) := by
  simp only [List.slice, List.take_take]
  congr 1
  omega

/-- The bytes of a body that starts "SSH-2.0-". -/
theorem head8 (l : List U8) (e : Nat) (he : 8 ≤ e) (hle : e ≤ l.length)
    (hs : startsWithSSH ((octs l).take e) = true)
    (h4 : l[4]'(by omega) = 50#u8) (h5 : l[5]'(by omega) = 46#u8)
    (h6 : l[6]'(by omega) = 48#u8) (h7 : l[7]'(by omega) = 45#u8) :
    (octs l).take e = nm "SSH-2.0-" ++ octs (l.slice 8 e) := by
  rw [startsWithSSH_take] at hs
  have hs4 : (octs l).take 4 = nm "SSH-" := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    exact hs.2
  match l, (show 8 ≤ l.length by omega) with
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest, hle =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h4 h5 h6 h7
    subst h4 h5 h6 h7
    have hn : nm "SSH-" = [83, 83, 72, 45] := by decide
    rw [hn] at hs4
    simp only [octs, List.map_cons, List.take_succ_cons, List.take_zero, List.cons.injEq,
      and_true] at hs4
    obtain ⟨h0, h1, h2, h3⟩ := hs4
    have h8 : nm "SSH-2.0-" = [83, 83, 72, 45, 50, 46, 48, 45] := by decide
    rw [h8]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 8 := ⟨e - 8, by omega⟩
    simp only [octs, List.map_cons, List.take_succ_cons, h0, h1, h2, h3, List.slice,
      List.drop_succ_cons, List.drop_zero, Nat.add_sub_cancel, List.cons_append,
      List.nil_append, List.map_take]
    rfl

/-! ## The quick reading -/

/-- `quick_body` reads only bodies `parseIdentBody` reads as it does, for
any side that accepts "2.0", within the body. -/
theorem quick_body_spec (bytes : Slice U8) (e : Usize) (he : e.val ≤ bytes.length)
    (hs : startsWithSSH ((octs bytes.val).take e.val) = true) :
    ident.quick_body bytes e ⦃ r => ∀ i, r = some i →
      (∀ acc : List Bytes, acc.contains (nm "2.0") = true →
        parseIdentBody acc ((octs bytes.val).take e.val) = .ok (identOf bytes.val i)) ∧
      IdentIn e.val i ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  unfold ident.quick_body
  split
  · simp
  · rename_i h8
    have h8' : 8 ≤ e.val := by scalar_tac
    step
    split
    · rename_i h4
      step
      split
      · rename_i h5
        step
        split
        · rename_i h6
          step
          split
          · rename_i h7
            have hhead := head8 bytes.val e.val h8' (by omega) hs
              (by simp_all) (by simp_all) (by simp_all) (by simp_all)
            step
            step with run_spec ident.VersionChar.Insts.Fictionet_codecAsciiClass
              (fun b => versionChar (oct b)) version_has
            have hcl : CodecInputProofs.cnt (fun b => versionChar (oct b)) s.val ≤ s.val.length :=
              (List.takeWhile_sublist _).length_le
            rw [s_post] at i4_post hcl
            have hsl8 : (bytes.val.slice 8 e.val).length = e.val - 8 := by
              simp [List.slice]; omega
            step
            have hrun : (octs (bytes.val.slice 8 software_end.val)).all versionChar = true := by
              have := version_run (bytes.val.slice 8 e.val)
              rw [← i4_post, slice_take_run _ _ _ _ (by omega)] at this
              rw [software_end_post]
              exact this
            have h20 : octs (List.slice 4 7 bytes.val) = nm "2.0" := by
              show octs (List.slice 4 7 bytes.val) = nm "2.0"
              have hx : octs (List.slice 4 7 bytes.val) =
                  (((octs bytes.val).take e.val).drop 4).take 3 := by
                simp only [List.slice, ← octs_take, ← octs_drop, List.drop_take, List.take_take]
                congr 3
                omega
              have h8n : nm "SSH-2.0-" = [83, 83, 72, 45, 50, 46, 48, 45] := by decide
              have h2n : nm "2.0" = [50, 46, 48] := by decide
              rw [hx, hhead, h8n, h2n]
              rfl
            have hse : software_end.val = 8 + i4.val := software_end_post
            have h4v : (4#usize).val = 4 := rfl
            have h7v : (7#usize).val = 7 := rfl
            have h8v : (8#usize).val = 8 := rfl
            split
            · rename_i hend
              have hev : software_end.val = e.val := by rw [hend]
              simp only [WP.spec_ok, Option.some.injEq]
              rintro i rfl
              refine ⟨?_, ?_⟩
              · intro acc hacc
                have hq := parseIdentBody_quick acc hacc (octs (bytes.val.slice 8 e.val)) none
                  (by rw [← hev]; exact hrun) (by simp)
                rw [hhead]
                simp only [tailBytes, List.append_nil] at hq
                dsimp only [identOf, spanOf]
                rw [hq, ← h20, ← hev]
                rfl
              · dsimp only [IdentIn, SpanIn]
                refine ⟨⟨by decide, by omega⟩, ⟨by omega, by omega⟩, fun c hc => by cases hc⟩
            · rename_i hend
              have hlt : software_end.val < e.val := by
                have : software_end.val ≠ e.val := fun h => hend (UScalar.eq_of_val_eq h)
                omega
              step
              split
              · simp
              · rename_i hsp
                have hsp' : bytes.val[software_end.val]'(by omega) = 32#u8 := by
                  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsp
                  simp_all
                step as ⟨start, hst⟩
                step
                step with run_sep ident.NotNul.Insts.Fictionet_codecAsciiClass 0#u8 notnul_has
                step
                split
                · simp
                · rename_i hz
                  have hz' : i6.val = i7.val := by
                    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
                    rw [hz]
                  have hnul : (octs (bytes.val.slice start.val e.val)).contains 0 = false := by
                    rw [Bool.eq_false_iff]
                    intro hc
                    rw [contains_iff] at hc
                    rw [s1_post] at i6_post
                    have hlen : (octs (bytes.val.slice start.val e.val)).length =
                        e.val - start.val := by simp [List.slice]; omega
                    have : oct 0#u8 = 0 := rfl
                    rw [this] at i6_post
                    omega
                  simp only [WP.spec_ok, Option.some.injEq]
                  rintro i rfl
                  refine ⟨?_, ?_⟩
                  · intro acc hacc
                    have hq := parseIdentBody_quick acc hacc
                      (octs (bytes.val.slice 8 software_end.val))
                      (some (octs (bytes.val.slice start.val e.val))) hrun
                      (by intro c hc; cases hc; exact hnul)
                    have hsplit : (octs bytes.val).take e.val = nm "SSH-2.0-" ++
                        octs (bytes.val.slice 8 software_end.val) ++
                        tailBytes (some (octs (bytes.val.slice start.val e.val))) := by
                      rw [hhead, slice_split bytes.val 8 software_end.val e.val (by omega)
                        (by omega), slice_cons bytes.val software_end.val e.val hlt (by omega),
                        hsp']
                      have hst' : start.val = software_end.val + 1 := hst
                      simp only [octs, List.map_append, List.map_cons, tailBytes, hst',
                        List.append_assoc]
                      rfl
                    dsimp only [identOf, spanOf]
                    rw [hsplit, hq, ← h20]
                    rfl
                  · dsimp only [IdentIn, SpanIn]
                    refine ⟨⟨by decide, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
                    intro c hc
                    cases hc
                    exact ⟨by omega, le_refl _⟩
          · simp
        · simp
      · simp
    · simp



end SshIdent
