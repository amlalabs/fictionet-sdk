import KeysProofs.Lemmas.ParseOak

open Aeneas Aeneas.Std Result fictionet_proto_keys
open KeysProofs.Effect KeysChecks KeysParseBase KeysParseOak

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

noncomputable section

namespace KeysParseEc

/-- Outcome of running the version INTEGER of an ECPrivateKey. -/
structure EcVersionOutcome (g : keys.Get) (parent : keys.Frame) (h : Hdr) (sp : Span)
    (vc : List UInt8) (v : Int) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (primEvents h sp 1#usize vc).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ v = 1
  afterOk : r = .Ok () → ∃ fs ver, At g' { parent with next := 1#usize, version := ver, fields := fs }

theorem run_version_ec (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .EcPrivateKey) (hn : parent.next = 0#usize) (h : Hdr)
    (ht : h.tag = univ 2#u32) (sp : Span) (vc : List UInt8) (v : Int)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v) (hl : vc.length ≤ Usize.max) :
    Nonempty (EcVersionOutcome g parent h sp vc v) := by
  obtain ⟨hok, htw⟩ := uint_contents hv
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Version, 0#usize), { parent with next := 1#usize }) := by
    rw [adv_ec0_effect _ _ hk hn, finish_tag_effect _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (vc.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Version 0#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Version := hrf.kind
  have hlen : f.length.val = vc.length := by rw [hrf.length]; simp
  have hfirst : f.first = (vc.map octet).headD 0#u8 := hrf.first
  have hfin := finish_version_effect f hfk
  have hpar : ({ g with
      frames := (g.frames.set 0#usize { parent with next := 1#usize }).set 1#usize f
      depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 1#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_version_ec_effect _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk])
  have hv1 : v = 1 ↔ (f.length.val = 1 ∧ f.first = 1#u8) := by
    rw [← htw, hlen]
    constructor
    · intro h1
      obtain ⟨a, he, ha⟩ := (version_contents hok).mp (Or.inr h1)
      subst he; refine ⟨rfl, ?_⟩
      rw [hfirst]; simp only [List.map_cons, List.map_nil, List.headD_cons]
      apply UScalar.eq_of_val_eq; rw [octet_val]
      simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton] at h1
      split at h1 <;> simp <;> omega
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [hfirst] at h2; simp only [List.map_cons, List.map_nil, List.headD_cons] at h2
      have ha : a.toNat = 1 := by rw [← octet_val, h2]; rfl
      simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton]
      split <;> omega
  by_cases hc : f.length.val = 1 ∧ f.first.val ≤ 1
  · rw [if_pos hc] at hfin
    by_cases h1 : f.first = 1#u8
    · rw [if_pos h1] at hfc
      have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
      exact ⟨{
        r := .Ok (), g' := _, run := hrun'
        okIff := ⟨fun _ => hv1.mpr ⟨hc.1, h1⟩, fun _ => rfl⟩
        afterOk := fun _ => ⟨fs, f.first, at_after g parent _ f f hat (fun q => { q with fields := fs, version := f.first })⟩
      }⟩
    · rw [if_neg h1] at hfc
      have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
      exact ⟨{
        r := .Err .Version, g' := _, run := hrun'
        okIff := ⟨fun h => absurd h (by simp), fun h => absurd (hv1.mp h).2 h1⟩
        afterOk := fun h => absurd h (by simp)
      }⟩
  · rw [if_neg hc] at hfin
    have hrun' := hrun (.Err .Version) (.Ok f) g hfin (fun h => absurd h (by simp))
    exact ⟨{
      r := .Err .Version, g' := _, run := hrun'
      okIff := ⟨fun h => absurd h (by simp), fun h => absurd ⟨(hv1.mp h).1, by rw [(hv1.mp h).2]; simp⟩ hc⟩
      afterOk := fun h => absurd h (by simp)
    }⟩

/-- Outcome of running the privateKey OCTET STRING of an ECPrivateKey. -/
structure EcPrivKeyOutcome (g : keys.Get) (parent : keys.Frame) (h : Hdr) (sp : Span)
    (pk : List UInt8) where
  g' : keys.Get
  fs : Std.Array Span 10#usize
  kl : Usize
  run : (primEvents h sp 1#usize pk).foldlM stepBase (.Ok (), g) = ok (.Ok (), g')
  klVal : kl.val = pk.length
  atState : At g' { parent with next := 2#usize, fields := fs, key_len := kl }

theorem run_privkey_ec (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .EcPrivateKey) (hn : parent.next = 1#usize) (h : Hdr)
    (ht : h.tag = univ 4#u32) (sp : Span) (pk : List UInt8) (hl : pk.length ≤ Usize.max) :
    Nonempty (EcPrivKeyOutcome g parent h sp pk) := by
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Octets, 1#usize), { parent with next := 2#usize }) := by
    rw [adv_ec1_effect _ _ hk hn, finish_tag_effect _ _ _ _ 2#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (pk.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Octets 1#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Octets := hrf.kind
  have hpar : ({ g with
      frames := (g.frames.set 0#usize { parent with next := 2#usize }).set 1#usize f
      depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 2#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_octets_ec_effect _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk])
  have hrun' := hrun (.Ok ()) _ _ (finish_simple_effect f (hfk ▸ .octets)) (fun _ => hfc)
  exact ⟨{
    g' := _, fs := fs, kl := f.length, run := hrun'
    klVal := by rw [hrf.length]; simp
    atState := at_after g parent _ f f hat (fun q => { q with fields := fs, key_len := f.length })
  }⟩

def wrapEvents (hc h : Hdr) (sp : Span) (c : List UInt8) : List Ev :=
  ([((.More (.Header hc sp 1#usize), none) : Ev)] ++ primEvents h sp 2#usize c) ++
    [((.More (.End hc.tag sp 1#usize), none) : Ev)]

theorem run_params_ec (g : keys.Get) (P : keys.Frame) (hat : At g P)
    (hk : P.kind = .EcPrivateKey) (hn : P.next = 2#usize) (hc : Hdr) (htc : hc.tag = ctx 0#u32 true)
    (h : Hdr) (sp : Span) (pc : List UInt8) (hl : pc.length ≤ Usize.max) :
    ∃ r g', (wrapEvents hc h sp pc).foldlM stepBase (.Ok (), g) = ok (r, g') ∧
      (if h.tag = univ 6#u32 then
        (match curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
          | .Ok w => r = .Ok () ∧ ∃ fs, At g' { P with next := 3#usize, curve_len := w, fields := fs }
          | .Err _ => r ≠ .Ok ())
       else r ≠ .Ok ()) := by
  have hadv : keys.Frame.advance_tag P hc.tag =
      ok (.Ok (.Parameters, 2#usize), { P with next := 3#usize }) := by
    rw [adv_ec2_effect _ _ hk hn, if_pos htc, finish_tag_effect _ _ _ _ 3#usize (by simp)]
    simp [kindTag, htc]
  have he := event_child_effect g hc sp 0#usize 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) P
    hat.frame _ _ _ hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with frames := (g.frames.set 0#usize { P with next := 3#usize }).set 1#usize (fresh .Parameters 2#usize),
                    depth := 2#usize, done := false } := ⟨_, rfl⟩
  have hs1 : stepBase (.Ok (), g) (.More (.Header hc sp 1#usize), none) = ok (.Ok (), g1) := by
    simp [stepBase, he, hg1]
  have hat1 : AtAlg g1 { P with next := 3#usize } (fresh .Parameters 2#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len],
      by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  have h1 : [((.More (.Header hc sp 1#usize), none) : Ev)].foldlM stepBase (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one, hs1]
  have hadv2 := adv_params0_effect (fresh .Parameters 2#usize) h.tag rfl rfl
  rw [finish_tag_effect _ _ _ _ 1#usize (by simp)] at hadv2
  unfold wrapEvents
  by_cases ht : h.tag = univ 6#u32
  · simp only [if_pos ht]
    rw [if_pos (Or.inl (by rw [ht]; rfl))] at hadv2
    obtain ⟨f, hrf, hrun⟩ := run_prim g1 h sp (pc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
      (by simp) hat1.depth hat1.done _ hat1.alg .Oid 0#usize _ hadv2 (by decide) (by simpa using hl)
    have hfk : f.kind = .Oid := hrf.kind
    have hpar : ({ g1 with
        frames := (g1.frames.set 1#usize { fresh .Parameters 2#usize with next := 1#usize }).set 2#usize f
        depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { fresh .Parameters 2#usize with next := 1#usize } := by
      simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    have hw : keys.Frame.curve_width f = ok (curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)))) := by
      rw [curve_width_read (read_of _ _ _ _ hrf), curve_class]
    obtain ⟨fs, hfc⟩ := fc_params_oid_effect _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
      (by rw [hrf.slot]; simp [fresh]) hfk rfl (by rw [hrf.slot]; rfl) _ hw
    have hrun' := hrun (.Ok ()) _ _ (finish_simple_effect f (hfk ▸ .oid)) (fun _ => hfc)
    have hA : ∀ r g', (primEvents h sp 2#usize pc).foldlM stepBase (.Ok (), g1) = ok (r, g') →
        ([((.More (.Header hc sp 1#usize), none) : Ev)] ++ primEvents h sp 2#usize pc).foldlM stepBase (.Ok (), g) =
          ok (r, g') := fun r g' hh => by rw [fold_app_ok _ _ g g1 h1, hh]
    cases hcw : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
    | Ok w =>
      rw [hcw] at hrun'
      have hat2' := at_alg_after g1 _ _ { fresh .Parameters 2#usize with next := 1#usize } f f hat1
        (fun q => { q with fields := fs, curve_len := w })
      obtain ⟨g2, hrun2, hat2⟩ : ∃ g2, (primEvents h sp 2#usize pc).foldlM stepBase (.Ok (), g1) = ok (.Ok (), g2) ∧
          AtAlg g2 { P with next := 3#usize }
            { fresh .Parameters 2#usize with next := 1#usize, fields := fs, curve_len := w } :=
        ⟨_, hrun', hat2'⟩
      have hA2 := hA _ _ hrun2
      have hfin := finish_one_effect { fresh .Parameters 2#usize with next := 1#usize, fields := fs, curve_len := w } (Or.inl rfl)
      have h11 : (1#usize : Usize).val = 1 := by simp
      simp only [h11, ↓reduceIte] at hfin
      obtain ⟨fs2, hfc2⟩ := fc_parameters_effect { g2 with depth := 1#usize } sp 0#usize 1#usize (by simp) (by simp)
        { P with next := 3#usize } { fresh .Parameters 2#usize with next := 1#usize, fields := fs, curve_len := w }
        hat2.key (by simp [fresh]) rfl
      have he2 := step_end_child g2 hc.tag sp 1#usize 2#usize hat2.depth (by simp) (by simp) (by simp) _ hat2.alg _
        hfin _ _ (fun _ => hfc2)
      obtain ⟨g3, hs3, hat3⟩ : ∃ g3, stepBase (.Ok (), g2) (.More (.End hc.tag sp 1#usize), none) = ok (.Ok (), g3) ∧
          At g3 { P with next := 3#usize, curve_len := w, fields := fs2 } :=
        ⟨_, he2, { depth := rfl, done := rfl, frame := by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len] }⟩
      exists .Ok (), g3
      refine ⟨by rw [fold_app_ok _ _ g _ hA2, fold_one, hs3], rfl, fs2, hat3⟩
    | Err e =>
      rw [hcw] at hrun'
      exact ⟨.Err e, _, fold_app_err _ _ g _ (.Err e) (by simp) (hA _ _ hrun'), by simp⟩
  · simp only [if_neg ht]
    have hne : ¬ (kindTag .Oid = some h.tag ∨ kindTag .Oid = none) := by
      simp only [kindTag]; simp; exact fun h' => ht h'.symm
    rw [if_neg hne] at hadv2
    obtain ⟨g', hs⟩ := step_child_err g1 h sp 1#usize 2#usize hat1.depth (by simp) (by simp) _ hat1.alg
      _ _ hadv2
    have herr := prim_err g1 h sp 2#usize pc _ g' hs
    exact ⟨.Err .Shape, _, fold_app_err _ _ g g' (.Err .Shape) (by simp) (by rw [fold_app_ok _ _ g g1 h1, herr]), by simp⟩

/-- Outcome of running `[1] publicKey` of an ECPrivateKey. -/
structure EcPubKeyOutcome (g : keys.Get) (P : keys.Frame) (hc h : Hdr) (sp : Span)
    (bc : List UInt8) where
  f : keys.Frame
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  readFrom : ReadFrom (fresh .Bits 0#usize) (bc.map octet) f
  run : (wrapEvents hc h sp bc).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ (keys.Frame.finish f = ok (.Ok ()) ∧
    keys.point_length P.curve_len f.second = ok (.Ok f.length))
  afterOk : r = .Ok () → ∃ fs, At g' { P with next := 4#usize, fields := fs }

theorem run_pubkey_ec (g : keys.Get) (P : keys.Frame) (hat : At g P)
    (hk : P.kind = .EcPrivateKey) (hn : P.next = 2#usize ∨ P.next = 3#usize) (hw : P.curve_len.val ≤ 1000)
    (hc : Hdr) (htc : hc.tag = ctx 1#u32 true) (h : Hdr) (ht : h.tag = univ 3#u32)
    (sp : Span) (bc : List UInt8) (hl : bc.length ≤ Usize.max) :
    Nonempty (EcPubKeyOutcome g P hc h sp bc) := by
  have hadv : keys.Frame.advance_tag P hc.tag =
      ok (.Ok (.PublicKey, 3#usize), { P with next := 4#usize }) := by
    have hne : hc.tag ≠ ctx 0#u32 true := by rw [htc]; decide
    rcases hn with hn | hn
    · rw [adv_ec2_effect _ _ hk hn, if_neg hne, finish_tag_effect _ _ _ _ 4#usize (by simp)]
      simp [kindTag, htc]
    · rw [adv_ec3_effect _ _ hk hn, finish_tag_effect _ _ _ _ 4#usize (by simp)]
      simp [kindTag, htc]
  have he := event_child_effect g hc sp 0#usize 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) P
    hat.frame _ _ _ hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with frames := (g.frames.set 0#usize { P with next := 4#usize }).set 1#usize (fresh .PublicKey 3#usize),
                    depth := 2#usize, done := false } := ⟨_, rfl⟩
  have hs1 : stepBase (.Ok (), g) (.More (.Header hc sp 1#usize), none) = ok (.Ok (), g1) := by
    simp [stepBase, he, hg1]
  have hat1 : AtAlg g1 { P with next := 4#usize } (fresh .PublicKey 3#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len],
      by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  have h1 : [((.More (.Header hc sp 1#usize), none) : Ev)].foldlM stepBase (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one, hs1]
  have hadv2 : keys.Frame.advance_tag (fresh .PublicKey 3#usize) h.tag =
      ok (.Ok (.Bits, 0#usize), { fresh .PublicKey 3#usize with next := 1#usize }) := by
    rw [adv_pk0_effect _ _ rfl rfl, finish_tag_effect _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g1 h sp (bc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
    (by simp) hat1.depth hat1.done _ hat1.alg .Bits 0#usize _ hadv2 (by decide) (by simpa using hl)
  have hfk : f.kind = .Bits := hrf.kind
  have hpar : ({ g1 with
      frames := (g1.frames.set 1#usize { fresh .PublicKey 3#usize with next := 1#usize }).set 2#usize f
      depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { fresh .PublicKey 3#usize with next := 1#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_bits_effect _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk rfl
  have hA : ∀ r g', (primEvents h sp 2#usize bc).foldlM stepBase (.Ok (), g1) = ok (r, g') →
      ([((.More (.Header hc sp 1#usize), none) : Ev)] ++ primEvents h sp 2#usize bc).foldlM stepBase (.Ok (), g) =
        ok (r, g') := fun r g' hh => by rw [fold_app_ok _ _ g g1 h1, hh]
  have hfin := finish_bits_effect f (Or.inl hfk)
  obtain ⟨x, hx, -⟩ := point_length_effect P.curve_len f.second hw
  by_cases hb : f.length.val < 2 ∨ f.first.val ≠ 0
  · rw [if_pos hb] at hfin
    have hrun' := hrun (.Err .Bits) (.Ok f) g1 hfin (fun h => absurd h (by simp))
    exact ⟨{
      f := f, r := .Err .Bits, g' := _, readFrom := hrf
      run := fold_app_err _ _ g _ (.Err .Bits) (by simp) (hA _ _ hrun')
      okIff := ⟨fun h => absurd h (by simp), fun ⟨h, _⟩ => by rw [hfin] at h; simp at h⟩
      afterOk := fun h => absurd h (by simp)
    }⟩
  · rw [if_neg hb] at hfin
    have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
    have hat2' := at_alg_after g1 _ _ { fresh .PublicKey 3#usize with next := 1#usize } f f hat1
      (fun q => { q with fields := fs, first := f.second, length := f.length })
    obtain ⟨g2, hrun2, hat2⟩ : ∃ g2, (primEvents h sp 2#usize bc).foldlM stepBase (.Ok (), g1) = ok (.Ok (), g2) ∧
        AtAlg g2 { P with next := 4#usize }
          { fresh .PublicKey 3#usize with next := 1#usize, fields := fs, first := f.second, length := f.length } :=
      ⟨_, hrun', hat2'⟩
    have hA2 := hA _ _ hrun2
    have hfin2 := finish_one_effect
      { fresh .PublicKey 3#usize with next := 1#usize, fields := fs, first := f.second, length := f.length } (Or.inr rfl)
    have h11 : (1#usize : Usize).val = 1 := by simp
    simp only [h11, ↓reduceIte] at hfin2
    obtain ⟨fs2, hfc2⟩ := fc_pubkey_ec_effect { g2 with depth := 1#usize } sp 0#usize 1#usize (by simp) (by simp)
      { P with next := 4#usize }
      { fresh .PublicKey 3#usize with next := 1#usize, fields := fs, first := f.second, length := f.length }
      hat2.key (by simp [fresh]) rfl (by simp [hk]) x hx
    cases x with
    | Ok wanted =>
      by_cases hwl : f.length = wanted
      · subst hwl
        simp only [eq_self_iff_true, if_true] at hfc2
        have he2 := step_end_child g2 hc.tag sp 1#usize 2#usize hat2.depth (by simp) (by simp) (by simp) _ hat2.alg _
          hfin2 _ _ (fun _ => hfc2)
        obtain ⟨g3, hs3, hat3⟩ : ∃ g3, stepBase (.Ok (), g2) (.More (.End hc.tag sp 1#usize), none) = ok (.Ok (), g3) ∧
            At g3 { P with next := 4#usize, fields := fs2 } :=
          ⟨_, he2, { depth := rfl, done := rfl, frame := by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len] }⟩
        exact ⟨{
          f := f, r := .Ok (), g' := g3, readFrom := hrf
          run := by unfold wrapEvents; rw [fold_app_ok _ _ g _ hA2, fold_one, hs3]
          okIff := ⟨fun _ => ⟨hfin, by rw [hx]⟩, fun _ => rfl⟩
          afterOk := fun _ => ⟨fs2, hat3⟩
        }⟩
      · simp only [hwl, ↓reduceIte] at hfc2
        have he2 := step_end_child g2 hc.tag sp 1#usize 2#usize hat2.depth (by simp) (by simp) (by simp) _ hat2.alg _
          hfin2 _ _ (fun _ => hfc2)
        exact ⟨{
          f := f, r := .Err .Length, g' := _, readFrom := hrf
          run := by unfold wrapEvents; rw [fold_app_ok _ _ g _ hA2, fold_one, he2]
          okIff := ⟨fun h => absurd h (by simp), fun ⟨_, h⟩ => by rw [hx] at h; simp at h; exact absurd h.symm hwl⟩
          afterOk := fun h => absurd h (by simp)
        }⟩
    | Err e =>
      have he2 := step_end_child g2 hc.tag sp 1#usize 2#usize hat2.depth (by simp) (by simp) (by simp) _ hat2.alg _
        hfin2 _ _ (fun _ => hfc2)
      exact ⟨{
        f := f, r := .Err e, g' := _, readFrom := hrf
        run := by unfold wrapEvents; rw [fold_app_ok _ _ g _ hA2, fold_one, he2]
        okIff := ⟨fun h => absurd h (by simp), fun ⟨_, h⟩ => by rw [hx] at h; simp at h⟩
        afterOk := fun h => absurd h (by simp)
      }⟩

/-- The curve, private-key length, and public-key rules for an ECPrivateKey. -/
structure EcCurveOk (k : Keys.EcPrivateKey) (c : Keys.Curve) : Prop where
  curveEq : Keys.curveOfParams k.parameters = some c
  keyLen : k.privateKey.length = c.privateKeyLength
  pubOk : ∀ bits, k.publicKey = some bits → ∀ e, ¬ Keys.EcPublicMust (some c) bits e

theorem ec_rules (km : Keys.KeyMath) (k : Keys.EcPrivateKey) :
    ((∀ e, ¬ Keys.EcKeyMust .standalone k e) ∧ ¬ Keys.EcKeyMay km .standalone k .unsupportedCurve) ↔
      (k.version = 1 ∧ ∃ c, EcCurveOk k c) := by
  constructor
  · rintro ⟨hm, hy⟩
    have hv := hm .unsupportedVersion; simp only [Keys.EcKeyMust, not_not] at hv
    have hmiss := hm .missingParameters; simp only [Keys.EcKeyMust, true_or, and_true] at hmiss
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hmiss
    have halg := hm .algorithmParameters
    simp only [Keys.EcKeyMust, hp, Option.some.injEq, exists_eq_left', not_not] at halg
    obtain ⟨o, ho⟩ := halg
    have hc : ∃ c, Keys.curveOfParams k.parameters = some c := by
      by_contra hno
      apply hy
      simp only [Keys.EcKeyMay, Keys.ecKeyParams, hp]
      exists p, o
      refine ⟨rfl, ho, fun c hco => hno ⟨c, ?_⟩⟩
      subst hco; rw [hp]; exact Keys.curveOfParams_of_oid ho
    obtain ⟨c, hcc⟩ := hc
    refine ⟨hv, c, {
      curveEq := hcc
      keyLen := by
        have := hm .privateKeyLength
        simp only [Keys.EcKeyMust, Keys.ecKeyCurve, Keys.ecKeyParams, hp, not_exists, not_and, not_not] at this
        rw [← hp] at this; exact this c hcc
      pubOk := fun bits hb e he => by
        cases e <;> simp only [Keys.EcPublicMust] at he
        have := hm .publicKeyFormat
        simp only [Keys.EcKeyMust, Keys.ecKeyCurve, Keys.ecKeyParams, hp, not_exists, not_and] at this
        rw [← hp, hcc] at this; exact this bits hb he
    }⟩
  · rintro ⟨hv, c, hok⟩
    obtain ⟨p, hp, hpo⟩ := Keys.curveOfParams_some hok.curveEq
    have hcc := hok.curveEq
    have hlen := hok.keyLen
    have hpub := hok.pubOk
    obtain ⟨v, pk, params, pub⟩ := k
    simp only at hv hlen hpub hp hcc ⊢
    subst hp
    refine ⟨fun e he => ?_, fun hy => ?_⟩
    · cases e <;> simp only [Keys.EcKeyMust, Keys.ecKeyCurve, Keys.ecKeyParams, hcc] at he <;> first
        | (obtain ⟨bits, hb, hm⟩ := he; exact hpub bits hb _ hm)
        | exact he hv
        | (obtain ⟨q, hq, hno⟩ := he; injection hq with hq; subst hq; exact hno ⟨_, hpo⟩)
        | (simp at he; done)
        | (obtain ⟨c', hc', hl⟩ := he; simp only [Option.some.injEq] at hc'; subst hc'; exact hl hlen)
        | (obtain ⟨o, ho, -⟩ := he; cases ho; done)
    · simp only [Keys.EcKeyMay, Keys.ecKeyParams] at hy
      exact absurd (Keys.otherNamedCurve_none hy) (by rw [hcc]; simp)

theorem pkl_eq (c : Keys.Curve) : c.privateKeyLength = c.fieldBytes := by cases c <;> decide +kernel

theorem curve_other (T : Asn1Spec.Tag) (b : List UInt8) (h : T ≠ ⟨.universal, 6⟩) :
    Keys.curveOfParams (some (.prim T b)) = none := by
  obtain ⟨cl, n⟩ := T
  unfold Keys.curveOfParams
  split
  · rename_i b' heq
    simp only [Option.some.injEq, Asn1Spec.Node.prim.injEq] at heq
    exact absurd heq.1 h
  · rfl

def ecEvents (h0 h1 h2 : Hdr) (sp : Span) (vc pk : List UInt8)
    (param : Option (Hdr × Hdr × List UInt8)) (pub : Option (Hdr × Hdr)) (bc : List UInt8) : List Ev :=
  (((([((.More (.Header h0 sp 0#usize), none) : Ev)] ++ primEvents h1 sp 1#usize vc) ++
    primEvents h2 sp 1#usize pk) ++
    (match param with | some hp => wrapEvents hp.1 hp.2.1 sp hp.2.2 | none => [])) ++
    (match pub with | some hq => wrapEvents hq.1 hq.2 sp bc | none => [])) ++
    [((.Last (.End h0.tag sp 0#usize), none) : Ev)]

theorem step_end_root_ec (g : keys.Get) (P : keys.Frame) (hat : At g P) (hk : P.kind = .EcPrivateKey)
    (t : fictionet_proto_asn1.asn1.Tag) (sp : Span) :
    ∃ r g', stepBase (.Ok (), g) (.Last (.End t sp 0#usize), none) = ok (r, g') ∧
      (r = .Ok () ↔ P.curve_len.val ≠ 0 ∧ P.key_len.val = P.curve_len.val) := by
  obtain ⟨g', h⟩ := step_end_root g t sp hat.depth P hat.frame _ (finish_ec_effect P hk)
  refine ⟨_, g', h, ?_⟩
  split_ifs <;> simp_all

theorem ec_run (g0 : keys.Get) (hg0 : keys.Get.new .EcPrivateKey = ok g0) (km : Keys.KeyMath)
    (h0 h1 h2 : Hdr) (sp : Span) (vc pk bc : List UInt8) (param : Option (Hdr × Hdr × List UInt8))
    (pub : Option (Hdr × Hdr)) (v : Int) (bits : List Bool)
    (ht0 : h0.tag = univ 16#u32 true) (ht1 : h1.tag = univ 2#u32) (ht2 : h2.tag = univ 4#u32)
    (hpc : ∀ hp, param = some hp → hp.1.tag = ctx 0#u32 true ∧ hp.2.1.tag.constructed = false)
    (hpq : ∀ hq, pub = some hq → hq.1.tag = ctx 1#u32 true ∧ hq.2.tag = univ 3#u32)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (hb : pub ≠ none → Asn1Spec.BitStr .der .universal 3 (.prim ⟨.universal, 3⟩ bc) bits)
    (hlv : vc.length ≤ Usize.max) (hlk : pk.length ≤ Usize.max) (hlb : bc.length ≤ Usize.max)
    (hlp : ∀ hp, param = some hp → hp.2.2.length ≤ Usize.max) :
    ∃ r g, (ecEvents h0 h1 h2 sp vc pk param pub bc).foldlM stepBase (.Ok (), g0) = ok (r, g) ∧
      (r = .Ok () ↔
        ((∀ e, ¬ Keys.EcKeyMust .standalone ⟨v, pk, param.map (fun hp => .prim (specTagBase hp.2.1.tag) hp.2.2),
            pub.map (fun _ => bits)⟩ e) ∧
          ¬ Keys.EcKeyMay km .standalone ⟨v, pk, param.map (fun hp => .prim (specTagBase hp.2.1.tag) hp.2.2),
            pub.map (fun _ => bits)⟩ .unsupportedCurve)) := by
  rw [ec_rules]; simp only
  obtain ⟨gn⟩ := get_new_effect .EcPrivateKey
  have hge : g0 = gn.g := by rw [gn.call] at hg0; simpa using hg0.symm
  subst hge
  have ht : kindTag gn.g.root = some h0.tag := by rw [gn.rootEq, ht0]; rfl
  have he1 := event_root_effect gn.g h0 sp false gn.depthEq ht (by rw [gn.rootEq]; decide)
  simp only [Bool.false_eq_true, ite_false] at he1
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { gn.g with frames := Std.Array.set gn.g.frames 0#usize (fresh gn.g.root 0#usize),
                       depth := 1#usize, done := false } := ⟨_, rfl⟩
  have hH : [((.More (.Header h0 sp 0#usize), none) : Ev)].foldlM stepBase (.Ok (), gn.g) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [stepBase, he1, hg1]
  have hat1 : At g1 (fresh .EcPrivateKey 0#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, gn.rootEq, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  obtain ⟨v1⟩ := run_version_ec g1 _ hat1 rfl rfl h1 ht1 sp vc v hv hlv
  unfold ecEvents
  by_cases hr1 : v1.r = .Ok ()
  · obtain ⟨fs1, ver, hat2⟩ := v1.afterOk hr1
    have hv1 := v1.okIff.mp hr1
    have hHV := fold_app_ok _ (primEvents h1 sp 1#usize vc) gn.g g1 hH
    rw [v1.run, hr1] at hHV
    obtain ⟨pk2⟩ := run_privkey_ec v1.g' _ hat2 rfl rfl h2 ht2 sp pk hlk
    have hHVK := fold_app_ok _ (primEvents h2 sp 1#usize pk) gn.g v1.g' hHV
    rw [pk2.run] at hHVK
    cases param with
    | none =>
      have hno : ¬ ∃ c, Keys.curveOfParams (none : Option Asn1Spec.Node) = some c := by simp [Keys.curveOfParams]
      have hHVKP : ((([((.More (.Header h0 sp 0#usize), none) : Ev)] ++ primEvents h1 sp 1#usize vc) ++
          primEvents h2 sp 1#usize pk) ++ []).foldlM stepBase (.Ok (), gn.g) = ok (.Ok (), pk2.g') := by
        rw [List.append_nil]; exact hHVK
      cases pub with
      | none =>
        obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_ec pk2.g' _ pk2.atState rfl h0.tag sp
        refine ⟨r5, g5, by rw [fold_app_ok _ _ gn.g pk2.g' (by rw [fold_app_ok _ _ gn.g pk2.g' hHVKP]; rfl), fold_one, hE], ?_⟩
        refine ⟨fun h => ?_, fun h => absurd h.2 (by rintro ⟨c, hok⟩; exact hno ⟨c, hok.curveEq⟩)⟩
        have := (hr5.mp h).1; simp [fresh] at this
      | some hq =>
        obtain ⟨htc, ht7⟩ := hpq hq rfl
        obtain ⟨p4⟩ := run_pubkey_ec pk2.g' _ pk2.atState rfl (Or.inl rfl) (by simp [fresh])
          hq.1 htc hq.2 ht7 sp bc hlb
        by_cases hr4 : p4.r = .Ok ()
        · obtain ⟨fs4, hat4⟩ := p4.afterOk hr4
          have hPK := p4.run; rw [hr4] at hPK
          obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_ec p4.g' _ hat4 rfl h0.tag sp
          refine ⟨r5, g5, by rw [fold_app_ok _ _ gn.g p4.g' (by rw [fold_app_ok _ _ gn.g pk2.g' hHVKP]; exact hPK), fold_one, hE], ?_⟩
          refine ⟨fun h => ?_, fun h => absurd h.2 (by rintro ⟨c, hok⟩; exact hno ⟨c, hok.curveEq⟩)⟩
          have := (hr5.mp h).1; simp [fresh] at this
        · refine ⟨p4.r, p4.g', fold_app_err _ _ gn.g p4.g' p4.r hr4 (by rw [fold_app_ok _ _ gn.g pk2.g' hHVKP]; exact p4.run), ?_⟩
          exact ⟨fun h => absurd h hr4, fun h => absurd h.2 (by rintro ⟨c, hok⟩; exact hno ⟨c, hok.curveEq⟩)⟩
    | some hp =>
      obtain ⟨hc, h4, pc⟩ := hp
      obtain ⟨htc, hcon⟩ := hpc _ rfl
      simp only at htc hcon
      obtain ⟨r3, g4, hP, hout3⟩ := run_params_ec pk2.g' _ pk2.atState rfl rfl hc htc h4 sp pc (hlp _ rfl)
      have e6 := spec_tag_univ h4.tag hcon 6#u32
      simp only [Option.map_some]
      by_cases ht6 : h4.tag = univ 6#u32
      · simp only [if_pos ht6] at hout3
        have hs6 : specTagBase h4.tag = ⟨.universal, 6⟩ := e6.mpr ht6
        rw [hs6]
        cases hcw : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
        | Err e =>
          rw [hcw] at hout3
          have hno : ¬ ∃ c, Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) = some c := by
            rw [curve_width_of, hcw]; simp
          refine ⟨r3, g4, fold_app_err _ _ gn.g g4 r3 hout3 (fold_app_err _ _ gn.g g4 r3 hout3
            (by rw [fold_app_ok _ _ gn.g pk2.g' hHVK]; exact hP)), ?_⟩
          simp only [hout3, false_iff]
          rintro ⟨-, c, hok⟩; exact hno ⟨c, hok.curveEq⟩
        | Ok w =>
          rw [hcw] at hout3
          obtain ⟨hr3, fs3, hat4⟩ := hout3; subst hr3
          obtain ⟨c, hcc, hwv⟩ := curve_width_val pc w hcw
          have hHVKP := fold_app_ok _ (wrapEvents hc h4 sp pc) gn.g pk2.g' hHVK
          rw [hP] at hHVKP
          have hfb : c.fieldBytes ≤ 66 := by cases c <;> decide
          have hfb0 : 0 < c.fieldBytes := by cases c <;> decide
          cases pub with
          | none =>
            obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_ec g4 _ hat4 rfl h0.tag sp
            refine ⟨r5, g5, by rw [fold_app_ok _ _ gn.g g4 (by rw [fold_app_ok _ _ gn.g g4 hHVKP]; rfl), fold_one, hE], ?_⟩
            simp only at hr5; rw [hr5]
            constructor
            · rintro ⟨-, hk⟩
              refine ⟨hv1, c, {
                curveEq := hcc
                keyLen := by rw [pkl_eq, ← hwv, ← pk2.klVal]; exact hk
                pubOk := fun bits' h' => by simp at h'
              }⟩
            · rintro ⟨-, c', hok⟩
              have hcc' := hok.curveEq
              rw [hcc] at hcc'; cases hcc'
              exact ⟨by omega, by rw [pk2.klVal, hwv, hok.keyLen, pkl_eq]⟩
          | some hq =>
            obtain ⟨htc5, ht7⟩ := hpq hq rfl
            obtain ⟨p6⟩ := run_pubkey_ec g4 _ hat4 rfl (Or.inr rfl) (by simp; omega)
              hq.1 htc5 hq.2 ht7 sp bc hlb
            have hpc' : (keys.Frame.finish p6.f = ok (.Ok ()) ∧ keys.point_length w p6.f.second = ok (.Ok p6.f.length)) ↔
                ∀ e, ¬ Keys.EcPublicMust (some c) bits e := by
              have hr := read_of _ _ _ _ p6.readFrom
              cases hb (by simp) with | prim hc' => exact point_core (Or.inl rfl) hr hc' c w hwv
            have hr6iff := p6.okIff; simp only at hr6iff; rw [hpc'] at hr6iff
            by_cases hr6 : p6.r = .Ok ()
            · obtain ⟨fs6, hat6⟩ := p6.afterOk hr6
              have hpm := hr6iff.mp hr6
              have hPK := p6.run; rw [hr6] at hPK
              obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_ec p6.g' _ hat6 rfl h0.tag sp
              refine ⟨r5, g5, by rw [fold_app_ok _ _ gn.g p6.g' (by rw [fold_app_ok _ _ gn.g g4 hHVKP]; exact hPK), fold_one, hE], ?_⟩
              simp only at hr5; rw [hr5]
              constructor
              · rintro ⟨-, hk⟩
                refine ⟨hv1, c, {
                  curveEq := hcc
                  keyLen := by rw [pkl_eq, ← hwv, ← pk2.klVal]; exact hk
                  pubOk := fun bits' h' => by simp only [Option.map_some, Option.some.injEq] at h'; subst h'; exact hpm
                }⟩
              · rintro ⟨-, c', hok⟩
                have hcc' := hok.curveEq
                rw [hcc] at hcc'; cases hcc'
                exact ⟨by omega, by rw [pk2.klVal, hwv, hok.keyLen, pkl_eq]⟩
            · refine ⟨p6.r, p6.g', fold_app_err _ _ gn.g p6.g' p6.r hr6 (by rw [fold_app_ok _ _ gn.g g4 hHVKP]; exact p6.run), ?_⟩
              simp only [hr6, false_iff]
              rintro ⟨-, c', hok⟩
              have hcc' := hok.curveEq
              rw [hcc] at hcc'; cases hcc'
              exact hr6 (hr6iff.mpr (hok.pubOk bits (by simp)))
      · simp only [if_neg ht6] at hout3
        have hn6 : specTagBase h4.tag ≠ ⟨.universal, 6⟩ := fun h' => ht6 (e6.mp h')
        refine ⟨r3, g4, fold_app_err _ _ gn.g g4 r3 hout3 (fold_app_err _ _ gn.g g4 r3 hout3
          (by rw [fold_app_ok _ _ gn.g pk2.g' hHVK]; exact hP)), ?_⟩
        simp only [hout3, false_iff]
        rintro ⟨-, c, hok⟩
        have hcc' := hok.curveEq
        rw [curve_other _ _ hn6] at hcc'
        simp at hcc'
  · refine ⟨v1.r, v1.g', ?_, ?_⟩
    · exact fold_app_err _ _ gn.g v1.g' v1.r hr1 (fold_app_err _ _ gn.g v1.g' v1.r hr1
        (fold_app_err _ _ gn.g v1.g' v1.r hr1 (fold_app_err _ _ gn.g v1.g' v1.r hr1
          (by rw [fold_app_ok _ _ gn.g g1 hH, v1.run]))))
    · simp only [hr1, false_iff]
      exact fun h => hr1 (v1.okIff.mpr h.1)

end KeysParseEc
