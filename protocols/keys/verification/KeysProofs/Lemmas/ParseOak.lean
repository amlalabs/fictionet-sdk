import KeysProofs.Lemmas.ParseBase

open Aeneas Aeneas.Std Result fictionet_proto_keys
open KeysProofs.Effect KeysChecks KeysParseBase

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

noncomputable section

namespace KeysParseOak

/-! ## Version, private key, and public key of a OneAsymmetricKey -/

/-- Outcome of running a version INTEGER inside a OneAsymmetricKey. -/
structure VersionOutcome (g : keys.Get) (parent : keys.Frame) (h : Hdr) (sp : Span)
    (vc : List UInt8) (v : Int) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (primEvents h sp 1#usize vc).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ (v = 0 ∨ v = 1)
  afterOk : r = .Ok () → ∃ fs ver, (ver.val : Int) = v ∧
    At g' { parent with next := 1#usize, version := ver, fields := fs }

theorem run_version (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 0#usize) (h : Hdr)
    (ht : h.tag = univ 2#u32) (sp : Span) (vc : List UInt8) (v : Int)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v) (hl : vc.length ≤ Usize.max) :
    Nonempty (VersionOutcome g parent h sp vc v) := by
  obtain ⟨hok, htw⟩ := uint_contents hv
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Version, 0#usize), { parent with next := 1#usize }) := by
    rw [adv_pki0_effect _ _ hk hn, finish_tag_effect _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (vc.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Version 0#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Version := hrf.kind
  have hlen : f.length.val = vc.length := by rw [hrf.length]; simp
  have hfirst : f.first = (vc.map octet).headD 0#u8 := hrf.first
  have hfin := finish_version_effect f hfk
  have hcond : (f.length.val = 1 ∧ f.first.val ≤ 1) ↔ (v = 0 ∨ v = 1) := by
    rw [← htw, version_contents hok, hlen]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [hfirst] at h2
      simp only [List.map_cons, List.map_nil, List.headD_cons, octet_val] at h2
      exact ⟨a, rfl, h2⟩
    · rintro ⟨a, rfl, ha⟩
      refine ⟨rfl, ?_⟩
      rw [hfirst]; simp only [List.map_cons, List.map_nil, List.headD_cons, octet_val]; exact ha
  by_cases hc : f.length.val = 1 ∧ f.first.val ≤ 1
  · rw [if_pos hc] at hfin
    have hpar : ({ g with
        frames := (g.frames.set 0#usize { parent with next := 1#usize }).set 1#usize f
        depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 1#usize } := by
      simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    obtain ⟨fs, hfc⟩ := fc_version_effect _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
      (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk])
    have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
    refine ⟨{
      r := .Ok (), g' := _, run := hrun'
      okIff := ⟨fun _ => hcond.mp hc, fun _ => rfl⟩
      afterOk := fun _ => ⟨fs, f.first, ?_, ?_⟩
    }⟩
    · obtain ⟨a, he, ha⟩ := (version_contents hok).mp (by rw [htw]; exact hcond.mp hc)
      subst he; rw [← htw, hfirst]
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton]
      rw [octet_val]; split <;> omega
    · exact at_after g parent _ f f hat (fun q => { q with fields := fs, version := f.first })
  · rw [if_neg hc] at hfin
    have hrun' := hrun (.Err .Version) (.Ok f) g hfin (fun h => absurd h (by simp))
    exact ⟨{
      r := .Err .Version, g' := _, run := hrun'
      okIff := ⟨fun h => absurd h (by simp), fun h => absurd (hcond.mpr h) hc⟩
      afterOk := fun h => absurd h (by simp)
    }⟩

theorem run_privkey (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 2#usize) (h : Hdr)
    (ht : h.tag = univ 4#u32) (sp : Span) (pk : List UInt8) (hl : pk.length ≤ Usize.max) :
    ∃ g' fs, (primEvents h sp 1#usize pk).foldlM stepBase (.Ok (), g) = ok (.Ok (), g') ∧
      At g' { parent with next := 3#usize, fields := fs } := by
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Octets, 2#usize), { parent with next := 3#usize }) := by
    rw [adv_pki2_effect _ _ hk hn, finish_tag_effect _ _ _ _ 3#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (pk.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Octets 2#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Octets := hrf.kind
  have hpar : ({ g with
      frames := (g.frames.set 0#usize { parent with next := 3#usize }).set 1#usize f
      depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 3#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_plain_effect _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) (hfk ▸ .octets (by simp [hk]))
  have hrun' := hrun (.Ok ()) _ _ (finish_simple_effect f (hfk ▸ .octets)) (fun _ => hfc)
  exact ⟨_, fs, hrun', at_after g parent _ f f hat (fun q => { q with fields := fs })⟩

/-- Outcome of running the publicKey `[1] IMPLICIT BIT STRING` of a OneAsymmetricKey. -/
structure PublicPkiOutcome (g : keys.Get) (parent : keys.Frame) (h : Hdr) (sp : Span)
    (bc : List UInt8) where
  f : keys.Frame
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  readFrom : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := parent.algorithm } (bc.map octet) f
  run : (primEvents h sp 1#usize bc).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ (keys.Frame.finish f = ok (.Ok ()) ∧
    keys.public_key_check parent.algorithm parent.curve_len f.length f.second = ok (.Ok ()))
  afterOk : r = .Ok () → ∃ fs, At g' { parent with next := 5#usize, fields := fs }

theorem run_public_pki (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 3#usize) (halg : parent.algorithm ≠ 1#u8)
    (hw : parent.curve_len.val ≤ 1000) (h : Hdr) (ht : h.tag = ctx 1#u32 false) (sp : Span)
    (bc : List UInt8) (hl : bc.length ≤ Usize.max) :
    Nonempty (PublicPkiOutcome g parent h sp bc) := by
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.ImplicitBits, 4#usize), { parent with next := 5#usize }) := by
    rw [adv_pki3_effect _ _ hk hn (by rw [ht]; decide), finish_tag_effect _ _ _ _ 5#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_public g h sp (bc.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame 4#usize _ hadv halg (by simpa using hl)
  have hfk : f.kind = .ImplicitBits := hrf.kind
  have hpar : ({ g with
      frames := (g.frames.set 0#usize { parent with next := 5#usize }).set 1#usize f
      depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 5#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  have hfin := finish_bits_effect f (Or.inr hfk)
  obtain ⟨x, hx⟩ := public_key_check_ok_effect parent.algorithm parent.curve_len f.length f.second hw
  have hpar5 : ({ parent with next := 5#usize } : keys.Frame).algorithm ≠ 1#u8 := halg
  obtain ⟨fs, hfc⟩ := fc_public_effect _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk]) hpar5 x hx
  by_cases hb : f.length.val < 2 ∨ f.first.val ≠ 0
  · rw [if_pos hb] at hfin
    have hrun' := hrun (.Err .Bits) (.Ok f) g hfin (fun h => absurd h (by simp))
    exact ⟨{
      f := f, r := .Err .Bits, g' := _, readFrom := hrf, run := hrun'
      okIff := ⟨fun h => absurd h (by simp), fun ⟨h, _⟩ => by rw [hfin] at h; simp at h⟩
      afterOk := fun h => absurd h (by simp)
    }⟩
  · rw [if_neg hb] at hfin
    cases x with
    | Ok _ =>
      have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
      exact ⟨{
        f := f, r := .Ok (), g' := _, readFrom := hrf, run := hrun'
        okIff := ⟨fun _ => ⟨hfin, hx⟩, fun _ => rfl⟩
        afterOk := fun _ => ⟨fs, at_after g parent _ f f hat (fun q => { q with fields := fs })⟩
      }⟩
    | Err e =>
      have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
      exact ⟨{
        f := f, r := .Err e, g' := _, readFrom := hrf, run := hrun'
        okIff := ⟨fun h => absurd h (by simp), fun ⟨_, h⟩ => by rw [hx] at h; simp at h⟩
        afterOk := fun h => absurd h (by simp)
      }⟩

/-! ## Public keys against RFC 5480 Section 2.2 and RFC 8410 Section 7 -/

theorem read_public {A : U8} {c : List U8} {f : keys.Frame}
    (h : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := A } c f) :
    Read .ImplicitBits 4#usize c { f with algorithm := 0#u8 } where
  kind := h.kind
  slot := h.slot
  result := h.result
  fields := h.fields
  next := h.next
  version := h.version
  algorithm := rfl
  curve_len := h.curve_len
  key_len := h.key_len
  length := h.length
  first := h.first
  second := h.second
  nonzero := h.nonzero
  oid := h.oid

theorem finish_clear (f : keys.Frame) (hk : f.kind = .ImplicitBits) :
    keys.Frame.finish { f with algorithm := 0#u8 } = keys.Frame.finish f := by
  rw [finish_bits_effect f (Or.inr hk), finish_bits_effect { f with algorithm := 0#u8 } (Or.inr hk)]

theorem public_ec (A : U8) (bc : List UInt8) (bits : List Bool) (f : keys.Frame)
    (hrf : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := A } (bc.map octet) f)
    (hb : Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits)
    (c : Keys.Curve) (w : Usize) (hw : w.val = c.fieldBytes) :
    (keys.Frame.finish f = ok (.Ok ()) ∧ keys.public_key_check 2#u8 w f.length f.second = ok (.Ok ())) ↔
      ∀ e, ¬ Keys.EcPublicMust (some c) bits e := by
  have hfb : c.fieldBytes ≤ 66 := by cases c <;> decide
  have hr := read_public hrf
  rw [public_key_check_ec_effect _ _ _ (by omega), ← finish_clear f hrf.kind]
  cases hb with
  | prim hc => exact point_core (Or.inr rfl) hr hc c w hw

def curveCode : Keys.CurveAlg → U8
  | .ed25519 => 3#u8
  | .x25519 => 4#u8
  | .x448 => 5#u8
  | .ed448 => 6#u8

theorem public_key_check_curve (a : Keys.CurveAlg) (w len : Usize) (x : U8) :
    keys.public_key_check (curveCode a) w len x = ok (.Ok ()) ↔ len.val = a.publicKeyLength + 1 := by
  have hne : curveCode a ≠ 2#u8 := by cases a <;> decide
  rw [public_key_check_curve_effect (curveCode a) w len x hne]
  cases a
  · simp only [curveCode, Keys.CurveAlg.publicKeyLength]; by_cases h : len.val = 33 <;> simp [h]
  · simp only [curveCode, Keys.CurveAlg.publicKeyLength]; by_cases h : len.val = 33 <;> simp [h]
  · simp only [curveCode, Keys.CurveAlg.publicKeyLength]; by_cases h : len.val = 57 <;> simp [h]
  · simp only [curveCode, Keys.CurveAlg.publicKeyLength]; by_cases h : len.val = 58 <;> simp [h]

theorem public_curve (a : Keys.CurveAlg) (bc : List UInt8) (bits : List Bool) (f : keys.Frame) (w : Usize)
    (hrf : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := curveCode a } (bc.map octet) f)
    (hb : Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits) :
    (keys.Frame.finish f = ok (.Ok ()) ∧ keys.public_key_check (curveCode a) w f.length f.second = ok (.Ok ())) ↔
      ∀ e, ¬ Keys.CurvePublicMust a bits e := by
  have hr := read_public hrf
  rw [public_key_check_curve, ← finish_clear f hrf.kind]
  have hmust : (∀ e, ¬ Keys.CurvePublicMust a bits e) ↔ bits.length = 8 * a.publicKeyLength := by
    constructor
    · intro h
      have := h .publicKeyFormat
      simp only [Keys.CurvePublicMust, ne_eq, not_not] at this
      exact this
    · intro h e; cases e <;> simp [Keys.CurvePublicMust, h]
  rw [hmust]
  have hlenf : f.length = ({ f with algorithm := 0#u8 } : keys.Frame).length := rfl
  rw [hlenf]
  generalize ({ f with algorithm := 0#u8 } : keys.Frame) = f0 at hr ⊢
  cases hb with
  | prim hc =>
  obtain ⟨bs⟩ := unpack_bitString hc
  rw [bs.eq] at hr
  have hlen : f0.length.val = bs.rest.length + 1 := by simpa using hr.length
  rw [bits_fin (Or.inr rfl) hr, hlen, congrArg List.length bs.bitsEq, List.length_take, octetBits_length]
  have := bs.unused.toNat_lt
  have := bs.unusedLe
  have hpl : 0 < a.publicKeyLength := by cases a <;> decide
  by_cases hr0 : bs.rest = []
  · rw [hr0]; simp; omega
  · have hrl : bs.rest.length ≥ 1 := by
      cases h : bs.rest with | nil => exact absurd h hr0 | cons _ _ => simp
    by_cases hu : bs.unused.toNat = 0
    · simp only [hr0, hu, ne_eq, not_true_eq_false, or_self, ↓reduceIte, true_and]; omega
    · simp only [hr0, hu, ne_eq, not_false_eq_true, or_true, ↓reduceIte, Result.ok.injEq,
        reduceCtorEq, false_and, false_iff]
      generalize bs.rest.length = R at hrl ⊢
      generalize bs.unused.toNat = U at hu ‹bs.unused.toNat ≤ 7› ⊢
      rw [Nat.min_def]
      split <;> omega

/-! ## The AlgorithmIdentifier of a OneAsymmetricKey -/

structure AtAlg (g : keys.Get) (P A : keys.Frame) : Prop where
  depth : g.depth = 2#usize
  done : g.done = false
  key : g.frames.val[0]? = some P
  alg : g.frames.val[1]? = some A

theorem run_alg_header (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 1#usize) (h : Hdr)
    (ht : h.tag = univ 16#u32 true) (sp : Span) :
    ∃ g', stepBase (.Ok (), g) (.More (.Header h sp 1#usize), none) = ok (.Ok (), g') ∧
      AtAlg g' { parent with next := 2#usize } (fresh .AlgorithmIdentifier 1#usize) := by
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.AlgorithmIdentifier, 1#usize), { parent with next := 2#usize }) := by
    rw [adv_pki1_effect _ _ hk hn, finish_tag_effect _ _ _ _ 2#usize (by simp)]
    simp [kindTag, ht]
  have he := event_child_effect g h sp 0#usize 1#usize 2#usize hat.depth (by simp) (by simp) (by simp)
    parent hat.frame _ _ _ hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with frames := (g.frames.set 0#usize { parent with next := 2#usize }).set 1#usize
                      (fresh .AlgorithmIdentifier 1#usize),
                    depth := 2#usize, done := false } := ⟨_, rfl⟩
  refine ⟨g1, by simp [stepBase, he, hg1],
    { depth := by rw [hg1]
      done := by rw [hg1]
      key := by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]
      alg := by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len] }⟩

theorem at_alg_after (g : keys.Get) (P A A' f f' : keys.Frame) (hat : AtAlg g P A)
    (upd : keys.Frame → keys.Frame) :
    AtAlg { { { g with frames := (g.frames.set 1#usize A').set 2#usize f, depth := 2#usize } with
            frames := ((g.frames.set 1#usize A').set 2#usize f).set 1#usize (upd A') } with
          frames := (((g.frames.set 1#usize A').set 2#usize f).set 1#usize (upd A')).set 2#usize f',
          done := false } P (upd A') :=
  ⟨rfl, rfl, by
    have hk := hat.key
    rw [List.getElem?_eq_getElem (by rw [frames_len]; omega)] at hk
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    exact Option.some.inj hk, by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩

theorem run_alg_oid (g : keys.Get) (P A : keys.Frame) (hat : AtAlg g P A)
    (hk : A.kind = .AlgorithmIdentifier) (hn : A.next = 0#usize) (h : Hdr) (ht : h.tag = univ 6#u32)
    (sp : Span) (oc : List UInt8) (o : Asn1Spec.Oid)
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o) (hl : oc.length ≤ Usize.max) :
    ∃ r g', (primEvents h sp 2#usize oc).foldlM stepBase (.Ok (), g) = ok (r, g') ∧
      (match algCode (Keys.classify o) with
        | .Ok code => r = .Ok () ∧ ∃ fs, AtAlg g' P { A with next := 1#usize, algorithm := code, fields := fs }
        | .Err _ => r ≠ .Ok ()) := by
  have hadv : keys.Frame.advance_tag A h.tag = ok (.Ok (.Oid, 0#usize), { A with next := 1#usize }) := by
    rw [adv_alg0_effect _ _ hk hn, finish_tag_effect _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (oc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
    (by simp) hat.depth hat.done A hat.alg .Oid 0#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Oid := hrf.kind
  have hcode : keys.Frame.algorithm_code f = ok (algCode (Keys.classify o)) := by
    rw [algorithm_code_read (read_of _ _ _ _ hrf), algorithm_class ho]
  have hpar : ({ g with
      frames := (g.frames.set 1#usize { A with next := 1#usize }).set 2#usize f
      depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { A with next := 1#usize } := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
  obtain ⟨fs, hfc⟩ := fc_alg_oid_effect _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
    (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk]) (by rw [hrf.slot]; rfl) _ hcode
  have hrun' := hrun (.Ok ()) _ _ (finish_simple_effect f (hfk ▸ .oid)) (fun _ => hfc)
  cases hc : algCode (Keys.classify o) with
  | Ok code =>
    rw [hc] at hrun'
    refine ⟨.Ok (), _, hrun', ?_⟩
    exact ⟨rfl, fs, at_alg_after g P A _ f f hat (fun q => { q with fields := fs, algorithm := code })⟩
  | Err e =>
    rw [hc] at hrun'
    exact ⟨.Err e, _, hrun', by simp⟩

theorem prim_err (g : keys.Get) (h : Hdr) (sp : Span) (d : Usize) (c : List UInt8) (e : keys.Error)
    (g' : keys.Get) (hs : stepBase (.Ok (), g) (.More (.Header h sp d), none) = ok (.Err e, g')) :
    (primEvents h sp d c).foldlM stepBase (.Ok (), g) = ok (.Err e, g') := by
  simp only [primEvents, List.cons_append, List.foldlM_cons, hs, bind_tc_ok, foldlM_err]

theorem run_alg_param (g : keys.Get) (P A : keys.Frame) (hat : AtAlg g P A)
    (hk : A.kind = .AlgorithmIdentifier) (hn : A.next = 1#usize) (h : Hdr) (sp : Span)
    (pc : List UInt8) (hl : pc.length ≤ Usize.max) :
    ∃ r g', (primEvents h sp 2#usize pc).foldlM stepBase (.Ok (), g) = ok (r, g') ∧
      (if A.algorithm = 1#u8 then
        (if h.tag = univ 5#u32 then r = .Ok () ∧ ∃ fs, AtAlg g' P { A with next := 2#usize, fields := fs }
         else r ≠ .Ok ())
      else
        (if h.tag = univ 6#u32 then
          (match curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
            | .Ok w => r = .Ok () ∧ ∃ fs, AtAlg g' P { A with next := 2#usize, curve_len := w, fields := fs }
            | .Err _ => r ≠ .Ok ())
         else r ≠ .Ok ())) := by
  have hadv := adv_alg1_effect A h.tag hk hn
  rw [finish_tag_effect _ _ _ _ 2#usize (by simp)] at hadv
  by_cases ha : A.algorithm = 1#u8
  · rw [if_pos ha] at hadv; simp only [if_pos ha]
    by_cases ht : h.tag = univ 5#u32
    · simp only [if_pos ht]
      rw [if_pos (Or.inl (by rw [ht]; rfl))] at hadv
      obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (pc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
        (by simp) hat.depth hat.done A hat.alg .Null 1#usize _ hadv (by decide) (by simpa using hl)
      have hfk : f.kind = .Null := hrf.kind
      have hpar : ({ g with
          frames := (g.frames.set 1#usize { A with next := 2#usize }).set 2#usize f
          depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { A with next := 2#usize } := by
        simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
      obtain ⟨fs, hfc⟩ := fc_plain_effect _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
        (by rw [hrf.slot]; simp [fresh]) (hfk ▸ .null)
      have hrun' := hrun (.Ok ()) _ _ (finish_simple_effect f (hfk ▸ .null)) (fun _ => hfc)
      refine ⟨.Ok (), _, hrun', ?_⟩
      exact ⟨rfl, fs, at_alg_after g P A _ f f hat (fun q => { q with fields := fs })⟩
    · simp only [if_neg ht]
      have hne : ¬ (kindTag .Null = some h.tag ∨ kindTag .Null = none) := by
        simp only [kindTag]; simp; exact fun h' => ht h'.symm
      rw [if_neg hne] at hadv
      obtain ⟨g', hs⟩ := step_child_err g h sp 1#usize 2#usize hat.depth (by simp) (by simp) A hat.alg
        _ _ hadv
      exact ⟨_, _, prim_err g h sp 2#usize pc _ g' hs, by simp⟩
  · rw [if_neg ha] at hadv; simp only [if_neg ha]
    by_cases ht : h.tag = univ 6#u32
    · simp only [if_pos ht]
      rw [if_pos (Or.inl (by rw [ht]; rfl))] at hadv
      obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (pc.map octet) 1#usize 2#usize 3#usize (by simp) (by simp)
        (by simp) hat.depth hat.done A hat.alg .Oid 1#usize _ hadv (by decide) (by simpa using hl)
      have hfk : f.kind = .Oid := hrf.kind
      have hpar : ({ g with
          frames := (g.frames.set 1#usize { A with next := 2#usize }).set 2#usize f
          depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? = some { A with next := 2#usize } := by
        simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
      have hw : keys.Frame.curve_width f =
          ok (curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)))) := by
        rw [curve_width_read (read_of _ _ _ _ hrf), curve_class]
      obtain ⟨fs, hfc⟩ := fc_param_oid_effect _ sp 1#usize 2#usize (by simp) (by simp) _ f hpar
        (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk]) (by rw [hrf.slot]; rfl) _ hw
      have hrun' := hrun (.Ok ()) _ _ (finish_simple_effect f (hfk ▸ .oid)) (fun _ => hfc)
      cases hc : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
      | Ok w =>
        rw [hc] at hrun'
        refine ⟨.Ok (), _, hrun', ?_⟩
        exact ⟨rfl, fs, at_alg_after g P A _ f f hat (fun q => { q with fields := fs, curve_len := w })⟩
      | Err e =>
        rw [hc] at hrun'
        exact ⟨.Err e, _, hrun', by simp⟩
    · simp only [if_neg ht]
      have hne : ¬ (kindTag .Oid = some h.tag ∨ kindTag .Oid = none) := by
        simp only [kindTag]; simp; exact fun h' => ht h'.symm
      rw [if_neg hne] at hadv
      obtain ⟨g', hs⟩ := step_child_err g h sp 1#usize 2#usize hat.depth (by simp) (by simp) A hat.alg
        _ _ hadv
      exact ⟨_, _, prim_err g h sp 2#usize pc _ g' hs, by simp⟩

/-- Outcome of closing an AlgorithmIdentifier. -/
structure AlgEndOutcome (g : keys.Get) (P A : keys.Frame) (t : fictionet_proto_asn1.asn1.Tag)
    (sp : Span) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  stepEq : stepBase (.Ok (), g) (.More (.End t sp 1#usize), none) = ok (r, g')
  okIff : r = .Ok () ↔ (A.algorithm.val ≠ 0 ∧ A.next.val =
    (if A.algorithm.val = 1 ∨ A.algorithm.val = 2 then 2 else 1))
  afterOk : r = .Ok () → ∃ fs, At g' { P with algorithm := A.algorithm, curve_len := A.curve_len, fields := fs }

theorem run_alg_end (g : keys.Get) (P A : keys.Frame) (hat : AtAlg g P A)
    (hk : A.kind = .AlgorithmIdentifier) (hP : P.kind = .PrivateKeyInfo) (hslot : A.slot = 1#usize)
    (t : fictionet_proto_asn1.asn1.Tag) (sp : Span) :
    Nonempty (AlgEndOutcome g P A t sp) := by
  have hfin := finish_algid_effect A hk
  obtain ⟨fs, hfc⟩ := fc_algid_effect { g with depth := 1#usize } sp 0#usize 1#usize (by simp) (by simp) P A
    hat.key (by rw [hslot]; simp) hk hP
  by_cases hc : A.algorithm.val ≠ 0 ∧ A.next.val = (if A.algorithm.val = 1 ∨ A.algorithm.val = 2 then 2 else 1)
  · rw [if_pos hc] at hfin
    have he := step_end_child g t sp 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) A hat.alg _ hfin
      _ _ (fun _ => hfc)
    exact ⟨{
      r := .Ok (), g' := _, stepEq := he
      okIff := ⟨fun _ => hc, fun _ => rfl⟩
      afterOk := fun _ => ⟨fs, rfl, rfl, by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
    }⟩
  · rw [if_neg hc] at hfin
    have he := step_end_child g t sp 1#usize 2#usize hat.depth (by simp) (by simp) (by simp) A hat.alg _ hfin
      (.Ok A) g (fun h => absurd h (by simp))
    exact ⟨{
      r := .Err .Algorithm, g' := _, stepEq := he
      okIff := ⟨fun h => absurd h (by simp), fun h => absurd h hc⟩
      afterOk := fun h => absurd h (by simp)
    }⟩

theorem alg_rules (o : Asn1Spec.Oid) (hpss : Keys.classify o ≠ .rsaPss) (params : Option Asn1Spec.Node) :
    ((∀ e, ¬ Keys.AlgMust .der ⟨o, params⟩ e) ∧ (∀ e, ¬ Keys.AlgMay .der ⟨o, params⟩ e)) ↔
      (match Keys.classify o with
        | .rsa => ∃ p, params = some p ∧ Asn1Spec.NullNode p
        | .ec _ => ∃ c, Keys.curveOfParams params = some c
        | .curve _ => params = none
        | _ => False) := by
  have must : ∀ e, Keys.AlgMust .der ⟨o, params⟩ e → e = .algorithmParameters := by
    intro e h; cases e <;> simp_all [Keys.AlgMust]
  cases hc : Keys.classify o with
  | rsa =>
    constructor
    · rintro ⟨h1, -⟩; simpa [Keys.AlgMust, hc] using h1 .algorithmParameters
    · intro hp
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have := must e he; subst this; simp only [Keys.AlgMust, hc] at he; exact he hp
      · cases e <;> simp [Keys.AlgMay, hc] at he
  | rsaPss => exact absurd hc hpss
  | ec x =>
    constructor
    · rintro ⟨h1, h2⟩
      have m := h1 .algorithmParameters
      have y := h2 .unsupportedCurve
      simp only [Keys.AlgMust, hc, not_or, not_exists, not_and, not_not] at m
      simp only [Keys.AlgMay, hc, exists_const, true_and] at y
      obtain ⟨hne, hoid⟩ := m
      obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨o', ho'⟩ : ∃ o', Asn1Spec.OidNode p o' := by
        by_contra hh; exact hoid p rfl (fun x hx => hh ⟨x, hx⟩)
      by_contra hno
      apply y
      refine ⟨⟨x, rfl⟩, ?_⟩
      exists p, o'
      refine ⟨rfl, ho', fun c hcc => hno ⟨c, ?_⟩⟩
      subst hcc; exact Keys.curveOfParams_of_oid ho'
    · rintro ⟨c, hcc⟩
      obtain ⟨p, rfl, hp⟩ := Keys.curveOfParams_some hcc
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have := must e he; subst this
        simp only [Keys.AlgMust, hc] at he
        rcases he with he | ⟨q, hq, hno⟩
        · simp at he
        · cases hq; exact hno ⟨_, hp⟩
      · cases e <;> simp [Keys.AlgMay, hc] at he
        exact absurd (Keys.otherNamedCurve_none he) (by rw [hcc]; simp)
  | curve a =>
    constructor
    · rintro ⟨h1, -⟩; simpa [Keys.AlgMust, hc] using h1 .algorithmParameters
    · intro hp
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have := must e he; subst this; simp only [Keys.AlgMust, hc] at he; exact he hp
      · cases e <;> simp [Keys.AlgMay, hc] at he
  | unknown =>
    simp only [iff_false, not_and, not_forall, not_not]
    intro _; exact ⟨.unsupportedAlgorithm, by simp [Keys.AlgMay, hc]⟩

theorem alg_code_facts {c : Keys.AlgClass} {code : U8} (h : algCode c = .Ok code) :
    code.val ≠ 0 ∧ (code = 1#u8 ↔ c = .rsa) ∧ ((code.val = 1 ∨ code.val = 2) ↔ (c = .rsa ∨ ∃ x, c = .ec x)) ∧
      (code.val = 2 ↔ ∃ x, c = .ec x) := by
  rcases c with _ | _ | x | a | _ <;> simp [algCode] at h
  · subst h; refine ⟨by decide, by simp, by simp, by simp⟩
  · subst h; refine ⟨by decide, by simp, by simp, by simp⟩
  · rcases a <;> simp at h <;> subst h <;> refine ⟨by decide, by simp, by simp, by simp⟩

def algEvents (h2 h3 : Hdr) (sp : Span) (oc : List UInt8) (param : Option (Hdr × List UInt8)) : List Ev :=
  ([((.More (.Header h2 sp 1#usize), none) : Ev)] ++ primEvents h3 sp 2#usize oc) ++
    (match param with | some hp => primEvents hp.1 sp 2#usize hp.2 | none => []) ++
    [((.More (.End h2.tag sp 1#usize), none) : Ev)]

theorem run_algid_raw (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 1#usize) (h2 h3 : Hdr)
    (ht2 : h2.tag = univ 16#u32 true) (ht3 : h3.tag = univ 6#u32) (sp : Span) (oc : List UInt8)
    (o : Asn1Spec.Oid) (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o)
    (hl : oc.length ≤ Usize.max) (param : Option (Hdr × List UInt8))
    (hpl : ∀ hp, param = some hp → hp.2.length ≤ Usize.max) :
    ∃ r g', (algEvents h2 h3 sp oc param).foldlM stepBase (.Ok (), g) = ok (r, g') ∧
      (match algCode (Keys.classify o) with
        | .Err _ => r ≠ .Ok ()
        | .Ok code =>
          match param with
          | none => (r = .Ok () ↔ ¬ (code.val = 1 ∨ code.val = 2)) ∧
              (r = .Ok () → ∃ fs, At g' { parent with next := 2#usize, algorithm := code, curve_len := 0#usize, fields := fs })
          | some (h4, pc) =>
            if code = 1#u8 then
              (r = .Ok () ↔ h4.tag = univ 5#u32) ∧
              (r = .Ok () → ∃ fs, At g' { parent with next := 2#usize, algorithm := code, curve_len := 0#usize, fields := fs })
            else if h4.tag = univ 6#u32 then
              (match curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
                | .Ok w => (r = .Ok () ↔ code.val = 2) ∧
                    (r = .Ok () → ∃ fs, At g' { parent with next := 2#usize, algorithm := code, curve_len := w, fields := fs })
                | .Err _ => r ≠ .Ok ())
            else r ≠ .Ok ()) := by
  obtain ⟨g1, hs1, hat1⟩ := run_alg_header g parent hat hk hn h2 ht2 sp
  obtain ⟨r2, g2, hrun2, hout2⟩ := run_alg_oid g1 _ _ hat1 rfl rfl h3 ht3 sp oc o ho hl
  have h1 : [((.More (.Header h2 sp 1#usize), none) : Ev)].foldlM stepBase (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one, hs1]
  unfold algEvents
  have hA : ∀ r g', (primEvents h3 sp 2#usize oc).foldlM stepBase (.Ok (), g1) = ok (r, g') →
      ([((.More (.Header h2 sp 1#usize), none) : Ev)] ++ primEvents h3 sp 2#usize oc).foldlM stepBase (.Ok (), g) =
        ok (r, g') := fun r g' h => by rw [fold_app_ok _ _ g g1 h1, h]
  cases hc : algCode (Keys.classify o) with
  | Err e =>
    rw [hc] at hout2
    refine ⟨r2, g2, ?_, hout2⟩
    rw [fold_app_err _ _ g g2 r2 hout2 (fold_app_err _ _ g g2 r2 hout2 (hA r2 g2 hrun2))]
  | Ok code =>
    rw [hc] at hout2
    obtain ⟨hr2, fs1, hat2⟩ := hout2; subst hr2
    have hA2 := hA _ _ hrun2
    obtain ⟨hc0, hc1, hc12, hc2⟩ := alg_code_facts hc
    cases param with
    | none =>
      obtain ⟨e4⟩ := run_alg_end g2 _ _ hat2 rfl (by simp [hk]) rfl h2.tag sp
      refine ⟨e4.r, e4.g', ?_, ?_⟩
      · rw [fold_app_ok _ _ g g2 (by rw [fold_app_ok _ _ g g2 hA2]; rfl), fold_one, e4.stepEq]
      · have hok4 := e4.okIff; have hst4 := e4.afterOk
        simp only [fresh] at hok4 hst4
        have h11 : (1#usize : Usize).val = 1 := by simp
        rw [h11] at hok4
        refine ⟨⟨fun h => ?_, fun h => hok4.mpr ⟨hc0, by rw [if_neg h]⟩⟩, fun h => hst4 h⟩
        have := (hok4.mp h).2; by_contra hh; rw [if_pos hh] at this; omega
    | some hp =>
      obtain ⟨h4, pc⟩ := hp
      obtain ⟨r3, g3, hrun3, hout3⟩ := run_alg_param g2 _ _ hat2 rfl rfl h4 sp pc (hpl _ rfl)
      simp only [fresh] at hout3
      have hB : ∀ r g', (primEvents h4 sp 2#usize pc).foldlM stepBase (.Ok (), g2) = ok (r, g') →
          (([((.More (.Header h2 sp 1#usize), none) : Ev)] ++ primEvents h3 sp 2#usize oc) ++
            primEvents h4 sp 2#usize pc).foldlM stepBase (.Ok (), g) = ok (r, g') :=
        fun r g' h => by rw [fold_app_ok _ _ g g2 hA2, h]
      have h11 : (2#usize : Usize).val = 2 := by simp
      by_cases h1 : code = 1#u8
      · simp only [h1, ↓reduceIte] at hout3 ⊢
        by_cases ht : h4.tag = univ 5#u32
        · simp only [ht, ↓reduceIte] at hout3
          obtain ⟨hr3, fs3, hat3⟩ := hout3; subst hr3
          obtain ⟨e4⟩ := run_alg_end g3 _ _ hat3 rfl (by simp [hk]) rfl h2.tag sp
          have hok4 := e4.okIff; simp only [h11] at hok4
          have hr4 : e4.r = .Ok () := hok4.mpr ⟨by simp, by simp⟩
          exists e4.r, e4.g'
          refine ⟨?_, ⟨fun _ => ht, fun _ => hr4⟩, fun _ => e4.afterOk hr4⟩
          rw [fold_app_ok _ _ g g3 (hB _ _ hrun3), fold_one, e4.stepEq]
        · simp only [ht, ↓reduceIte] at hout3
          exists r3, g3
          refine ⟨fold_app_err _ _ g g3 r3 hout3 (hB _ _ hrun3),
            ⟨fun h => absurd h hout3, fun h => absurd h ht⟩, fun h => absurd h hout3⟩
      · simp only [h1, ↓reduceIte] at hout3 ⊢
        by_cases ht : h4.tag = univ 6#u32
        · simp only [ht, ↓reduceIte] at hout3 ⊢
          cases hw : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
          | Ok w =>
            rw [hw] at hout3
            obtain ⟨hr3, fs3, hat3⟩ := hout3; subst hr3
            obtain ⟨e4⟩ := run_alg_end g3 _ _ hat3 rfl (by simp [hk]) rfl h2.tag sp
            have hok4 := e4.okIff; simp only [h11] at hok4
            exists e4.r, e4.g'
            refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, fun h => e4.afterOk h⟩
            · rw [fold_app_ok _ _ g g3 (hB _ _ hrun3), fold_one, e4.stepEq]
            · have := (hok4.mp h).2; by_contra hh
              have h1' : code.val ≠ 1 := fun h' => h1 (UScalar.eq_of_val_eq (by simpa using h'))
              rw [if_neg (by omega)] at this; omega
            · exact hok4.mpr ⟨hc0, by rw [if_pos (Or.inr h)]⟩
          | Err e =>
            rw [hw] at hout3
            exact ⟨r3, g3, fold_app_err _ _ g g3 r3 hout3 (hB _ _ hrun3), hout3⟩
        · simp only [ht, ↓reduceIte] at hout3 ⊢
          exact ⟨r3, g3, fold_app_err _ _ g g3 r3 hout3 (hB _ _ hrun3), hout3⟩

theorem curve_width_of (pc : List UInt8) :
    (∃ c, Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) = some c) ↔
      ∃ w, curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) = .Ok w := by
  cases h : Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) with
  | none => simp [curveWidth]
  | some c => cases c <;> simp [curveWidth]

theorem curve_width_val (pc : List UInt8) (w : Usize)
    (h : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) = .Ok w) :
    ∃ c, Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) = some c ∧ w.val = c.fieldBytes := by
  cases hc : Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) with
  | none => rw [hc] at h; simp [curveWidth] at h
  | some c =>
    rw [hc] at h; refine ⟨c, rfl, ?_⟩
    cases c <;> simp [curveWidth] at h <;> subst h <;> rfl

/-- Post-state of an accepted AlgorithmIdentifier. -/
structure AlgIdOk (g' : keys.Get) (parent : keys.Frame) (o : Asn1Spec.Oid)
    (param : Option (Hdr × List UInt8)) where
  fs : Std.Array Span 10#usize
  code : U8
  w : Usize
  codeEq : algCode (Keys.classify o) = .Ok code
  wLe : w.val ≤ 66
  ecCurve : ∀ x, Keys.classify o = .ec x →
    ∃ c, Keys.curveOfParams (param.map (fun hp => .prim (specTagBase hp.1.tag) hp.2)) = some c ∧
      w.val = c.fieldBytes
  atState : At g' { parent with next := 2#usize, algorithm := code, curve_len := w, fields := fs }

/-- Outcome of running the AlgorithmIdentifier of a OneAsymmetricKey. -/
structure AlgIdOutcome (g : keys.Get) (parent : keys.Frame) (h2 h3 : Hdr) (sp : Span)
    (oc : List UInt8) (o : Asn1Spec.Oid) (param : Option (Hdr × List UInt8)) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (algEvents h2 h3 sp oc param).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔
    ((∀ e, ¬ Keys.AlgMust .der ⟨o, param.map (fun hp => .prim (specTagBase hp.1.tag) hp.2)⟩ e) ∧
     (∀ e, ¬ Keys.AlgMay .der ⟨o, param.map (fun hp => .prim (specTagBase hp.1.tag) hp.2)⟩ e))
  afterOk : r = .Ok () → Nonempty (AlgIdOk g' parent o param)

theorem run_algid (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .PrivateKeyInfo) (hn : parent.next = 1#usize) (h2 h3 : Hdr)
    (ht2 : h2.tag = univ 16#u32 true) (ht3 : h3.tag = univ 6#u32) (sp : Span) (oc : List UInt8)
    (o : Asn1Spec.Oid) (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o)
    (hpss : Keys.classify o ≠ .rsaPss) (hl : oc.length ≤ Usize.max)
    (param : Option (Hdr × List UInt8))
    (hpl : ∀ hp, param = some hp → hp.2.length ≤ Usize.max)
    (hpc : ∀ hp, param = some hp → hp.1.tag.constructed = false)
    (hp5 : ∀ hp, param = some hp → specTagBase hp.1.tag = Asn1Spec.Tag.univ 5 → hp.2 = []) :
    Nonempty (AlgIdOutcome g parent h2 h3 sp oc o param) := by
  obtain ⟨r, g', hrun, hout⟩ := run_algid_raw g parent hat hk hn h2 h3 ht2 ht3 sp oc o ho hl param hpl
  refine ⟨{ r := r, g' := g', run := hrun, okIff := ?_, afterOk := ?_ }⟩
  all_goals
    cases hc : algCode (Keys.classify o) with
    | Err e =>
      rw [hc] at hout
      have hcl : Keys.classify o = .unknown := by
        revert hc hpss; cases Keys.classify o <;> simp [algCode]; rename_i a; cases a <;> simp
      first
        | (rw [alg_rules o hpss, hcl]; exact ⟨fun h => absurd h hout, fun h => h.elim⟩)
        | (intro h; exact absurd h hout)
    | Ok code =>
      rw [hc] at hout
      obtain ⟨hc0, hc1, hc12, hc2⟩ := alg_code_facts hc
      cases param with
      | none =>
        obtain ⟨hiff, hst⟩ := hout
        first
          | (rw [alg_rules o hpss, hiff]
             rcases hcc : Keys.classify o with _ | _ | x | a | _
             · simp [hcc] at hc12; simp [hc12]
             · exact absurd hcc hpss
             · simp [hcc] at hc12; simp [hc12, Keys.curveOfParams]
             · simp [hcc] at hc12; simp [hc12]
             · rw [hcc] at hc; simp [algCode] at hc)
          | (intro h; obtain ⟨fs, hat'⟩ := hst h
             exact ⟨{
               fs := fs, code := code, w := 0#usize, codeEq := hc, wLe := by simp
               ecCurve := fun x hx => absurd (hc12.mpr (Or.inr ⟨x, hx⟩)) (hiff.mp h)
               atState := hat'
             }⟩)
      | some hp =>
        obtain ⟨h4, pc⟩ := hp
        have hcon := hpc _ rfl; have h5 := hp5 _ rfl
        simp only at hout h5 hcon
        have e5 := spec_tag_univ h4.tag hcon 5#u32
        have e6 := spec_tag_univ h4.tag hcon 6#u32
        by_cases h1 : code = 1#u8
        · simp only [h1, ↓reduceIte] at hout
          obtain ⟨hiff, hst⟩ := hout
          have hrsa : Keys.classify o = .rsa := hc1.mp h1
          first
            | (rw [alg_rules o hpss, hiff]; simp only [Option.map_some, hrsa]
               constructor
               · intro ht; have hs := e5.mpr ht
                 refine ⟨_, rfl, ?_⟩
                 show Asn1Spec.NullNode (.prim (specTagBase h4.tag) pc)
                 rw [hs, h5 hs]; rfl
               · rintro ⟨p, hp, hn⟩; cases hp
                 simp only [Asn1Spec.NullNode, Asn1Spec.Node.prim.injEq] at hn
                 exact e5.mp hn.1)
            | (intro h; obtain ⟨fs, hat'⟩ := hst h
               exact ⟨{
                 fs := fs, code := code, w := 0#usize, codeEq := hc, wLe := by simp
                 ecCurve := fun x hx => by rw [hrsa] at hx; simp at hx
                 atState := by rw [h1]; exact hat'
               }⟩)
        · simp only [h1, ↓reduceIte] at hout
          have hnr : Keys.classify o ≠ .rsa := fun h => h1 (hc1.mpr h)
          by_cases ht : h4.tag = univ 6#u32
          · simp only [ht, ↓reduceIte] at hout
            have hs6 : specTagBase h4.tag = ⟨.universal, 6⟩ := e6.mpr ht
            cases hw : curveWidth (Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc))) with
            | Ok w =>
              rw [hw] at hout
              obtain ⟨hiff, hst⟩ := hout
              obtain ⟨c, hcw, hwv⟩ := curve_width_val pc w hw
              first
                | (rw [alg_rules o hpss, hiff]; simp only [Option.map_some, hs6]
                   rcases hcc : Keys.classify o with _ | _ | x | a | _
                   · exact absurd hcc hnr
                   · exact absurd hcc hpss
                   · simp only [hcc] at hc2; simp only [hc2]; exact ⟨fun _ => ⟨c, hcw⟩, fun _ => ⟨x, rfl⟩⟩
                   · simp only [hcc] at hc2; simp [hc2]
                   · rw [hcc] at hc; simp [algCode] at hc)
                | (intro h; obtain ⟨fs, hat'⟩ := hst h
                   have hfb : c.fieldBytes ≤ 66 := by cases c <;> decide
                   exact ⟨{
                     fs := fs, code := code, w := w, codeEq := hc, wLe := by omega
                     ecCurve := fun x hx => ⟨c, by simp only [Option.map_some, hs6]; exact hcw, hwv⟩
                     atState := hat'
                   }⟩)
            | Err e =>
              rw [hw] at hout
              have hno : ¬ ∃ c, Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ pc)) = some c := by
                rw [curve_width_of, hw]; simp
              first
                | (rw [alg_rules o hpss]; simp only [Option.map_some, hs6]
                   refine ⟨fun h => absurd h hout, fun h => ?_⟩
                   rcases hcc : Keys.classify o with _ | _ | x | a | _ <;> rw [hcc] at h
                   · exact absurd hcc hnr
                   · exact absurd hcc hpss
                   · exact absurd h hno
                   · simp at h
                   · exact h.elim)
                | (intro h; exact absurd h hout)
          · simp only [ht, ↓reduceIte] at hout
            first
              | (rw [alg_rules o hpss]; simp only [Option.map_some]
                 refine ⟨fun h => absurd h hout, fun h => ?_⟩
                 have hn6 : specTagBase h4.tag ≠ ⟨.universal, 6⟩ := fun h' => ht (e6.mp h')
                 rcases hcc : Keys.classify o with _ | _ | x | a | _ <;> rw [hcc] at h
                 · exact absurd hcc hnr
                 · exact absurd hcc hpss
                 · obtain ⟨c, hcc'⟩ := h
                   exact absurd (KeysChecks.curveOfParams_prim_tag hcc').1 hn6
                 · simp at h
                 · exact h.elim)
              | (intro h; exact absurd h hout)

/-! ## A whole OneAsymmetricKey -/

def oakEvents (h0 h1 h2 h3 h5 h6 : Hdr) (sp : Span) (vc oc pk bc : List UInt8)
    (param : Option (Hdr × List UInt8)) (pub : Bool) : List Ev :=
  (((([((.More (.Header h0 sp 0#usize), none) : Ev)] ++ primEvents h1 sp 1#usize vc) ++
    algEvents h2 h3 sp oc param) ++ primEvents h5 sp 1#usize pk) ++
    (if pub then primEvents h6 sp 1#usize bc else [])) ++ [((.Last (.End h0.tag sp 0#usize), none) : Ev)]

def pubRuleBase (k : Keys.RawOak) (e : Keys.Error) : Prop :=
  match Keys.classify k.privateKeyAlgorithm.algorithm with
  | .ec _ => ∃ b, k.publicKey = some b ∧ Keys.EcPublicMust (Keys.oakOuterCurve k) b e
  | .curve a => ∃ b, k.publicKey = some b ∧ Keys.CurvePublicMust a b e
  | _ => False

/-- Acceptance condition for a OneAsymmetricKey without attributes. -/
structure OakAccepted (v : Int) (alg : Keys.AlgId) (key : Keys.RawOak) : Prop where
  noVerMismatch : ¬ Keys.OakMust .der key .versionMismatch
  noAlgMust : ∀ e, ¬ Keys.AlgMust .der alg e
  noAlgMay : ∀ e, ¬ Keys.AlgMay .der alg e
  noPubRule : ∀ e, ¬ pubRuleBase key e
  ver01 : v = 0 ∨ v = 1

theorem alg_code_curve (a : Keys.CurveAlg) : algCode (.curve a) = .Ok (curveCode a) := by
  cases a <;> rfl

theorem step_end_root' (g : keys.Get) (P : keys.Frame) (hat : At g P) (hk : P.kind = .PrivateKeyInfo)
    (t : fictionet_proto_asn1.asn1.Tag) (sp : Span) :
    ∃ r g', stepBase (.Ok (), g) (.Last (.End t sp 0#usize), none) = ok (r, g') ∧
      (r = .Ok () ↔ ¬ P.next.val < 3 ∧ ¬ (P.version.val = 0 ∧ P.next.val = 5)) := by
  obtain ⟨g', h⟩ := step_end_root g t sp hat.depth P hat.frame _ (finish_pki_effect P hk)
  refine ⟨_, g', h, ?_⟩
  split_ifs <;> simp_all

theorem oak_run (g0 : keys.Get) (hg0 : keys.Get.new .PrivateKeyInfo = ok g0)
    (h0 h1 h2 h3 h5 h6 : Hdr) (sp : Span) (vc oc pk bc : List UInt8)
    (param : Option (Hdr × List UInt8)) (pub : Bool) (v : Int) (o : Asn1Spec.Oid) (bits : List Bool)
    (ht0 : h0.tag = univ 16#u32 true) (ht1 : h1.tag = univ 2#u32) (ht2 : h2.tag = univ 16#u32 true)
    (ht3 : h3.tag = univ 6#u32) (ht5 : h5.tag = univ 4#u32) (ht6 : h6.tag = ctx 1#u32 false)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o)
    (hpc : ∀ hp, param = some hp → hp.1.tag.constructed = false)
    (hp5 : ∀ hp, param = some hp → specTagBase hp.1.tag = Asn1Spec.Tag.univ 5 → hp.2 = [])
    (hb : pub = true → Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits)
    (hpss : Keys.classify o ≠ .rsaPss) (hrsa : Keys.classify o = .rsa → pub = false)
    (hlv : vc.length ≤ Usize.max) (hlo : oc.length ≤ Usize.max) (hlk : pk.length ≤ Usize.max)
    (hlb : bc.length ≤ Usize.max) (hlp : ∀ hp, param = some hp → hp.2.length ≤ Usize.max) :
    let alg : Keys.AlgId := ⟨o, param.map (fun hp => .prim (specTagBase hp.1.tag) hp.2)⟩
    let key : Keys.RawOak :=
      { version := v, privateKeyAlgorithm := alg, privateKey := pk, attributes := none,
        publicKey := if pub then some bits else none, extensions := [] }
    ∃ r g, (oakEvents h0 h1 h2 h3 h5 h6 sp vc oc pk bc param pub).foldlM stepBase (.Ok (), g0) = ok (r, g) ∧
      (r = .Ok () ↔ OakAccepted v alg key) := by
  intro alg key
  obtain ⟨gn⟩ := get_new_effect .PrivateKeyInfo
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
  have hat1 : At g1 (fresh .PrivateKeyInfo 0#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, gn.rootEq, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  have hmis : ∀ (pb : Option (List Bool)) (a : Keys.AlgId),
      Keys.OakMust .der {
        version := v, privateKeyAlgorithm := a, privateKey := pk
        attributes := none, publicKey := pb, extensions := []
      } .versionMismatch ↔ v = 0 ∧ pb ≠ none := by
    intro pb a; rw [oak_version_mismatch]
  obtain ⟨v1⟩ := run_version g1 _ hat1 rfl rfl h1 ht1 sp vc v hv hlv
  unfold oakEvents
  by_cases hr1 : v1.r = .Ok ()
  · obtain ⟨fs1, ver, hver, hat2⟩ := v1.afterOk hr1
    have hv01 := v1.okIff.mp hr1
    have hHV := fold_app_ok _ (primEvents h1 sp 1#usize vc) gn.g g1 hH
    rw [v1.run, hr1] at hHV
    obtain ⟨a2⟩ := run_algid v1.g' _ hat2 rfl rfl h2 h3 ht2 ht3 sp oc o ho hpss hlo param hlp hpc hp5
    by_cases hr2 : a2.r = .Ok ()
    · obtain ⟨aok⟩ := a2.afterOk hr2
      have halg := a2.okIff.mp hr2
      have hHVA := fold_app_ok _ (algEvents h2 h3 sp oc param) gn.g v1.g' hHV
      rw [a2.run, hr2] at hHVA
      obtain ⟨g4, fs3, hK, hat4⟩ := run_privkey a2.g' _ aok.atState rfl rfl h5 ht5 sp pk hlk
      have hHVAK := fold_app_ok _ (primEvents h5 sp 1#usize pk) gn.g a2.g' hHVA
      rw [hK] at hHVAK
      cases pub with
      | false =>
        obtain ⟨r5, g5, hE, hr5⟩ := step_end_root' g4 _ hat4 rfl h0.tag sp
        refine ⟨r5, g5, ?_, ?_⟩
        · rw [fold_app_ok _ _ gn.g g4 (by rw [fold_app_ok _ _ gn.g g4 hHVAK]; rfl), fold_one, hE]
        · have hr5' : r5 = .Ok () := hr5.mpr ⟨by simp, by simp⟩
          simp only [hr5', true_iff]
          refine {
            noVerMismatch := by show ¬ Keys.OakMust .der key .versionMismatch; simp only [key, Bool.false_eq_true, ↓reduceIte]; rw [hmis]; simp
            noAlgMust := halg.1
            noAlgMay := halg.2
            noPubRule := fun e he => by unfold pubRuleBase at he; simp only [key, Bool.false_eq_true, ↓reduceIte] at he; split at he <;> simp_all
            ver01 := hv01
          }
      | true =>
        have hnr : Keys.classify o ≠ .rsa := fun h => absurd (hrsa h) (by simp)
        obtain ⟨hc0, hc1, hc12, hc2⟩ := alg_code_facts aok.codeEq
        have hcode1 : aok.code ≠ 1#u8 := fun h => hnr (hc1.mp h)
        obtain ⟨p3⟩ := run_public_pki g4 _ hat4 rfl rfl hcode1 (by simp; have := aok.wLe; omega) h6 ht6 sp bc hlb
        have hHVAKP := fold_app_ok _ (primEvents h6 sp 1#usize bc) gn.g g4 hHVAK
        rw [p3.run] at hHVAKP
        have hpub : (p3.r = .Ok ()) ↔ ∀ e, ¬ pubRuleBase key e := by
          rw [p3.okIff]
          have hrf := p3.readFrom; simp only [fresh] at hrf
          unfold pubRuleBase; simp only [key, alg, ↓reduceIte, Keys.oakOuterCurve]
          rcases hcc : Keys.classify o with _ | _ | x | a | _
          · exact absurd hcc hnr
          · exact absurd hcc hpss
          · obtain ⟨c, hcp, hwv⟩ := aok.ecCurve x hcc
            have hc2' : aok.code = 2#u8 := UScalar.eq_of_val_eq (by simpa using hc2.mpr ⟨x, hcc⟩)
            have hrf' : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := 2#u8 } (bc.map octet) p3.f :=
              (congrArg (fun code => ReadFrom { fresh .ImplicitBits 4#usize with algorithm := code } (bc.map octet) p3.f) hc2').mp hrf
            rw [congrArg (fun code => keys.public_key_check code aok.w p3.f.length p3.f.second) hc2']
            rw [public_ec 2#u8 bc bits p3.f hrf' (hb rfl) c aok.w hwv, hcp]; simp
          · have hcode := aok.codeEq; rw [hcc, alg_code_curve] at hcode
            simp only [core.result.Result.Ok.injEq] at hcode
            have hrf' : ReadFrom { fresh .ImplicitBits 4#usize with algorithm := curveCode a } (bc.map octet) p3.f :=
              (congrArg (fun code => ReadFrom { fresh .ImplicitBits 4#usize with algorithm := code } (bc.map octet) p3.f) hcode.symm).mp hrf
            rw [congrArg (fun code => keys.public_key_check code aok.w p3.f.length p3.f.second) hcode.symm]
            rw [public_curve a bc bits p3.f aok.w hrf' (hb rfl)]; simp
          · have hcode := aok.codeEq; rw [hcc] at hcode; simp [algCode] at hcode
        by_cases hr3 : p3.r = .Ok ()
        · obtain ⟨fs4, hat5⟩ := p3.afterOk hr3
          rw [hr3] at hHVAKP
          obtain ⟨r6, g6, hE, hr6⟩ := step_end_root' p3.g' _ hat5 rfl h0.tag sp
          refine ⟨r6, g6, ?_, ?_⟩
          · rw [fold_app_ok _ _ gn.g p3.g' (by rw [if_pos rfl]; exact hHVAKP), fold_one, hE]
          · have h55 : (5#usize : Usize).val = 5 := by simp
            simp only [h55, and_true] at hr6
            have hpr := hpub.mp hr3
            by_cases hv0 : ver.val = 0
            · have : v = 0 := by rw [← hver, hv0]; rfl
              have hr6' : r6 ≠ .Ok () := fun h => (hr6.mp h).2 hv0
              simp only [hr6', false_iff]
              exact fun h => h.noVerMismatch (by simp only [key, ↓reduceIte]; rw [hmis]; exact ⟨this, by simp⟩)
            · have : v ≠ 0 := fun h => hv0 (by omega)
              have hr6' : r6 = .Ok () := hr6.mpr ⟨by simp, hv0⟩
              simp only [hr6', true_iff]
              exact {
                noVerMismatch := by simp only [key, ↓reduceIte]; rw [hmis]; simp [this]
                noAlgMust := halg.1
                noAlgMay := halg.2
                noPubRule := hpr
                ver01 := hv01
              }
        · refine ⟨p3.r, p3.g', ?_, ?_⟩
          · exact fold_app_err _ _ gn.g p3.g' p3.r hr3 (by rw [if_pos rfl]; exact hHVAKP)
          · simp only [hr3, false_iff]
            exact fun h => hr3 (hpub.mpr h.noPubRule)
    · refine ⟨a2.r, a2.g', ?_, ?_⟩
      · exact fold_app_err _ _ gn.g a2.g' a2.r hr2 (fold_app_err _ _ gn.g a2.g' a2.r hr2
          (fold_app_err _ _ gn.g a2.g' a2.r hr2 (by rw [fold_app_ok _ _ gn.g v1.g' hHV, a2.run])))
      · simp only [hr2, false_iff]
        exact fun h => hr2 (a2.okIff.mpr ⟨h.noAlgMust, h.noAlgMay⟩)
  · refine ⟨v1.r, v1.g', ?_, ?_⟩
    · exact fold_app_err _ _ gn.g v1.g' v1.r hr1 (fold_app_err _ _ gn.g v1.g' v1.r hr1
        (fold_app_err _ _ gn.g v1.g' v1.r hr1 (fold_app_err _ _ gn.g v1.g' v1.r hr1
          (by rw [fold_app_ok _ _ gn.g g1 hH, v1.run]))))
    · simp only [hr1, false_iff]
      exact fun h => hr1 (v1.okIff.mpr h.ver01)

end KeysParseOak
