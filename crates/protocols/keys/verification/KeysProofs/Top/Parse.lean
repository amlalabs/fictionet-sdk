import KeysProofs.Effect.Constants
import KeysProofs.Effect.Parser
import KeysProofs.Lemmas.ParseBase
import KeysProofs.Lemmas.ParseOak
import KeysProofs.Lemmas.ParseEc
import KeysProofs.Lemmas.ParseRsa

/-! # RFC conformance of the private-key parser (`Get::event`)

The parser accepts `asn1.Event` values from the DER parser through
`keys.Get.event`. The theorems here show that from `Get::new` and through
`Get::event` alone, the parser accepts each key format (`CurvePrivateKey`,
`OneAsymmetricKey`, `ECPrivateKey`, `RSAPrivateKey`) exactly when its rules
in `Keys.Spec.ProtoSpec` hold. -/

open Aeneas Aeneas.Std Result fictionet_proto_keys
open KeysProofs.Effect KeysParseBase KeysParseOak KeysParseEc KeysParseRsa

noncomputable section

namespace KeysParse

/-- One event fed to the parser together with the optional byte it carried. -/
abbrev Ev := fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option U8

/-- The parse state between events: the first error, if any, and the parser. -/
abbrev St := core.result.Result Unit keys.Error × keys.Get

/-- One event, after an error nothing. The statements below write this
function out. -/
def step (acc : St) (e : Ev) : Result St :=
  match acc.1 with
  | .Err _ => ok acc
  | .Ok () => do
    let (r, g) ← keys.Get.event acc.2 e.1 e.2
    ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g)

theorem step_eq_base : step = stepBase := by
  funext acc e
  rcases acc with ⟨r, g⟩
  cases r with
  | Err _ => rfl
  | Ok u => cases u; rfl

theorem step_eq :
    (fun (acc : core.result.Result Unit keys.Error × keys.Get)
        (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
      match acc.1 with
      | .Err _ => ok acc
      | .Ok () => do
        let (r, g) ← keys.Get.event acc.2 e.1 e.2
        ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g)) = stepBase := by
  funext acc e
  rcases acc with ⟨r, g⟩
  cases r with
  | Err _ => rfl
  | Ok u => cases u; rfl

/-- `Get::new` starts with `root`, `depth = 0` and 33 empty frames. -/
theorem get_new (root : keys.Kind) : ∃ g, keys.Get.new root = ok g ∧ g.root = root ∧
    g.frames = Std.Array.repeat 33#usize (fresh .Raw 0#usize) ∧ g.depth = 0#usize := by
  obtain ⟨gn⟩ := get_new_effect root
  exists gn.g
  exact ⟨gn.call, gn.rootEq, gn.framesEq, gn.depthEq⟩

/-- The events of the CurvePrivateKey of an RFC 8410 key with contents `c`. -/
theorem curve_private_key_rfc (a : Keys.CurveAlg) (c : Asn1Spec.Bytes)
    (h : fictionet_proto_asn1.asn1.Header)
    (sh sc se : fictionet_codec.parse.Span) (t : fictionet_proto_asn1.asn1.Tag)
    (htag : h.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 4#u32)
    (hl : c.length ≤ Usize.max) (g0 : keys.Get)
    (hg0 : keys.Get.new (match a with
      | .ed25519 => .Ed25519PrivateKey | .x25519 => .X25519PrivateKey
      | .x448 => .X448PrivateKey | .ed448 => .Ed448PrivateKey) = ok g0) :
    ∃ r g, (List.foldlM
          (fun (acc : core.result.Result Unit keys.Error × keys.Get)
              (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
            match acc.1 with
            | .Err _ => ok acc
            | .Ok () => do
              let (r, g) ← keys.Get.event acc.2 e.1 e.2
              ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
          (.Ok (), g0)
          ((.More (.Header h sh 0#usize), none) ::
            c.map (fun b => (.More (.Contents sc), some ⟨b.toBitVec⟩)) ++
            [(.Last (.End t se 0#usize), none)])) = ok (r, g) ∧
      (r = .Ok () ↔ ∀ e, ¬ Keys.CurveKeyMust a c e) := by
  rw [step_eq]
  exact curve_private_key_aux a _ (by cases a <;> rfl) c h sh sc se t htag hl g0 hg0

/-- The tag of `rfc/asn1` that a translated tag stands for. -/
def specTag (t : fictionet_proto_asn1.asn1.Tag) : Asn1Spec.Tag :=
  ⟨match t.class with
    | .Universal => .universal | .Application => .application
    | .ContextSpecific => .contextSpecific | .Private => .private, t.number.val⟩

/-- The rules of RFC 5958 Section 2, RFC 5480 Section 2.2 and RFC 8410
Section 7 on a OneAsymmetricKey's publicKey. -/
def pubRule (k : Keys.RawOak) (e : Keys.Error) : Prop :=
  match Keys.classify k.privateKeyAlgorithm.algorithm with
  | .ec _ => ∃ b, k.publicKey = some b ∧ Keys.EcPublicMust (Keys.oakOuterCurve k) b e
  | .curve a => ∃ b, k.publicKey = some b ∧ Keys.CurvePublicMust a b e
  | _ => False

/-- RFC 5958 Section 2, RFC 5480 Section 2.1.1 and Section 2.2, RFC 8410
Sections 3 and 7, and RFC 8017 Appendix A.1.2: a OneAsymmetricKey without
attributes, as the DER parser's events give it to the translated `Get`,
from `Get::new` and through `Get::event` alone. -/
theorem one_asymmetric_key_rfc
    (h0 h1 h2 h3 h5 h6 : fictionet_proto_asn1.asn1.Header) (sp : fictionet_codec.parse.Span)
    (vc oc pk bc : Asn1Spec.Bytes) (param : Option (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))
    (pub : Bool) (v : Int) (o : Asn1Spec.Oid) (bits : List Bool)
    (ht0 : h0.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal true 16#u32)
    (ht1 : h1.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 2#u32)
    (ht2 : h2.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal true 16#u32)
    (ht3 : h3.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 6#u32)
    (ht5 : h5.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 4#u32)
    (ht6 : h6.tag = fictionet_proto_asn1.asn1.Tag.mk .ContextSpecific false 1#u32)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) oc) o)
    (hpc : ∀ hp, param = some hp → hp.1.tag.constructed = false)
    (hp5 : ∀ hp, param = some hp →
      (⟨match hp.1.tag.class with
        | .Universal => .universal | .Application => .application
        | .ContextSpecific => .contextSpecific | .Private => .private, hp.1.tag.number.val⟩ : Asn1Spec.Tag) =
        Asn1Spec.Tag.univ 5 → hp.2 = [])
    (hb : pub = true → Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits)
    (hpss : Keys.classify o ≠ .rsaPss) (hrsa : Keys.classify o = .rsa → pub = false)
    (hlv : vc.length ≤ Usize.max) (hlo : oc.length ≤ Usize.max) (hlk : pk.length ≤ Usize.max)
    (hlb : bc.length ≤ Usize.max) (hlp : ∀ hp, param = some hp → hp.2.length ≤ Usize.max)
    (g0 : keys.Get) (hg0 : keys.Get.new .PrivateKeyInfo = ok g0) :
    let alg : Keys.AlgId := ⟨o, param.map (fun hp => .prim
      ⟨match hp.1.tag.class with
        | .Universal => .universal | .Application => .application
        | .ContextSpecific => .contextSpecific | .Private => .private, hp.1.tag.number.val⟩ hp.2)⟩
    let key : Keys.RawOak :=
      { version := v, privateKeyAlgorithm := alg, privateKey := pk, attributes := none,
        publicKey := if pub then some bits else none, extensions := [] }
    let cs := fun (c : Asn1Spec.Bytes) =>
      c.map (fun b => ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sp)),
        some (⟨b.toBitVec⟩ : Std.U8)))
    let prim := fun (h : fictionet_proto_asn1.asn1.Header) (d : Std.Usize) (c : Asn1Spec.Bytes) =>
      (((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h sp d)), (none : Option Std.U8)) :: cs c) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End h.tag sp d)), (none : Option Std.U8))]
    ∃ r g, List.foldlM
        (fun (acc : core.result.Result Unit keys.Error × keys.Get)
            (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
          match acc.1 with
          | .Err _ => ok acc
          | .Ok () => do
            let (r, g) ← keys.Get.event acc.2 e.1 e.2
            ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
        (.Ok (), g0)
        ((((([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h0 sp 0#usize)), (none : Option Std.U8))] ++
            prim h1 1#usize vc) ++
          (([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h2 sp 1#usize)), (none : Option Std.U8))] ++
              prim h3 2#usize oc) ++
            (match param with | some hp => prim hp.1 2#usize hp.2 | none => []) ++
            [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End h2.tag sp 1#usize)), (none : Option Std.U8))])) ++
          prim h5 1#usize pk) ++ (if pub then prim h6 1#usize bc else [])) ++
          [((fictionet_codec.parse.Fed.Last (fictionet_proto_asn1.asn1.Event.End h0.tag sp 0#usize)), (none : Option Std.U8))]) =
        ok (r, g) ∧
      (r = .Ok () ↔
        (¬ Keys.OakMust .der key .versionMismatch ∧ (∀ e, ¬ Keys.AlgMust .der alg e) ∧
          (∀ e, ¬ Keys.AlgMay .der alg e) ∧
          (∀ e, ¬ (match Keys.classify o with
            | .ec _ => ∃ b, key.publicKey = some b ∧ Keys.EcPublicMust (Keys.oakOuterCurve key) b e
            | .curve a => ∃ b, key.publicKey = some b ∧ Keys.CurvePublicMust a b e
            | _ => False)) ∧
          (v = 0 ∨ v = 1))) := by
  intro alg key cs prim
  obtain ⟨r, g, hrun, hiff⟩ := oak_run g0 hg0 h0 h1 h2 h3 h5 h6 sp vc oc pk bc param pub v o bits ht0 ht1
    ht2 ht3 ht5 ht6 hv ho hpc hp5 hb hpss hrsa hlv hlo hlk hlb hlp
  exists r, g
  constructor
  · rw [step_eq]
    have hprim : ∀ h d c, prim h d c = primEvents h sp d c := by
      intro h d c
      simp only [prim, cs, primEvents, contentsEvents, List.map_map]
      rfl
    simp only [hprim]
    rw [← hrun]
    rfl
  · rw [hiff]
    constructor
    · intro hacc
      have := hacc.noVerMismatch
      have := hacc.noAlgMust
      have := hacc.noAlgMay
      have := hacc.noPubRule
      have := hacc.ver01
      tauto
    · intro h
      refine {
        noVerMismatch := by tauto
        noAlgMust := by tauto
        noAlgMay := by tauto
        noPubRule := by tauto
        ver01 := by tauto
      }

/-- RFC 5915 Section 3: an ECPrivateKey, as the DER parser's events give it
to the translated `Get`, from `Get::new` and through `Get::event` alone. -/
theorem ec_private_key_rfc (h0 h1 h2 : fictionet_proto_asn1.asn1.Header) (sp : fictionet_codec.parse.Span)
    (vc pk bc : Asn1Spec.Bytes)
    (param : Option (fictionet_proto_asn1.asn1.Header × fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))
    (pub : Option (fictionet_proto_asn1.asn1.Header × fictionet_proto_asn1.asn1.Header))
    (v : Int) (bits : List Bool) (km : Keys.KeyMath)
    (ht0 : h0.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal true 16#u32)
    (ht1 : h1.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 2#u32)
    (ht2 : h2.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 4#u32)
    (hpc : ∀ hp, param = some hp →
      hp.1.tag = fictionet_proto_asn1.asn1.Tag.mk .ContextSpecific true 0#u32 ∧
        hp.2.1.tag.constructed = false)
    (hpq : ∀ hq, pub = some hq →
      hq.1.tag = fictionet_proto_asn1.asn1.Tag.mk .ContextSpecific true 1#u32 ∧
        hq.2.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 3#u32)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v)
    (hb : pub ≠ none → Asn1Spec.BitStr .der .universal 3 (.prim ⟨.universal, 3⟩ bc) bits)
    (hlv : vc.length ≤ Usize.max) (hlk : pk.length ≤ Usize.max) (hlb : bc.length ≤ Usize.max)
    (hlp : ∀ hp, param = some hp → hp.2.2.length ≤ Usize.max)
    (g0 : keys.Get) (hg0 : keys.Get.new .EcPrivateKey = ok g0) :
    let key : Keys.EcPrivateKey := ⟨v, pk, param.map (fun hp => .prim
      ⟨match hp.2.1.tag.class with
        | .Universal => .universal | .Application => .application
        | .ContextSpecific => .contextSpecific | .Private => .private, hp.2.1.tag.number.val⟩ hp.2.2),
      pub.map (fun _ => bits)⟩
    let cs := fun (c : Asn1Spec.Bytes) =>
      c.map (fun b => ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sp)),
        some (⟨b.toBitVec⟩ : Std.U8)))
    let prim := fun (h : fictionet_proto_asn1.asn1.Header) (d : Std.Usize) (c : Asn1Spec.Bytes) =>
      (((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h sp d)), (none : Option Std.U8)) :: cs c) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End h.tag sp d)), (none : Option Std.U8))]
    let wrap := fun (hc h : fictionet_proto_asn1.asn1.Header) (c : Asn1Spec.Bytes) =>
      ([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header hc sp 1#usize)), (none : Option Std.U8))] ++
        prim h 2#usize c) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End hc.tag sp 1#usize)), (none : Option Std.U8))]
    ∃ (r : core.result.Result Unit keys.Error) (g : keys.Get), List.foldlM
        (fun (acc : core.result.Result Unit keys.Error × keys.Get)
            (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
          match acc.1 with
          | .Err _ => ok acc
          | .Ok () => do
            let (r, g) ← keys.Get.event acc.2 e.1 e.2
            ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
        (.Ok (), g0)
        ((((([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h0 sp 0#usize)), (none : Option Std.U8))] ++
            prim h1 1#usize vc) ++ prim h2 1#usize pk) ++
          (match param with | some hp => wrap hp.1 hp.2.1 hp.2.2 | none => [])) ++
          (match pub with | some hq => wrap hq.1 hq.2 bc | none => [])) ++
          [((fictionet_codec.parse.Fed.Last (fictionet_proto_asn1.asn1.Event.End h0.tag sp 0#usize)), (none : Option Std.U8))]) =
        ok (r, g) ∧
      (r = .Ok () ↔ ((∀ e, ¬ Keys.EcKeyMust .standalone key e) ∧
        ¬ Keys.EcKeyMay km .standalone key .unsupportedCurve)) := by
  intro key cs prim wrap
  obtain ⟨r, g, hrun, hiff⟩ := ec_run g0 hg0 km h0 h1 h2 sp vc pk bc param pub v bits ht0 ht1 ht2 hpc hpq
    hv hb hlv hlk hlb hlp
  exists r, g
  constructor
  · rw [step_eq]
    have hprim : ∀ h d c, prim h d c = primEvents h sp d c := by
      intro h d c
      simp only [prim, cs, primEvents, contentsEvents, List.map_map]
      rfl
    have hwrap : ∀ hc h c, wrap hc h c = wrapEvents hc h sp c := by
      intro hc h c
      simp only [wrap, wrapEvents, hprim]
    simp only [hprim, hwrap]
    rw [← hrun]
    rcases pub with _ | hq <;> rcases param with _ | hp <;> rfl
  · exact hiff

theorem rsa_run (g0 : keys.Get) (hg0 : keys.Get.new .RsaPrivateKey = ok g0)
    (h0 h1 : Hdr) (sp : Span) (vc : List UInt8) (ints : List (Hdr × List UInt8))
    (opis : Option (Hdr × List (Hdr × List (Hdr × List UInt8)))) (k : Keys.RsaPrivateKey)
    (ht0 : h0.tag = univ 16#u32 true) (ht1 : h1.tag = univ 2#u32)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) k.version) (hlv : vc.length ≤ Usize.max)
    (hints : List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) ints
      [k.modulus, k.publicExponent, k.privateExponent, k.prime1, k.prime2, k.exponent1, k.exponent2,
        k.coefficient])
    (hopis : match k.otherPrimeInfos, opis with
      | none, none => True
      | some os, some o => o.1.tag = univ 16#u32 true ∧ List.Forall₂ OpiItem o.2 os
      | _, _ => False) :
    ∃ r g, (rsaEvents h0 h1 sp vc ints opis).foldlM stepBase (.Ok (), g0) = ok (r, g) ∧
      (r = .Ok () ↔ (∀ e, ¬ Keys.RsaKeyMust k e) ∧ RsaPositive k) :=
  rsa_run_impl g0 hg0 h0 h1 sp vc ints opis k ht0 ht1 hv hlv hints hopis

/-- RFC 8017 A.1.2: an RSAPrivateKey, as the DER parser's events give it to
the translated `Get`, from `Get::new` and through `Get::event` alone: its
version `vc`, its eight INTEGERs `ints` and its otherPrimeInfos `opis`, if
any. The parser accepts exactly when the key breaks no rule of
`Keys.RsaKeyMust` (the version, and otherPrimeInfos exactly for version 1,
never empty) and all its INTEGERs are positive; a key with an INTEGER that
is not positive is not a valid RSA key, which `Keys.RsaKeyMay` lets a
receiver refuse. -/
theorem rsa_versions_rfc (h0 h1 : fictionet_proto_asn1.asn1.Header) (sp : fictionet_codec.parse.Span)
    (vc : Asn1Spec.Bytes) (ints : List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))
    (opis : Option (fictionet_proto_asn1.asn1.Header ×
      List (fictionet_proto_asn1.asn1.Header × List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))))
    (k : Keys.RsaPrivateKey)
    (ht0 : h0.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal true 16#u32)
    (ht1 : h1.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 2#u32)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) k.version) (hlv : vc.length ≤ Usize.max)
    (hints : List.Forall₂ (fun it i => it.1.tag = .mk .Universal false 2#u32 ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) ints
      [k.modulus, k.publicExponent, k.privateExponent, k.prime1, k.prime2, k.exponent1, k.exponent2,
        k.coefficient])
    (hopis : match k.otherPrimeInfos, opis with
      | none, none => True
      | some os, some o => o.1.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal true 16#u32 ∧
          List.Forall₂ (fun (it : fictionet_proto_asn1.asn1.Header × List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))
              (oi : Keys.OtherPrimeInfo) =>
            it.1.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal true 16#u32 ∧
            List.Forall₂ (fun (it : fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes) (i : Int) =>
              it.1.tag = fictionet_proto_asn1.asn1.Tag.mk .Universal false 2#u32 ∧
              Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) it.2
              [oi.prime, oi.exponent, oi.coefficient]) o.2 os
      | _, _ => False)
    (g0 : keys.Get) (hg0 : keys.Get.new .RsaPrivateKey = ok g0) :
    let cs := fun (c : Asn1Spec.Bytes) =>
      c.map (fun b => ((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Contents sp)),
        some (⟨b.toBitVec⟩ : Std.U8)))
    let prim := fun (h : fictionet_proto_asn1.asn1.Header) (d : Std.Usize) (c : Asn1Spec.Bytes) =>
      (((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h sp d)), (none : Option Std.U8)) :: cs c) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End h.tag sp d)), (none : Option Std.U8))]
    let opi := fun (ho : fictionet_proto_asn1.asn1.Header) (items : List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes)) =>
      ([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header ho sp 2#usize)), (none : Option Std.U8))] ++
        items.flatMap (fun it => prim it.1 3#usize it.2)) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End ho.tag sp 2#usize)), (none : Option Std.U8))]
    let opisEv := fun (hs : fictionet_proto_asn1.asn1.Header)
        (items : List (fictionet_proto_asn1.asn1.Header × List (fictionet_proto_asn1.asn1.Header × Asn1Spec.Bytes))) =>
      ([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header hs sp 1#usize)), (none : Option Std.U8))] ++
        items.flatMap (fun it => opi it.1 it.2)) ++
        [((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.End hs.tag sp 1#usize)), (none : Option Std.U8))]
    let positive : Prop := 0 < k.modulus ∧ 0 < k.publicExponent ∧ 0 < k.privateExponent ∧ 0 < k.prime1 ∧
      0 < k.prime2 ∧ 0 < k.exponent1 ∧ 0 < k.exponent2 ∧ 0 < k.coefficient ∧
      ∀ o ∈ k.otherPrimeInfos.getD [], 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient
    ∃ (r : core.result.Result Unit keys.Error) (g : keys.Get), List.foldlM
        (fun (acc : core.result.Result Unit keys.Error × keys.Get)
            (e : fictionet_codec.parse.Fed fictionet_proto_asn1.asn1.Event × Option Std.U8) =>
          match acc.1 with
          | .Err _ => ok acc
          | .Ok () => do
            let (r, g) ← keys.Get.event acc.2 e.1 e.2
            ok ((match r with | .Ok _ => .Ok () | .Err x => .Err x), g))
        (.Ok (), g0)
        (((([((fictionet_codec.parse.Fed.More (fictionet_proto_asn1.asn1.Event.Header h0 sp 0#usize)), (none : Option Std.U8))] ++
            prim h1 1#usize vc) ++ ints.flatMap (fun it => prim it.1 1#usize it.2)) ++
          (match opis with | some o => opisEv o.1 o.2 | none => [])) ++
          [((fictionet_codec.parse.Fed.Last (fictionet_proto_asn1.asn1.Event.End h0.tag sp 0#usize)), (none : Option Std.U8))]) =
        ok (r, g) ∧
      (r = .Ok () ↔ (∀ e, ¬ Keys.RsaKeyMust k e) ∧ positive) ∧
      (¬ positive → Keys.RsaKeyMay k .invalidKey) := by
  intro cs prim opi opisEv positive
  obtain ⟨r, g, hrun, hiff⟩ := rsa_run g0 hg0 h0 h1 sp vc ints opis k ht0 ht1 hv hlv hints
    (by cases hko : k.otherPrimeInfos <;> cases hop : opis <;> simp only [hko, hop] at hopis ⊢; exact hopis)
  have hpos_iff : RsaPositive k ↔ positive := by
    constructor
    · intro hp
      have := hp.modulusPos; have := hp.pubExpPos; have := hp.privExpPos
      have := hp.prime1Pos; have := hp.prime2Pos; have := hp.exp1Pos
      have := hp.exp2Pos; have := hp.coeffPos; have := hp.otherPrimesPos
      tauto
    · intro hp
      refine {
        modulusPos := by tauto
        pubExpPos := by tauto
        privExpPos := by tauto
        prime1Pos := by tauto
        prime2Pos := by tauto
        exp1Pos := by tauto
        exp2Pos := by tauto
        coeffPos := by tauto
        otherPrimesPos := by
          dsimp only [positive] at hp
          repeat (first | exact hp | (rcases hp with ⟨-, hp⟩))
      }
  exists r, g
  constructor
  · rw [step_eq]
    have hprim : ∀ h d c, prim h d c = primEvents h sp d c := by
      intro h d c
      simp only [prim, cs, primEvents, contentsEvents, List.map_map]
      rfl
    have hopi : ∀ ho items, opi ho items = opiEvents ho sp items := by
      intro ho items
      simp only [opi, opiEvents, hprim]
    have hopis' : ∀ hs items, opisEv hs items = opisEvents hs sp items := by
      intro hs items
      simp only [opisEv, opisEvents, hopi]
    simp only [hprim, hopis']
    rw [← hrun]
    rcases opis with _ | o <;> rfl
  · constructor
    · rw [hiff, hpos_iff]
    · intro hn hm
      exact hn (hpos_iff.mp (math_positive k hm))

end KeysParse
