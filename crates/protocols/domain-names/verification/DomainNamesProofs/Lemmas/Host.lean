import DomainNamesProofs.Effect.Host
import DomainNamesProofs.Lemmas.Uri
import DomainNamesProofs.Lemmas.HostFacts

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names
open DomainNamesProofs.Effect

namespace DomainNameHost

set_option backward.isDefEq.respectTransparency false

theorem isFutureChar_eq (b : U8) : isFutureChar b = DomainNameHostFacts.future b := by
  simp only [isFutureChar, DomainNameHostFacts.future, DomainNameUri.isRegNameChar_eq]

theorem isH16_eq (s : List U8) : isH16 s = DomainNames.h16 s := by
  have hh : isHex = DomainNames.hex := funext DomainNameUri.isHex_eq
  simp only [isH16, DomainNames.h16, hh]
  by_cases h1 : 1 ≤ s.length <;> by_cases h4 : s.length ≤ 4 <;> simp [h1, h4]

theorem groupPiecesEval_eq (allow : Bool) (g : List U8) :
    groupPiecesEval allow g = DomainNameHostFacts.groupPieces allow g := by
  simp only [groupPiecesEval, DomainNameHostFacts.groupPieces, isH16_eq,
    DomainNameSyntax.isDottedQuad_uri_eq]

theorem groupsPiecesEval_eq (allow : Bool) (gs : List (List U8)) :
    groupsPiecesEval allow gs = DomainNameHostFacts.groupsPieces allow gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases rest with
    | nil => simp [groupsPiecesEval, DomainNameHostFacts.groupsPieces, groupPiecesEval_eq]
    | cons g2 tail =>
      simp only [groupsPiecesEval, DomainNameHostFacts.groupsPieces, groupPiecesEval_eq, ih]

theorem ipv6PiecesEval_eq (s : List U8) (allow : Bool) :
    ipv6PiecesEval s allow = DomainNames.ipv6Pieces s allow := by
  unfold ipv6PiecesEval
  by_cases he : s.isEmpty = true
  · have hnil : s = [] := List.isEmpty_iff.mp he
    simp [hnil, DomainNames.ipv6Pieces]
  · have hne : s ≠ [] := fun h => by simp [h] at he
    rw [DomainNameHostFacts.ipv6Pieces_groups allow s hne]
    simp only [he, Bool.false_eq_true, ↓reduceIte, groupsPiecesEval_eq,
      DomainNameSyntax.splitByte_eq_split]
    rfl

theorem findDoubleColon_eq (s : List U8) :
    findDoubleColon s = DomainNames.doubleColon s := by
  generalize hk : s.length = k
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases s with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        unfold findDoubleColon DomainNames.doubleColon
        simp only []
        rw [ih (b :: tail).length (by subst hk; simp) (b :: tail) rfl]

theorem isIpv6_eq (s : List U8) : isIpv6 s = DomainNames.ipv6 s := by
  unfold isIpv6 DomainNames.ipv6
  rw [findDoubleColon_eq]
  cases DomainNames.doubleColon s with
  | none => rw [ipv6PiecesEval_eq]
  | some lr =>
    obtain ⟨left, right⟩ := lr
    simp only [ipv6PiecesEval_eq]
    cases DomainNames.ipv6Pieces left false <;> cases DomainNames.ipv6Pieces right true <;> rfl

theorem isIpvFuture_eq (s : List U8) : isIpvFuture s = DomainNames.ipvFuture s := by
  have hh : isHex = DomainNames.hex := funext DomainNameUri.isHex_eq
  have hf : isFutureChar = fun b => DomainNames.unreserved b || DomainNames.subDelimiter b || b.val == 58 :=
    funext (fun b => by rw [isFutureChar_eq]; rfl)
  cases s with
  | nil => rfl
  | cons v rest =>
    simp only [isIpvFuture, DomainNames.ipvFuture, hh, hf, Bool.and_assoc]

theorem isIpLiteral_eq (s : List U8) : isIpLiteral s = DomainNames.ipLiteral s := by
  have htail : s.tail = s.drop 1 := by cases s <;> rfl
  simp only [isIpLiteral, DomainNames.ipLiteral, htail, isIpv6_eq, isIpvFuture_eq]
  rfl

theorem isUriHost_eq (s : List U8) : isUriHost s = DomainNames.uriHost s := by
  simp only [isUriHost, DomainNames.uriHost, DomainNameUri.isRegName_eq, isIpLiteral_eq]

theorem hostEndPos_eq (s : List U8) : hostEndPos s = DomainNameHostFacts.hostEnd s := rfl

theorem isHttpHost_eq (s : List U8) : isHttpHost s = DomainNames.httpHost s := by
  rw [DomainNameHostFacts.httpHost_end]
  unfold isHttpHost
  rw [hostEndPos_eq]
  cases DomainNameHostFacts.hostEnd s with
  | none => rfl
  | some e =>
    have htail : (s.drop e).tail = (s.drop e).drop 1 := by cases s.drop e <;> rfl
    simp only [isUriHost_eq, htail]
    rfl

theorem isHttpUriHost_eq (s : List U8) : isHttpUriHost s = DomainNames.httpUriHost s := by
  simp only [isHttpUriHost, DomainNames.httpUriHost, isUriHost_eq]

theorem class_clone_spec (c : fictionet_proto_domain_names.Class) :
    fictionet_proto_domain_names.Class.Insts.CoreCloneClone.clone c = ok c :=
  class_clone_effect c

def classView : fictionet_proto_domain_names.Class → (Wire.Byte → Bool)
  | .Hex => DomainNames.hex
  | .Digit => DomainNames.digit
  | .Future => DomainNameHostFacts.future

theorem h16_spec (s : Slice U8) : fictionet_proto_domain_names.h16 s = ok (DomainNames.h16 s.val) := by
  rw [h16_effect, isH16_eq]

theorem ipv6_spec (s : Slice U8) : fictionet_proto_domain_names.ipv6 s = ok (DomainNames.ipv6 s.val) := by
  rw [ipv6_effect, isIpv6_eq]

theorem ipv_future_spec (s : Slice U8) :
    fictionet_proto_domain_names.ipv_future s = ok (DomainNames.ipvFuture s.val) := by
  rw [ipv_future_effect, isIpvFuture_eq]

theorem ip_literal_spec (s : Slice U8) :
    fictionet_proto_domain_names.ip_literal s = ok (DomainNames.ipLiteral s.val) := by
  rw [ip_literal_effect, isIpLiteral_eq]

theorem uri_host_spec (s : Slice U8) :
    fictionet_proto_domain_names.uri_host s = ok (DomainNames.uriHost s.val) := by
  rw [uri_host_effect, isUriHost_eq]

theorem http_host_spec (s : Slice U8) :
    fictionet_proto_domain_names.http_host s = ok (DomainNames.httpHost s.val) := by
  rw [http_host_effect, isHttpHost_eq]

theorem http_uri_host_spec (s : Slice U8) :
    fictionet_proto_domain_names.http_uri_host s = ok (DomainNames.httpUriHost s.val) := by
  rw [http_uri_host_effect, isHttpUriHost_eq]

/-- `uriHostSyntax`, `hostFieldSyntax` and `httpUriSyntax` of
`DomainNames.Conforms`, for every borrowed octet slice. -/
theorem host_obligations :
    (∀ s : Slice U8, Option.ofResult (fictionet_proto_domain_names.uri_host s) = some (DomainNames.uriHost s.val)) ∧
    (∀ s : Slice U8, Option.ofResult (fictionet_proto_domain_names.http_host s) = some (DomainNames.httpHost s.val)) ∧
    (∀ s : Slice U8,
      Option.ofResult (fictionet_proto_domain_names.http_uri_host s) = some (DomainNames.httpUriHost s.val)) := by
  exact ⟨fun s => by rw [uri_host_spec]; rfl, fun s => by rw [http_host_spec]; rfl,
    fun s => by rw [http_uri_host_spec]; rfl⟩

#print axioms class_clone_spec
#print axioms ipv6_spec
#print axioms ipv_future_spec
#print axioms uri_host_spec
#print axioms http_host_spec
#print axioms http_uri_host_spec
#print axioms host_obligations

end DomainNameHost
