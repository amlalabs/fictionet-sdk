import TlsEngineSpec
import TlsGrammarPrefix

/-! # RFC 8701 GREASE in a CertificateRequest

RFC 8701 section 4.1: "When sending a CertificateRequest in TLS 1.3, a
server MAY ... select one or more GREASE extension values and advertise
them as extensions with varying length and contents" and "select one or
more GREASE signature algorithm values and advertise them in the
"signature_algorithms" ... extensions". Section 4.2: "When processing a
CertificateRequest or NewSessionTicket, clients MUST NOT treat GREASE
values differently from any unknown value."

`greaseRequest` carries both: a GREASE extension (0x1A1A, three octets of
content) and the GREASE scheme 0x0A0A after ed25519 in
"signature_algorithms". `greaseRequest_ok`: the protocol lets a server send
it. `greaseRequest_accepted`: a client in the main handshake that did not
use a PSK must accept it (no MUST rule fires, whatever extension types it
recognizes). `extChecks_grease`: the engine's per-extension receive checks
hold of any GREASE extension in any message, so the engine, too, treats
one as unknown.
-/

namespace TlsEngine

open Tls

/-- RFC 8701 section 4.1: a main-handshake CertificateRequest with a GREASE
scheme in "signature_algorithms" and a GREASE extension. -/
def greaseRequest : CertificateRequest :=
  ⟨[], [⟨13, [0, 4, 8, 7, 0x0A, 0x0A]⟩, ⟨0x1A1A, [1, 2, 3]⟩]⟩

theorem greaseSchemes :
    signatureSchemeListG.Parses [0, 4, 8, 7, 0x0A, 0x0A] [0x0807, 0x0A0A] := by
  simp +decide [signatureSchemeListG, u16Vec, vec, Grammar.Parses, Bound.Holds, u16, be]

theorem greaseRequest_syn : certificateRequestG.syn greaseRequest := by
  simp +decide [certificateRequestG, greaseRequest, extsG, listVec, extensionG,
    Bound.Holds, vec, u16, be]

theorem greaseRequest_sigs {ss : List UInt16}
    (h : Tls.ExtIs greaseRequest.extensions ExtType.signatureAlgorithms signatureSchemeListG ss) :
    ss = [0x0807, 0x0A0A] := by
  obtain ⟨d, found, parses⟩ := h
  have : d = [0, 4, 8, 7, 0x0A, 0x0A] := by
    simp [greaseRequest, Tls.findExt, ExtType.signatureAlgorithms] at found
    exact found.symm
  subst this
  exact signatureSchemeListG_prefixFree.unique parses greaseSchemes

theorem greaseRequest_noCert {ss : List UInt16} :
    ¬ Tls.ExtIs greaseRequest.extensions ExtType.signatureAlgorithmsCert signatureSchemeListG ss := by
  rintro ⟨d, found, _⟩
  simp [greaseRequest, Tls.findExt, ExtType.signatureAlgorithmsCert] at found

theorem greaseRequest_noFilters {fs : List OidFilter} :
    ¬ Tls.ExtIs greaseRequest.extensions ExtType.oidFilters oidFiltersG fs := by
  rintro ⟨d, found, _⟩
  simp [greaseRequest, Tls.findExt, ExtType.oidFilters] at found

/-- RFC 8701 section 4.1 with RFC 8446 section 4.3.2: a server may send
`greaseRequest` in the main handshake of any connection where it did not
authenticate with a PSK. -/
theorem greaseRequest_ok (ch : ClientHello) :
    CertificateRequestOk ch .main false [] greaseRequest := by
  refine ⟨greaseRequest_syn, by unfold NoDupExts; decide, fun _ => rfl, by simp, fun _ => rfl,
    (fun h => by cases h), ⟨_, List.mem_cons_self, rfl⟩, fun e he => ?_, ?_, ?_⟩
  · simp only [greaseRequest, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine Or.inl ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, by decide⟩, fun _ => ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, Or.inr rfl, _, greaseSchemes⟩)))))))
    · exact Or.inr (by decide)
  · rintro ss (h | h) s hs
    · rw [greaseRequest_sigs h] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> (unfold Sig.IsUnallocatedLegacyPair; decide)
    · exact absurd h greaseRequest_noCert
  · intro fs h
    exact absurd h greaseRequest_noFilters

/-- RFC 8701 section 4.2: a client in the main handshake that did not
authenticate the server with a PSK accepts `greaseRequest`, whatever
extension types it recognizes: no MUST rule of `ClientReceivesCertificateRequest`
fires. -/
theorem greaseRequest_accepted (ctx : ClientCrCtx) (main : ctx.phase = .main)
    (noPsk : ctx.pskAuth = false) :
    ClientReceivesCertificateRequest ctx (certificateRequestG.enc greaseRequest)
      (.accept greaseRequest) := by
  refine ⟨⟨⟨greaseRequest_syn, rfl⟩, fun a fault => ?_⟩, fun h => by cases h⟩
  have greaseType : IsGrease 0x1A1A := by decide
  cases fault with
  | pskMain _ psk => rw [noPsk] at psk; cases psk
  | postWithoutAuth post => rw [main] at post; cases post
  | mainContext _ ne => exact ne rfl
  | repeatedContext post => rw [main] at post; cases post
  | noSigAlgs no => exact no ⟨_, List.mem_cons_self, rfl⟩
  | block b =>
    cases b with
    | duplicate nd => exact nd (by unfold NoDupExts; decide)
    | notSpecifiedForMessage e he _ _ notAllowed =>
      simp only [greaseRequest, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact notAllowed ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, by decide⟩
      · rename_i inTable _
        exact (grease_not_inScope greaseType).2 inTable
    | malformedBody e he recog _ invalid =>
      simp only [greaseRequest, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact invalid (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, Or.inr rfl, _, greaseSchemes⟩))))))))
      · rcases recog with r | ⟨_, h, _⟩
        · exact ctx.recog.not_grease greaseType r
        · cases h
    | unsolicited _ _ offered => cases offered
    | statusRequestV2 e _ he isV2 =>
      simp only [greaseRequest, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> cases isV2
    | grease _ _ kind => rcases kind with h | h | h | h <;> cases h
  | duplicateOid fs _ h => exact greaseRequest_noFilters h
  | anyEku fs _ _ _ h => exact greaseRequest_noFilters h
  | malformedOid fs _ _ h => exact greaseRequest_noFilters h
  | malformedKeyUsage fs _ _ h => exact greaseRequest_noFilters h
  | malformedExtendedKeyUsage fs _ _ h => exact greaseRequest_noFilters h

/-- RFC 8701 sections 3.2 and 4.2: the engine has no placement for a GREASE
extension type and does not interpret one. -/
theorem placements_grease {t : UInt16} (g : IsGrease t) :
    placements t = none ∧ interpreted t = false := by
  unfold IsGrease Grease.values at g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- RFC 8701 sections 3.2 and 4.2: the engine's per-extension receive
checks (placement and decoding) hold of every GREASE extension in a block,
in any message. Only the block-wide checks (no duplicate types, responses
to sent extensions) can involve one. -/
theorem extChecks_grease {w : Codec} {p : Place} {e : Extension} (g : IsGrease e.etype) :
    (∀ ps, placements e.etype = some ps → p ∈ ps) ∧
    (interpreted e.etype = true → (w.extension p e.etype e.data).isSome) := by
  obtain ⟨none_, notInterp⟩ := placements_grease g
  exact ⟨fun ps h => (by rw [none_] at h; cases h), fun h => (by rw [notInterp] at h; cases h)⟩

#print axioms greaseRequest_ok
#print axioms greaseRequest_accepted
#print axioms extChecks_grease

end TlsEngine
