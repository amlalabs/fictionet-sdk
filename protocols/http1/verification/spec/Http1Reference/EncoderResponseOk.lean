import Http1Reference.EncoderResponseOk3

/-!
# The reference encoder's responses meet the sender rules

The three encoder fields of `CodecObligations` about responses: a head is the whole
message exactly for the kinds that frame no octets; what is written is a message
the spec lets a sender generate; and no such message is refused.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

theorem ref_responseHeadOnly :
    ∀ ctx r kind closes h st, refEnc.response ctx r kind closes = some (h, st) →
      (st = none ↔ headOnly kind = true) := by
  intro ctx r kind closes h st hres
  have he : refEnc.response ctx r kind closes = encResponse ctx r kind closes := rfl
  rw [he] at hres
  unfold encResponse at hres
  split at hres
  · cases hres
    unfold encStateFor
    cases headOnly kind <;> simp
  · cases hres

theorem ref_responseSound :
    ∀ ctx r kind closes pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) →
      refEnc.message kind (refEnc.response ctx r kind closes) pieces trailers = some bytes →
      ResponseSendRecommended ctx { r with content := concat pieces, trailers } bytes closes := by
  intro ctx r kind closes pieces trailers bytes _ _ hne hmsg
  have he : refEnc.response ctx r kind closes = encResponse ctx r kind closes := rfl
  rw [he] at hmsg
  unfold encResponse at hmsg
  by_cases hH : responseHeadB ctx r kind closes = true
  · rw [ite_eq_left hH] at hmsg
    have h := (EncResp.head_iff ctx r kind closes).mp hH
    have h205 : (pieces ≠ [] → (r.status != 205) = true) → r.status = 205 →
        concat pieces = [] := by
      intro hac hs
      cases pieces with
      | nil => rfl
      | cons p ps =>
        have := hac (by simp)
        simp [hs] at this
    rcases EncResp.message_sound hmsg with
      ⟨hk, rfl, rfl, rfl⟩ | ⟨hk, hac, body, rfl, hbody⟩
    · have hs := EncResp.sound_assemble h (content := []) (body := []) (tr := [])
        (EncResp.trailers_nil h)
        (fun n hn => by subst hn; exact (EncResp.headOnly_length hk).symm)
        (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => rfl)
        (fun o ho => by subst ho; cases hk) (fun _ => ⟨rfl, rfl⟩)
      rw [List.append_nil] at hs
      exact hs
    · have hnb : EncResp.NB ctx.method r.status → body = [] ∧ concat pieces = [] ∧
          trailers = [] := fun hn => by
        rw [EncResp.nb_headOnly h hn] at hk
        cases hk
      rcases hbody with ⟨n, rfl, rfl, hl, rfl⟩ | ⟨o, rfl, rfl, htok⟩ | ⟨htc, rfl, rfl⟩
      · exact EncResp.sound_assemble h (EncResp.trailers_nil h)
          (fun m hm => by cases hm; exact hl) hnb (h205 hac)
          (fun o ho => by cases ho) (fun _ => ⟨rfl, rfl⟩)
      · have htr := (EncResp.trailers_iff ctx r trailers).mp htok
        exact EncResp.sound_assemble h htr (fun m hm => by cases hm) hnb (h205 hac)
          (fun _ _ => EncResp.chunked_strict hne htr.fields) (fun hx => absurd rfl (hx o))
      · exact EncResp.sound_assemble h (EncResp.trailers_nil h)
          (fun m hm => by subst hm; cases htc) hnb (h205 hac)
          (fun o ho => by subst ho; cases htc) (fun _ => ⟨rfl, rfl⟩)
  · rw [ite_eq_right hH, EncResp.message_none] at hmsg
    cases hmsg

theorem ref_responseComplete :
    ∀ ctx r kind closes pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) → (headOnly kind = true → pieces = [] ∧ trailers = []) →
      Framing strictChoices ⟨false, ctx.method, r.status, r.headers⟩ (.ok kind) →
      ResponseSendRecommended ctx { r with content := concat pieces, trailers } bytes closes →
      refEnc.message kind (refEnc.response ctx r kind closes) pieces trailers ≠ none := by
  intro ctx r kind closes pieces trailers bytes _ _ hne hho hf hs
  obtain ⟨hhead, htr, h205, hlen, hnotr⟩ := EncResp.spec_inv hf hs
  have hH := (EncResp.head_iff ctx r kind closes).mpr hhead
  have he : refEnc.response ctx r kind closes =
      some (responseHeadBytes r,
        encStateFor kind (r.status != 205) false (responseTrailersB ctx r)) := by
    show encResponse ctx r kind closes = _
    unfold encResponse
    rw [ite_eq_left hH]
  rw [he]
  refine EncResp.message_complete kind _ _ _ pieces trailers hne hho (fun hp => ?_) hlen hnotr
    ((EncResp.trailers_iff ctx r trailers).mpr htr)
  cases hb : (r.status != 205) with
  | true => rfl
  | false =>
    have h5 : r.status = 205 := by simpa using hb
    exact absurd (EncResp.concat_eq_nil hne (h205 h5)) hp

end Http1Spec.Ref
