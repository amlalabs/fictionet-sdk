import Http1Reference.EncoderRequestOk2

/-!
# The reference encoder's requests meet the sender rules

The three encoder fields of `CodecObligations` about requests: a head is the whole
message exactly for the kinds that frame no octets; what is written is a message
the spec lets a sender generate; and no such message is refused.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-- The chunks the encoder writes are the chunks of the pieces (RFC 9112 7.1). -/
theorem chunks_strict : ∀ pieces : List Bytes, (∀ p ∈ pieces, p ≠ []) →
    Each2 (ChunkStrict (lit [])) (pieces.map chunkOf) (pieces.map fun p => ⟨[], p⟩)
  | [], _ => .nil
  | p :: ps, hne =>
    .cons ⟨renderChunkSize p.length, rfl, renderChunkSize_ok _, hne p (by simp)⟩
      (chunks_strict ps fun q hq => hne q (by simp [hq]))

theorem chunks_content : ∀ pieces : List Bytes,
    concat ((pieces.map fun p => (⟨[], p⟩ : Chunk)).map (·.data)) = concat pieces
  | [] => rfl
  | p :: ps => by
    show p ++ concat ((ps.map fun p => (⟨[], p⟩ : Chunk)).map (·.data)) = p ++ concat ps
    rw [chunks_content ps]

/-- The state after a head that is not the whole message. -/
theorem encStateFor_some {kind : BodyKind} (hh : headOnly kind = false) (a n : Bool)
    (t : List Field → Bool) :
    encStateFor kind a n t = some {
      remaining := match (generalizing := false) kind with | .length n => some n | _ => none
      chunked := match (generalizing := false) kind with | .chunked _ => true | _ => false
      allowContent := a, needContent := n, sawContent := false, trailersOk := t } := by
  unfold encStateFor
  simp only [hh, Bool.false_eq_true, ↓reduceIte]
  cases kind <;> rfl

theorem ref_requestHeadOnly : ∀ ctx r kind h st, refEnc.request ctx r kind = some (h, st) →
    (st = none ↔ headOnly kind = true) := by
  intro ctx r kind h st heq
  have hre : refEnc.request ctx r kind = encRequest ctx r kind := rfl
  rw [hre] at heq
  unfold encRequest at heq
  split at heq
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨_, rfl⟩ := heq
    unfold encStateFor
    cases headOnly kind <;> simp
  · cases heq

theorem ref_requestSound :
    ∀ ctx r kind pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) →
      refEnc.message kind (refEnc.request ctx r kind) pieces trailers = some bytes →
      RequestSendOk ctx { r with content := concat pieces, trailers } bytes := by
  intro ctx r kind pieces trailers bytes _ _ hne hmsg
  have hre : refEnc.request ctx r kind = encRequest ctx r kind := rfl
  rw [hre] at hmsg
  unfold encRequest at hmsg
  by_cases hB : requestHeadB ctx r kind = true
  · simp only [hB, ↓reduceIte] at hmsg
    have hf := (requestHeadB_iff ctx r kind).mp hB
    cases hh : headOnly kind with
    | true =>
      -- the head is the whole message
      have hst : encStateFor kind (requestAllowsContentB r) (hasExpect100B r.headers)
          (requestTrailersB ctx r) = none := by
        unfold encStateFor
        simp [hh]
      rw [hst] at hmsg
      have hnil : pieces = [] ∧ trailers = [] ∧ bytes = requestHeadBytes r := by
        cases pieces with
        | nil =>
          cases trailers with
          | nil =>
            simp only [Encoder.message, Option.some.injEq] at hmsg
            exact ⟨rfl, rfl, hmsg.symm⟩
          | cons t ts => simp [Encoder.message] at hmsg
        | cons p ps => simp [Encoder.message] at hmsg
      obtain ⟨rfl, rfl, rfl⟩ := hnil
      have hte : combinedValue r.headers (str "Transfer-Encoding") = none := by
        rcases framing_request hf.framing with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · exact h
        · exact h
        · cases hh
      have key := requestSendOk_intro hf [] [] [] (requestTrailersB_nil hf)
        (by
          unfold SendBody
          rw [hte]
          exact ⟨(hf.noTe hte).1, rfl, rfl⟩)
        (by
          intro n hk
          subst hk
          cases n with
          | zero => rfl
          | succ n => cases hh)
        (fun _ => ⟨rfl, rfl, rfl⟩) (fun hc => absurd rfl hc)
        (by
          intro he
          have := hf.expect
          rw [he] at this
          have hk := contentKind_not_headOnly (by simpa using this)
          rw [hh] at hk
          cases hk)
      rw [List.append_nil] at key
      exact key
    | false =>
      rw [encStateFor_some hh] at hmsg
      simp only [Encoder.message] at hmsg
      rcases framing_request hf.framing with ⟨_, _, rfl⟩ | ⟨hte, v, hcl, hv, rfl⟩ |
        ⟨tv, tcs, hte, hcl, hp, hcf, rfl⟩
      · cases hh
      · -- Content-Length: the pieces as they are
        cases hcs : refEnc.contents _ pieces with
        | none =>
          rw [hcs] at hmsg
          cases hmsg
        | some os =>
          obtain ⟨out, st'⟩ := os
          rw [hcs] at hmsg
          obtain ⟨rfl, hl, hr', hal⟩ := contents_length pieces _ (decValue v) out st' rfl hcs
          have hfin : encFinish st' trailers = if (decValue v - (concat pieces).length == 0 &&
              trailers.isEmpty) = true then some [] else none := by
            unfold encFinish
            rw [hr']
          have hfe : refEnc.finish st' trailers = encFinish st' trailers := rfl
          simp only [toClose, Bool.false_eq_true, ↓reduceIte, hfe, hfin] at hmsg
          by_cases hc : (decValue v - (concat pieces).length == 0 && trailers.isEmpty) = true
          · simp only [hc, ↓reduceIte, Option.map_some, Option.some.injEq] at hmsg
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
            obtain ⟨hz, rfl⟩ := hc
            subst hmsg
            rw [List.append_nil]
            refine requestSendOk_intro hf (concat pieces) [] (concat pieces)
              (requestTrailersB_nil hf) ?_ ?_ ?_ ?_ ?_
            · unfold SendBody
              rw [hte]
              exact ⟨(hf.noTe hte).1, rfl, rfl⟩
            · intro n hk
              cases hk
              omega
            · intro h
              rw [hh] at h
              cases h
            · intro hc
              exact hal (pieces_ne_nil hc)
            · intro _ hc
              rw [hc] at hz hl
              cases hd : decValue v with
              | zero =>
                rw [hd] at hh
                cases hh
              | succ n =>
                rw [hd] at hz
                simp at hz
          · simp [hc] at hmsg
      · -- chunked: one chunk per piece, then the last chunk and the trailer section
        cases hcs : refEnc.contents _ pieces with
        | none =>
          rw [hcs] at hmsg
          cases hmsg
        | some os =>
          obtain ⟨out, st'⟩ := os
          rw [hcs] at hmsg
          obtain ⟨rfl, hr', hch', hn', ht', hsome, hnone⟩ :=
            contents_chunked pieces _ out st' rfl rfl hcs
          have hfin : encFinish st' trailers =
              if (st'.chunked && (!st'.needContent || st'.sawContent) &&
                  st'.trailersOk trailers) = true then
                some (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf trailers) ++ CRLF)
              else none := by
            unfold encFinish
            rw [hr']
          have hfe : refEnc.finish st' trailers = encFinish st' trailers := rfl
          simp only [toClose, Bool.false_eq_true, ↓reduceIte, hfe, hfin] at hmsg
          by_cases hc : (st'.chunked && (!st'.needContent || st'.sawContent) &&
              st'.trailersOk trailers) = true
          · simp only [hc, ↓reduceIte, Option.map_some, Option.some.injEq] at hmsg
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨_, hneed⟩, htr⟩ := hc
            rw [ht'] at htr
            rw [hn'] at hneed
            subst hmsg
            rw [List.append_assoc]
            obtain ⟨_, _, _, tcs', hS, _, hcf', hcod, hk⟩ := hf.withTe hte
            have htS : trailers.all sendFieldB = true := by
              simp only [requestTrailersB, Bool.and_eq_true] at htr
              exact htr.1.1.1.1.1
            refine requestSendOk_intro hf (concat pieces) trailers _ htr ?_ ?_ ?_ ?_ ?_
            · unfold SendBody
              rw [hte]
              refine ⟨tcs', hS, ?_⟩
              simp only [hcf', ↓reduceIte]
              refine ⟨hcod, ⟨pieces.map fun p => ⟨[], p⟩, [], trailers⟩,
                ⟨pieces.map chunkOf, renderChunkSize 0, fieldLinesOf trailers, ?_,
                  chunks_strict pieces hne, renderChunkSize_last,
                  sendFields_canonical trailers htS⟩, chunks_content pieces, rfl⟩
              simp only [List.append_assoc]
            · intro n hk
              cases hk
            · intro h
              rw [hh] at h
              cases h
            · intro hc
              exact (hsome (pieces_ne_nil hc)).1
            · intro he
              refine concat_ne_nil hne fun hp => ?_
              have hsaw := hnone hp
              rw [he] at hneed
              rw [hsaw] at hneed
              cases hneed
          · simp [hc] at hmsg
  · simp only [hB, Bool.false_eq_true, ↓reduceIte] at hmsg
    simp [Encoder.message] at hmsg

theorem ref_requestComplete :
    ∀ ctx r kind pieces trailers bytes, r.content = [] → r.trailers = [] →
      (∀ p ∈ pieces, p ≠ []) → (headOnly kind = true → pieces = [] ∧ trailers = []) →
      Framing strictChoices ⟨true, [], 0, r.headers⟩ (.ok kind) →
      RequestSendOk ctx { r with content := concat pieces, trailers } bytes →
      refEnc.message kind (refEnc.request ctx r kind) pieces trailers ≠ none := by
  intro ctx r kind pieces trailers bytes _ _ hne hho hF hS
  have hfr := ((framingF_iff _ _ _).mp hF).symm
  obtain ⟨hf, htr, hallow, hexp, hlenK⟩ := headFacts_of_sendOk hfr hS
  have hre : refEnc.request ctx r kind = encRequest ctx r kind := rfl
  rw [hre]
  unfold encRequest
  simp only [(requestHeadB_iff ctx r kind).mpr hf, ↓reduceIte]
  cases hh : headOnly kind with
  | true =>
    obtain ⟨rfl, rfl⟩ := hho hh
    simp [encStateFor, hh, Encoder.message]
  | false =>
    rw [encStateFor_some hh]
    simp only [Encoder.message]
    have hal : pieces ≠ [] → requestAllowsContentB r = true :=
      fun hp => hallow (concat_ne_nil hne hp)
    rcases framing_request hfr with ⟨_, _, rfl⟩ | ⟨hte, v, hcl, hv, rfl⟩ |
      ⟨tv, tcs, hte, hcl, hp, hcf, rfl⟩
    · cases hh
    · obtain ⟨hl, rfl⟩ := hlenK _ rfl
      obtain ⟨out, st', hcs, hr'⟩ := contents_length_some pieces
        { remaining := some (decValue v), chunked := false,
          allowContent := requestAllowsContentB r, needContent := hasExpect100B r.headers,
          sawContent := false, trailersOk := requestTrailersB ctx r }
        (decValue v) rfl hal hne (by omega)
      rw [hcs]
      have hfe : refEnc.finish st' [] = encFinish st' [] := rfl
      have hfin : encFinish st' [] = some [] := by
        unfold encFinish
        rw [hr']
        simp [hl]
      simp [toClose, hfe, hfin]
    · obtain ⟨out, st', hcs, hr', hch', hn', ht', hsome, _⟩ := contents_noLength_some pieces
        { remaining := none, chunked := true,
          allowContent := requestAllowsContentB r, needContent := hasExpect100B r.headers,
          sawContent := false, trailersOk := requestTrailersB ctx r }
        rfl hal hne
      rw [hcs]
      have hfe : refEnc.finish st' trailers = encFinish st' trailers := rfl
      have hneed : (!st'.needContent || st'.sawContent) = true := by
        rw [hn']
        cases he : hasExpect100B r.headers with
        | false => rfl
        | true =>
          have := hsome (pieces_ne_nil (hexp he))
          simp [this]
      have hfin : encFinish st' trailers =
          some (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf trailers) ++ CRLF) := by
        unfold encFinish
        rw [hr']
        simp [hch', hneed, ht', htr]
      simp [toClose, hfe, hfin]

end Http1Spec.Ref
