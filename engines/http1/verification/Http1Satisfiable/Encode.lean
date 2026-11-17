import Http1ProtoSpec

/-! RFC 9112 sections 2, 3, 4 and 5: canonical head serialization preserves
the protocol's sender meaning for every valid message, including arbitrary
application fields. No selected-message premise is used. -/

namespace Http1Spec.Interface

set_option autoImplicit false

def fieldLines (fs : List Field) : List Bytes :=
  fs.map (fun f => f.name ++ str ": " ++ f.value)

def requestHeadBytes (r : Request) : Bytes :=
  (RequestLine.mk r.method r.target r.version).render ++ CRLF ++
    joinLines (fieldLines r.headers) ++ CRLF

def responseHeadBytes (r : Response) : Bytes :=
  (StatusLine.mk r.version r.status r.reason).render ++ CRLF ++
    joinLines (fieldLines r.headers) ++ CRLF

theorem canonical_fields {lines : List Bytes} {fs : List Field}
    (h : SendFields lines fs) : SendFields (fieldLines fs) fs := by
  induction h with
  | nil => exact .nil
  | @cons raw f raws fs hf _ ih =>
    obtain ⟨_, _, _, hn, _, hv, _⟩ := hf
    refine .cons ?_ ih
    exact ⟨[bSP], [], by simp [str, chr, bColon, bSP, List.append_assoc], hn,
      star_oneOf _ _ (by decide), hv, ⟨0, rfl⟩⟩

/-- Every permitted request can use this head while keeping its original
body encoding, including chunk boundaries and trailers. -/
theorem canonical_request {ctx : ClientSendCtx} {r : Request} {wire : Bytes}
    (h : RequestSendOk ctx r wire) :
    ∃ body, RequestSendOk ctx r (requestHeadBytes r ++ body) := by
  obtain ⟨lines, body, _, hrl, hv, hu, hh, hf, rest⟩ := h
  refine ⟨body, fieldLines r.headers, body, ?_, hrl, hv, hu, hh, canonical_fields hf, rest⟩
  simp [requestHeadBytes, List.append_assoc]

/-- The response's clock and closure obligations survive the same head
serialization. They are facts about its fields and context. -/
theorem canonical_response {ctx : ServerSendCtx} {r : Response} {wire : Bytes}
    {closes : Bool} (h : ResponseSendRecommended ctx r wire closes) :
    ∃ body, ResponseSendRecommended ctx r (responseHeadBytes r ++ body) closes := by
  obtain ⟨hs, hd, hc⟩ := h
  obtain ⟨lines, body, _, hsl, hstatus, hv, hf, rest⟩ := hs
  refine ⟨body, ?_, hd, hc⟩
  refine ⟨fieldLines r.headers, body, ?_, hsl, hstatus, hv, canonical_fields hf, rest⟩
  simp [responseHeadBytes, List.append_assoc]

#print axioms canonical_fields
#print axioms canonical_request
#print axioms canonical_response

end Http1Spec.Interface
