import Http3.Facts.MessagePart.Frames

section

set_option autoImplicit false

namespace Http3Spec.Properties.Message

open Http3Spec Http3Spec.Properties.Exchange

/-! ## Requests -/

/-- A request: its header section, its content as DATA frames, and possibly a
trailer section. -/
def requestItems (fs : FieldList) (sec : Bytes) (chunks : List Bytes) (trailer : Option (FieldList × Bytes)) :
    Items :=
  (.headers sec, fs) :: (dataItems chunks ++ trailerItems trailer)

theorem message_frames (pre : Items) (h : ∀ p ∈ pre, MessageFrame p.1) (sec : Bytes) (fs : FieldList)
    (chunks : List Bytes) (trailer : Option (FieldList × Bytes)) :
    ∀ p ∈ pre ++ (.headers sec, fs) :: (dataItems chunks ++ trailerItems trailer), MessageFrame p.1 := by
  intro p hp
  simp only [dataItems, trailerItems, List.mem_cons, List.mem_append, List.mem_map] at hp
  rcases hp with hp | rfl | ⟨d, -, rfl⟩ | ⟨t, -, rfl⟩
  · exact h p hp
  all_goals trivial

/-- RFC 9114 §4.1, §4.1.2, §4.2, §4.3.1, §4.4, §5.2, §6.1, §7.2 (with RFC 9110
§8.6 and §6.5): every valid request can be finished. A client whose
connection history is valid (from `InitialSendState`, by `SendTransitions`)
can send any request whose header section is valid (`HttpSemantics.sectionValid`
with its own scheme rules, at most one :authority), with any content whose
length agrees with its Content-Length (absent, equal, or a CONNECT request,
which has no content), and any valid trailer section, then close the stream
(`MessageSendHistoryOk`, FIN). Any server that has not rejected the stream by
GOAWAY and knows the same schemes opens the stream and processes every frame
and the clean end with no required error. -/
theorem request_finishes (initial s : SendState) (before : List SendAction) (initOk : InitialSendState initial)
    (client : initial.role = .client) (hist : SendTransitions initial before s)
    (fs : FieldList) (sec : Bytes) (chunks : List Bytes) (trailer : Option (FieldList × Bytes))
    (valid : HttpSemantics.sectionValid .http3 .request (fun _ => false)
      (fun b => s.schemes.mandatoryAuthority (protocolBytes b)) (semanticsFields fs) = true)
    (oneAuthority : (valuesOf fs ":authority").length ≤ 1)
    (content : contentLengthOf fs = .absent ∨ contentLengthOf fs = .value (chunks.map List.length).sum ∨
      (valuesOf fs ":method").head? = some (lit "CONNECT"))
    (trailerValid : ∀ t ∈ trailer, HttpSemantics.sectionValid .http3 .trailers (fun _ => false)
      (fun _ => false) (semanticsFields t.1) = true)
    (secSize : sec.length < 2 ^ 62) (chunkSize : ∀ d ∈ chunks, d.length < 2 ^ 62)
    (trailerSize : ∀ t ∈ trailer, t.2.length < 2 ^ 62) :
    MessageSendHistoryOk .request {} (sentFrames s before (requestItems fs sec chunks trailer)) (some .fin) false ∧
    ∀ (c : ConnState) (sid : Nat), c.role = .server → isClientBidi sid = true →
      goawayCovers c.sentGoaway sid = false → c.schemes = s.schemes →
      Receives c .fresh (.newBidi sid :: ((requestItems fs sec chunks trailer).map event ++ [.finish []])) c
        (.request sid (itemsMsg .request {} (requestItems fs sec chunks trailer)) false) := by
  have role : s.role = .client := (transitions_role hist).trans client
  obtain ⟨lenv, strict, hcl, hlen⟩ := clRule_ok (definedWithContent .request (valuesOf fs ":method").head? none)
    (contentLengthOf fs) (chunks.map List.length).sum (by
      rcases content with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp [definedWithContent, h])))
  have must : (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority fs).must = false := by
    simp [requestHeaderCheckWith, valid]
  have may : (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority fs).may = false := by
    simp [requestHeaderCheckWith]
    omega
  have hh := msgFrame_request_header {} false rfl rfl fs s.schemes.mandatoryAuthority 0 must may hcl
  have next1 : (msgFrame .request {} FrameType.headers 0 fs).2.2 =
      { ({} : MsgState) with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                             clStrict := strict } := by
    rw [msgFrame_next .request {} FrameType.headers 0 fs (fun _ => false) s.schemes.mandatoryAuthority, hh]
  obtain ⟨dsends, dmsg⟩ := data_sends .request s role
    { ({} : MsgState) with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                           clStrict := strict } chunks rfl rfl chunkSize
    (fun n hn => by have := hlen n hn; simp only at this ⊢; omega)
  have hend := endOfMessage_ok
    { ({} : MsgState) with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                           clStrict := strict, dataLen := 0 + (chunks.map List.length).sum }
    (fun n hn => by have := hlen n hn; simp only at this ⊢; omega)
  obtain ⟨tsends, tcomplete, tcontent⟩ := trailer_sends .request s role _ rfl rfl hend trailer trailerValid
    trailerSize
  have sends : SendsItems .request s {} (requestItems fs sec chunks trailer) := by
    refine ⟨canSend_headers s .request {} sec fs role secSize rfl (by rw [hh]) (by rw [hh]), ?_⟩
    show SendsItems .request s (msgFrame .request {} FrameType.headers 0 fs).2.2
      (dataItems chunks ++ trailerItems trailer)
    rw [next1]
    exact sendsItems_append .request s _ _ _ dsends (by rw [dmsg]; exact tsends)
  have final : itemsMsg .request {} (requestItems fs sec chunks trailer) =
      itemsMsg .request
        { ({} : MsgState) with phase := .body, method := (valuesOf fs ":method").head?, contentLength := lenv,
                               clStrict := strict, dataLen := 0 + (chunks.map List.length).sum }
        (trailerItems trailer) := by
    show itemsMsg .request (msgFrame .request {} FrameType.headers 0 fs).2.2
      (dataItems chunks ++ trailerItems trailer) = _
    rw [next1, itemsMsg_append, dmsg]
  have frames := message_frames [] (fun _ h => by cases h) sec fs chunks trailer
  refine ⟨history_ok .request {} initial s before _ client rfl (fun _ => rfl) (by decide) initOk hist
    (fun p hp => afterFrame_message s p.1 p.2 (frames p hp)) (by simp [requestItems]) sends
    (by rw [final]; exact tcomplete) (by rw [final]; exact tcontent), ?_⟩
  intro c sid hrole hbidi rej schemes
  have hb := step_newBidi c sid hrole hbidi rej
  refine .cons hb.1 ?_
  rw [hb.2]
  refine receives_append _ _ (request_receives c sid false s rej schemes {} _ sends frames) ?_
  refine .cons ((step_request_finish c sid _ false).mpr ⟨endErrors_nil _ ?_, rej⟩) ?_
  · rw [final]
    exact tcontent
  · rw [step_request_finish_next]
    exact .nil

/-! ## Responses -/

/-- Interim responses (§4.1, RFC 9110 §15.2), each a HEADERS frame. -/
def interimItems (interims : List (FieldList × Bytes)) : Items := interims.map fun i => (.headers i.2, i.1)

/-- §4.1: "zero or more interim HTTP responses" can be sent while the final
response has not. -/
theorem interims_send (s : SendState) (role : s.role = .server) :
    ∀ (m : MsgState) (b : Bool) (interims : List (FieldList × Bytes)), m.phase = .header b → m.tunnel = false →
      (∀ i ∈ interims, HttpSemantics.sectionValid .http3 .response (fun _ => false) (fun _ => false)
        (semanticsFields i.1) = true ∧ ∃ st, statusOf i.1 = some st ∧ st < 200) →
      (∀ i ∈ interims, i.2.length < 2 ^ 62) →
      SendsItems .response s m (interimItems interims) ∧
        ∃ b', itemsMsg .response m (interimItems interims) = { m with phase := .header b' }
  | m, b, [], hp, _, _, _ => ⟨trivial, b, by show m = _; rw [← hp]⟩
  | m, b, i :: rest, hp, ht, hv, hsz => by
    obtain ⟨v, st, hst, lt⟩ := hv i List.mem_cons_self
    have e := msgFrame_interim m b hp ht i.1 s.schemes.mandatoryAuthority 0 v st hst lt
    have e' := msgFrame_interim m b hp ht i.1 (fun _ => false) 0 v st hst lt
    obtain ⟨rs, b', hb'⟩ := interims_send s role { m with phase := .header true } true rest rfl ht
      (fun j hj => hv j (List.mem_cons_of_mem _ hj)) (fun j hj => hsz j (List.mem_cons_of_mem _ hj))
    refine ⟨⟨canSend_headers s .response m i.2 i.1 role (hsz i List.mem_cons_self) ht (by rw [e]) (by rw [e]),
      ?_⟩, b', ?_⟩
    · show SendsItems .response s (msgFrame .response m FrameType.headers 0 i.1).2.2 (interimItems rest)
      rw [e']
      exact rs
    · show itemsMsg .response (msgFrame .response m FrameType.headers 0 i.1).2.2 (interimItems rest) = _
      rw [e', hb']

/-- A response: interim responses, the final response's header section, its
content as DATA frames, and possibly a trailer section. -/
def responseItems (interims : List (FieldList × Bytes)) (fs : FieldList) (sec : Bytes) (chunks : List Bytes)
    (trailer : Option (FieldList × Bytes)) : Items :=
  interimItems interims ++ (.headers sec, fs) :: (dataItems chunks ++ trailerItems trailer)

/-- RFC 9114 §4.1, §4.1.2, §4.2, §4.3.2, §4.4, §7.2 (with RFC 9110 §6.4.1,
§8.6, §15.2): every valid response can be finished. A server whose connection
history is valid can answer a request (`reqFs`) with any valid interim
responses, then any valid final response, with any content whose length agrees
with its Content-Length (absent, equal, or a response defined as having no
content), and any valid trailer section unless the response opened a CONNECT
tunnel, then close the stream (`MessageSendHistoryOk`, FIN). The client that
sent that request processes every frame and the clean end with no required
error. -/
theorem response_finishes (initial s : SendState) (before : List SendAction) (initOk : InitialSendState initial)
    (server : initial.role = .server) (hist : SendTransitions initial before s) (reqFs : FieldList)
    (interims : List (FieldList × Bytes)) (fs : FieldList) (sec : Bytes) (chunks : List Bytes)
    (trailer : Option (FieldList × Bytes)) (st : Nat)
    (interimValid : ∀ i ∈ interims, HttpSemantics.sectionValid .http3 .response (fun _ => false)
      (fun _ => false) (semanticsFields i.1) = true ∧ ∃ st, statusOf i.1 = some st ∧ st < 200)
    (valid : HttpSemantics.sectionValid .http3 .response (fun _ => false) (fun _ => false)
      (semanticsFields fs) = true)
    (hst : statusOf fs = some st) (isFinal : 200 ≤ st)
    (content : contentLengthOf fs = .absent ∨ contentLengthOf fs = .value (chunks.map List.length).sum ∨
      definedWithContent .response (valuesOf reqFs ":method").head? (some st) = some false)
    (tunnelTrailer : (valuesOf reqFs ":method").head? = some (lit "CONNECT") → st < 300 → trailer = none)
    (trailerValid : ∀ t ∈ trailer, HttpSemantics.sectionValid .http3 .trailers (fun _ => false)
      (fun _ => false) (semanticsFields t.1) = true)
    (interimSize : ∀ i ∈ interims, i.2.length < 2 ^ 62) (secSize : sec.length < 2 ^ 62)
    (chunkSize : ∀ d ∈ chunks, d.length < 2 ^ 62) (trailerSize : ∀ t ∈ trailer, t.2.length < 2 ^ 62) :
    MessageSendHistoryOk .response { method := (valuesOf reqFs ":method").head? }
      (sentFrames s before (responseItems interims fs sec chunks trailer)) (some .fin) false ∧
    ∀ c : ConnState,
      Receives c StreamState.newRequest
        (.sentHeaders reqFs :: ((responseItems interims fs sec chunks trailer).map event ++ [.finish []])) c
        (.response (itemsMsg .response { method := (valuesOf reqFs ":method").head? }
          (responseItems interims fs sec chunks trailer))) := by
  have role : s.role = .server := (transitions_role hist).trans server
  obtain ⟨isends, b', hb'⟩ := interims_send s role { method := (valuesOf reqFs ":method").head? } false
    interims rfl rfl interimValid interimSize
  obtain ⟨lenv, strict, hcl, hlen⟩ := clRule_ok
    (definedWithContent .response (valuesOf reqFs ":method").head? (some st)) (contentLengthOf fs)
    (chunks.map List.length).sum content
  obtain ⟨tun, hf, htun⟩ := msgFrame_final { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
      phase := .header b' } b' rfl rfl fs s.schemes.mandatoryAuthority 0 valid st hst isFinal hcl
  have next2 : (msgFrame .response { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
      phase := .header b' } FrameType.headers 0 fs).2.2 =
      { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
        phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs } := by
    rw [msgFrame_resp_om .response _ FrameType.headers 0 fs (fun _ => false) s.schemes.mandatoryAuthority, hf]
  -- The content and the trailer section, outside or inside a tunnel.
  have tail : SendsItems .response s
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer) ∧
      (∀ b, (itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer)).phase ≠ .header b) ∧
      ((itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer)).tunnel = false →
       (itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer)).phase = .body →
       endOfMessage (itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer)) = ([], [])) := by
    cases tun with
    | false =>
      obtain ⟨dsends, dmsg⟩ := data_sends .response s role
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := false, finalFields := some fs }
        chunks rfl rfl chunkSize (fun n hn => by have := hlen n hn; simp only at this ⊢; omega)
      have hend := endOfMessage_ok
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := false, finalFields := some fs,
          dataLen := 0 + (chunks.map List.length).sum }
        (fun n hn => by have := hlen n hn; simp only at this ⊢; omega)
      obtain ⟨tsends, tcomplete, tcontent⟩ := trailer_sends .response s role _ rfl rfl hend trailer trailerValid
        trailerSize
      refine ⟨sendsItems_append .response s _ _ _ dsends (by rw [dmsg]; exact tsends), ?_, ?_⟩
      · rw [itemsMsg_append, dmsg]
        exact tcomplete
      · rw [itemsMsg_append, dmsg]
        exact tcontent
    | true =>
      obtain ⟨connect, below⟩ := htun rfl
      have none := tunnelTrailer connect below
      subst none
      obtain ⟨dsends, dmsg⟩ := tunnel_data_sends .response s role
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := true, finalFields := some fs }
        chunks rfl chunkSize
      have nil : trailerItems none = [] := rfl
      rw [nil, List.append_nil, dmsg]
      refine ⟨dsends, fun b h => ?_, fun h => ?_⟩ <;> simp at h
  have sends : SendsItems .response s { method := (valuesOf reqFs ":method").head? }
      (responseItems interims fs sec chunks trailer) := by
    refine sendsItems_append .response s _ _ _ isends ?_
    rw [hb']
    refine ⟨canSend_headers s .response _ sec fs role secSize rfl (by rw [hf]) (by rw [hf]), ?_⟩
    show SendsItems .response s (msgFrame .response _ FrameType.headers 0 fs).2.2
      (dataItems chunks ++ trailerItems trailer)
    rw [next2]
    exact tail.1
  have final : itemsMsg .response { method := (valuesOf reqFs ":method").head? }
      (responseItems interims fs sec chunks trailer) =
      itemsMsg .response
        { ({ method := (valuesOf reqFs ":method").head? } : MsgState) with
          phase := .body, contentLength := lenv, clStrict := strict, tunnel := tun, finalFields := some fs }
        (dataItems chunks ++ trailerItems trailer) := by
    unfold responseItems
    rw [itemsMsg_append, hb']
    show itemsMsg .response (msgFrame .response _ FrameType.headers 0 fs).2.2
      (dataItems chunks ++ trailerItems trailer) = _
    rw [next2]
  have frames := message_frames (interimItems interims)
    (fun p hp => by
      simp only [interimItems, List.mem_map] at hp
      obtain ⟨i, -, rfl⟩ := hp
      trivial) sec fs chunks trailer
  refine ⟨history_ok .response _ initial s before _ server rfl (fun h => by cases h) (by decide) initOk hist
    (fun p hp => afterFrame_message s p.1 p.2 (frames p hp)) (by simp [responseItems]) sends
    (by rw [final]; exact tail.2.1) (by rw [final]; exact tail.2.2), ?_⟩
  intro c
  have hs := step_sentHeaders c reqFs
  refine .cons hs.1 ?_
  rw [hs.2]
  refine receives_append _ _ (response_receives c s _ _ sends frames) ?_
  refine .cons ((step_response_finish c _).mpr ⟨?_, endErrors_nil _ ?_⟩) ?_
  · rw [final]
    exact tail.2.1
  · rw [final]
    exact tail.2.2
  · rw [step_response_finish_next]
    exact .nil

/-! ## The premises hold -/

/-- A POST with five octets of content in two DATA frames and a trailer
section. -/
def postFields : FieldList :=
  [(lit ":method", lit "POST"), (lit ":scheme", lit "https"), (lit ":authority", lit "example.com"),
   (lit ":path", lit "/upload"), (lit "content-length", lit "5")]

def postChunks : List Bytes := [lit "he", lit "llo"]

def postTrailer : FieldList := [(lit "x-checksum", lit "1")]

/-- A CONNECT request (§4.4): no :scheme or :path, an authority-form
:authority. -/
def connectFields : FieldList := [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com:443")]

/-- An interim 103 response, then 200 with five octets of content and a
trailer section. -/
def earlyHints : FieldList := [(lit ":status", lit "103"), (lit "link", lit "</style.css>; rel=preload")]

/-- The GET of `exchange_satisfies`, the POST, and the CONNECT can each be
finished from the client's start of the connection; the 200 to the GET, the
103 then 200 to the POST, and the 200 to the CONNECT (a tunnel carrying data)
can each be finished by the server. -/
theorem premises_hold :
    (MessageSendHistoryOk .request {} (sentFrames clientStarted startup (requestItems reqFields reqSection [] none))
      (some .fin) false) ∧
    (MessageSendHistoryOk .request {}
      (sentFrames clientStarted startup (requestItems postFields reqSection postChunks (some (postTrailer, []))))
      (some .fin) false) ∧
    (MessageSendHistoryOk .request {}
      (sentFrames clientStarted startup (requestItems connectFields reqSection [lit "tunnel data"] none))
      (some .fin) false) ∧
    (MessageSendHistoryOk .response { method := (valuesOf reqFields ":method").head? }
      (sentFrames serverStarted startup (responseItems [] respFields respSection [body] none)) (some .fin) false) ∧
    (MessageSendHistoryOk .response { method := (valuesOf postFields ":method").head? }
      (sentFrames serverStarted startup
        (responseItems [(earlyHints, [])] respFields respSection postChunks (some (postTrailer, []))))
      (some .fin) false) ∧
    (MessageSendHistoryOk .response { method := (valuesOf connectFields ":method").head? }
      (sentFrames serverStarted startup
        (responseItems [] [(lit ":status", lit "200")] respSection [lit "tunnel data"] none))
      (some .fin) false) := by
  refine ⟨(request_finishes clientFresh clientStarted startup (initial _) rfl client_startup reqFields reqSection
      [] none (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel)) (fun _ h => by cases h)
      (by decide +kernel) (fun _ h => by cases h) (fun _ h => by cases h)).1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (request_finishes clientFresh clientStarted startup (initial _) rfl client_startup postFields reqSection
      postChunks (some (postTrailer, [])) (by decide +kernel) (by decide +kernel)
      (Or.inr (Or.inl (by decide +kernel))) (fun t h => by cases h; decide +kernel) (by decide +kernel)
      (fun d h => by simp [postChunks] at h; rcases h with rfl | rfl <;> decide +kernel)
      (fun t h => by cases h; decide)).1
  · exact (request_finishes clientFresh clientStarted startup (initial _) rfl client_startup connectFields
      reqSection [lit "tunnel data"] none (by decide +kernel) (by decide +kernel)
      (Or.inr (Or.inr (by decide +kernel))) (fun _ h => by cases h) (by decide +kernel)
      (fun d h => by simp at h; subst h; decide +kernel) (fun _ h => by cases h)).1
  · exact (response_finishes serverFresh serverStarted startup (initial _) rfl server_startup reqFields [] respFields
      respSection [body] none 200 (fun _ h => by cases h) (by decide +kernel) (by decide +kernel) (by decide)
      (Or.inr (Or.inl (by decide +kernel))) (fun h => absurd h (by decide +kernel)) (fun _ h => by cases h)
      (fun _ h => by cases h) (by decide +kernel) (fun d h => by simp at h; subst h; decide +kernel)
      (fun _ h => by cases h)).1
  · exact (response_finishes serverFresh serverStarted startup (initial _) rfl server_startup postFields
      [(earlyHints, [])] respFields respSection postChunks (some (postTrailer, [])) 200
      (fun i h => by simp at h; subst h; exact ⟨by decide +kernel, 103, by decide +kernel, by decide⟩)
      (by decide +kernel) (by decide +kernel) (by decide) (Or.inr (Or.inl (by decide +kernel)))
      (fun h => absurd h (by decide +kernel)) (fun t h => by cases h; decide +kernel)
      (fun i h => by simp at h; subst h; decide) (by decide +kernel)
      (fun d h => by simp [postChunks] at h; rcases h with rfl | rfl <;> decide +kernel)
      (fun t h => by cases h; decide)).1
  · exact (response_finishes serverFresh serverStarted startup (initial _) rfl server_startup connectFields []
      [(lit ":status", lit "200")] respSection [lit "tunnel data"] none 200 (fun _ h => by cases h)
      (by decide +kernel) (by decide +kernel) (by decide) (Or.inr (Or.inr (by decide +kernel)))
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (by decide +kernel)
      (fun d h => by simp at h; subst h; decide +kernel) (fun _ h => by cases h)).1

/-! ## A request can be started whatever schemes the sender knows -/

/-- The scheme rules enter a request's validity only through whether its
scheme has a mandatory authority (RFC 9114 §4.3.1). -/
theorem requestPseudo_congr (v : HttpSemantics.Version) (om₁ om₂ : HttpSemantics.Bytes → Bool)
    (fs : List HttpSemantics.Field)
    (h : ∀ sc, HttpSemantics.evaluatedValues fs (HttpSemantics.ascii ":scheme") = [sc] →
      HttpSemantics.authorityMandatory om₁ sc = HttpSemantics.authorityMandatory om₂ sc) :
    HttpSemantics.requestPseudo v om₁ fs = HttpSemantics.requestPseudo v om₂ fs := by
  unfold HttpSemantics.requestPseudo
  dsimp only
  split
  · split
    · rfl
    · split
      · rename_i sc p hs _
        rw [h sc hs]
      · rfl
  · rfl

/-- A GET over https is a valid request whatever extension schemes the sender
knows (§4.3.1): https has a mandatory authority anyway. -/
theorem get_valid (om : Bytes → Bool) :
    HttpSemantics.sectionValid .http3 .request (fun _ => false)
      (fun (b : HttpSemantics.Bytes) => om (protocolBytes b)) (semanticsFields reqFields) = true := by
  have base : HttpSemantics.sectionValid .http3 .request (fun _ => false) (fun _ => false)
      (semanticsFields reqFields) = true := by decide +kernel
  have https : HttpSemantics.httpScheme (HttpSemantics.ascii "https") = true := by decide +kernel
  have hs : HttpSemantics.evaluatedValues (semanticsFields reqFields) (HttpSemantics.ascii ":scheme") =
      [HttpSemantics.ascii "https"] := by decide +kernel
  simp only [HttpSemantics.sectionValid] at base ⊢
  rw [requestPseudo_congr .http3 (fun b => om (protocolBytes b)) (fun _ => false) _ (fun sc h => by
    rw [hs] at h
    cases h
    simp [HttpSemantics.authorityMandatory, https])]
  exact base

/-! ## Never stuck: every message a sender has started can be finished -/

/-- The message state allows a clean end (FIN), as `MessageSendHistoryOk`
asks. -/
def FinOk (m : MsgState) : Prop :=
  (∀ b, m.phase ≠ .header b) ∧ (m.tunnel = false → m.phase = .body → endOfMessage m = ([], []))

/-- What every message state a sender reaches satisfies: before the header
section there is no content and no tunnel, a tunnel is only ever inside the
content (§4.4), and the content never passes the Content-Length (§4.1.2). -/
def Reachable (m : MsgState) : Prop :=
  (∀ b, m.phase = .header b → m.dataLen = 0 ∧ m.tunnel = false) ∧
  (m.tunnel = true → m.phase = .body) ∧
  (∀ n, m.contentLength = some n → m.dataLen ≤ n)

theorem msgFrame_in_tunnel (k : MsgKind) (m : MsgState) (t len : Nat) (fs : FieldList) (om : Bytes → Bool)
    (ht : m.tunnel = true) : (msgFrame k m t len fs om).2.2 = m := by
  unfold msgFrame
  simp only [ht, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

theorem headerSection_next (k : MsgKind) (m : MsgState) (fs : FieldList) (om : Bytes → Bool) :
    (headerSection k m fs om).2.2.dataLen = m.dataLen ∧
    ((headerSection k m fs om).2.2.tunnel = true →
      (headerSection k m fs om).2.2.phase = .body ∨ m.tunnel = true) ∧
    (∀ b, (headerSection k m fs om).2.2.phase = .header b → (headerSection k m fs om).2.2.tunnel = m.tunnel) := by
  unfold headerSection
  cases k <;> dsimp only <;> (repeat' split) <;> simp_all

theorem reachable_step (k : MsgKind) (m : MsgState) (t len : Nat) (fs : FieldList) (om : Bytes → Bool)
    (h1 : (msgFrame k m t len fs om).1 = []) (h2 : (msgFrame k m t len fs om).2.1 = []) (r : Reachable m) :
    Reachable (msgFrame k m t len fs om).2.2 := by
  obtain ⟨rh, rt, rc⟩ := r
  cases ht : m.tunnel
  · by_cases hd : t = FrameType.data
    · subst hd
      cases hp : m.phase with
      | header b => cases b <;> simp [msgFrame, ht, hp, FrameType.data] at h1
      | body =>
        rw [msgFrame_data_body k m len fs om ht hp] at h2 ⊢
        refine ⟨fun b h => (by simp [hp] at h), fun h => (by simp [ht] at h), fun n hn => ?_⟩
        simp only at hn ⊢
        rw [hn] at h2
        simp [errIf] at h2
        omega
      | trailers => simp [msgFrame, ht, hp, FrameType.data] at h1
    · by_cases hh : t = FrameType.headers
      · subst hh
        cases hp : m.phase with
        | header b =>
          have e : msgFrame k m FrameType.headers len fs om = headerSection k m fs om := by
            simp [msgFrame, ht, hp, FrameType.headers, FrameType.data]
          rw [e]
          obtain ⟨d, tb, ph⟩ := headerSection_next k m fs om
          have d0 := (rh b hp).1
          refine ⟨fun b' h => ⟨by rw [d, d0], by rw [ph b' h, ht]⟩, fun h => ?_,
            fun n _ => by rw [d, d0]; exact Nat.zero_le _⟩
          rcases tb h with h' | h'
          · exact h'
          · rw [ht] at h'
            cases h'
        | body =>
          have e : (msgFrame k m FrameType.headers len fs om).2.2 = { m with phase := .trailers } := by
            simp [msgFrame, ht, hp, FrameType.headers, FrameType.data]
          rw [e]
          exact ⟨fun b h => (by cases h), fun h => (by simp [ht] at h), fun n hn => rc n hn⟩
        | trailers =>
          simp [msgFrame, ht, hp, FrameType.headers, FrameType.data] at h1
      · have e : (msgFrame k m t len fs om).2.2 = m := by
          have hd' : (t == FrameType.data) = false := by simp [hd]
          have hh' : (t == FrameType.headers) = false := by simp [hh]
          simp [msgFrame, ht, hd', hh']
        rw [e]
        exact ⟨rh, rt, rc⟩
  · rw [msgFrame_in_tunnel k m t len fs om ht]
    exact ⟨rh, rt, rc⟩

theorem reachable_items (k : MsgKind) (s : SendState) :
    ∀ (m : MsgState) (items : Items), SendsItems k s m items → Reachable m → Reachable (itemsMsg k m items)
  | _, [], _, r => r
  | m, (f, fs) :: rest, hs, r => by
    have can := hs.1
    have next := reachable_step k m f.type f.dataLen fs s.schemes.mandatoryAuthority can.2.2.2.2.2.2.1
      can.2.2.2.2.2.2.2.1 r
    rw [msgFrame_next k m f.type f.dataLen fs s.schemes.mandatoryAuthority (fun _ => false)] at next
    exact reachable_items k s _ rest hs.2 next

/-- The longest DATA payload a frame can carry (RFC 9000 §16). -/
def maxChunk : Nat := 2 ^ 62 - 1

theorem maxChunk_lt : maxChunk < 2 ^ 62 := by unfold maxChunk; decide

theorem maxChunk_pos : 0 < maxChunk := by unfold maxChunk; decide

/-- Content of `x` octets as DATA frames each short enough to send. -/
def fill (x : Nat) : List Bytes :=
  List.replicate (x / maxChunk) (List.replicate maxChunk 0) ++ [List.replicate (x % maxChunk) 0]

theorem fill_ok (x : Nat) : ((fill x).map List.length).sum = x ∧ ∀ d ∈ fill x, d.length < 2 ^ 62 := by
  constructor
  · have h := Nat.div_add_mod' x maxChunk
    simpa only [fill, List.map_append, List.map_replicate, List.length_replicate, List.map_cons, List.map_nil,
      List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul, Nat.add_zero] using h
  · intro d hd
    simp only [fill, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    have lt := maxChunk_lt
    rcases hd with ⟨-, rfl⟩ | rfl
    · rw [List.length_replicate]
      exact lt
    · rw [List.length_replicate]
      have := Nat.mod_lt x maxChunk_pos
      omega

/-- The sender's role for a message kind (§6.1, §6.2.2). -/
def SenderRole (k : MsgKind) (s : SendState) : Prop :=
  match k with
  | .request => s.role = .client
  | .response | .push => s.role = .server

/-- RFC 9114 §4.1: from every message state a sender reaches, the message can
still be finished with DATA and HEADERS frames the rules allow: a header
section if none was sent (a GET over https for a request, whatever schemes the
sender knows; a 200 for a response), the rest of the content its
Content-Length declares, and nothing more otherwise. -/
theorem can_finish (k : MsgKind) (s : SendState) (role : SenderRole k s) (hk : k ≠ .push)
    (m : MsgState) (r : Reachable m) :
    ∃ items : Items, (∀ p ∈ items, MessageFrame p.1) ∧ SendsItems k s m items ∧ FinOk (itemsMsg k m items) := by
  obtain ⟨rh, rt, rc⟩ := r
  cases ht : m.tunnel
  · cases hp : m.phase with
    | header b =>
      cases k with
      | push => exact absurd rfl hk
      | request =>
        have must : (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority reqFields).must = false := by
          simp [requestHeaderCheckWith, get_valid]
        have may : (requestHeaderCheckWith (fun _ => false) s.schemes.mandatoryAuthority reqFields).may = false := by
          simp only [requestHeaderCheckWith]
          decide +kernel
        have hcl : contentLengthRule (definedWithContent .request (valuesOf reqFields ":method").head? none)
            (contentLengthOf reqFields) = ({}, none, false) := by decide +kernel
        have e := msgFrame_request_header m b hp ht reqFields s.schemes.mandatoryAuthority 0 must may hcl
        refine ⟨[(.headers reqSection, reqFields)], fun p hp => by simp at hp; subst hp; trivial,
          ⟨canSend_headers s .request m reqSection reqFields role (by decide +kernel) ht (by rw [e]) (by rw [e]),
            trivial⟩, ?_⟩
        show FinOk (msgFrame .request m FrameType.headers 0 reqFields).2.2
        rw [msgFrame_next .request m FrameType.headers 0 reqFields (fun _ => false) s.schemes.mandatoryAuthority, e]
        exact ⟨fun b h => (by cases h), fun _ _ => rfl⟩
      | response =>
        have valid : HttpSemantics.sectionValid .http3 .response (fun _ => false) (fun _ => false)
            (semanticsFields [(lit ":status", lit "200")]) = true := by decide +kernel
        obtain ⟨lenv, strict, hcl, hlen⟩ := clRule_ok (definedWithContent .response m.method (some 200))
          (contentLengthOf [(lit ":status", lit "200")]) 0 (Or.inl (by decide +kernel))
        obtain ⟨tun, e, -⟩ := msgFrame_final m b hp ht [(lit ":status", lit "200")] s.schemes.mandatoryAuthority 0
          valid 200 (by decide +kernel) (by decide) hcl
        refine ⟨[(.headers respSection, [(lit ":status", lit "200")])], fun p hp => by simp at hp; subst hp; trivial,
          ⟨canSend_headers s .response m respSection _ role (by decide +kernel) ht (by rw [e]) (by rw [e]),
            trivial⟩, ?_⟩
        show FinOk (msgFrame .response m FrameType.headers 0 [(lit ":status", lit "200")]).2.2
        rw [msgFrame_resp_om .response m FrameType.headers 0 _ (fun _ => false) s.schemes.mandatoryAuthority, e]
        refine ⟨fun b h => (by cases h), fun _ _ => endOfMessage_ok _ (fun n hn => ?_)⟩
        have := hlen n hn
        simp only at this ⊢
        rw [(rh b hp).1, this]
    | body =>
      cases hc : m.contentLength with
      | none =>
        refine ⟨[], fun _ h => (by cases h), trivial, fun b h => (by simp [itemsMsg, hp] at h), fun _ _ => ?_⟩
        exact endOfMessage_ok _ (fun n hn => by simp [itemsMsg, hc] at hn)
      | some n =>
        obtain ⟨sum, size⟩ := fill_ok (n - m.dataLen)
        have le := rc n hc
        obtain ⟨dsends, dmsg⟩ := data_sends k s role m (fill (n - m.dataLen)) ht hp size
          (fun n' hn' => by rw [hc] at hn'; cases hn'; rw [sum]; omega)
        refine ⟨dataItems (fill (n - m.dataLen)), fun p hp => ?_, dsends, ?_⟩
        · simp only [dataItems, List.mem_map] at hp
          obtain ⟨d, -, rfl⟩ := hp
          trivial
        · rw [dmsg]
          refine ⟨fun b h => (by simp [hp] at h), fun _ _ => endOfMessage_ok _ (fun n' hn' => ?_)⟩
          simp only [hc, Option.some.injEq] at hn'
          subst hn'
          simp only [sum]
          omega
    | trailers =>
      exact ⟨[], fun _ h => (by cases h), trivial, fun b h => (by simp [itemsMsg, hp] at h),
        fun _ h => (by simp [itemsMsg, hp] at h)⟩
  · exact ⟨[], fun _ h => (by cases h), trivial, fun b h => (by simp [itemsMsg, rt ht] at h),
      fun h => (by simp [itemsMsg, ht] at h)⟩

/-- RFC 9114 §4.1 never stuck, for requests and responses: whatever DATA and
HEADERS frames a sender has sent on a request stream under the rules, it can
send more frames the rules allow and close the stream cleanly, and the whole is
a valid sending history (`MessageSendHistoryOk`). -/
theorem message_never_stuck (k : MsgKind) (init : MsgState) (initial s : SendState)
    (before : List SendAction) (role : SenderRole k initial) (hk : k ≠ .push)
    (hinit : init = { method := init.method }) (hreq : k = .request → init.method = none)
    (initOk : InitialSendState initial) (hist : SendTransitions initial before s)
    (items : Items) (frames : ∀ p ∈ items, MessageFrame p.1) (sends : SendsItems k s init items) :
    ∃ more : Items, MessageSendHistoryOk k init (sentFrames s before (items ++ more)) (some .fin) false := by
  have sRole : SenderRole k s := by
    have := transitions_role hist
    cases k <;> simp only [SenderRole] at role ⊢ <;> rw [this] <;> exact role
  have r0 : Reachable init := by
    rw [hinit]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => (by cases h), fun _ h => by cases h⟩
  obtain ⟨more, mf, msends, fin⟩ := can_finish k s sRole hk _ (reachable_items k s init items sends r0)
  have all : ∀ p ∈ items ++ more, MessageFrame p.1 := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact frames p h
    · exact mf p h
  rw [← itemsMsg_append] at fin
  refine ⟨more, history_ok k init initial s before (items ++ more)
    (by cases k <;> exact role) hinit hreq hk initOk hist
    (fun p hp => afterFrame_message s p.1 p.2 (all p hp)) ?_ (sendsItems_append k s init items more sends msends)
    fin.1 fin.2⟩
  intro h
  have hp : (itemsMsg k init (items ++ more)).phase = .header false := by
    rw [h]
    show init.phase = .header false
    rw [hinit]
  exact fin.1 false hp

end Http3Spec.Properties.Message

end
