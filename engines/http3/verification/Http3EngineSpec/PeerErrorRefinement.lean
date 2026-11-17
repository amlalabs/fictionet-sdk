import Http3EngineSpec

namespace Http3Engine.Refinement

theorem http_error_code (error : Http3Spec.H3Error) :
    (Error.ofHttpError error).code = error.code := by
  cases error <;> rfl

theorem code_meanings_singleton (role : Role) (site : Http3Spec.CodeSite)
    (asked : Bool) (code : Nat) (connectRequest : Option Bool := none) :
    ∃ meaning, Http3Spec.codeMeanings role site asked code connectRequest = [meaning] := by
  unfold Http3Spec.codeMeanings
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩

/-- HTTP error meanings use the actual stream and rejected-request context.
CONNECT additionally needs an actual CONNECT request. QPACK's decompression
code is an extension stream error, including RFC 9204 section 7.4. -/
inductive PeerAbortMeaning (c : Config) (row : Stream) (code : Nat) : Error → Prop where
  | http (meaning : Http3Spec.H3Error)
      (shared : meaning ∈ Http3Spec.codeMeanings c.role
        (.resetStream (if row.kind = .request then .request else .push))
        row.peerAskedRejected code
        (some ((values row.requestFields ":method").head? == some (ascii "CONNECT")))) :
      PeerAbortMeaning c row code (Error.ofHttpError meaning)
  | qpack (codeIs : code = 0x200) : PeerAbortMeaning c row code .decompression

theorem peerCode_meaning (c : Config) (row : Stream) (error : Error) :
    PeerAbortMeaning c row error.code (peerCode c row error) := by
  classical
  unfold peerCode
  split
  · exact .qpack ‹_›
  · obtain ⟨meaning, shared⟩ := code_meanings_singleton c.role
      (.resetStream (if row.kind = .request then .request else .push))
      row.peerAskedRejected error.code
      (some ((values row.requestFields ":method").head? == some (ascii "CONNECT")))
    simp only [shared, List.headD_cons]
    exact .http meaning (by simp [shared])

theorem peerCode_numeric (c : Config) (row : Stream) (first second : Error)
    (same : first.code = second.code) : peerCode c row first = peerCode c row second := by
  simp only [peerCode, same]

theorem peerConnectionCode_numeric (c : Config) (first second : Error)
    (same : first.code = second.code) : peerConnectionCode c first = peerConnectionCode c second := by
  simp only [peerConnectionCode, same]

theorem aliased_rejected (c : Config) (row : Stream)
    (client : c.role = .client) (request : row.kind = .request) :
    peerCode c row (.unknown 0x10b) = .requestRejected := by
  have known : Http3Spec.knownErrorCode 0x10b = some .requestRejected := by decide
  simp [peerCode, Error.code, Http3Spec.codeMeanings, known,
    Http3Spec.unexpectedCode, Http3Spec.expectedCode, Http3Spec.CodeSite.onRequest,
    client, request, Error.ofHttpError]

theorem aliased_decompression (c : Config) (row : Stream) :
    peerCode c row (.unknown 0x200) = .decompression := by
  simp [peerCode, Error.code]

theorem protocol_non_connect_reset :
    (Http3Spec.streamStep { role := .client }
      (.response { method := some (Http3Spec.lit "GET") }) (.reset 0x10f)).peerCodes =
      [.noError] := by decide

theorem protocol_connect_reset :
    (Http3Spec.streamStep { role := .client }
      (.response { method := some (Http3Spec.lit "CONNECT") }) (.reset 0x10f)).peerCodes =
      [.connectError] := by decide

#print axioms http_error_code
#print axioms code_meanings_singleton
#print axioms peerCode_meaning
#print axioms peerCode_numeric
#print axioms peerConnectionCode_numeric
#print axioms aliased_rejected
#print axioms aliased_decompression
#print axioms protocol_non_connect_reset
#print axioms protocol_connect_reset

end Http3Engine.Refinement
