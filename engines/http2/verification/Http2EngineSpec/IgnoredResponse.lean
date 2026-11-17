import Http2EngineSpec

namespace Http2Spec.Interface.IgnoredResponse

/-- A client that has told its peer to stop creating streams. -/
def seed : Connection := {
  role := .client
  prefaceReceived := true
  goawaySent := some 0 }

theorem frame_is_ignored :
    Ignored seed .receive 2 (.headers false) = true := rfl

theorem handled_without_record :
    HandleFrame {} seed .receive 2 (.headers false) =
      ({ processFields := true }, seed) := rfl

/-- The former response metadata rule performed this write after the handler
    returned healthy and nonfailed, even when the frame had been ignored. -/
noncomputable def formerMetadata : Connection :=
  let result := HandleFrame {} seed .receive 2 (.headers false)
  Put result.2 2 { Lookup result.2 2 with noContent := true, tunnel := false, declared := none }

/-- The omitted ignore check retained an unknown identifier above both
    high-water marks, outside the old stream-storage accounting. -/
theorem former_hidden_record :
    formerMetadata.localHigh = 0 ∧ formerMetadata.remoteHigh = 0 ∧
      (formerMetadata.streams 2).noContent = true := by
  simp only [formerMetadata, handled_without_record, Put, Records.get_put,
    ↓reduceIte]
  exact ⟨rfl, rfl, trivial⟩

/-- RFC 9113 section 6.8: ignored post-GOAWAY responses are decompressed but
    cannot create stream metadata. The actual semantic transition retains the
    connection unchanged, including its finite record store. -/
theorem ignored_response_keeps_records :
    (SemanticHeaders {} seed 2 false (.response 204 none)).2 = seed := rfl

noncomputable def prefaced : Connection :=
  (Advance {} (Initial .client {}) (.frame .receive 0 (.settings []))).2

noncomputable def reachableSeed : Connection := (Advance {} prefaced (.shutdown 0)).2

/-- The same situation occurs after a genuine constructor and two kernel
    transitions; it is not confined to an arbitrary hand-built state. -/
theorem constructor_run :
    Http2Spec.Step (Initial .client {}) (.frame .receive 0 (.settings []))
      (Advance {} (Initial .client {}) (.frame .receive 0 (.settings []))).1 prefaced ∧
    Http2Spec.Step prefaced (.shutdown 0) (Advance {} prefaced (.shutdown 0)).1 reachableSeed ∧
    reachableSeed.goawaySent = some 0 ∧ reachableSeed.localHigh = 0 ∧
      reachableSeed.remoteHigh = 0 := by
  exact ⟨⟨{}, rfl⟩, ⟨{}, rfl⟩, rfl, rfl, rfl⟩

noncomputable def formerReachableMetadata : Connection :=
  let result := HandleFrame {} reachableSeed .receive 2 (.headers false)
  Put result.2 2 { Lookup result.2 2 with noContent := true, tunnel := false, declared := none }

theorem former_reachable_hidden_record :
    formerReachableMetadata.localHigh = 0 ∧ formerReachableMetadata.remoteHigh = 0 ∧
      (formerReachableMetadata.streams 2).noContent = true := by
  have ignored : HandleFrame {} reachableSeed .receive 2 (.headers false) =
      ({ processFields := true }, reachableSeed) := rfl
  simp only [formerReachableMetadata, ignored, Put, Records.get_put, ↓reduceIte]
  exact ⟨rfl, rfl, trivial⟩

theorem reachable_ignored_response_keeps_records :
    (SemanticHeaders {} reachableSeed 2 false (.response 204 none)).2 = reachableSeed := rfl

#print axioms former_hidden_record
#print axioms ignored_response_keeps_records
#print axioms constructor_run
#print axioms former_reachable_hidden_record
#print axioms reachable_ignored_response_keeps_records

end Http2Spec.Interface.IgnoredResponse
