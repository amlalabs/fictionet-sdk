import Http1ProtoSpec

/-! RFC 9112 6.3, 7.1 and 8: content provenance holds before completion and
on malformed or truncated input. These examples check the same relation used
by the partial and failing request and response report alternatives. -/

namespace Http1Spec.Interface

open scoped List

theorem ChunkContentPrefix.sublist {ch : Choices} {input content : Bytes}
    (h : ChunkContentPrefix ch input content) : content <+ input := by
  induction h with
  | empty => exact List.nil_sublist _
  | data _ _ _ _ hp =>
    exact (hp.sublist.trans (List.take_sublist _ _)).trans
      (List.sublist_append_right _ _)
  | chunk hc _ ih =>
    obtain ⟨raw, line, rfl, _, _, _, _⟩ := hc
    exact ((List.sublist_append_right _ _).trans
      (List.sublist_append_left _ _)).append ih

theorem BodyContentPrefix.sublist {ch : Choices} {kind : BodyKind} {input content : Bytes}
    (h : BodyContentPrefix ch kind input content) : content <+ input := by
  cases kind with
  | none | tunnel | switched =>
    change content = [] at h
    subst content
    exact List.nil_sublist _
  | length n => exact (List.IsPrefix.sublist h).trans (List.take_sublist _ _)
  | chunked _ => exact ChunkContentPrefix.sublist h
  | untilClose _ | untilCloseOpaque => exact List.IsPrefix.sublist h

theorem HeadSplit.rest_sublist {ch : Choices} {server : Bool} {input start rest : Bytes}
    {lines : List Bytes} (h : HeadSplit ch server input start lines rest) : rest <+ input := by
  obtain ⟨⟨_, _, _, _, _, rfl, _⟩, _⟩ := h
  exact List.sublist_append_right _ _

theorem RequestContentPrefix.sublist {cfg : DecoderConfig} {input content : Bytes}
    {kind : BodyKind} (h : RequestContentPrefix cfg input kind content) : content <+ input := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, hh, _⟩, _, hp⟩ := h
  exact hp.sublist.trans (HeadSplit.rest_sublist hh)

theorem ChunkContentPrefix.chunks {ch : Choices} {parts : List Bytes}
    {chunks : List Chunk} (h : Each2 (RecvChunk ch) parts chunks) (rest : Bytes) :
    ChunkContentPrefix ch (concat parts ++ rest) (concat (chunks.map (·.data))) := by
  induction h with
  | nil => exact .empty _
  | cons hc _ ih => simpa [concat, List.append_assoc] using ChunkContentPrefix.chunk hc ih

/-- Every complete body retains its existing content meaning. Provenance does
not exclude any legal whole-body run, including completion before an error
indicated by the underlying connection (RFC 9112 8, 9.8). -/
theorem ReadBody.content_prefix {ch : Choices} {allowFold : Bool} {conn : ConnEnd}
    {kind : BodyKind} {input content : Bytes} {trailers : List Field}
    {after : Option Bytes} {tlen : Nat}
    (h : ReadBody ch allowFold conn kind input content trailers after tlen) :
    BodyContentPrefix ch kind input content := by
  cases h with
  | none | tunnel | switched => rfl
  | length hn =>
    dsimp [BodyContentPrefix]
    rw [← hn, List.take_left]
    exact List.prefix_rfl
  | chunked hc =>
    obtain ⟨parts, raw, line, sect, lines, ending, rfl, hp, _⟩ := hc
    simpa [BodyContentPrefix, ChunkedBody.content, List.append_assoc] using ChunkContentPrefix.chunks hp
      (raw ++ CRLF ++ sect ++ ending ++ _)
  | untilClose _ | untilCloseOpaque _ => exact List.prefix_rfl

theorem partial_fixed_content :
    BodyContentPrefix strictChoices (.length 5) (str "abc") (str "ab") := by
  exact ⟨str "c", rfl⟩

theorem truncated_fixed_content :
    BodyContentPrefix strictChoices (.length 5) (str "abc") (str "abc") := by
  exact List.prefix_rfl

theorem fixed_content_stops_at_length :
    BodyContentPrefix strictChoices (.length 3) (str "abcNEXT") (str "abc") := by
  exact List.prefix_rfl

theorem fixed_content_cannot_cross_boundary :
    ¬ BodyContentPrefix strictChoices (.length 3) (str "abcNEXT") (str "abcN") := by
  intro h
  exact (by decide : ¬ str "abcN" <+: (str "abcNEXT").take 3) h

theorem fixed_content_cannot_be_fabricated :
    ¬ BodyContentPrefix strictChoices (.length 5) (str "abc") (str "xyz") := by
  intro h
  exact (by decide : chr 'x' ∉ str "abc")
    (h.sublist.subset (by decide : chr 'x' ∈ str "xyz"))

theorem close_content_before_terminal :
    BodyContentPrefix strictChoices (.untilClose []) (str "abc") (str "abc") :=
  List.prefix_rfl

theorem close_content_cannot_be_fabricated :
    ¬ BodyContentPrefix strictChoices (.untilClose []) (str "abc") (str "xyz") := by
  intro h
  exact (by decide : chr 'x' ∉ str "abc")
    (h.sublist.subset (by decide : chr 'x' ∈ str "xyz"))

theorem head_only_has_no_content (input : Bytes) :
    BodyContentPrefix strictChoices .tunnel input [] ∧
    ¬ BodyContentPrefix strictChoices .tunnel input (str "x") := by
  exact ⟨rfl, by change str "x" ≠ []; decide⟩

private theorem size_three : ChunkSizeLine BWS (str "3") 3 [] :=
  ⟨str "3", [], rfl, repMin1_oneOf _ _ (by decide) (by decide), rfl,
    ⟨[], rfl, Each2.nil⟩⟩

private theorem chunk_abc : RecvChunk strictChoices (str "3\r\nabc\r\n") ⟨[], str "abc"⟩ :=
  ⟨str "3", str "3", rfl, by decide, ⟨by decide, rfl⟩, size_three, by decide⟩

theorem partial_chunk_content :
    BodyContentPrefix strictChoices (.chunked []) (str "3\r\nab") (str "ab") := by
  exact ChunkContentPrefix.data (raw := str "3") (line := str "3") (tail := str "ab")
    (by decide) ⟨by decide, rfl⟩ size_three (by decide) List.prefix_rfl

theorem chunk_delimiter_failure_content :
    BodyContentPrefix strictChoices (.chunked []) (str "3\r\nabcX") (str "abc") := by
  exact ChunkContentPrefix.data (raw := str "3") (line := str "3") (tail := str "abcX")
    (by decide) ⟨by decide, rfl⟩ size_three (by decide) List.prefix_rfl

theorem chunk_size_failure_after_content :
    BodyContentPrefix strictChoices (.chunked []) (str "3\r\nabc\r\nZ\r\n") (str "abc") := by
  exact .chunk chunk_abc (.empty _)

theorem chunk_trailer_failure_after_content :
    BodyContentPrefix strictChoices (.chunked []) (str "3\r\nabc\r\n0\r\nBad\r\n\r\n")
      (str "abc") := by
  exact .chunk chunk_abc (.empty _)

theorem chunk_content_cannot_be_fabricated :
    ¬ BodyContentPrefix strictChoices (.chunked []) (str "3\r\nab") (str "xyz") := by
  intro h
  exact (by decide : chr 'x' ∉ str "3\r\nab")
    (h.sublist.subset (by decide : chr 'x' ∈ str "xyz"))

theorem empty_chunk_prefix_has_no_content :
    BodyContentPrefix strictChoices (.chunked []) [] [] ∧
    ¬ BodyContentPrefix strictChoices (.chunked []) [] (str "x") := by
  refine ⟨.empty _, fun h => ?_⟩
  have hm := h.sublist.subset (by decide : chr 'x' ∈ str "x")
  exact List.not_mem_nil hm

#print axioms ChunkContentPrefix.sublist
#print axioms BodyContentPrefix.sublist
#print axioms ReadBody.content_prefix
#print axioms partial_fixed_content
#print axioms fixed_content_cannot_be_fabricated
#print axioms partial_chunk_content
#print axioms chunk_delimiter_failure_content
#print axioms chunk_size_failure_after_content
#print axioms chunk_trailer_failure_after_content
#print axioms chunk_content_cannot_be_fabricated

end Http1Spec.Interface
