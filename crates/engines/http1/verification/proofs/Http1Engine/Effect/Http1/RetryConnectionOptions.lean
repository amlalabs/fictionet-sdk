import Http1Engine.Effect.Http1.RetryWrittenChecks

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Spec http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} (api : Knowledge K)

/-- The two knowledge queries made while checking Connection options. -/
structure ConnectionQueries : Prop where
  specific : ∀ k nm, ∃ b, api.connection_specific k nm = ok b
  endToEnd : ∀ k nm, ∃ b, api.end_to_end k nm = ok b

private theorem classify (calls : ConnectionQueries api) (k : K) (nm : Slice U8) :
    ∃ b, http1.send.end_to_end api k nm = ok b := by
  obtain ⟨_, run⟩ := calls.endToEnd k nm
  simp only [http1.send.end_to_end, lift, send_same_spec, run, bind_ok]
  exact ⟨_, rfl⟩

private abbrev options := EndToEnd.Insts.Fictionet_proto_http1Http1FieldMember api

/-- A comma moves to the next byte or the next linked row. Otherwise
a successful member consumes a nonempty token. -/
private theorem scan (calls : ConnectionQueries api) {h : Headers}
    {c : http1.field.Cursor} {s : Bytes} (reads : Field.Reads h.bytes h.rows c s)
    (m : EndToEnd K) (first open_ bound : Bool) :
    ∃ result, http1.field.list_loop (options api) h.bytes h.rows m false c true first open_
      bound true = ok result := by
  refine (Field.ows_spec reads).elim fun start spec => ?_
  obtain ⟨space, _, _, rest⟩ := spec
  have le := Field.dropWhile_length_le isWsp s
  rw [Field.list_loop_eq _ _ _ _ _ _ _ _ _ _ _ _ space, Field.peek_spec rest, bind_ok]
  split
  · exact ⟨_, Field.list_loop_stop ..⟩
  rename_i more
  split
  · obtain ⟨_, bump, tail⟩ := Field.bump_spec rest
    have pos : 0 < (s.dropWhile isWsp).length := by
      apply List.length_pos_iff.mpr
      intro empty
      rw [empty, List.head?_nil, Field.code, Field.end_eq] at more
      contradiction
    rw [bump, bind_ok]
    exact scan calls (h := h) tail m first true false
  split
  · refine (Field.token_spec rest).elim fun i tokenSpec => ?_
    obtain ⟨token, size, _, after⟩ := tokenSpec
    obtain ⟨nm, view⟩ := part h.bytes start.at i
    obtain ⟨b, query⟩ := classify api calls m.k nm
    simp only [EndToEnd.Insts.Fictionet_proto_http1Http1FieldMember.member,
      token, view, query, bind_ok, uncurry_apply_pair]
    have next (found : Bool) :
        ∃ result, http1.field.list_loop (options api) h.bytes h.rows { m with found := found }
          false { start with «at» := i } (i != start.at) false false true (i != start.at) =
            ok result := by
      cases valid : i != start.at with
      | false => exact ⟨_, Field.list_loop_stop ..⟩
      | true =>
        have ne : i.val ≠ start.at.val := by simpa [Field.bne_usize] using valid
        have len := congrArg List.length
          (List.takeWhile_append_dropWhile (p := isTchar) (l := s.dropWhile isWsp))
        exact scan calls (h := h) after { m with found := found } false false true
    split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact next _
  · exact ⟨_, Field.list_loop_stop ..⟩
termination_by s.length
decreasing_by
  · rw [List.length_tail]; omega
  · rw [List.length_append] at len; omega

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

theorem header_options (chain : Chained h src fs) : HeaderOptions h := by
  obtain ⟨i, read, spec⟩ := joined chain _ _ _ CONNECTION_val (by decide) (by decide)
    knownRef_connection
  exact fun nm => ⟨_, SendOption.option_spec h nm i read _ spec⟩

private theorem end_to_end (calls : ConnectionQueries api) (k : K) (chain : Chained h src fs) :
    ∃ b, Headers.option_end_to_end api h k = ok b := by
  obtain ⟨i, read, spec⟩ := joined chain _ _ _ CONNECTION_val (by decide) (by decide)
    knownRef_connection
  rw [Headers.option_end_to_end, read, bind_ok]
  split
  · exact ⟨_, rfl⟩
  rename_i present
  cases got : combinedValue fs (str "Connection") with
  | none =>
    rw [got, Field.JoinedOpt] at spec
    exact False.elim (present (Field.usize_eq_zero spec))
  | some v =>
    rw [got, Field.JoinedOpt] at spec
    obtain ⟨_, start, reads⟩ := Field.new_spec _ _ i v spec
    rw [http1.field.list, start, bind_ok]
    refine CodecInputProofs.bind_total _ _ (scan api calls (h := h) reads _ _ _ _) ?_
    rintro ⟨_, _⟩
    exact ⟨_, rfl⟩

theorem connection_options (calls : ConnectionQueries api) (k : K) (chain : Chained h src fs) :
    ∃ b, http1.send.connection_options api k h = ok b := by
  obtain ⟨_, fields⟩ := connections_return api k (calls.specific k) h h (header_options chain)
    0#usize true
  obtain ⟨_, check⟩ := end_to_end api calls k chain
  simp only [http1.send.connection_options, http1.send.connection_fields, fields, check, bind_ok]
  exact ⟨_, rfl⟩

end Http1EnginePorts.Sender
