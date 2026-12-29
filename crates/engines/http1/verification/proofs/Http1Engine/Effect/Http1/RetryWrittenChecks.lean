import Http1Engine.Effect.Http1.RetryWrittenFraming
import Http1BridgeSendMedia

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref
open http1.encoder http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} {L : Usize} (api : Knowledge K)

structure Queries : Prop where
  list : ∀ k nm, ∃ b, api.list_based k nm = ok b
  sensitive : ∀ k nm v, ∃ b, api.sensitive_field k nm v = ok b
  port : ∀ k proto, ∃ p, api.other_default_port k proto = ok p

theorem repeats (calls : Queries api) (k : K) (h : Headers) {names : Names L}
    (indexed : names.indexed = true) (i : Usize) (valid : Bool) :
    ∃ b, http1.send.repeats_loop api k h.bytes h.rows h.count h.section names i valid = ok b := by
  rw [http1.send.repeats_loop.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨nm, read⟩ := name_returns h i
    obtain ⟨_, query⟩ := calls.list k nm
    have check : ∃ b, http1.send.list_based api k nm = ok b := by
      simp only [http1.send.list_based, lift, send_same_spec, query, bind_ok]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨_, check⟩ := check
    have flag : ∃ b, Names.impl.repeated names h i = ok b := by
      simp only [Names.impl.repeated, indexed, ↓reduceIte, lift, core.slice.Slice.get,
        core.slice.index.Usize.get, bind_ok]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨_, flag⟩ := flag
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have again := repeats calls k h indexed j
    cases h
    simp only [read, flag, check, lift, send_same_spec, bind_ok, inc]
    split <;> rw [bind_ok] <;> exact again _
  · exact ⟨_, rfl⟩
termination_by h.count.val - i.val
decreasing_by scalar_tac

private theorem only_loop (h : Headers) (nm : Slice U8) (i found n : Usize) :
    ∃ result, Headers.only_loop h.bytes h.rows h.count h.section nm i found n = ok result := by
  rw [Headers.only_loop.eq_1]
  split
  · obtain ⟨_, read⟩ := name_returns h i
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have again := only_loop h nm j
    cases h
    simp only [read, send_same_spec, lift, bind_ok, inc]
    split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact again _ _
  · exact ⟨_, rfl⟩
termination_by h.count.val - i.val
decreasing_by scalar_tac

theorem only_value (h : Headers) (nm : Slice U8) : ∃ n, Headers.only h nm = ok n := by
  obtain ⟨⟨_, _⟩, run⟩ := only_loop h nm 0#usize 0#usize 0#usize
  simp only [Headers.only, run, bind_ok, uncurry_apply_pair]
  split <;> exact ⟨_, rfl⟩

theorem allows (m : Slice U8) (h : Headers) :
    ∃ b, http1.send.request_allows_content m h = ok b := by
  simp only [http1.send.request_allows_content, lift, exact_spec, bind_ok]
  split
  · exact ⟨_, rfl⟩
  split
  · refine CodecInputProofs.bind_total _ _ (only_value h _) fun i => ?_
    split
    · refine CodecInputProofs.bind_total _ _ (value_returns h _) fun v => ⟨_, media_type_spec v⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem trace_fields (calls : Queries api) (k : K) (h : Headers) (i : Usize) (safe : Bool) :
    ∃ b, http1.send.trace_fields_loop api k h.bytes h.rows h.count h.section i safe = ok b := by
  rw [http1.send.trace_fields_loop.eq_1]
  split
  · obtain ⟨nm, read⟩ := name_returns h i
    obtain ⟨v, value⟩ := value_returns h i
    obtain ⟨_, query⟩ := calls.sensitive k nm v
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have again := trace_fields calls k h j
    cases h
    simp only [read, value, http1.send.trace_field, query, send_same_spec, lift, bind_ok, inc]
    exact again _
  · exact ⟨_, rfl⟩
termination_by h.count.val - i.val
decreasing_by scalar_tac

theorem request_content (calls : Queries api) (k : K) (ctx : http1.send.ClientSendCtx)
    (line : http1.start.RequestLine) (h : Headers) (kind : http1.head.BodyKind) :
    ∃ b, http1.send.request_content api k ctx line h kind = ok b := by
  obtain ⟨m, method, _⟩ := part_spec h.bytes 0#usize line.method_end
  obtain ⟨_, content⟩ := allows m h
  obtain ⟨_, trace⟩ := trace_fields api calls k h 0#usize true
  cases kind <;> simp only [http1.send.request_content, http1.send.trace_fields, method, content,
    trace, at_least_11_spec, lift, exact_spec, bind_ok] <;>
    repeat' first | exact ⟨_, rfl⟩ | split


open CodecInputProofs (bind_total)

theorem part (bytes : Slice U8) (i j : Usize) : ∃ v, http1.class.part bytes i j = ok v := by
  obtain ⟨_, run, _⟩ := part_spec bytes i j
  exact ⟨_, run⟩

private theorem byte (s : Slice U8) (i : Usize) : ∃ b, http1.class.at s i = ok b := by
  obtain ⟨_, read, _⟩ := at_spec s i
  exact ⟨_, read⟩

private theorem lower (b : U8) : ∃ x, http1.class.lower b = ok x := by
  obtain ⟨_, read, _⟩ := lower_spec b
  exact ⟨_, read⟩

private theorem scheme (s : Slice U8) (i : Usize) : ∃ b, http1.uri.http_scheme s 0#usize i = ok b := by
  simp only [http1.uri.http_scheme, lift, bind_ok]
  repeat' first
    | exact ⟨_, rfl⟩
    | refine bind_total _ _ (byte _ _) (fun _ => ?_)
    | refine bind_total _ _ (lower _) (fun _ => ?_)
    | split

theorem request_host (uri : Slice U8) (u : http1.uri.Absolute) (h : Headers) :
    ∃ b, http1.send.request_host uri u h = ok b := by
  simp only [http1.send.request_host, Headers.lines, Headers.first, Head.lines_of_spec,
    Head.first_of_spec, lift, bind_ok, exact_spec]
  split
  · exact ⟨_, rfl⟩
  refine bind_total _ _ (value_returns h _) fun _ => ?_
  split
  · exact bind_total _ _ (part _ _ _) fun _ => ⟨_, rfl⟩
  · rw [bind_ok]
    exact ⟨_, rfl⟩

theorem target (calls : Queries api) (k : K) (ctx : http1.send.ClientSendCtx)
    (u : http1.uri.Absolute) (line : http1.start.RequestLine) (bytes : Slice U8) :
    ∃ b, http1.send.request_target api k ctx u line bytes = ok b := by
  obtain ⟨_, proto⟩ := scheme ctx.target_uri u.scheme_end
  simp only [http1.send.request_target, proto, lift, exact_spec, send_same_spec,
    core.slice.Slice.is_empty, bind_ok]
  repeat' first
    | exact ⟨_, rfl⟩
    | rw [bind_ok]
    | refine bind_total _ _ (part _ _ _) (fun _ => ?_)
    | refine bind_total _ _ (byte _ _) (fun _ => ?_)
    | refine bind_total _ _ (calls.port _ _) (fun _ => ?_)
    | split

end Http1EnginePorts.Sender
