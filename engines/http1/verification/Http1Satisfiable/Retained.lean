import Http1Satisfiable.Capacity
import Http1Satisfiable.RunBC

/-! RFC 9112 sections 6.3, 7.1 and 9.5: draining application events does
not release the request content retained by the reference state. Descriptor
admission alone therefore cannot establish finite retained-byte capacity. -/

namespace HttpSpec.Interface

set_option autoImplicit false

private def chunkedRequest : Request :=
  { Http1Spec.exRequest with
    method := bytes "POST"
    headers := [⟨bytes "Host", bytes "a"⟩, ⟨bytes "Transfer-Encoding", bytes "chunked"⟩] }

/-- Counterexample calls from one fixed server construction, with no recovery,
clock ticks or growing application inputs. Only the peer content can grow. -/
inductive ServerCalls {σ ε : Type} (impl : Engine σ ε) : σ → Prop where
  | start : ServerCalls impl (impl.start true none)
  | head {st st' : σ} {o : Observation} : ServerCalls impl st →
      impl.take st (.requestHead chunkedRequest (.chunked [])) = some (st', o) → ServerCalls impl st'
  | content {st st' : σ} {o : Observation} : ServerCalls impl st →
      impl.take st (.content [97]) = some (st', o) → ServerCalls impl st'
  | drain {st st' : σ} {o : Observation} : ServerCalls impl st →
      impl.take st .drainUser = some (st', o) → ServerCalls impl st'

/-- The retained-body counterexample uses the protocol's actual chunked
framing, rather than an invented body kind for its header fields. -/
theorem retained_request_framing :
    Http1Spec.Framing Http1Spec.strictChoices ⟨true, [], 0, chunkedRequest.headers⟩
      (.ok (.chunked [])) := by
  have hc : Http1Spec.TransferCodingParse (bytes "chunked") ⟨bytes "chunked", []⟩ :=
    ⟨[], by simp, Http1Spec.token_of _ (by decide) (by decide), .nil⟩
  have ht : Http1Spec.TransferEncodingValue (bytes "chunked") [⟨bytes "chunked", []⟩] :=
    ⟨[bytes "chunked"],
      ⟨bytes "chunked", [], some (bytes "chunked"), [], rfl,
        .inr ⟨by decide, ⟨_, hc⟩, rfl⟩, .nil, rfl⟩, .cons hc .nil⟩
  have hte : Http1Spec.combinedValue chunkedRequest.headers (bytes "Transfer-Encoding") =
      some (bytes "chunked") := by decide
  simp only [Http1Spec.Framing, Bool.true_eq_false, false_and, ite_false, hte]
  exact .inr ⟨.inl (by decide), .inr ⟨_, ht, rfl⟩⟩

private def bodyWire : Nat → Bytes
  | 0 => []
  | n + 1 => bytes "1\r\na\r\n" ++ bodyWire n

/-- The received content has a concrete wire prefix for every length. -/
theorem retained_body_prefix (n : Nat) :
    Http1Spec.Interface.ChunkContentPrefix Http1Spec.strictChoices (bodyWire n)
      (List.replicate n 97) := by
  have hc : Http1Spec.RecvChunk Http1Spec.strictChoices (bytes "1\r\na\r\n") ⟨[], [97]⟩ := by
    refine ⟨bytes "1", bytes "1", rfl, by decide, ⟨by decide, rfl⟩, ?_, by decide⟩
    exact ⟨bytes "1", [], rfl, Http1Spec.repMin1_oneOf _ _ (by decide) (by decide), rfl,
      ⟨[], rfl, .nil⟩⟩
  induction n with
  | zero => exact .empty _
  | succ n ih => simpa [bodyWire, List.replicate_succ] using
      Http1Spec.Interface.ChunkContentPrefix.chunk hc ih

private def first : State := receiveRequest (initial true) chunkedRequest (.chunked []) true
private def entry : Exchange := exchange (initial true) chunkedRequest (.chunked []) true
private def receiving (n : Nat) : Receiving := ⟨entry, .chunked [], n, false, none, false⟩
private def bodyState (n : Nat) : State :=
  { first with
    pending := [{ entry with request := { chunkedRequest with content := List.replicate n 97 } }]
    read := .body (receiving n)
    user := [] }

private theorem persists_chunked : Persists chunkedRequest.version chunkedRequest.headers true := by
  unfold Persists
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]

private theorem body_data (n : Nat) :
    dataState (bodyState n) (receiving n) [97] =
      { bodyState (n + 1) with user := [.content 0 [97]] } := by
  have hr : List.replicate n (97 : UInt8) ++ [97] = List.replicate (n + 1) 97 := by
    simpa only [List.replicate_one] using (List.replicate_add n 1 (97 : UInt8)).symm
  have h100 : expects100 chunkedRequest = false := by decide
  simp [dataState, bodyState, receiving, entry, update, emit, active, first,
    receiveRequest, exchange, initial, hr, h100]

private theorem fits (cfg : Config) (n : Nat) : QueueFits cfg (bodyState n) := by
  change 1 ≤ cfg.queues.pending ∧ 0 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport
  exact ⟨cfg.queues.pendingRoom, Nat.zero_le _, Nat.zero_le _⟩

private theorem fits_event (cfg : Config) (n : Nat) :
    QueueFits cfg { bodyState n with user := [.content 0 [97]] } := by
  change 1 ≤ cfg.queues.pending ∧ 1 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport
  have hu := cfg.queues.userRoom
  exact ⟨cfg.queues.pendingRoom, by omega, Nat.zero_le _⟩

private theorem calls_reachable
    {σ ε : Type} {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {dcfg : Http1Spec.Interface.DecoderConfig} {dec : Http1Spec.Interface.Decoder}
    {enc : Http1Spec.Interface.Encoder ε} {impl : Engine σ ε}
    (h : Obligations cfg facts sf dcfg dec enc impl) {st : σ} (hc : ServerCalls impl st) :
    Reachable cfg facts (impl.view st) := by
  have advance {st st' : σ} {i : Input} {o : Observation}
      (ih : Reachable cfg facts (impl.view st)) (hh : impl.take st i = some (st', o)) :
      Reachable cfg facts (impl.view st') := by
    have hs := h.step st i
    rw [Engine.take_some.mp hh] at hs
    exact .step ih hs.1
  induction hc with
  | start => rw [(h.start true none).1]; exact .start true none
  | head _ hh ih => exact advance ih hh
  | content _ hh ih => exact advance ih hh
  | drain _ hh ih => exact advance ih hh

private theorem realizes
    {σ ε : Type} {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {dcfg : Http1Spec.Interface.DecoderConfig} {dec : Http1Spec.Interface.Decoder}
    {enc : Http1Spec.Interface.Encoder ε} {impl : Engine σ ε}
    (h : Obligations cfg facts sf dcfg dec enc impl) {st : σ} (hc : ServerCalls impl st)
    {i : Input} {o : Observation} {t : State}
    (advance : ∀ st' o', impl.take st i = some (st', o') → ServerCalls impl st')
    (ht : Transition cfg facts (impl.view st) i o t) (hf : QueueFits cfg t)
    (he : t.transport = (impl.view st).transport)
    (hu : ∀ o' t', Transition cfg facts (impl.view st) i o' t' → t' = t) :
    ∃ st', ServerCalls impl st' ∧ impl.view st' = t := by
  have hn : NewWrites (impl.view st) t [] :=
    ⟨(impl.view st).transport, by simpa using he, List.Sublist.refl _,
      fun _ _ _ hs => hs.length_le⟩
  have hw : ∀ outs, NewWrites (impl.view st) t outs →
      ∃ w, Encodes cfg facts sf enc (impl.view st) (commandWait i) (impl.writing st) outs w := by
    intro outs ho
    rw [newWrites_unique ho hn]
    exact ⟨impl.writing st, .nil _⟩
  have ha := h.accepts st i o t (calls_reachable h hc) ht hf hw
  rw [← Engine.take_isSome] at ha
  obtain ⟨⟨st', o'⟩, hs⟩ := Option.isSome_iff_exists.mp ha
  have had := h.step st i
  rw [Engine.take_some.mp hs] at had
  exact ⟨st', advance st' o' hs, hu o' _ had.1⟩

/-- The bytes retained in pending request contents, excluding application
events that have already been drained. -/
def retainedRequestContent (s : State) : Nat :=
  (s.pending.map (fun e => e.request.content.length)).sum

/-- Every engine satisfying the descriptor-only contract is forced to retain
arbitrarily many content bytes even with one pending request and immediate
application drains. The bound ranges over actual accepted engine calls. -/
theorem retained_request_bytes_no_capacity
    {σ ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    (enc : Http1Spec.Interface.Encoder ε) (impl : Engine σ ε) (bound : Nat) :
    ¬ (Obligations cfg facts sf dcfg dec enc impl ∧
      ∀ st, ServerCalls impl st → retainedRequestContent (impl.view st) ≤ bound) := by
  rintro ⟨h, hb⟩
  have head : ∃ st, ServerCalls impl st ∧ impl.view st = first := by
    have hc := ServerCalls.start (impl := impl)
    have hv := (h.start true none).1
    have ht : Transition cfg facts (initial true) (.requestHead chunkedRequest (.chunked []))
        .silent first := .move _ _ _ rfl
      (.serverHead _ _ _ true rfl rfl rfl rfl rfl persists_chunked
        (by decide) (by decide) rfl)
    have hf : QueueFits cfg first := by
      change 1 ≤ cfg.queues.pending ∧ 1 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport
      have hu := cfg.queues.userRoom
      exact ⟨cfg.queues.pendingRoom, by omega, Nat.zero_le _⟩
    apply realizes h hc (fun _ _ hs => .head hc hs) (hv ▸ ht) hf (by rw [hv]; rfl)
    intro o t ht'
    obtain ⟨_, _, hm⟩ := transition_move (hv ▸ ht') (by decide) (by decide)
    obtain ⟨p, hp, rfl⟩ := move_requestHead hm
    have he := persists_unique hp persists_chunked (.inl (by decide))
    subst p
    rfl
  have zero : ∃ st, ServerCalls impl st ∧ impl.view st = bodyState 0 := by
    obtain ⟨st, hc, hv⟩ := head
    have ht : Transition cfg facts first .drainUser (.user first.user.head?) (bodyState 0) :=
      .drainUser first
    apply realizes h hc (fun _ _ hs => .drain hc hs) (hv ▸ ht) (fits cfg 0) (by rw [hv]; rfl)
    intro o t ht'
    exact (transition_drainUser (hv ▸ ht')).2
  have reaches : ∀ n, ∃ st, ServerCalls impl st ∧ impl.view st = bodyState n := by
    intro n
    induction n with
    | zero => exact zero
    | succ n ih =>
      obtain ⟨st, hc, hv⟩ := ih
      let t := { bodyState (n + 1) with user := [.content 0 [97]] }
      have ht : Transition cfg facts (bodyState n) (.content [97]) .silent t := by
        dsimp only [t]
        rw [← body_data n]
        exact .move _ _ _ rfl (.receiveData _ _ _ rfl ⟨by decide, trivial⟩)
      have he : t.transport = (bodyState n).transport := rfl
      obtain ⟨mid, hm, hmid⟩ := realizes h hc (fun _ _ hs => .content hc hs)
        (hv ▸ ht) (fits_event cfg (n + 1))
        (hv ▸ he) (by
          intro o u hu
          obtain ⟨_, _, hm⟩ := transition_move (hv ▸ hu) (by decide) (by decide)
          rcases move_content hm with ⟨rd, hr, rfl⟩ | ⟨hr, _⟩
          · change ReadState.body (receiving n) = .body rd at hr
            cases hr
            exact body_data n
          · cases hr)
      have hd : Transition cfg facts t .drainUser (.user t.user.head?) (bodyState (n + 1)) :=
        .drainUser t
      change impl.view mid = t at hmid
      apply realizes h hm (i := .drainUser) (o := .user t.user.head?)
        (t := bodyState (n + 1)) (fun _ _ hs => .drain hm hs) (by rw [hmid]; exact hd)
        (fits cfg (n + 1)) (by rw [hmid])
      intro o u hu
      exact (transition_drainUser (hmid ▸ hu)).2
  obtain ⟨st, hc, hv⟩ := reaches (bound + 1)
  have hn := hb st hc
  rw [hv] at hn
  simp only [retainedRequestContent, bodyState, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_replicate, Nat.add_zero] at hn
  omega

/-- A finite set of implementation states cannot cover these accepted runs.
This rules out encoding the unbounded history in a fixed finite state space
instead of storing it as an explicit byte list. -/
theorem no_finite_engine_state_cover
    {σ ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    (enc : Http1Spec.Interface.Encoder ε) (impl : Engine σ ε) (states : List σ) :
    ¬ (Obligations cfg facts sf dcfg dec enc impl ∧
      ∀ st, ServerCalls impl st → st ∈ states) := by
  rintro ⟨h, hcover⟩
  have hle : ∀ xs : List σ, ∀ st ∈ xs, retainedRequestContent (impl.view st) ≤
      (xs.map (fun x => retainedRequestContent (impl.view x))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro st hs
      simp only [List.mem_cons] at hs
      simp only [List.map_cons, List.sum_cons]
      rcases hs with rfl | hs
      · omega
      · have := ih st hs
        omega
  exact retained_request_bytes_no_capacity cfg facts sf dcfg dec enc impl
    (states.map (fun x => retainedRequestContent (impl.view x))).sum
    ⟨h, fun st hc => hle states st (hcover st hc)⟩

#print axioms retained_request_bytes_no_capacity
#print axioms no_finite_engine_state_cover
#print axioms retained_request_framing
#print axioms retained_body_prefix

end HttpSpec.Interface
