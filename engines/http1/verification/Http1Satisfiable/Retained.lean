import Http1Satisfiable.Capacity
import Http1Satisfiable.RunBC

/-! RFC 9112 sections 6.3, 7.1 and 9.5: content is streamed to the application,
not copied permanently into pending exchanges. Preserve the former retaining
states and prove the repaired contract rejects their content transition. -/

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
    pending := [entry]
    read := .body (receiving n)
    user := [] }

private theorem persists_chunked : Persists chunkedRequest.version chunkedRequest.headers true := by
  unfold Persists
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]

private theorem body_data (n : Nat) :
    dataState (bodyState n) (receiving n) [97] =
      { bodyState (n + 1) with user := [.content 0 [97]] } := by
  have h100 : expects100 chunkedRequest = false := by decide
  simp [dataState, bodyState, receiving, entry, update, emit, active, first,
    receiveRequest, exchange, initial, h100]

private theorem fits (cfg : Config) (n : Nat) : QueueFits cfg (bodyState n) := by
  change 1 ≤ cfg.queues.pending ∧ 0 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport ∧
    0 ≤ cfg.queues.userOctets ∧ 0 ≤ cfg.queues.transportOctets
  exact ⟨cfg.queues.pendingRoom, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem fits_event (cfg : Config) (n : Nat) :
    QueueFits cfg { bodyState n with user := [.content 0 [97]] } := by
  change 1 ≤ cfg.queues.pending ∧ 1 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport ∧
    1 ≤ cfg.queues.userOctets ∧ 0 ≤ cfg.queues.transportOctets
  have hu := cfg.queues.userRoom
  exact ⟨cfg.queues.pendingRoom, by omega, Nat.zero_le _, cfg.queues.userOctetsRoom, Nat.zero_le _⟩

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

/-- Every conforming engine accepts arbitrarily long chunked prefixes while
application drains release their content. This is over actual accepted calls,
with fixed configuration and no growing application input or recovery. -/
theorem streaming_request_releases_content
    {σ ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    (enc : Http1Spec.Interface.Encoder ε) (impl : Engine σ ε)
    (h : Obligations cfg facts sf dcfg dec enc impl) (n : Nat) :
    ∃ st, ServerCalls impl st ∧ retainedRequestContent (impl.view st) = 0 ∧
      (impl.view st).user = [] ∧ (impl.view st).pending.length = 1 ∧
      ∃ rd, (impl.view st).read = .body rd ∧ rd.count = n := by
  have head : ∃ st, ServerCalls impl st ∧ impl.view st = first := by
    have hc := ServerCalls.start (impl := impl)
    have hv := (h.start true none).1
    have ht : Transition cfg facts (initial true) (.requestHead chunkedRequest (.chunked []))
        .silent first := .move _ _ _ rfl
      (.serverHead _ _ _ true rfl rfl rfl rfl rfl persists_chunked
        (by decide) (by decide) rfl)
    have hf : QueueFits cfg first := by
      change 1 ≤ cfg.queues.pending ∧ 1 ≤ cfg.queues.user ∧ 0 ≤ cfg.queues.transport ∧
        0 ≤ cfg.queues.userOctets ∧ 0 ≤ cfg.queues.transportOctets
      have hu := cfg.queues.userRoom
      exact ⟨cfg.queues.pendingRoom, by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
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
  obtain ⟨st, hc, hv⟩ := reaches n
  refine ⟨st, hc, ?_, ?_, ?_, receiving n, ?_, rfl⟩ <;> rw [hv] <;> rfl

private def retainingState (n : Nat) : State :=
  { bodyState n with pending :=
    [{ entry with request := { chunkedRequest with content := List.replicate n 97 } }] }

/-- The former body transition, kept only to state its capacity conflict. -/
private def retainingDataState (s : State) (rd : Receiving) (data : Bytes) : State :=
  emit (active { (update s rd.exchange.number (fun e =>
    { e with continueDue := false, request := { e.request with content := e.request.content ++ data } }))
    with read := .body { rd with count := rd.count + data.length } })
    [] (if rd.discardContent then [] else [.content rd.exchange.number data])

/-- The consequences of the old contract used by the universal obstruction:
the first legal head is taken, allowed content with descriptor room is taken
and appended to history, and draining removes only the application event.
These demands concern actual engine calls, not a chosen reference run. -/
structure PermanentRetention {σ ε : Type} (cfg : Config) (impl : Engine σ ε) : Prop where
  start : impl.view (impl.start true none) = initial true
  head : ∀ st, ServerCalls impl st → impl.view st = initial true →
    ∃ st', impl.take st (.requestHead chunkedRequest (.chunked [])) = some (st', .silent) ∧
      impl.view st' = first
  content : ∀ st rd data, ServerCalls impl st → (impl.view st).read = .body rd →
    CanTakeData rd.kind rd.count data.length →
    QueueFits cfg (retainingDataState (impl.view st) rd data) →
    ∃ st', impl.take st (.content data) = some (st', .silent) ∧
      impl.view st' = retainingDataState (impl.view st) rd data
  drain : ∀ st, ServerCalls impl st →
    ∃ st', impl.take st .drainUser = some (st', .user (impl.view st).user.head?) ∧
      impl.view st' = { impl.view st with user := (impl.view st).user.drop 1 }

/-- For every engine, the old retention and drain requirements conflict with
every fixed pending-content bound, even when the application drains at once.
The fixed spec rejects the retaining transition below. -/
theorem retained_request_bytes_no_capacity {σ ε : Type} (cfg : Config)
    (impl : Engine σ ε) (bound : Nat) :
    ¬ (PermanentRetention cfg impl ∧
      ∀ st, ServerCalls impl st → retainedRequestContent (impl.view st) ≤ bound) := by
  rintro ⟨h, hb⟩
  have zero : ∃ st, ServerCalls impl st ∧ impl.view st = retainingState 0 := by
    obtain ⟨head, hh, hv⟩ := h.head _ .start h.start
    have hc : ServerCalls impl head := .head .start hh
    obtain ⟨st, hd, hs⟩ := h.drain head hc
    refine ⟨st, .drain hc hd, ?_⟩
    rw [hv] at hs
    exact hs
  have advance (n : Nat) :
      retainingDataState (retainingState n) (receiving n) [97] =
        { retainingState (n + 1) with user := [.content 0 [97]] } := by
    have hr : List.replicate n (97 : UInt8) ++ [97] = List.replicate (n + 1) 97 := by
      simpa only [List.replicate_one] using (List.replicate_add n 1 (97 : UInt8)).symm
    have h100 : expects100 chunkedRequest = false := by decide
    simp [retainingDataState, retainingState, bodyState, receiving, entry, update,
      emit, active, first, receiveRequest, exchange, initial, hr, h100]
  have reaches : ∀ n, ∃ st, ServerCalls impl st ∧ impl.view st = retainingState n := by
    intro n
    induction n with
    | zero => exact zero
    | succ n ih =>
      obtain ⟨st, hc, hv⟩ := ih
      have hf : QueueFits cfg (retainingDataState (impl.view st) (receiving n) [97]) := by
        rw [hv, advance]
        exact fits_event cfg (n + 1)
      obtain ⟨mid, hm, hmid⟩ := h.content st (receiving n) [97] hc (by rw [hv]; rfl)
        ⟨by decide, trivial⟩ hf
      have hmc : ServerCalls impl mid := .content hc hm
      rw [hv, advance] at hmid
      obtain ⟨out, ho, hout⟩ := h.drain mid hmc
      refine ⟨out, .drain hmc ho, ?_⟩
      rw [hmid] at hout
      exact hout
  obtain ⟨st, hc, hv⟩ := reaches (bound + 1)
  have hn := hb st hc
  rw [hv] at hn
  simp [retainedRequestContent, retainingState, bodyState] at hn

/-- The former retention contract cannot be represented by any fixed finite
set of implementation states, including encodings that compress the history. -/
theorem no_finite_engine_state_cover {σ ε : Type} (cfg : Config)
    (impl : Engine σ ε) (states : List σ) :
    ¬ (PermanentRetention cfg impl ∧ ∀ st, ServerCalls impl st → st ∈ states) := by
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
  exact retained_request_bytes_no_capacity cfg impl
    (states.map (fun x => retainedRequestContent (impl.view x))).sum
    ⟨h, fun st hc => hle states st (hcover st hc)⟩

/-- The former retaining states exceed every content bound despite immediate
application drains and bounded descriptors. They remain a counterexample to
using descriptor bounds alone as a retained-memory theorem. -/
theorem retaining_states_exceed_capacity (cfg : Config) (bound : Nat) :
    ∃ s : State, QueueFits cfg s ∧ s.user = [] ∧ s.pending.length = 1 ∧
      bound < retainedRequestContent s := by
  refine ⟨retainingState (bound + 1), ?_, rfl, rfl, ?_⟩
  · exact fits cfg (bound + 1)
  · simp [retainedRequestContent, retainingState, bodyState]

/-- The fixed spec rejects exactly the old append-on-receive transition, for
every prefix length. No status code or content-size restriction is added. -/
theorem legacy_retention_rejected (cfg : Config) (facts : ApplicationFacts) (n : Nat) :
    ¬ Transition cfg facts (retainingState n) (.content [97]) .silent
      { retainingState (n + 1) with user := [.content 0 [97]] } := by
  intro ht
  obtain ⟨_, _, hm⟩ := transition_move ht (by decide) (by decide)
  rcases move_content hm with ⟨rd, hr, he⟩ | ⟨hr, _⟩
  · change ReadState.body (receiving n) = .body rd at hr
    cases hr
    have hp := congrArg retainedRequestContent he
    simp [retainedRequestContent, retainingState, bodyState, dataState, emit, active,
      update, receiving, entry, exchange, initial, chunkedRequest] at hp
  · cases hr

/-- Every implementation meeting the fixed obligations rejects the old
retaining result, rather than silently hiding the bytes in its own state. -/
theorem engine_rejects_legacy_retention
    {σ ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    (enc : Http1Spec.Interface.Encoder ε) (impl : Engine σ ε)
    (h : Obligations cfg facts sf dcfg dec enc impl) (st st' : σ) (n : Nat)
    (hs : impl.view st = retainingState n)
    (ht : impl.view st' = { retainingState (n + 1) with user := [.content 0 [97]] }) :
    impl.take st (.content [97]) ≠ some (st', .silent) := by
  intro ha
  have step := h.step st (.content [97])
  rw [Engine.take_some.mp ha] at step
  exact legacy_retention_rejected cfg facts n (hs ▸ ht ▸ step.1)

#print axioms retained_request_bytes_no_capacity
#print axioms no_finite_engine_state_cover
#print axioms retaining_states_exceed_capacity
#print axioms legacy_retention_rejected
#print axioms engine_rejects_legacy_retention
#print axioms streaming_request_releases_content
#print axioms retained_request_framing
#print axioms retained_body_prefix

end HttpSpec.Interface
