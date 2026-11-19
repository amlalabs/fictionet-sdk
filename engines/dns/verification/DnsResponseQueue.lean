import DnsDname
import DnsMalformedExists
import DnsQuestions

/-!
Every response retained by a reachable engine has permitted wire bytes.
The proof follows the actual response producers, including malformed input,
capacity refusal and expiry. An admitted zone snapshot supplies the normal
answer contract. No final theorem assumes that an encoding already exists.
-/

namespace DnsEngine.Interface

set_option maxRecDepth 4096

/-- A queued response has permitted wire bytes, and its Z field is zero: Z,
AD and CD clear (RFC 1035 4.1.1, RFC 2535 6.1). This endpoint validates
nothing, so RFC 4035 3.1.6 and 3.2.3 allow it no AD. -/
def OutputResponseWritable : Output → Prop
  | .respond route origin m budget held =>
    (∃ out, Writes (.respond route origin m budget held) out) ∧ m.header.z = 0
  | _ => True

private theorem serverOutput_writable {cfg : Config} {r : Route} {q : Dns.Message}
    {p : AnswerPlan} {zs : List Zone} (h : ∃ out, Writes (serverOutput cfg r q p zs) out) :
    OutputResponseWritable (serverOutput cfg r q p zs) := ⟨h, rfl⟩

private theorem malformedOutput_writable' {cfg : Config} {r : Route} {f : DecodeFailure}
    {hd : Dns.Header} (h : ∃ out, Writes (malformedOutput cfg r f hd) out) :
    OutputResponseWritable (malformedOutput cfg r f hd) := ⟨h, rfl⟩

def ResponsesWritable (s : State) : Prop := ∀ o ∈ s.output, OutputResponseWritable o

private def AskedResponseWritable (cfg : Config) (a : Asked) : Prop :=
  (let plan := match a.query.question with
    | [qn] => primaryAuthorityPlan a.zones cfg.workLimit qn
    | _ => ⟨false, 1, [], []⟩
   ∃ out, Writes (serverOutput cfg a.route a.query plan a.zones) out) ∧
  ∃ out, Writes (serverOutput cfg a.route a.query ⟨false, 2, [], []⟩ []) out

private def AskedResponsesWritable (cfg : Config) (s : State) : Prop :=
  ∀ a ∈ s.asked, AskedResponseWritable cfg a

private theorem askedResponses_of_valid {cfg : Config} {s : State}
    (hz : ZoneSnapshotsValid s) (hs : AskedStandard s) (hn : AskedQuestionsValid s) :
    AskedResponsesWritable cfg s := by
  intro a ha
  exact ⟨Dname.primary_answered_output_writes cfg a (hz.2 a ha) (hn a ha) (hs a ha).2,
    servfail_serverOutput_writes cfg a.route a.query (hs a ha).2 (hn a ha)⟩

private theorem askedResponses_subset {cfg : Config} {s t : State}
    (hs : AskedResponsesWritable cfg s) (ht : ∀ a ∈ t.asked, a ∈ s.asked) :
    AskedResponsesWritable cfg t := fun a ha => hs a (ht a ha)

private theorem responses_filter {s : State} (hs : ResponsesWritable s) (f : Output → Bool) :
    ResponsesWritable { s with output := s.output.filter f } := by
  intro o ho
  exact hs o (List.mem_filter.mp ho).1

private theorem responses_enqueue {s : State} (hs : ResponsesWritable s)
    (o : Output) (ho : OutputResponseWritable o) : ResponsesWritable (enqueue s o) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · cases List.mem_singleton.mp hx
    exact ho

private theorem responses_touch {s : State} (hs : ResponsesWritable s) (r : Route) :
    ResponsesWritable (touch s r) := by cases r <;> exact hs

private theorem responses_recordRtt {s : State} (hs : ResponsesWritable s)
    (p : Pending) (r : Route) : ResponsesWritable (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem responses_clear {s : State} (hs : ResponsesWritable s)
    (p : Pending) : ResponsesWritable (clearQueries s p) := responses_filter hs _

private theorem responses_finish {s : State} (hs : ResponsesWritable s)
    (p : Pending) (r : Result) : ResponsesWritable (finish s p r) :=
  responses_enqueue (responses_clear hs p) _ True.intro

private theorem responses_sent {cfg : Config} {s : State} (hs : ResponsesWritable s)
    (p : Pending) (a : Attempt) (e : Dns.Endpoint) (d : Nat) :
    ResponsesWritable (sentState cfg s p a e d) := by
  unfold sentState
  apply responses_enqueue
  · apply responses_touch
    exact hs
  · exact True.intro

private theorem responses_removeServer {s : State} (hs : ResponsesWritable s)
    (p : Pending) (e : Dns.Endpoint) (immediate : Bool) :
    ResponsesWritable (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact responses_finish hs _ _
  · simp only [removeServer, he]
    exact hs

private theorem responses_lose {s : State} (hs : ResponsesWritable s) (key : Nat) :
    ResponsesWritable (loseConnection s key) := responses_filter hs _

private theorem responses_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : ResponsesWritable s) : ResponsesWritable t := by
  cases h <;> try exact hs
  · exact responses_sent hs _ _ _ _
  · exact responses_enqueue hs _ True.intro
  · exact responses_finish hs _ _
  · exact responses_finish hs _ _
  · exact responses_finish hs _ _

private theorem responses_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : ResponsesWritable s) : ResponsesWritable t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (responses_serviceOne h hs)

private theorem responses_expireAsked (cfg : Config) (s : State) (hs : ResponsesWritable s)
    (ha : AskedResponsesWritable cfg s) :
    ResponsesWritable (expireAsked cfg s) ∧ AskedResponsesWritable cfg (expireAsked cfg s) := by
  constructor
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hs o ho
    · obtain ⟨a, ham, he⟩ := List.mem_filterMap.mp ho
      have haw := (ha a (List.mem_filter.mp ham).1).2
      split at he
      · cases he
        exact serverOutput_writable haw
      · cases he
  · exact askedResponses_subset ha (fun _ h => (List.mem_filter.mp h).1)

private theorem responses_advance (cfg : Config) (s : State) (elapsed : Nat)
    (hs : ResponsesWritable s) (ha : AskedResponsesWritable cfg s) :
    ResponsesWritable (advance cfg s elapsed) ∧ AskedResponsesWritable cfg (advance cfg s elapsed) := by
  let timed : State := { s with now := s.now + elapsed }
  let expired := timed.lookups.filter fun p => p.request.deadline ≤ timed.now || p.remaining == 0
  unfold advance
  apply responses_expireAsked
  · have hf := foldl_inv (fun t => ResponsesWritable t ∧ AskedResponsesWritable cfg t)
      (fun acc p => finish acc p (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
      (fun _ _ h => ⟨responses_finish h.1 _ _, h.2⟩) expired timed ⟨hs, ha⟩
    exact hf.1
  · have hf := foldl_inv (fun t : State => AskedResponsesWritable cfg t)
      (fun acc p => finish acc p (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
      (fun _ _ h => h) expired timed ha
    exact hf

private theorem responses_answer {cfg : Config} {s t : State}
    (h : AnswerAll cfg s t) (hs : ResponsesWritable s) (ha : AskedResponsesWritable cfg s) :
    ResponsesWritable t := by
  induction h with
  | done => exact hs
  | answer _ _ a ham _ _ _ ih =>
    apply ih
    · apply responses_touch
      exact responses_enqueue hs _ (serverOutput_writable (ha a ham).1)
    · apply askedResponses_subset ha
      intro x hx
      rw [touch_asked] at hx
      exact (List.mem_filter.mp hx).1

private theorem responses_closeIdle (cfg : Config) (s : State) (hs : ResponsesWritable s) :
    ResponsesWritable (closeIdle cfg s) := by
  exact foldl_inv ResponsesWritable
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => responses_enqueue (responses_lose h _) _ True.intro) _ _ hs

private theorem emptyZones_valid : ZonesValid [] := ⟨by simp, List.Pairwise.nil, rfl⟩

private theorem responses_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t)
    (hm : MessageBelow m size) (hs : ResponsesWritable s) : ResponsesWritable t := by
  cases h <;> try exact hs
  · exact responses_finish (responses_recordRtt hs _ _) _ _
  · exact responses_clear (responses_recordRtt hs _ _) _
  · exact responses_clear (responses_recordRtt hs _ _) _
  · exact responses_removeServer (responses_recordRtt hs _ _) _ _ _
  · exact responses_clear (responses_recordRtt hs _ _) _
  · exact responses_finish (responses_recordRtt hs _ _) _ _
  · rename_i code reply _ _ he _ _
    exact responses_enqueue hs _ (serverOutput_writable <| error_serverOutput_writes emptyZones_valid cfg reply m code
      (messageBelow_questions_valid hm) (messageBelow_optCount hm) he)
  · rename_i reply _ _ he _ _ _
    exact responses_enqueue hs _ (serverOutput_writable <| servfail_serverOutput_writes cfg reply m he
      (messageBelow_questions_valid hm))

theorem transition_responses_writable {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i) (hs : ResponsesWritable s)
    (hz : ZoneSnapshotsValid s) (hst : AskedStandard s) (hn : AskedQuestionsValid s) :
    ResponsesWritable t := by
  have ha : AskedResponsesWritable cfg s := askedResponses_of_valid hz hst hn
  cases h with
  | expiredLookup => exact responses_enqueue hs _ True.intro
  | badLookup => exact responses_enqueue hs _ True.intro
  | receive _ r m size _ hr =>
    have hm : MessageBelow m size := by
      cases r with
      | udp => exact hi.2.2
      | tcp => exact hi.2
    exact responses_receive hr hm (responses_touch hs r)
  | malformed r reply f hd _ _ hf hqr _ =>
    have hb : MalformedBelow f := by
      cases r with
      | udp => exact hi.2.2
      | tcp => exact hi.2
    exact responses_enqueue (responses_touch hs r) _ (malformedOutput_writable' (malformedOutput_writable cfg reply f hd hf hqr hb))
  | closed key => exact responses_lose hs key
  | abortConnection key =>
    split
    · exact responses_enqueue (responses_lose hs key) _ True.intro
    · exact hs
  | answer a ham =>
    apply responses_touch
    exact responses_enqueue hs _ (serverOutput_writable (ha a ham).1)
  | tick mid final elapsed hservice hanswer =>
    obtain ⟨hadvanced, haadvanced⟩ := responses_advance cfg s elapsed hs ha
    have haserviced : AskedResponsesWritable cfg mid := by
      intro a ham
      exact haadvanced a ((sameHeld_service hservice).1 ▸ ham)
    exact responses_closeIdle cfg final
      (responses_answer hanswer (responses_service hservice hadvanced) haserviced)
  | drain out rest he =>
    intro x hx
    exact hs x (by rw [he]; exact List.mem_cons_of_mem _ hx)
  | _ => exact hs

theorem Obligations.responses_writable {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : ResponsesWritable (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro o ho
    cases ho
  | step st i hr hi ih =>
    exact transition_responses_writable (h.refines cfg hc st i hr hi) hi ih
      (h.zoneSnapshotsValid hc hr) (h.askedStandard hc hr) (h.asked_questions_valid hc hr)

theorem Obligations.queued_response_writes {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {route : Route} {origin : Origin}
    {m : Dns.Message} {budget : Nat} {held : List Dns.RR}
    (hm : Output.respond route origin m budget held ∈ (impl.view st).output) :
    (∃ out, Writes (.respond route origin m budget held) out) ∧ m.header.z = 0 :=
  h.responses_writable hc hr _ hm

theorem transition_emitted_response_mem {cfg : Config} {s t : State} {i : Input}
    {route : Route} {origin : Origin} {m : Dns.Message} {budget : Nat} {held : List Dns.RR}
    (h : Transition cfg s i (some (.respond route origin m budget held)) t) :
    Output.respond route origin m budget held ∈ s.output := by
  cases h
  rename_i rest he
  rw [he]
  exact List.mem_cons_self

theorem Obligations.emitted_response_writes {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {i : Input} (hi : InputBelow cfg (impl.view st) i)
    {route : Route} {origin : Origin} {m : Dns.Message} {budget : Nat} {held : List Dns.RR}
    (hout : (impl.step st i).1 = some (.respond route origin m budget held)) :
    (∃ out, Writes (.respond route origin m budget held) out) ∧ m.header.z = 0 := by
  have ht := h.refines cfg hc st i hr hi
  rw [hout] at ht
  exact h.queued_response_writes hc hr (transition_emitted_response_mem ht)

theorem Obligations.emitted_response_written {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {i : Input} (hi : InputBelow cfg (impl.view st) i)
    {route : Route} {origin : Origin} {m : Dns.Message} {budget : Nat} {held : List Dns.RR}
    (hout : (impl.step st i).1 = some (.respond route origin m budget held)) :
    (host.write (.respond route origin m budget held)).isSome :=
  h.writeComplete _ (h.emitted_response_writes hc hr hi hout).1

#print axioms transition_responses_writable
#print axioms Obligations.responses_writable
#print axioms Obligations.queued_response_writes
#print axioms transition_emitted_response_mem
#print axioms Obligations.emitted_response_writes
#print axioms Obligations.emitted_response_written

end DnsEngine.Interface
