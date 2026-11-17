import DnsEngineSpec

namespace DnsEngine.Interface

/-- Live configuration and every held query's snapshot passed the actual
zone-loading contract. Replacing configuration cannot invalidate a snapshot. -/
def ZoneSnapshotsValid (s : State) : Prop :=
  ZonesValid s.zones ∧ ∀ a ∈ s.asked, ZonesValid a.zones

theorem ZoneSnapshotsValid.subset {s t : State} (hs : ZoneSnapshotsValid s)
    (hz : t.zones = s.zones) (ha : ∀ a ∈ t.asked, a ∈ s.asked) : ZoneSnapshotsValid t :=
  ⟨hz ▸ hs.1, fun a h => hs.2 a (ha a h)⟩

theorem touch_zones (s : State) (r : Route) : (touch s r).zones = s.zones := by
  cases r <;> rfl

theorem ZoneSnapshotsValid.touch {s : State} (hs : ZoneSnapshotsValid s) (r : Route) :
    ZoneSnapshotsValid (touch s r) :=
  hs.subset (touch_zones s r) (by rw [touch_asked]; exact fun _ h => h)

theorem ZoneSnapshotsValid.keep {cfg : Config} {s : State}
    (hs : ZoneSnapshotsValid s) (r : Route) (m : Dns.Message) :
    ZoneSnapshotsValid (keepQuestion cfg s r m) := by
  refine ⟨hs.1, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hs.2 a ha
  · cases List.mem_singleton.mp ha
    exact hs.1

theorem recordRtt_zones (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).zones = s.zones := by
  cases r with
  | tcp => rfl
  | udp => simp only [recordRtt]; split <;> rfl

theorem ZoneSnapshotsValid.record {s : State} (hs : ZoneSnapshotsValid s)
    (p : Pending) (r : Route) : ZoneSnapshotsValid (recordRtt s p r) :=
  hs.subset (recordRtt_zones s p r) (by
    rw [(sameHeld_recordRtt s p r).1]; exact fun _ h => h)

theorem receive_zoneSnapshots {cfg : Config} {r : Route} {m : Dns.Message} {size : Nat}
    {s t : State} (h : Receive cfg r m size s t) (hs : ZoneSnapshotsValid s) :
    ZoneSnapshotsValid t := by
  cases h with
  | question => exact hs.keep _ _
  | finish p => exact (hs.record p r).subset rfl (fun _ h => h)
  | canonical p => exact (hs.record p r).subset rfl (fun _ h => h)
  | truncated p => exact (hs.record p r).subset rfl (fun _ h => h)
  | ednsFallback p => exact (hs.record p r).subset rfl (fun _ h => h)
  | ednsFail p => exact (hs.record p r).subset rfl (fun _ h => h)
  | serverFault p e immediate =>
    simp only [removeServer]
    split <;> exact (hs.record p r).subset rfl (fun _ h => h)
  | _ => exact hs.subset rfl (fun _ h => h)

theorem serviceOne_zones {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) : t.zones = s.zones := by
  cases h with
  | send => simp only [sentState, enqueue, touch_zones]
  | _ => rfl

theorem service_zones {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : t.zones = s.zones := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ h _ ih => exact ih.trans (serviceOne_zones h)

theorem advance_zones (cfg : Config) (s : State) (elapsed : Nat) :
    (advance cfg s elapsed).zones = s.zones := by
  have hf := foldl_inv (fun t : State => t.zones = s.zones)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => h)
  exact hf ({ s with now := s.now + elapsed }.lookups.filter fun p =>
    p.request.deadline ≤ s.now + elapsed || p.remaining == 0)
    { s with now := s.now + elapsed } rfl

theorem answerAll_zones {cfg : Config} {s t : State} (h : AnswerAll cfg s t) :
    t.zones = s.zones := by
  induction h with
  | done => rfl
  | answer _ _ _ _ _ _ _ ih => exact ih.trans (touch_zones _ _)

theorem closeIdle_zones (cfg : Config) (s : State) :
    (closeIdle cfg s).zones = s.zones := by
  exact foldl_inv (fun t : State => t.zones = s.zones)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => h) _ _ rfl

theorem closeIdle_noAsked {cfg : Config} {s : State} (hs : s.asked = []) :
    (closeIdle cfg s).asked = [] := by
  exact foldl_inv (fun t : State => t.asked = []) _
    (fun _ _ h => by change (List.filter _ _) = []; rw [h]; rfl) _ _ hs

/-- Every transition preserves validation of both current configuration
and the snapshots actually used by delayed server answers. -/
theorem transition_zoneSnapshots {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : ZoneSnapshotsValid s) : ZoneSnapshotsValid t := by
  cases h with
  | receive _ r _ _ _ hr => exact receive_zoneSnapshots hr (hs.touch r)
  | malformed r => exact (hs.touch r).subset rfl (fun _ h => h)
  | closed key =>
    exact hs.subset rfl (fun _ h => (List.mem_filter.mp h).1)
  | abortConnection key =>
    split
    · exact hs.subset rfl (fun _ h => (List.mem_filter.mp h).1)
    · exact hs
  | answer a =>
    apply ZoneSnapshotsValid.touch
    exact hs.subset rfl (fun _ h => (List.mem_filter.mp h).1)
  | replaceZones _ hz => exact ⟨hz, hs.2⟩
  | tick mid final elapsed hservice hanswer =>
    refine ⟨?_, ?_⟩
    · rw [closeIdle_zones, answerAll_zones hanswer, service_zones hservice, advance_zones]
      exact hs.1
    · rw [closeIdle_noAsked (answerAll_done hanswer)]
      simp
  | _ => exact hs.subset rfl (fun _ h => h)

/-- Validation is connected to actual admitted zone operations, including
questions held while configuration is replaced, for every obligated engine. -/
theorem Obligations.zoneSnapshotsValid {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : ZoneSnapshotsValid (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    refine ⟨?_, by simp⟩
    exact ⟨by simp, List.Pairwise.nil, by simp⟩
  | step st i hr hi ih => exact transition_zoneSnapshots (h.refines cfg hc st i hr hi) ih

/-- A held question came through normal query admission rather than an
error branch. This connects singleton response contracts to actual work. -/
def AskedStandard (s : State) : Prop :=
  ∀ a ∈ s.asked, a.query.header.qr = false ∧ immediateError a.query = none

theorem AskedStandard.held {s t : State} (h : SameHeld s t) (hs : AskedStandard s) :
    AskedStandard t := by
  intro a ha
  exact hs a (h.1 ▸ ha)

theorem receive_askedStandard {cfg : Config} {r : Route} {m : Dns.Message} {size : Nat}
    {s t : State} (h : Receive cfg r m size s t) (hs : AskedStandard s) : AskedStandard t := by
  cases h with
  | question reply hqr _ he =>
    intro a ha
    simp only [keepQuestion, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hs a ha
    · exact ⟨hqr, he⟩
  | finish p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_finish _ p _))
  | canonical p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | truncated p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | ednsFallback p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | ednsFail p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_finish _ p _))
  | serverFault p e imm =>
    exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_removeServer _ p e imm))
  | _ => exact hs

theorem transition_askedStandard {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : AskedStandard s) : AskedStandard t := by
  cases h with
  | receive _ r _ _ _ hr => exact receive_askedStandard hr (hs.held (sameHeld_touch s r))
  | malformed r => exact hs.held ((sameHeld_touch s r).trans (sameHeld_of rfl rfl rfl))
  | closed => exact fun a ha => hs a (List.mem_filter.mp ha).1
  | abortConnection =>
    split
    · exact fun a ha => hs a (List.mem_filter.mp ha).1
    · exact hs
  | answer =>
    intro a ha
    rw [touch_asked] at ha
    exact hs a (List.mem_filter.mp ha).1
  | tick _ _ _ _ ha =>
    intro a ham
    rw [closeIdle_noAsked (answerAll_done ha)] at ham
    cases ham
  | _ => exact hs

theorem Obligations.askedStandard {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : AskedStandard (impl.view st) := by
  induction hr with
  | start => rw [(h.start cfg hc).2]; exact fun _ ha => by cases ha
  | step st i hr hi ih => exact transition_askedStandard (h.refines cfg hc st i hr hi) ih

theorem immediateError_none_singleton {m : Dns.Message} (h : immediateError m = none) :
    ∃ q, m.question = [q] := by
  unfold immediateError at h
  repeat' split at h
  all_goals first | cases h | skip
  rename_i hlen _
  have heq : m.question.length = 1 := by simpa using hlen
  cases hqs : m.question with
  | nil => simp [hqs] at heq
  | cons q rest =>
    cases rest with
    | nil => exact ⟨q, rfl⟩
    | cons => simp [hqs] at heq

#print axioms Obligations.askedStandard
#print axioms immediateError_none_singleton

#print axioms transition_zoneSnapshots
#print axioms Obligations.zoneSnapshotsValid

end DnsEngine.Interface
