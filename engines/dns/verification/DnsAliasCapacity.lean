import DnsDelivery

/-!
Retained CNAME data has a finite bound even when a hostile response carries
many CNAME records at one owner. A chase spends fuel per followed name,
while canonicalState charges the retained records. One received message
can therefore exhaust the remaining budget, but cannot enable another
canonical expansion after it has reached zero.
-/

namespace DnsEngine.Interface

set_option maxRecDepth 4096

private theorem cnameTarget_type {rs : List Dns.RR} {n : Dns.Name} (h : cnameTarget rs = some n) :
    ∃ r ∈ rs, r.type.val = 5 := by
  unfold cnameTarget at h
  obtain ⟨pre, r, post, hr, hf, _⟩ := List.findSome?_eq_some_iff.mp h
  have hm : r ∈ rs := by rw [hr]; simp
  cases hrd : r.rdata <;> simp [hrd] at hf
  exact ⟨r, hm, hf.1⟩

def ChaseSize (rs : List Dns.RR) (fuel : Nat) (n : Dns.Name)
    (seen : List Dns.Name) (aliases : List Dns.RR) : ChaseResult → Prop
  | .found data out => aliases.length ≤ out.length ∧ out.length ≤ aliases.length + fuel * rs.length ∧
      data.length ≤ rs.length
  | .missing next visited out =>
      aliases.length ≤ out.length ∧ out.length ≤ aliases.length + fuel * rs.length ∧
      seen.length ≤ visited.length ∧ visited.length ≤ seen.length + fuel ∧
      visited.length + aliases.length ≤ seen.length + out.length ∧
      (next = n ∨ aliases.length < out.length)
  | .loop | .exhausted => True

theorem chase_size (rs : List Dns.RR) (qt : Nat) (cls : Fin (2^16)) (fuel : Nat) :
    ∀ n seen aliases, ChaseSize rs fuel n seen aliases (chase rs qt cls fuel n seen aliases) := by
  induction fuel with
  | zero => intro n seen aliases; exact True.intro
  | succ fuel ih =>
    intro n seen aliases
    let node := rs.filter fun r => sameName r.name n && (cls.val == 255 || r.rclass == cls)
    let more := node.filter fun r => r.type.val == 5
    have hlen : more.length ≤ rs.length :=
      Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
    dsimp only [chase]
    split
    · exact ⟨Nat.le_refl _, by omega,
        Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)⟩
    · split
      · exact ⟨Nat.le_refl _, by omega, Nat.le_refl _, by omega, Nat.le_refl _, Or.inl rfl⟩
      · rename_i target ht
        have hex := cnameTarget_type ht
        have hmore : 0 < more.length := by
          obtain ⟨r, hr, htype⟩ := hex
          have hin : r ∈ more := List.mem_filter.mpr ⟨hr, by simp [htype]⟩
          exact List.length_pos_of_mem hin
        split
        · exact True.intro
        · have hi := ih target (n :: seen) (aliases ++ more)
          cases hc : chase rs qt cls fuel target (n :: seen) (aliases ++ more) with
          | found data out =>
            change ChaseSize rs (fuel + 1) n seen aliases (.found data out)
            rw [hc] at hi
            dsimp only [ChaseSize] at hi ⊢
            simp only [List.length_append] at hi
            rw [Nat.succ_mul]
            exact ⟨by omega, by omega, hi.2.2⟩
          | missing next visited out =>
            change ChaseSize rs (fuel + 1) n seen aliases (.missing next visited out)
            rw [hc] at hi
            dsimp only [ChaseSize] at hi ⊢
            simp only [List.length_append, List.length_cons] at hi
            rw [Nat.succ_mul]
            exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inr (by omega)⟩
          | loop => exact True.intro
          | exhausted => exact True.intro

private theorem distinct_length (rs : List Dns.RR) : (distinct rs).length ≤ rs.length := by
  have hfold : ∀ (rs out : List Dns.RR),
      (rs.foldl (fun out r => if out.any (sameRecord r) then out else out ++ [r]) out).length
        ≤ out.length + rs.length := by
    intro rs
    induction rs with
    | nil => intro out; simp
    | cons r rs ih =>
      intro out
      rw [List.foldl_cons]
      split
      · have h := ih out
        simp only [List.length_cons]
        omega
      · have h := ih (out ++ [r])
        simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega
  simpa only [List.length_nil, Nat.zero_add, distinct] using hfold rs []

private theorem normalize_length (cap : Nat) (rs : List Dns.RR) : (normalize cap rs).length ≤ rs.length := by
  simp only [normalize, List.length_map]
  exact distinct_length rs

def receivedRecordLimit : Nat := 3 * 65535

def AliasBound (cfg : Config) (p : Pending) : Prop :=
  p.aliases.length ≤ cfg.workLimit * (receivedRecordLimit + 1) ∧
  p.seen.length ≤ p.aliases.length ∧
  (0 < p.remaining → p.aliases.length + p.remaining ≤ cfg.workLimit)

def AliasesBounded (cfg : Config) (s : State) : Prop := ∀ p ∈ s.lookups, AliasBound cfg p

theorem classify_canonical_size {cfg : Config} {now : Nat} {p : Pending} {m : Dns.Message}
    {n : Dns.Name} {seen : List Dns.Name} {rs : List Dns.RR}
    (h : classify cfg now p m = .canonical n seen rs) :
    0 < p.remaining ∧ p.aliases.length < rs.length ∧
    rs.length ≤ p.aliases.length + p.remaining * m.records.length ∧
    seen.length + p.aliases.length ≤ p.seen.length + rs.length := by
  let source := (normalize cfg.ttlCap m.records).filter fun r => m.answer.any (sameRecord r)
  have hsource : source.length ≤ m.records.length :=
    Nat.le_trans (List.length_filter_le _ _) (normalize_length _ _)
  have hc := chase_size source p.current.qtype.val p.current.qclass p.remaining
    p.current.qname p.seen (ageRecords (now - p.aliasesAt) p.aliases)
  unfold classify at h
  split at h
  · split at h <;> cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  cases hcase : chase source p.current.qtype.val p.current.qclass p.remaining p.current.qname p.seen
      (ageRecords (now - p.aliasesAt) p.aliases) with
  | loop =>
    dsimp only [source] at hcase
    rw [hcase] at h
    cases h
  | exhausted =>
    dsimp only [source] at hcase
    rw [hcase] at h
    cases h
  | found data out =>
    dsimp only [source] at hcase
    rw [hcase] at h
    change (if m.rcode = 3 then ReplyAction.finish _ else ReplyAction.finish _) = _ at h
    split at h <;> cases h
  | missing next visited out =>
    dsimp only [source] at hcase
    rw [hcase] at h
    dsimp only at h
    change (if m.rcode = 3 then ReplyAction.finish _ else
      if referral m then ReplyAction.serverFault else
      if !sameName next p.current.qname then ReplyAction.canonical next visited out
      else ReplyAction.finish _) = _ at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i hname
      cases h
      have hp : 0 < p.remaining := by
        by_cases hp : 0 < p.remaining
        · exact hp
        · have hz : p.remaining = 0 := by omega
          simp [hz, chase] at hcase
      rw [hcase] at hc
      dsimp only [ChaseSize] at hc
      simp only [ageRecords, List.length_map] at hc
      have hmul := Nat.mul_le_mul_left p.remaining hsource
      refine ⟨hp, ?_, by omega, hc.2.2.2.2.1⟩
      rcases hc.2.2.2.2.2 with hn | hlt
      · rw [hn] at hname
        simp [sameName] at hname
      · exact hlt
    · cases h

private theorem aliasBound_remaining {cfg : Config} {p : Pending} (hp : AliasBound cfg p) (n : Nat) :
    AliasBound cfg { p with remaining := p.remaining - n } := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro hn
  change 0 < p.remaining - n at hn
  have hpos : 0 < p.remaining := by omega
  have hsum := hp.2.2 hpos
  change p.aliases.length + (p.remaining - n) ≤ cfg.workLimit
  omega

theorem aliasBound_canonical {cfg : Config} {now : Nat} {p : Pending} {m : Dns.Message}
    {n : Dns.Name} {seen : List Dns.Name} {rs : List Dns.RR}
    (hp : AliasBound cfg p) (hmsg : m.records.length ≤ receivedRecordLimit)
    (h : classify cfg now p m = .canonical n seen rs) :
    AliasBound cfg { p with
      aliases := rs
      seen := seen
      remaining := p.remaining - (rs.length - p.aliases.length) } := by
  obtain ⟨hpos, hstrict, hsize, hseen⟩ := classify_canonical_size h
  have hsum := hp.2.2 hpos
  have hrem : p.remaining ≤ cfg.workLimit := by omega
  have hmul := Nat.mul_le_mul hrem hmsg
  refine ⟨?_, ?_, ?_⟩
  · change rs.length ≤ cfg.workLimit * (receivedRecordLimit + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hold := hp.2.1
    change seen.length ≤ rs.length
    omega
  · intro hnew
    change rs.length + (p.remaining - (rs.length - p.aliases.length)) ≤ cfg.workLimit
    change 0 < p.remaining - (rs.length - p.aliases.length) at hnew
    omega

private theorem aliases_map {cfg : Config} {s : State} (f : Pending → Pending)
    (hf : ∀ p ∈ s.lookups, AliasBound cfg (f p)) :
    AliasesBounded cfg { s with lookups := s.lookups.map f } := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hf q hq

private theorem aliases_filter {cfg : Config} {s : State} (hs : AliasesBounded cfg s)
    (f : Pending → Bool) : AliasesBounded cfg { s with lookups := s.lookups.filter f } := by
  intro p hp
  exact hs p (List.mem_filter.mp hp).1

private theorem aliases_touch {cfg : Config} {s : State} (hs : AliasesBounded cfg s) (r : Route) :
    AliasesBounded cfg (touch s r) := by cases r <;> exact hs

private theorem aliases_finish {cfg : Config} {s : State} (hs : AliasesBounded cfg s)
    (p : Pending) (r : Result) : AliasesBounded cfg (finish s p r) := aliases_filter hs _

private theorem aliases_recordRtt {cfg : Config} {s : State} (hs : AliasesBounded cfg s)
    (p : Pending) (r : Route) : AliasesBounded cfg (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem aliases_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : AliasesBounded cfg s) : AliasesBounded cfg t := by
  cases h with
  | send e a d ha =>
    unfold sentState
    apply aliases_touch
    apply aliases_map
    intro x hx
    split
    · exact aliasBound_remaining (hs p ha.1.1) 1
    · exact hs x hx
  | «open» l e hp =>
    apply aliases_map
    intro x hx
    split
    · exact aliasBound_remaining (hs x hx) 1
    · exact hs x hx
  | exhaustedServers hp => exact aliases_finish hs p _
  | resourceFailure hp => exact aliases_finish hs p _
  | busyConnection e hp => exact aliases_finish hs p _
  | _ => exact hs

private theorem aliases_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : AliasesBounded cfg s) : AliasesBounded cfg t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (aliases_serviceOne h hs)

private theorem aliases_removeServer {cfg : Config} {s : State} {p : Pending}
    (hs : AliasesBounded cfg s) (hp : p ∈ s.lookups) (e : Dns.Endpoint) (immediate : Bool) :
    AliasesBounded cfg (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact aliases_finish hs p _
  · simp only [removeServer, he]
    apply aliases_map
    intro x hx
    split
    · exact aliasBound_remaining (hs p hp) 1
    · exact hs x hx

private theorem recordRtt_lookups (s : State) (p : Pending) (r : Route) :
    (recordRtt s p r).lookups = s.lookups := by
  unfold recordRtt
  split <;> try rfl
  split <;> rfl

theorem receive_aliasesBounded {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t) (hs : AliasesBounded cfg s)
    (hmsg : m.records.length ≤ receivedRecordLimit) : AliasesBounded cfg t := by
  cases h with
  | finish p result => exact aliases_finish (aliases_recordRtt hs p r) p result
  | canonical p n seen rs hp hclass =>
    apply aliases_map
    intro x hx
    split
    · exact aliasBound_canonical (hs p hp.1) hmsg hclass
    · exact aliases_recordRtt hs p r x hx
  | truncated p e hp =>
    apply aliases_map
    intro x hx
    split
    · exact aliasBound_remaining (hs p hp.1) 1
    · exact aliases_recordRtt hs p r x hx
  | ednsFallback p hp =>
    apply aliases_map
    intro x hx
    split
    · exact aliasBound_remaining (hs p hp.1) 1
    · exact aliases_recordRtt hs p r x hx
  | serverFault p e immediate hp =>
    have hrem := aliases_removeServer (aliases_recordRtt hs p r)
      (by rw [recordRtt_lookups]; exact hp.1) e immediate
    intro q hq
    obtain ⟨x, hx, rfl | ⟨f, rfl⟩⟩ := consumeAttempt_mem hq
    · exact hrem q hx
    · exact hrem x hx
  | ednsFail p => exact aliases_finish (aliases_recordRtt hs p r) p _
  | _ => exact hs

private theorem aliases_lose {cfg : Config} {s : State} (hs : AliasesBounded cfg s)
    (key : Nat) : AliasesBounded cfg (loseConnection s key) := by
  apply aliases_map
  intro x hx
  split <;> exact hs x hx

private theorem aliases_closeIdle (cfg : Config) (s : State) (hs : AliasesBounded cfg s) :
    AliasesBounded cfg (closeIdle cfg s) :=
  foldl_inv (AliasesBounded cfg)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => aliases_lose h _) _ _ hs

private theorem aliases_advance (cfg : Config) (s : State) (elapsed : Nat)
    (hs : AliasesBounded cfg s) : AliasesBounded cfg (advance cfg s elapsed) :=
  foldl_inv (AliasesBounded cfg)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => aliases_finish h _ _) _ _ hs

private theorem aliases_answer {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : AliasesBounded cfg s) : AliasesBounded cfg t := by
  induction h with
  | done => exact hs
  | answer _ _ a _ _ _ _ ih =>
    apply ih
    apply aliases_touch
    exact hs

theorem transition_aliasesBounded {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i) (hs : AliasesBounded cfg s) :
    AliasesBounded cfg t := by
  cases h with
  | lookup l =>
    intro p hp
    simp only [beginLookup, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hs p hp
    · simp [AliasBound]
  | receive _ r m size _ hr =>
    have hmsg : MessageBelow m size := by
      cases r with
      | udp => exact hi.2.2
      | tcp => exact hi.2
    exact receive_aliasesBounded hr (aliases_touch hs r) (messageBelow_records_length hmsg)
  | malformed r => exact aliases_touch hs r
  | closed key => exact aliases_lose hs key
  | abortConnection key =>
    split
    · exact aliases_lose hs key
    · exact hs
  | answer a => exact aliases_touch (show AliasesBounded cfg (answerQuestion cfg s a) from hs) a.route
  | reduceUdp p size hp =>
    apply aliases_map
    intro x hx
    split
    · exact aliasBound_remaining (hs p hp) 1
    · exact hs x hx
  | tick mid final elapsed hservice hanswer =>
    exact aliases_closeIdle cfg final
      (aliases_answer hanswer (aliases_service hservice (aliases_advance cfg s elapsed hs)))
  | _ => exact hs

theorem Obligations.aliases_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : AliasesBounded cfg (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro p hp
    cases hp
  | step st i hr hi ih => exact transition_aliasesBounded (h.refines cfg hc st i hr hi) hi ih

theorem classify_data_size {cfg : Config} {now : Nat} {p : Pending} {m : Dns.Message}
    {data aliases : List Dns.RR} (hp : AliasBound cfg p) (hmsg : m.records.length ≤ receivedRecordLimit)
    (h : classify cfg now p m = .finish (.data data aliases)) :
    data.length ≤ receivedRecordLimit ∧ aliases.length ≤ cfg.workLimit * (receivedRecordLimit + 1) := by
  let source := (normalize cfg.ttlCap m.records).filter fun r => m.answer.any (sameRecord r)
  have hsource : source.length ≤ m.records.length :=
    Nat.le_trans (List.length_filter_le _ _) (normalize_length _ _)
  have hc := chase_size source p.current.qtype.val p.current.qclass p.remaining
    p.current.qname p.seen (ageRecords (now - p.aliasesAt) p.aliases)
  unfold classify at h
  split at h
  · split at h <;> cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  cases hcase : chase source p.current.qtype.val p.current.qclass p.remaining p.current.qname p.seen
      (ageRecords (now - p.aliasesAt) p.aliases) with
  | loop =>
    dsimp only [source] at hcase
    rw [hcase] at h
    cases h
  | exhausted =>
    dsimp only [source] at hcase
    rw [hcase] at h
    cases h
  | missing next visited out =>
    dsimp only [source] at hcase
    rw [hcase] at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h <;> cases h
  | found result out =>
    dsimp only [source] at hcase
    rw [hcase] at h
    dsimp only at h
    split at h
    · cases h
    simp only [ReplyAction.finish.injEq, Result.data.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hpos : 0 < p.remaining := by
      by_cases hpos : 0 < p.remaining
      · exact hpos
      · have hz : p.remaining = 0 := by omega
        simp [hz, chase] at hcase
    rw [hcase] at hc
    dsimp only [ChaseSize] at hc
    simp only [ageRecords, List.length_map] at hc
    have hsum := hp.2.2 hpos
    have hrem : p.remaining ≤ cfg.workLimit := by omega
    have hmul := Nat.mul_le_mul hrem (Nat.le_trans hsource hmsg)
    refine ⟨Nat.le_trans hc.2.2 (Nat.le_trans hsource hmsg), ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

def ResultSize (cfg : Config) : Result → Prop
  | .data records aliases => records.length ≤ receivedRecordLimit ∧
      aliases.length ≤ cfg.workLimit * (receivedRecordLimit + 1)
  | .failed _ => True

def OutputResultSize (cfg : Config) : Output → Prop
  | .result _ result => ResultSize cfg result
  | _ => True

def ResultsBounded (cfg : Config) (s : State) : Prop := ∀ o ∈ s.output, OutputResultSize cfg o

private theorem results_enqueue {cfg : Config} {s : State} (hs : ResultsBounded cfg s)
    (o : Output) (ho : OutputResultSize cfg o) : ResultsBounded cfg (enqueue s o) := by
  intro x hx
  simp only [enqueue, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hs x hx
  · exact ho

private theorem results_filter {cfg : Config} {s : State} (hs : ResultsBounded cfg s)
    (f : Output → Bool) : ResultsBounded cfg { s with output := s.output.filter f } := by
  intro o ho
  exact hs o (List.mem_filter.mp ho).1

private theorem results_finish {cfg : Config} {s : State} (hs : ResultsBounded cfg s)
    (p : Pending) (r : Result) (hr : ResultSize cfg r) : ResultsBounded cfg (finish s p r) :=
  results_enqueue (results_filter hs _) _ hr

private theorem results_recordRtt {cfg : Config} {s : State} (hs : ResultsBounded cfg s)
    (p : Pending) (r : Route) : ResultsBounded cfg (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem results_touch {cfg : Config} {s : State} (hs : ResultsBounded cfg s) (r : Route) :
    ResultsBounded cfg (touch s r) := by cases r <;> exact hs

private theorem results_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : ResultsBounded cfg s) : ResultsBounded cfg t := by
  cases h with
  | send e a d =>
    unfold sentState
    apply results_enqueue
    · apply results_touch
      exact hs
    · exact True.intro
  | «open» => exact results_enqueue hs _ True.intro
  | exhaustedServers | resourceFailure | busyConnection => exact results_finish hs p _ True.intro
  | _ => exact hs

private theorem results_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : ResultsBounded cfg s) : ResultsBounded cfg t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (results_serviceOne h hs)

private theorem results_removeServer {cfg : Config} {s : State} (hs : ResultsBounded cfg s)
    (p : Pending) (e : Dns.Endpoint) (immediate : Bool) : ResultsBounded cfg (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact results_finish hs p _ True.intro
  · simp only [removeServer, he]
    exact hs

private theorem results_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t) (hs : ResultsBounded cfg s)
    (hp : AliasesBounded cfg s) (hmsg : m.records.length ≤ receivedRecordLimit) : ResultsBounded cfg t := by
  cases h with
  | finish p result hmatch hclass =>
    apply results_finish (results_recordRtt hs p r)
    cases result with
    | failed => exact True.intro
    | data data aliases => exact classify_data_size (hp p hmatch.1) hmsg hclass
  | canonical | truncated | ednsFallback => exact results_filter (results_recordRtt hs _ r) _
  | serverFault p e immediate => exact results_removeServer (results_recordRtt hs p r) p e immediate
  | ednsFail p => exact results_finish (results_recordRtt hs p r) p _ True.intro
  | error | busy => exact results_enqueue hs _ True.intro
  | _ => exact hs

private theorem results_expireAsked (cfg : Config) (s : State) (hs : ResultsBounded cfg s) :
    ResultsBounded cfg (expireAsked cfg s) := by
  intro o ho
  simp only [expireAsked, List.mem_append] at ho
  rcases ho with ho | ho
  · exact hs o ho
  · obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp ho
    split at ha
    · cases ha
      exact True.intro
    · cases ha

private theorem results_advance (cfg : Config) (s : State) (elapsed : Nat) (hs : ResultsBounded cfg s) :
    ResultsBounded cfg (advance cfg s elapsed) := by
  apply results_expireAsked
  exact foldl_inv (ResultsBounded cfg)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => results_finish h _ _ True.intro) _ _ hs

private theorem results_answerQuestion (cfg : Config) (s : State) (a : Asked)
    (hs : ResultsBounded cfg s) : ResultsBounded cfg (answerQuestion cfg s a) :=
  results_enqueue hs _ True.intro

private theorem results_answer {cfg : Config} {s t : State} (h : AnswerAll cfg s t)
    (hs : ResultsBounded cfg s) : ResultsBounded cfg t := by
  induction h with
  | done => exact hs
  | answer s _ a _ _ _ _ ih =>
    exact ih (results_touch (results_answerQuestion cfg s a hs) a.route)

private theorem results_closeIdle (cfg : Config) (s : State) (hs : ResultsBounded cfg s) :
    ResultsBounded cfg (closeIdle cfg s) :=
  foldl_inv (ResultsBounded cfg)
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => results_enqueue (results_filter h _) _ True.intro) _ _ hs

theorem transition_resultsBounded {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i) (hs : ResultsBounded cfg s)
    (hp : AliasesBounded cfg s) : ResultsBounded cfg t := by
  cases h with
  | expiredLookup | badLookup => exact results_enqueue hs _ True.intro
  | receive _ r m size _ hr =>
    have hmsg : MessageBelow m size := by
      cases r with
      | udp => exact hi.2.2
      | tcp => exact hi.2
    exact results_receive hr (results_touch hs r) (aliases_touch hp r) (messageBelow_records_length hmsg)
  | malformed r => exact results_enqueue (results_touch hs r) _ True.intro
  | closed => exact results_filter hs _
  | abortConnection =>
    split
    · exact results_enqueue (results_filter hs _) _ True.intro
    · exact hs
  | answer a => exact results_touch (results_answerQuestion cfg s a hs) a.route
  | tick mid final elapsed hservice hanswer =>
    exact results_closeIdle cfg final
      (results_answer hanswer (results_service hservice (results_advance cfg s elapsed hs)))
  | drain out rest hout =>
    intro o ho
    apply hs o
    rw [hout]
    exact List.mem_cons_of_mem out ho
  | _ => exact hs

/-- Completed lookup data is bounded while it waits in the output queue,
including the alias chain whose pending lookup has already been released. -/
theorem Obligations.results_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : ResultsBounded cfg (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro o ho
    cases ho
  | step st i hr hi ih =>
    exact transition_resultsBounded (h.refines cfg hc st i hr hi) hi ih (h.aliases_bound hc hr)

#print axioms chase_size
#print axioms classify_canonical_size
#print axioms aliasBound_canonical
#print axioms receive_aliasesBounded
#print axioms transition_aliasesBounded
#print axioms Obligations.aliases_bound
#print axioms classify_data_size
#print axioms transition_resultsBounded
#print axioms Obligations.results_bound

end DnsEngine.Interface
