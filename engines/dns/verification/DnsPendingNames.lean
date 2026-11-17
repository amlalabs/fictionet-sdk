import DnsDecodedNames
import DnsClientCapacity
import DnsSemantics

namespace DnsEngine.Interface

set_option maxRecDepth 4096

def RecordNamesValid (r : Dns.RR) : Prop := r.name.Valid ∧ RDataNamesValid r.rdata

def AdditionalNamesValid : Dns.AdditionalRecord → Prop
  | .rr r => RecordNamesValid r
  | .opt _ => True

theorem decodeRecord_names_valid {msg : Dns.Bytes} {opq : Bool} {tbl tbl' : Dns.Table}
    {pos endPos : Nat} {r : Dns.AdditionalRecord} (ht : TableNamesValid tbl)
    (h : Dns.decodeRecord msg opq tbl pos = .ok (r, endPos, tbl')) :
    AdditionalNamesValid r ∧ TableNamesValid tbl' := by
  simp only [Dns.decodeRecord, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hname
    obtain ⟨n, p, entries⟩ := result
    have hn := decodeName_valid (Nat.le_refl _) ht hname
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hend
        split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, rfl⟩ := h
              exact ⟨True.intro, hn.2⟩
        · split at h
          · cases h
          · rename_i rdResult hrd
            obtain ⟨rd, finalEntries⟩ := rdResult
            have hr := decodeRData_names_valid (by omega) hn.2 hrd
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _, rfl⟩ := h
            exact ⟨⟨hn.1, hr.1⟩, hr.2⟩

theorem decodeRecords_names_valid {msg : Dns.Bytes} {opq : Bool} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos endPos : Nat} {rs : List Dns.AdditionalRecord},
    TableNamesValid tbl → Dns.decodeRecords msg opq count tbl pos = .ok (rs, endPos, tbl') →
      (∀ r ∈ rs, AdditionalNamesValid r) ∧ TableNamesValid tbl'
  | 0, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, rfl⟩ := h
    exact ⟨by simp, ht⟩
  | count + 1, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeRecords, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i result hrecord
      obtain ⟨r, p, entries⟩ := result
      obtain ⟨hr, he⟩ := decodeRecord_names_valid ht hrecord
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨tail, p', entries'⟩ := rest
        obtain ⟨hrs, he'⟩ := decodeRecords_names_valid count he hrest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, rfl⟩ := h
        refine ⟨?_, he'⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hr
        · exact hrs x hx

theorem plainRRs_names_valid : ∀ {rs : List Dns.AdditionalRecord} {plain : List Dns.RR},
    (∀ r ∈ rs, AdditionalNamesValid r) → Dns.plainRRs rs = .ok plain →
      ∀ r ∈ plain, RecordNamesValid r
  | [], _, _, h => by
    simp only [Dns.plainRRs, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | .opt _ :: _, _, _, h => by cases h
  | .rr r :: rs, _, hv, h => by
    simp only [Dns.plainRRs, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i rest hr
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv (.rr x) List.mem_cons_self
      · exact plainRRs_names_valid (fun r hr => hv r (List.mem_cons_of_mem _ hr)) hr x hx

theorem decodeWith_records_names_valid {b : Dns.Bytes} {opq : Bool} {m : Dns.Message}
    (h : Dns.decodeWith opq b = .ok m) : ∀ r ∈ m.records, RecordNamesValid r := by
  simp only [Dns.decodeWith, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i questions hquestions
      obtain ⟨qs, p, entries⟩ := questions
      have he := (decodeQuestions_valid _ (by intro x hx; cases hx) hquestions).2
      simp only at h
      split at h
      · cases h
      · rename_i answer hanswer
        obtain ⟨an, pa, ta⟩ := answer
        obtain ⟨han, hta⟩ := decodeRecords_names_valid _ he hanswer
        simp only at h
        split at h
        · cases h
        · rename_i plain hplain
          have hpa := plainRRs_names_valid han hplain
          split at h
          · cases h
          · rename_i authority hauthority
            obtain ⟨ns, pn, tn⟩ := authority
            obtain ⟨hns, htn⟩ := decodeRecords_names_valid _ hta hauthority
            simp only at h
            split at h
            · cases h
            · rename_i plainNs hplainNs
              have hpn := plainRRs_names_valid hns hplainNs
              split at h
              · cases h
              · rename_i additional hadd
                obtain ⟨ar, par, tar⟩ := additional
                have har := (decodeRecords_names_valid _ htn hadd).1
                simp only [pure, Except.pure, throw] at h
                repeat' split at h
                all_goals first | (cases h; done) | skip
                all_goals first | contradiction | skip
                all_goals
                  cases h
                  intro r hr
                  simp only [Dns.Message.records, List.mem_append] at hr
                  rcases hr with (hr | hr) | hr
                  · exact hpa r hr
                  · exact hpn r hr
                  · obtain ⟨entry, he, hr⟩ := List.mem_filterMap.mp hr
                    cases entry with
                    | opt => cases hr
                    | rr x => cases hr; exact har (.rr r) he

theorem messageBelow_records_names_valid {m : Dns.Message} {size : Nat}
    (h : MessageBelow m size) : ∀ r ∈ m.records, RecordNamesValid r := by
  obtain ⟨_, _, _, hd⟩ := h
  exact decodeWith_records_names_valid hd

private theorem normalize_names_valid {rs : List Dns.RR} (hv : ∀ r ∈ rs, RecordNamesValid r)
    (cap : Nat) : ∀ r ∈ normalize cap rs, RecordNamesValid r := by
  intro r hr
  obtain ⟨old, hm, rfl⟩ := List.mem_map.mp hr
  exact hv old (DnsEngine.Semantics.mem_distinct hm)

private theorem cnameTarget_valid {rs : List Dns.RR} {n : Dns.Name}
    (hv : ∀ r ∈ rs, RecordNamesValid r) (h : cnameTarget rs = some n) : n.Valid := by
  unfold cnameTarget at h
  obtain ⟨pre, r, post, hr, hf, _⟩ := List.findSome?_eq_some_iff.mp h
  have hm : r ∈ rs := by rw [hr]; simp
  have hn := (hv r hm).2
  cases hd : r.rdata <;> simp [hd] at hf
  simp only [hd, RDataNamesValid] at hn
  cases hf.2
  exact hn

theorem chase_missing_name_valid {rs : List Dns.RR} (hv : ∀ r ∈ rs, RecordNamesValid r)
    (qt : Nat) (cls : Fin (2^16)) (fuel : Nat) :
    ∀ {n seen aliases target visited out}, n.Valid →
      chase rs qt cls fuel n seen aliases = .missing target visited out → target.Valid := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro n seen aliases target visited out hn h
    dsimp only [chase] at h
    split at h
    · cases h
    · split at h
      · cases h
        exact hn
      · rename_i next hnext
        have hnxt := cnameTarget_valid
          (fun r hr => hv r (List.mem_filter.mp hr).1) hnext
        split at h
        · cases h
        · exact ih hnxt h

theorem classify_canonical_name_valid {cfg : Config} {now : Nat} {p : Pending}
    {m : Dns.Message} {target : Dns.Name} {seen : List Dns.Name} {aliases : List Dns.RR}
    (hp : p.current.qname.Valid) (hm : ∀ r ∈ m.records, RecordNamesValid r)
    (h : classify cfg now p m = .canonical target seen aliases) : target.Valid := by
  let source := (normalize cfg.ttlCap m.records).filter fun r => m.answer.any (sameRecord r)
  unfold classify at h
  split at h
  · split at h <;> cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  cases hchase : chase source p.current.qtype.val p.current.qclass p.remaining
      p.current.qname p.seen (ageRecords (now - p.aliasesAt) p.aliases) with
  | loop => dsimp only [source] at hchase; rw [hchase] at h; cases h
  | exhausted => dsimp only [source] at hchase; rw [hchase] at h; cases h
  | found data out =>
    dsimp only [source] at hchase
    rw [hchase] at h
    change (if m.rcode = 3 then ReplyAction.finish _ else ReplyAction.finish _) = _ at h
    split at h <;> cases h
  | missing next visited out =>
    dsimp only [source] at hchase
    rw [hchase] at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
      exact chase_missing_name_valid
        (fun r hr => normalize_names_valid hm cfg.ttlCap r (List.mem_filter.mp hr).1)
        _ _ _ hp hchase
    · cases h

def PendingNameValid (p : Pending) : Prop :=
  p.current.qname.Valid ∧ ∀ a ∈ p.attempts, a.question.qname.Valid

def PendingNamesValid (s : State) : Prop := ∀ p ∈ s.lookups, PendingNameValid p

private theorem pendingNames_map {s : State} (_hs : PendingNamesValid s) (f : Pending → Pending)
    (hf : ∀ p ∈ s.lookups, PendingNameValid (f p)) :
    PendingNamesValid { s with lookups := s.lookups.map f } := by
  intro p hp
  obtain ⟨old, hm, rfl⟩ := List.mem_map.mp hp
  exact hf old hm

private theorem pendingNames_filter {s : State} (hs : PendingNamesValid s)
    (f : Pending → Bool) : PendingNamesValid { s with lookups := s.lookups.filter f } := by
  intro p hp
  exact hs p (List.mem_filter.mp hp).1

private theorem pendingNames_touch {s : State} (hs : PendingNamesValid s) (r : Route) :
    PendingNamesValid (touch s r) := by cases r <;> exact hs

private theorem pendingNames_recordRtt {s : State} (hs : PendingNamesValid s)
    (p : Pending) (r : Route) : PendingNamesValid (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem pendingNames_finish {s : State} (hs : PendingNamesValid s) (p : Pending)
    (r : Result) : PendingNamesValid (finish s p r) := pendingNames_filter hs _

private theorem pendingNames_sent {cfg : Config} {s : State} {p : Pending} {a : Attempt}
    {e : Dns.Endpoint} {d : Nat} (hs : PendingNamesValid s) (ha : SendAllowed cfg s p e a d) :
    PendingNamesValid (sentState cfg s p a e d) := by
  have hp := hs p ha.1.1
  have hq : a.question.qname.Valid := by rw [ha.1.2.2.2.2.2.2.1]; exact hp.1
  unfold sentState
  apply pendingNames_touch
  apply pendingNames_map hs
  intro x hx
  split
  · refine ⟨hp.1, ?_⟩
    intro old ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hp.2 old ho
    · cases List.mem_singleton.mp ho
      exact hq
  · exact hs x hx

private theorem pendingNames_open {cfg : Config} {s : State} (hs : PendingNamesValid s)
    (p : Pending) (l e : Dns.Endpoint) : PendingNamesValid (startOpen cfg s p l e) := by
  apply pendingNames_map hs
  intro x hx
  split <;> exact hs x hx

private theorem pendingNames_canonical {s : State} (hs : PendingNamesValid s)
    (p : Pending) (n : Dns.Name) (hn : n.Valid)
    (seen : List Dns.Name) (aliases : List Dns.RR) :
    PendingNamesValid (canonicalState s p n seen aliases) := by
  apply pendingNames_map hs
  intro x hx
  split
  · exact ⟨hn, by intro a ha; cases ha⟩
  · exact hs x hx

private theorem pendingNames_retryTcp {s : State} (hs : PendingNamesValid s)
    {p : Pending} (hp : PendingNameValid p) (e : Dns.Endpoint) :
    PendingNamesValid (retryTcp s p e) := by
  apply pendingNames_map hs
  intro x hx
  split
  · exact ⟨hp.1, by intro a ha; cases ha⟩
  · exact hs x hx

private theorem pendingNames_retryClassic {s : State} (hs : PendingNamesValid s)
    {p : Pending} (hp : PendingNameValid p) : PendingNamesValid (retryClassic s p) := by
  apply pendingNames_map hs
  intro x hx
  split
  · exact ⟨hp.1, by intro a ha; cases ha⟩
  · exact hs x hx

private theorem pendingNames_removeServer {s : State} (hs : PendingNamesValid s)
    {p : Pending} (hp : PendingNameValid p) (e : Dns.Endpoint) (immediate : Bool) :
    PendingNamesValid (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact pendingNames_finish hs _ _
  · simp only [removeServer, he]
    apply pendingNames_map hs
    intro x hx
    split
    · exact hp
    · exact hs x hx

private theorem pendingNames_lose {s : State} (hs : PendingNamesValid s) (key : Nat) :
    PendingNamesValid (loseConnection s key) := by
  apply pendingNames_map hs
  intro p hp
  have hv := hs p hp
  split
  · exact ⟨hv.1, fun a ha => hv.2 a (List.mem_filter.mp ha).1⟩
  · exact hv

private theorem pendingNames_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hs : PendingNamesValid s) : PendingNamesValid t := by
  cases h <;> try exact hs
  · rename_i ha
    exact pendingNames_sent hs ha
  · exact pendingNames_open hs _ _ _
  · exact pendingNames_finish hs _ _
  · exact pendingNames_finish hs _ _
  · exact pendingNames_finish hs _ _

private theorem pendingNames_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hs : PendingNamesValid s) : PendingNamesValid t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih => exact ih (pendingNames_serviceOne h hs)

private theorem pendingNames_advance (cfg : Config) (s : State) (elapsed : Nat)
    (hs : PendingNamesValid s) : PendingNamesValid (advance cfg s elapsed) := by
  unfold advance
  exact foldl_inv PendingNamesValid
    (fun acc p => finish acc p (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => pendingNames_finish h _ _) _ _ hs

private theorem pendingNames_answer {cfg : Config} {s t : State}
    (h : AnswerAll cfg s t) (hs : PendingNamesValid s) : PendingNamesValid t := by
  induction h with
  | done => exact hs
  | answer _ _ a _ _ _ _ ih => apply ih; cases a.route <;> exact hs

private theorem pendingNames_closeIdle (cfg : Config) (s : State) (hs : PendingNamesValid s) :
    PendingNamesValid (closeIdle cfg s) := by
  exact foldl_inv PendingNamesValid
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => pendingNames_lose h _) _ _ hs

private theorem pendingNames_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t)
    (hm : MessageBelow m size) (hs : PendingNamesValid s) : PendingNamesValid t := by
  cases h <;> try exact hs
  · exact pendingNames_finish (pendingNames_recordRtt hs _ _) _ _
  · rename_i p n seen rs hp hc
    have hn := classify_canonical_name_valid (hs p hp.1).1 (messageBelow_records_names_valid hm) hc
    exact pendingNames_canonical (pendingNames_recordRtt hs p r) p n hn seen rs
  · rename_i p e hp _ _
    exact pendingNames_retryTcp (pendingNames_recordRtt hs p r) (hs p hp.1) e
  · rename_i p e immediate hp _ _
    have hrem := pendingNames_removeServer (pendingNames_recordRtt hs p r) (hs p hp.1) e immediate
    intro q hq
    obtain ⟨x, hx, rfl | ⟨f, rfl⟩⟩ := consumeAttempt_mem hq
    · exact hrem q hx
    · exact ⟨(hrem x hx).1, fun a ha => (hrem x hx).2 a (List.mem_filter.mp ha).1⟩
  · rename_i p hp _ _
    exact pendingNames_retryClassic (pendingNames_recordRtt hs p r) (hs p hp.1)
  · exact pendingNames_finish (pendingNames_recordRtt hs _ _) _ _

theorem transition_pending_names {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i) (hs : PendingNamesValid s) :
    PendingNamesValid t := by
  cases h with
  | lookup l hv _ =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hs p hp
    · cases List.mem_singleton.mp hp
      exact ⟨hv.1, by intro a ha; cases ha⟩
  | receive _ r m size _ hr =>
    have hm : MessageBelow m size := by
      cases r with
      | udp => exact hi.2.2
      | tcp => exact hi.2
    exact pendingNames_receive hr hm (pendingNames_touch hs r)
  | malformed r => cases r <;> exact hs
  | closed key => exact pendingNames_lose hs key
  | abortConnection key =>
    split
    · exact pendingNames_lose hs key
    · exact hs
  | answer a => cases a.route <;> exact hs
  | reduceUdp p size hp =>
    apply pendingNames_map hs
    intro x hx
    split
    · exact hs p hp
    · exact hs x hx
  | tick mid final elapsed hservice hanswer =>
    exact pendingNames_closeIdle cfg final
      (pendingNames_answer hanswer
        (pendingNames_service hservice (pendingNames_advance cfg s elapsed hs)))
  | _ => exact hs

theorem Obligations.pending_names {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : PendingNamesValid (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro p hp
    cases hp
  | step st i hr hi ih => exact transition_pending_names (h.refines cfg hc st i hr hi) hi ih

theorem send_question_name_valid {cfg : Config} {s : State} {p : Pending} {a : Attempt}
    {e : Dns.Endpoint} {d : Nat} (hs : PendingNamesValid s) (ha : SendAllowed cfg s p e a d) :
    ∀ q ∈ (queryMessage a).question, q.qname.Valid := by
  intro q hq
  cases List.mem_singleton.mp hq
  rw [ha.1.2.2.2.2.2.2.1]
  exact (hs p ha.1.1).1

def OutputQueryNamesValid : Output → Prop
  | .query _ m => ∀ q ∈ m.question, q.qname.Valid
  | _ => True

def QueuedQueryNamesValid (s : State) : Prop := ∀ o ∈ s.output, OutputQueryNamesValid o

private theorem queuedNames_filter {s : State} (hs : QueuedQueryNamesValid s)
    (f : Output → Bool) : QueuedQueryNamesValid { s with output := s.output.filter f } := by
  intro o ho
  exact hs o (List.mem_filter.mp ho).1

private theorem queuedNames_enqueue {s : State} (hs : QueuedQueryNamesValid s)
    (o : Output) (ho : OutputQueryNamesValid o) : QueuedQueryNamesValid (enqueue s o) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · cases List.mem_singleton.mp hx
    exact ho

private theorem queuedNames_touch {s : State} (hs : QueuedQueryNamesValid s) (r : Route) :
    QueuedQueryNamesValid (touch s r) := by cases r <;> exact hs

private theorem queuedNames_recordRtt {s : State} (hs : QueuedQueryNamesValid s)
    (p : Pending) (r : Route) : QueuedQueryNamesValid (recordRtt s p r) := by
  unfold recordRtt
  split <;> try exact hs
  split <;> exact hs

private theorem queuedNames_clear {s : State} (hs : QueuedQueryNamesValid s)
    (p : Pending) : QueuedQueryNamesValid (clearQueries s p) := queuedNames_filter hs _

private theorem queuedNames_finish {s : State} (hs : QueuedQueryNamesValid s)
    (p : Pending) (r : Result) : QueuedQueryNamesValid (finish s p r) :=
  queuedNames_enqueue (queuedNames_clear hs p) _ True.intro

private theorem queuedNames_sent {cfg : Config} {s : State} {p : Pending} {a : Attempt}
    {e : Dns.Endpoint} {d : Nat} (hp : PendingNamesValid s) (hs : QueuedQueryNamesValid s)
    (ha : SendAllowed cfg s p e a d) : QueuedQueryNamesValid (sentState cfg s p a e d) := by
  unfold sentState
  apply queuedNames_enqueue
  · apply queuedNames_touch
    exact hs
  · exact send_question_name_valid hp ha

private theorem queuedNames_removeServer {s : State} (hs : QueuedQueryNamesValid s)
    (p : Pending) (e : Dns.Endpoint) (immediate : Bool) :
    QueuedQueryNamesValid (removeServer s p e immediate) := by
  by_cases he : ((liveServers p).filter (· != e)).isEmpty = true
  · simp only [removeServer, he]
    exact queuedNames_finish hs _ _
  · simp only [removeServer, he]
    exact hs

private theorem queuedNames_lose {s : State} (hs : QueuedQueryNamesValid s) (key : Nat) :
    QueuedQueryNamesValid (loseConnection s key) := queuedNames_filter hs _

private theorem queuedNames_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) (hp : PendingNamesValid s) (hs : QueuedQueryNamesValid s) :
    QueuedQueryNamesValid t := by
  cases h <;> try exact hs
  · rename_i ha
    exact queuedNames_sent hp hs ha
  · exact queuedNames_enqueue hs _ True.intro
  · exact queuedNames_finish hs _ _
  · exact queuedNames_finish hs _ _
  · exact queuedNames_finish hs _ _

private theorem queuedNames_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) (hp : PendingNamesValid s) (hs : QueuedQueryNamesValid s) :
    QueuedQueryNamesValid t := by
  induction h with
  | nil => exact hs
  | cons _ _ _ _ _ h _ ih =>
    exact ih (pendingNames_serviceOne h hp) (queuedNames_serviceOne h hp hs)

private theorem queuedNames_expireAsked (cfg : Config) (s : State) (hs : QueuedQueryNamesValid s) :
    QueuedQueryNamesValid (expireAsked cfg s) := by
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact hs o ho
  · obtain ⟨a, _, he⟩ := List.mem_filterMap.mp ho
    split at he
    · cases he
      exact True.intro
    · cases he

private theorem queuedNames_advance (cfg : Config) (s : State) (elapsed : Nat)
    (hs : QueuedQueryNamesValid s) : QueuedQueryNamesValid (advance cfg s elapsed) := by
  unfold advance
  apply queuedNames_expireAsked
  exact foldl_inv QueuedQueryNamesValid
    (fun acc p => finish acc p (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ h => queuedNames_finish h _ _) _ _ hs

private theorem queuedNames_answer {cfg : Config} {s t : State}
    (h : AnswerAll cfg s t) (hs : QueuedQueryNamesValid s) : QueuedQueryNamesValid t := by
  induction h with
  | done => exact hs
  | answer _ _ a _ _ _ _ ih =>
    apply ih
    apply queuedNames_touch
    exact queuedNames_enqueue hs _ True.intro

private theorem queuedNames_closeIdle (cfg : Config) (s : State) (hs : QueuedQueryNamesValid s) :
    QueuedQueryNamesValid (closeIdle cfg s) := by
  exact foldl_inv QueuedQueryNamesValid
    (fun acc (c : Connection) => enqueue (loseConnection acc c.key) (.close c.key))
    (fun _ _ h => queuedNames_enqueue (queuedNames_lose h _) _ True.intro) _ _ hs

private theorem queuedNames_receive {cfg : Config} {r : Route} {m : Dns.Message}
    {size : Nat} {s t : State} (h : Receive cfg r m size s t)
    (hs : QueuedQueryNamesValid s) : QueuedQueryNamesValid t := by
  cases h <;> try exact hs
  · exact queuedNames_finish (queuedNames_recordRtt hs _ _) _ _
  · exact queuedNames_clear (queuedNames_recordRtt hs _ _) _
  · exact queuedNames_clear (queuedNames_recordRtt hs _ _) _
  · exact queuedNames_removeServer (queuedNames_recordRtt hs _ _) _ _ _
  · exact queuedNames_clear (queuedNames_recordRtt hs _ _) _
  · exact queuedNames_finish (queuedNames_recordRtt hs _ _) _ _
  · exact queuedNames_enqueue hs _ True.intro
  · exact queuedNames_enqueue hs _ True.intro

theorem transition_queued_query_names {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hp : PendingNamesValid s) (hs : QueuedQueryNamesValid s) :
    QueuedQueryNamesValid t := by
  cases h with
  | expiredLookup => exact queuedNames_enqueue hs _ True.intro
  | badLookup => exact queuedNames_enqueue hs _ True.intro
  | receive _ r _ _ _ hr => exact queuedNames_receive hr (queuedNames_touch hs r)
  | malformed r => exact queuedNames_enqueue (queuedNames_touch hs r) _ True.intro
  | closed key => exact queuedNames_lose hs key
  | abortConnection key =>
    split
    · exact queuedNames_enqueue (queuedNames_lose hs key) _ True.intro
    · exact hs
  | answer a =>
    apply queuedNames_touch
    exact queuedNames_enqueue hs _ True.intro
  | tick mid final elapsed hservice hanswer =>
    exact queuedNames_closeIdle cfg final
      (queuedNames_answer hanswer
        (queuedNames_service hservice (pendingNames_advance cfg s elapsed hp)
          (queuedNames_advance cfg s elapsed hs)))
  | drain out rest he =>
    intro o ho
    exact hs o (by rw [he]; exact List.mem_cons_of_mem _ ho)
  | _ => exact hs

theorem Obligations.queued_query_names {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : QueuedQueryNamesValid (impl.view st) := by
  induction hr with
  | start =>
    rw [(h.start cfg hc).2]
    intro o ho
    cases ho
  | step st i hr hi ih =>
    exact transition_queued_query_names (h.refines cfg hc st i hr hi) (h.pending_names hc hr) ih

theorem transition_emitted_query_names {cfg : Config} {s t : State} {i : Input}
    {route : Route} {m : Dns.Message} (h : Transition cfg s i (some (.query route m)) t)
    (hs : QueuedQueryNamesValid s) : ∀ q ∈ m.question, q.qname.Valid := by
  cases h
  rename_i rest he
  exact hs (.query route m) (by rw [he]; exact List.mem_cons_self)

theorem Obligations.emitted_query_names {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {i : Input} (hi : InputBelow cfg (impl.view st) i)
    {route : Route} {m : Dns.Message} (hout : (impl.step st i).1 = some (.query route m)) :
    ∀ q ∈ m.question, q.qname.Valid := by
  have ht := h.refines cfg hc st i hr hi
  rw [hout] at ht
  exact transition_emitted_query_names ht (h.queued_query_names hc hr)

#print axioms decodeRecord_names_valid
#print axioms decodeRecords_names_valid
#print axioms plainRRs_names_valid
#print axioms decodeWith_records_names_valid
#print axioms messageBelow_records_names_valid
#print axioms chase_missing_name_valid
#print axioms classify_canonical_name_valid
#print axioms transition_pending_names
#print axioms Obligations.pending_names
#print axioms send_question_name_valid
#print axioms transition_queued_query_names
#print axioms Obligations.queued_query_names
#print axioms transition_emitted_query_names
#print axioms Obligations.emitted_query_names

end DnsEngine.Interface
