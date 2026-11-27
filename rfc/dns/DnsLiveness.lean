import DnsSatisfiable

/-!
# DNS never gets stuck, and finishes

The DNS rules describe three machines:

* a TCP connection's receive buffer, which `deframe` splits into complete
  messages and an incomplete rest (RFC 1035 4.2.2, RFC 7766 8);
* the queries outstanding on one TCP connection, which each response
  removes (`TcpResponseStep`, RFC 7766 7);
* a resolver's lookup, which sends queries, retransmits, asks again after a
  truncated reply and ends with a result (`LookupOk`, RFC 1035 7.1, RFC 1123
  6.1.3.3, RFC 2181 9).

For each: in every state the rules allow, some step is allowed (never
stuck), and where the RFC promises progress the machine gets there: every
framed message is taken up however TCP segments the stream; every
outstanding query is completed once the network has delivered its
response, in any order; every lookup ends, answered or with a soft error,
within its work limit.
-/

namespace Dns.Liveness

open Dns.Run Dns.Resolver

/-! ## The TCP receive buffer (RFC 1035 4.2.2, RFC 7766 8) -/

theorem be16_append {s : Bytes} (t : Bytes) (h : 2 ≤ s.length) : be16 (s ++ t) 0 = be16 s 0 := by
  simp only [be16, slice, List.drop_zero, List.take_append_of_le_length h]

theorem deframe_pos {s : Bytes} (h : 2 ≤ s.length ∧ 2 + be16 s 0 ≤ s.length) :
    deframe s = (slice s 2 (be16 s 0) :: (deframe (s.drop (2 + be16 s 0))).1,
      (deframe (s.drop (2 + be16 s 0))).2) := by
  rw [readFrame_deframe]
  simp only [readFrame, h.1, h.2, and_self, ↓reduceIte]

theorem deframe_neg {s : Bytes} (h : ¬ (2 ≤ s.length ∧ 2 + be16 s 0 ≤ s.length)) :
    deframe s = ([], s) := by
  rw [readFrame_deframe]
  simp only [readFrame, h, ↓reduceIte]

/-- Splitting a stream at any point does not change the messages taken up:
the messages of `s ++ t` are those of `s`, then those of what `s` left
incomplete followed by `t`. -/
theorem deframe_append (s t : Bytes) :
    deframe (s ++ t) =
      ((deframe s).1 ++ (deframe ((deframe s).2 ++ t)).1, (deframe ((deframe s).2 ++ t)).2) := by
  induction s using deframe.induct with
  | case1 s h ms rest hrec ih =>
    have hs : 2 ≤ (s ++ t).length ∧ 2 + be16 (s ++ t) 0 ≤ (s ++ t).length := by
      rw [be16_append t h.1, List.length_append]
      omega
    rw [deframe_pos hs, deframe_pos h]
    simp only [be16_append t h.1]
    have hd : (s ++ t).drop (2 + be16 s 0) = s.drop (2 + be16 s 0) ++ t :=
      List.drop_append_of_le_length h.2
    have hsl : slice (s ++ t) 2 (be16 s 0) = slice s 2 (be16 s 0) := by
      simp only [slice, List.drop_append_of_le_length h.1]
      exact List.take_append_of_le_length (by rw [List.length_drop]; omega)
    rw [hd, hsl, ih]
    simp only [List.cons_append]
  | case2 s h =>
    rw [deframe_neg h]
    simp only [List.nil_append]

/-- Never stuck: the buffer either yields a complete message or holds less
than one frame, waiting for more octets (the length "allows
the low-level processing to assemble a complete message before beginning to
parse it", RFC 1035 4.2.2; RFC 7766 8: the server does not close just because a read is
incomplete). -/
theorem deframe_progress (s : Bytes) :
    (deframe s).1 ≠ [] ∨ ¬ (2 ≤ s.length ∧ 2 + be16 s 0 ≤ s.length) := by
  by_cases h : 2 ≤ s.length ∧ 2 + be16 s 0 ≤ s.length
  · left
    rw [deframe_pos h]
    simp
  · exact Or.inr h

/-- What is left incomplete never holds a complete frame. -/
theorem deframe_rest_incomplete (s : Bytes) :
    ¬ (2 ≤ (deframe s).2.length ∧ 2 + be16 (deframe s).2 0 ≤ (deframe s).2.length) := by
  induction s using deframe.induct with
  | case1 s h _ _ _ ih =>
    rw [deframe_pos h]
    exact ih
  | case2 s h =>
    rw [deframe_neg h]
    exact h

/-- The receiver's state over a connection: octets buffered and messages
taken up so far. Each arriving segment is appended and deframed. -/
def receive : Bytes × List Bytes → Bytes → Bytes × List Bytes
  | (buf, out), seg => ((deframe (buf ++ seg)).2, out ++ (deframe (buf ++ seg)).1)

/-- From a buffer holding less than one frame, the receiver's state after
any segments is the deframing of everything received. -/
theorem receive_fold (segs : List Bytes) (buf : Bytes) (out : List Bytes)
    (hb : ¬ (2 ≤ buf.length ∧ 2 + be16 buf 0 ≤ buf.length)) :
    segs.foldl receive (buf, out) =
      ((deframe (buf ++ segs.flatten)).2, out ++ (deframe (buf ++ segs.flatten)).1) := by
  induction segs generalizing buf out with
  | nil =>
    simp only [List.foldl, List.flatten_nil, List.append_nil, deframe_neg hb]
  | cons seg segs ih =>
    simp only [List.foldl, receive, List.flatten_cons]
    rw [ih _ _ (deframe_rest_incomplete _), ← List.append_assoc,
      deframe_append (buf ++ seg) segs.flatten, List.append_assoc]

/-- Liveness: whatever segments TCP delivers the octets of a sequence of
framed messages in (RFC 7766 8: the length field and message may arrive in
any number of reads), the receiver takes up exactly those messages, in
order, and is left with nothing buffered. -/
theorem every_frame_delivered (msgs : List Bytes) (hl : ∀ m ∈ msgs, m.length < 2 ^ 16)
    (segs : List Bytes) (hs : segs.flatten = msgs.flatMap tcpFrame) :
    segs.foldl receive ([], []) = ([], msgs) := by
  rw [receive_fold _ _ _ (by simp), List.nil_append, hs, deframe_frames msgs hl]
  rfl

/-- The premise can hold: the world's two pipelined queries, delivered one
octet at a time. -/
example : (Satisfiable.stream.map fun x => [x]).foldl receive ([], []) =
    ([], [Satisfiable.b Satisfiable.q6, Satisfiable.b Satisfiable.q7]) := by
  apply every_frame_delivered
  · decide +kernel
  · have : ∀ l : Bytes, (l.map fun x => [x]).flatten = l := fun l => by
      induction l <;> simp_all
    rw [this]
    simp [Satisfiable.stream]

/-! ## Queries outstanding on a TCP connection (RFC 7766 6.2.1, 7) -/

/-- Never stuck: whatever response arrives, a step is allowed. -/
theorem tcpResponseStep_total (before : List Message) (r : Message) :
    ∃ matched after, TcpResponseStep before r matched after := by
  classical
  by_cases h : ∃ q ∈ before, ResponseMatches q r
  · obtain ⟨q, hq, hm⟩ := h
    exact ⟨some q, before.erase q, Or.inl ⟨q, rfl, ⟨hq, hm⟩, rfl⟩⟩
  · exact ⟨none, before, Or.inr ⟨rfl, fun q hq hm => h ⟨q, hq, hm⟩, rfl⟩⟩

/-- A connection processing the responses `rs` in the order they arrive,
from the outstanding queries `s` to `t`. -/
inductive TcpRun : List Message → List Message → List Message → Prop
  | done (s : List Message) : TcpRun s [] s
  | step {s s' t : List Message} {r : Message} {matched : Option Message} {rs : List Message} :
      TcpResponseStep s r matched s' → TcpRun s' rs t → TcpRun s (r :: rs) t

theorem tcpRun_exists (s rs : List Message) : ∃ t, TcpRun s rs t := by
  induction rs generalizing s with
  | nil => exact ⟨s, .done s⟩
  | cons r rs ih =>
    obtain ⟨m, s', h⟩ := tcpResponseStep_total s r
    obtain ⟨t, ht⟩ := ih s'
    exact ⟨t, .step h ht⟩

/-- A response matches only the outstanding query with its ID. -/
theorem match_unique {s : List Message} (hid : s.Pairwise fun a b => a.header.id ≠ b.header.id)
    {q q' r : Message} (hq : q ∈ s) (hq' : q' ∈ s) (h : ResponseMatches q r)
    (h' : ResponseMatches q' r) : q = q' := by
  have hi : q.header.id = q'.header.id := h.2.1.symm.trans h'.2.1
  induction s with
  | nil => cases hq
  | cons a s ih =>
    rw [List.pairwise_cons] at hid
    rcases List.mem_cons.mp hq with h1 | h1 <;> rcases List.mem_cons.mp hq' with h2 | h2
    · rw [h1, h2]
    · subst h1
      exact absurd hi (hid.1 q' h2)
    · subst h2
      exact absurd hi.symm (hid.1 q h1)
    · exact ih hid.2 h1 h2

/-- Liveness (RFC 7766 7: "Stub and recursive resolvers MUST be able to
process responses that arrive in a different order than that in which the
requests were sent"): with the outstanding queries' IDs distinct (RFC 7766
6.2.1, `MayIssueOnConnection`), once the network has delivered a matching
response to each, in any order, nothing is outstanding. -/
theorem tcp_drains (s : List Message) (hid : s.Pairwise fun a b => a.header.id ≠ b.header.id)
    (resp : Message → Message) (hm : ∀ q ∈ s, ResponseMatches q (resp q))
    (order : List Message) (hperm : order.Perm s) {t : List Message}
    (ht : TcpRun s (order.map resp) t) : t = [] := by
  induction order generalizing s with
  | nil =>
    cases ht
    exact (List.perm_nil.mp hperm.symm)
  | cons q order ih =>
    have hq : q ∈ s := hperm.subset (List.mem_cons_self ..)
    cases ht with
    | step hstep hrun =>
      rcases hstep with ⟨q', rfl, ⟨hq', hm'⟩, rfl⟩ | ⟨-, hno, -⟩
      · have : q' = q := match_unique hid hq' hq hm' (hm q hq)
        subst this
        exact ih (s.erase q') (hid.sublist (List.erase_sublist ..))
          (fun x hx => hm x (List.mem_of_mem_erase hx))
          (hperm.trans (List.perm_cons_erase hq)).cons_inv hrun
      · exact absurd (hm q hq) (hno q hq)

/-- The premise can hold: the world's two pipelined queries, answered in the
other order. -/
example : TcpRun [Satisfiable.q6, Satisfiable.q7] [Satisfiable.r7, Satisfiable.r6] [] :=
  .step Satisfiable.tcpStep.1 (.step Satisfiable.tcpStep.2 (.done []))

/-! ## A resolver's lookup (RFC 1035 7.1, RFC 1123 6.1.3.3, RFC 2181 9) -/

/-- The sending rules of `LookupOk`: every transmission is a query the
stack may send for the lookup's question. -/
def SendsOk (p : Requestor) (l : Lookup) : Prop :=
  ∀ (i : Nat) t on src dst b, l.log[i]? = some (Event.sent t on src dst b) →
    ∃ q, Encodes q b ∧ QuerySenderRules q ∧ q.question = [l.question] ∧
      QueryAddressing l.servers dst ∧ QueryPortRange src.port ∧ ¬ p.unavailablePort src.port ∧
      AxfrQueryTransportOk q on ∧
      (on = .udp → UdpRequestFits p.learnedPayload b)

/-- A lookup in progress that has kept every rule of `LookupOk` that can be
checked before it ends: its transmissions are allowed, monotonic, properly
paced and within its limits, it has used no reply and returned nothing, its
caches are untouched, and the first query after each truncated reply was on
a larger channel (or the truncated reply came on TCP already). -/
def PrefixOk (p : Requestor) (l : Lookup) : Prop :=
  SendsOk p l ∧
  l.log.Pairwise (fun a b => a.time ≤ b.time) ∧
  MinIntervalOk p.rate p.minInterval ∧
  TimeoutOk p.minInterval p.noHistoryRtt (p.backoff 0) ∧
  BackoffOk p.minInterval p.maxInterval p.backoff ∧
  (∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 →
    (∀ i1 i2, (l.udpSendsAt dst)[k]? = some i1 → (l.udpSendsAt dst)[k + 1]? = some i2 →
      ¬ l.RepliedBetween p.opq dst i1 i2) →
    p.backoff k ≤ t2 - t1) ∧
  PortExclusionsUnavailable p.excludedPorts p.unavailablePort ∧
  UnpredictableQueryIdentity p.unavailablePort p.idPortWeight ∧
  l.used = none ∧ l.result = none ∧ l.cache.2 = l.cache.1 ∧
  l.negative.2 = l.negative.1 ∧ (p.caching = false → l.cache.1 = [] ∧ l.negative.1 = []) ∧
  l.transmissions + l.otherWork ≤ p.limits.work ∧
  (∀ on dst qn, l.sendsTo on dst qn ≤ 1 + p.limits.retries) ∧
  (∀ i j q r on qs qd n, l.Answers p.opq i j q r → r.header.tc = true →
    l.queryAt j = some (on, qs, qd, q) → l.requeryLimit i = some n →
    channelLimit on q < n ∨ channelLimit on q = tcpMessageLimit)

/-- The lookup ends here with a soft error (RFC 1123 6.1.3.3 (2)). -/
def finish (l : Lookup) : Lookup := { l with result := some .temporaryFailure }

theorem channelLimit_le (on : Transport) (q : Message) : channelLimit on q ≤ tcpMessageLimit := by
  cases on with
  | udp =>
    simp only [channelLimit, udpResponseLimit, tcpMessageLimit]
    split
    · rename_i o _
      simp only [Opt.payloadSize]
      have := o.udpPayloadSize.isLt
      omega
    · decide
  | tcp _ => exact Nat.le_refl _

theorem requeryLimit_le {l : Lookup} {i n : Nat} (h : l.requeryLimit i = some n) :
    n ≤ tcpMessageLimit := by
  unfold Lookup.requeryLimit at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  cases hq : l.queryAt k with
  | none => rw [hq] at hk; cases hk
  | some x =>
    rw [hq] at hk
    obtain ⟨on, _, _, q⟩ := x
    cases hk
    exact channelLimit_le on q

/-- A TC reply still owed a query on a larger channel. -/
def Pending (p : Requestor) (l : Lookup) : Prop :=
  ∃ i j q r on qs qd, l.Answers p.opq i j q r ∧ r.header.tc = true ∧
    l.queryAt j = some (on, qs, qd, q) ∧ l.requeryLimit i = none ∧
    channelLimit on q < tcpMessageLimit

/-- Ending now with a soft error keeps every rule, provided no truncated reply
is still owed a larger query (unless work is exhausted) and any started lookup
has exhausted its work or its retries to some server (RFC 1035 7.1, RFC 1123
6.1.3.3). -/
theorem finish_ok {p : Requestor} {l : Lookup} (h : PrefixOk p l)
    (hp : ¬ Pending p l ∨ l.SoftErrorAllowed p)
    (hret : 0 < l.transmissions → l.SoftErrorAllowed p) :
    LookupOk p (finish l) := by
  obtain ⟨hs, hpw, hmin, hto, hbo, hudp, hexcl, hunp, hu, -, hc, hn, hcach, hw, hr, htc⟩ := h
  refine ⟨hs, hpw, hmin, hto, hbo, hudp, hexcl, hunp,
    fun i hi => by simp [finish, hu] at hi, ?_, hw, hr, Or.inr rfl,
    fun hpos _ => ⟨rfl, hret hpos⟩,
    fun i _ _ _ hi => by simp [finish, hu] at hi, ?_,
    fun i hi => by simp [finish, hu] at hi, fun _ => ⟨hc, hn⟩, fun hf => ?_⟩
  · intro i j q r ha htr
    have hq : ∃ on qs qd, l.queryAt j = some (on, qs, qd, q) := by
      obtain ⟨-, on, qs, qd, -, -, hq, -, -⟩ := ha
      exact ⟨on, qs, qd, hq⟩
    obtain ⟨on, qs, qd, hq⟩ := hq
    refine ⟨on, ⟨qs, qd, hq⟩, ?_⟩
    rcases hp with hp | hp
    · left
      have hused : ((finish l).used == some i) = false := by simp [finish, hu]
      rw [hused]
      refine ⟨channelLimit_le on q, fun n hn => requeryLimit_le hn, fun _ => ⟨rfl, fun hlt => ?_⟩⟩
      cases hrq : l.requeryLimit i with
      | none => exact absurd ⟨i, j, q, r, on, qs, qd, ha, htr, hq, hrq, hlt⟩ hp
      | some n =>
        refine ⟨n, hrq, ?_⟩
        rcases htc i j q r on qs qd n ha htr hq hrq with h | h
        · exact h
        · simp only [tcpMessageLimit] at h
          omega
    · right
      exact ⟨by simp [finish, hu], rfl, hp⟩
  · intro res hres
    simp only [finish, Option.some.injEq] at hres
    subst hres
    intro _
    exact ⟨by decide, by decide⟩
  · exact ⟨(hcach hf).1 ▸ hc, (hcach hf).2 ▸ hn⟩

/-- The lookup with one more event in its log. -/
def push (l : Lookup) (e : Event) : Lookup := { l with log := l.log ++ [e] }

theorem push_lt {l : Lookup} {e : Event} {i : Nat} (h : i < l.log.length) :
    (push l e).log[i]? = l.log[i]? := List.getElem?_append_left h

theorem push_len (l : Lookup) (e : Event) : (push l e).log[l.log.length]? = some e := by
  simp [push]

theorem push_gt {l : Lookup} {e : Event} {i : Nat} (h : l.log.length < i) :
    (push l e).log[i]? = none := by
  simp only [push, List.getElem?_eq_none_iff, List.length_append, List.length_singleton]
  omega

theorem queryAt_push {l : Lookup} {e : Event} {i : Nat} (h : i < l.log.length) :
    (push l e).queryAt i = l.queryAt i := by
  unfold Lookup.queryAt
  rw [push_lt h]

theorem replyAt_push {opq : Bool} {l : Lookup} {e : Event} {i : Nat} (h : i < l.log.length) :
    (push l e).replyAt opq i = l.replyAt opq i := by
  unfold Lookup.replyAt
  rw [push_lt h]

theorem replyAt_push_ge {opq : Bool} {l : Lookup} {e : Event} (hs : e.isSent = true) {i : Nat}
    (h : l.log.length ≤ i) : (push l e).replyAt opq i = none := by
  unfold Lookup.replyAt
  rcases Nat.lt_or_eq_of_le h with h | h
  · rw [push_gt h]
  · subst h
    rw [push_len]
    cases e with
    | sent => rfl
    | received => cases hs

theorem answers_push {opq : Bool} {l : Lookup} {e : Event} (hs : e.isSent = true)
    {i j : Nat} {q r : Message} : (push l e).Answers opq i j q r ↔ l.Answers opq i j q r := by
  constructor
  · rintro ⟨hji, on, qs, qd, rs, rd, hq, hr, hm⟩
    have hi : i < l.log.length := by
      by_contra hge
      rw [replyAt_push_ge hs (Nat.le_of_not_lt hge)] at hr
      cases hr
    rw [replyAt_push hi] at hr
    rw [queryAt_push (Nat.lt_trans hji hi)] at hq
    exact ⟨hji, on, qs, qd, rs, rd, hq, hr, hm⟩
  · rintro ⟨hji, on, qs, qd, rs, rd, hq, hr, hm⟩
    have hi : i < l.log.length := Satisfiable.replyAt_lt hr
    refine ⟨hji, on, qs, qd, rs, rd, ?_, ?_, hm⟩
    · rw [queryAt_push (Nat.lt_trans hji hi)]; exact hq
    · rw [replyAt_push hi]; exact hr

theorem findSome?_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.findSome? f = xs.findSome? g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.findSome?_cons]
    rw [h x (List.mem_cons_self ..), findSome?_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem requeryLimit_push {l : Lookup} {e : Event} {i : Nat} (h : i < l.log.length) :
    (push l e).requeryLimit i =
      (l.requeryLimit i).or (((push l e).queryAt l.log.length).map fun (on, _, _, q) =>
        channelLimit on q) := by
  unfold Lookup.requeryLimit
  have hlen : (push l e).log.length = l.log.length + 1 := by simp [push]
  rw [hlen, List.range_succ, List.filter_append, List.findSome?_append]
  congr 1
  · apply findSome?_congr
    intro k hk
    simp only [List.mem_filter, List.mem_range] at hk
    rw [queryAt_push hk.1]
  · simp [h]

theorem transmissions_push {l : Lookup} {e : Event} (hs : e.isSent = true) :
    (push l e).transmissions = l.transmissions + 1 := by
  simp [Lookup.transmissions, push, List.filter_append, hs]

/-- The largest TCP connection number in the log. -/
def maxConn (l : Lookup) : Nat :=
  (l.log.map fun
    | .sent _ (.tcp c) .. => c
    | .received _ (.tcp c) .. => c
    | _ => 0).foldr max 0

/-- The largest timestamp in the log. -/
def maxTime (l : Lookup) : Nat :=
  (l.log.map Event.time).foldr max 0

theorem le_foldr_max : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.foldr max 0
  | y :: ys, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

theorem time_le_maxTime {l : Lookup} {e : Event} (h : e ∈ l.log) : e.time ≤ maxTime l :=
  le_foldr_max (List.mem_map.mpr ⟨e, h, rfl⟩)

/-- No transmission of the log is on a connection numbered above all. -/
theorem sendsTo_fresh (l : Lookup) (dst : Endpoint) (qn : Question) :
    l.sendsTo (.tcp (maxConn l + 1)) dst qn = 0 := by
  unfold Lookup.sendsTo
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  cases e with
  | sent t on src d b' =>
    cases on with
    | udp => simp
    | tcp c =>
      have : c ≤ maxConn l := le_foldr_max (List.mem_map.mpr ⟨_, he, rfl⟩)
      simp only [beq_iff_eq, Transport.tcp.injEq, Bool.and_eq_true, not_and]
      intro hc
      omega
  | received => simp

theorem sendsTo_push_le (l : Lookup) (t : Nat) (on on' : Transport) (src dst dst' : Endpoint)
    (b' : Bytes) (qn : Question) :
    (push l (.sent t on' src dst' b')).sendsTo on dst qn ≤
      l.sendsTo on dst qn + if on' = on ∧ dst' = dst then 1 else 0 := by
  simp only [Lookup.sendsTo, push, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp [hc.1.1, hc.1.2]
  · simp

theorem udpSendTimes_push_tcp (l : Lookup) (t c : Nat) (src dst dst' : Endpoint) (b' : Bytes) :
    (push l (.sent t (.tcp c) src dst' b')).udpSendTimes dst = l.udpSendTimes dst := by
  simp [Lookup.udpSendTimes, push, List.filterMap_append]

theorem udpSendsAt_push_tcp (l : Lookup) (t c : Nat) (src dst dst' : Endpoint) (b' : Bytes) :
    (push l (.sent t (.tcp c) src dst' b')).udpSendsAt dst = l.udpSendsAt dst := by
  unfold Lookup.udpSendsAt
  have hlen : (push l (.sent t (.tcp c) src dst' b')).log.length = l.log.length + 1 := by
    simp [push]
  rw [hlen, List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, push_len, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]
  exact List.filter_congr fun i hi => by
    rw [List.mem_range] at hi
    simp only [push_lt hi]

theorem udpSendsAt_lt {l : Lookup} {dst : Endpoint} {k i : Nat}
    (h : (l.udpSendsAt dst)[k]? = some i) : i < l.log.length := by
  have hm := List.mem_of_getElem? h
  unfold Lookup.udpSendsAt at hm
  exact List.mem_range.mp (List.mem_filter.mp hm).1

theorem repliedBetween_push {opq : Bool} {l : Lookup} {e : Event} (hs : e.isSent = true)
    {dst : Endpoint} {i1 i2 : Nat} (hi2 : i2 < l.log.length) :
    l.RepliedBetween opq dst i1 i2 → (push l e).RepliedBetween opq dst i1 i2 := by
  rintro ⟨i, h1, h2, ⟨t, on, rd, b, hi⟩, j, q, r, ha⟩
  exact ⟨i, h1, h2, ⟨t, on, rd, b, by rw [push_lt (by omega)]; exact hi⟩, j, q, r,
    (answers_push hs).mpr ha⟩

theorem queryAt_some {l : Lookup} {j : Nat} {on : Transport} {qs qd : Endpoint} {q : Message}
    (h : l.queryAt j = some (on, qs, qd, q)) :
    ∃ t b, l.log[j]? = some (.sent t on qs qd b) ∧ decode b = .ok q := by
  unfold Lookup.queryAt at h
  split at h
  · rename_i t on' src dst b hj
    split at h
    · rename_i q' hd
      cases h
      exact ⟨t, b, hj, hd⟩
    · cases h
  · cases h

theorem exists_sent_of_pos {l : Lookup} (h : 0 < l.transmissions) :
    ∃ (j t : Nat) (on : Transport) (qs qd : Endpoint) (bj : Bytes),
      l.log[j]? = some (Event.sent t on qs qd bj) := by
  unfold Lookup.transmissions at h
  have hne : (l.log.filter Event.isSent) ≠ [] := List.ne_nil_of_length_pos h
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have ⟨hmem, his⟩ := List.mem_filter.mp he
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  cases h' : e with
  | sent t on qs qd bj =>
    refine ⟨j, t, on, qs, qd, bj, ?_⟩
    rw [List.getElem?_eq_getElem hj, hget, h']
  | received => rw [h'] at his; cases his

/-- Never stuck, the step: given any earlier sent event in `l` (either from a
truncated reply or from an unexhausted lookup), with work left, the resolver
can send the query again over a new TCP connection at `maxTime l`, keeping
every rule of `PrefixOk`. -/
theorem step_tcp_ok {p : Requestor} {l : Lookup} (h : PrefixOk p l)
    {j t0 : Nat} {on0 : Transport} {qs qd : Endpoint} {bj : Bytes}
    (hj : l.log[j]? = some (Event.sent t0 on0 qs qd bj))
    (hw : l.transmissions + l.otherWork < p.limits.work) :
    ∃ e, e.isSent = true ∧ PrefixOk p (push l e) := by
  obtain ⟨hs, hpw, hmin, hto, hbo, hudp, hexcl, hunp, hu, hres, hc, hn, hcach, -, hr, htc⟩ := h
  obtain ⟨q', he, hqs, hqq, hqa, hqp, hnu, -, -⟩ := hs j t0 on0 qs qd bj hj
  have he' := he
  obtain ⟨⟨qdec, hdj, _⟩, -, -⟩ := he'
  let c := maxConn l + 1
  let e : Event := .sent (maxTime l) (.tcp c) qs qd bj
  refine ⟨e, rfl, ?_, ?_, hmin, hto, hbo, ?_, hexcl, hunp, hu, hres, hc, hn, hcach, ?_, ?_, ?_⟩
  · intro k t' on' src dst b hk
    rcases Nat.lt_trichotomy k l.log.length with hlt | rfl | hgt
    · rw [push_lt hlt] at hk
      exact hs k t' on' src dst b hk
    · rw [push_len] at hk
      simp only [e, Option.some.injEq, Event.sent.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hk
      exact ⟨q', he, hqs, hqq, hqa, hqp, hnu, fun _ h => (by cases h), fun h => (by cases h)⟩
    · rw [push_gt hgt] at hk
      cases hk
  · rw [push, List.pairwise_append]
    exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
      simp at hy; subst hy; exact time_le_maxTime hx⟩
  · intro dst k t1 t2 h1 h2 hno
    rw [udpSendTimes_push_tcp] at h1 h2
    refine hudp dst k t1 t2 h1 h2 fun i1 i2 hi1 hi2 hr => ?_
    have hl := udpSendsAt_lt hi2
    rw [← udpSendsAt_push_tcp l (maxTime l) c qs dst qd bj] at hi1 hi2
    exact hno i1 i2 hi1 hi2 (repliedBetween_push rfl hl hr)
  · show (push l e).transmissions + l.otherWork ≤ p.limits.work
    rw [transmissions_push rfl]
    omega
  · intro on' dst qn
    dsimp only [e]
    by_cases hcd : Transport.tcp c = on' ∧ qd = dst
    · obtain ⟨rfl, rfl⟩ := hcd
      have hle := sendsTo_push_le l (maxTime l) (.tcp c) (.tcp c) qs qd qd bj qn
      rw [sendsTo_fresh] at hle
      have := p.limits.severalRetries
      simp at hle
      omega
    · have hle := sendsTo_push_le l (maxTime l) on' (.tcp c) qs dst qd bj qn
      have hne : ¬ (Transport.tcp c = on' ∧ qd = dst) := hcd
      simp [hne] at hle
      exact Nat.le_trans hle (hr on' dst qn)
  · intro i' j' q1 r1 on' qs' qd' n ha' htr' hq' hrq'
    have ha0 := (answers_push rfl).mp ha'
    have hi' : i' < l.log.length := by
      obtain ⟨_, _, _, _, _, _, _, hr', _⟩ := ha0
      exact Satisfiable.replyAt_lt hr'
    rw [queryAt_push (Nat.lt_trans ha0.1 hi')] at hq'
    rw [requeryLimit_push hi'] at hrq'
    cases hold : l.requeryLimit i' with
    | some n0 =>
      rw [hold] at hrq'
      simp only [Option.some_or, Option.some.injEq] at hrq'
      subst hrq'
      exact htc i' j' q1 r1 on' qs' qd' n0 ha0 htr' hq' hold
    | none =>
      have hql : (push l e).queryAt l.log.length = some (.tcp c, qs, qd, qdec) := by
        unfold Lookup.queryAt
        rw [push_len]
        simp [e, hdj]
      rw [hold, hql] at hrq'
      simp only [Option.none_or, Option.map_some, Option.some.injEq] at hrq'
      subst hrq'
      exact Nat.lt_or_eq_of_le (channelLimit_le on' q1)

/-- Never stuck: a lookup in progress can always either end now with a soft
error (when no truncated reply is owed a larger query and retries or work are
exhausted), or send another query that keeps every rule. -/
theorem never_stuck {p : Requestor} {l : Lookup} (h : PrefixOk p l) :
    LookupOk p (finish l) ∨ ∃ e, e.isSent = true ∧ PrefixOk p (push l e) := by
  by_cases hw : l.transmissions + l.otherWork = p.limits.work
  · exact Or.inl (finish_ok h (Or.inr (Or.inl hw)) (fun _ => Or.inl hw))
  · have hlt : l.transmissions + l.otherWork < p.limits.work :=
      Nat.lt_of_le_of_ne h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw
    by_cases hpos : 0 < l.transmissions
    · obtain ⟨j, t0, on0, qs, qd, bj, hj⟩ := exists_sent_of_pos hpos
      exact Or.inr (step_tcp_ok h hj hlt)
    · have hnp : ¬ Pending p l := by
        rintro ⟨i, j, q, r, on, qs, qd, -, -, hq, -⟩
        obtain ⟨t0, b0, hj, -⟩ := queryAt_some hq
        have hmem : Event.sent t0 on qs qd b0 ∈ l.log := List.mem_of_getElem? hj
        have h1 : 0 < l.transmissions := by
          unfold Lookup.transmissions
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, rfl⟩)
        exact hpos h1
      exact Or.inl (finish_ok h (Or.inl hnp) (fun h1 => absurd h1 hpos))

/-- Liveness ("an implementation MUST give up and
return a soft error to the application", RFC 1123 6.1.3.3 (2); RFC 1035 7.1: the work counter
ends every request): every lookup in progress ends, keeping every rule,
after at most as many more transmissions as its work limit leaves. -/
theorem terminates {p : Requestor} {l : Lookup} (h : PrefixOk p l) :
    ∃ extra : List Event, (∀ e ∈ extra, e.isSent = true) ∧
      extra.length ≤ p.limits.work - (l.transmissions + l.otherWork) ∧
      LookupOk p (finish { l with log := l.log ++ extra }) := by
  generalize hk : p.limits.work - (l.transmissions + l.otherWork) = k
  induction k generalizing l with
  | zero =>
    rcases never_stuck h with hf | ⟨e, hs, hp⟩
    · exact ⟨[], by simp, by simp, by simpa using hf⟩
    · have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [transmissions_push hs] at this
      have ho : (push l e).otherWork = l.otherWork := rfl
      omega
  | succ k ih =>
    rcases never_stuck h with hf | ⟨e, hs, hp⟩
    · exact ⟨[], by simp, by simp, by simpa using hf⟩
    · have hk' : p.limits.work - ((push l e).transmissions + (push l e).otherWork) = k := by
        rw [transmissions_push hs]
        show p.limits.work - (l.transmissions + 1 + l.otherWork) = k
        omega
      obtain ⟨extra, hall, hlen, hok⟩ := ih hp hk'
      refine ⟨e :: extra, ?_, by simp; omega, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · exact hall x hx
      · simpa [push, List.append_assoc] using hok

/-! ### The premises can hold -/

open Satisfiable in
/-- The lookup to the dead server after its first transmission. -/
def deadPrefix : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40003) server2 (b q9)], none, none, 1030, ([e1], [e1]), ([n1], [n1]),
    0, [server, server2], none, 0, false⟩

open Satisfiable in
/-- The `big.ex.` lookup just after the truncated UDP reply. -/
def tcPrefix : Lookup :=
  ⟨bigQ, [.sent 1020 .udp (client 40002) server (b q5),
      .received 1020 .udp server (client 40002) (b r5)],
    none, none, 1020, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩

open Satisfiable in
theorem deadPrefix_ok : PrefixOk requestor deadPrefix := by
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [deadPrefix, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by by_cases h : server2 = dst <;> simp only [server2] at h <;> simp [deadPrefix, Lookup.udpSendTimes, List.filterMap, h]) dst k t1 t2 h1 h2,
    hexcl, hunp, rfl, rfl, rfl, rfl, fun h => (by cases h), by decide,
    fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide), ?_⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [deadPrefix] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact sendOk_of enc_q9 qsr_q9 rfl (by decide) (Or.inr (by decide)) (by decide)
      (fun _ => Or.inl (by decide +kernel))
  · intro i j q r on qs qd n ha
    have := answers_table (n := 1) (t := fun _ _ => none) (by decide) (by decide +kernel) ha
    cases this

open Satisfiable in
theorem tcPrefix_ok : PrefixOk requestor tcPrefix ∧ Pending requestor tcPrefix := by
  have tab : ∀ i < 2, ∀ j < 2, answersB true tcPrefix i j =
      if i = 1 ∧ j = 0 then some (q5, r5) else none := by decide +kernel
  have hrq : tcPrefix.requeryLimit 1 = none := by decide +kernel
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨⟨?_, by simp [tcPrefix, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by by_cases h : server = dst <;> simp only [server] at h <;> simp [tcPrefix, Lookup.udpSendTimes, List.filterMap, h]) dst k t1 t2 h1 h2,
    hexcl, hunp, rfl, rfl, rfl, rfl, fun h => (by cases h), by decide,
    fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide), ?_⟩,
    ⟨1, 0, q5, r5, .udp, client 40002, server, answers_of (by
      show answersB true tcPrefix 1 0 = _
      rw [tab 1 (by decide) 0 (by decide)]; rfl), rfl, by decide +kernel, hrq, by decide⟩⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [tcPrefix] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact sendOk_of enc_q5 qsr_q5 rfl (by decide) (Or.inr (by decide)) (by decide)
      (fun _ => Or.inl (by decide +kernel))
  · intro i j q r on qs qd n ha _ _ hn
    have := answers_table (n := 2) (by decide) tab ha
    split at this
    · rename_i hij
      obtain ⟨rfl, -⟩ := hij
      rw [show tcPrefix.requeryLimit 1 = some n from hn] at hrq
      cases hrq
    · cases this

#print axioms tcp_drains
#print axioms every_frame_delivered
#print axioms never_stuck
#print axioms terminates

end Dns.Liveness
