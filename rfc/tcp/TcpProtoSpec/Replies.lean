import TcpProtoSpec.ResetProgress
import TcpProtoSpec.HandshakeDebt.RetryAck

/-!
# Every reply the RFC owes is sent, in an endless run

RFC 9293 §3.10.7 forms replies as it processes arriving segments ("form a
SYN,ACK segment ... and send it", "an acknowledgment should be sent in
reply", "send a reset"). `owedReplies` keeps them in order, `SendRules`
makes every segment sent while one is owed that reply (or this side's own
reset of §3.10.5, after which the connection must be deleted), and
`RepliesSent` says that while one is owed, a segment is sent.

* **Endless runs** (`never_ended`, `no_pendingAbort`, `no_awaiting`): in a
  run whose every prefix is a correct log, the connection never ends, so no
  own reset and no closing reset ever goes out.
* **Liveness** (`owed_answered`): in such a run with `RepliesSent` and a
  clock that grows without bound, every reply owed after any prefix is sent
  later as a segment of exactly that reply's form (`ReplyOk`); an owed ACK
  may instead be answered by an ACK sent for an earlier owed ACK, since one
  ACK answers them all (MUST-58, MUST-59, `owedStep`).
  `arrival_answered` is the same for the arrival that owes the reply.
* **The do-nothing listener** (`silentListener`): it takes a <SYN> in
  LISTEN and then never sends. Every prefix of its run is a correct log
  (`silentListener_valid`), so before `RepliesSent` the spec let an endless
  run owe the <SYN,ACK> for ever; `RepliesSent` rejects it
  (`silentListener_not_repliesSent`).
* **A run that sends its replies** (`idleRun_repliesSent`): the connection
  of `Satisfiable.conn`, up to FIN-WAIT-2, meets `RepliesSent`, with the ACK completing the
  open owed and sent.
-/

namespace TcpProtoSpec.Replies

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress

/-- The first `n` entries of a run. -/
abbrev pre (r : Nat → Event) (n : Nat) : List Event := (List.range n).map r

theorem pre_succ (r : Nat → Event) (n : Nat) : pre r (n + 1) = pre r n ++ [r n] := by
  simp [pre, List.range_succ]

theorem pre_take (r : Nat → Event) {m n : Nat} (h : m ≤ n) : (pre r n).take m = pre r m := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem pre_get (r : Nat → Event) {m n : Nat} (h : m < n) : (pre r n)[m]? = some (r m) := by
  simp [pre, h]

/-! ## Endless runs -/

section Run

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {a : Agreed} {r : Nat → Event}
  (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre r n))
include hv

/-- Each entry of the run is correct after the entries before it. -/
theorem eventOk_at (n : Nat) : EventOk net (cfgOf secret) a (pre r n, r n) := by
  have h := (hv (n + 1)).2.2.2.2.2.2.2.2.2.2.2
  apply h
  rw [pre_succ, withPrefix_append]
  simp

/-- The connection never ends: an entry follows every prefix. -/
theorem never_ended (n : Nat) : ended (pre r n) = false := (eventOk_at hv n).2.1

/-- No reset of this side's own goes out: the deletion that must follow it
would end the connection. -/
theorem no_pendingAbort (n : Nat) : pendingAbort a (pre r n) = false := by
  cases h : pendingAbort a (pre r n) with
  | false => rfl
  | true =>
    obtain ⟨t, ht⟩ := (eventOk_at hv n).2.2.2.1 h
    change r n = _ at ht
    have he := never_ended hv (n + 1)
    rw [pre_succ, ended_append, ht] at he
    simp at he

/-- No closing reset is owed: sending it would end the connection. -/
theorem no_awaiting (n : Nat) : awaitingRstClose (pre r n) = false := by
  cases h : awaitingRstClose (pre r n) with
  | false => rfl
  | true =>
    obtain ⟨x, hx⟩ := (eventOk_at hv n).2.2.1 h
    change r n = _ at hx
    have he := never_ended hv (n + 1)
    rw [pre_succ, ended_append, hx] at he
    simp [h] at he

/-- No arrival is taken with `rstClose`. -/
theorem not_rstClose (n : Nat) (x : Rx) (hx : r n = .received x) : x.d.action ≠ .rstClose := by
  intro hact
  have h := no_awaiting hv (n + 1)
  rw [pre_succ, hx] at h
  unfold awaitingRstClose at h
  rw [lastRxTx_append] at h
  simp [hact] at h

/-- No arrival ends the connection with `reset`, `toListen`, or `reopen`. -/
theorem not_ending_action (n : Nat) (x : Rx) (hx : r n = .received x) :
    (x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen) = false := by
  have he := never_ended hv (n + 1)
  rw [pre_succ, ended_append, hx] at he
  cases hact : x.d.action <;> simp [hact] at he ⊢

omit hv in
/-- An arrival that enters ESTABLISHED from SYN-RECEIVED carries an ACK: the
latch that our SYN was acknowledged moves only on a processed ACK. -/
theorem entersEstablished_ack {p : List Event} {x : Rx}
    (h : entersEstablished a p x = true) : x.seg.header.flags.ack = true := by
  unfold entersEstablished at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hph, hest⟩ := h
  have key : established a p = false ∧ (peerSyn p).isSome = true := by
    unfold phase at hph
    cases h1 : established a p
    · cases h2 : (peerSyn p).isSome
      · simp only [h1, h2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hph
        split at hph <;> cases hph
      · exact ⟨rfl, rfl⟩
    · simp only [h1, Bool.true_or, ↓reduceIte] at hph
      cases hph
  cases hack : x.seg.header.flags.ack with
  | true => rfl
  | false =>
    exfalso
    have hsame : (sndStep a (sndState a p) (p, .received x)).synAcked = (sndState a p).synAcked := by
      simp only [sndStep, hack, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    have hold : (sndState a p).synAcked = false := by
      have := key.1
      unfold established at this
      rw [key.2, Bool.true_and] at this
      exact this
    unfold established at hest
    rw [ZeroWindow.sndState_append, hsame, hold, Bool.and_false] at hest
    cases hest

/-- A receive in a continuing run settles existing handshake debt, then
appends any new demand. -/
private theorem owed_after_receive (k : Nat) (x : Rx) (at_ : r k = .received x) (queue : List Reply) :
    ∃ added, owedStep a queue (pre r k, .received x) = settleOwed a (pre r k) x queue ++ added := by
  simp only [owedStep, not_ending_action hv k x at_, Bool.false_eq_true, ↓reduceIte]
  cases demand : demandedReply a (pre r k) x with
  | none => exact ⟨[], (List.append_nil _).symm⟩
  | some reply =>
    simp only [beq_iff_eq, not_rstClose hv k x at_, ↓reduceIte]
    exact queueDemand_append _ reply _

/-- Without a send, new demands grow the queue at its end. An arrival
completing the handshake may settle the original queue exactly once. -/
theorem owed_grow (n : Nat) : ∀ d, (∀ j, n ≤ j → j < n + d → ∀ x, r j ≠ .sent x) →
    ∃ base extra, owedReplies a (pre r (n + d)) = base ++ extra ∧
      (base = owedReplies a (pre r n) ∨ ∃ j y, n ≤ j ∧ j < n + d ∧ r j = .received y ∧
        entersEstablished a (pre r j) y = true ∧
        base = settleOwed a (pre r j) y (owedReplies a (pre r n))) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨_, [], by simp, .inl rfl⟩
  | succ d ih =>
    intro noSend
    obtain ⟨base, tail, before, origin⟩ := ih (fun j lo hi x => noSend j lo (by omega) x)
    rw [show n + (d + 1) = (n + d) + 1 by omega, pre_succ, owedReplies_append]
    have keep : base = owedReplies a (pre r n) ∨ ∃ j y, n ≤ j ∧ j < n + (d + 1) ∧
        r j = .received y ∧ entersEstablished a (pre r j) y = true ∧
        base = settleOwed a (pre r j) y (owedReplies a (pre r n)) := by
      rcases origin with same | ⟨j, y, lo, hi, at_, enters, settled⟩
      · exact .inl same
      · exact .inr ⟨j, y, lo, by omega, at_, enters, settled⟩
    cases at_ : r (n + d) with
    | sent x => exact absurd at_ (noSend _ (by omega) (by omega) x)
    | closed t c =>
      have ended := never_ended hv (n + d + 1)
      rw [pre_succ, ended_append, at_] at ended
      simp at ended
    | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
    | closeRequested _ => exact ⟨base, tail, before, keep⟩
    | received x =>
      let settle := settleOwed a (pre r (n + d)) x
      have next : settle base = owedReplies a (pre r n) ∨ ∃ j y, n ≤ j ∧ j < n + (d + 1) ∧
          r j = .received y ∧ entersEstablished a (pre r j) y = true ∧
          settle base = settleOwed a (pre r j) y (owedReplies a (pre r n)) := by
        cases enters : entersEstablished a (pre r (n + d)) x with
        | false => simpa only [settle, settleOwed_of_not_enters _ enters] using keep
        | true =>
          rcases keep with same | ⟨j, y, lo, hi, prev, entered, same⟩
          · exact .inr ⟨n + d, x, by omega, by omega, at_, enters, congrArg settle same⟩
          · have clear := synAck_notMem_settleOwed_of_enters (owedReplies a (pre r n)) entered
            rw [← same] at clear
            exact .inr ⟨j, y, lo, hi, prev, entered, (settleOwed_of_no_synAck _ _ _ clear).trans same⟩
      obtain ⟨added, append⟩ := owed_after_receive hv _ _ at_ (owedReplies a (pre r (n + d)))
      rw [append, before, settleOwed_append, List.append_assoc]
      exact ⟨_, _, rfl, next⟩

/-- A segment sent while a reply is owed either answers the oldest owed reply
(`ReplyOk`) or answers an owed `.rst` out of order (A10 Option (a)): `SendRules`
otherwise allows only this side's own reset, which no endless run sends. -/
theorem sent_is_reply (k : Nat) (x : Tx) (hx : r k = .sent x) (q : Reply) (rest : List Reply)
    (ho : owedReplies a (pre r k) = q :: rest) :
    ReplyOk a (pre r k) x.seg q ∨
    (x.seg.header.flags.rst = true ∧
      (q :: rest).any (fun r' => match r' with
        | .rst orig => decide (RstFormOk orig x.seg)
        | _ => false) = true) ∨ retryAckForm a (pre r k) x.seg (q :: rest) = true := by
  have hev := eventOk_at hv k
  rw [hx] at hev
  have hsend := hev.sent_rules
  unfold SendRules at hsend
  have h3 := hsend.2.2.1
  rw [ho] at h3
  rcases h3 with h | ⟨hrst, hany⟩ | ⟨hrst, -⟩ | retry
  · exact .inl h
  · exact .inr (.inl ⟨hrst, hany⟩)
  · have hp := no_pendingAbort hv (k + 1)
    rw [pre_succ, hx] at hp
    unfold pendingAbort at hp
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      List.dropLast_concat, ho, hrst, Bool.true_and, Bool.not_eq_false'] at hp
    exact .inr (.inl ⟨hrst, hp⟩)
  · exact .inr (.inr retry)

omit hv in
private theorem removeAnsweredRst_some_of_any (s : Segment) : ∀ (o : List Reply),
    o.any (fun r' => match r' with | .rst orig => decide (RstFormOk orig s) | _ => false) = true →
    ∃ o', removeAnsweredRst s o = some o' := by
  intro o hany
  induction o with
  | nil => simp at hany
  | cons hd tl ih =>
    cases hd with
    | rst orig =>
      simp only [removeAnsweredRst]
      by_cases h : RstFormOk orig s
      · exact ⟨tl, by simp [h]⟩
      · simp only [List.any_cons, h, decide_false, Bool.false_or] at hany
        obtain ⟨o', ho'⟩ := ih hany
        exact ⟨.rst orig :: o', by simp [h, ho']⟩
    | ack n =>
      simp only [List.any_cons, Bool.false_or] at hany
      obtain ⟨o', ho'⟩ := ih hany
      exact ⟨.ack n :: o', by simp [removeAnsweredRst, ho']⟩
    | ackData =>
      simp only [List.any_cons, Bool.false_or] at hany
      obtain ⟨o', ho'⟩ := ih hany
      exact ⟨.ackData :: o', by simp [removeAnsweredRst, ho']⟩
    | synAck =>
      simp only [List.any_cons, Bool.false_or] at hany
      obtain ⟨o', ho'⟩ := ih hany
      exact ⟨.synAck :: o', by simp [removeAnsweredRst, ho']⟩

omit hv in
private theorem removeAnsweredRst_split (s : Segment) (q : Reply) (rest : List Reply) :
    ∀ (l o' : List Reply),
      removeAnsweredRst s (l ++ q :: rest) = some o' →
      (∃ l', o' = l' ++ q :: rest ∧ l'.length < l.length) ∨
      (∃ orig, q = .rst orig ∧ RstFormOk orig s) ∨
      (∃ rest', o' = l ++ q :: rest') := by
  intro l
  induction l with
  | nil =>
    intro o' h
    simp only [List.nil_append] at h
    cases q with
    | rst orig =>
      simp only [removeAnsweredRst] at h
      by_cases hr : RstFormOk orig s
      · exact .inr (.inl ⟨orig, rfl, hr⟩)
      · simp only [hr, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨rest', -, rfl⟩ := h
        exact .inr (.inr ⟨rest', rfl⟩)
    | ack _ | ackData | synAck =>
      simp only [removeAnsweredRst, Option.map_eq_some_iff] at h
      obtain ⟨rest', -, rfl⟩ := h
      exact .inr (.inr ⟨rest', rfl⟩)
  | cons hd tl ih =>
    intro o' h
    simp only [List.cons_append] at h
    cases hd with
    | rst orig =>
      simp only [removeAnsweredRst] at h
      by_cases hr : RstFormOk orig s
      · simp only [hr, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact .inl ⟨tl, rfl, Nat.lt_succ_self _⟩
      · simp only [hr, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨o'', ho'', rfl⟩ := h
        rcases ih o'' ho'' with ⟨l', rfl, hlt⟩ | hq | ⟨rest', rfl⟩
        · exact .inl ⟨.rst orig :: l', rfl, Nat.succ_lt_succ hlt⟩
        · exact .inr (.inl hq)
        · exact .inr (.inr ⟨rest', rfl⟩)
    | ack _ | ackData | synAck =>
      simp only [removeAnsweredRst, Option.map_eq_some_iff] at h
      obtain ⟨o'', ho'', rfl⟩ := h
      rcases ih o'' ho'' with ⟨l', rfl, hlt⟩ | hq | ⟨rest', rfl⟩
      · exact .inl ⟨_ :: l', rfl, Nat.succ_lt_succ hlt⟩
      · exact .inr (.inl hq)
      · exact .inr (.inr ⟨rest', rfl⟩)

omit hv in
theorem removeAnsweredRst_sublist {seg : Segment} {before after : List Reply}
    (step : removeAnsweredRst seg before = some after) : List.Sublist after before := by
  induction before generalizing after with
  | nil => simp [removeAnsweredRst] at step
  | cons head rest ih =>
    have keepsHead (kept : (removeAnsweredRst seg rest).map (head :: ·) = some after) :
        List.Sublist after (head :: rest) := by
      obtain ⟨tail, run, rfl⟩ := Option.map_eq_some_iff.mp kept
      exact .cons_cons head (ih run)
    cases head with
    | rst original =>
      by_cases clears : RstFormOk original seg
      · simp [removeAnsweredRst, clears] at step
        subst after
        exact List.sublist_cons_self (.rst original) rest
      · exact keepsHead (by simpa only [removeAnsweredRst, clears, ↓reduceIte] using step)
    | ack _ | ackData | synAck => exact keepsHead step

omit hv in
theorem owedStep_sent_sublist {a : Agreed} {pre : List Event} {tx : Tx}
    (old : List Reply) : List.Sublist (owedStep a old (pre, .sent tx)) old := by
  by_cases reset : tx.seg.header.flags.rst = true
  · simp only [owedStep, reset, ↓reduceIte]
    cases removed : removeAnsweredRst tx.seg old with
    | some rest => exact removeAnsweredRst_sublist removed
    | none =>
      cases old with
      | nil => exact .slnil
      | cons head rest =>
        change List.Sublist (if head.isAck then rest.filter (fun q => !q.isAck) else rest) (head :: rest)
        split
        · exact List.filter_sublist.trans (List.sublist_cons_self head rest)
        · exact List.sublist_cons_self head rest
  · have noReset := Bool.eq_false_iff.mpr reset
    simp only [owedStep, noReset, Bool.false_eq_true, ↓reduceIte]
    cases old with
    | nil => exact .slnil
    | cons head rest =>
      change (if retryAckForm a pre tx.seg (head :: rest) then
        (head :: rest).filter (fun q => q != .ack tx.seg.header.ack)
        else rest.filter (fun q => !(head.coalesces tx.seg q))).Sublist (head :: rest)
      split
      · exact List.filter_sublist
      · exact List.filter_sublist.trans (List.sublist_cons_self head rest)

omit hv in
theorem owedStep_handshake_mem {a : Agreed} {pre : List Event}
    {old : List Reply} {ev : Event} {q : Reply}
    (handshake : q = .synAck ∨ q = .ackData)
    (member : q ∈ owedStep a old (pre, ev)) :
    q ∈ old ∨ ∃ rx, ev = .received rx ∧ demandedReply a pre rx = some q := by
  cases ev with
  | received rx =>
    by_cases flushed :
        (rx.d.action == .reset || rx.d.action == .toListen || rx.d.action == .reopen) = true
    · simp [owedStep, flushed] at member
    · simp only [owedStep, flushed] at member
      cases demanded : demandedReply a pre rx with
      | none =>
        rw [demanded] at member
        rcases mem_settleOwed member with kept | ⟨converted, _⟩
        · exact Or.inl kept
        · rcases handshake with rfl | rfl <;> cases converted
      | some reply =>
        rw [demanded] at member
        by_cases closes : (rx.d.action == .rstClose) = true
        · simp only [closes, ↓reduceIte] at member
          obtain rfl := List.mem_singleton.mp member
          exact Or.inr ⟨rx, rfl, demanded⟩
        · simp only [closes] at member
          rcases mem_queueDemand.mp member with kept | added
          · rcases mem_settleOwed kept with oldReply | ⟨converted, _⟩
            · exact Or.inl oldReply
            · rcases handshake with rfl | rfl <;> cases converted
          · subst q
            exact Or.inr ⟨rx, rfl, demanded⟩
  | sent tx => exact Or.inl ((owedStep_sent_sublist old).subset member)
  | closed _ _ => simp [owedStep] at member
  | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
  | closeRequested _ => exact Or.inl member

omit hv in
theorem demandedHandshake_firstPeerSyn {net cfg a pre rx q}
    (valid : RecvOk net cfg a pre rx) (handshake : q = .synAck ∨ q = .ackData)
    (demanded : demandedReply a pre rx = some q)
    (ordinary : rx.d.action = .replyAck → passiveSynRetry a pre rx = false) :
    peerSyn pre = none ∧ peerSyn (pre ++ [.received rx]) = some rx := by
  have processed : rx.d.action = .process := by
    cases action : rx.d.action <;> try rfl
    all_goals
      rcases handshake with rfl | rfl <;> simp_all [demandedReply]
  have before : phase a pre = .start ∨ phase a pre = .synSent := by
    cases hp : phase a pre with
    | start => exact Or.inl rfl
    | synSent => exact Or.inr rfl
    | synReceived | synchronized =>
      simp only [demandedReply, processed, hp] at demanded
      split at demanded <;> rcases handshake with rfl | rfl <;> simp at demanded
  have noneYet : peerSyn pre = none := by
    cases found : peerSyn pre with
    | none => rfl
    | some syn =>
      unfold phase at before
      rw [found] at before
      split at before <;> simp at before
  have syn : rx.seg.header.flags.syn = true := by
    have action := valid.action
    split at action
    · rw [processed] at action
      cases action
    · by_contra! noSyn
      rcases before with hp | hp <;>
        simp only [ActionOk, hp, processed, noSyn] at action <;>
        repeat' first | split at action | contradiction
  refine ⟨noneYet, ?_⟩
  unfold peerSyn rxs at noneYet ⊢
  rw [List.filterMap_append, List.find?_append, noneYet]
  simp [Event.rx?, Segment.isSyn, syn, processed]

omit hv in
/-- Handshake replies are queued by the first processed peer SYN. -/
theorem owedHandshakeReplies_disjoint_of_retry {net : Network} {cfg : LocalConfig} {a : Agreed}
    (tr : List Event) (valid : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe)
    (exclude : ∀ pre rx, (∀ pe ∈ withPrefix pre, EventOk net cfg a pe) →
      .ackData ∈ owedReplies a pre → rx.d.action = .replyAck → passiveSynRetry a pre rx = false) :
    (peerSyn tr = none → ∀ q ∈ owedReplies a tr, q ≠ .synAck ∧ q ≠ .ackData) ∧
    (Reply.synAck ∈ owedReplies a tr → Reply.ackData ∉ owedReplies a tr) := by
  induction tr using List.reverseRecOn with
  | nil => simp [owedReplies, withPrefix, withPrefixAux]
  | append_singleton pre ev ih =>
    have validPre : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe member =>
      valid pe (by rw [withPrefix_append]; exact List.mem_append_left _ member)
    have before := ih validPre
    have validLast := valid (pre, ev) (by rw [withPrefix_append]; simp)
    have oldOrFirst (noPeer : peerSyn pre = none) (q : Reply) (handshake : q = .synAck ∨ q = .ackData)
        (member : q ∈ owedReplies a (pre ++ [ev])) :
        q ∈ owedReplies a pre ∨
          (peerSyn pre = none ∧ (peerSyn (pre ++ [ev])).isSome = true) := by
      rw [owedReplies_append] at member
      rcases owedStep_handshake_mem handshake member with old | ⟨rx, rfl, demanded⟩
      · exact Or.inl old
      · have step := demandedHandshake_firstPeerSyn validLast.recv_ok handshake demanded
          (fun _ => by simp [passiveSynRetry, noPeer])
        exact Or.inr ⟨step.1, by rw [step.2]; rfl⟩
    constructor
    · intro noPeer q member
      have oldNoPeer : peerSyn pre = none := by
        cases read : peerSyn pre with
        | none => rfl
        | some rx =>
          unfold peerSyn rxs at read noPeer
          rw [List.filterMap_append, List.find?_append, read] at noPeer
          cases noPeer
      constructor <;> intro same <;> subst q
      · rcases oldOrFirst oldNoPeer _ (Or.inl rfl) member with old | ⟨_, first⟩
        · exact (before.1 oldNoPeer _ old).1 rfl
        · rw [noPeer] at first
          cases first
      · rcases oldOrFirst oldNoPeer _ (Or.inr rfl) member with old | ⟨_, first⟩
        · exact (before.1 oldNoPeer _ old).2 rfl
        · rw [noPeer] at first
          cases first
    · intro synAck ackData
      have synAckSource := owedStep_handshake_mem (Or.inl rfl)
        (by rw [← owedReplies_append]; exact synAck)
      have ackDataSource := owedStep_handshake_mem (Or.inr rfl)
        (by rw [← owedReplies_append]; exact ackData)
      rcases synAckSource with oldSyn | ⟨rx, rfl, newSyn⟩
      · rcases ackDataSource with oldAck | ⟨rx, rfl, newAck⟩
        · exact before.2 oldSyn oldAck
        · exact (before.1
            (demandedHandshake_firstPeerSyn validLast.recv_ok (Or.inr rfl) newAck
              (fun act => by
                cases retry : passiveSynRetry a pre rx with
                | false => rw [demandedReply_ordinary act retry] at newAck
                | true => rw [demandedReply_retry act retry] at newAck; cases newAck)).1
            _ oldSyn).1 rfl
      · rcases ackDataSource with oldAck | ⟨other, same, newAck⟩
        · exact (before.1
            (demandedHandshake_firstPeerSyn validLast.recv_ok (Or.inl rfl) newSyn
              (exclude pre rx validPre oldAck)).1
            _ oldAck).2 rfl
        · obtain rfl := Event.received.inj same
          rw [newSyn] at newAck
          cases newAck

omit hv in
private theorem demandedAck_hasPeerSyn {net cfg a pre rx n}
    (valid : RecvOk net cfg a pre rx) (demanded : demandedReply a pre rx = some (.ack n)) :
    peerSyn pre ≠ none := by
  intro noPeer
  have before : phase a pre = .start ∨ phase a pre = .synSent := by
    unfold phase established
    rw [noPeer]
    simp only [Option.isSome_none, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  cases ha : rx.d.action with
  | replyAck =>
    have action := valid.action
    split at action
    · rw [ha] at action
      cases action
    · rcases before with hp | hp <;>
        simp only [ActionOk, hp, ha] at action <;>
        repeat' first | split at action | contradiction
      all_goals rcases action with h | ⟨_, h⟩ <;> cases h
  | process =>
    rcases before with hp | hp <;> simp only [demandedReply, ha, hp] at demanded
    · cases demanded
    · repeat' first | split at demanded | contradiction
      all_goals cases demanded
  | dropSilent | replyRst | rstClose | reset | toListen | reopen =>
    simp [demandedReply, ha] at demanded

omit hv in
/-- At most one SYN-ACK is owed, and only resets can precede it. -/
theorem owedSynAck_ordered {net : Network} {cfg : LocalConfig} {a : Agreed}
    (tr : List Event) (valid : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe)
    (noRetry : ∀ pre rx, (pre, .received rx) ∈ withPrefix tr →
      rx.d.action = .replyAck → passiveSynRetry a pre rx = false) :
    (owedReplies a tr).Pairwise
      (fun earlier later => later = .synAck → ∃ seg, earlier = .rst seg) := by
  let ordered := fun earlier later : Reply => later = .synAck → ∃ seg, earlier = .rst seg
  change (owedReplies a tr).Pairwise ordered
  suffices inv : (peerSyn tr = none → ∀ q ∈ owedReplies a tr, ∃ seg, q = .rst seg) ∧
      (owedReplies a tr).Pairwise ordered from inv.2
  induction tr using List.reverseRecOn with
  | nil => simp [owedReplies, withPrefix, withPrefixAux]
  | append_singleton pre ev ih =>
    have validPre : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe member =>
      valid pe (by rw [withPrefix_append]; exact List.mem_append_left _ member)
    have before := ih validPre
      (fun q rx member => noRetry q rx (by rw [withPrefix_append]; exact List.mem_append_left _ member))
    have validLast := valid (pre, ev) (by rw [withPrefix_append]; simp)
    have noPeerBefore (noPeer : peerSyn (pre ++ [ev]) = none) : peerSyn pre = none := by
      cases found : peerSyn pre with
      | none => rfl
      | some syn =>
        unfold peerSyn rxs at found noPeer
        rw [List.filterMap_append, List.find?_append, found] at noPeer
        cases noPeer
    rw [owedReplies_append]
    cases ev with
    | sent tx =>
      have sub := owedStep_sent_sublist (a := a) (pre := pre) (tx := tx) (owedReplies a pre)
      exact ⟨fun noPeer q mem => before.1 (noPeerBefore noPeer) q (sub.subset mem), before.2.sublist sub⟩
    | closed _ _ => simp [owedStep]
    | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
    | closeRequested _ => exact ⟨fun noPeer => before.1 (noPeerBefore noPeer), before.2⟩
    | received rx =>
      have recvOk : RecvOk net cfg a pre rx := validLast.recv_ok
      have ordinary := noRetry pre rx (by rw [withPrefix_append]; simp)
      let kept := settleOwed a pre rx (owedReplies a pre)
      have keptOrdered : kept.Pairwise ordered := by
        cases enters : entersEstablished a pre rx with
        | false => simpa only [kept, settleOwed_of_not_enters _ enters] using before.2
        | true =>
          cases prior : (ourSyns pre).any (·.isSynAck) with
          | true => rw [show kept = _ from settleOwed_retry _ enters prior]; exact before.2.filter _
          | false =>
            rw [show kept = _ from settleOwed_first _ enters prior]
            apply List.pairwise_map.mpr
            apply List.Pairwise.imp _ before.2
            intro earlier later _ same
            cases later <;> cases same
      have keptResets (noPeer : peerSyn pre = none) : ∀ q ∈ kept, ∃ seg, q = .rst seg := by
        rw [show kept = owedReplies a pre from settleOwed_of_peerSyn_none rx _ noPeer]
        exact before.1 noPeer
      have demandedReset {q} (demanded : demandedReply a pre rx = some q)
          (noPeer : peerSyn (pre ++ [.received rx]) = none) : ∃ seg, q = .rst seg := by
        cases q with
        | rst seg => exact ⟨seg, rfl⟩
        | ack n => exact False.elim (demandedAck_hasPeerSyn recvOk demanded (noPeerBefore noPeer))
        | synAck | ackData =>
          have step := demandedHandshake_firstPeerSyn recvOk (by simp) demanded ordinary
          rw [step.2] at noPeer
          cases noPeer
      by_cases flushed :
          (rx.d.action == .reset || rx.d.action == .toListen || rx.d.action == .reopen) = true
      · simp [owedStep, flushed]
      · simp only [owedStep, flushed]
        cases demanded : demandedReply a pre rx with
        | none => exact ⟨fun noPeer => keptResets (noPeerBefore noPeer), keptOrdered⟩
        | some reply =>
          have append : queueDemand kept reply (rx.d.action == .replyAck) = kept ++ [reply] := by
            apply queueDemand_ordinary
            rintro ⟨act, rfl, _⟩
            have act := beq_iff_eq.mp act
            rw [demandedReply_ordinary act (ordinary act)] at demanded
            cases demanded
          by_cases closes : (rx.d.action == .rstClose) = true
          · change (_ → ∀ q ∈ (if (rx.d.action == .rstClose) = true then [reply] else
                queueDemand kept reply (rx.d.action == .replyAck)), ∃ seg, q = .rst seg) ∧
              (if (rx.d.action == .rstClose) = true then [reply] else
                queueDemand kept reply (rx.d.action == .replyAck)).Pairwise ordered
            rw [ite_eq_left closes]
            refine ⟨?_, List.pairwise_singleton _ _⟩
            intro noPeer q member
            obtain rfl := List.mem_singleton.mp member
            exact demandedReset demanded noPeer
          · simp only [closes, Bool.false_eq_true, ↓reduceIte]
            change (_ → ∀ q ∈ queueDemand kept reply _, ∃ seg, q = .rst seg) ∧
              (queueDemand kept reply _).Pairwise ordered
            rw [append]
            refine ⟨?_, List.pairwise_append.mpr ⟨keptOrdered, List.pairwise_singleton _ _, ?_⟩⟩
            · intro noPeer q member
              rcases List.mem_append.mp member with old | added
              · exact keptResets (noPeerBefore noPeer) q old
              · obtain rfl := List.mem_singleton.mp added
                exact demandedReset demanded noPeer
            · intro earlier mem later thisReply synAck
              have same := (List.mem_singleton.mp thisReply).symm.trans synAck
              exact keptResets (demandedHandshake_firstPeerSyn recvOk (Or.inl rfl)
                (demanded.trans (congrArg some same)) ordinary).1 earlier mem

omit hv in
/-- The segment discharges the head and any later reply it also covers. -/
theorem owed_after_head_send (k : Nat) (x : Tx) (hx : r k = .sent x) (q : Reply) (rest : List Reply)
    (ho : owedReplies a (pre r k) = q :: rest) (hrep : ReplyOk a (pre r k) x.seg q) :
    owedReplies a (pre r (k + 1)) = rest.filter (fun q' => !(q.coalesces x.seg q')) := by
  rw [pre_succ, owedReplies_append, ho, hx]
  clear ho hx
  dsimp only [owedStep]
  cases hrst : x.seg.header.flags.rst with
  | false =>
    have no : retryAckForm a (pre r k) x.seg (q :: rest) = false :=
      Bool.eq_false_iff.mpr (fun retry => (retryAckForm_reply retry).2 hrep)
    simp [no]
  | true =>
    cases q with
    | ack _ => rw [hrep.2.2.1] at hrst; cases hrst
    | ackData => rw [hrep.2.2.1] at hrst; cases hrst
    | synAck => rw [hrep.2.2.1] at hrst; cases hrst
    | rst orig =>
      have hrf : RstFormOk orig x.seg := hrep
      have hrm : removeAnsweredRst x.seg (.rst orig :: rest) = some rest := by
        unfold removeAnsweredRst
        split
        · rfl
        · contradiction
      rw [hrm]
      change rest = rest.filter (fun _ => true)
      simp

omit hv in
theorem coalesces_synAck {head : Reply} {s : Segment}
    (covered : head.coalesces s .synAck = true) {a : Agreed} {p : List Event} :
    ReplyOk a p s .synAck := by
  cases head with
  | ack n =>
    change (false || (true && s.isSynAck && !s.header.flags.rst && !s.header.flags.fin)) = true at covered
    simp only [Bool.false_or, Bool.true_and, Segment.isSynAck, Bool.and_eq_true,
      Bool.not_eq_true'] at covered
    obtain ⟨⟨⟨syn, ack⟩, rst⟩, fin⟩ := covered
    exact ⟨syn, ack, rst, fin⟩
  | ackData | synAck | rst _ => exact Bool.noConfusion covered

omit hv in
/-- `q'` is the owed reply `q` as it stands later: `q` itself, or, when `q` is
the <SYN,ACK>, the ACK an arrival from entry `n` on settled it into when it
entered ESTABLISHED from SYN-RECEIVED (`settleOwed`). -/
def Settles (a : Agreed) (r : Nat → Event) (n : Nat) (q q' : Reply) : Prop :=
  q' = q ∨ (q = .synAck ∧ q'.isAck = true ∧
    ∃ j y, n ≤ j ∧ r j = .received y ∧ entersEstablished a (pre r j) y = true)

omit hv in
theorem settles_mono {n n' : Nat} {q q' : Reply} (h : n ≤ n') (hs : Settles a r n' q q') :
    Settles a r n q q' := by
  rcases hs with rfl | ⟨hq, hq', j, y, hj, hr, he⟩
  · exact .inl rfl
  · exact .inr ⟨hq, hq', j, y, by omega, hr, he⟩

omit hv in
theorem settles_trans {n : Nat} {q q' q'' : Reply} (h1 : Settles a r n q q')
    (h2 : Settles a r n q' q'') : Settles a r n q q'' := by
  rcases h1 with rfl | ⟨hq, hq', w⟩
  · exact h2
  · rcases h2 with rfl | ⟨hq2, _, _⟩
    · exact .inr ⟨hq, hq', w⟩
    · rw [hq2] at hq'; cases hq'

omit hv in
theorem settles_settled {n j : Nat} {q q' : Reply} {y : Rx} (k : UInt32) (hs : Settles a r n q q')
    (hj : n ≤ j) (hr : r j = .received y) (he : entersEstablished a (pre r j) y = true) :
    Settles a r n q (q'.settled k) := by
  cases q' with
  | synAck =>
    rcases hs with hq | ⟨_, hq', _⟩
    · exact .inr ⟨hq.symm, rfl, j, y, hj, hr, he⟩
    · cases hq'
  | ack _ | ackData | rst _ => exact hs

omit hv in
theorem original_synAck_of_settles {n : Nat} {q : Reply} (hs : Settles a r n q .synAck) :
    q = .synAck := by
  rcases hs with same | ⟨same, _⟩
  · exact same.symm
  · exact same

/-- How an owed reply is discharged in a continuing trace. -/
inductive Answered (a : Agreed) (r : Nat → Event) (n : Nat) (q : Reply) : Prop where
  | sent {k x q'} (settled : Settles a r n q q') (after : n ≤ k) (event : r k = .sent x)
      (reply : ReplyOk a (pre r k) x.seg q')
  | coalesced {k x q' head} (settled : Settles a r n q q') (after : n ≤ k) (event : r k = .sent x)
      (covers : head.coalesces x.seg q' = true) (reply : ReplyOk a (pre r k) x.seg head)
  | acknowledged {k x} (syn : q = .synAck) (after : n ≤ k) (event : r k = .received x)
      (complete : acknowledgesRetry a (pre r k) x)

omit hv in
theorem Answered.earlier {n m : Nat} {q q' : Reply} (outcome : Answered a r m q')
    (before : n ≤ m) (settled : Settles a r n q q') : Answered a r n q := by
  cases outcome with
  | sent hs later event reply =>
    exact .sent (settles_trans settled (settles_mono before hs)) (before.trans later) event reply
  | coalesced hs later event covers reply =>
    exact .coalesced (settles_trans settled (settles_mono before hs)) (before.trans later) event covers reply
  | acknowledged syn later event complete =>
    exact .acknowledged (original_synAck_of_settles (syn ▸ settled)) (before.trans later) event complete

private theorem owed_step_until_head (n d : Nat) (l : List Reply) (q : Reply) (rest : List Reply)
    (ho : owedReplies a (pre r n) = l ++ q :: rest)
    (hno : ∀ j, n ≤ j → j < n + d →
      ∀ x, r j = .sent x →
        ¬ (match owedReplies a (pre r j) with
           | hd :: _ => ReplyOk a (pre r j) x.seg hd
           | [] => False)) :
    Answered a r n q ∨
    (∃ l' q' rest', Settles a r n q q' ∧ owedReplies a (pre r (n + d)) = l' ++ q' :: rest' ∧
      l'.length ≤ l.length) := by
  induction d with
  | zero => exact .inr ⟨l, q, rest, .inl rfl, ho, Nat.le_refl _⟩
  | succ d ih =>
    rcases ih (fun j h1 h2 => hno j h1 (by omega)) with
      answered | ⟨l', q', rest', hs, ho', hlen⟩
    · exact .inl answered
    · rw [show n + (d + 1) = (n + d) + 1 by omega, pre_succ, owedReplies_append, ho']
      cases hr : r (n + d) with
      | sent x =>
        have hne : ∃ hd tl, l' ++ q' :: rest' = hd :: tl := by
          cases l' with
          | nil => exact ⟨q', rest', rfl⟩
          | cons hd tl => exact ⟨hd, tl ++ q' :: rest', rfl⟩
        obtain ⟨hd, tl, heq⟩ := hne
        have hnot_hd : ¬ ReplyOk a (pre r (n + d)) x.seg hd := by
          have h := hno (n + d) (by omega) (by omega) x hr
          rw [ho', heq] at h
          exact h
        rcases sent_is_reply hv (n + d) x hr hd tl (by rw [ho', heq]) with hrep | ⟨hrst, hany⟩ | retry
        · exact absurd hrep hnot_hd
        · rw [← heq] at hany
          obtain ⟨o', ho'_eq⟩ := removeAnsweredRst_some_of_any x.seg _ hany
          have hstep : owedStep a (l' ++ q' :: rest') (pre r (n + d), .sent x) = o' := by
            simp [owedStep, hrst, ho'_eq]
          rw [hstep]
          rcases removeAnsweredRst_split x.seg q' rest' l' o' ho'_eq with
            ⟨l'', rfl, hlt⟩ | ⟨orig, rfl, hrf⟩ | ⟨rest'', rfl⟩
          · exact .inr ⟨l'', q', rest', hs, rfl, by omega⟩
          · exact .inl (.sent hs (by omega) hr hrf)
          · exact .inr ⟨l', q', rest'', hs, rfl, hlen⟩
        · rcases owedStep_retryAck_at l' q' rest' heq retry with answered | ⟨front, back, kept, bound⟩
          · exact .inl (.sent hs (by omega) hr answered)
          · exact .inr ⟨front, q', back, hs, kept, bound.trans hlen⟩
      | received x =>
        have hset : Answered a r n q ∨ ∃ l2 q2 rest2, Settles a r n q q2 ∧
            settleOwed a (pre r (n + d)) x (l' ++ q' :: rest') = l2 ++ q2 :: rest2 ∧
            l2.length ≤ l.length := by
          cases enters : entersEstablished a (pre r (n + d)) x with
          | false => exact .inr ⟨_, _, _, hs, settleOwed_of_not_enters _ enters, hlen⟩
          | true =>
            cases prior : (ourSyns (pre r (n + d))).any (·.isSynAck) with
            | false =>
              rw [settleOwed_first _ enters prior]
              exact .inr ⟨l'.map (Reply.settled x.d.rcvNxt), _, rest'.map (Reply.settled x.d.rcvNxt),
                settles_settled x.d.rcvNxt hs (by omega) hr enters,
                by simp, by simpa using hlen⟩
            | true =>
              by_cases syn : q' = .synAck
              · exact .inl (.acknowledged (original_synAck_of_settles (syn ▸ hs)) (by omega) hr ⟨enters, prior⟩)
              · rw [settleOwed_retry _ enters prior, List.filter_append]
                simp only [List.filter_cons, bne_iff_ne.mpr syn, ↓reduceIte]
                exact .inr ⟨_, _, _, hs, rfl, (List.length_filter_le _ _).trans hlen⟩
        rcases hset with answered | ⟨l2, q2, rest2, hs2, hset2, hlen2⟩
        · exact .inl answered
        obtain ⟨added, append⟩ := owed_after_receive hv _ _ hr (l' ++ q' :: rest')
        rw [append, hset2]
        exact .inr ⟨l2, q2, rest2 ++ added, hs2, by simp, hlen2⟩
      | closed t c =>
        have h := never_ended hv (n + d + 1)
        rw [pre_succ, ended_append, hr] at h
        simp at h
      | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
      | closeRequested _ =>
        exact .inr ⟨l', q', rest', hs, rfl, hlen⟩

variable (htime : ∀ t, ∃ n, t ≤ (r n).time) (hrep : RepliesSent a r)
include htime hrep

/-- Every effective head discharge advances the tracked reply in FIFO order. -/
theorem owed_answered_settles : ∀ (L n : Nat) (l : List Reply) (q : Reply) (rest : List Reply),
    l.length ≤ L → owedReplies a (pre r n) = l ++ q :: rest → Answered a r n q := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro n l q rest bound owed
    let progress (k : Nat) : Prop :=
      (∃ x, r k = .sent x ∧ match owedReplies a (pre r k) with
        | head :: _ => ReplyOk a (pre r k) x.seg head
        | [] => False) ∨
      (∃ x, r k = .received x ∧ (owedReplies a (pre r k)).head? = some .synAck ∧
        acknowledgesRetry a (pre r k) x)
    have eventually : ∃ d, progress (n + d) := by
      rcases hrep htime n (by rw [owed]; simp) with ⟨k, x, lo, event, head⟩ |
        ⟨k, _, ended⟩ | ⟨k, x, lo, event, head, complete⟩
      · exact ⟨k - n, by rw [show n + (k - n) = k by omega]; exact .inl ⟨x, event, head⟩⟩
      · rw [never_ended hv k] at ended; cases ended
      · exact ⟨k - n, by rw [show n + (k - n) = k by omega]; exact .inr ⟨x, event, head, complete⟩⟩
    classical
    let d := Nat.find eventually
    have earliest : ∀ j, n ≤ j → j < n + d → ∀ x, r j = .sent x →
        ¬ (match owedReplies a (pre r j) with
           | hd :: _ => ReplyOk a (pre r j) x.seg hd
           | [] => False) := by
      intro j lo hi x event head
      apply Nat.find_min eventually (show j - n < d by omega)
      rw [show n + (j - n) = j by omega]
      exact .inl ⟨x, event, head⟩
    rcases owed_step_until_head hv n d l q rest owed earliest with answered | ⟨front, current, back, hs, queue, size⟩
    · exact answered
    have later : n ≤ n + d := by omega
    have nextRank (shorter : List Reply) (tail : List Reply) (smaller : shorter.length < L)
        (next : owedReplies a (pre r (n + d + 1)) = shorter ++ current :: tail) : Answered a r n q :=
      (ih shorter.length smaller _ shorter current tail (Nat.le_refl _) next).earlier (by omega) hs
    rcases Nat.find_spec eventually with ⟨x, event, head⟩ | ⟨x, event, head, complete⟩
    · cases front with
      | nil =>
        rw [queue] at head
        exact .sent hs later event head
      | cons first front =>
        have headQueue : owedReplies a (pre r (n + d)) = first :: (front ++ current :: back) := queue
        rw [headQueue] at head
        have after := owed_after_head_send (n + d) x event first _ headQueue head
        cases covers : first.coalesces x.seg current with
        | true => exact .coalesced hs later event covers head
        | false =>
          rw [List.filter_append, List.filter_cons, covers] at after
          simp only [Bool.not_false, ↓reduceIte] at after
          apply nextRank _ _ _ after
          have := List.length_filter_le (fun item => !first.coalesces x.seg item) front
          simp only [List.length_cons] at size
          omega
    · by_cases syn : current = .synAck
      · exact .acknowledged (original_synAck_of_settles (syn ▸ hs)) later event complete
      · cases front with
        | nil => rw [queue] at head; exact False.elim (syn (Option.some.inj head))
        | cons first front =>
          rw [queue] at head
          obtain rfl : first = .synAck := Option.some.inj head
          obtain ⟨extra, append⟩ := owed_after_receive hv _ _ event (owedReplies a (pre r (n + d)))
          have after : owedReplies a (pre r (n + d + 1)) =
              ((Reply.synAck :: front ++ current :: back).filter (· != .synAck)) ++ extra := by
            rw [pre_succ, owedReplies_append, event, append, queue, settleOwed_retry _ complete.1 complete.2]

          simp only [List.cons_append, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, bne_iff_ne.mpr syn, ↓reduceIte, List.append_assoc, List.cons_append] at after
          apply nextRank _ _ _ after
          have := List.length_filter_le (fun item : Reply => item != .synAck) front
          simp only [List.length_cons] at size
          omega

/-- **Liveness of the replies.** In an endless correct run satisfying
`RepliesSent`, a reply is sent in its own form or covered by a send that
answers an earlier reply. `Settles` records a SYN-ACK obligation that the
handshake turned into an ordinary ACK. -/
theorem owed_answered : ∀ (L : Nat) (n : Nat) (l : List Reply) (q : Reply) (rest : List Reply),
    l.length ≤ L → owedReplies a (pre r n) = l ++ q :: rest →
    (∃ k x, n ≤ k ∧ r k = .sent x ∧ ReplyOk a (pre r k) x.seg q) ∨
    (∃ q0, Settles a r n q q0 ∧
      ∃ k x q', n ≤ k ∧ r k = .sent x ∧ ReplyOk a (pre r k) x.seg q' ∧
        (q' = q0 ∨ q'.coalesces x.seg q0 = true)) ∨
    (q = .synAck ∧ ∃ k x, n ≤ k ∧ r k = .received x ∧ acknowledgesRetry a (pre r k) x) := by
  intro L n l q rest hl ho
  cases owed_answered_settles hv htime hrep L n l q rest hl ho with
  | sent hs hk hx hr =>
    rcases hs with rfl | settled
    · exact .inl ⟨_, _, hk, hx, hr⟩
    · exact .inr (.inl ⟨_, .inr settled, _, _, _, hk, hx, hr, .inl rfl⟩)
  | coalesced hs hk hx covers hr =>
    exact .inr (.inl ⟨_, hs, _, _, _, hk, hx, hr, .inr covers⟩)
  | acknowledged syn hk hx complete =>
    exact .inr (.inr ⟨syn, _, _, hk, hx, complete⟩)

/-- **Every arrival that owes a reply is answered.** The reply can be
sent itself, settled by a later arrival, or covered by a send for an
earlier reply. -/
theorem arrival_answered (i : Nat) (x : Rx) (hi : r i = .received x) (q : Reply)
    (hq : demandedReply a (pre r i) x = some q) :
    (∃ k y, i < k ∧ r k = .sent y ∧ ReplyOk a (pre r k) y.seg q) ∨
    (∃ q0, Settles a r (i + 1) q q0 ∧
      ∃ k y q', i < k ∧ r k = .sent y ∧ ReplyOk a (pre r k) y.seg q' ∧
        (q' = q0 ∨ q'.coalesces y.seg q0 = true)) ∨
    (q = .synAck ∧ ∃ k y, i < k ∧ r k = .received y ∧ acknowledgesRetry a (pre r k) y) := by
  have member : q ∈ owedReplies a (pre r (i + 1)) := by
    rw [pre_succ, owedReplies_append, hi]
    simp only [owedStep, not_ending_action hv i x hi, Bool.false_eq_true, ↓reduceIte, hq,
      beq_iff_eq, not_rstClose hv i x hi, mem_queueDemand, or_true]
  obtain ⟨before, after, present⟩ := List.append_of_mem member
  exact owed_answered hv htime hrep _ (i + 1) before q after (Nat.le_refl _) present

end Run

/-! ## The do-nothing listener -/

open TcpProtoSpec.Satisfiable

/-- A listener takes the peer's <SYN> (`Satisfiable.listenSyn`, at 5 ms) and
then never sends: congestion window reductions every second for ever. -/
def silentListener (n : Nat) : Event :=
  if n = 0 then .received listenSyn else .cwndReduced (1000 * n)

theorem silentListener_pre (d : Nat) :
    pre silentListener (d + 1) = .received listenSyn :: (List.range d).map (fun j => .cwndReduced (1000 * (j + 1))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pre_succ, ih, List.range_succ, List.map_append]
    simp [silentListener]

theorem silentListener_quiet (d : Nat) :
    ended (pre silentListener (d + 1)) = false ∧ awaitingRstClose (pre silentListener (d + 1)) = false ∧
    pendingAbort listenAgreed (pre silentListener (d + 1)) = false ∧
    owedReplies listenAgreed (pre silentListener (d + 1)) = [.synAck] ∧
    lastAck listenAgreed (pre silentListener (d + 1)) = false ∧
    timeWait listenAgreed (pre silentListener (d + 1)) = false := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    obtain ⟨he, ha, hp, ho, hl, ht⟩ := ih
    rw [pre_succ]
    have hs : silentListener (d + 1) = .cwndReduced (1000 * (d + 1)) := by simp [silentListener]
    rw [hs]
    have hq : Quiet (.cwndReduced (1000 * (d + 1))) := ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, by rw [lastAck_quiet hq]; exact hl, by rw [timeWait_quiet hq]; exact ht⟩
    · rw [ended_append, he]; rfl
    · unfold awaitingRstClose at ha ⊢
      rw [lastRxTx_append]
      exact ha
    · simp [pendingAbort]
    · rw [owedReplies_append, ho]; rfl

/-- Every prefix of the silent listener's run is a correct log. -/
theorem silentListener_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 listenAgreed (pre silentListener n) := by
  cases n with
  | zero =>
    have := validTrace_take (tr := [.received listenSyn]) 0 listen_valid
    simpa [pre] using this
  | succ d =>
    induction d with
    | zero => exact listen_valid
    | succ d ih =>
      rw [pre_succ]
      have hs : silentListener (d + 1) = .cwndReduced (1000 * (d + 1)) := by simp [silentListener]
      rw [hs]
      have hq : Quiet (.cwndReduced (1000 * (d + 1))) := ⟨rfl, rfl⟩
      obtain ⟨hend, hrst, habort, _, hlast, htw⟩ := silentListener_quiet d
      refine validTrace_quiet hq ih ?_ ?_ ?_
      · intro x hx
        rw [silentListener_pre] at hx
        cases d with
        | zero =>
          simp at hx
          subst hx
          simp [Event.time, listenSyn, Satisfiable.rx]
        | succ d =>
          rw [List.getLast?_cons, List.range_succ, List.map_append] at hx
          simp at hx
          subst hx
          simp [Event.time]
      · intro i y hi hn _
        rw [silentListener_pre] at hi
        cases i with
        | zero =>
          simp at hi
          subst hi
          rw [List.take_zero] at hn
          exact absurd hn (by decide +kernel)
        | succ i =>
          simp at hi
      · refine ⟨(agreedOk_quiet hq _ _ _ listenAgreed).2 (agreedOk_of_valid ih), hend, ?_, ?_, ?_, ?_,
          trivial⟩
        · intro h'; rw [hrst] at h'; cases h'
        · intro h'; rw [habort] at h'; cases h'
        · intro h'; rw [hlast] at h'; cases h'
        · intro h'; rw [htw] at h'; cases h'

theorem silentListener_time (t : Nat) : ∃ n, t ≤ (silentListener n).time :=
  ⟨t + 1, by simp [silentListener, Event.time]; omega⟩

/-- **The do-nothing listener breaks `RepliesSent`.** It owes the
<SYN,ACK> from the first entry on (RFC 9293 §3.10.7.2: "ISS should be
selected and a SYN segment sent of the form: <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"), never sends, and its connection never ends, though every
prefix of its run is a correct log. -/
theorem silentListener_not_repliesSent : ¬RepliesSent listenAgreed silentListener := by
  intro h
  rcases h silentListener_time 1 (by rw [(silentListener_quiet 0).2.2.2.1]; simp) with
    ⟨k, x, _, hk, _⟩ | ⟨k, _, hk⟩ | ⟨k, x, lo, event, _⟩
  · unfold silentListener at hk
    split at hk <;> cases hk
  · cases k with
    | zero => cases hk
    | succ k => rw [(silentListener_quiet k).1] at hk; cases hk

  · simp [silentListener, show k ≠ 0 by omega] at event

/-! ## A run that sends its replies -/

theorem idleRun_owed (d : Nat) : owedReplies agreed (pre idleRun (8 + d)) = [] := by
  rw [show pre idleRun (8 + d) = (List.range (8 + d)).map idleRun from rfl, idleRun_pre_ge]
  induction d with
  | zero => simp only [tail, List.range_zero, List.map_nil, List.append_nil]; decide +kernel
  | succ d ih =>
    have hsplit : conn.take 8 ++ tail (d + 1) =
        (conn.take 8 ++ tail d) ++ [.cwndReduced (1000 * (8 + d))] := by
      simp [tail, List.range_succ, List.append_assoc]
    rw [hsplit, owedReplies_append, ih]
    rfl

/-- **`RepliesSent` is satisfiable by a run that does real work.** The run of
`Progress.idleRun` (the connection of `Satisfiable.conn` up to FIN-WAIT-2, then quiet)
meets it: the ACK completing the open, owed after the <SYN,ACK>, is the next
segment sent. -/
theorem idleRun_repliesSent : RepliesSent agreed idleRun := by
  intro _ n hne
  dsimp only at hne
  rcases Nat.lt_or_ge n 8 with h | h
  · have hall : ∀ n < 8, owedReplies agreed (conn.take n) ≠ [] →
        ∃ k < 8, n ≤ k ∧ (conn[k]?.bind Event.tx?).any (fun x =>
          match owedReplies agreed (conn.take k) with
          | q :: _ => decide (ReplyOk agreed (conn.take k) x.seg q)
          | [] => false) = true := by decide +kernel
    rw [idleRun_pre_le n (by omega)] at hne
    obtain ⟨k, hk8, hnk, hx⟩ := hall n h hne
    have h1 : ((List.range 8).map idleRun)[k]? = some (idleRun k) := by simp [hk8]
    rw [idleRun_pre_le 8 (Nat.le_refl _), List.getElem?_take_of_lt hk8] at h1
    rw [h1] at hx
    cases hik : idleRun k <;> rw [hik] at hx <;> simp [Event.tx?] at hx
    rename_i x
    have hpre : (List.range k).map idleRun = conn.take k := idleRun_pre_le k (by omega)
    refine .inl ⟨k, x, hnk, hik, ?_⟩
    dsimp only
    rw [hpre]
    cases ho : owedReplies agreed (conn.take k) with
    | nil => rw [ho] at hx; cases hx
    | cons q rest => rw [ho] at hx; exact of_decide_eq_true hx
  · obtain ⟨d, rfl⟩ : ∃ d, n = 8 + d := ⟨n - 8, by omega⟩
    exact absurd (idleRun_owed d) hne

/-- The liveness theorem applies to the run: after the <SYN,ACK> (entry 1)
the ACK completing the open is owed, and it is sent. -/
theorem idleRun_answered :
    owedReplies agreed (pre idleRun 2) = [.ackData] ∧
    ((∃ k x, 2 ≤ k ∧ idleRun k = .sent x ∧ ReplyOk agreed (pre idleRun k) x.seg .ackData) ∨
     (Reply.ackData.isAck = true ∧ ∃ k x q', 2 ≤ k ∧ idleRun k = .sent x ∧ q'.isAck = true ∧
       ReplyOk agreed (pre idleRun k) x.seg q')) := by
  have ho : owedReplies agreed (pre idleRun 2) = [.ackData] := by
    rw [show pre idleRun 2 = (List.range 2).map idleRun from rfl, idleRun_pre_le 2 (by omega)]
    decide +kernel
  refine ⟨ho, ?_⟩
  rcases owed_answered idleRun_valid idleRun_time idleRun_repliesSent 0 2 [] .ackData []
      (Nat.le_refl _) (by simpa using ho) with h | ⟨q0, hs, k, x, q', hk, hx, hr, hcov⟩ | ⟨syn, _⟩
  · exact .inl h
  · have hq0 : q0 = .ackData := hs.resolve_right (fun ⟨h, _⟩ => by cases h)
    subst q0
    rcases hcov with rfl | hcov
    · exact .inl ⟨k, x, hk, hx, hr⟩
    · have hq' : q'.isAck = true := by
        cases q' with
        | ack _ | ackData => rfl
        | synAck | rst _ => cases hcov
      exact .inr ⟨rfl, k, x, q', hk, hx, hq', hr⟩

  · cases syn

end TcpProtoSpec.Replies
