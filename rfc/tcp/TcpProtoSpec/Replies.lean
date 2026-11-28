import TcpProtoSpec.ResetProgress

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
theorem settled_settled (k k' : UInt32) (q : Reply) :
    Reply.settled k' (Reply.settled k q) = Reply.settled k q := by
  cases q <;> rfl

omit hv in
theorem map_settled_settled (k k' : UInt32) (o : List Reply) :
    (o.map (Reply.settled k)).map (Reply.settled k') = o.map (Reply.settled k) := by
  rw [List.map_map]
  congr 1
  funext q
  exact settled_settled k k' q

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

/-- Until a segment is sent, the replies owed only grow at the end, except
that an arrival entering ESTABLISHED from SYN-RECEIVED settles an owed
<SYN,ACK> into the ACK of the peer's SYN (`settleOwed`). -/
theorem owed_grow (n : Nat) : ∀ d, (∀ j, n ≤ j → j < n + d → ∀ x, r j ≠ .sent x) →
    ∃ extra, owedReplies a (pre r (n + d)) = owedReplies a (pre r n) ++ extra ∨
      ∃ k, owedReplies a (pre r (n + d)) = (owedReplies a (pre r n)).map (Reply.settled k) ++ extra := by
  intro d
  induction d with
  | zero => intro _; exact ⟨[], .inl (by simp)⟩
  | succ d ih =>
    intro hns
    obtain ⟨extra, he⟩ := ih (fun j h1 h2 x => hns j h1 (by omega) x)
    rw [show n + (d + 1) = (n + d) + 1 by omega, pre_succ, owedReplies_append]
    -- What `settleOwed` does to the replies owed so far.
    have hsettle : ∀ y : Rx, ∃ extra', settleOwed a (pre r (n + d)) y
        (owedReplies a (pre r (n + d))) = owedReplies a (pre r n) ++ extra' ∨
        ∃ k, settleOwed a (pre r (n + d)) y (owedReplies a (pre r (n + d))) =
          (owedReplies a (pre r n)).map (Reply.settled k) ++ extra' := by
      intro y
      unfold settleOwed
      split
      · rcases he with he | ⟨k, he⟩ <;> rw [he, List.map_append]
        · exact ⟨_, .inr ⟨y.d.rcvNxt, rfl⟩⟩
        · rw [map_settled_settled]
          exact ⟨_, .inr ⟨k, rfl⟩⟩
      · exact ⟨extra, he⟩
    cases hr : r (n + d) with
    | sent x => exact absurd hr (hns (n + d) (by omega) (by omega) x)
    | received x =>
      simp only [owedStep, not_ending_action hv (n + d) x hr, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨extra', hs⟩ := hsettle x
      cases hd : demandedReply a (pre r (n + d)) x with
      | none => exact ⟨extra', hs⟩
      | some q =>
        have hne := not_rstClose hv (n + d) x hr
        simp only [beq_iff_eq, hne, ↓reduceIte]
        rcases hs with hs | ⟨k, hs⟩ <;> rw [hs]
        · exact ⟨extra' ++ [q], .inl (by simp)⟩
        · exact ⟨extra' ++ [q], .inr ⟨k, by simp⟩⟩
    | closed t c =>
      have h := never_ended hv (n + d + 1)
      rw [pre_succ, ended_append, hr] at h
      simp at h
    | cwndReduced t => exact ⟨extra, he⟩
    | pathMtuReduced t m => exact ⟨extra, he⟩
    | pathMtuConfirmed t m => exact ⟨extra, he⟩
    | pathProbeRequested t y m => exact ⟨extra, he⟩
    | closeRequested t => exact ⟨extra, he⟩

/-- A segment sent while a reply is owed either answers the oldest owed reply
(`ReplyOk`) or answers an owed `.rst` out of order (A10 Option (a)): `SendRules`
otherwise allows only this side's own reset, which no endless run sends. -/
theorem sent_is_reply (k : Nat) (x : Tx) (hx : r k = .sent x) (q : Reply) (rest : List Reply)
    (ho : owedReplies a (pre r k) = q :: rest) :
    ReplyOk a (pre r k) x.seg q ∨
    (x.seg.header.flags.rst = true ∧
      (q :: rest).any (fun r' => match r' with
        | .rst orig => decide (RstFormOk orig x.seg)
        | _ => false) = true) := by
  have hev := eventOk_at hv k
  rw [hx] at hev
  have hsend := hev.2.2.2.2.2.2.2.1
  unfold SendRules at hsend
  have h3 := hsend.2.2.1
  rw [ho] at h3
  rcases h3 with h | ⟨hrst, hany⟩ | ⟨hrst, -⟩
  · exact .inl h
  · exact .inr ⟨hrst, hany⟩
  · have hp := no_pendingAbort hv (k + 1)
    rw [pre_succ, hx] at hp
    unfold pendingAbort at hp
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      List.dropLast_concat, ho, hrst, Bool.true_and, Bool.not_eq_false'] at hp
    exact .inr ⟨hrst, hp⟩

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
private theorem removeAnsweredRst_sublist {seg : Segment} {before after : List Reply}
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
private theorem owedStep_sent_sublist {a : Agreed} {pre : List Event} {tx : Tx}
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
  · simp only [owedStep, reset]
    cases old with
    | nil => exact .slnil
    | cons head rest => exact List.filter_sublist.trans (List.sublist_cons_self head rest)

omit hv in
private theorem owedStep_handshake_mem {a : Agreed} {pre : List Event}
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
          rcases List.mem_append.mp member with kept | added
          · rcases mem_settleOwed kept with oldReply | ⟨converted, _⟩
            · exact Or.inl oldReply
            · rcases handshake with rfl | rfl <;> cases converted
          · obtain rfl := List.mem_singleton.mp added
            exact Or.inr ⟨rx, rfl, demanded⟩
  | sent tx => exact Or.inl ((owedStep_sent_sublist old).subset member)
  | closed _ _ => simp [owedStep] at member
  | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
  | closeRequested _ => exact Or.inl member

omit hv in
private theorem demandedHandshake_firstPeerSyn {net cfg a pre rx q}
    (valid : RecvOk net cfg a pre rx) (handshake : q = .synAck ∨ q = .ackData)
    (demanded : demandedReply a pre rx = some q) :
    peerSyn pre = none ∧ peerSyn (pre ++ [.received rx]) = some rx := by
  have processed : rx.d.action = .process := by
    cases action : rx.d.action <;> try rfl
    all_goals
      rcases handshake with rfl | rfl <;> simp [demandedReply, action] at demanded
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
    have action := valid.2.2.2.2.2.2.2.1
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
theorem owedHandshakeReplies_disjoint {net : Network} {cfg : LocalConfig} {a : Agreed}
    (tr : List Event) (valid : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe) :
    (peerSyn tr = none → ∀ q ∈ owedReplies a tr, q ≠ .synAck ∧ q ≠ .ackData) ∧
    (Reply.synAck ∈ owedReplies a tr → Reply.ackData ∉ owedReplies a tr) := by
  induction tr using List.reverseRecOn with
  | nil => simp [owedReplies, withPrefix, withPrefixAux]
  | append_singleton pre ev ih =>
    have before := ih (fun pe member => valid pe (by
      rw [withPrefix_append]
      exact List.mem_append_left _ member))
    have validLast := valid (pre, ev) (by rw [withPrefix_append]; simp)
    have oldOrFirst (q : Reply) (handshake : q = .synAck ∨ q = .ackData)
        (member : q ∈ owedReplies a (pre ++ [ev])) :
        q ∈ owedReplies a pre ∨
          (peerSyn pre = none ∧ (peerSyn (pre ++ [ev])).isSome = true) := by
      rw [owedReplies_append] at member
      rcases owedStep_handshake_mem handshake member with old | ⟨rx, rfl, demanded⟩
      · exact Or.inl old
      · have step := demandedHandshake_firstPeerSyn validLast.2.2.2.2.2.2 handshake demanded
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
      · rcases oldOrFirst _ (Or.inl rfl) member with old | ⟨_, first⟩
        · exact (before.1 oldNoPeer _ old).1 rfl
        · rw [noPeer] at first
          cases first
      · rcases oldOrFirst _ (Or.inr rfl) member with old | ⟨_, first⟩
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
            (demandedHandshake_firstPeerSyn validLast.2.2.2.2.2.2 (Or.inr rfl) newAck).1
            _ oldSyn).1 rfl
      · rcases ackDataSource with oldAck | ⟨other, same, newAck⟩
        · exact (before.1
            (demandedHandshake_firstPeerSyn validLast.2.2.2.2.2.2 (Or.inl rfl) newSyn).1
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
    have action := valid.2.2.2.2.2.2.2.1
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
    (tr : List Event) (valid : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe) :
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
      have recvOk : RecvOk net cfg a pre rx := validLast.2.2.2.2.2.2
      let kept := settleOwed a pre rx (owedReplies a pre)
      have keptOrdered : kept.Pairwise ordered := by
        unfold kept settleOwed
        split
        · apply List.pairwise_map.mpr
          apply List.Pairwise.imp _ before.2
          intro earlier later _ same
          cases later <;> cases same
        · exact before.2
      have keptResets (noPeer : peerSyn pre = none) : ∀ q ∈ kept, ∃ seg, q = .rst seg := by
        intro q member
        unfold kept settleOwed at member
        split at member
        · obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp member
          obtain ⟨seg, rfl⟩ := before.1 noPeer original originalMem
          exact ⟨seg, rfl⟩
        · exact before.1 noPeer q member
      have demandedReset {q} (demanded : demandedReply a pre rx = some q)
          (noPeer : peerSyn (pre ++ [.received rx]) = none) : ∃ seg, q = .rst seg := by
        cases q with
        | rst seg => exact ⟨seg, rfl⟩
        | ack n => exact False.elim (demandedAck_hasPeerSyn recvOk demanded (noPeerBefore noPeer))
        | synAck | ackData =>
          have step := demandedHandshake_firstPeerSyn recvOk (by simp) demanded
          rw [step.2] at noPeer
          cases noPeer
      by_cases flushed :
          (rx.d.action == .reset || rx.d.action == .toListen || rx.d.action == .reopen) = true
      · simp [owedStep, flushed]
      · simp only [owedStep, flushed]
        cases demanded : demandedReply a pre rx with
        | none => exact ⟨fun noPeer => keptResets (noPeerBefore noPeer), keptOrdered⟩
        | some reply =>
          by_cases closes : (rx.d.action == .rstClose) = true
          · change (peerSyn (pre ++ [.received rx]) = none → ∀ q ∈
                (if (rx.d.action == .rstClose) = true then [reply] else kept ++ [reply]),
                ∃ seg, q = .rst seg) ∧
              (if (rx.d.action == .rstClose) = true then [reply] else kept ++ [reply]).Pairwise ordered
            rw [ite_eq_left closes]
            refine ⟨?_, List.pairwise_singleton _ _⟩
            intro noPeer q member
            obtain rfl := List.mem_singleton.mp member
            exact demandedReset demanded noPeer
          · simp only [closes]
            change (_ → ∀ q ∈ kept ++ [reply], ∃ seg, q = .rst seg) ∧
              (kept ++ [reply]).Pairwise ordered
            refine ⟨?_, List.pairwise_append.mpr ⟨keptOrdered, List.pairwise_singleton _ _, ?_⟩⟩
            · intro noPeer q member
              rcases List.mem_append.mp member with old | added
              · exact keptResets (noPeerBefore noPeer) q old
              · obtain rfl := List.mem_singleton.mp added
                exact demandedReset demanded noPeer
            · intro earlier mem later thisReply synAck
              have same := (List.mem_singleton.mp thisReply).symm.trans synAck
              exact keptResets (demandedHandshake_firstPeerSyn recvOk (Or.inl rfl)
                (demanded.trans (congrArg some same))).1 earlier mem

omit hv in
/-- The segment discharges the head and any later reply it also covers. -/
theorem owed_after_head_send (k : Nat) (x : Tx) (hx : r k = .sent x) (q : Reply) (rest : List Reply)
    (ho : owedReplies a (pre r k) = q :: rest) (hrep : ReplyOk a (pre r k) x.seg q) :
    owedReplies a (pre r (k + 1)) = rest.filter (fun q' => !(q.coalesces x.seg q')) := by
  rw [pre_succ, owedReplies_append, ho, hx]
  clear ho hx
  dsimp only [owedStep]
  cases hrst : x.seg.header.flags.rst with
  | false => rfl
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
theorem coalesces_isAck {head : Reply} {s : Segment} {q : Reply}
    (h : head.coalesces s q = true) : q.isAck = true := by
  cases head with
  | ack _ | ackData => exact h
  | rst _ => cases h
  | synAck =>
    cases q with
    | ack _ => rfl
    | ackData | synAck | rst _ => cases h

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

private theorem owed_step_until_head (n d : Nat) (l : List Reply) (q : Reply) (rest : List Reply)
    (ho : owedReplies a (pre r n) = l ++ q :: rest)
    (hno : ∀ j, n ≤ j → j < n + d →
      ∀ x, r j = .sent x →
        ¬ (match owedReplies a (pre r j) with
           | hd :: _ => ReplyOk a (pre r j) x.seg hd
           | [] => False)) :
    (∃ j x q', Settles a r n q q' ∧ n ≤ j ∧ j < n + d ∧ r j = .sent x ∧ ReplyOk a (pre r j) x.seg q') ∨
    (∃ l' q' rest', Settles a r n q q' ∧ owedReplies a (pre r (n + d)) = l' ++ q' :: rest' ∧
      l'.length ≤ l.length) := by
  induction d with
  | zero => exact .inr ⟨l, q, rest, .inl rfl, ho, Nat.le_refl _⟩
  | succ d ih =>
    rcases ih (fun j h1 h2 => hno j h1 (by omega)) with
      ⟨j, x, q', hs, h1, h2, hx, hr⟩ | ⟨l', q', rest', hs, ho', hlen⟩
    · exact .inl ⟨j, x, q', hs, h1, by omega, hx, hr⟩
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
        rcases sent_is_reply hv (n + d) x hr hd tl (by rw [ho', heq]) with hrep | ⟨hrst, hany⟩
        · exact absurd hrep hnot_hd
        · rw [← heq] at hany
          obtain ⟨o', ho'_eq⟩ := removeAnsweredRst_some_of_any x.seg _ hany
          have hstep : owedStep a (l' ++ q' :: rest') (pre r (n + d), .sent x) = o' := by
            simp [owedStep, hrst, ho'_eq]
          rw [hstep]
          rcases removeAnsweredRst_split x.seg q' rest' l' o' ho'_eq with
            ⟨l'', rfl, hlt⟩ | ⟨orig, rfl, hrf⟩ | ⟨rest'', rfl⟩
          · exact .inr ⟨l'', q', rest', hs, rfl, by omega⟩
          · exact .inl ⟨n + d, x, .rst orig, hs, by omega, by omega, hr, hrf⟩
          · exact .inr ⟨l', q', rest'', hs, rfl, hlen⟩
      | received x =>
        simp only [owedStep, not_ending_action hv (n + d) x hr, Bool.false_eq_true, ↓reduceIte]
        have hset : ∃ l2 q2 rest2, Settles a r n q q2 ∧
            settleOwed a (pre r (n + d)) x (l' ++ q' :: rest') = l2 ++ q2 :: rest2 ∧
            l2.length ≤ l.length := by
          unfold settleOwed
          split
          · rename_i hen
            exact ⟨l'.map (Reply.settled x.d.rcvNxt), q'.settled x.d.rcvNxt,
              rest'.map (Reply.settled x.d.rcvNxt),
              settles_settled x.d.rcvNxt hs (by omega) hr hen, by simp, by simpa using hlen⟩
          · exact ⟨l', q', rest', hs, rfl, hlen⟩
        obtain ⟨l2, q2, rest2, hs2, hset2, hlen2⟩ := hset
        cases hq : demandedReply a (pre r (n + d)) x with
        | none => exact .inr ⟨l2, q2, rest2, hs2, hset2, hlen2⟩
        | some q'' =>
          simp only [beq_iff_eq, not_rstClose hv (n + d) x hr, ↓reduceIte]
          rw [hset2]
          exact .inr ⟨l2, q2, rest2 ++ [q''], hs2, by simp, hlen2⟩
      | closed t c =>
        have h := never_ended hv (n + d + 1)
        rw [pre_succ, ended_append, hr] at h
        simp at h
      | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
      | closeRequested _ =>
        exact .inr ⟨l', q', rest', hs, rfl, hlen⟩

variable (htime : ∀ t, ∃ n, t ≤ (r n).time) (hrep : RepliesSent a r)
include htime hrep

/-- `owed_answered` for the reply as it stands later (`Settles`). -/
theorem owed_answered_settles : ∀ (L : Nat) (n : Nat) (l : List Reply) (q : Reply) (rest : List Reply),
    l.length ≤ L → owedReplies a (pre r n) = l ++ q :: rest →
    (∃ k x q', Settles a r n q q' ∧ n ≤ k ∧ r k = .sent x ∧ ReplyOk a (pre r k) x.seg q') ∨
    (∃ q0, Settles a r n q q0 ∧
      ∃ k x q', n ≤ k ∧ r k = .sent x ∧ q'.coalesces x.seg q0 = true ∧
        ReplyOk a (pre r k) x.seg q') := by
  intro L
  induction L with
  | zero =>
    intro n l q rest hl ho
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    have hex : ∃ d, ∃ x, r (n + d) = .sent x ∧
        match owedReplies a (pre r (n + d)) with
        | hd :: _ => ReplyOk a (pre r (n + d)) x.seg hd
        | [] => False := by
      rcases hrep htime n (by rw [ho]; simp) with ⟨k, x, hk, hx, hhd⟩ | ⟨k, _, he⟩
      · exact ⟨k - n, x, by rw [show n + (k - n) = k by omega]; exact hx,
          by rw [show n + (k - n) = k by omega]; exact hhd⟩
      · rw [never_ended hv k] at he; cases he
    classical
    let d := Nat.find hex
    obtain ⟨x, hx, hhd⟩ := Nat.find_spec hex
    have hmin : ∀ j, n ≤ j → j < n + d → ∀ y, r j = .sent y →
        ¬ (match owedReplies a (pre r j) with
           | hd :: _ => ReplyOk a (pre r j) y.seg hd
           | [] => False) := by
      intro j h1 h2 y hy hok
      exact Nat.find_min hex (show j - n < d by omega)
        ⟨y, by rw [show n + (j - n) = j by omega]; exact hy,
            by rw [show n + (j - n) = j by omega]; exact hok⟩
    rcases owed_step_until_head hv n d [] q rest ho hmin with
      ⟨j, y, q', hs, h1, _, hy, hok⟩ | ⟨l', q', rest', hs, ho', hlen⟩
    · exact .inl ⟨j, y, q', hs, h1, hy, hok⟩
    · obtain rfl : l' = [] := by simpa using hlen
      rw [ho'] at hhd
      exact .inl ⟨n + d, x, q', hs, by omega, hx, hhd⟩
  | succ L ih =>
    intro n l q rest hl ho
    have hex : ∃ d, ∃ x, r (n + d) = .sent x ∧
        match owedReplies a (pre r (n + d)) with
        | hd :: _ => ReplyOk a (pre r (n + d)) x.seg hd
        | [] => False := by
      rcases hrep htime n (by rw [ho]; simp) with ⟨k, x, hk, hx, hhd⟩ | ⟨k, _, he⟩
      · exact ⟨k - n, x, by rw [show n + (k - n) = k by omega]; exact hx,
          by rw [show n + (k - n) = k by omega]; exact hhd⟩
      · rw [never_ended hv k] at he; cases he
    classical
    let d := Nat.find hex
    obtain ⟨x, hx, hhd⟩ := Nat.find_spec hex
    have hmin : ∀ j, n ≤ j → j < n + d → ∀ y, r j = .sent y →
        ¬ (match owedReplies a (pre r j) with
           | hd :: _ => ReplyOk a (pre r j) y.seg hd
           | [] => False) := by
      intro j h1 h2 y hy hok
      exact Nat.find_min hex (show j - n < d by omega)
        ⟨y, by rw [show n + (j - n) = j by omega]; exact hy,
            by rw [show n + (j - n) = j by omega]; exact hok⟩
    rcases owed_step_until_head hv n d l q rest ho hmin with
      ⟨j, y, q', hs, h1, _, hy, hok⟩ | ⟨l', q', rest', hs, ho', hlen⟩
    · exact .inl ⟨j, y, q', hs, h1, hy, hok⟩
    · cases l' with
      | nil =>
        rw [ho'] at hhd
        exact .inl ⟨n + d, x, q', hs, by omega, hx, hhd⟩
      | cons h l'' =>
        have hk' : owedReplies a (pre r (n + d)) = h :: (l'' ++ q' :: rest') := by simpa using ho'
        rw [hk'] at hhd
        have hafter := owed_after_head_send (a := a) (r := r) (n + d) x hx h _ hk' hhd
        have hl'' : l''.length ≤ L := by simp only [List.length_cons] at hlen; omega
        -- What the rest of the run does for the tracked reply `q'`, from entry `n + d + 1` on.
        have hlift : ∀ l0 rest0, l0.length ≤ L → owedReplies a (pre r (n + d + 1)) = l0 ++ q' :: rest0 →
            (∃ k x q'', Settles a r n q q'' ∧ n ≤ k ∧ r k = .sent x ∧ ReplyOk a (pre r k) x.seg q'') ∨
            (∃ q0, Settles a r n q q0 ∧
              ∃ k x q'', n ≤ k ∧ r k = .sent x ∧ q''.coalesces x.seg q0 = true ∧
                ReplyOk a (pre r k) x.seg q'') := by
          intro l0 rest0 hl0 ho0
          rcases ih (n + d + 1) l0 q' rest0 hl0 ho0 with
            ⟨k', x', q'', hs', hk', hx', hr'⟩ | ⟨q0, hs0, k', x', q'', hk', hx', hq'', hr'⟩
          · exact .inl ⟨k', x', q'', settles_trans hs (settles_mono (by omega) hs'), by omega, hx', hr'⟩
          · exact .inr ⟨q0, settles_trans hs (settles_mono (by omega) hs0),
              k', x', q'', by omega, hx', hq'', hr'⟩
        cases hq : h.coalesces x.seg q' with
        | true => exact .inr ⟨q', hs, n + d, x, h, by omega, hx, hq, hhd⟩
        | false =>
          rw [List.filter_append, List.filter_cons, hq] at hafter
          simp only [Bool.not_false, ↓reduceIte] at hafter
          have hlf : (l''.filter fun q => !h.coalesces x.seg q).length ≤ L :=
            Nat.le_trans (List.length_filter_le _ _) hl''
          exact hlift _ _ hlf hafter

/-- **Liveness of the replies.** In an endless correct run satisfying
`RepliesSent`, a reply is sent in its own form or covered by a send that
answers an earlier reply. `Settles` records a SYN-ACK obligation that the
handshake turned into an ordinary ACK. -/
theorem owed_answered : ∀ (L : Nat) (n : Nat) (l : List Reply) (q : Reply) (rest : List Reply),
    l.length ≤ L → owedReplies a (pre r n) = l ++ q :: rest →
    (∃ k x, n ≤ k ∧ r k = .sent x ∧ ReplyOk a (pre r k) x.seg q) ∨
    (∃ q0, Settles a r n q q0 ∧
      ∃ k x q', n ≤ k ∧ r k = .sent x ∧ ReplyOk a (pre r k) x.seg q' ∧
        (q' = q0 ∨ q'.coalesces x.seg q0 = true)) := by
  intro L n l q rest hl ho
  rcases owed_answered_settles hv htime hrep L n l q rest hl ho with
    ⟨k, x, q', hs, hk, hx, hr⟩ | ⟨q0, hs, k, x, q', hk, hx, hcov, hr⟩
  · rcases hs with rfl | hsettled
    · exact .inl ⟨k, x, hk, hx, hr⟩
    · exact .inr ⟨q', .inr hsettled, k, x, q', hk, hx, hr, .inl rfl⟩
  · exact .inr ⟨q0, hs, k, x, q', hk, hx, hr, .inr hcov⟩

/-- **Every arrival that owes a reply is answered.** The reply can be
sent itself, settled by a later arrival, or covered by a send for an
earlier reply. -/
theorem arrival_answered (i : Nat) (x : Rx) (hi : r i = .received x) (q : Reply)
    (hq : demandedReply a (pre r i) x = some q) :
    (∃ k y, i < k ∧ r k = .sent y ∧ ReplyOk a (pre r k) y.seg q) ∨
    (∃ q0, Settles a r (i + 1) q q0 ∧
      ∃ k y q', i < k ∧ r k = .sent y ∧ ReplyOk a (pre r k) y.seg q' ∧
        (q' = q0 ∨ q'.coalesces y.seg q0 = true)) := by
  have ho : owedReplies a (pre r (i + 1)) =
      settleOwed a (pre r i) x (owedReplies a (pre r i)) ++ q :: [] := by
    rw [pre_succ, owedReplies_append, hi]
    simp only [owedStep, not_ending_action hv i x hi, Bool.false_eq_true, ↓reduceIte, hq,
      beq_iff_eq, not_rstClose hv i x hi]
  rcases owed_answered hv htime hrep _ (i + 1) _ q [] (Nat.le_refl _) ho with
    ⟨k, y, hk, hy, hr⟩ | ⟨q0, hs, k, y, q', hk, hy, hr, hcov⟩
  · exact .inl ⟨k, y, by omega, hy, hr⟩
  · exact .inr ⟨q0, hs, k, y, q', by omega, hy, hr, hcov⟩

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
    ⟨k, x, _, hk, _⟩ | ⟨k, _, hk⟩
  · unfold silentListener at hk
    split at hk <;> cases hk
  · cases k with
    | zero => cases hk
    | succ k => rw [(silentListener_quiet k).1] at hk; cases hk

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
      (Nat.le_refl _) (by simpa using ho) with h | ⟨q0, hs, k, x, q', hk, hx, hr, hcov⟩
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

#print axioms owedHandshakeReplies_disjoint
#print axioms owedSynAck_ordered
#print axioms owed_grow
#print axioms owed_answered
#print axioms arrival_answered
#print axioms silentListener_valid
#print axioms silentListener_not_repliesSent
#print axioms idleRun_repliesSent
#print axioms idleRun_answered

end TcpProtoSpec.Replies
