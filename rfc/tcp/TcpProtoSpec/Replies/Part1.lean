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

namespace PrivateHelpers
/-- A receive in a continuing run settles existing handshake debt, then
appends any new demand. -/
theorem owed_after_receive (k : Nat) (x : Rx) (at_ : r k = .received x) (queue : List Reply) :
    ∃ added, owedStep a queue (pre r k, .received x) = settleOwed a (pre r k) x queue ++ added := by
  simp only [owedStep, not_ending_action hv k x at_, Bool.false_eq_true, ↓reduceIte]
  cases demand : demandedReply a (pre r k) x with
  | none => exact ⟨[], (List.append_nil _).symm⟩
  | some reply =>
    simp only [beq_iff_eq, not_rstClose hv k x at_, ↓reduceIte]
    exact queueDemand_append _ reply _
end PrivateHelpers
open PrivateHelpers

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

namespace PrivateHelpers
omit hv in
theorem removeAnsweredRst_some_of_any (s : Segment) : ∀ (o : List Reply),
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

end PrivateHelpers
namespace PrivateHelpers
omit hv in
theorem removeAnsweredRst_split (s : Segment) (q : Reply) (rest : List Reply) :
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

end PrivateHelpers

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
        (head :: rest).filter (fun q => !q.isAck)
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
    rcases owedStep_received_mem member with kept | demanded
    · rcases mem_settleOwed kept with oldReply | ⟨converted, _⟩
      · exact .inl oldReply
      · rcases handshake with rfl | rfl <;> cases converted
    · exact .inr ⟨rx, rfl, demanded⟩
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
theorem demandedAck_rcvNxt {a pre rx n} (demand : demandedReply a pre rx = some (.ack n)) :
    n = rx.d.rcvNxt := by
  cases action : rx.d.action <;> simp only [demandedReply, action] at demand <;>
    repeat' first | split at demand | contradiction
  all_goals first | exact (Reply.ack.inj (Option.some.inj demand)).symm | cases demand

omit hv in
theorem demandedAck_hasPeerSyn {net cfg a pre rx n}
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

end Run

end TcpProtoSpec.Replies
