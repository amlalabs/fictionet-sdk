import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import TcpProtoSpec.Replies
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # TcpLayerTopTimersRowEmitResidual: owed acknowledgments and the ACK allowance

`owed_noAck_of_allowance_zero`: on a log whose every event is correct after the ones before
(`EventOk`), once the arrival credit of `ackAllowance` is spent no owed reply is an
acknowledgment (`Reply.isAck`). Every owed reply comes from an arrival, which gives credit; a
sent segment that spends the last credit, a bare ACK or an ACK-bearing segment without SYN,
answers the oldest owed reply (`SendRules`), which is then an acknowledgment, and with it every
other owed acknowledgment (`Reply.coalesces`); any other event removes owed replies or leaves
them and the credit alone (RFC 5681 section 4.2, RFC 9293 section 3.10.7.4). -/

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc)
open TcpLayerTopTimersSendRfc (ackAllowance_snoc_sent owedReplies_snoc_sent)
set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

section AckAllow

private theorem removeAnsweredRst_sub (s : Segment) :
    ∀ (o o' : List Reply), removeAnsweredRst s o = some o' → ∀ q ∈ o', q ∈ o
  | [], _, h => by simp [removeAnsweredRst] at h
  | r :: rest, o', h => by
    intro q hq
    cases r with
    | rst orig =>
      unfold removeAnsweredRst at h
      split at h
      · obtain rfl := Option.some.inj h
        exact List.mem_cons_of_mem _ hq
      · obtain ⟨o2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases List.mem_cons.mp hq with e | e
        · exact e ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (removeAnsweredRst_sub s rest o2 h2 q e)
    | ack n | ackData | synAck =>
      unfold removeAnsweredRst at h
      obtain ⟨o2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hq with e | e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (removeAnsweredRst_sub s rest o2 h2 q e)

/-- A sent segment only removes owed replies. -/
private theorem owedStep_sent_sub (a : Agreed) (o : List Reply) (p : List Event) (x : Tx) :
    ∀ q ∈ owedStep a o (p, .sent x), q ∈ o := by
  intro q hq
  unfold owedStep at hq
  dsimp only at hq
  split at hq
  · split at hq
    · exact removeAnsweredRst_sub x.seg o _ (by assumption) q hq
    · split at hq
      · cases hq
      · rename_i r rest _
        split at hq
        · exact List.mem_cons_of_mem _ (List.mem_filter.mp hq).1
        · exact List.mem_cons_of_mem _ hq
  · split at hq
    · cases hq
    · rename_i r rest
      split at hq
      · exact (List.mem_filter.mp hq).1
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp hq).1

/-- A non-RST, non-SYN segment sent after the log answers the oldest owed reply, an
acknowledgment, and so discharges every owed acknowledgment. -/
private theorem owedStep_sent_noAck {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {x : Tx} (hok : EventOk net cfg a (p, .sent x))
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false) :
    ∀ q ∈ owedStep a (owedReplies a p) (p, .sent x), q.isAck = false := by
  intro q hq
  have hrules : SendRules net cfg a p x := hok.2.2.2.2.2.2.2.1
  have hc := hrules.2.2.1
  cases ho : owedReplies a p with
  | nil =>
    rw [ho] at hq
    simp [owedStep, hrst] at hq
  | cons r rest =>
    rw [ho] at hc hq
    simp only [owedStep, hrst, Bool.false_eq_true, ↓reduceIte] at hq
    by_cases retried : retryAckForm a p x.seg (r :: rest) = true
    · simp only [retried, ↓reduceIte] at hq
      simpa using (List.mem_filter.mp hq).2
    simp only [retried, Bool.false_eq_true, ↓reduceIte] at hq
    rcases hc with hrep | ⟨hr, -⟩ | ⟨hr, -⟩ | retry
    · cases r with
      | ack n =>
        have h := (List.mem_filter.mp hq).2
        simp only [Reply.coalesces, Bool.not_eq_true', Bool.or_eq_false_iff] at h
        exact h.1
      | ackData =>
        have h := (List.mem_filter.mp hq).2
        simpa [Reply.coalesces] using h
      | synAck =>
        have h : x.seg.header.flags.syn = true := hrep.1
        rw [hsyn] at h; cases h
      | rst o =>
        have h : x.seg.header.flags.rst = true := hrep.2.2.2.1
        rw [hrst] at h; cases h
    · rw [hrst] at hr; cases hr
    · rw [hrst] at hr; cases hr
    · exact absurd retry retried

/-- An event that is neither sent nor received leaves the ACK credit alone. -/
private theorem ackAllowance_snoc_other (a : Agreed) (p : List Event) (e : Event)
    (hs : ∀ x, e ≠ .sent x) (hr : ∀ x, e ≠ .received x) :
    ackAllowance a (p ++ [e]) = ackAllowance a p := by
  unfold ackAllowance
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent x => exact absurd rfl (hs x)
  | received x => exact absurd rfl (hr x)
  | _ => rfl

/-- An event that is neither sent nor received adds no owed reply. -/
private theorem owed_snoc_other_sub (a : Agreed) (p : List Event) (e : Event)
    (hs : ∀ x, e ≠ .sent x) (hr : ∀ x, e ≠ .received x) :
    ∀ q ∈ owedReplies a (p ++ [e]), q ∈ owedReplies a p := by
  intro q hq
  unfold owedReplies at hq ⊢
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hq
  cases e with
  | sent x => exact absurd rfl (hs x)
  | received x => exact absurd rfl (hr x)
  | closed _ _ => simp [owedStep] at hq
  | _ => exact hq

/-- The log sent no <SYN,ACK>. -/
abbrev NoSynAckSent (p : List Event) : Prop := (ourSyns p).any (·.isSynAck) = false

private theorem noSynAckSent_left {p : List Event} {e : Event} (h : NoSynAckSent (p ++ [e])) :
    NoSynAckSent p := by
  have append : ourSyns (p ++ [e]) = ourSyns p ++ ourSyns [e] := by
    simp [ourSyns, txs, List.filterMap_append]
  unfold NoSynAckSent at h ⊢
  rw [append, List.any_append, Bool.or_eq_false_iff] at h
  exact h.1

private theorem noSynAckSent_of_mem {p q : List Event} {e : Event} (m : (q, e) ∈ withPrefix p)
    (h : NoSynAckSent p) : NoSynAckSent q := by
  induction p using List.reverseRecOn with
  | nil => simp [withPrefix, withPrefixAux] at m
  | append_singleton p last ih =>
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at m
    rcases m with m | same
    · exact ih m (noSynAckSent_left h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact noSynAckSent_left h

/-- A segment whose reply the pacing withheld demands nothing. -/
theorem demandedReply_of_withheld {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {x : Rx} (recv : RecvOk net cfg a p x) (withheld : x.replyWithheld = true) :
    demandedReply a p x = none := by
  have parts := withheld
  simp only [Rx.replyWithheld, zeroWindowEmptyAck, Bool.and_eq_true, beq_iff_eq] at parts
  obtain ⟨⟨⟨⟨action, verdict⟩, -⟩, -⟩, -⟩ := parts
  have handshake : ∀ q, (q = .synAck ∨ q = .ackData) → demandedReply a p x ≠ some q := by
    intro q kind demanded
    obtain ⟨noPeer, first⟩ := Replies.demandedHandshake_firstPeerSyn recv kind demanded
      (fun reply => by rw [action] at reply; cases reply)
    have syn : x.seg.isSyn = true := by
      have found := List.find?_some (by unfold peerSyn at first; exact first)
      simp only [Bool.and_eq_true] at found
      exact found.1
    have judged := recv.2.2.2.1
    rw [verdict] at judged
    simp [rxEffect, noPeer, syn, action] at judged
  cases demanded : demandedReply a p x with
  | none => rfl
  | some q =>
    have shown := demanded
    unfold demandedReply at shown
    rw [action] at shown
    cases hp : phase a p <;> simp only [hp, verdict, withheld] at shown
    all_goals first
      | (simp at shown; done)
      | (split at shown
         · split at shown
           · exact absurd demanded (handshake q (.inr (Option.some.inj shown).symm))
           · cases shown
         · exact absurd demanded (handshake q (.inl (Option.some.inj shown).symm)))
      | exact absurd demanded (handshake q (.inl (Option.some.inj shown).symm))

/-- **Spent credit, no owed acknowledgment.** Before the first <SYN,ACK> goes
out none is owed either: it would become an owed ACK once our SYN is
acknowledged (`settleOwed`). `noRetry`: until then the peer's SYN is not
answered as a retry, since only a passive open does so and it sends no SYN of
its own. -/
theorem owed_noAck_of_allowance_zero {net : Network} {cfg : LocalConfig} {a : Agreed}
    (p : List Event) (hok : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (noRetry : ∀ q x, (q, .received x) ∈ withPrefix p → NoSynAckSent q →
      x.d.action = .replyAck → passiveSynRetry a q x = false)
    (h0 : (ackAllowance a p).1 = 0) : ∀ q ∈ owedReplies a p, q.isAck = false := by
  suffices inv : (∀ q ∈ owedReplies a p, q.isAck = false) ∧
      (NoSynAckSent p → Reply.synAck ∉ owedReplies a p) from inv.1
  induction p using List.reverseRecOn with
  | nil => simp [owedReplies, withPrefix, withPrefixAux]
  | append_singleton p e ih =>
    have hokp : ∀ pe ∈ withPrefix p, EventOk net cfg a pe := fun pe m =>
      hok pe (by rw [withPrefix_snoc]; exact List.mem_append_left _ m)
    have retryp := fun q x m => noRetry q x (by rw [withPrefix_snoc]; exact List.mem_append_left _ m)
    have hoke : EventOk net cfg a (p, e) := hok _ (by rw [withPrefix_snoc]; simp)
    cases e
    case sent x =>
      rw [ackAllowance_snoc_sent] at h0
      rw [owedReplies_snoc_sent]
      dsimp only at h0
      have hsub := owedStep_sent_sub a (owedReplies a p) p x
      -- An ACK that spends credit leaves no <SYN,ACK> owed before the first went out.
      have spent : x.seg.header.flags.rst = false → x.seg.header.flags.syn = false →
          (∀ q ∈ owedStep a (owedReplies a p) (p, .sent x), q.isAck = false) ∧
          (NoSynAckSent (p ++ [.sent x]) →
            Reply.synAck ∉ owedStep a (owedReplies a p) (p, .sent x)) := by
        intro hr hs
        refine ⟨owedStep_sent_noAck hoke hr hs, fun none_ member => ?_⟩
        have noneP := noSynAckSent_left none_
        have inOwed := hsub _ member
        have ordered := Replies.owedSynAck_ordered p hokp (fun q y m => retryp q y m (by
          exact noSynAckSent_of_mem m noneP))
        have hc := (show SendRules net cfg a p x from hoke.2.2.2.2.2.2.2.1).2.2.1
        cases ho : owedReplies a p with
        | nil => rw [ho] at inOwed; cases inOwed
        | cons r rest =>
          rw [ho] at hc inOwed ordered
          rcases hc with hrep | ⟨hr', -⟩ | ⟨hr', -⟩ | retry
          · have kind : r.isAck = true := by
              cases r with
              | ack _ | ackData => rfl
              | synAck => have h : x.seg.header.flags.syn = true := hrep.1; rw [hs] at h; cases h
              | rst o => have h : x.seg.header.flags.rst = true := hrep.2.2.2.1; rw [hr] at h; cases h
            rcases List.mem_cons.mp inOwed with same | later
            · rw [← same] at kind; cases kind
            · obtain ⟨o, rfl⟩ := (List.pairwise_cons.mp ordered).1 _ later rfl
              cases kind
          · rw [hr] at hr'; cases hr'
          · rw [hr] at hr'; cases hr'
          · unfold NoSynAckSent at noneP
            cases r <;> simp only [retryAckForm, noneP, Bool.and_false, Bool.false_and,
              Bool.false_eq_true] at retry
      split_ifs at h0 with hb hpos hc
      · exact spent (by unfold bareAck at hb; cases h : x.seg.header.flags.rst <;> simp_all)
          (by unfold bareAck at hb; cases h : x.seg.header.flags.syn <;> simp_all)
      · exact spent (by unfold bareAck at hb; cases h : x.seg.header.flags.rst <;> simp_all)
          (by unfold bareAck at hb; cases h : x.seg.header.flags.syn <;> simp_all)
      · exact spent (by cases h : x.seg.header.flags.rst <;> simp_all)
          (by cases h : x.seg.header.flags.syn <;> simp_all)
      · have before := ih hokp retryp h0
        exact ⟨fun q m => before.1 q (hsub q m),
          fun none_ m => before.2 (noSynAckSent_left none_) (hsub _ m)⟩
    case received x =>
      cases withheld : x.replyWithheld with
      | false =>
        exfalso
        unfold ackAllowance at h0
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h0
        dsimp only at h0
        rw [withheld] at h0
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        split at h0 <;> simp at h0
      | true =>
        have credit : (ackAllowance a p).1 = 0 := by
          unfold ackAllowance at h0
          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h0
          dsimp only at h0
          rw [withheld] at h0
          exact h0
        have before := ih hokp retryp credit
        have action : x.d.action = .process := by
          simp only [Rx.replyWithheld, zeroWindowEmptyAck, Bool.and_eq_true, beq_iff_eq] at withheld
          exact withheld.1.1.1.1
        have step : owedReplies a (p ++ [.received x]) = settleOwed a p x (owedReplies a p) := by
          rw [ResetProgress.owedReplies_append]
          simp [owedStep, action, demandedReply_of_withheld hoke.recv_ok withheld]
        have sub : ∀ q ∈ owedReplies a (p ++ [.received x]), q ∈ owedReplies a p := by
          intro q m
          rw [step] at m
          by_cases none_ : NoSynAckSent p
          · rwa [settleOwed_of_no_synAck a p x (before.2 none_)] at m
          · unfold settleOwed at m
            split at m
            · rw [ite_eq_left (by simpa using none_)] at m
              exact (List.mem_filter.mp m).1
            · exact m
        exact ⟨fun q m => before.1 q (sub q m), fun none_ m => before.2 (noSynAckSent_left none_) (sub _ m)⟩
    all_goals
      rw [ackAllowance_snoc_other a p _ (fun x h => by cases h) (fun x h => by cases h)] at h0
      have before := ih hokp retryp h0
      exact ⟨fun q m => before.1 q
          (owed_snoc_other_sub a p _ (fun x h => by cases h) (fun x h => by cases h) _ m),
        fun none_ m => before.2 (noSynAckSent_left none_)
          (owed_snoc_other_sub a p _ (fun x h => by cases h) (fun x h => by cases h) _ m)⟩

end AckAllow

end TcpLayerTopTimersRowEmitResidual
