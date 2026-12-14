import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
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

/-- **Spent credit, no owed acknowledgment.** -/
theorem owed_noAck_of_allowance_zero {net : Network} {cfg : LocalConfig} {a : Agreed} :
    ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
      (ackAllowance a p).1 = 0 → ∀ q ∈ owedReplies a p, q.isAck = false := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro _ _ q hq
    simp [owedReplies, withPrefix, withPrefixAux] at hq
  | append_singleton p e ih =>
    intro hok h0 q hq
    have hokp : ∀ pe ∈ withPrefix p, EventOk net cfg a pe := fun pe m =>
      hok pe (by rw [withPrefix_snoc]; exact List.mem_append_left _ m)
    have hoke : EventOk net cfg a (p, e) := hok _ (by rw [withPrefix_snoc]; simp)
    cases e
    case sent x =>
      rw [ackAllowance_snoc_sent] at h0
      rw [owedReplies_snoc_sent] at hq
      dsimp only at h0
      have hsub := owedStep_sent_sub a (owedReplies a p) p x q hq
      split_ifs at h0 with hb hpos hc
      · have hr : x.seg.header.flags.rst = false := by
          unfold bareAck at hb; cases h : x.seg.header.flags.rst <;> simp_all
        have hs : x.seg.header.flags.syn = false := by
          unfold bareAck at hb; cases h : x.seg.header.flags.syn <;> simp_all
        exact owedStep_sent_noAck hoke hr hs q hq
      · exact ih hokp (by omega) q hsub
      · have hr : x.seg.header.flags.rst = false := by
          cases h : x.seg.header.flags.rst <;> simp_all
        have hs : x.seg.header.flags.syn = false := by
          cases h : x.seg.header.flags.syn <;> simp_all
        exact owedStep_sent_noAck hoke hr hs q hq
      · exact ih hokp h0 q hsub
    case received x =>
      exfalso
      unfold ackAllowance at h0
      rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h0
      dsimp only at h0
      split at h0 <;> simp at h0
    all_goals
      rw [ackAllowance_snoc_other a p _ (fun x h => by cases h) (fun x h => by cases h)] at h0
      exact ih hokp h0 q (owed_snoc_other_sub a p _ (fun x h => by cases h) (fun x h => by cases h) q hq)

end AckAllow

end TcpLayerTopTimersRowEmitResidual
