import RfcFormTcpUniq
import TcpProtoSpec.HandshakeDebt

/-! # The owed list while our SYN has not gone

`owedReplies_head_synAck_of_iss_none_le`: along a valid log (`ValidTraceUntimed`) that has not
ended, at every prefix where no SYN of ours has gone (`(sndState a _).iss = none`), the replies
owed are resets only (before the peer's SYN is processed) or resets followed by the `<SYN,ACK>`
the peer's SYN demanded. The prefix may be the whole log when it awaits no `rstClose` reset and
has no pending abort (the facts the next entry would give). Moved here from
`TcpLayerTopCloseArriveCommon` (where it covered proper prefixes only) for the owed-replies clause
of the row emit (`TcpLayerTopEmitSendHOwedReply`).

`sndState_iss_none_of_ourSyns_nil`: with no SYN of ours in the log, no ISS is recorded. -/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopOwedHeadUnsentSyn

theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none :=
  SendStream.iss_none_of_ourSyns_nil p h

theorem owedReplies_head_synAck_of_iss_none_le {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hne : ended p = false) :
    ∀ n ≤ p.length,
      (n < p.length ∨ (awaitingRstClose p = false ∧ pendingAbort a p = false)) →
      (sndState a (p.take n)).iss = none →
      ((peerSyn (p.take n)).isNone = true ∧
        ∀ q ∈ owedReplies a (p.take n), ∃ o, q = .rst o) ∨
      ((peerSyn (p.take n)).isSome = true ∧
        ∃ rsts rest, owedReplies a (p.take n) = rsts ++ .synAck :: rest ∧
          ∀ q ∈ rsts, ∃ o, q = .rst o) := by
  intro n bound live iss
  have priorEvents : ∀ pe ∈ withPrefix (p.take n), EventOk net (cfgOf secret) a pe :=
    fun _ member => hvu.event_ok (Progress.withPrefix_take_subset p n member)
  have ⟨open_, settled, noAbort⟩ :
      ended (p.take n) = false ∧ awaitingRstClose (p.take n) = false ∧ pendingAbort a (p.take n) = false := by
    by_cases proper : n < p.length
    · let next := p[n]'proper
      have member := HostCalls.Uniq.mem_withPrefix_of_getElem? p (List.getElem?_eq_getElem proper)
      obtain ⟨_, beforeEnd, onReset, onAbort, _⟩ := hvu.event_ok member
      have quiet := List.any_eq_false.mp hne (p.take n, next) member
      refine ⟨beforeEnd, Bool.eq_false_iff.mpr (fun waiting => ?_), Bool.eq_false_iff.mpr (fun abort => ?_)⟩
      · obtain ⟨sent, event⟩ := onReset waiting
        rw [event] at quiet
        exact quiet waiting
      · obtain ⟨date, event⟩ := onAbort abort
        rw [event] at quiet
        exact quiet rfl
    · rw [List.take_of_length_le (Nat.le_of_not_lt proper)]
      exact ⟨hne, live.resolve_left proper⟩
  rcases SendStream.owedReplies_of_iss_none priorEvents iss open_ settled noAbort with
    ⟨none, resets⟩ | ⟨rsts, tail, resets, queue⟩
  · left
    exact ⟨by cases peer : peerSyn (p.take n) <;> simp_all, resets⟩
  · right
    refine ⟨?_, rsts, tail, queue, resets⟩
    cases peer : peerSyn (p.take n) with
    | some _ => rfl
    | none =>
      have pending : Reply.synAck ∈ owedReplies a (p.take n) := by rw [queue]; simp
      exact False.elim (((Replies.owedHandshakeReplies_disjoint _ priorEvents).1 peer .synAck pending).1 rfl)

end TcpLayerTopOwedHeadUnsentSyn
