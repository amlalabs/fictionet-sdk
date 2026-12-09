import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp

/-! # What a step keeps of `GoBackPending`'s passive-retry reason

The third reason of `GoBackPending` is the passive SYN retry: the ISS is pending again
because a <SYN,ACK> of ours went out and the log owes one again. Of the two log facts, the
<SYN,ACK> sent stays in a log that grows (`ourSyns_synAck_append`); the owed <SYN,ACK> is what
a step has to keep. `RetryOwedKept row row' inc inc'` says it does, whenever the old and the
new row both have the ISS pending again. The frame lemmas of `GoBackPending` take it as a premise; its builders
cover a log that keeps its events (`of_eq`), entries that keep the owed replies
(`of_silent`), and a step that leaves no ISS pending (`of_not_pending`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- A <SYN,ACK> of ours stays in a log that grows. -/
theorem ourSyns_synAck_append {tr es : List (Entry Msg)}
    (h : (ourSyns (proj tr)).any (·.isSynAck) = true) :
    (ourSyns (proj (tr ++ es))).any (·.isSynAck) = true := by
  have hp : proj (tr ++ es) = proj tr ++ proj es := by
    unfold proj; rw [List.filterMap_append]
  rw [hp]
  unfold ourSyns txs at h ⊢
  rw [List.filterMap_append, List.map_append, List.filter_append, List.any_append, h,
    Bool.true_or]

/-- The step keeps the <SYN,ACK> the passive retry owes, whenever the old row and the new
row both have the ISS pending again (SND.NXT and SND.UNA at or below it, SND.MAX past it). -/
def RetryOwedKept {Bf Rn : Type} (row row' : conn.Conn Bf Rn) (inc inc' : Inc Msg) : Prop :=
  HasFourTuple row'.state → row'.send.next.val ≤ row'.send.iss.val →
    row'.send.una.val ≤ row'.send.iss.val → row'.send.iss.val < row'.send.max.val →
    row.send.next.val ≤ row.send.iss.val → row.send.una.val ≤ row.send.iss.val →
    row.send.iss.val < row.send.max.val →
    (ourSyns inc.proto).any (·.isSynAck) = true →
    Reply.synAck ∈ owedReplies inc.agreed inc.proto →
    Reply.synAck ∈ owedReplies inc'.agreed inc'.proto

/-- The owed <SYN,ACK> kept outright. -/
theorem RetryOwedKept.of_owed {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      Reply.synAck ∈ owedReplies inc'.agreed inc'.proto) :
    RetryOwedKept row row' inc inc' :=
  fun _ _ _ _ _ _ _ _ owed => h owed

/-- The same events. -/
theorem RetryOwedKept.of_eq {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto) :
    RetryOwedKept row row' inc inc' :=
  .of_owed fun owed => by rw [agreed, proto]; exact owed

/-- No ISS pending again on the new row. -/
theorem RetryOwedKept.of_not_pending {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : HasFourTuple row'.state → row'.send.next.val ≤ row'.send.iss.val →
      row'.send.una.val ≤ row'.send.iss.val → row'.send.iss.val < row'.send.max.val → False) :
    RetryOwedKept row row' inc inc' :=
  fun four next una max _ _ _ _ _ => (h four next una max).elim

/-- No ISS pending again on the old row. -/
theorem RetryOwedKept.of_not_pending_old {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg}
    (h : row.send.next.val ≤ row.send.iss.val → row.send.una.val ≤ row.send.iss.val →
      row.send.iss.val < row.send.max.val → False) :
    RetryOwedKept row row' inc inc' :=
  fun _ _ _ _ next una max _ _ => (h next una max).elim

/-- No <SYN,ACK> of ours in the old log. -/
theorem RetryOwedKept.of_no_synAck {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} (h : (ourSyns inc.proto).any (·.isSynAck) = false) :
    RetryOwedKept row row' inc inc' :=
  fun _ _ _ _ _ _ _ sent _ => Bool.noConfusion (h.symm.trans sent)

/-- An entry that is no event, or a congestion window reduction, keeps the owed replies. -/
theorem owedReplies_snoc_silent (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (silent : e.event? = none ∨ ∃ t, e = .wire (.cwndReduced t)) :
    owedReplies a (proj (tr ++ [e])) = owedReplies a (proj tr) := by
  rcases silent with none | ⟨t, rfl⟩
  · rw [proj_snoc_none tr e none]
  · rw [proj_snoc_cwnd, TcpProtoSpec.ResetProgress.owedReplies_append]
    rfl

/-- Entries that are no events, or congestion window reductions, keep the owed replies. -/
theorem owedReplies_append_silent (a : Agreed) (tr es : List (Entry Msg))
    (silent : ∀ e ∈ es, e.event? = none ∨ ∃ t, e = .wire (.cwndReduced t)) :
    owedReplies a (proj (tr ++ es)) = owedReplies a (proj tr) := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => silent x (List.mem_cons_of_mem e hx)),
      owedReplies_snoc_silent a tr e (silent e List.mem_cons_self)]

/-- A log grown by entries that are no events, or congestion window reductions. -/
theorem RetryOwedKept.of_silent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, e.event? = none ∨ ∃ t, e = .wire (.cwndReduced t)) :
    RetryOwedKept row row' inc inc' :=
  .of_owed fun owed => by
    change Reply.synAck ∈ owedReplies inc'.agreed (proj (entries inc'.log))
    rw [agreed, log, owedReplies_append_silent _ _ _ silent]
    exact owed

private theorem proj_snoc_received_entry (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
  unfold proj
  rw [List.filterMap_append]
  simp [Entry.event?]

/-- An arrival that neither resets, returns to LISTEN, reopens nor closes by a reset, and does
not establish the connection, keeps an owed <SYN,ACK> (`owedStep`, `settleOwed`,
`mem_queueDemand`). -/
theorem synAck_owed_snoc_received {a : Agreed} {p : List Event} {x : Rx}
    (keep : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .replyRst ∨
      x.d.action = .process)
    (notEnter : entersEstablished a p x = false)
    (h : Reply.synAck ∈ owedReplies a p) : Reply.synAck ∈ owedReplies a (p ++ [.received x]) := by
  rw [TcpProtoSpec.ResetProgress.owedReplies_append]
  have settle : settleOwed a p x (owedReplies a p) = owedReplies a p := by
    simp [settleOwed, notEnter]
  have flush : (x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen) = false := by
    rcases keep with e | e | e | e <;> rw [e] <;> rfl
  have close : (x.d.action == .rstClose) = false := by
    rcases keep with e | e | e | e <;> rw [e] <;> rfl
  show Reply.synAck ∈ (match Event.received x with
    | .received x => _ | .sent x => _ | .closed _ _ => _ | .cwndReduced _ => _
    | .pathMtuReduced _ _ => _ | .pathMtuConfirmed _ _ => _ | .pathProbeRequested _ _ _ => _
    | .closeRequested _ => _ : List Reply)
  simp only [flush, Bool.false_eq_true, ↓reduceIte]
  cases demandedReply a p x with
  | none => rw [settle]; exact h
  | some r =>
    simp only [close, Bool.false_eq_true, ↓reduceIte]
    rw [settle]
    exact mem_queueDemand.mpr (.inl h)

/-- A log grown by an arrival of that kind and entries that are no events or congestion
window reductions. -/
theorem RetryOwedKept.of_received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (silent : ∀ e ∈ es, e.event? = none ∨ ∃ t, e = .wire (.cwndReduced t))
    (keep : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .replyRst ∨
      x.d.action = .process)
    (notEnter : row'.send.una.val ≤ row'.send.iss.val →
      entersEstablished inc.agreed inc.proto x = false) :
    RetryOwedKept row row' inc inc' := fun _ _ una _ _ _ _ _ owed => by
  change Reply.synAck ∈ owedReplies inc'.agreed (proj (entries inc'.log))
  rw [agreed, log, show entries inc.log ++ .received x m :: es =
      (entries inc.log ++ [.received x m]) ++ es by simp,
    owedReplies_append_silent _ _ _ silent, proj_snoc_received_entry]
  exact synAck_owed_snoc_received keep (notEnter una) owed

/-- An arrival that is not processed does not establish the connection. -/
theorem entersEstablished_nonProcess {a : Agreed} {p : List Event} {x : Rx}
    (hne : x.d.action ≠ .process) : entersEstablished a p x = false := by
  unfold entersEstablished
  rw [TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
  cases hph : (phase a p == .synReceived)
  · rfl
  · have ph : phase a p = .synReceived := by simpa using hph
    have he : established a p = false := by
      unfold phase at ph
      cases he : established a p
      · rfl
      · simp [he] at ph
    rw [he]; rfl

/-- A log grown by one arrival that is dropped or answered with an ACK or a reset. -/
theorem RetryOwedKept.of_received_nonProcess {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.received x m])
    (keep : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .replyRst) :
    RetryOwedKept row row' inc inc' :=
  .of_received agreed [] log (by simp) (keep.imp_right fun h => h.imp_right .inl)
    (fun _ => entersEstablished_nonProcess (by rcases keep with e | e | e <;> rw [e] <;> decide))

/-- A log grown by one wire event that keeps the owed replies. -/
theorem RetryOwedKept.of_wire {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {ev : Event} (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.wire ev])
    (keep : ∀ o p, owedStep inc.agreed o (p, ev) = o) :
    RetryOwedKept row row' inc inc' :=
  .of_owed fun owed => by
    change Reply.synAck ∈ owedReplies inc'.agreed (proj (entries inc'.log))
    have hp : proj (entries inc.log ++ [.wire ev]) = proj (entries inc.log) ++ [ev] := by
      unfold proj; rw [List.filterMap_append]; rfl
    rw [agreed, log, hp, TcpProtoSpec.ResetProgress.owedReplies_append, keep]
    exact owed

end TcpLayerTopRowRecovery

#print axioms TcpLayerTopRowRecovery.ourSyns_synAck_append
#print axioms TcpLayerTopRowRecovery.owedReplies_append_silent
#print axioms TcpLayerTopRowRecovery.RetryOwedKept.of_silent
