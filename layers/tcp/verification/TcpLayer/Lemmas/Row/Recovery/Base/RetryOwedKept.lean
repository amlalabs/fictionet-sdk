import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet

/-! # What a step keeps of `GoBackPending`'s passive-retry reason

The third reason of `GoBackPending` is the passive SYN retry: the ISS is pending again
because a <SYN,ACK> of ours went out and the log owes one again. Of the two log facts, the
<SYN,ACK> sent stays in a log that grows (`ourSyns_synAck_append`); the owed <SYN,ACK> is what
a step has to keep. `RetryOwedKept row' inc inc'` says it does, whenever the new row still has
its ISS pending again. The frame lemmas of `GoBackPending` take it as a premise; its builders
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

/-- The step keeps the <SYN,ACK> the passive retry owes, whenever the new row still has its
ISS pending again. -/
def RetryOwedKept {Bf Rn : Type} (row' : conn.Conn Bf Rn) (inc inc' : Inc Msg) : Prop :=
  HasFourTuple row'.state → row'.send.next.val ≤ row'.send.iss.val →
    row'.send.una.val ≤ row'.send.iss.val → row'.send.iss.val < row'.send.max.val →
    (ourSyns inc.proto).any (·.isSynAck) = true →
    Reply.synAck ∈ owedReplies inc.agreed inc.proto →
    Reply.synAck ∈ owedReplies inc'.agreed inc'.proto

/-- The owed <SYN,ACK> kept outright. -/
theorem RetryOwedKept.of_owed {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      Reply.synAck ∈ owedReplies inc'.agreed inc'.proto) :
    RetryOwedKept row' inc inc' :=
  fun _ _ _ _ _ owed => h owed

/-- The same events. -/
theorem RetryOwedKept.of_eq {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto) :
    RetryOwedKept row' inc inc' :=
  .of_owed fun owed => by rw [agreed, proto]; exact owed

/-- No ISS pending again on the new row. -/
theorem RetryOwedKept.of_not_pending {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : HasFourTuple row'.state → row'.send.next.val ≤ row'.send.iss.val →
      row'.send.una.val ≤ row'.send.iss.val → row'.send.iss.val < row'.send.max.val → False) :
    RetryOwedKept row' inc inc' :=
  fun four next una max _ _ => (h four next una max).elim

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
theorem RetryOwedKept.of_silent {Bf Rn : Type} {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, e.event? = none ∨ ∃ t, e = .wire (.cwndReduced t)) :
    RetryOwedKept row' inc inc' :=
  .of_owed fun owed => by
    change Reply.synAck ∈ owedReplies inc'.agreed (proj (entries inc'.log))
    rw [agreed, log, owedReplies_append_silent _ _ _ silent]
    exact owed

end TcpLayerTopRowRecovery

#print axioms TcpLayerTopRowRecovery.ourSyns_synAck_append
#print axioms TcpLayerTopRowRecovery.owedReplies_append_silent
#print axioms TcpLayerTopRowRecovery.RetryOwedKept.of_silent
