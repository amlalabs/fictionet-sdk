import RfcFormTcpCalls
import LayerRfc

/-! # Witness: the TCP form after a deferral that drops the head owed reply (#442)

`Tcp::deferred_chosen` at the clock's ceiling (`now >= FAR - 1`) drops the
head owed reply with `take_owed`, as `unsent_chosen` does when IP refuses
it. `MeetsRfc.prepare`'s `deferred` clause (`DeferredThen`) fixes what
crossed for that call as `h ++ [.deferred (callTime now)]`: no `.down` item
and no `.unsent` refusal crosses.

The only call-layer events that take a queued reply off `owedState`'s
`replies` are `sendReply`, `unsentReply`, `sendConnReply` and
`unsentConnReply` (`owedStep`), and each makes one output down
(`CallsEv.down`). `Kept.down` ties the outputs down of the log to the
`.down` items of what crossed, so after a `.deferred` crossing the call's
events make no output down (`deferred_crossing_makes_nothing_down`), and
`Kept` refuses the unsent reply after it (`deferred_crossing_refuses_unsentReply`,
and likewise `sendReply`). `Kept.below` refuses `unsentReply` as well for
the TCP reading, whose `deferred` reads nothing (`Reading.deferred` is
`fun _ => none`), while `unsentReply` takes `[.sendError reason]` from below.
-/

open Machines Machines.Calls
open TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls.DeferredCeilingWitness

variable {Message Secret : Type} {Bl Ab Rq Ur Rd Rf Q A N : Type}
  (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
  (cookies : Option Cookie.Tag)
  (rd : Reading (CallsBelow Message) HostForm.Up HostForm.Above HostForm.Down
    (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))

/-- After a `.deferred` crossing, the call's events make no output down. -/
theorem deferred_crossing_makes_nothing_down
    {l es : List (CallsEv Message)} {h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {t : Nat}
    (k : Kept (form Message cfgOf secret tolPpm cfg cookies) rd l h)
    (k' : Kept (form Message cfgOf secret tolPpm cfg cookies) rd (l ++ es) (h ++ [Machines.Calls.Ev.deferred t])) :
    es.flatMap CallsEv.down = [] := by
  have hd : Machines.Calls.downs (h ++ [Machines.Calls.Ev.deferred t]) = Machines.Calls.downs h := by simp [Machines.Calls.downs]
  have before : (Machines.Calls.downs h).length = (l.flatMap CallsEv.down).length := k.down.length_eq
  have after : (Machines.Calls.downs (h ++ [Machines.Calls.Ev.deferred t])).length =
      ((l ++ es).flatMap CallsEv.down).length := k'.down.length_eq
  rw [hd, List.flatMap_append, List.length_append, ← before] at after
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- `Kept` refuses the unsent reply logged after a `.deferred` crossing. -/
theorem deferred_crossing_refuses_unsentReply
    {l : List (CallsEv Message)} {h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {t t' : Nat}
    (a : Arriving) (reply : Segment) (bytes : Bytes) (reason : StackBoundary.SendRefusal)
    (k : Kept (form Message cfgOf secret tolPpm cfg cookies) rd l h) :
    ¬ Kept (form Message cfgOf secret tolPpm cfg cookies) rd
      (l ++ [.unsentReply t' a reply bytes reason]) (h ++ [Machines.Calls.Ev.deferred t]) := by
  intro k'
  have none := deferred_crossing_makes_nothing_down cfgOf secret tolPpm cfg cookies rd k k'
  simp [CallsEv.down] at none

/-- `Kept` refuses the reply sent after a `.deferred` crossing too. -/
theorem deferred_crossing_refuses_sendReply
    {l : List (CallsEv Message)} {h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {t t' : Nat}
    (a : Arriving) (reply : Segment) (bytes : Bytes)
    (k : Kept (form Message cfgOf secret tolPpm cfg cookies) rd l h) :
    ¬ Kept (form Message cfgOf secret tolPpm cfg cookies) rd
      (l ++ [.sendReply t' a reply bytes]) (h ++ [Machines.Calls.Ev.deferred t]) := by
  intro k'
  have none := deferred_crossing_makes_nothing_down cfgOf secret tolPpm cfg cookies rd k k'
  simp [CallsEv.down] at none

/-- Every `owedStep` that changes the queued replies other than by adding
at the back is one of the four reply events, each of which makes an output
down: no event without an output down takes the head reply off. -/
theorem owedStep_takes_head_only_with_down (st st' : OwedState) (e : CallsEv Message)
    (step : owedStep st e = some st') (q : QueuedReply) (rest : List QueuedReply)
    (head : st.replies = q :: rest) (taken : st'.replies = rest) :
    e.down ≠ [] := by
  have hlen : st'.replies.length + 1 = st.replies.length := by rw [head, taken]; simp
  cases e
  case sendReply | unsentReply | sendConnReply | unsentConnReply => simp [CallsEv.down]
  case flushAbort =>
    exfalso
    simp only [owedStep] at step
    split at step
    · simp at step
    · simp only [Option.some.injEq] at step
      subst step
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
  case host =>
    exfalso
    simp only [owedStep] at step
    split at step
    · simp only [Option.some.injEq] at step
      subst step
      omega
    · simp at step
  all_goals
    exfalso
    simp only [owedStep, Option.some.injEq] at step
    subst step
    (try simp only [List.length_append, List.length_cons, List.length_nil] at hlen); omega

end TcpProtoSpec.HostCalls.DeferredCeilingWitness

#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.deferred_crossing_refuses_unsentReply
#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.deferred_crossing_refuses_sendReply
#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.owedStep_takes_head_only_with_down
