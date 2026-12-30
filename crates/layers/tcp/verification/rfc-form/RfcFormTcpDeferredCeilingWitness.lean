import RfcFormTcpCalls.LastRules
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import LayerRfc

/-! # Witness: the TCP form takes a reply dropped at the clock's ceiling

`Tcp::deferred_chosen` at the clock's ceiling (`now >= FAR - 1`) drops the
head owed reply with `take_owed`, as `unsent_chosen` does when IP refuses
it. `MeetsRfc.prepare`'s `deferred` clause (`DeferredThen`) fixes what
crossed for that call as `h ++ [.deferred (callTime now)]`: no `.down` item
and no `.unsent` refusal crosses.

Why the form needs its own event for it: `Kept.down` ties the outputs down
of the log to the `.down` items of what crossed, so after a `.deferred`
crossing the call's events make no output down
(`deferred_crossing_makes_nothing_down`), and `Kept` refuses the unsent or
sent reply after it (`deferred_crossing_refuses_unsentReply`,
`deferred_crossing_refuses_sendReply`). Every other event that takes the
head of the queued replies makes an output down; `droppedReply` is the one
that does not, and it steps only at the ceiling
(`owedStep_takes_head_only_with_down_or_at_ceiling`).

What the form does with it: at the ceiling `2^64 - 2` an `Allowed` log with
a queued reply stays `Allowed` with that reply dropped
(`allowed_droppedReply_snoc`, `witness_closed_reply_dropped_at_ceiling`); at
any other time no log with the drop is `Allowed`
(`witness_droppedReply_below_ceiling_rejected`,
`witness_closed_reply_dropped_below_ceiling_rejected`).
-/

open Machines Machines.Calls
open TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls.DeferredCeilingWitness

variable {Message Secret : Type} {Bl Ab Rq Ur Rd Rf Q A N : Type}
  (cfgOf : Secret → NamedConfig) (secret : Secret) (tolPpm : Nat) (cfg : EndpointConfig)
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
    (a : Arriving) (diffserv : Nat) (reply : Segment) (bytes : Bytes) (reason : IpRefusal)
    (k : Kept (form Message cfgOf secret tolPpm cfg cookies) rd l h) :
    ¬ Kept (form Message cfgOf secret tolPpm cfg cookies) rd
      (l ++ [.unsentReply t' a diffserv reply bytes reason]) (h ++ [Machines.Calls.Ev.deferred t]) := by
  intro k'
  have none := deferred_crossing_makes_nothing_down cfgOf secret tolPpm cfg cookies rd k k'
  simp [CallsEv.down] at none

/-- `Kept` refuses the reply sent after a `.deferred` crossing too. -/
theorem deferred_crossing_refuses_sendReply
    {l : List (CallsEv Message)} {h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {t t' : Nat}
    (a : Arriving) (diffserv : Nat) (reply : Segment) (bytes : Bytes)
    (k : Kept (form Message cfgOf secret tolPpm cfg cookies) rd l h) :
    ¬ Kept (form Message cfgOf secret tolPpm cfg cookies) rd
      (l ++ [.sendReply t' a diffserv reply bytes]) (h ++ [Machines.Calls.Ev.deferred t]) := by
  intro k'
  have none := deferred_crossing_makes_nothing_down cfgOf secret tolPpm cfg cookies rd k k'
  simp [CallsEv.down] at none

/-- Every `owedStep` that takes the head reply off the queue is one of the
four reply events, each of which makes an output down, or the drop at the
clock's ceiling `2^64 - 2`. -/
theorem owedStep_takes_head_only_with_down_or_at_ceiling (st st' : OwedState) (e : CallsEv Message)
    (step : owedStep st e = some st') (q : QueuedReply) (rest : List QueuedReply)
    (head : st.replies = q :: rest) (taken : st'.replies = rest) :
    e.down ≠ [] ∨ e = .droppedReply 18446744073709551614 := by
  have hlen : st'.replies.length + 1 = st.replies.length := by rw [head, taken]; simp
  cases e
  case sendReply | unsentReply | sendConnReply | unsentConnReply => left; simp [CallsEv.down]
  case droppedReply t =>
    right
    by_contra hne
    have ht : t ≠ 18446744073709551614 := fun h => hne (by rw [h])
    simp [owedStep, ht] at step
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

/-- At the clock's ceiling an `Allowed` log with a queued reply stays
`Allowed` with the oldest one dropped (`droppedReply (2^64 - 2)`). -/
theorem allowed_droppedReply_snoc {l : List (CallsEv Message)} {st : OwedState}
    {q : QueuedReply} {rest : List QueuedReply}
    (h : (form Message cfgOf secret tolPpm cfg cookies).Allowed l)
    (hst : owedState l = some st) (hq : st.replies = q :: rest)
    (hle : (form Message cfgOf secret tolPpm cfg cookies).latest l ≤ 18446744073709551614) :
    (form Message cfgOf secret tolPpm cfg cookies).Allowed (l ++ [.droppedReply 18446744073709551614]) ∧
      owedState (l ++ [.droppedReply 18446744073709551614]) = some { st with replies := rest } := by
  obtain ⟨hhost, -, ⟨prs, hprs⟩, hnd, hicmp, hch, hpath⟩ := h
  have hlog : toHostLog (l ++ [CallsEv.droppedReply (Message := Message) 18446744073709551614]) =
      toHostLog l := by
    rw [toHostLog_append]; simp [toHostLog]
  have howed : owedState (l ++ [.droppedReply 18446744073709551614]) = some { st with replies := rest } := by
    rw [owedState_append, hst]
    simp [owedFrom, owedStep, hq]
  refine ⟨⟨?_, ⟨_, howed⟩, ⟨prs, ?_⟩, ?_, ?_, ?_, ?_⟩, howed⟩
  · exact allowedReading_append hhost rfl
  · rw [pendingReports_append, hprs]; rfl
  · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
      (cfg := cfg) (cookies := cookies) hnd hle (fun e he => by
        rw [List.mem_singleton] at he; subst he; rfl)
  · exact unmatchedIcmpOk_append hicmp (fun x hx t e => by
      rw [List.mem_singleton] at hx; subst hx; intro h; cases h)
  · unfold HostChallengeThrottleOk at hch ⊢
    rw [hlog]
    exact hch
  · exact lastRulesOk_append hpath (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rfl)

/-- Below the clock's ceiling no log that drops a reply is `Allowed`. -/
theorem witness_droppedReply_below_ceiling_rejected {t : Nat} (ht : t < 18446744073709551614)
    (l : List (CallsEv Message)) :
    ¬ (form Message cfgOf secret tolPpm cfg cookies).Allowed (l ++ [.droppedReply t]) := by
  intro h
  have := allowed_droppedReply_at_ceiling h t (by simp)
  omega

/-- A closed-port arrival owing a reply, then the reply dropped at the
clock's ceiling: the log stays `Allowed` and owes nothing. -/
theorem witness_closed_reply_dropped_at_ceiling {t : Nat} (a : Arriving) (r : Segment) (bs : Bytes)
    (ht : t ≤ 18446744073709551614)
    (h : (form Message cfgOf secret tolPpm cfg cookies).Allowed [.closedOwe t a r bs]) :
    (form Message cfgOf secret tolPpm cfg cookies).Allowed
        [.closedOwe t a r bs, .droppedReply 18446744073709551614] ∧
      owedState ([.closedOwe t a r bs, .droppedReply 18446744073709551614] : List (CallsEv Message)) =
        some OwedState.empty := by
  have hst : owedState ([.closedOwe t a r bs] : List (CallsEv Message)) =
      some { replies := [.reply a a.s.ip.diffserv r bs], aborts := [] } := by
    simp [owedState, owedFrom, owedStep, OwedState.empty]
  have hle : (form Message cfgOf secret tolPpm cfg cookies).latest [.closedOwe t a r bs] ≤
      18446744073709551614 := by
    simp only [Rfc.latest, form, CallsEv.time, Option.getD_some]
    omega
  obtain ⟨ha, ho⟩ := allowed_droppedReply_snoc cfgOf secret tolPpm cfg cookies h hst rfl hle
  exact ⟨ha, ho⟩

/-- The same arrival with its reply dropped at any time below the ceiling
is refused. -/
theorem witness_closed_reply_dropped_below_ceiling_rejected {t t' : Nat} (a : Arriving)
    (r : Segment) (bs : Bytes) (ht' : t' < 18446744073709551614) :
    ¬ (form Message cfgOf secret tolPpm cfg cookies).Allowed [.closedOwe t a r bs, .droppedReply t'] :=
  witness_droppedReply_below_ceiling_rejected cfgOf secret tolPpm cfg cookies ht' [.closedOwe t a r bs]

end TcpProtoSpec.HostCalls.DeferredCeilingWitness

#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.deferred_crossing_refuses_unsentReply
#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.deferred_crossing_refuses_sendReply
#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.owedStep_takes_head_only_with_down_or_at_ceiling
#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.allowed_droppedReply_snoc
#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.witness_droppedReply_below_ceiling_rejected
#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.witness_closed_reply_dropped_at_ceiling
#print axioms TcpProtoSpec.HostCalls.DeferredCeilingWitness.witness_closed_reply_dropped_below_ceiling_rejected
