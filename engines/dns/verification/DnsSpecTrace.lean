import DnsSatisfiable
import DnsMemory

/-! # A spec run that sends, answers and sends again

A run of the spec from its start under the admitted configuration
`creditConfig` of `DnsSatisfiable`, every input one the layers below can
supply (`Reachable`): a lookup, its draw and a tick send a UDP query
(`reach_send`), the drain hands it to UDP (`reach_drain`), the answer
finishes the lookup and writes its RTT row (`reach_answer`), and a second
lookup for the same name is sent with the RTT-based retry delay
(`reach_sent`). The engine's run from `Dns::new`
(`DnsEngineRust.Witness.send_run`) passes through `afterSend d` and
`afterDrain d`, and the layer witness (`DnsLayers`) starts from these
states. -/

open DnsEngine.Satisfiable (creditConfig creditConfig_admitted lookupReq lookupReq_valid pending0
  afterEntropy drawId drawPort sentAttempt sentAttempt_allowed afterSend afterSend_output afterDrain
  queryRoute replyMsg replyBytes replyBytes_decode queryMatches reply_classify upstream clientAddr
  source cachedReady pendingSent queryOut lookupResult wwwQuestion wwwAddress www)

namespace DnsEngine.Trace

abbrev Reach := DnsEngine.Interface.Reachable creditConfig

/-! ## The spec trace -/

theorem reach_lookup : Reach { lookups := [pending0] } := by
  have ht := DnsEngine.Transition.lookup (cfg := creditConfig) {} lookupReq lookupReq_valid
    (by decide) (by decide)
  have heq : DnsEngine.beginLookup creditConfig {} lookupReq = { lookups := [pending0] } := by decide
  rw [heq] at ht
  exact .step (i := .lookup lookupReq) .start trivial ht

theorem reach_entropy : Reach afterEntropy := by
  have ht := DnsEngine.Transition.entropy (cfg := creditConfig) { lookups := [pending0] } drawId drawPort
  have heq : ({ ({ lookups := [pending0] } : DnsEngine.State) with
      draws := ([] : List (Fin (2^16) × Fin (2^16))) ++ [(drawId, drawPort)] } : DnsEngine.State) =
      afterEntropy := by decide
  rw [heq] at ht
  exact .step (i := .entropy drawId drawPort) reach_lookup rfl ht

/-- The scheduling pass of a tick that sends `a` to `upstream` for the one
lookup `p` of `s`, when nothing expires and nothing else is held. -/
theorem tick_send {s : DnsEngine.State} {p : DnsEngine.Pending} {a : DnsEngine.Attempt} {d : Nat}
    (hadv : DnsEngine.advance creditConfig s 0 = s) (hl : s.lookups = [p])
    (hsend : DnsEngine.SendAllowed creditConfig s p upstream a d)
    (hasked : (DnsEngine.sentState creditConfig s p a upstream d).asked = [])
    (hidle : DnsEngine.closeIdle creditConfig (DnsEngine.sentState creditConfig s p a upstream d) =
      DnsEngine.sentState creditConfig s p a upstream d) :
    DnsEngine.Transition creditConfig s (.tick 0) none
      (DnsEngine.sentState creditConfig s p a upstream d) := by
  have hs : DnsEngine.Service creditConfig (DnsEngine.advance creditConfig s 0).lookups
      (DnsEngine.advance creditConfig s 0) (DnsEngine.sentState creditConfig s p a upstream d) := by
    rw [hadv, hl]
    exact .cons p [] _ _ _ (.send s upstream a d hsend) (.nil _)
  have ht := DnsEngine.Transition.tick _ _ _ 0 hs (.done _ hasked)
  rwa [hidle] at ht

theorem reach_send : Reach (afterSend 7500) := by
  have ht := tick_send (s := afterEntropy) (by decide) rfl sentAttempt_allowed rfl (by decide)
  exact .step (i := .tick 0) reach_entropy trivial ht

theorem reach_drain : Reach (afterDrain 7500) :=
  .step (i := .drain) reach_send trivial (.drain _ queryOut [] (afterSend_output 7500))

/-- The answer finishes the first lookup and writes the RTT row. -/
def answered : DnsEngine.State := { cachedReady with output := [lookupResult] }

theorem reach_answer : Reach answered := by
  have hbelow : DnsEngine.Interface.UdpBelow creditConfig ⟨clientAddr, drawPort⟩ upstream :=
    ⟨by decide, by decide, Or.inr ⟨source, List.mem_singleton.mpr rfl, rfl⟩⟩
  have hR : DnsEngine.Receive creditConfig queryRoute replyMsg replyBytes.length
      (DnsEngine.touch (afterDrain 7500) queryRoute) answered :=
    .finish _ (pendingSent 7500) (.data [wwwAddress] []) (queryMatches 7500) (reply_classify 7500)
  exact .step (i := .message queryRoute replyMsg replyBytes.length) reach_drain
    ⟨hbelow, by change 0 < 2 ∧ 255 < 257; decide, ⟨replyBytes, rfl, by decide, replyBytes_decode⟩⟩
    (.receive _ _ _ _ _ rfl hR)

theorem reach_cached : Reach cachedReady :=
  .step (i := .drain) reach_answer trivial (.drain answered lookupResult [] rfl)

/-- The second lookup for the same name, with its draw. -/
def again : DnsEngine.State := { cachedReady with lookups := [pending0], draws := [(drawId, drawPort)] }

theorem reach_again : Reach again := by
  have ht := DnsEngine.Transition.lookup (cfg := creditConfig) cachedReady lookupReq
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ hp => by cases hp⟩
    (by decide) (by decide)
  have heq : DnsEngine.beginLookup creditConfig cachedReady lookupReq =
      { cachedReady with lookups := [pending0] } := by decide
  rw [heq] at ht
  have r1 : Reach { cachedReady with lookups := [pending0] } :=
    .step (i := .lookup lookupReq) reach_cached trivial ht
  have ht2 := DnsEngine.Transition.entropy (cfg := creditConfig)
    { cachedReady with lookups := [pending0] } drawId drawPort
  exact .step (i := .entropy drawId drawPort) r1 rfl ht2

/-- With the RTT row's prediction of 0 ms, the retry delay is the 2000 ms
floor. -/
theorem again_allowed : DnsEngine.SendAllowed creditConfig again pending0 upstream sentAttempt 2000 := by
  refine ⟨⟨List.mem_singleton.mpr rfl, show (0 : Nat) < 30000 by decide,
    show (0 : Nat) ≤ 0 by decide, show 0 < 128 by decide, by decide, rfl, rfl, rfl, ⟨?_, ?_⟩, rfl,
    rfl, ⟨source, List.mem_singleton.mpr rfl, rfl⟩, by decide, by unfold DnsEngine.RetryDelay; decide⟩,
    drawPort, [], rfl, rfl⟩
  · intro other ho old hold
    simp only [again, List.mem_singleton] at ho
    subst ho
    cases hold
  · intro other ho _ old hold
    simp only [again, List.mem_singleton] at ho
    subst ho
    cases hold

/-- The state the witness stands for. -/
def sent : DnsEngine.State := DnsEngine.sentState creditConfig again pending0 sentAttempt upstream 2000

theorem reach_sent : Reach sent :=
  .step (i := .tick 0) reach_again trivial
    (tick_send (by decide) rfl again_allowed rfl (by decide))

theorem sent_eq : sent =
    { cachedReady with lookups := [pendingSent 2000], output := [queryOut] } := by decide


end DnsEngine.Trace
