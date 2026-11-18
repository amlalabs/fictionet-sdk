import DnsSatisfiable
import DnsMemory

/-! # A spec run that sends, answers and sends again

A run of the spec from its start under the admitted configuration
`creditConfig` of `DnsSatisfiable`, every input one the layers below can
supply (`Reachable`): a lookup, its draw and a tick send a UDP query
(`reach_send`), the drain hands it to UDP (`reach_drain`), 3000 ms pass
(`reach_waited`), the answer finishes the lookup and writes its RTT row,
3000 ms (`reach_answer`), and a second lookup for the same name, with its
draw, is due (`reach_again`). Its send has the RTT-based retry delay: with
the prediction 3000 ms, RFC 1035 section 7.2 allows 4500 to 6000 ms
(`again_forced`), which excludes both the 2000 ms floor and the 7500 ms
an engine without the row would arm (`reach_sent`). The engine's run from
`Dns::new` (`DnsEngineRust.Witness.send_run`) passes through `afterSend d`
and `afterDrain d`, and the layer witness (`DnsLayers`) starts from these
states. -/

open DnsEngine.Satisfiable (creditConfig creditConfig_admitted lookupReq lookupReq_valid pending0
  afterEntropy drawId drawPort sentAttempt sentAttempt_allowed afterSend afterSend_output afterDrain
  queryRoute replyMsg replyBytes replyBytes_decode upstream clientAddr source pendingSent queryOut
  lookupResult wwwQuestion wwwAddress www afterSend_lookups)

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

/-- 3000 ms after the send: the retry is not due (7500 ms). -/
def waited : DnsEngine.State := { afterDrain 7500 with now := 3000 }

theorem reach_waited : Reach waited := by
  have hadv : DnsEngine.advance creditConfig (afterDrain 7500) 3000 = waited := by decide
  have hs : DnsEngine.Service creditConfig (DnsEngine.advance creditConfig (afterDrain 7500) 3000).lookups
      (DnsEngine.advance creditConfig (afterDrain 7500) 3000) waited := by
    rw [hadv]
    have hl : waited.lookups = [pendingSent 7500] := afterSend_lookups 7500
    rw [hl]
    refine .cons (pendingSent 7500) [] _ _ _ (.early _ ?_ (by decide)) (.nil _)
    rw [hl]
    exact List.mem_singleton.mpr rfl
  have ht := DnsEngine.Transition.tick _ _ _ 3000 hs (.done _ (by decide))
  rw [show DnsEngine.closeIdle creditConfig waited = waited by decide] at ht
  exact .step (i := .tick 3000) reach_drain trivial ht

/-- The RTT row the reply writes: the sample is 3000 ms, the time since
the transmission (RFC 1035 section 7.2). -/
def rttRow3 : Dns.Endpoint × Dns.Endpoint × Nat := (⟨clientAddr, drawPort⟩, upstream, 3000)

/-- The answer finishes the first lookup and writes the RTT row. -/
def answered : DnsEngine.State := { now := 3000, rtts := [rttRow3], output := [lookupResult] }

theorem reach_answer : Reach answered := by
  have hbelow : DnsEngine.Interface.UdpBelow creditConfig ⟨clientAddr, drawPort⟩ upstream :=
    ⟨by decide, by decide, Or.inr ⟨source, List.mem_singleton.mpr rfl, rfl⟩⟩
  have hm : DnsEngine.ReplyMatches (DnsEngine.touch waited queryRoute) queryRoute replyMsg
      (pendingSent 7500) replyBytes.length := by
    refine ⟨?_, show (3000 : Nat) < 30000 by decide, rfl, sentAttempt, List.mem_singleton.mpr rfl,
      ⟨rfl, rfl, rfl, rfl, Or.inr ⟨wwwQuestion, rfl, rfl, rfl, rfl⟩⟩,
      show replyBytes.length ≤ 512 by decide⟩
    show pendingSent 7500 ∈ (afterSend 7500).lookups
    rw [afterSend_lookups]
    exact List.mem_singleton.mpr rfl
  have hc : DnsEngine.classify creditConfig (DnsEngine.touch waited queryRoute).now (pendingSent 7500)
      replyMsg = .finish (.data [wwwAddress] []) := by decide
  have hR := DnsEngine.Receive.finish (cfg := creditConfig) (route := queryRoute) (m := replyMsg)
    (size := replyBytes.length) _ (pendingSent 7500) (.data [wwwAddress] []) hm hc
  have heq : DnsEngine.finish (DnsEngine.recordRtt (DnsEngine.touch waited queryRoute)
      (pendingSent 7500) queryRoute) (pendingSent 7500) (.data [wwwAddress] []) = answered := by
    decide
  rw [heq] at hR
  exact .step (i := .message queryRoute replyMsg replyBytes.length) reach_waited
    ⟨hbelow, by change 0 < 2 ∧ 255 < 257; decide, ⟨replyBytes, rfl, by decide, replyBytes_decode⟩⟩
    (.receive _ _ _ _ _ rfl hR)

/-- After the result is drained: the clock at 3000 ms and the RTT row. -/
def cached : DnsEngine.State := { now := 3000, rtts := [rttRow3] }

theorem reach_cached : Reach cached :=
  .step (i := .drain) reach_answer trivial (.drain answered lookupResult [] rfl)

/-- The second lookup for the same name, begun at 3000 ms. -/
def pendingA : DnsEngine.Pending := { pending0 with next := 3000 }

/-- The second lookup with its draw. -/
def again : DnsEngine.State := { cached with lookups := [pendingA], draws := [(drawId, drawPort)] }

theorem reach_again : Reach again := by
  have ht := DnsEngine.Transition.lookup (cfg := creditConfig) cached lookupReq
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ hp => by cases hp⟩
    (by decide) (by decide)
  have heq : DnsEngine.beginLookup creditConfig cached lookupReq =
      { cached with lookups := [pendingA] } := by decide
  rw [heq] at ht
  have r1 : Reach { cached with lookups := [pendingA] } :=
    .step (i := .lookup lookupReq) reach_cached trivial ht
  have ht2 := DnsEngine.Transition.entropy (cfg := creditConfig)
    { cached with lookups := [pendingA] } drawId drawPort
  exact .step (i := .entropy drawId drawPort) r1 rfl ht2

/-- The second lookup's transmission, at 3000 ms. -/
def againAttempt : DnsEngine.Attempt := ⟨queryRoute, drawId, wwwQuestion, none, 3000⟩

/-- RFC 1035 section 7.2 with the RTT row's prediction of 3000 ms: the
retry delay lies in 4500 to 6000 ms. -/
theorem again_delay (d : Nat) :
    DnsEngine.RetryDelay creditConfig again.rtts ⟨clientAddr, drawPort⟩ upstream d ↔
      4500 ≤ d ∧ d ≤ 6000 := by
  have hp : (again.rtts.findSome? fun (l, r, value) =>
      if l.addr = (⟨clientAddr, drawPort⟩ : Dns.Endpoint).addr ∧ r = upstream then some value
      else none).getD creditConfig.noHistory = 3000 := by decide
  unfold DnsEngine.RetryDelay
  simp only [hp, TimersSpec.Dns.TimeoutOk, show creditConfig.udpMinimum = 2000 from rfl]
  omega

theorem again_allowed (d : Nat) (h1 : 4500 ≤ d) (h2 : d ≤ 6000) :
    DnsEngine.SendAllowed creditConfig again pendingA upstream againAttempt d := by
  refine ⟨⟨List.mem_singleton.mpr rfl, show (3000 : Nat) < 30000 by decide,
    show (3000 : Nat) ≤ 3000 by decide, show 0 < 128 by decide, by decide, rfl, rfl, rfl, ⟨?_, ?_⟩,
    rfl, rfl, ⟨source, List.mem_singleton.mpr rfl, rfl⟩, by decide, by decide,
    (again_delay d).mpr ⟨h1, h2⟩⟩, drawPort, [], rfl, rfl⟩
  · intro other ho old hold
    simp only [again, List.mem_singleton] at ho
    subst ho
    cases hold
  · intro other ho _ old hold
    simp only [again, List.mem_singleton] at ho
    subst ho
    cases hold

/-- RFC 5452 section 9.2 and RFC 1035 section 7.2: the only allowed send is
the draw's ID and port to the one server, and its delay lies in 4500 to
6000 ms. -/
theorem again_forced {e : Dns.Endpoint} {a : DnsEngine.Attempt} {d : Nat}
    (h : DnsEngine.SendAllowed creditConfig again pendingA e a d) :
    e = upstream ∧ a = againAttempt ∧ 4500 ≤ d ∧ d ≤ 6000 := by
  obtain ⟨⟨_, _, _, _, hnext, hsent, hq, hopt, _, hroute⟩, port, rest, hdraw, hport⟩ := h
  have he : e = upstream := by
    have hmem := hnext.1
    rw [show DnsEngine.eligibleServers creditConfig pendingA = [upstream] by decide] at hmem
    exact List.mem_singleton.mp hmem
  subst he
  simp only [again, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨hid, hp⟩, _⟩ := hdraw
  rcases a with ⟨route, id, question, opt, sent⟩
  cases route with
  | tcp k => exact absurd hroute.1 (by simp [pendingA, pending0, DnsEngine.Satisfiable.pendingW])
  | udp l r =>
    obtain ⟨_, hr, ⟨src, hsrc, haddr⟩, _, _, hdelay⟩ := hroute
    simp only [creditConfig, DnsEngine.Satisfiable.modelConfig, List.mem_singleton] at hsrc
    subst hsrc
    rcases l with ⟨laddr, lport⟩
    simp only [pendingA, pending0, DnsEngine.Satisfiable.pendingW, again, cached] at hsent hq hopt
    subst hid hr hsent hq hopt
    rw [← hp] at hport
    subst hport
    have hl : (⟨laddr, drawPort⟩ : Dns.Endpoint) = ⟨clientAddr, drawPort⟩ := by
      have : laddr = clientAddr := haddr.symm
      rw [this]
    rw [hl] at hdelay ⊢
    exact ⟨rfl, rfl, (again_delay d).mp hdelay⟩

/-- The state after the second lookup's send with delay `d`. -/
def sent (d : Nat) : DnsEngine.State :=
  DnsEngine.sentState creditConfig again pendingA againAttempt upstream d

/-- With no connection, no connection is idle. -/
theorem closeIdle_none {s : DnsEngine.State} (h : s.connections = []) :
    DnsEngine.closeIdle creditConfig s = s := by
  unfold DnsEngine.closeIdle
  simp [h]

theorem reach_sent (d : Nat) (h1 : 4500 ≤ d) (h2 : d ≤ 6000) : Reach (sent d) :=
  .step (i := .tick 0) reach_again trivial
    (tick_send (by decide) rfl (again_allowed d h1 h2) rfl (closeIdle_none rfl))

/-- The queued query of the second lookup. -/
def againOut : DnsEngine.Output := .query queryRoute (DnsEngine.queryMessage againAttempt)

/-- The sent lookup: one transmission, the retry at `3000 + d`. -/
def pendingSentA (d : Nat) : DnsEngine.Pending :=
  { pendingA with
    attempts := [againAttempt]
    round := DnsEngine.nextRound creditConfig pendingA upstream
    sentTo := [(upstream, false)]
    preferred := none
    next := 3000 + d
    remaining := 127 }

theorem sent_eq (d : Nat) : sent d =
    { cached with lookups := [pendingSentA d], output := [againOut] } := by
  simp [sent, DnsEngine.sentState, DnsEngine.enqueue, DnsEngine.touch, again, cached, pendingSentA,
    pendingA, againOut, againAttempt, queryRoute, pending0, DnsEngine.Satisfiable.pendingW]

end DnsEngine.Trace
