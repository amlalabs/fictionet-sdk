import DnsSatisfiable

/-! # A spec run where a draw's source port is taken by another lookup

RFC 5452 section 9.2 (`FreshAttempt`): concurrent UDP lookups use
different source ports. Under `portConfig` (the configuration of
`DnsSatisfiable` with room for two lookups at once), lookup 7 is sent from
port 50001 at time 0 with any retry delay `d` that `RetryDelay` allows
(7500 to 10000 ms with no RTT row, `first_delay`). Lookup 8 for the same
name then begins at time 0 and receives the draw (4661, 50001). At the
`Tick 0` that follows, lookup 7 is not due (`0 < d`), and lookup 8 is due
but every send with that draw would reuse port 50001 while lookup 7's
transmission holds it (`taken_no_allowed`), although a send from another
port has a shape (`free_shape`). The only scheduling step the spec allows
is `discardDraw` (`taken_inv`): the draw is used up and nothing is sent.
The next draw (4662, 50002) is sent (`second_forced`), with a retry delay
of 7500 to 10000 ms.

Every lemma here is about the spec alone; the engine run is
`DnsEngineRust.PortRun.port_run`. -/

open DnsEngine.Satisfiable (modelConfig modelConfig_admitted lookupReq lookupReq_valid pending0
  afterEntropy drawId drawPort drawId2 drawPort2 drawId3 sentAttempt sentAttempt_allowed afterSend
  afterSend_output afterSend_lookups afterDrain pendingSent queryRoute upstream clientAddr source
  wwwQuestion extraLookup sendAllowed_forced)

namespace DnsEngine.PortTrace

open DnsEngine

/-- `modelConfig` with 1024 retained credits and two lookups at once: room
for a second lookup while the first one's send holds 255 credits. -/
def portConfig : Config :=
  { modelConfig with
    maxRetained := 1024
    maxRetainedPositive := by decide
    maxLookups := 2
    maxLookupsPositive := by decide }

theorem portConfig_admitted : Interface.Admitted portConfig := modelConfig_admitted

/-! ## The first lookup's send -/

/-- RFC 1035 section 7.2 with no RTT row: the prediction is
`noHistory` (5000 ms), so the retry delay lies in 7500 to 10000 ms. -/
theorem first_delay {d : Nat}
    (h : SendAllowed portConfig afterEntropy pending0 upstream sentAttempt d) :
    7500 ≤ d ∧ d ≤ 10000 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, hroute⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, hdelay⟩ := hroute
  simp only [RetryDelay, afterEntropy, DnsEngine.Satisfiable.afterEntropyW, List.findSome?_nil,
    Option.getD_none, TimersSpec.Dns.TimeoutOk, portConfig, modelConfig] at hdelay
  have h1 := hdelay.1
  have h2 := hdelay.2
  omega

theorem first_allowed :
    SendAllowed portConfig afterEntropy pending0 upstream sentAttempt 7500 := sentAttempt_allowed

theorem first_forced {e : Dns.Endpoint} {a : Attempt} {d : Nat}
    (h : SendAllowed portConfig afterEntropy pending0 e a d) : e = upstream ∧ a = sentAttempt :=
  sendAllowed_forced h

theorem first_sent (d : Nat) :
    sentState portConfig afterEntropy pending0 sentAttempt upstream d = afterSend d := rfl

theorem afterDrain_eq (d : Nat) : afterDrain d = { lookups := [pendingSent d] } := by
  simp [afterDrain, afterSend, sentState, enqueue, touch, sentAttempt, queryRoute, afterEntropy,
    DnsEngine.Satisfiable.afterEntropyW, pendingSent, pending0, DnsEngine.Satisfiable.pendingW]

/-! ## The second lookup -/

/-- Lookup 8, begun at time 0. -/
def pendingB : Pending := { pending0 with request := extraLookup }

/-- Both lookups, and no draw. -/
def bothBegun (d : Nat) : State := { lookups := [pendingSent d, pendingB] }

/-- Both lookups, and a draw. -/
def bothDrawn (d : Nat) (id port : Fin (2^16)) : State :=
  { bothBegun d with draws := [(id, port)] }

theorem pendingSent_handle (d : Nat) : (pendingSent d).request.handle = 7 := rfl

theorem pendingSent_attempts (d : Nat) : (pendingSent d).attempts = [sentAttempt] := rfl

theorem pendingSent_remaining (d : Nat) : (pendingSent d).remaining = 127 := rfl

theorem pendingSent_next (d : Nat) : (pendingSent d).next = 0 + d := rfl

theorem extra_valid (d : Nat) : extraLookup.Valid (afterDrain d) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro p hp
  rw [afterDrain_eq, List.mem_singleton] at hp
  subst hp
  rw [pendingSent_handle]
  decide

theorem extra_room (d : Nat) : LookupRoom portConfig (afterDrain d) := by
  rw [afterDrain_eq]
  refine ⟨show 1 < 2 by decide, ?_⟩
  simp only [retainedCredits, clientCredits, Admission.charge, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, pendingCredits, pendingSent_remaining]
  decide

theorem extra_begin (d : Nat) : beginLookup portConfig (afterDrain d) extraLookup = bothBegun d := by
  rw [afterDrain_eq]
  rfl

/-! ## The tick with the taken port -/

theorem pendingB_next (x : Dns.Endpoint) : NextServer portConfig pendingB x ↔ x = upstream := by
  have hp : eligibleServers portConfig pendingB = [upstream] := by decide
  constructor
  · intro hx
    have hmem := hx.1
    rw [hp] at hmem
    exact List.mem_singleton.mp hmem
  · rintro rfl
    exact ⟨by rw [hp]; exact List.mem_singleton.mpr rfl, Or.inr ⟨rfl, Or.inl List.not_mem_nil⟩⟩

theorem mem_both (d : Nat) {p : Pending} (hp : p ∈ (bothBegun d).lookups) :
    p = pendingSent d ∨ p = pendingB := by
  simpa [bothBegun] using hp

/-- The second lookup's send from `port` with ID `id`, at time 0. -/
def attemptB (id port : Fin (2^16)) : Attempt :=
  ⟨.udp ⟨clientAddr, port⟩ upstream, id, wwwQuestion, none, 0⟩

/-- A send of lookup 8 from a port other than 50001 has a shape, with the
no-history delay of 7500 ms. -/
theorem free_shape (d : Nat) (draws : List (Fin (2^16) × Fin (2^16))) {id port : Fin (2^16)}
    (hport : port ≠ drawPort) (husable : UsablePort portConfig port) :
    SendShape portConfig { bothBegun d with draws := draws } pendingB upstream (attemptB id port)
      7500 := by
  refine ⟨List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), show (0 : Nat) < 30000 by decide,
    show (0 : Nat) ≤ 0 from Nat.le_refl 0, show 0 < 128 by decide, (pendingB_next _).mpr rfl, rfl,
    rfl, rfl, ⟨?_, ?_⟩, rfl, rfl, ⟨source, List.mem_singleton.mpr rfl, rfl⟩, rfl, husable, ?_⟩
  · intro other ho old hold hroute
    rcases mem_both d ho with rfl | rfl
    · rw [pendingSent_attempts, List.mem_singleton] at hold
      subst hold
      simp only [attemptB, sentAttempt, queryRoute, Route.udp.injEq, Dns.Endpoint.mk.injEq] at hroute
      exact absurd hroute.1.2 hport
    · cases hold
  · intro other ho _ old hold l r l' r' ha hb
    rcases mem_both d ho with rfl | rfl
    · rw [pendingSent_attempts, List.mem_singleton] at hold
      subst hold
      simp only [attemptB, Route.udp.injEq] at ha
      simp only [sentAttempt, queryRoute, Route.udp.injEq] at hb
      rw [← ha.1, ← hb.1]
      exact hport
    · cases hold
  · simp only [RetryDelay, bothBegun, List.findSome?_nil, Option.getD_none,
      TimersSpec.Dns.TimeoutOk, portConfig, modelConfig]
    decide

/-- RFC 5452 section 9.2: with the draw's port 50001 held by lookup 7's
transmission, lookup 8 has no allowed send. -/
theorem taken_no_allowed (d : Nat) (id : Fin (2^16)) :
    ¬ ∃ e a d', SendAllowed portConfig (bothDrawn d id drawPort) pendingB e a d' := by
  rintro ⟨e, a, d', ⟨_, _, _, _, _, _, _, _, hfresh, hroute⟩, port, rest, hdraw, hport⟩
  simp only [bothDrawn, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨_, hp⟩, _⟩ := hdraw
  rcases a with ⟨route, aid, question, opt, sent⟩
  cases route with
  | tcp k => exact absurd hroute.1 (by decide)
  | udp l r =>
    simp only at hport
    have hne := hfresh.2 (pendingSent d) (List.mem_cons_self ..) (show (7 : Nat) ≠ 8 by decide) sentAttempt
      (by rw [pendingSent_attempts]; exact List.mem_singleton.mpr rfl) l r ⟨clientAddr, drawPort⟩
      upstream rfl rfl
    rw [hport, ← hp] at hne
    exact hne rfl

/-- The only scheduling step for lookup 8 with the taken port's draw is
`discardDraw`: the draw is used up and nothing else changes. -/
theorem taken_inv {d : Nat} {id : Fin (2^16)} {t : State}
    (h : ServiceOne portConfig pendingB (bothDrawn d id drawPort) t) : t = bothBegun d := by
  have hshape := free_shape d [(id, drawPort)] (id := 0) (port := drawPort2) (by decide) (by decide)
  have hnone := taken_no_allowed d id
  have hmem : pendingB ∈ (bothDrawn d id drawPort).lookups :=
    List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  cases h with
  | absent => rename_i hn; exact absurd hmem hn
  | early => rename_i hlt; exact absurd hlt (Nat.lt_irrefl 0)
  | send => rename_i e a d' ha; exact absurd ⟨e, a, d', ha⟩ hnone
  | awaitEntropy => rename_i hd _; exact absurd hd (by simp [bothDrawn])
  | discardDraw =>
    rename_i dr rest hdr _ _
    simp only [bothDrawn, List.cons.injEq] at hdr
    obtain ⟨_, rfl⟩ := hdr
    rfl
  | «open» => rename_i htcp _ _ _ _ _; exact absurd htcp (by decide)
  | waitingOpen => rename_i htcp _ _ _; exact absurd htcp (by decide)
  | exhaustedServers => rename_i hn; exact absurd ⟨upstream, (pendingB_next _).mpr rfl⟩ hn
  | resourceFailure => rename_i hn _; exact absurd ⟨_, _, _, hshape⟩ hn
  | busyConnection => rename_i htcp _ _ _; exact absurd htcp (by decide)

/-- Lookup 7 is not due before its retry time: the only step is `early`. -/
theorem early_inv {d : Nat} (hd : 0 < d) {s t : State} (hmem : pendingSent d ∈ s.lookups)
    (hnow : s.now = 0) (h : ServiceOne portConfig (pendingSent d) s t) : t = s := by
  have hlt : s.now < (pendingSent d).next := by rw [hnow, pendingSent_next]; omega
  cases h with
  | absent => rename_i hn; exact absurd hmem hn
  | early => rfl
  | send => rename_i e a d' ha; exact absurd ha.1.2.2.1 (Nat.not_le.mpr hlt)
  | awaitEntropy => rename_i _ hs; obtain ⟨_, _, _, hs⟩ := hs; exact absurd hs.2.2.1 (Nat.not_le.mpr hlt)
  | discardDraw =>
    rename_i _ _ _ hs _; obtain ⟨_, _, _, hs⟩ := hs; exact absurd hs.2.2.1 (Nat.not_le.mpr hlt)
  | «open» => rename_i _ hn _ _ _ _ _ _; exact absurd hn (Nat.not_le.mpr hlt)
  | waitingOpen => rename_i _ hn _ _ _ _; exact absurd hn (Nat.not_le.mpr hlt)
  | exhaustedServers => rename_i _ hn _; exact absurd hn (Nat.not_le.mpr hlt)
  | resourceFailure => rename_i _ hn _ _; exact absurd hn (Nat.not_le.mpr hlt)
  | busyConnection => rename_i _ _ hn _ _ _ _; exact absurd hn (Nat.not_le.mpr hlt)

theorem advance_both (d : Nat) (draws : List (Fin (2^16) × Fin (2^16))) :
    advance portConfig { bothBegun d with draws := draws } 0 = { bothBegun d with draws := draws } := by
  simp [advance, bothBegun, expireAsked, pendingB, pending0,
    DnsEngine.Satisfiable.pendingW, pendingSent, lookupReq, extraLookup]

/-- With no connection, no connection is idle. -/
theorem closeIdle_none {s : State} (h : s.connections = []) : closeIdle portConfig s = s := by
  unfold closeIdle
  simp [h]

/-- The tick with the taken port's draw: lookup 7 waits, lookup 8's draw is
used up unsent, and nothing is queued. -/
theorem taken_tick {d : Nat} (hd : 0 < d) {id : Fin (2^16)} {o : Option Output} {t : State}
    (h : Transition portConfig (bothDrawn d id drawPort) (.tick 0) o t) :
    o = none ∧ t = bothBegun d := by
  obtain ⟨ho, mid, final, hs, ha, rfl⟩ := DnsEngine.Satisfiable.tick_inv h
  rw [show bothDrawn d id drawPort = { bothBegun d with draws := [(id, drawPort)] } from rfl,
    advance_both] at hs
  have hl : ({ bothBegun d with draws := [(id, drawPort)] } : State).lookups =
      [pendingSent d, pendingB] := rfl
  rw [hl] at hs
  cases hs with
  | cons _ _ _ m1 _ h1 hrest =>
    have hm1 := early_inv hd (List.mem_cons_self ..) rfl h1
    subst hm1
    cases hrest with
    | cons _ _ _ m2 _ h2 hnil =>
      have hm2 := taken_inv h2
      subst hm2
      cases hnil
      rw [DnsEngine.Satisfiable.answerAll_nil_inv rfl ha]
      exact ⟨ho, closeIdle_none rfl⟩

/-! ## The next draw is sent -/

/-- Lookup 8's transmission from port 50002 with ID 4662. -/
def secondAttempt : Attempt := attemptB drawId3 drawPort2

def secondOut : Output := .query secondAttempt.route (queryMessage secondAttempt)

theorem second_allowed (d : Nat) :
    SendAllowed portConfig (bothDrawn d drawId3 drawPort2) pendingB upstream secondAttempt 7500 :=
  ⟨free_shape d _ (by decide) (by decide), drawPort2, [], rfl, rfl⟩

/-- RFC 5452 section 9.2: the only allowed send is the draw's ID and port
to the one server, with a delay of 7500 to 10000 ms. -/
theorem second_forced {d d' : Nat} {e : Dns.Endpoint} {a : Attempt}
    (h : SendAllowed portConfig (bothDrawn d drawId3 drawPort2) pendingB e a d') :
    e = upstream ∧ a = secondAttempt ∧ 7500 ≤ d' ∧ d' ≤ 10000 := by
  obtain ⟨⟨_, _, _, _, hnext, hsent, hq, hopt, _, hroute⟩, port, rest, hdraw, hport⟩ := h
  have he := (pendingB_next e).mp hnext
  subst he
  simp only [bothDrawn, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨hid, hp⟩, _⟩ := hdraw
  rcases a with ⟨route, id, question, opt, sent⟩
  cases route with
  | tcp k => exact absurd hroute.1 (by decide)
  | udp l r =>
    obtain ⟨_, hr, ⟨src, hsrc, haddr⟩, _, _, hdelay⟩ := hroute
    simp only [portConfig, modelConfig, List.mem_singleton] at hsrc
    subst hsrc
    rcases l with ⟨laddr, lport⟩
    simp only [pendingB, pending0, DnsEngine.Satisfiable.pendingW, bothDrawn, bothBegun] at hsent hq hopt
    simp only at hport
    subst hid hr hsent hq hopt
    rw [← hp] at hport
    subst hport
    have hl : laddr = clientAddr := haddr.symm
    subst hl
    simp only [RetryDelay, bothDrawn, bothBegun, List.findSome?_nil, Option.getD_none,
      TimersSpec.Dns.TimeoutOk, portConfig, modelConfig] at hdelay
    have h1 := hdelay.1
    have h2 := hdelay.2
    exact ⟨rfl, rfl, by omega, by omega⟩

/-- Lookup 8 after its send with delay `d'`. -/
def pendingSentB (d' : Nat) : Pending :=
  { pendingB with
    attempts := [secondAttempt]
    round := nextRound portConfig pendingB upstream
    sentTo := [(upstream, false)]
    preferred := none
    next := 0 + d'
    remaining := 127 }

/-- Both lookups sent, the second query queued. -/
def bothSent (d d' : Nat) : State :=
  { lookups := [pendingSent d, pendingSentB d'], output := [secondOut] }

theorem second_sent (d d' : Nat) :
    sentState portConfig (bothDrawn d drawId3 drawPort2) pendingB secondAttempt upstream d' =
      bothSent d d' := by
  simp [sentState, enqueue, touch, bothDrawn, bothBegun, bothSent, pendingSentB, secondAttempt,
    secondOut, attemptB, pendingSent_handle, pendingB, extraLookup, pending0,
    DnsEngine.Satisfiable.pendingW, lookupReq]

/-- The tick with the fresh draw: lookup 7 waits, lookup 8 is sent from port
50002 with ID 4662. -/
theorem second_tick {d : Nat} (hd : 0 < d) {o : Option Output} {t : State}
    (h : Transition portConfig (bothDrawn d drawId3 drawPort2) (.tick 0) o t) :
    o = none ∧ ∃ d', 7500 ≤ d' ∧ d' ≤ 10000 ∧ t = bothSent d d' := by
  obtain ⟨ho, mid, final, hs, ha, rfl⟩ := DnsEngine.Satisfiable.tick_inv h
  rw [show bothDrawn d drawId3 drawPort2 = { bothBegun d with draws := [(drawId3, drawPort2)] }
    from rfl, advance_both] at hs
  have hl : ({ bothBegun d with draws := [(drawId3, drawPort2)] } : State).lookups =
      [pendingSent d, pendingB] := rfl
  rw [hl] at hs
  cases hs with
  | cons _ _ _ m1 _ h1 hrest =>
    have hm1 := early_inv hd (List.mem_cons_self ..) rfl h1
    subst hm1
    cases hrest with
    | cons _ _ _ m2 _ h2 hnil =>
      obtain ⟨e, a, d', hallowed, rfl⟩ := DnsEngine.Satisfiable.serviceOne_send_inv
        (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) (Nat.le_refl 0) rfl (by simp [bothDrawn])
        ⟨_, _, _, second_allowed d⟩ h2
      obtain ⟨rfl, rfl, h1', h2'⟩ := second_forced hallowed
      cases hnil
      have hsent := second_sent d d'
      rw [hsent] at ha
      rw [DnsEngine.Satisfiable.answerAll_nil_inv rfl ha]
      exact ⟨ho, d', h1', h2', closeIdle_none rfl⟩

end DnsEngine.PortTrace
