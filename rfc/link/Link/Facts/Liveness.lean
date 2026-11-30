import Link.Facts.NdHost
import Link.Spec.Liveness

section

namespace Link.Nd.Host.Machine
/-! ### Never stuck -/

/-- In every state of the entry some event moves it on (RFC 4861 Appendix C):
no entry yet, INCOMPLETE, REACHABLE, STALE, DELAY and PROBE each have an event
whose step changes the state. -/
theorem never_stuck (e : Option Entry) : ∃ ev, (entryStep e ev).1 ≠ e := by
  rcases e with _ | ⟨reach, addr, router⟩
  · exact ⟨.nud (.send false), by simp [entryStep, nudStep]⟩
  · cases reach with
    | incomplete => exact ⟨.nud (.retransTimeout maxMulticastSolicit), by simp [entryStep, nudStep, maxMulticastSolicit]⟩
    | reachable => exact ⟨.nud .reachableTimeout, by simp [entryStep, nudStep]⟩
    | stale => exact ⟨.nud (.send router), by simp [entryStep, nudStep]⟩
    | delay => exact ⟨.nud .delayTimeout, by simp [entryStep, nudStep]⟩
    | probe => exact ⟨.nud (.retransTimeout maxUnicastSolicit), by simp [entryStep, nudStep, maxUnicastSolicit]⟩

/-! ### Liveness: each timed state ends when its timer fires -/

/-- If an event `fire` always takes an entry in state `s` out of it, then any
sequence of events containing `fire` takes the entry out of `s`: at some
prefix the state is no longer `s`. -/
theorem leaves {s : Reach} {fire : EntryEvent}
    (out : ∀ en : Entry, en.reach = s → reachOf (entryStep (some en) fire).1 ≠ some s) :
    ∀ (evs : List EntryEvent) (e : Option Entry), fire ∈ evs →
      ∃ k ≤ evs.length, reachOf (runEntry e (evs.take k)) ≠ some s := by
  intro evs
  induction evs with
  | nil => intro e h; cases h
  | cons ev evs ih =>
    intro e h
    by_cases now : reachOf e = some s
    · rcases List.mem_cons.mp h with rfl | later
      · refine ⟨1, by simp, ?_⟩
        obtain ⟨en, rfl⟩ : ∃ en, e = some en := by
          cases e with
          | none => simp [reachOf] at now
          | some en => exact ⟨en, rfl⟩
        simp only [reachOf, Option.map_some, Option.some.injEq] at now
        simpa [runEntry] using out en now
      · obtain ⟨k, hk, hs⟩ := ih (entryStep e ev).1 later
        exact ⟨k + 1, by simp; omega, by simpa [runEntry] using hs⟩
    · exact ⟨0, by simp, by simpa [runEntry] using now⟩

/-- `leaves`, with the first state outside `s`: every earlier state is in `s`. -/
theorem leaves_first {s : Reach} {fire : EntryEvent}
    (out : ∀ en : Entry, en.reach = s → reachOf (entryStep (some en) fire).1 ≠ some s) :
    ∀ (evs : List EntryEvent) (e : Option Entry), fire ∈ evs →
      ∃ k ≤ evs.length, reachOf (runEntry e (evs.take k)) ≠ some s
        ∧ ∀ j < k, reachOf (runEntry e (evs.take j)) = some s := by
  intro evs
  induction evs with
  | nil => intro e h; cases h
  | cons ev evs ih =>
    intro e h
    by_cases now : reachOf e = some s
    · rcases List.mem_cons.mp h with rfl | later
      · refine ⟨1, by simp, ?_, fun j hj => ?_⟩
        · obtain ⟨en, rfl⟩ : ∃ en, e = some en := by
            cases e with
            | none => simp [reachOf] at now
            | some en => exact ⟨en, rfl⟩
          simp only [reachOf, Option.map_some, Option.some.injEq] at now
          simpa [runEntry] using out en now
        · obtain rfl : j = 0 := by omega
          simpa [runEntry] using now
      · obtain ⟨k, hk, hs, before⟩ := ih (entryStep e ev).1 later
        refine ⟨k + 1, by simp; omega, by simpa [runEntry] using hs, fun j hj => ?_⟩
        cases j with
        | zero => simpa [runEntry] using now
        | succ j => simpa [runEntry] using before j (by omega)
    · exact ⟨0, by simp, by simpa [runEntry] using now, fun j hj => by omega⟩

theorem runEntry_take_succ (e : Option Entry) (evs : List EntryEvent) (k : Nat) (h : k < evs.length) :
    runEntry e (evs.take (k + 1)) = (entryStep (runEntry e (evs.take k)) (evs[k]'h)).1 := by
  induction evs generalizing e k with
  | nil => simp at h
  | cons ev evs ih =>
    cases k with
    | zero => simp [runEntry]
    | succ k => simp only [List.take_succ_cons, runEntry]; exact ih _ k (by simp at h; omega)

/-- Out of INCOMPLETE in one step there are only two ways: the entry is
deleted, or it has the link-layer address an advertisement carried. -/
theorem incomplete_step (en : Entry) (h : en.reach = .incomplete) (ev : EntryEvent) :
    reachOf (entryStep (some en) ev).1 = some .incomplete
    ∨ (entryStep (some en) ev).1 = none
    ∨ ∃ en' m, (entryStep (some en) ev).1 = some en' ∧ en'.linkAddr = some m := by
  obtain ⟨reach, addr, router⟩ := en
  simp only at h; subst h
  cases ev with
  | nud ev =>
    cases ev <;> simp [entryStep, nudStep, reachOf]
    split <;> simp
  | na r so o t =>
    cases t with
    | none => simp [entryStep, naUpdate, reachOf]
    | some m => simp [entryStep, naUpdate]

/-- RFC 4861 section 7.2.2: address resolution ends. While an entry is
INCOMPLETE, once the retransmit timer has expired after MAX_MULTICAST_SOLICIT
solicitations, the entry has left INCOMPLETE: it was resolved with the
link-layer address an advertisement carried, or deleted (with ICMP address
unreachable errors for the queue, `Checks.resolution_fails`, or on link
failure). The premise is the RFC's: the retransmit timer fires, counting the
solicitations sent; `resolution_premise` shows it can hold. -/
theorem resolution_ends (en : Entry) (h : en.reach = .incomplete) (evs : List EntryEvent) (n : Nat)
    (timer : maxMulticastSolicit ≤ n) (fires : .nud (.retransTimeout n) ∈ evs) :
    ∃ k ≤ evs.length, (runEntry (some en) (evs.take k) = none
      ∨ ∃ en' m, runEntry (some en) (evs.take k) = some en' ∧ en'.linkAddr = some m) := by
  have out : ∀ en : Entry, en.reach = .incomplete →
      reachOf (entryStep (some en) (.nud (.retransTimeout n))).1 ≠ some .incomplete := by
    intro en he
    simp [entryStep, nudStep, he, show ¬ n < maxMulticastSolicit by omega, reachOf]
  obtain ⟨k, hk, hs, before⟩ := leaves_first out evs (some en) fires
  cases k with
  | zero => simp [runEntry, reachOf, h] at hs
  | succ k =>
    refine ⟨k + 1, hk, ?_⟩
    have pre := before k (by omega)
    obtain ⟨en0, he0, hr⟩ : ∃ en0, runEntry (some en) (evs.take k) = some en0 ∧ en0.reach = .incomplete := by
      cases hrun : runEntry (some en) (evs.take k) with
      | none => simp [hrun, reachOf] at pre
      | some en0 => simp [hrun, reachOf] at pre; exact ⟨en0, rfl, pre⟩
    rw [runEntry_take_succ _ _ _ (by omega), he0]
    rw [runEntry_take_succ _ _ _ (by omega), he0] at hs
    rcases incomplete_step en0 hr (evs[k]'(by omega)) with stay | gone | got
    · exact absurd stay hs
    · exact Or.inl gone
    · exact Or.inr got

/-- The premise of `resolution_ends` holds: the timer fires three times. -/
theorem resolution_premise :
    .nud (.retransTimeout maxMulticastSolicit) ∈
      [EntryEvent.nud (.retransTimeout 1), .nud (.retransTimeout 2), .nud (.retransTimeout 3)] := by
  simp [maxMulticastSolicit]

/-- RFC 4861 section 7.3.3: probing ends. A PROBE entry leaves PROBE once the
retransmit timer has expired after MAX_UNICAST_SOLICIT solicitations. -/
theorem probe_ends (en : Entry) (evs : List EntryEvent) (n : Nat)
    (timer : maxUnicastSolicit ≤ n) (fires : .nud (.retransTimeout n) ∈ evs) :
    ∃ k ≤ evs.length, reachOf (runEntry (some en) (evs.take k)) ≠ some .probe := by
  refine leaves (fire := .nud (.retransTimeout n)) (fun en he => ?_) evs (some en) fires
  simp [entryStep, nudStep, he, show ¬ n < maxUnicastSolicit by omega, reachOf]

theorem probe_premise :
    .nud (.retransTimeout maxUnicastSolicit) ∈
      [EntryEvent.nud (.retransTimeout 1), .nud (.retransTimeout 2), .nud (.retransTimeout 3)] := by
  simp [maxUnicastSolicit]

/-- RFC 4861 section 7.3.3: DELAY ends. A DELAY entry leaves DELAY once the
DELAY_FIRST_PROBE_TIME timer fires (to PROBE, with a unicast solicitation). -/
theorem delay_ends (en : Entry) (evs : List EntryEvent) (fires : .nud .delayTimeout ∈ evs) :
    ∃ k ≤ evs.length, reachOf (runEntry (some en) (evs.take k)) ≠ some .delay :=
  leaves (fire := .nud .delayTimeout) (fun en he => by simp [entryStep, nudStep, he, reachOf])
    evs (some en) fires

/-- RFC 4861 section 7.3.3: REACHABLE ends. A REACHABLE entry becomes STALE
once ReachableTime passes without confirmation. -/
theorem reachable_ages (en : Entry) (evs : List EntryEvent) (fires : .nud .reachableTimeout ∈ evs) :
    ∃ k ≤ evs.length, reachOf (runEntry (some en) (evs.take k)) ≠ some .reachable :=
  leaves (fire := .nud .reachableTimeout) (fun en he => by simp [entryStep, nudStep, he, reachOf])
    evs (some en) fires

theorem timer_premises : .nud .delayTimeout ∈ [EntryEvent.nud .delayTimeout]
    ∧ .nud .reachableTimeout ∈ [EntryEvent.nud .reachableTimeout] := by simp

/-! ## Duplicate Address Detection (RFC 4862 section 5.4) -/

/-- The solicitation schedule exists for every DupAddrDetectTransmits: one at
the join and then one every RetransTimer (section 5.4.2). -/
theorem dad_schedule (transmits retransTimer start : Nat) :
    DadTimes transmits retransTimer start start false
      ((List.range transmits).map fun i => start + i * retransTimer) := by
  refine ⟨by simp, le_refl _, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro t ht
    cases transmits with
    | zero => simp at ht
    | succ n => simp [List.range_succ_eq_map] at ht; omega
  · intro i h
    simp; ring

/-- On a `DadTimes` schedule the `i`-th solicitation is `i` RetransTimers after
the first. -/
theorem dad_times_get {transmits retransTimer start joined : Nat} {delayed : Bool} {times : List Nat}
    (sched : DadTimes transmits retransTimer start joined delayed times) :
    ∀ i (h : i < times.length), times[i] = times[0]'(by omega) + i * retransTimer := by
  intro i
  induction i with
  | zero => intro h; simp
  | succ i ih =>
    intro h
    rw [sched.2.2.2.2 i h, ih (by omega)]
    ring

/-- Never stuck: a pending test has a next step. Fewer than
DupAddrDetectTransmits solicitations sent: another is due. All sent: the
verdict is reached RetransTimer after the last. -/
theorem dad_never_stuck (transmits retransTimer lastSent : Nat) (d : Dad) (h : d.sent ≤ transmits) :
    d.sent < transmits ∨ dadDone transmits retransTimer lastSent (lastSent + retransTimer) d = .unique := by
  by_cases lt : d.sent < transmits
  · exact Or.inl lt
  · right; simp [dadDone, show d.sent = transmits by omega]

/-- Liveness (RFC 4862 sections 5.4 and 5.4.2): the test ends.
DupAddrDetectTransmits solicitations sent on a schedule `DadTimes` allows,
the first at `first`, end with the last at `first + (transmits - 1) *
RetransTimer`; with no duplicate found the address is unique, and may be
assigned, at `first + transmits * RetransTimer`. A duplicate found on the way
ends the test at once (`dadOnNa`; `dadOnNs` for another node's
solicitation). -/
theorem dad_ends {transmits retransTimer start joined : Nat} {delayed : Bool} {times : List Nat}
    (sched : DadTimes transmits retransTimer start joined delayed times) (pos : 0 < transmits)
    (first : Nat) (hf : times.head? = some first) (d : Dad) (sent : d.sent = transmits) :
    times.getLast? = some (first + (transmits - 1) * retransTimer)
    ∧ dadDone transmits retransTimer (first + (transmits - 1) * retransTimer)
        (first + transmits * retransTimer) d = .unique := by
  have len := sched.1
  have h0 : times[0]'(by omega) = first := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hf
    exact Option.some.inj hf
  refine ⟨?_, ?_⟩
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), dad_times_get sched _ (by omega),
      h0, len]
  · simp only [dadDone, sent, true_and]
    obtain ⟨k, rfl⟩ : ∃ k, transmits = k + 1 := ⟨transmits - 1, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; ring_nf; omega))]

/-! ## Router discovery (RFC 4861 section 6.3.7) -/

/-- Liveness: a host enabled at `enabled` that solicits on the schedule
section 6.3.7 allows and receives no advertisement concludes there are no
routers 9 seconds later: the last of MAX_RTR_SOLICITATIONS solicitations at
`enabled + 2 * RTR_SOLICITATION_INTERVAL`, then MAX_RTR_SOLICITATION_DELAY. -/
theorem no_routers_by (enabled : Nat) :
    RsTimes enabled [enabled, enabled + rtrSolicitationInterval, enabled + 2 * rtrSolicitationInterval] []
    ∧ NoRoutersAt [enabled, enabled + rtrSolicitationInterval, enabled + 2 * rtrSolicitationInterval] []
        (enabled + 9000) := by
  refine ⟨⟨by simp [maxRtrSolicitations], ?_, ?_, by simp⟩, ⟨by simp [maxRtrSolicitations], rfl, _, rfl, ?_⟩⟩
  · intro t ht; simp at ht; subst ht; simp
  · simp [rtrSolicitationInterval]
  · simp [rtrSolicitationInterval, maxRtrSolicitationDelay]

/-! ## Address and router lifetimes (RFC 4862 section 5.5.4, RFC 4861 section 6.3.5) -/

/-- Liveness: a finite valid lifetime ends. Once its deadline passes the
address is invalid: not a source, not a destination. -/
theorem address_expires (deadline now : Nat) (preferred : Expiry) (h : deadline ≤ now) :
    addressState now (some deadline) preferred = .invalid := by
  simp [addressState, alive]; omega

/-- A finite preferred lifetime ends: the address is then deprecated or
invalid. -/
theorem address_deprecates (valid : Expiry) (deadline now : Nat) (h : deadline ≤ now) :
    addressState now valid (some deadline) ≠ .preferred := by
  unfold addressState
  split
  · simp
  · simp only [alive, decide_eq_true_eq]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; simp

/-- A default router whose advertisement gave a nonzero lifetime has a
deadline, and is no longer alive at it (RFC 4861 section 6.3.5); a zero
lifetime leaves no entry. -/
theorem router_times_out (now lifetime : Nat) (old : Option Nat) :
    (lifetime = 0 ∧ routerUpdate now lifetime old = none)
    ∨ (routerUpdate now lifetime old = some (now + 1000 * lifetime)
        ∧ alive (now + 1000 * lifetime) (routerUpdate now lifetime old) = false) := by
  by_cases z : lifetime = 0
  · left; cases old <;> simp [routerUpdate, z]
  · right; cases old <;> simp [routerUpdate, z, alive]

end Link.Nd.Host.Machine
namespace Link.Arp

/-- RFC 826, Packet Generation and Packet Reception: address resolution
completes when the network delivers the request and the answer. Station X
asks for `target`, held by station Y in the same protocol on the same kind
of hardware; Y, whatever its table and optional steps, answers; X, whatever
its table and optional checks, adding the answer to the request it sent
(`OptionalChecks.adds`: a station may decline the add only for a sender it
did not ask for), then holds Y's hardware address for `target`.
The premise is the delivery RFC 826 assumes ("broadcast to all stations on
the Ethernet cable"); `resolution_premise` shows it can hold. -/
theorem resolution_completes {X Y : Station} {pro : Nat} {xa ya target : Bytes} {p : Packet}
    (req : IsRequest X pro target p)
    (sameHrd : Y.hrd = X.hrd) (sameHwLen : Y.hw.length = X.hw.length)
    (yHolds : (pro, target) ∈ Y.addrs) (yFirst : Y.addrs.find? (·.1 == pro) = some (pro, ya))
    (yLen : ya.length = target.length)
    (xFirst : X.addrs.find? (·.1 == pro) = some (pro, xa)) (xLen : xa.length = target.length)
    (chkY chkX : OptionalChecks) (xAdds : chkX.adds = true) (tblY tblX : Table) :
    ∃ tblY' reply, receive Y chkY tblY p = (tblY', some reply)
      ∧ reply.toHw = X.hw
      ∧ (receive X chkX tblX reply.packet).2 = none
      ∧ Resolves X (receive X chkX tblX reply.packet).1 pro target (.inl Y.hw) := by
  obtain ⟨myAddr, mem, tl, hrd, ppro, op, sha, spa, thaLen, tpa⟩ := req
  refine ⟨(receive Y chkY tblY p).1,
    ⟨p.sha, { p with op := opReply, sha := Y.hw, spa := p.tpa, tha := p.sha, tpa := p.spa }⟩,
    Prod.ext rfl ?_, sha, ?_⟩
  · unfold receive
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hrd, sameHrd]; simp))]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [sha, sameHwLen]; simp))]
    rw [ppro, yFirst]
    simp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [spa, yLen, ← tl]; simp))]
    rw [← ppro, ite_eq_right_of_eq_false _ _ (eq_false (by simp; rw [ppro, tpa]; exact yHolds))]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [op, opRequest]))]
  · unfold receive
    simp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hrd]; simp))]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [sameHwLen]; simp))]
    rw [ppro, xFirst]
    simp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [tpa, xLen]; simp))]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; rw [spa]; exact mem))]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [opReply, opRequest]))]
    refine ⟨rfl, ?_⟩
    simp only [Resolves]
    rw [tpa]
    split
    · rename_i hit
      simp only [xAdds, Bool.not_true, Bool.or_false] at hit
      obtain ⟨e, he, hm⟩ := List.any_eq_true.mp hit
      refine ⟨_, List.mem_map_of_mem he, ?_⟩
      simp only [hm, ite_true]
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact ⟨hm.1, hm.2, trivial⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl⟩

/-- The premise of `resolution_completes` holds: RFC 826's example, X asking
for Y. -/
theorem resolution_premise :
    let X : Station := ⟨hrdEthernet, Examples.xMac.toList, [(Eth.etherTypeIPv4, Examples.xIp)]⟩
    let Y : Station := ⟨hrdEthernet, Examples.yMac.toList, [(Eth.etherTypeIPv4, Examples.yIp)]⟩
    IsRequest X Eth.etherTypeIPv4 Examples.yIp Examples.arpRequest ∧ Y.hrd = X.hrd
      ∧ Y.hw.length = X.hw.length ∧ (Eth.etherTypeIPv4, Examples.yIp) ∈ Y.addrs
      ∧ Y.addrs.find? (·.1 == Eth.etherTypeIPv4) = some (Eth.etherTypeIPv4, Examples.yIp)
      ∧ X.addrs.find? (·.1 == Eth.etherTypeIPv4) = some (Eth.etherTypeIPv4, Examples.xIp) := by
  refine ⟨⟨Examples.xIp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp, by decide,
    by decide⟩

end Link.Arp

end
