import RfcFormLinkCalls
import RfcTags

/-! # Witnesses for the link reading's spec-hole class fixes (2026-11-24)

Each rule of `RfcFormLinkCalls.lean` that the class sweep
(`crm/ideas/spec-hole-classes-sweep-20261124.md`, section 2.3) changed gets a
positive witness (the rule holds on a concrete input that exercises its real
branch) and a negative witness (the reading refuses a concrete input aimed at
exactly that rule's requirement).

* Class A, bare IP (`c.bareIp = false` on every Ethernet event): on a bare IP
  medium no station frame event, no `ipv6DisabledDrop` and no `nd` event can
  take a packet; the packet goes to IP whole (`bareIpIn`).
* Class B, R4-L2: `retransTimeout` restarts only an INCOMPLETE or PROBE
  entry's timer, so a DELAY entry cannot be kept from PROBE.
* Class B, R4-L5: an RA that repeats RetransTimer leaves the deadline anchor
  `retransChangedAt` where it was.
* RFC 4861 7.2.2: an owed solicitation is due RetransTimer after its own
  neighbor's last solicitation, whatever other neighbors' solicitations did. -/

open Machines Aeneas.Std

namespace Link
namespace Calls
namespace ClassWitnesses

open Link.Eth Link.Nd Link.Nd.Host Link.HostModel

/-- Station X of `Checks` on a bare IP medium. -/
def xBare : Config := { Checks.x with bareIp := true }

/-! ## Class A: the bare IP guard -/

/-- A 40-octet IPv4 TCP ACK (`45 00 00 28 ...`), the sweep's trace. -/
def tcpAck : Bytes := [0x45, 0, 0, 0x28] ++ List.replicate 36 0

/-- Positive: on a bare IP medium the ACK goes to IP whole. -/
theorem bare_ack_up :
    Step xBare (State.initial xBare) (.bareIpIn tcpAck (some (.ipv4 tcpAck .unicast)))
      (State.initial xBare) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [tcpAck]

/-- Negative: no station event but IP's `taken` happens on a bare IP medium. -/
theorem bare_station_refused (q q' : State) (e : Station.Ev) (he : e ≠ .taken) :
    ¬ Step xBare q (.station e) q' := by
  rintro ⟨-, -, -, -, -, -, h⟩
  rcases h with h | h
  · exact he h
  · exact Bool.noConfusion h

/-- Negative, the sweep's trace: the ACK cannot be discarded as a short
Ethernet frame. -/
theorem bare_ack_not_bad (q q' : State) :
    ¬ Step xBare q (.station (.bad tcpAck .tooShort)) q' :=
  bare_station_refused q q' _ (by intro h; cases h)

/-- Negative: nor can it be read as an Ethernet frame for IP (an IPv4 packet
from 192.168.x.x reads as a group destination with type C0A8). -/
theorem bare_ack_not_ethernet_ip (q q' : State) (f : Frame) (out : Option (StackBoundary.IpInput Bytes)) :
    ¬ Step xBare q (.station (.ip tcpAck f out)) q' :=
  bare_station_refused q q' _ (by intro h; cases h)

/-- Negative: no Neighbor Discovery event takes a bare IP packet. -/
theorem bare_nd_refused (q q' : State) (b : Bytes) (f : Frame) (t : Nat) (ip : IpFields)
    (icmp : Bytes) (out : Outcome) (d : Bool) :
    ¬ Step xBare q (.nd b f t ip icmp out d) q' := by
  rintro ⟨-, h, -⟩
  exact Bool.noConfusion h

/-- Negative: nor is an IPv6 packet discarded as if IPv6 were disabled. -/
theorem bare_ipv6DisabledDrop_refused (q q' : State) (b : Bytes) (f : Frame) :
    ¬ Step xBare q (.ipv6DisabledDrop b f) q' := by
  rintro ⟨h, -⟩
  exact Bool.noConfusion h

/-- Positive: IP's answer to a packet handed up is still taken on a bare IP
medium. -/
theorem bare_taken_allowed :
    Step xBare (State.initial xBare) (.station .taken) (State.initial xBare) :=
  ⟨_, false, rfl, rfl, rfl, (fun _ _ _ h => by cases h), Or.inl rfl⟩

/-! ## Class B, R4-L2: DELAY becomes PROBE -/

/-- X with neighbor `yLl` in reachability state `r`, its timer set at 0. -/
def withEntry (r : Reach) : State :=
  { State.initial Checks.x with nd := { (State.initial Checks.x).nd with
      cache := fun a => if a = yLl then some ⟨r, some Link.HostModel.yMac, false⟩ else none } }

/-- Positive: an INCOMPLETE entry's RetransTimer runs out at 1000 (the first
retransmission is owed). -/
theorem incomplete_retrans_allowed :
    ∃ q', Step Checks.x (withEntry .incomplete) (.nud 1000 yLl (.retransTimeout 0)) q' := by
  obtain ⟨m, hm⟩ := exists_missedAt Checks.x (withEntry .incomplete).nd 1000
  exact ⟨_, Nat.zero_le _, Or.inr (Or.inr ⟨rfl, by simp [withEntry], by simp [withEntry, State.initial],
    by simp [withEntry, State.initial]⟩), by simp [TimerAfter, withEntry, State.initial, Checks.x],
    m, hm, rfl⟩

private def ndBeforeExhaustion : State :=
  let q := withEntry .incomplete
  { q with nd := { q.nd with
      own := [Checks.xOwn]
      since := fun a => if a = yLl then 2000 else 0
      sent := fun a => if a = yLl then 3 else 0 } }

private def ndAfterExhaustion (missed : Bool) : State :=
  { ndBeforeExhaustion.at 3000 with nd :=
      { ndBeforeExhaustion.nd.applyNud Checks.x.maxOwedUp 3000 yLl (.retransTimeout 3) with
        missedDeadline := missed } }

private theorem nd_exhaustion_facts (missed : Bool) :
    (ndAfterExhaustion missed).nd.cache yLl = none ∧
    (ndAfterExhaustion missed).nd.failedUntil yLl = some 6000 ∧
    (ndAfterExhaustion missed).nd.owedUp = [.unreachable yLl.toList] ∧
    (ndAfterExhaustion missed).nd.assigned xLl = true := by
  simp [ndAfterExhaustion, ndBeforeExhaustion, withEntry, NdState.applyNud, nudStep, maxMulticastSolicit,
    Checks.x, State.initial, NdState.setEntry, NdState.act, pushOwedUp, NdState.assigned,
    Checks.xOwn]

/-- An exhausted IPv6 resolution queues a notice and refuses sends during
its cooldown while the local source remains assigned. -/
theorem nd_exhaustion_starts_cooldown :
    ∃ q', Step Checks.x ndBeforeExhaustion (.nud 3000 yLl (.retransTimeout 3)) q' ∧
      q'.nd.owedUp = [.unreachable yLl.toList] ∧ q'.nd.assigned xLl = true ∧
      Step Checks.x q' (.sendRefused yLl.toList 64 .localNetwork) q' := by
  obtain ⟨missed, clock⟩ := exists_missedAt Checks.x ndBeforeExhaustion.nd 3000
  obtain ⟨cache, deadline, reports, source⟩ := nd_exhaustion_facts missed
  refine ⟨ndAfterExhaustion missed, ?_, reports, source, ?_⟩
  · refine ⟨Nat.zero_le _, Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩), ?_, missed, clock, rfl⟩
    all_goals simp [ndBeforeExhaustion, withEntry, State.initial, TimerAfter, Checks.x]
  · refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, yLl, rfl, by decide +kernel, ?_⟩)), rfl⟩
    refine Or.inr (Or.inr ⟨by simp [cache], Or.inr ⟨cache, 6000, deadline, ?_⟩⟩)
    change 3000 < 6000
    decide

private theorem nd_refusal_requires_cooldown (q : State) (source : q.nd.assigned xLl = true)
    (enabled : q.nd.ipv6Disabled = false)
    (notCooling : ¬ q.nd.CoolingDown yLl q.arp.clock) :
    ¬ SendRefusable Checks.x.station.timeout q yLl.toList 64 .localNetwork := by
  rintro (⟨impossible, _⟩ | ⟨_, length, _⟩ | ⟨_, _, disabled⟩ | ⟨_, hop, eq, _, noSend⟩)
  · cases impossible
  · have size : yLl.toList.length = 16 := by simp
    omega
  · rw [enabled] at disabled
    cases disabled
  · have hopEq : hop = yLl := Vector.toList_inj.mp eq
    subst hop
    rcases noSend with unspecified | loopback | ⟨_, missing | failed⟩
    · exact (by decide +kernel : yLl ≠ Link.Nd.unspecified) unspecified
    · exact (by decide +kernel : yLl ≠ Link.Nd.loopback) loopback
    · exact missing.1 ⟨xLl, source⟩
    · exact notCooling failed.2

/-- The deadline stops justifying refusal at expiry, and no new request is
admitted while the deadline is live. -/
theorem nd_cooldown_expires (missed : Bool) :
    (∀ q', ¬ Step Checks.x (ndAfterExhaustion missed) (.resolve 5999 yLl) q') ∧
    ¬ SendRefusable Checks.x.station.timeout ((ndAfterExhaustion missed).at 6000)
      yLl.toList 64 .localNetwork := by
  obtain ⟨-, deadline, -, assigned⟩ := nd_exhaustion_facts missed
  refine ⟨?_, nd_refusal_requires_cooldown _ assigned rfl ?_⟩
  · intro q' step
    exact step.2.2.2.2.1 ⟨6000, deadline, by decide⟩
  · rintro ⟨expiry, date, later⟩
    change (ndAfterExhaustion missed).nd.failedUntil yLl = some expiry at date
    rw [deadline] at date
    obtain rfl := Option.some.inj date
    exact (Nat.lt_irrefl 6000) later

/-- A full queue preserves the pending entry and starts no failure cooldown. -/
theorem nd_exhaustion_waits_for_a_notice_slot :
    let n := { ndBeforeExhaustion.nd with
      owedUp := List.replicate 16 (.report (.assigned xLl.toList)) }
    n.applyNud (some 16) 3000 yLl (.retransTimeout 3) = n := by
  dsimp only
  simp [ndBeforeExhaustion, withEntry, NdState.applyNud, nudStep, maxMulticastSolicit, State.initial]

/-- A real upper confirmation clears the retained failure exactly for its
neighbor and ends the refusal even before the deadline. -/
theorem nd_confirmation_clears_cooldown (missed : Bool) :
    ∃ q', Step Checks.x (ndAfterExhaustion missed) (.confirm 3001 ⟨yLl.toList⟩) q' ∧
      q'.nd.failedUntil yLl = none ∧
      ¬ SendRefusable Checks.x.station.timeout q' yLl.toList 64 .localNetwork := by
  let q := ndAfterExhaustion missed
  obtain ⟨cache, _, _, assigned⟩ := nd_exhaustion_facts missed
  obtain ⟨m, hm⟩ := exists_missedAt Checks.x q.nd 3001
  let q' := { q.at 3001 with nd :=
    { (q.nd.setObservedEntry 3001 yLl none false).act yLl [] with missedDeadline := m } }
  have cleared : q'.nd.failedUntil yLl = none := by
    simp [q', NdState.setObservedEntry, NdState.act]
  refine ⟨q', ⟨by change 3000 ≤ 3001; decide, m, hm, Or.inl ⟨yLl, rfl, ?_⟩⟩, cleared, ?_⟩
  · simp [q', q, cache, Confirm.event, nudStep]
  · apply nd_refusal_requires_cooldown q' assigned rfl
    rintro ⟨expiry, date, -⟩
    rw [cleared] at date
    cases date

#print axioms nd_exhaustion_starts_cooldown
#print axioms nd_cooldown_expires
#print axioms nd_exhaustion_waits_for_a_notice_slot
#print axioms nd_confirmation_clears_cooldown

/-- Negative, R4-L2's trace: a DELAY entry's timer cannot be restarted by a
`retransTimeout` at any time, so `since` stays and the DELAY deadline holds.
A Neighbor Cache timer is a timer's event: it needs the entry whose timer it
is. -/
@[rfc_trigger timer Link.Calls.Ev.nud]
theorem delay_retrans_refused (t : Nat) (q' : State) :
    ¬ Step Checks.x (withEntry .delay) (.nud t yLl (.retransTimeout 0)) q' := by
  rintro ⟨-, h, -⟩
  rcases h with h | h | ⟨-, hany, -⟩
  · cases h
  · cases h
  · simp [withEntry] at hany

/-- Negative: nor a REACHABLE entry's. -/
theorem reachable_retrans_refused (t : Nat) (q' : State) :
    ¬ Step Checks.x (withEntry .reachable) (.nud t yLl (.retransTimeout 0)) q' := by
  rintro ⟨-, h, -⟩
  rcases h with h | h | ⟨-, hany, -⟩
  · cases h
  · cases h
  · simp [withEntry] at hany

/-! ## RFC 4861 7.3.3: a send never finds an aged REACHABLE entry -/

/-- Neighbor `yLl`'s REACHABLE entry as `withEntry .reachable` holds it. -/
def reachableEntry : Entry := ⟨.reachable, some Link.HostModel.yMac, false⟩

/-- Negative: with the entry REACHABLE since 0 and ReachableTime 30000, no
`send6` step exists at 30000 or later: the send must find the entry STALE, so
its timer runs first. -/
theorem send6_aged_reachable_refused (t : Nat) (f : StackBoundary.Frame) (r : Request)
    (w : Bytes) (q' : State) (ht : 30000 ≤ t) :
    ¬ Step Checks.x (withEntry .reachable) (.send6 t f yLl r w) q' := by
  rintro ⟨-, -, -, -, hfresh, -⟩
  have h := hfresh reachableEntry (by simp [withEntry, State.initial, reachableEntry]) rfl
  simp [withEntry, State.initial, Checks.x] at h
  omega

/-- Positive: at 30000 the entry's timer is a step, and it makes the entry
STALE. -/
theorem aged_reachable_timer_stales :
    ∃ q', Step Checks.x (withEntry .reachable) (.nud 30000 yLl .reachableTimeout) q' ∧
      q'.nd.cache yLl = some ⟨.stale, some Link.HostModel.yMac, false⟩ := by
  obtain ⟨m, hm⟩ := exists_missedAt Checks.x (withEntry .reachable).nd 30000
  refine ⟨_, ⟨Nat.zero_le _, Or.inl rfl, ?_, m, hm, rfl⟩, ?_⟩
  · simp [TimerAfter, withEntry, State.initial, Checks.x]
  · simp [NdState.applyNud, NdState.setEntry, NdState.act, nudStep, withEntry, State.initial, Checks.x]

/-- Positive: from the STALE entry the timer left, a send moves the entry to
DELAY. -/
theorem send6_from_stale_delays (q q' : State) (t : Nat) (f : StackBoundary.Frame)
    (r : Request) (w : Bytes)
    (hq : q.nd.cache yLl = some ⟨.stale, some Link.HostModel.yMac, false⟩)
    (h : Step Checks.x q (.send6 t f yLl r w) q') :
    q'.nd.cache yLl = some ⟨.delay, some Link.HostModel.yMac, false⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, m, -, hrest⟩ := h
  have hmc : isMulticast yLl = false := by decide
  simp only [hmc, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hrest
  obtain ⟨en, m', hen, -, -, -, hq'⟩ := hrest
  rw [hq] at hen
  cases hen
  split at hq' <;> subst hq' <;>
    simp [NdState.setEntry, NdState.act, nudStep]

/-- Positive: at 29999 the entry is still REACHABLE for a send. -/
theorem young_reachable_send_allowed :
    ∀ en, (withEntry .reachable).nd.cache yLl = some en → en.reach = .reachable →
      29999 < (withEntry .reachable).nd.since yLl + (withEntry .reachable).nd.vars.reachableTime := by
  intro en _ _
  simp [withEntry, State.initial, Checks.x]

/-! ## Class B, R4-L5: an unchanged RetransTimer postpones nothing -/

/-- Any accepted RA leaves `retransChangedAt` unless it changed RetransTimer. -/
theorem ra_anchor {c : Config} {n n' : NdState} {t : Nat} {ip : IpFields} {icmp : Bytes}
    {hop : Option Nat} {m o : Bool} {lifetime : Nat} {reachable retrans : Option Nat}
    {os : List Option'}
    (h : Accepts c n t ip icmp (.ra hop m o lifetime reachable retrans) os n') :
    n'.retransChangedAt =
      if (if retrans.getD 0 = 0 then n.vars.retransTimer else retrans.getD 0) ≠ n.vars.retransTimer
      then t else n.retransChangedAt := by
  obtain ⟨sample, vars', -, hv, rfl⟩ := h
  subst hv
  rfl

/-- Positive: an RA that changes RetransTimer from 1000 to 500 moves the
anchor to its arrival. -/
theorem ra_new_retrans_moves_anchor {c : Config} {n n' : NdState} {ip : IpFields} {icmp : Bytes}
    {os : List Option'} (hn : n.vars.retransTimer = 1000)
    (h : Accepts c n 900 ip icmp (.ra none false false 1800 none (some 500)) os n') :
    n'.retransChangedAt = 900 := by
  rw [ra_anchor h, hn]
  simp

/-- Negative, R4-L5's trace: an RA at 900 repeating RetransTimer 1000 cannot
move the anchor to 900 (which would postpone every DAD and NS deadline). -/
theorem ra_same_retrans_keeps_anchor {c : Config} {n n' : NdState} {ip : IpFields} {icmp : Bytes}
    {os : List Option'} (hn : n.vars.retransTimer = 1000) (h0 : n.retransChangedAt = 0)
    (h : Accepts c n 900 ip icmp (.ra none false false 1800 none (some 1000)) os n') :
    n'.retransChangedAt ≠ 900 := by
  rw [ra_anchor h, hn, h0]
  decide

/-! ## Class A: a refused Duplicate Address Detection solicitation is not
counted -/

/-- X testing `xLl`, installed at 0, no solicitation sent. -/
def tentativeX : State :=
  { State.initial Checks.x with nd := { (State.initial Checks.x).nd with
      own := [⟨xLl, false, .tentative ⟨0, 0⟩, none, none⟩] } }

/-- X after the layer below refused the test's solicitation at 0. -/
def refusedX : State :=
  { tentativeX with nd := { tentativeX.nd with
      dadRefused := fun a => if a = xLl then some 0 else none } }

theorem tentativeX_test : tentativeX.nd.test xLl = some ⟨0, 0⟩ := by
  simp [tentativeX, NdState.test]

theorem refusedX_test : refusedX.nd.test xLl = some ⟨0, 0⟩ := by
  simp [refusedX, tentativeX, NdState.test]

theorem tentativeX_not_overdue : ¬ tentativeX.nd.Overdue Checks.x 0 := by
  rintro ⟨-, ⟨a, d, h, hor⟩ | ⟨a, en, h, -⟩ | ⟨a, act, h, -⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩
  · by_cases ha : a = xLl
    · rw [ha] at h hor
      rw [tentativeX_test] at h; cases h
      rcases hor with ⟨-, hlt⟩ | ⟨hs, -⟩
      · simp [tentativeX, State.initial, NdState.dadRetryAt] at hlt
      · simp [Checks.x] at hs
    · simp [tentativeX, NdState.test, Ne.symm ha] at h
  · simp [tentativeX, State.initial] at h
  · simp [tentativeX, State.initial] at h
  · simp [tentativeX, State.initial] at h
  · simp [tentativeX, State.initial] at h

/-- Positive: the refusal at 0 is taken, the test's count stays 0, and the
next solicitation may go RetransTimer (1000) later. -/
theorem dad_refused_not_counted :
    StepOwn Checks.x tentativeX (.dadNs 0 xLl) refusedX ∧
      refusedX.nd.test xLl = some ⟨0, 0⟩ ∧ refusedX.nd.dadRetryAt xLl = 1000 := by
  refine ⟨⟨Nat.le_refl _, rfl, rfl, ⟨0, 0⟩, tentativeX_test, by decide, ?_, false, ?_, ?_⟩,
    refusedX_test, ?_⟩
  · simp [tentativeX, State.initial, NdState.dadRetryAt]
  · simp only [missedAt, tentativeX_not_overdue, or_false]
    simp [tentativeX, State.initial]
  · simp only [refusedX, tentativeX, State.at, State.initial]
  · simp [refusedX, tentativeX, State.initial, NdState.dadRetryAt, Checks.x]

/-- Negative: after the refusal, the test cannot end with the address
unique: no solicitation went, so `xLl` is not assigned. -/
theorem dad_refused_not_assigned (t : Nat) (q' : State) :
    ¬ Step Checks.x refusedX (.dadEnd t xLl) q' := by
  rintro ⟨-, d, hd, hdone, -⟩
  rw [refusedX_test] at hd; cases hd
  simp [dadDone, Checks.x] at hdone

/-- Negative: nor can a solicitation go before RetransTimer passed after the
refusal. A Duplicate Address Detection solicitation is a timer's: it goes
only once RetransTimer passed after the last one sent or refused. -/
@[rfc_trigger timer Link.Calls.Ev.dadNs]
theorem dad_refused_spaced (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request)
    (w : Bytes) (q' : State) : ¬ Step Checks.x refusedX (.dadNs 500 xLl opts ip icmp r w) q' := by
  rintro ⟨-, -, -, d, hd, -, hdue, -⟩
  rw [refusedX_test] at hd; cases hd
  simp [refusedX, tentativeX, State.initial, NdState.dadRetryAt, Checks.x] at hdue

/-! ## Class B (routers): an expired default router is overdue -/

/-- X's Neighbor Discovery state with router `yLl` on the Default Router
List, its lifetime ending at 5000. -/
def withRouter : NdState :=
  { (State.initial Checks.x).nd with routers := fun a => if a = yLl then some 5000 else none }

/-- Positive: within the slack after its lifetime ends (at 5500), the router
not yet discarded is not overdue. -/
theorem router_within_slack_not_overdue : ¬ withRouter.Overdue Checks.x 5500 := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, -⟩ | ⟨a, act, h, -⟩ | ⟨s, h, -⟩ | ⟨a, d, h, hlt⟩⟩
  · simp [withRouter, State.initial, NdState.test] at h
  · simp [withRouter, State.initial] at h
  · simp [withRouter, State.initial] at h
  · simp [withRouter, State.initial] at h
  · simp only [withRouter] at h
    split at h
    · cases h; simp [Checks.x] at hlt
    · cases h

/-- Negative: still listed at `10^9`, the router is overdue, so every timed
event latches `missedDeadline` and `Done` is refused. -/
theorem router_expired_overdue : withRouter.Overdue Checks.x (10 ^ 9) :=
  ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨yLl, 5000, by simp [withRouter], by simp [Checks.x]⟩)))⟩

theorem router_expired_latches (m : Bool) (h : missedAt Checks.x withRouter (10 ^ 9) m) :
    m = true :=
  h.mpr (Or.inr router_expired_overdue)

theorem router_expired_not_done (arp : Station.State) (addrs4 : List (Nat × Bytes))
    (dups : List (Ip6 × Bool)) (m : Bool) (h : missedAt Checks.x withRouter (10 ^ 9) m) :
    ¬ Done Checks.x ⟨arp, addrs4, dups, { withRouter with missedDeadline := m }, []⟩ := by
  rintro ⟨-, -, hm, -⟩
  rw [router_expired_latches m h] at hm
  cases hm

/-- Negative: a listed router, even one alive, is a timer still running, so
the host is not done. -/
theorem router_listed_not_done (arp : Station.State) (addrs4 : List (Nat × Bytes))
    (dups : List (Ip6 × Bool)) :
    ¬ Done Checks.x ⟨arp, addrs4, dups, withRouter, []⟩ := by
  rintro ⟨-, -, -, hnd⟩
  have := (hnd rfl).2.2.2.2.1 yLl
  simp [withRouter] at this

/-- Negative: the router's expiry is a timer's: it cannot happen before its
lifetime ends. -/
@[rfc_trigger timer Link.Calls.Ev.routerExpires]
theorem router_expires_not_early (t : Nat) (ht : t < 5000) (q' : State) :
    ¬ Step Checks.x { State.initial Checks.x with nd := withRouter } (.routerExpires t yLl) q' := by
  rintro ⟨-, d, hd, hle, -⟩
  simp [withRouter] at hd
  omega

/-! ## RFC 4861 7.2.2: one neighbor's solicitations never put off another's -/

/-- X's Neighbor Discovery state with `yLl` INCOMPLETE, resolved at 0 with
its first solicitation at 0 and its retransmission owed, beside whatever the
other neighbors did: `cache`, `owed`, `times` and `sinces` give their entries,
owed solicitations, solicitation times and timers' starts (for instance a new
neighbor resolved and solicited every 1500 ms). -/
def soliciting (cache : Ip6 → Option Entry) (owed : List (Ip6 × Action))
    (times : Ip6 → List Nat) (sinces : Ip6 → Nat) : NdState :=
  { (State.initial Checks.x).nd with
    cache := fun a => if a = yLl then some ⟨.incomplete, none, false⟩ else cache a
    since := fun a => if a = yLl then 0 else sinces a
    sent := fun a => if a = yLl then 1 else 0
    owedNs := (yLl, .multicastNs) :: owed
    nsTimes := fun a => if a = yLl then [0] else times a }

/-- Negative: whatever the other neighbors did, `yLl`'s owed retransmission
is overdue at RetransTimer plus the slack plus one (2001), so the reading
refuses `Done` from there on. -/
theorem others_never_put_off_retransmission (cache : Ip6 → Option Entry)
    (owed : List (Ip6 × Action)) (times : Ip6 → List Nat) (sinces : Ip6 → Nat) :
    (soliciting cache owed times sinces).Overdue Checks.x
      ((State.initial Checks.x).nd.vars.retransTimer + Checks.x.timerSlack + 1) :=
  ⟨rfl, Or.inr (Or.inr (Or.inl ⟨yLl, .multicastNs, by simp [soliciting],
    by simp [soliciting, State.initial, Checks.x]⟩))⟩

/-- `zLl` resolved at 1500 with its solicitation at 1500, beside `yLl`. -/
def solicitingZ : NdState :=
  soliciting (fun a => if a = zLl then some ⟨.incomplete, none, false⟩ else none)
    [(zLl, .multicastNs)] (fun a => if a = zLl then [1500] else [])
    (fun a => if a = zLl then 1500 else 0)

/-- Positive: at RetransTimer after `yLl`'s timer started (1000) nothing is
overdue. -/
theorem retransmission_not_overdue_at_retrans_timer :
    ¬ solicitingZ.Overdue Checks.x (solicitingZ.since yLl + solicitingZ.vars.retransTimer) := by
  have hyz : yLl ≠ zLl := by decide
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, hlt⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩
  · simp [solicitingZ, soliciting, State.initial, NdState.test] at h
  · by_cases ha : a = yLl
    · subst ha
      rcases hor with ⟨hr, -⟩ | ⟨-, hm, -⟩
      · simp [solicitingZ, soliciting] at h; subst h; cases hr
      · simp [solicitingZ, soliciting] at hm
    · by_cases hz : a = zLl
      · subst hz
        rcases hor with ⟨hr, -⟩ | ⟨-, hm, -⟩
        · simp [solicitingZ, soliciting, Ne.symm hyz] at h; subst h; cases hr
        · simp [solicitingZ, soliciting] at hm
      · simp [solicitingZ, soliciting, ha, hz] at h
  · simp only [solicitingZ, soliciting, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp [solicitingZ, soliciting, State.initial, Checks.x] at hlt
    · simp [solicitingZ, soliciting, State.initial, Checks.x, Ne.symm hyz] at hlt
  · simp [solicitingZ, soliciting, State.initial] at h
  · simp [solicitingZ, soliciting, State.initial] at h

/-- Negative: RFC 4861 7.3.3's spacing still holds per neighbor: no
solicitation to `yLl` goes sooner than RetransTimer after its last (at 0). -/
theorem retransmission_spaced (act : Action) (opts : List RawOption) (ip : IpFields)
    (icmp : Bytes) (r : Request) (w : Bytes) (q' : State) :
    ¬ Step Checks.x { State.initial Checks.x with nd := solicitingZ }
      (.ns 999 yLl act opts ip icmp r w) q' := by
  rintro ⟨-, -, -, -, -, hsp, -⟩
  simp [NsSpacing, solicitingZ, soliciting, State.initial, Checks.x] at hsp

open Link.Examples in
private def arpProbe : Arp.Packet :=
  { arpRequest with sha := Link.Examples.yMac.toList, spa := yIp, tpa := xIp }

open Link.Examples in
private def arpProbeFrame : Eth.Request :=
  ⟨Eth.broadcast, Link.Examples.yMac, none, .typed etherTypeArp (Arp.bytes arpProbe)⟩

private def arpProbeWire : Bytes :=
  Link.Model.frame arpProbeFrame

open Link.Examples in
private def arpProbeEvent (t : Nat) : Ev :=
  .station (.request t xIp arpProbe arpProbeFrame arpProbeWire)

open Link.Examples in
private def arpProbing (t : Nat) (attempts : List Nat) : State :=
  let q := State.initial Checks.y
  { q with arp := { q.arp with clock := t, asked := attempts.map ((xIp, ·)) } }

open Link.Examples in
private theorem arpProbeStep (t next : Nat) (attempts : List Nat)
    (onTime : t ≤ next) (spaced : Arp.RequestSpacing (attempts ++ [next])) :
    Step Checks.y (arpProbing t attempts) (arpProbeEvent next)
      (arpProbing next (attempts ++ [next])) := by
  have encoded : Arp.EthRequestEncodes ((arpProbing t attempts).station Checks.y).st
      (arpProbing t attempts).arp.tbl etherTypeIPv4 xIp arpProbe arpProbeFrame arpProbeWire := by
    refine ⟨rfl, ⟨by simp [arpProbing, State.initial, Station.State.tbl],
      ⟨yIp, by simp [arpProbing, State.initial, State.station, Checks.y, Station.Checks.y, Station.Checks.yStation],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by unfold Arp.WellFormed; decide⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    exact (Link.Model.encodes_frame (by decide +kernel)).1
  have timestamps : ((arpProbing t attempts).arp.asked.filter (·.1 = xIp)).map (·.2) = attempts := by
    clear spaced encoded
    induction attempts with
    | nil => rfl
    | cons head tail ih =>
      simpa [arpProbing] using congrArg (List.cons head) ih
  refine ⟨(arpProbing next (attempts ++ [next])).arp, false,
    ⟨onTime, by decide, ?_, Or.inl encoded, ?_, by simp [arpProbing]⟩,
    ?_, rfl, (fun _ _ _ h => by cases h), Or.inr rfl⟩
  · rintro ⟨_, _, _, _, eq, group⟩
    change [192, 0, 2, 1] = _ at eq
    have first := (List.cons.inj eq).1
    rw [← first] at group
    exact (by decide : (192 : UInt8).toNat / 16 ≠ 14) group
  · rw [timestamps]
    exact spaced
  · change missedAt Checks.y (State.initial Checks.y).nd next false
    have initFalse : (State.initial Checks.y).nd.missedDeadline = false := rfl
    simp [missedAt, initFalse, Checks.initial_not_overdue]

open Link.Examples in
private def arpCooling : State :=
  let q := arpProbing 3000 [0, 1000, 2000]
  { q with failed4 := [(xIp, 6000)], nd := { q.nd with owedUp := [.unreachable xIp] } }

set_option maxRecDepth 4096 in
open Link.Examples in
/-- Three spaced requests can reach the cooldown and queue an unreachable notice. -/
theorem arp_failure_reachable :
    Rfc.Runs (fun q => q = State.initial Checks.y) (Step Checks.y)
      [arpProbeEvent 0, arpProbeEvent 1000, arpProbeEvent 2000, .tick 3000,
        .arpResolutionFailed xIp] arpCooling := by
  have tick : Step Checks.y (arpProbing 2000 [0, 1000, 2000]) (.tick 3000)
      (arpProbing 3000 [0, 1000, 2000]) := by
    refine ⟨by decide, false, ?_, rfl⟩
    change missedAt Checks.y (State.initial Checks.y).nd 3000 false
    have initFalse : (State.initial Checks.y).nd.missedDeadline = false := rfl
    simp [missedAt, initFalse, Checks.initial_not_overdue]
  have exhausted : Step Checks.y (arpProbing 3000 [0, 1000, 2000])
      (.arpResolutionFailed xIp) arpCooling := by
    refine ⟨rfl, rfl, by decide, by decide, ?_, ⟨by decide, 2000, rfl, by decide⟩, ?_, by decide, ?_⟩
    · simp [State.ArpCoolingDown, arpProbing, State.initial]
    · simp [arpProbing, State.initial]
    · have expiry : min (2 ^ 64 - 1) (3000 + 3000) = 6000 := by decide +kernel
      change arpCooling = { arpProbing 3000 [0, 1000, 2000] with
        failed4 := (xIp, min (2 ^ 64 - 1) (3000 + 3000)) :: []
        nd := { (arpProbing 3000 [0, 1000, 2000]).nd with owedUp := [.unreachable xIp] } }
      rw [expiry]; rfl
  have start : Rfc.Runs (fun q => q = State.initial Checks.y) (Step Checks.y) [] (arpProbing 0 []) :=
    .nil rfl
  exact .snoc (.snoc (.snoc (.snoc (.snoc start
    (arpProbeStep 0 0 [] (by decide) (by unfold Arp.RequestSpacing; decide)))
    (arpProbeStep 0 1000 [0] (by decide) (by unfold Arp.RequestSpacing; decide)))
    (arpProbeStep 1000 2000 [0, 1000] (by decide) (by unfold Arp.RequestSpacing; decide))) tick) exhausted

private def resolutionReserve : Config :=
  { Checks.y with maxOwedUp := some 16, maxResolutionOwedUp := some 32 }

private def ordinaryReports : List Up :=
  List.replicate 16 (.report (.assigned yLl.toList))

open Link.Examples in
private def beforeReservedFailures : State :=
  let q := arpProbing 3000 [0, 1000, 2000]
  { q with nd := { q.nd with
      cache := fun a => if a = yLl then some ⟨.incomplete, none, false⟩ else none
      since := fun a => if a = yLl then 2000 else 0
      sent := fun a => if a = yLl then 3 else 0
      owedUp := ordinaryReports } }

set_option maxRecDepth 4096 in
open Link.Examples in
/-- Due IPv6 and IPv4 failures append in order behind a full ordinary queue. -/
theorem resolution_reserve_preserves_fifo :
    ∃ ndDone arpDone : State,
      Step resolutionReserve beforeReservedFailures (.nud 3000 yLl (.retransTimeout 3)) ndDone ∧
      ndDone.nd.cache yLl = none ∧
      Step resolutionReserve ndDone (.arpResolutionFailed xIp) arpDone ∧
      arpDone.ArpCoolingDown xIp ∧
      arpDone.nd.owedUp = ordinaryReports ++ [.unreachable yLl.toList, .unreachable xIp] := by
  obtain ⟨missed, deadline⟩ := exists_missedAt resolutionReserve beforeReservedFailures.nd 3000
  let ndBase := (beforeReservedFailures.nd.setEntry 3000 yLl none false).act yLl
    [.addressUnreachable] resolutionReserve.resolutionOwedUp
  let ndDone := { beforeReservedFailures.at 3000 with nd :=
    { ndBase with
      since := fun a => if a = yLl then 3000 else ndBase.since a
      failedUntil := fun a =>
        if a = yLl then some (min (2 ^ 64 - 2) (3000 + 3000)) else ndBase.failedUntil a
      missedDeadline := missed } }
  let arpDone := { ndDone with
    failed4 := [(xIp, 6000)]
    nd := { ndDone.nd with owedUp := ndDone.nd.owedUp ++ [Up.unreachable xIp] } }
  refine ⟨ndDone, arpDone, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩), ?_, missed, deadline, ?_⟩
    all_goals simp [ndDone, ndBase, beforeReservedFailures, arpProbing, State.initial, TimerAfter,
      NdState.applyNud, nudStep, maxMulticastSolicit, Checks.y, resolutionReserve,
      Config.resolutionOwedUp, ordinaryReports]
  · simp [ndDone, ndBase, NdState.setEntry, NdState.act]
  · have retries : ndDone.ArpRetriesExhausted xIp := by
      change (arpProbing 3000 [0, 1000, 2000]).ArpRetriesExhausted xIp
      exact ⟨by decide, 2000, rfl, by decide⟩
    refine ⟨rfl, rfl, by decide, by decide, ?_, retries, ?_, ?_, ?_⟩
    · simp [State.ArpCoolingDown, ndDone, beforeReservedFailures, arpProbing, State.initial, State.at]
    · simp [ndDone, beforeReservedFailures, arpProbing, State.initial, State.at]
    · change ¬ (some 32 : Option Nat).any (· ≤ 17)
      decide
    · have expiry : min (2 ^ 64 - 1) (3000 + 3000) = 6000 := by decide +kernel
      dsimp only [arpDone]
      rw [show ndDone.arp.clock = 3000 by rfl, expiry]
      rfl
  · refine ⟨6000, by simp [arpDone], ?_⟩
    change 3000 < 6000
    decide
  · change pushOwedUp (some 32) ordinaryReports [Up.unreachable yLl.toList] ++
      [Up.unreachable xIp] = _
    have available : (some 32 : Option Nat).any (· ≤ ordinaryReports.length) = false := by decide
    simp only [pushOwedUp, available, Bool.false_eq_true, ite_false, List.append_assoc,
      List.singleton_append]

/-- The reserved space is available only to resolution failures. -/
theorem ordinary_reports_stop_at_the_threshold :
    pushOwedUp resolutionReserve.maxOwedUp ordinaryReports [.report (.assigned yLl.toList)] =
      ordinaryReports := rfl

#print axioms resolution_reserve_preserves_fifo
#print axioms ordinary_reports_stop_at_the_threshold

open Link.Examples in
/-- The queued notice can be read and a send can be refused during cooldown. -/
theorem arp_failure_reports_and_refuses :
    (∃ q', Step Checks.y arpCooling (.up (.unreachable xIp)) q' ∧ q'.nd.owedUp = []) ∧
    Step Checks.y arpCooling (.sendRefused xIp 64 .localNetwork) arpCooling := by
  refine ⟨⟨_, ⟨[], [], rfl, rfl⟩, rfl⟩, ?_, rfl⟩
  apply Or.inr
  apply Or.inl
  exact ⟨rfl, rfl, by decide, by decide,
    Or.inl ⟨by simp [arpCooling, arpProbing, State.initial],
      Or.inr ⟨6000, by simp [arpCooling], by decide⟩⟩⟩

open Link.Examples in
/-- A fresh link cannot fabricate a failure for a next hop it never requested. -/
theorem arp_failure_without_attempts (q' : State) :
    ¬ Step Checks.y (State.initial Checks.y) (.arpResolutionFailed xIp) q' := by
  intro step
  have absent := step.2.2.2.2.2.1
  simp [State.ArpRetriesExhausted, State.initial] at absent

open Link.Examples in
/-- The final retry must be unanswered for a full interval. -/
theorem arp_failure_before_retry_deadline (q' : State) :
    ¬ Step Checks.y (arpProbing 2999 [0, 1000, 2000]) (.arpResolutionFailed xIp) q' := by
  intro step
  have early := step.2.2.2.2.2.1
  simp [State.ArpRetriesExhausted, arpProbing, State.initial] at early

open Link.Examples in
/-- The failure stops justifying send refusal when the cooldown ends. -/
theorem arp_failure_refusal_expires :
    ¬ SendRefusable Checks.y.station.timeout (arpCooling.at 6000) xIp 64 .localNetwork := by
  have expired : ¬ (arpCooling.at 6000).ArpCoolingDown xIp := by
    rintro ⟨expiry, stored, active⟩
    change (xIp, expiry) ∈ [(xIp, 6000)] at stored
    simp only [List.mem_singleton, Prod.mk.injEq] at stored
    rw [stored.2] at active
    exact (Nat.lt_irrefl 6000) active
  intro allowed
  rcases allowed with ⟨wrong, _⟩ | ⟨_, _, _, _, ⟨_, absent | cooling⟩ | ⟨cooling, _⟩⟩ |
    ⟨_, wrong, _⟩ | ⟨_, hop, wrong, _⟩
  · cases wrong
  · simp [State.at, arpCooling, arpProbing, State.initial, Checks.y, Station.Checks.y, Station.Checks.yStation] at absent
  · exact expired cooling
  · exact expired cooling
  · simp [xIp] at wrong
  · have length := congrArg List.length wrong
    simp [xIp] at length

open Link.Examples in
private def arpEntryDuringCooldown (clock expiry : Nat) : State :=
  { arpCooling with
    failed4 := [(xIp, expiry)]
    arp := { arpCooling.arp with
      clock
      heldBack := some 3000
      table := [(⟨etherTypeIPv4, xIp, Link.Examples.xMac.toList⟩, clock)] } }

open Link.Examples in
/-- A matching table entry can be suppressed only with both active timers. -/
theorem arp_refuses_during_cooldown_and_hold_back :
    Step Checks.y (arpEntryDuringCooldown 3000 6000) (.sendRefused xIp 64 .localNetwork)
      (arpEntryDuringCooldown 3000 6000) := by
  refine ⟨Or.inr (Or.inl ⟨rfl, rfl, by decide, by decide, Or.inr ?_⟩), rfl⟩
  exact ⟨⟨6000, by simp [arpEntryDuringCooldown], by decide⟩, 3000, rfl, by decide⟩

open Link.Examples in
/-- A present pair is not refused solely because the link is holding back. -/
theorem arp_hold_back_alone_cannot_refuse :
    ¬ SendRefusable Checks.y.station.timeout (arpEntryDuringCooldown 6000 6000) xIp 64 .localNetwork := by
  have present : ∃ ea ∈ (arpEntryDuringCooldown 6000 6000).arp.table,
      ea.1.pro = etherTypeIPv4 ∧ ea.1.spa = xIp := by
    exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
  have expired : ¬ (arpEntryDuringCooldown 6000 6000).ArpCoolingDown xIp := by
    rintro ⟨expiry, stored, active⟩
    change (xIp, expiry) ∈ [(xIp, 6000)] at stored
    simp only [List.mem_singleton, Prod.mk.injEq] at stored
    rw [stored.2] at active
    exact (Nat.lt_irrefl 6000) active
  intro allowed
  rcases allowed with ⟨wrong, _⟩ | ⟨_, _, _, _, ⟨missing, _⟩ | ⟨cooling, _⟩⟩ |
    ⟨_, wrong, _⟩ | ⟨_, hop, wrong, _⟩
  · cases wrong
  · exact missing present
  · exact expired cooling
  · simp [xIp] at wrong
  · have length := congrArg List.length wrong
    simp [xIp] at length

open Link.Examples in
/-- The clock ending hold-back removes the permission even with cooldown. -/
theorem arp_expired_hold_back_cannot_refuse :
    ¬ SendRefusable Checks.y.station.timeout (arpEntryDuringCooldown 63000 64000) xIp 64 .localNetwork := by
  have present : ∃ ea ∈ (arpEntryDuringCooldown 63000 64000).arp.table,
      ea.1.pro = etherTypeIPv4 ∧ ea.1.spa = xIp := by
    exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
  intro allowed
  rcases allowed with ⟨wrong, _⟩ | ⟨_, _, _, _, ⟨missing, _⟩ | ⟨_, since, holdBack, active⟩⟩ |
    ⟨_, wrong, _⟩ | ⟨_, hop, wrong, _⟩
  · cases wrong
  · exact missing present
  · change some 3000 = some since at holdBack
    obtain rfl := Option.some.inj holdBack
    exact (Nat.lt_irrefl 63000) active
  · simp [xIp] at wrong
  · have length := congrArg List.length wrong
    simp [xIp] at length

end ClassWitnesses
end Calls

/-! ## Class B, R4-L18 (ARP): a send never uses an out-of-date entry -/

namespace Station
namespace ClassWitnesses

open Link.Eth Link.Examples

/-- The station configured with the directed broadcast of its test network. -/
private def directedBroadcast : Bytes := [192, 0, 2, 255]

private def stationWithBroadcast : Config := { Checks.y with ipv4Broadcasts := [directedBroadcast] }

private def directedArp : Arp.Packet := { arpRequest with spa := directedBroadcast }

private def directedArpPayload : Bytes := Arp.bytes directedArp ++ List.replicate 18 0

private def directedArpWire : Bytes :=
  broadcast.toList ++ xMac.toList ++ [8, 6] ++ directedArpPayload

private def directedArpFrame : Frame :=
  ⟨broadcast, xMac, none, .typed etherTypeArp directedArpPayload⟩

set_option maxRecDepth 4096 in
/-- A recognized Ethernet ARP request from a configured directed broadcast is ignored. -/
theorem directed_arp_sender_discarded :
    Step stationWithBroadcast Checks.afterTook (.arpIgnored directedArpWire directedArpFrame) Checks.afterTook := by
  have packet : Arp.ofFrame directedArpFrame = some (.ok directedArp) := rfl
  refine ⟨⟨.envelope, false, Or.inl rfl⟩, ⟨.ok directedArp, packet⟩, ?_, rfl⟩
  exact Or.inr (Or.inr ⟨directedArp, packet, rfl, Or.inl rfl⟩)

/-- A recognized Ethernet ARP request with individual addresses cannot take the discard step. -/
theorem ordinary_arp_sender_not_discarded (next : State) :
    ¬ Step stationWithBroadcast Checks.afterTook (.arpIgnored Checks.requestFrame Checks.requestDecoded) next := by
  intro h
  rcases h.2.2.1 with foreign | ⟨llc, framed⟩ | ⟨packet, decoded, group⟩
  · exact foreign (Or.inr (Or.inr (Or.inl rfl)))
  · cases framed
  · rw [Checks.request_packet, Option.some.injEq, Except.ok.injEq] at decoded
    subst decoded
    rcases group.2 with sender | target
    · change false = true at sender
      cases sender
    · change false = true at target
      cases target

private def broadcastDatagram : Bytes := [0x45, 0, 0, 20] ++ List.replicate 16 0

private def broadcastRequest : Request :=
  ⟨broadcast, yMac, none, .typed etherTypeIPv4 broadcastDatagram⟩

private def broadcastWire : Bytes :=
  header broadcastRequest ++ broadcastDatagram ++ List.replicate 26 0

private theorem broadcast_encodes :
    Ipv4Encodes broadcast yMac none broadcastDatagram broadcastWire := by
  refine ⟨by decide, ⟨by decide, by decide, ?_, ?_, ?_, ?_,
    List.replicate 26 0, Or.inr (Or.inl ⟨by decide, rfl⟩), rfl⟩, ?_⟩
  · intro _ impossible
    cases impossible
  · intro et d frame
    cases frame
    decide
  · intro _ _ impossible
    cases impossible
  · intro _ impossible
    cases impossible
  · exact ⟨List.replicate 26 0, by simp, rfl⟩

/-- A configured directed broadcast can be sent to the Ethernet broadcast address without ARP. -/
theorem directed_broadcast_send_allowed :
    Step stationWithBroadcast Checks.afterTook
      (.send ⟨directedBroadcast, broadcastDatagram, 0⟩ broadcastWire) Checks.afterTook :=
  ⟨⟨rfl, broadcast, yMac, rfl,
    Or.inr (Or.inl ⟨Or.inr ⟨192, 0, 2, 255, rfl, rfl, List.mem_cons_self⟩, rfl⟩),
    broadcast_encodes⟩, rfl⟩

/-- The limited broadcast still maps to the Ethernet broadcast address with no configuration. -/
theorem limited_broadcast_send_allowed :
    Step Checks.y Checks.afterTook
      (.send ⟨[255, 255, 255, 255], broadcastDatagram, 0⟩ broadcastWire) Checks.afterTook :=
  ⟨⟨rfl, broadcast, yMac, rfl, Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩), broadcast_encodes⟩, rfl⟩

/-- Even a configured address whose low bits are not both set is not a broadcast. -/
theorem ordinary_unicast_not_broadcast :
    ¬ ({ Checks.y with ipv4Broadcasts := [xIp] } : Config).isIpv4Broadcast xIp := by
  rintro (limited | ⟨a, b, d, last, address, bits, _⟩)
  · exact (by decide : xIp ≠ [255, 255, 255, 255]) limited
  · simp only [xIp, List.cons.injEq] at address
    have : last = 1 := address.2.2.2.1.symm
    rw [this] at bits
    exact (by decide : ¬ (1 : UInt8).toNat % 4 = 3) bits

/-- Without a learned mapping an ordinary next hop cannot send the broadcast frame. -/
theorem ordinary_unicast_send_refused (next : State) :
    ¬ Step { Checks.y with ipv4Broadcasts := [xIp] } ⟨[], [], [], 0, none⟩
      (.send ⟨xIp, broadcastDatagram, 0⟩ broadcastWire) next := by
  rintro ⟨⟨_, _, _, _, resolved, _⟩, _⟩
  rcases resolved with ⟨e, he, _⟩ | ⟨broadcasted, _⟩ | ⟨a, b, d, last, address, group, _⟩
  · cases he
  · exact ordinary_unicast_not_broadcast broadcasted
  · simp only [xIp, List.cons.injEq] at address
    rw [← address.1] at group
    exact (by decide : ¬ (192 : UInt8).toNat / 16 = 14) group

/-- Positive: right after Y learned X (at 0), X's entry is fresh under the
one-minute timeout, so a send to X may map through it. -/
theorem fresh_after_took :
    Checks.afterTook.fresh 60000 = [⟨etherTypeIPv4, xIp, xMac.toList⟩] := by
  simp [State.fresh, Checks.afterTook, stamp, Merges]

/-- Y's state once the clock reached `10^9` with X's entry still in the
table (no flush logged). -/
def stale : State := { Checks.afterTook with owed := [], clock := 10 ^ 9 }

/-- Negative, R4-L18's trace: at `10^9` the entry stamped 0 is out of date,
so no send to X (192.0.2.1, neither broadcast nor multicast) is allowed. -/
theorem stale_send_refused (f : StackBoundary.Frame) (hf : f.nextHop = xIp) (w : Bytes)
    (q' : State) : ¬ Step Checks.y stale (.send f w) q' := by
  rintro ⟨⟨-, dst, -, -, hres, -⟩, -⟩
  have hfresh : stale.fresh Checks.y.timeout = [] := by
    simp [State.fresh, stale, Checks.afterTook, stamp, Merges, Checks.y]
  rw [hfresh, hf] at hres
  rcases hres with ⟨e, he, -⟩ | ⟨hb, -⟩ | ⟨a, b, c, d, hab, ha, -⟩
  · cases he
  · rcases hb with limited | ⟨_, _, _, _, _, _, listed⟩
    · exact (by decide : xIp ≠ [255, 255, 255, 255]) limited
    · simp [Checks.y] at listed
  · simp only [xIp, List.cons.injEq] at hab
    obtain ⟨rfl, -⟩ := hab
    exact absurd ha (by decide)

/-! ## A multicast IPv4 packet the station sent is not delivered up (RFC 1112 7.3) -/

/-- X's MAC, accepting every group address. -/
def xGroups : Recognition where
  station := xMac
  station_individual := by decide
  active := isGroup
  active_group _ g := g
  promiscuous := false

/-- The IPv4 group 224.0.0.1's MAC (RFC 1112 6.4). -/
def groupMac : Mac := #v[0x01, 0x00, 0x5e, 0, 0, 1]

/-- A multicast IPv4 packet in a frame from `src` to that group. -/
def groupFrame (src : Mac) : Frame := ⟨groupMac, src, none, .typed etherTypeIPv4 [0x45, 0, 0, 20]⟩

/-- Positive: X's own multicast IPv4 packet goes nowhere. -/
theorem own_multicast_not_up : HandsUp xGroups (groupFrame xMac) none := by
  have : OwnMulticast xGroups (groupFrame xMac) := ⟨rfl, by decide, by decide⟩
  unfold HandsUp
  simp [this]

/-- Positive: Y's multicast IPv4 packet to the same group goes to IP. -/
theorem peer_multicast_up :
    HandsUp xGroups (groupFrame yMac) (some (.ipv4 [0x45, 0, 0, 20] .multicast)) := by
  have hr : xGroups.Recognizes (groupFrame yMac).dst := Or.inr (Or.inr (Or.inr (by decide)))
  have ho : ¬ OwnMulticast xGroups (groupFrame yMac) := fun ⟨h, _, _⟩ => absurd h (by decide)
  have hc : cast groupMac = .multicast := by decide
  unfold HandsUp
  rw [ite_eq_left (show xGroups.Recognizes (groupFrame yMac).dst ∧ (groupFrame yMac).tag = none ∧
    ¬ OwnMulticast xGroups (groupFrame yMac) from ⟨hr, rfl, ho⟩)]
  simp [HandsUpClient, groupFrame, hc]

/-- Negative: X's own multicast IPv4 packet cannot be handed up. -/
theorem own_multicast_up_refused (out : StackBoundary.IpInput Bytes) :
    ¬ HandsUp xGroups (groupFrame xMac) (some out) := by
  intro h
  have := h.own ⟨rfl, by decide, by decide⟩
  cases this

/-- Negative: the flush is a timer's event. X's entry, stamped at 0, cannot
be flushed before the one-minute timeout runs out. -/
@[rfc_trigger timer Link.Station.Ev.flush]
theorem flush_not_early (e : Arp.Entry) (q' : State) :
    ¬ Step Checks.y Checks.afterTook (.flush 59999 e 0) q' := by
  rintro ⟨-, -, hle, -⟩
  simp [Checks.y] at hle

end ClassWitnesses
end Station
end Link

#print axioms Link.Calls.ClassWitnesses.bare_ack_up
#print axioms Link.Calls.ClassWitnesses.bare_station_refused
#print axioms Link.Calls.ClassWitnesses.bare_ack_not_bad
#print axioms Link.Calls.ClassWitnesses.bare_nd_refused
#print axioms Link.Calls.ClassWitnesses.bare_taken_allowed
#print axioms Link.Calls.ClassWitnesses.incomplete_retrans_allowed
#print axioms Link.Calls.ClassWitnesses.delay_retrans_refused
#print axioms Link.Calls.ClassWitnesses.send6_aged_reachable_refused
#print axioms Link.Calls.ClassWitnesses.aged_reachable_timer_stales
#print axioms Link.Calls.ClassWitnesses.send6_from_stale_delays
#print axioms Link.Calls.ClassWitnesses.young_reachable_send_allowed
#print axioms Link.Calls.ClassWitnesses.ra_new_retrans_moves_anchor
#print axioms Link.Calls.ClassWitnesses.ra_same_retrans_keeps_anchor
#print axioms Link.Station.ClassWitnesses.directed_broadcast_send_allowed
#print axioms Link.Station.ClassWitnesses.limited_broadcast_send_allowed
#print axioms Link.Station.ClassWitnesses.ordinary_unicast_send_refused
#print axioms Link.Station.ClassWitnesses.fresh_after_took
#print axioms Link.Station.ClassWitnesses.stale_send_refused
#print axioms Link.Calls.ClassWitnesses.dad_refused_not_counted
#print axioms Link.Calls.ClassWitnesses.dad_refused_not_assigned
#print axioms Link.Calls.ClassWitnesses.dad_refused_spaced
#print axioms Link.Calls.ClassWitnesses.router_within_slack_not_overdue
#print axioms Link.Calls.ClassWitnesses.router_expired_overdue
#print axioms Link.Calls.ClassWitnesses.router_expired_not_done
#print axioms Link.Calls.ClassWitnesses.router_listed_not_done
#print axioms Link.Calls.ClassWitnesses.router_expires_not_early
#print axioms Link.Calls.ClassWitnesses.others_never_put_off_retransmission
#print axioms Link.Calls.ClassWitnesses.retransmission_not_overdue_at_retrans_timer
#print axioms Link.Calls.ClassWitnesses.retransmission_spaced
#print axioms Link.Station.ClassWitnesses.flush_not_early
#print axioms Link.Station.ClassWitnesses.own_multicast_not_up
#print axioms Link.Station.ClassWitnesses.peer_multicast_up
#print axioms Link.Station.ClassWitnesses.own_multicast_up_refused
