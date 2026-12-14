import RfcFormLinkCalls
import RfcFormLinkCalls.Routers
import RfcTags

/-! # Witnesses for rules of the link reading

Each rule of `RfcFormLinkCalls.lean` listed below gets a
positive witness (the rule holds on a concrete input that exercises its real
branch) and a negative witness (the reading refuses a concrete input aimed at
exactly that rule's requirement).

* Bare IP (`c.bareIp = false` on every Ethernet event): on a bare IP
  medium no station frame event, no `ipv6DisabledDrop` and no `nd` event can
  take a packet; the packet goes to IP whole (`bareIpIn`).
* `retransTimeout` restarts only an INCOMPLETE or PROBE
  entry's timer, so a DELAY entry cannot be kept from PROBE.
* An RA that repeats RetransTimer leaves the deadline anchor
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

/-- A 40-octet IPv4 TCP ACK (`45 00 00 28 ...`). -/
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

/-- Negative: the ACK cannot be discarded as a short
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

/-! ## DELAY becomes PROBE -/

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
    m, hm, fun h => by simp [NdState.passesRouter, nudStep, withEntry, State.initial, maxMulticastSolicit] at h,
    rfl⟩

private def ndBeforeExhaustion : State :=
  let q := withEntry .incomplete
  { q with nd := { q.nd with
      own := [Checks.xOwn]
      since := fun a => if a = yLl then 2000 else 0
      sent := fun a => if a = yLl then 3 else 0 } }

private def ndAfterExhaustion (missed : Bool) : State :=
  { ndBeforeExhaustion.at 3000 with nd :=
      { ndBeforeExhaustion.nd.afterNud Checks.x 3000 yLl (.retransTimeout 3) none with
        missedDeadline := missed } }

private theorem nd_exhaustion_facts (missed : Bool) :
    (ndAfterExhaustion missed).nd.cache yLl = none ∧
    (ndAfterExhaustion missed).nd.failedUntil yLl = some 6000 ∧
    (ndAfterExhaustion missed).nd.owedUp = [.unreachable yLl.toList] ∧
    (ndAfterExhaustion missed).nd.assigned xLl = true := by
  simp [ndAfterExhaustion, ndBeforeExhaustion, withEntry, NdState.afterNud, NdState.passedNud, NdState.passesRouter,
    NdState.applyNud, nudStep, maxMulticastSolicit, Config.resolutionOwedUp,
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
  · refine ⟨Nat.zero_le _, Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩), ?_, missed, clock,
      fun h => by simp [NdState.passesRouter, ndBeforeExhaustion, withEntry, State.initial] at h, rfl⟩
    all_goals simp [ndBeforeExhaustion, withEntry, State.initial, TimerAfter, Checks.x]
  · refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, yLl, rfl, by decide +kernel, ?_⟩)), rfl⟩
    refine Or.inr (Or.inr ⟨by simp [cache], Or.inr ⟨cache, Or.inl ⟨6000, deadline, ?_⟩⟩⟩)
    change 3000 < 6000
    decide

private theorem nd_refusal_requires_cooldown (c : Config) (q : State) (source : q.nd.assigned xLl = true)
    (enabled : q.nd.ipv6Disabled = false)
    (room : q.nd.resolutionSerial ≠ 2 ^ 64 - 1)
    (notCooling : ¬ q.nd.CoolingDown yLl q.arp.clock) :
    ¬ SendRefusable c q yLl.toList 64 .localNetwork := by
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
    · exact failed.2.elim notCooling (fun exhausted => room exhausted.2)

private theorem nd_cooldown_has_serial_room (missed : Bool) :
    (ndAfterExhaustion missed).nd.resolutionSerial ≠ 2 ^ 64 - 1 := by
  simp [ndAfterExhaustion, ndBeforeExhaustion, withEntry, NdState.afterNud, NdState.passedNud,
    NdState.passesRouter, NdState.applyNud, nudStep, maxMulticastSolicit, Config.resolutionOwedUp,
    Checks.x, State.initial, NdState.setEntry, NdState.act, pushOwedUp]

/-- The deadline stops justifying refusal at expiry, and no new request is
admitted while the deadline is live. -/
theorem nd_cooldown_expires (missed : Bool) :
    (∀ q', ¬ Step Checks.x (ndAfterExhaustion missed) (.resolve 5999 yLl) q') ∧
    ¬ SendRefusable Checks.x ((ndAfterExhaustion missed).at 6000)
      yLl.toList 64 .localNetwork := by
  obtain ⟨-, deadline, -, assigned⟩ := nd_exhaustion_facts missed
  refine ⟨?_, nd_refusal_requires_cooldown Checks.x _ assigned rfl (nd_cooldown_has_serial_room missed) ?_⟩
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
    n.applyNud (some 16) 3000 3000 yLl (.retransTimeout 3) = n := by
  dsimp only
  simp [ndBeforeExhaustion, withEntry, NdState.applyNud, nudStep, maxMulticastSolicit, State.initial]

/-- A real upper confirmation clears the retained failure exactly for its
neighbor and ends the refusal even before the deadline. -/
theorem nd_confirmation_clears_cooldown (missed : Bool) :
    ∃ q', Step Checks.x (ndAfterExhaustion missed) (.confirm 3001 ⟨yLl.toList⟩) q' ∧
      q'.nd.failedUntil yLl = none ∧
      ¬ SendRefusable Checks.x q' yLl.toList 64 .localNetwork := by
  let q := ndAfterExhaustion missed
  obtain ⟨cache, _, _, assigned⟩ := nd_exhaustion_facts missed
  obtain ⟨m, hm⟩ := exists_missedAt Checks.x q.nd 3001
  let q' := { q.at 3001 with nd :=
    { (q.nd.setObservedEntry 3001 yLl none false).act yLl [] with missedDeadline := m } }
  have cleared : q'.nd.failedUntil yLl = none := by
    simp [q', NdState.setObservedEntry, NdState.act]
  refine ⟨q', ⟨by change 3000 ≤ 3001; decide, m, hm, Or.inl ⟨yLl, rfl, ?_⟩⟩, cleared, ?_⟩
  · simp [q', q, cache, Confirm.event, nudStep]
  · apply nd_refusal_requires_cooldown Checks.x q' assigned rfl
    · simpa [q', NdState.setObservedEntry, NdState.setEntry, NdState.act] using
        nd_cooldown_has_serial_room missed
    rintro ⟨expiry, date, -⟩
    rw [cleared] at date
    cases date

/-- Negative: a DELAY entry's timer cannot be restarted by a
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
  refine ⟨_, ⟨Nat.zero_le _, Or.inl rfl, ?_, m, hm,
    fun h => by simp [NdState.passesRouter, nudStep, withEntry, State.initial] at h, rfl⟩, ?_⟩
  · simp [TimerAfter, withEntry, State.initial, Checks.x]
  · simp [NdState.afterNud, NdState.passedNud, NdState.passesRouter, NdState.applyNud, NdState.setEntry, NdState.act, nudStep,
      withEntry, State.initial, Checks.x]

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

/-! ## An unchanged RetransTimer postpones nothing -/

/-- Any accepted RA leaves `retransChangedAt` unless it changed RetransTimer. -/
theorem ra_anchor {c : Config} {n n' : NdState} {t : Nat} {ip : IpFields} {icmp : Bytes}
    {hop : Option Nat} {m o : Bool} {lifetime : Nat} {reachable retrans : Option Nat}
    {os : List Option'}
    (h : Accepts c n t ip icmp (.ra hop m o lifetime reachable retrans) os n') :
    n'.retransChangedAt =
      if (if advertisedTime (retrans.getD 0) maxRetransTimer = 0 then n.vars.retransTimer
          else advertisedTime (retrans.getD 0) maxRetransTimer) ≠ n.vars.retransTimer
      then t else n.retransChangedAt := by
  obtain ⟨sample, vars', -, hv, -, ⟨-, -, -, -, hn⟩ | ⟨-, -, hn⟩⟩ := h <;>
    (obtain ⟨o, r, rfl⟩ := NdState.eq_of_tellIf hn; subst hv; rfl)

/-- Positive: an RA that changes RetransTimer from 1000 to 500 moves the
anchor to its arrival. -/
theorem ra_new_retrans_moves_anchor {c : Config} {n n' : NdState} {ip : IpFields} {icmp : Bytes}
    {os : List Option'} (hn : n.vars.retransTimer = 1000)
    (h : Accepts c n 900 ip icmp (.ra none false false 1800 none (some 500)) os n') :
    n'.retransChangedAt = 900 := by
  rw [ra_anchor h, hn]
  simp [advertisedTime, minAdvertisedTime, maxRetransTimer]

/-- Negative: an RA at 900 repeating RetransTimer 1000 cannot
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
    by simp [soliciting, State.initial, Checks.x, NdState.Moved]⟩))⟩

/-- `yLl` of `soliciting` alone, after the layer below answered "later" at
2000, its retransmission's deadline, with an address assigned then (`src`)
or not. -/
def solicitingDeferred (src : Bool) : NdState :=
  { soliciting (fun _ => none) [] (fun _ => []) (fun _ => 0) with
    deferrals := fun x => if x = 2000 then some src else none }

/-- Positive: the deferral at 2000 moves the retransmission due at 2000 to
2001, as in the native run (a solicitation due, deferred, offered
again at the next time). -/
theorem deferral_moves_retransmission : ¬ (solicitingDeferred true).Overdue Checks.x 2001 := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, -, hmv⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩
  · simp [solicitingDeferred, soliciting, State.initial, NdState.test] at h
  · by_cases ha : a = yLl
    · subst ha
      rcases hor with ⟨hr, -⟩ | ⟨-, hm, -⟩
      · simp [solicitingDeferred, soliciting] at h; subst h; cases hr
      · simp [solicitingDeferred, soliciting] at hm
    · simp [solicitingDeferred, soliciting, ha] at h
  · simp only [solicitingDeferred, soliciting, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    obtain ⟨rfl, -⟩ := h
    exact hmv ⟨true, by simp [solicitingDeferred], by simp [solicitingDeferred, soliciting, State.initial, Checks.x], rfl⟩
  · simp [solicitingDeferred, soliciting, State.initial] at h
  · simp [solicitingDeferred, soliciting, State.initial] at h

/-- Negative: the deferral moves the deadline one time only: not sent at
2001, the retransmission is overdue at 2002. -/
theorem deferral_moves_one_time : (solicitingDeferred true).Overdue Checks.x 2002 :=
  ⟨rfl, Or.inr (Or.inr (Or.inl ⟨yLl, .multicastNs, by simp [solicitingDeferred, soliciting],
    by simp [solicitingDeferred, soliciting, State.initial, Checks.x, NdState.Moved]⟩))⟩

/-- The retransmission due at 2000, deferred at 2000 and again at 2001. -/
def solicitingDeferredTwice : NdState :=
  { soliciting (fun _ => none) [] (fun _ => []) (fun _ => 0) with
    deferrals := fun x => if x = 2000 ∨ x = 2001 then some true else none }

/-- Positive: the layer below deferred at 2000 and again at 2001; the
retransmission due at 2000 may still go at 2002 (backpressure for two times
in a row). -/
theorem deferral_twice_moves_retransmission :
    ¬ solicitingDeferredTwice.Overdue Checks.x 2002 := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, -, hmv⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩
  · simp [solicitingDeferredTwice, soliciting, State.initial, NdState.test] at h
  · by_cases ha : a = yLl
    · subst ha
      rcases hor with ⟨hr, -⟩ | ⟨-, hm, -⟩
      · simp [solicitingDeferredTwice, soliciting] at h; subst h; cases hr
      · simp [solicitingDeferredTwice, soliciting] at hm
    · simp [solicitingDeferredTwice, soliciting, ha] at h
  · simp only [solicitingDeferredTwice, soliciting, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    obtain ⟨rfl, -⟩ := h
    exact hmv ⟨true, by simp [solicitingDeferredTwice], by simp [solicitingDeferredTwice, soliciting, State.initial, Checks.x], rfl⟩
  · simp [solicitingDeferredTwice, soliciting, State.initial] at h
  · simp [solicitingDeferredTwice, soliciting, State.initial] at h

/-- Positive: after the deferrals at 2000 and 2001, the retransmission is
not overdue at 2001 either: a timed event at 2001 after the second deferral
(an arrival, say) does not mark it missed. A state that kept only the last
deferral read it as overdue there. -/
theorem deferral_twice_keeps_first_move :
    ¬ solicitingDeferredTwice.Overdue Checks.x 2001 := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, -, hmv⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩
  · simp [solicitingDeferredTwice, soliciting, State.initial, NdState.test] at h
  · by_cases ha : a = yLl
    · subst ha
      rcases hor with ⟨hr, -⟩ | ⟨-, hm, -⟩
      · simp [solicitingDeferredTwice, soliciting] at h; subst h; cases hr
      · simp [solicitingDeferredTwice, soliciting] at hm
    · simp [solicitingDeferredTwice, soliciting, ha] at h
  · simp only [solicitingDeferredTwice, soliciting, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    obtain ⟨rfl, -⟩ := h
    exact hmv ⟨true, by simp [solicitingDeferredTwice], by simp [solicitingDeferredTwice, soliciting, State.initial, Checks.x], rfl⟩
  · simp [solicitingDeferredTwice, soliciting, State.initial] at h
  · simp [solicitingDeferredTwice, soliciting, State.initial] at h

/-- Negative: the two deferrals move it two times only: overdue at 2003. -/
theorem deferral_twice_moves_two_times : solicitingDeferredTwice.Overdue Checks.x 2003 :=
  ⟨rfl, Or.inr (Or.inr (Or.inl ⟨yLl, .multicastNs, by simp [solicitingDeferredTwice, soliciting],
    by simp [solicitingDeferredTwice, soliciting, State.initial, Checks.x, NdState.Moved]⟩))⟩

/-- Negative: with no address assigned at the deferral the solicitation
could not have gone then (`nsUnsendable` makes no frame), so the deferral
does not move it: overdue at 2001. -/
theorem deferral_without_source_moves_nothing :
    (solicitingDeferred false).Overdue Checks.x 2001 :=
  ⟨rfl, Or.inr (Or.inr (Or.inl ⟨yLl, .multicastNs, by simp [solicitingDeferred, soliciting],
    by simp [solicitingDeferred, soliciting, State.initial, Checks.x, NdState.Moved]⟩))⟩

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
  { q with arp := { q.arp with clock := t, asked := attempts.map ((xIp, ·)),
                               unanswered := attempts.map ((xIp, ·)) } }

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
  · refine ⟨by decide, Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩), ?_, missed, deadline,
      fun h => by simp [NdState.passesRouter, beforeReservedFailures, arpProbing, State.initial] at h, ?_⟩
    all_goals simp [ndDone, ndBase, beforeReservedFailures, arpProbing, State.initial, TimerAfter,
      NdState.afterNud, NdState.passedNud, NdState.passesRouter, NdState.applyNud, nudStep, maxMulticastSolicit, Checks.y, resolutionReserve,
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
      rw [show ndDone.arp.clock = 3000 by rfl, show resolutionReserve.unreachableMs = 3000 by rfl, expiry]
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

open Link.Examples in
/-- The queued notice can be read and a send can be refused during cooldown. -/
theorem arp_failure_reports_and_refuses :
    (∃ q', Step Checks.y arpCooling (.up (.unreachable xIp)) q' ∧ q'.nd.owedUp = []) ∧
    Step Checks.y arpCooling (.sendRefused xIp 64 .localNetwork) arpCooling := by
  refine ⟨⟨_, ⟨[], [], rfl, rfl⟩, rfl⟩, ?_, rfl⟩
  apply Or.inr
  apply Or.inl
  exact ⟨rfl, rfl, by decide, by decide, by simp [arpCooling, arpProbing, State.initial],
    Or.inr ⟨6000, by simp [arpCooling], by decide⟩⟩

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

/-- Accepting a sender's mapping ends that round. Flushing the mapping
cannot make those earlier requests count toward a later failure. -/
theorem arp_failure_requires_attempts_after_learning {c : Config} {q learned expired result : State}
    {b : Bytes} {frame : Eth.Frame} {t learnedAt flushAt : Nat} {chk : Arp.OptionalChecks}
    {p : Arp.Packet} {entry : Arp.Entry}
    (receive : Step c q (.station (.arp b frame t chk p)) learned)
    (mapping : ∃ fresh ∈ learned.arp.table, fresh.1.pro = etherTypeIPv4 ∧
      fresh.1.spa = p.spa ∧ fresh.2 = t ∧ fresh ∉ q.arp.table)
    (flush : Step c learned (.station (.flush flushAt entry learnedAt)) expired) :
    ¬ Step c expired (.arpResolutionFailed p.spa) result := by
  have cleared : learned.arp.unanswered = q.arp.unanswered.filter (fun attempt => attempt.1 != p.spa) := by
    obtain ⟨arp, _, hstep, _, hlearned, _, _⟩ := receive
    obtain ⟨_, _, _, _, _, _, _, hstep⟩ := hstep
    have after : learned.arp = arp := congrArg State.arp hlearned
    have recorded : learned.arp.unanswered = q.arp.unansweredAfter p.spa t learned.arp.table := by
      rw [after, hstep]
    have changed : (learned.arp.table.any (fun row =>
        row.1.pro == etherTypeIPv4 && row.1.spa == p.spa && row.2 == t && !(q.arp.table.contains row))) = true := by
      obtain ⟨fresh, member, protocol, sender, time, new⟩ := mapping
      exact List.any_eq_true.mpr ⟨fresh, member, by simp [protocol, sender, time, new]⟩
    rw [recorded, Station.State.unansweredAfter, ite_eq_left changed]
  have stillCleared : expired.arp.unanswered = learned.arp.unanswered := by
    obtain ⟨arp, _, hstep, _, hexpired, _, _⟩ := flush
    obtain ⟨_, _, _, hstep⟩ := hstep
    rw [congrArg State.arp hexpired, hstep]
  have none : ∀ row ∈ expired.arp.unanswered, row.1 ≠ p.spa := by
    rw [stillCleared, cleared]
    intro row member
    exact bne_iff_ne.mp (List.mem_filter.mp member).2
  have empty : (expired.arp.unanswered.filter (fun row => decide
      (row.1 = p.spa ∧ ((expired.failed4.find? (fun prior => prior.1 == p.spa)).map Prod.snd).getD 0 ≤ row.2))) = [] :=
    List.filter_eq_nil_iff.mpr (fun row member => by simp [none row member])
  intro failure
  have retries := failure.2.2.2.2.2.1
  dsimp only [State.ArpRetriesExhausted] at retries
  rw [empty] at retries
  exact (by decide : ¬ 3 ≤ (List.map Prod.snd ([] : List (Bytes × Nat))).length) retries.1

open Link.Examples in
/-- The failure stops justifying send refusal when the cooldown ends. -/
theorem arp_failure_refusal_expires :
    ¬ SendRefusable Checks.y (arpCooling.at 6000) xIp 64 .localNetwork := by
  have expired : ¬ (arpCooling.at 6000).ArpCoolingDown xIp := by
    rintro ⟨expiry, stored, active⟩
    change (xIp, expiry) ∈ [(xIp, 6000)] at stored
    simp only [List.mem_singleton, Prod.mk.injEq] at stored
    rw [stored.2] at active
    exact (Nat.lt_irrefl 6000) active
  intro allowed
  rcases allowed with ⟨wrong, _⟩ | ⟨_, _, _, _, _, absent | cooling⟩ |
    ⟨_, wrong, _⟩ | ⟨_, hop, wrong, _⟩
  · cases wrong
  · simp [State.at, arpCooling, arpProbing, State.initial, Checks.y, Station.Checks.y, Station.Checks.yStation] at absent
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
      table := [(⟨etherTypeIPv4, xIp, Link.Examples.xMac.toList⟩, clock)] } }

open Link.Examples in
/-- A next hop whose pair the table holds is never refused, its resolution
cooling down or not (call 6: the pair can be dropped first). -/
theorem arp_present_pair_cannot_refuse :
    ¬ SendRefusable Checks.y (arpEntryDuringCooldown 3000 6000) xIp 64 .localNetwork := by
  have present : ∃ ea ∈ (arpEntryDuringCooldown 3000 6000).arp.table,
      ea.1.pro = etherTypeIPv4 ∧ ea.1.spa = xIp := by
    exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
  intro allowed
  rcases allowed with ⟨wrong, _⟩ | ⟨_, _, _, _, missing, _⟩ | ⟨_, wrong, _⟩ | ⟨_, hop, wrong, _⟩
  · cases wrong
  · exact missing present
  · simp [xIp] at wrong
  · have length := congrArg List.length wrong
    simp [xIp] at length

/-! ## Bounded Default Router List (RFC 4861 section 6.3.4) -/

private def r3Mac : Mac := #v[0x02, 0, 0, 0, 0, 3]
private def r3Ll : Ip6 := linkLocalOf (interfaceIdentifier r3Mac)
private def destD : Ip6 := #v[0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def raIp (src : Ip6) : IpFields := { src := src, dst := allNodes, hopLimit := 255 }
private def xRouters2 : Config := { Checks.x with maxRouters := some 2 }
private def xRouters3 : Config := { Checks.x with maxRouters := some 3 }

private def twoLiveRouters : NdState :=
  { (State.initial xRouters2).nd with
    routers := fun a => if a = xLl then some 5000 else if a = yLl then some 6000 else none
    routerPlaces := [some xLl, some yLl]
    dest := fun d => if d = destD then some r3Ll else none }

private def oneExpiredRouter : NdState :=
  { (State.initial xRouters2).nd with
    cache := fun a => if a = yLl then some ⟨.reachable, some yMac, true⟩ else none
    routers := fun a => if a = xLl then some 5000 else if a = yLl then some 1000 else none
    routerPlaces := [some xLl, some yLl]
    dest := fun d => if d = destD then some yLl else none }

private theorem rok30000 : ReachableTimeOk (raBaseReachableTime (State.initial xRouters2).nd.vars 0) 30000 := by
  simp [State.initial, xRouters2, Checks.x, ReachableTimeOk, raBaseReachableTime, advertisedTime]

private theorem twoLiveRouters_agree : twoLiveRouters.PlacesAgree := by
  intro x
  by_cases hx : x = xLl
  · subst hx
    simp [twoLiveRouters]
  · by_cases hy : x = yLl
    · subst hy
      simp [twoLiveRouters, show yLl ≠ xLl by decide]
    · simp [twoLiveRouters, hx, hy]

private theorem oneExpiredRouter_agree : oneExpiredRouter.PlacesAgree := by
  intro x
  by_cases hx : x = xLl
  · subst hx
    simp [oneExpiredRouter]
  · by_cases hy : x = yLl
    · subst hy
      simp [oneExpiredRouter, show yLl ≠ xLl by decide]
    · simp [oneExpiredRouter, hx, hy]

private theorem twoLiveRouters_full2 : routersFull xRouters2 twoLiveRouters 1000 :=
  ⟨2, rfl, Nat.le_refl _, [xLl, yLl], by decide, rfl, fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [twoLiveRouters]
    · rcases List.mem_singleton.mp hr with rfl; simp [twoLiveRouters, show yLl ≠ xLl by decide]⟩

private theorem twoLiveRouters_not_full3 : ¬ routersFull xRouters3 twoLiveRouters 1000 := by
  rintro ⟨_, hlim, -, rs, hnd, hlen, hlive⟩; cases hlim
  match rs, hnd, hlen with
  | [a, b, c], hnd, _ =>
    have hmem : ∀ r ∈ [a, b, c], r = xLl ∨ r = yLl := fun r hr => by
      have h := hlive r hr; simp only [twoLiveRouters] at h
      by_cases h1 : r = xLl
      · exact Or.inl h1
      · by_cases h2 : r = yLl
        · exact Or.inr h2
        · simp [h1, h2] at h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hmem a (by simp) with rfl | rfl <;> rcases hmem b (by simp) with rfl | rfl <;>
      rcases hmem c (by simp) with rfl | rfl <;>
      first | exact hnd.1.1 rfl | exact hnd.1.2 rfl | exact hnd.2.1 rfl

private theorem oneExpiredRouter_not_full2 : ¬ routersFull xRouters2 oneExpiredRouter 1000 := by
  rintro ⟨_, hlim, -, rs, hnd, hlen, hlive⟩; cases hlim
  match rs, hnd, hlen with
  | [a, b], hnd, _ =>
    have hmem : ∀ r ∈ [a, b], r = xLl := fun r hr => by
      have h := hlive r hr; simp only [oneExpiredRouter] at h
      by_cases h1 : r = xLl
      · exact h1
      · by_cases h2 : r = yLl
        · simp [h2, show yLl ≠ xLl by decide] at h
        · simp [h1, h2] at h
    have ha := hmem a (by simp); have hb := hmem b (by simp); subst ha; subst hb; simp at hnd

/-- Full two-place list: a positive RA from an unlisted third router omits it,
keeps cache and parameter updates, and retains its Redirect next hop. -/
theorem ra_full_two_omits_and_keeps_redirect :
    ∃ d n', Accepts xRouters2 twoLiveRouters 1000 (raIp r3Ll) []
      (.ra (some 64) false false 1800 none none) [.sourceLinkAddr r3Mac.toList] n' false d ∧
      n'.routers r3Ll = none ∧ n'.routers xLl = some 5000 ∧ n'.routers yLl = some 6000 ∧
      n'.dest destD = some r3Ll ∧ n'.cache r3Ll = some ⟨.stale, some r3Mac, true⟩ ∧
      n'.vars.curHopLimit = 64 ∧ n'.ras = [1000] := by
  refine ⟨_, _, ⟨30000, _, rok30000, rfl, ⟨by simp, Or.inl ⟨by simp [twoLiveRouters, raIp, show r3Ll ≠ xLl by decide,
    show r3Ll ≠ yLl by decide], by decide, twoLiveRouters_full2, (NdState.exists_defaultRouter _ (by exact NdState.placesAgree_of_eq twoLiveRouters_agree rfl rfl)).choose_spec, rfl⟩⟩⟩, ?_⟩
  simp [NdState.observe, twoLiveRouters, raIp, State.initial, NdState.setObservedEntry, NdState.setEntry,
    raLearn, slla, ethLinkAddr, raVariables, r3Mac, show r3Ll ≠ xLl by decide,
    show r3Ll ≠ yLl by decide, show yLl ≠ xLl by decide]
  decide

/-- Larger three-place arena with two live routers: adds a third and cannot omit it. -/
theorem ra_three_places_adds_and_cannot_omit :
    (∃ d n', Accepts xRouters3 twoLiveRouters 1000 (raIp r3Ll) []
      (.ra none false false 1800 none none) [] n' false d ∧ n'.routers r3Ll = some (1000 + 1000 * 1800)) ∧
    (∀ d n', Accepts xRouters3 twoLiveRouters 1000 (raIp r3Ll) []
      (.ra none false false 1800 none none) [] n' false d → n'.routers r3Ll ≠ none) := by
  refine ⟨⟨_, _, ⟨30000, _, rok30000, rfl, ⟨by simp, Or.inr ⟨fun ⟨_, _, hf⟩ => twoLiveRouters_not_full3 hf,
      (NdState.exists_defaultRouter _ (by
        exact (NdState.placesAgree_list twoLiveRouters_agree r3Ll (1000 + 1000 * 1800)
          (by funext x; simp [twoLiveRouters, raIp, routerUpdate, show r3Ll ≠ xLl by decide,
            show r3Ll ≠ yLl by decide])
          (by simp [twoLiveRouters, raIp, routerUpdate, show r3Ll ≠ xLl by decide,
            show r3Ll ≠ yLl by decide])))).choose_spec, rfl⟩⟩⟩,
    by simp [twoLiveRouters, raIp, routerUpdate, show r3Ll ≠ xLl by decide, show r3Ll ≠ yLl by decide]⟩, ?_⟩
  rintro d n' ⟨_, _, -, rfl, -, ⟨-, -, hf, -⟩ | ⟨-, -, rfl⟩⟩
  · exact (twoLiveRouters_not_full3 hf).elim
  · simp [twoLiveRouters, raIp, routerUpdate, show r3Ll ≠ xLl by decide, show r3Ll ≠ yLl by decide]

/-- Full two-place list: refreshing a listed router still updates its deadline. -/
theorem ra_full_two_refreshes_listed :
    ∀ d n', Accepts xRouters2 twoLiveRouters 1000 (raIp xLl) []
      (.ra none false false 9 none none) [] n' false d → n'.routers xLl = some (1000 + 1000 * 9) := by
  rintro d n' ⟨_, _, -, rfl, -, ⟨hnone, -⟩ | ⟨-, -, rfl⟩⟩
  · simp [twoLiveRouters, raIp] at hnone
  · simp [twoLiveRouters, raIp, routerUpdate]

/-- An expired router leaves space in a two-place list; genuine expiry drops `dest`. -/
theorem ra_expired_slot_adds_and_expiry_drops_dest :
    (∀ d n', Accepts xRouters2 oneExpiredRouter 1000 (raIp r3Ll) []
      (.ra none false false 1800 none none) [] n' false d → n'.routers r3Ll = some (1000 + 1000 * 1800)) ∧
    (∃ d q', Step xRouters2 { State.initial xRouters2 with nd := oneExpiredRouter }
      (.routerExpires 1000 yLl d) q' ∧ q'.nd.routers yLl = none ∧ q'.nd.dest destD = none) := by
  refine ⟨?_, ?_⟩
  · rintro d n' ⟨_, _, -, rfl, -, ⟨-, -, hf, -⟩ | ⟨-, -, rfl⟩⟩
    · exact (oneExpiredRouter_not_full2 hf).elim
    · simp [oneExpiredRouter, raIp, routerUpdate, show r3Ll ≠ xLl by decide, show r3Ll ≠ yLl by decide]
  · obtain ⟨m, hm⟩ := exists_missedAt xRouters2 oneExpiredRouter 1000
    obtain ⟨d, n', hn'⟩ := NdState.exists_routersChanged
      { oneExpiredRouter with
        routers := fun x => if x = yLl then none else oneExpiredRouter.routers x
        routerPlaces := unlistRouter oneExpiredRouter.routerPlaces yLl
        dest := oneExpiredRouter.dest.dropRouter yLl
        missedDeadline := m } (NdState.placesAgree_unlist oneExpiredRouter_agree yLl rfl rfl) xRouters2.maxOwedUp
    obtain ⟨o, r, he⟩ := hn'.eq
    exact ⟨d, _, ⟨Nat.zero_le _, 1000, by simp [oneExpiredRouter, show yLl ≠ xLl by decide],
      Nat.le_refl _, m, hm, n', hn', rfl⟩, by simp [he], by simp [he, oneExpiredRouter, DestinationCache.dropRouter]⟩

/-- Zero-lifetime RA and NA router-flag withdrawal still remove the router and drop `dest`. -/
theorem genuine_router_removal_drops_dest :
    (∃ d n', Accepts xRouters2 oneExpiredRouter 1000 (raIp yLl) []
      (.ra none false false 0 none none) [] n' false d ∧ n'.routers yLl = none ∧ n'.dest destD = none) ∧
    (∃ d n', Accepts xRouters2 oneExpiredRouter 1000 (raIp yLl) []
      (.na false true true yLl) [] n' false d ∧ n'.routers yLl = none ∧ n'.dest destD = none) := by
  let r := naUpdate false true true (tlla []) (oneExpiredRouter.cache yLl)
  let nNa := (oneExpiredRouter.setObservedEntry 1000 yLl r.1 (r.1.any (·.reach == .reachable))).act yLl r.2
  obtain ⟨dC, nC, hC⟩ := nNa.exists_routersChanged (NdState.placesAgree_unlist oneExpiredRouter_agree yLl
    (by simp [nNa, r, NdState.act, NdState.setObservedEntry, NdState.setEntry, naUpdate, tlla, oneExpiredRouter])
    (by simp [nNa, r, NdState.act, NdState.setObservedEntry, NdState.setEntry, naUpdate, tlla, oneExpiredRouter])) xRouters2.maxOwedUp
  obtain ⟨o, rt, he⟩ := hC.eq
  refine ⟨⟨_, _, ⟨30000, _, rok30000, rfl, ⟨by simp, Or.inr ⟨fun ⟨_, hpos, _⟩ => Nat.lt_irrefl 0 hpos,
      (NdState.exists_defaultRouter _ (by
        exact (NdState.placesAgree_unlist oneExpiredRouter_agree yLl
          (by funext x; simp [raIp, routerUpdate, oneExpiredRouter, show yLl ≠ xLl by decide])
          (by simp [raIp, routerUpdate, oneExpiredRouter, show yLl ≠ xLl by decide])))).choose_spec, rfl⟩⟩⟩,
    by simp [oneExpiredRouter, raIp, routerUpdate, show yLl ≠ xLl by decide],
    by simp [oneExpiredRouter, raIp, routerUpdate, DestinationCache.dropRouter, show yLl ≠ xLl by decide]⟩,
    ⟨dC, nC, ?_, ?_, ?_⟩⟩
  · have ht : oneExpiredRouter.test yLl = none := by simp [oneExpiredRouter, State.initial, NdState.test]
    have ha : oneExpiredRouter.assigned yLl = false := by
      simp [oneExpiredRouter, State.initial, NdState.assigned]
    simp only [Accepts, ht, ha, Bool.false_eq_true, ↓reduceIte]
    exact hC
  · rw [he]
    simp [nNa, r, oneExpiredRouter, NdState.act, NdState.setObservedEntry, NdState.setEntry, naUpdate, tlla]
  · rw [he]
    simp [nNa, r, oneExpiredRouter, NdState.act, NdState.setObservedEntry, NdState.setEntry, naUpdate, tlla,
      DestinationCache.dropRouter]

/-! ## Known-only solicited replies and claim-governed cache eviction -/

private def knownOnlyConfig : Config :=
  { Checks.x with answerOnlyKnownNs := true, allowClaimEviction := true }

private def otherMac : Mac := #v[0x02, 0x00, 0x00, 0x00, 0x00, 0x09]

private def assignedWithCache (cache : Ip6 → Option Entry) : NdState :=
  { (State.initial knownOnlyConfig).nd with
    own := [⟨xLl, false, .assigned true, none, none⟩]
    cache := cache }

/-- Positive: under `answerOnlyKnownNs`, a unicast NS without SLLA from an
uncached source queues no Neighbor Advertisement. -/
theorem ns_unknown_without_slla_owes_nothing {n' : NdState} {icmp : Bytes}
    (h : Accepts knownOnlyConfig (assignedWithCache fun _ => none) 10
      ⟨yLl, xLl, 255, [], 0, none⟩ icmp (.ns xLl) [] n') :
    n'.owedNa = [] := by
  have hunspec : isUnspecified yLl = false := by decide
  simp [Accepts, NdState.WithObservation, NdState.observe, knownOnlyConfig, hunspec, nsReplyMac, slla, assignedWithCache, NdState.test,
    NdState.assigned] at h
  subst h
  rfl

/-- Positive: when the received SLLA differs from the cached MAC, the SLLA
takes precedence as the queued reply MAC. -/
theorem ns_known_slla_overrides_cached_mac {n' : NdState} {icmp : Bytes}
    (h : Accepts knownOnlyConfig
      (assignedWithCache fun a => if a = yLl then some ⟨.stale, some Link.HostModel.yMac, false⟩ else none)
      10 ⟨yLl, xLl, 255, [], 0, none⟩ icmp (.ns xLl) [.sourceLinkAddr otherMac.toList] n') :
    n'.owedNa = [⟨10, ⟨yLl, xLl, 255, [], 0, none⟩, icmp, xLl, some otherMac⟩] := by
  have hunspec : isUnspecified yLl = false := by decide
  have hslla : slla [.sourceLinkAddr otherMac.toList] = some otherMac := by decide
  simp [Accepts, NdState.WithObservation, NdState.observe, knownOnlyConfig, hunspec, nsReplyMac, hslla, assignedWithCache, NdState.test,
    NdState.assigned, State.initial] at h
  subst h
  rfl

/-- Positive & negative: a cache-only unicast solicitation retains its stored
reply MAC even after the peer's cache entry is evicted, accepting emission to
that MAC and refusing any other MAC. -/
theorem pending_reply_mac_survives_cache_eviction {n1 : NdState} {icmp : Bytes}
    (hacc : Accepts knownOnlyConfig
      (assignedWithCache fun a => if a = yLl then some ⟨.stale, some Link.HostModel.yMac, false⟩ else none)
      10 ⟨yLl, xLl, 255, [], 0, none⟩ icmp (.ns xLl) [] n1) :
    ∃ s ∈ n1.owedNa,
      let nEvicted := n1.setEntry 20 yLl none false
      nEvicted.cache yLl = none ∧
      NaUnicastDstOk knownOnlyConfig nEvicted s ⟨xLl, yLl, 255, [], 0, none⟩
        ⟨Link.HostModel.yMac, Link.HostModel.xMac, none, .typed etherTypeIPv6 []⟩ ∧
      ¬ NaUnicastDstOk knownOnlyConfig nEvicted s ⟨xLl, yLl, 255, [], 0, none⟩
        ⟨otherMac, Link.HostModel.xMac, none, .typed etherTypeIPv6 []⟩ := by
  have hunspec : isUnspecified yLl = false := by decide
  simp [Accepts, NdState.WithObservation, NdState.observe, knownOnlyConfig, hunspec, nsReplyMac, slla, assignedWithCache, NdState.test,
    NdState.assigned, State.initial] at hacc
  subst hacc
  refine ⟨⟨10, ⟨yLl, xLl, 255, [], 0, none⟩, icmp, xLl, some Link.HostModel.yMac⟩,
    by simp, by simp [NdState.setEntry], ?_, ?_⟩
  · intro _
    simp [knownOnlyConfig, NdState.setEntry]
  · intro hbad
    have hnmc : isMulticast yLl = false := by decide
    have h := hbad hnmc
    simp [knownOnlyConfig] at h
    exact (by decide : Link.HostModel.yMac ≠ otherMac) h.1

/-- Negative: no claim may evict an address on the Default Router List. -/
theorem evict_protects_listed_router (claim : EvictClaim) (q q' : State) (t : Nat)
    (hlisted : (q.nd.routers yLl).isSome = true) :
    ¬ Step knownOnlyConfig q (.evict t claim yLl) q' := by
  rintro ⟨-, -, hnone, -⟩
  cases hr : q.nd.routers yLl <;> simp [hr] at hlisted hnone

/-- Positive & negative: only the router claim may evict a cooling-down failed
entry (`cache = none`, `failedUntil = some _`); peer and send claims cannot. -/
theorem evict_cooldown_router_only (q' : State) :
    let qCool : State :=
      { State.initial knownOnlyConfig with
        nd := { (State.initial knownOnlyConfig).nd with
          failedUntil := fun a => if a = yLl then some 5000 else none
          routers := fun a => if a = xLl then some 5000 else none } }
    (∃ q1, Step knownOnlyConfig qCool (.evict 100 (.router xLl) yLl) q1 ∧ q1.nd.failedUntil yLl = none) ∧
    ¬ Step knownOnlyConfig qCool (.evict 100 (.send xLl) yLl) q' ∧
    ¬ Step knownOnlyConfig qCool (.evict 100 (.peer xLl) yLl) q' := by
  intro qCool
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ qCool.at 100 with nd := { qCool.nd with
        failedUntil := fun x => if x = yLl then none else qCool.nd.failedUntil x
        missedDeadline := false } }, ?_, by simp⟩
    refine ⟨by simp [qCool, State.initial], rfl,
      by simp [qCool, show yLl ≠ xLl by decide],
      ⟨by decide, by simp [qCool]⟩, false, ?_, Or.inr (Or.inr ⟨by simp [qCool, State.initial],
        by simp [qCool], rfl⟩)⟩
    simp [missedAt, qCool, State.initial, NdState.Overdue, NdState.test]; omega
  · rintro ⟨-, -, -, -, -, -, ⟨en, hca, -⟩ | ⟨en, hca, -⟩⟩ <;>
      simp [qCool, State.initial] at hca
  · rintro ⟨-, -, -, -, -, -, ⟨en, hca, -⟩⟩
    simp [qCool, State.initial] at hca

/-- A claim naming an unlisted router cannot evict a cache entry. -/
theorem evict_refuses_unlisted_requester (q q' : State) (t : Nat) (requester victim : Ip6)
    (unlisted : q.nd.routers requester = none) :
    ¬ Step knownOnlyConfig q (.evict t (.router requester) victim) q' := by
  rintro ⟨-, -, -, ⟨-, listed⟩, -⟩
  simp [unlisted] at listed

/-! ## Enhanced Duplicate Address Detection with six-octet nonces -/

private def xEnhanced : Config := { Checks.x with enhancedDad := true }

private def enhancedDadIp : IpFields :=
  ⟨unspecified, solicitedNode xLl, 255, [], 0, none⟩

private def tentativeEnhanced (sent : Nat) (nonce : Option Nat) : NdState :=
  { (State.initial xEnhanced).nd with
    own := [⟨xLl, false, .tentative ⟨sent, 0⟩, none, none⟩]
    dadNonce := fun a => if a = xLl then nonce else none }

private def twoTentativeEnhanced : NdState :=
  { (State.initial xEnhanced).nd with
    own := [⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩,
            ⟨yLl, false, .tentative ⟨1, 0⟩, none, none⟩]
    dadNonce := fun a => if a = xLl then some 0x112233445566 else if a = yLl then some 0x665544332211 else none }

private def nonceOpt (n : Nat) : Option' :=
  .unrecognized optNonce (nonceRawOption n).body

private theorem ends_duplicate_ne_self {c : Config} {n : NdState} {a : Ip6}
    (h : n.Ends c a .duplicate n) (hin : ∃ o ∈ n.own, o.address = a) : False := by
  obtain ⟨own', reports, ⟨_, _, _, hrem⟩, hst⟩ := h
  obtain ⟨o, ho, hoa⟩ := hin
  have hown := congrArg NdState.own hst
  dsimp only at hown
  rw [hown] at ho
  have ho' : o ∈ own' := by
    split at ho
    · exact List.mem_of_mem_filter ho
    · exact ho
  rw [hrem] at ho'
  simp only [without, List.mem_filter, bne_iff_ne, ne_eq] at ho'
  exact ho'.2 hoa

/-- Negative: with enhanced DAD enabled and a nonce drawn, a DAD solicitation
cannot omit the six-octet Nonce option. -/
theorem enhanced_dad_send_refuses_missing_nonce (ip : IpFields) (icmp : Bytes) (r : Request)
    (w : Bytes) (q' : State) :
    ¬ Step xEnhanced { State.initial xEnhanced with nd := tentativeEnhanced 0 (some 0x112233445566) }
      (.dadNs 0 xLl [] ip icmp r w) q' := by
  rintro ⟨-, -, -, -, -, -, -, -, -, hopt, -⟩
  have h := hopt rfl
  simp [tentativeEnhanced, dadNonceOptions] at h

/-- Negative: when the nonce stream is exhausted (`dadNonce = none`), a DAD
solicitation cannot invent a wire nonce. -/
theorem enhanced_dad_send_refuses_invented_nonce (n : Nat) (ip : IpFields) (icmp : Bytes)
    (r : Request) (w : Bytes) (q' : State) :
    ¬ Step xEnhanced { State.initial xEnhanced with nd := tentativeEnhanced 0 none }
      (.dadNs 0 xLl [nonceRawOption n] ip icmp r w) q' := by
  rintro ⟨-, -, -, -, -, -, -, -, -, hopt, -⟩
  have h := hopt rfl
  simp [tentativeEnhanced, dadNonceOptions] at h

/-- Positive: after a probe has been sent, an incoming solicitation carrying
the matching six-octet nonce is treated as loopback and leaves the state pending. -/
theorem enhanced_dad_loopback_after_send_pending :
    Accepts xEnhanced (tentativeEnhanced 1 (some 0x112233445566)) 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x112233445566] (tentativeEnhanced 1 (some 0x112233445566)) := by
  have ht : (tentativeEnhanced 1 (some 0x112233445566)).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x112233445566] = some 0x112233445566 := by
    decide +kernel
  have hdn : (tentativeEnhanced 1 (some 0x112233445566)).dadNonce xLl = some 0x112233445566 := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x112233445566) (some 0x112233445566) 1 = .pending := by
    decide +kernel
  unfold Accepts
  dsimp only
  rw [ht]
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns]

/-- Negative: a matching nonce before any probe was sent cannot justify loopback. -/
theorem enhanced_dad_presend_match_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 0 (some 0x112233445566)) 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x112233445566] (tentativeEnhanced 0 (some 0x112233445566)) := by
  intro h
  have ht : (tentativeEnhanced 0 (some 0x112233445566)).test xLl = some ⟨0, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x112233445566] = some 0x112233445566 := by
    decide +kernel
  have hdn : (tentativeEnhanced 0 (some 0x112233445566)).dadNonce xLl = some 0x112233445566 := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x112233445566) (some 0x112233445566) 0 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨0, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

/-- Negative: a different nonce after sending cannot justify loopback. -/
theorem enhanced_dad_different_nonce_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 1 (some 0x112233445566)) 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x112233445567] (tentativeEnhanced 1 (some 0x112233445566)) := by
  intro h
  have ht : (tentativeEnhanced 1 (some 0x112233445566)).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x112233445567] = some 0x112233445567 := by
    decide +kernel
  have hdn : (tentativeEnhanced 1 (some 0x112233445566)).dadNonce xLl = some 0x112233445566 := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x112233445567) (some 0x112233445566) 1 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

/-- Negative: an absent Nonce option after sending cannot justify loopback. -/
theorem enhanced_dad_absent_nonce_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 1 (some 0x112233445566)) 10 enhancedDadIp []
      (.ns xLl) [] (tentativeEnhanced 1 (some 0x112233445566)) := by
  intro h
  have ht : (tentativeEnhanced 1 (some 0x112233445566)).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hdn : (tentativeEnhanced 1 (some 0x112233445566)).dadNonce xLl = some 0x112233445566 := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src none (some 0x112233445566) 1 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, ↓reduceIte, firstNonceSix, List.find?, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

/-- Negative: an absent (exhausted) local nonce cannot justify loopback even when
the received probe carries a nonzero nonce. -/
theorem enhanced_dad_exhausted_local_nonce_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 1 none) 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x112233445566] (tentativeEnhanced 1 none) := by
  intro h
  have ht : (tentativeEnhanced 1 none).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x112233445566] = some 0x112233445566 := by
    decide +kernel
  have hdn : (tentativeEnhanced 1 none).dadNonce xLl = none := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x112233445566) none 1 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

/-- Negative: another tentative address's nonce cannot justify loopback for `xLl`. -/
theorem enhanced_dad_other_address_nonce_not_pending :
    ¬ Accepts xEnhanced twoTentativeEnhanced 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x665544332211] twoTentativeEnhanced := by
  intro h
  have ht : twoTentativeEnhanced.test xLl = some ⟨1, 0⟩ := by
    simp [twoTentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x665544332211] = some 0x665544332211 := by
    decide +kernel
  have hdn : twoTentativeEnhanced.dadNonce xLl = some 0x112233445566 := by
    simp [twoTentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x665544332211) (some 0x112233445566) 1 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [twoTentativeEnhanced], rfl⟩

/-- Negative: a Neighbor Advertisement for a tentative address still marks it
duplicate even when enhanced DAD is enabled and a matching nonce is present. -/
theorem enhanced_dad_na_still_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 1 (some 0x112233445566)) 10 enhancedDadIp []
      (.na false false false xLl) [nonceOpt 0x112233445566]
      (tentativeEnhanced 1 (some 0x112233445566)) := by
  intro h
  have ht : (tentativeEnhanced 1 (some 0x112233445566)).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [dadOnNa] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

end ClassWitnesses
end Calls

/-! ## A send never uses an out-of-date entry -/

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

/-- A recognized Ethernet ARP request from a configured directed broadcast is ignored. -/
theorem directed_arp_sender_discarded :
    Step stationWithBroadcast Checks.afterTook (.arpIgnored directedArpWire directedArpFrame) Checks.afterTook := by
  have packet : Arp.ofFrame directedArpFrame = some (.ok directedArp) := rfl
  refine ⟨⟨.envelope, false, Or.inl (by decide +kernel)⟩, ⟨.ok directedArp, packet⟩, ?_, rfl⟩
  exact Or.inr (Or.inr ⟨directedArp, packet, Or.inl ⟨rfl, Or.inl rfl⟩⟩)

/-- A recognized Ethernet ARP request with individual addresses cannot take the discard step. -/
theorem ordinary_arp_sender_not_discarded (next : State) :
    ¬ Step stationWithBroadcast Checks.afterTook (.arpIgnored Checks.requestFrame Checks.requestDecoded) next := by
  intro h
  rcases h.2.2.1 with foreign | ⟨llc, framed⟩ | ⟨packet, decoded, group⟩
  · exact foreign (Or.inr (Or.inr (Or.inl rfl)))
  · cases framed
  · rw [Checks.request_packet, Option.some.injEq, Except.ok.injEq] at decoded
    subst decoded
    rcases group with group | filtered
    · rcases group.2 with sender | target
      · change false = true at sender
        cases sender
      · change false = true at target
        cases target
    · revert filtered
      unfold Config.discardsSenderHw
      decide

private def broadcastDatagram : Bytes := [0x45, 0, 0, 20] ++ List.replicate 16 0

private def broadcastRequest : Request :=
  ⟨broadcast, yMac, none, .typed etherTypeIPv4 broadcastDatagram⟩

private def broadcastWire : Bytes :=
  header broadcastRequest ++ broadcastDatagram ++ List.replicate 26 0

private theorem broadcast_encodes :
    Ipv4EncodesUpTo maxClientData broadcast yMac none broadcastDatagram broadcastWire := by
  rw [Link.Eth.ipv4EncodesUpTo_maxClientData_iff]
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
    ¬ Step { Checks.y with ipv4Broadcasts := [xIp] } ⟨[], [], [], 0, []⟩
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
  simp [State.fresh, Checks.afterTook]

/-- Y's state once the clock reached `10^9` with X's entry still in the
table (no flush logged). -/
def stale : State := { Checks.afterTook with owed := [], clock := 10 ^ 9 }

/-- Negative: at `10^9` the entry stamped 0 is out of date,
so no send to X (192.0.2.1, neither broadcast nor multicast) is allowed. -/
theorem stale_send_refused (f : StackBoundary.Frame) (hf : f.nextHop = xIp) (w : Bytes)
    (q' : State) : ¬ Step Checks.y stale (.send f w) q' := by
  rintro ⟨⟨-, dst, -, -, hres, -⟩, -⟩
  have hfresh : stale.fresh Checks.y.timeout = [] := by
    simp [State.fresh, stale, Checks.afterTook, Checks.y]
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

