import RfcFormLinkCalls.Routers
import RfcTags
import RfcFormLinkClassWitnesses.Arp
import RfcFormLinkClassWitnesses.LookupEnds
import RfcFormLinkClassWitnesses.ReportOrder
import RfcFormLinkClassWitnesses.RoutersAndDad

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
  ⟨_, false, rfl, rfl, rfl, (fun _ _ _ h => by cases h), Or.inl rfl, nofun⟩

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
    (ndAfterExhaustion missed).nd.failedUntil yLl = some 3001 ∧
    (ndAfterExhaustion missed).nd.owedUp = [.unreachable yLl.toList true] ∧
    (ndAfterExhaustion missed).nd.assigned xLl = true ∧
    (ndAfterExhaustion missed).nd.assignedUnicast xLl = true ∧
    (ndAfterExhaustion missed).nd.test xLl = none := by
  simp [ndAfterExhaustion, ndBeforeExhaustion, withEntry, NdState.afterNud, NdState.passedNud, NdState.passesRouter,
    NdState.applyNud, nudStep, maxMulticastSolicit, Config.resolutionOwedUp,
    Checks.x, State.initial, NdState.setEntry, NdState.act, pushOwedUp, NdState.assigned, NdState.assignedUnicast,
    NdState.test, Checks.xOwn]

/-- An exhausted IPv6 resolution queues a notice and refuses sends during
its cooldown while the local source remains assigned. -/
theorem nd_exhaustion_starts_cooldown :
    ∃ q', Step Checks.x ndBeforeExhaustion (.nud 3000 yLl (.retransTimeout 3)) q' ∧
      q'.nd.owedUp = [.unreachable yLl.toList true] ∧ q'.nd.assigned xLl = true ∧
      Step Checks.x q' (.sendRefused yLl.toList 64 .localNetwork) q' := by
  obtain ⟨missed, clock⟩ := exists_missedAt Checks.x ndBeforeExhaustion.nd 3000
  obtain ⟨cache, deadline, reports, source, -, -⟩ := nd_exhaustion_facts missed
  refine ⟨ndAfterExhaustion missed, ?_, reports, source, ?_⟩
  · refine ⟨Nat.zero_le _, Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩), ?_, missed, clock,
      fun h => by simp [NdState.passesRouter, ndBeforeExhaustion, withEntry, State.initial] at h, rfl⟩
    all_goals simp [ndBeforeExhaustion, withEntry, State.initial, TimerAfter, Checks.x]
  · refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, yLl, rfl, by decide +kernel, ?_⟩)), rfl⟩
    refine Or.inr (Or.inr ⟨by simp [cache], Or.inr ⟨cache, 3001, deadline, ?_⟩⟩)
    change 3000 < 3001
    decide

private theorem nd_refusal_requires_cooldown (c : Config) (q : State) (source : q.nd.assignedUnicast xLl = true)
    (enabled : q.nd.ipv6Disabled = false)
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
    · exact notCooling failed.2

/-- The deadline stops justifying refusal at expiry, and no new request is
admitted while the deadline is live. -/
theorem nd_cooldown_expires (missed : Bool) :
    (∀ q', ¬ Step Checks.x (ndAfterExhaustion missed) (.resolve 3000 yLl) q') ∧
    ¬ SendRefusable Checks.x ((ndAfterExhaustion missed).at 3001)
      yLl.toList 64 .localNetwork := by
  obtain ⟨-, deadline, -, -, assigned, -⟩ := nd_exhaustion_facts missed
  refine ⟨?_, nd_refusal_requires_cooldown Checks.x _ assigned rfl ?_⟩
  · intro q' step
    exact step.2.2.2.2.1 ⟨3001, deadline, by decide⟩
  · rintro ⟨expiry, date, later⟩
    change (ndAfterExhaustion missed).nd.failedUntil yLl = some expiry at date
    rw [deadline] at date
    obtain rfl := Option.some.inj date
    exact (Nat.lt_irrefl 3001) later

/-- **The next lookup starts a millisecond after the failed one**, once IP has the report of the failure. -/
theorem failed_lookup_starts_again (missed : Bool) :
    let q := ndAfterExhaustion missed
    ∃ q', Step Checks.x { q with nd := { q.nd with owedUp := [] } } (.resolve 3001 yLl) q' := by
  intro q
  obtain ⟨absent, deadline, -⟩ := nd_exhaustion_facts missed
  obtain ⟨m, clock⟩ := exists_missedAt Checks.x { q.nd with owedUp := [] } 3001
  refine ⟨_, by change 3000 ≤ 3001; decide, rfl, rfl, absent, ?_, fun _ => List.not_mem_nil, by decide +kernel,
    by decide +kernel, by decide +kernel, m, clock, rfl⟩
  rintro ⟨expiry, date, later⟩
  obtain rfl := Option.some.inj (deadline.symm.trans date)
  exact Nat.lt_irrefl 3001 later

/-- A listed router took the place of the resolution of `yLl`, and these reports are owed to IP. -/
private def placeTaken (owed : List Up) : State :=
  let q := withEntry .incomplete
  { q with nd := { q.nd with cache := fun _ => none, owedUp := owed } }

/-- **A host that resolves an address again while it owes IP the failure of the resolution before is refused**; once IP
has it, the new one starts. -/
theorem no_resolution_beside_its_failure :
    (∀ t q', ¬ Step Checks.x (placeTaken [.unreachable yLl.toList true]) (.resolve t yLl) q') ∧
    ∃ q', Step Checks.x (placeTaken []) (.resolve 1000 yLl) q' := by
  refine ⟨fun t q' step => step.2.2.2.2.2.1 _ (List.mem_singleton_self _), ?_⟩
  obtain ⟨m, clock⟩ := exists_missedAt Checks.x (placeTaken []).nd 1000
  exact ⟨_, Nat.zero_le _, rfl, rfl, rfl, (fun ⟨_, no, _⟩ => nomatch no), fun _ => List.not_mem_nil, by decide +kernel,
    by decide +kernel, by decide +kernel, m, clock, rfl⟩

/-- A full queue preserves the pending entry and starts no failure cooldown. -/
theorem nd_exhaustion_waits_for_a_notice_slot :
    let n := { ndBeforeExhaustion.nd with
      owedUp := List.replicate 16 (.report (.assigned xLl.toList)) }
    n.applyNud (some 16) 3000 yLl (.retransTimeout 3) = n := by
  dsimp only
  simp [ndBeforeExhaustion, withEntry, NdState.applyNud, nudStep, maxMulticastSolicit, State.initial]

/-- An upper confirmation leaves the failure of a lookup in place, and a send is still refused: "upper-layer advice has
no effect on entries in the INCOMPLETE state (e.g., for which no link-layer address is cached)" (RFC 4861 section
7.3.3). -/
theorem nd_confirmation_keeps_cooldown (missed : Bool) :
    ∃ q', Step Checks.x (ndAfterExhaustion missed) (.confirm 3000 ⟨yLl.toList⟩) q' ∧
      q'.nd.failedUntil yLl = some 3001 ∧
      SendRefusable Checks.x q' yLl.toList 64 .localNetwork := by
  let q := ndAfterExhaustion missed
  obtain ⟨cache, deadline, -⟩ := nd_exhaustion_facts missed
  obtain ⟨m, hm⟩ := exists_missedAt Checks.x q.nd 3000
  let q' := { q.at 3000 with nd :=
    { (q.nd.setObservedEntry 3000 yLl none false).act yLl [] with missedDeadline := m } }
  have kept : q'.nd.failedUntil yLl = some 3001 := by
    simpa [q', NdState.setObservedEntry, NdState.setEntry, NdState.act] using deadline
  have absent : q'.nd.cache yLl = none := by
    simp [q', NdState.setObservedEntry, NdState.setEntry, NdState.act]
  refine ⟨q', ⟨by change 3000 ≤ 3000; decide, m, hm, Or.inl ⟨yLl, rfl, ?_⟩⟩, kept, ?_⟩
  · simp [q', q, cache, Confirm.event, nudStep]
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, yLl, rfl, by decide +kernel, ?_⟩))
    refine Or.inr (Or.inr ⟨by simp [absent], Or.inr ⟨absent, 3001, kept, ?_⟩⟩)
    change 3000 < 3001
    decide

/-- A solicitation that carries the neighbor's link-layer address leaves an entry (RFC 4861 section 7.2.3), which ends
the failure of the lookup before its deadline: a send is not refused any more. -/
theorem nd_solicitation_ends_cooldown (missed : Bool) :
    ∃ n', Accepts Checks.x (ndAfterExhaustion missed).nd 3000 nsIp nsWire (.ns xLl) Checks.nsOptions n' ∧
      n'.failedUntil yLl = none ∧
      ¬ SendRefusable Checks.x { (ndAfterExhaustion missed).at 3000 with nd := n' } yLl.toList 64 .localNetwork := by
  let n := (ndAfterExhaustion missed).nd
  obtain ⟨cache, -, -, assigned, assignedU, untested⟩ := nd_exhaustion_facts missed
  have learned : nsLearn yLl (slla Checks.nsOptions) (n.cache yLl) = some ⟨.stale, some yMac, false⟩ := by
    rw [show n.cache yLl = none from cache]; decide +kernel
  let n' : NdState := { n.setObservedEntry 3000 yLl (nsLearn yLl (slla Checks.nsOptions) (n.cache yLl)) false with
    owedNa := n.owedNa ++ [⟨3000, nsIp, nsWire, xLl, none⟩] }
  have cleared : n'.failedUntil yLl = none := by simp [n', NdState.setObservedEntry, learned]
  refine ⟨n', ?_, cleared, nd_refusal_requires_cooldown Checks.x _ assignedU rfl ?_⟩
  · simp only [Accepts, NdState.WithObservation, NdState.observe, untested, assigned, Checks.x,
      Bool.false_eq_true, false_implies, true_and, ↓reduceIte]
    rfl
  · rintro ⟨expiry, date, -⟩
    cases cleared.symm.trans date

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
    by simp [soliciting, State.initial, Checks.x, NdState.Moved, NdState.AwaitsTest, NdState.tentative, NdState.test]⟩))⟩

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
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, ⟨-, -, hmv⟩ | ⟨hlt, -⟩⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩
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
  · simp only [solicitingDeferred, soliciting, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    obtain ⟨rfl, -⟩ := h
    simp [solicitingDeferred, soliciting, State.initial, Checks.x, NdState.unsendableBase, maxMulticastSolicit] at hlt
  · simp [solicitingDeferred, soliciting, State.initial] at h
  · simp [solicitingDeferred, soliciting, State.initial] at h

/-- Negative: the deferral moves the deadline one time only: not sent at
2001, the retransmission is overdue at 2002. -/
theorem deferral_moves_one_time : (solicitingDeferred true).Overdue Checks.x 2002 :=
  ⟨rfl, Or.inr (Or.inr (Or.inl ⟨yLl, .multicastNs, by simp [solicitingDeferred, soliciting],
    by simp [solicitingDeferred, soliciting, State.initial, Checks.x, NdState.Moved, NdState.AwaitsTest, NdState.tentative, NdState.test]⟩))⟩

/-- The retransmission due at 2000, deferred at 2000 and again at 2001. -/
def solicitingDeferredTwice : NdState :=
  { soliciting (fun _ => none) [] (fun _ => []) (fun _ => 0) with
    deferrals := fun x => if x = 2000 ∨ x = 2001 then some true else none }

/-- Positive: the layer below deferred at 2000 and again at 2001; the
retransmission due at 2000 may still go at 2002 (backpressure for two times
in a row). -/
theorem deferral_twice_moves_retransmission :
    ¬ solicitingDeferredTwice.Overdue Checks.x 2002 := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, ⟨-, -, hmv⟩ | ⟨hlt, -⟩⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩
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
  · simp only [solicitingDeferredTwice, soliciting, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    obtain ⟨rfl, -⟩ := h
    simp [solicitingDeferredTwice, soliciting, State.initial, Checks.x, NdState.unsendableBase, maxMulticastSolicit] at hlt
  · simp [solicitingDeferredTwice, soliciting, State.initial] at h
  · simp [solicitingDeferredTwice, soliciting, State.initial] at h

/-- Positive: after the deferrals at 2000 and 2001, the retransmission is
not overdue at 2001 either: a timed event at 2001 after the second deferral
(an arrival, say) does not mark it missed. A state that kept only the last
deferral read it as overdue there. -/
theorem deferral_twice_keeps_first_move :
    ¬ solicitingDeferredTwice.Overdue Checks.x 2001 := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, ⟨-, -, hmv⟩ | ⟨hlt, -⟩⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩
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
  · simp only [solicitingDeferredTwice, soliciting, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    obtain ⟨rfl, -⟩ := h
    simp [solicitingDeferredTwice, soliciting, State.initial, Checks.x, NdState.unsendableBase, maxMulticastSolicit] at hlt
  · simp [solicitingDeferredTwice, soliciting, State.initial] at h
  · simp [solicitingDeferredTwice, soliciting, State.initial] at h

/-- Negative: the two deferrals move it two times only: overdue at 2003. -/
theorem deferral_twice_moves_two_times : solicitingDeferredTwice.Overdue Checks.x 2003 :=
  ⟨rfl, Or.inr (Or.inr (Or.inl ⟨yLl, .multicastNs, by simp [solicitingDeferredTwice, soliciting],
    by simp [solicitingDeferredTwice, soliciting, State.initial, Checks.x, NdState.Moved, NdState.AwaitsTest, NdState.tentative, NdState.test]⟩))⟩

/-- Negative: with no address assigned at the deferral the solicitation
could not have gone then (`nsUnsendable` makes no frame), so the deferral
does not move it: overdue at 2001. -/
theorem deferral_without_source_moves_nothing :
    (solicitingDeferred false).Overdue Checks.x 2001 :=
  ⟨rfl, Or.inr (Or.inr (Or.inl ⟨yLl, .multicastNs, by simp [solicitingDeferred, soliciting],
    by simp [solicitingDeferred, soliciting, State.initial, Checks.x, NdState.Moved, NdState.AwaitsTest, NdState.tentative, NdState.test]⟩))⟩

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


end ClassWitnesses
end Calls
end Link
