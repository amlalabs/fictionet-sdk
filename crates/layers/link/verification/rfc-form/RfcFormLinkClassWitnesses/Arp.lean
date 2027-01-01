import RfcFormLinkCalls.Routers
import RfcTags

/-! # ARP cooldown, resolution reserve, and Ethernet station class witnesses -/

open Machines Aeneas.Std

namespace Link
namespace Calls
namespace ClassWitnesses

open Link.Eth Link.Nd Link.Nd.Host Link.HostModel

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
    ?_, rfl, (fun _ _ _ h => by cases h), Or.inr rfl, fun _ _ _ _ _ _ _ => List.not_mem_nil⟩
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
  { q with failed4 := [(xIp, 6000)], nd := { q.nd with owedUp := [.unreachable xIp true] } }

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
        nd := { (arpProbing 3000 [0, 1000, 2000]).nd with owedUp := [.unreachable xIp true] } }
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
      arpDone.nd.owedUp = ordinaryReports ++ [.unreachable yLl.toList true, .unreachable xIp true] := by
  obtain ⟨missed, deadline⟩ := exists_missedAt resolutionReserve beforeReservedFailures.nd 3000
  let ndBase := (beforeReservedFailures.nd.setEntry 3000 yLl none false).act yLl
    [.addressUnreachable] resolutionReserve.resolutionOwedUp
  let ndDone := { beforeReservedFailures.at 3000 with nd :=
    { ndBase with
      since := fun a => if a = yLl then 3000 else ndBase.since a
      failedUntil := fun a =>
        if a = yLl then some (min (2 ^ 64 - 2) (3000 + 1)) else ndBase.failedUntil a
      missedDeadline := missed } }
  let arpDone := { ndDone with
    failed4 := [(xIp, 6000)]
    nd := { ndDone.nd with owedUp := ndDone.nd.owedUp ++ [Up.unreachable xIp true] } }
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
  · change pushOwedUp (some 32) ordinaryReports [Up.unreachable yLl.toList true] ++
      [Up.unreachable xIp true] = _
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
    (∃ q', Step Checks.y arpCooling (.up (.unreachable xIp true)) q' ∧ q'.nd.owedUp = []) ∧
    Step Checks.y arpCooling (.sendRefused xIp 64 .localNetwork) arpCooling := by
  refine ⟨⟨_, ⟨[], rfl, rfl⟩, rfl⟩, ?_, rfl⟩
  apply Or.inr
  apply Or.inl
  exact ⟨rfl, rfl, by decide, by decide, by simp [arpCooling, arpProbing, State.initial],
    Or.inr ⟨6000, by simp [arpCooling], by decide⟩⟩

open Link.Examples in
/-- **A host that asks for an address again while it owes IP the failure of the lookup before is refused**, the hold over
or not. -/
theorem no_arp_request_beside_its_failure (t : Nat) (q' : State) : ¬ Step Checks.y arpCooling (arpProbeEvent t) q' :=
  fun ⟨_, _, _, _, _, _, _, told⟩ => told _ _ _ _ _ rfl _ (List.mem_singleton_self _)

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
    {b : Bytes} {frame : Eth.Frame} {t flushAt : Nat} {learnedAt : Arp.Times} {chk : Arp.OptionalChecks}
    {p : Arp.Packet} {entry : Arp.Entry}
    (receive : Step c q (.station (.arp b frame t chk p)) learned)
    (mapping : ∃ fresh ∈ learned.arp.table, fresh.1.pro = etherTypeIPv4 ∧
      fresh.1.spa = p.spa ∧ fresh.2.merged = t ∧ fresh ∉ q.arp.table)
    (flush : Step c learned (.station (.flush flushAt entry learnedAt)) expired) :
    ¬ Step c expired (.arpResolutionFailed p.spa) result := by
  have cleared : learned.arp.unanswered = q.arp.unanswered.filter (fun attempt => attempt.1 != p.spa) := by
    obtain ⟨arp, _, hstep, _, hlearned, _, _⟩ := receive
    obtain ⟨_, _, _, _, _, _, _, hstep⟩ := hstep
    have after : learned.arp = arp := congrArg State.arp hlearned
    have recorded : learned.arp.unanswered = q.arp.unansweredAfter p.spa t learned.arp.table := by
      rw [after, hstep]
    have changed : q.arp.learns p.spa t learned.arp.table = true := by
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
/-- X's request to Y gives X's pair while the lookup of X is cooling down: the cooldown ends. -/
theorem arp_learning_ends_the_cooldown :
    ∃ q', Step Checks.y arpCooling (.station (.arp Station.Checks.requestFrame Station.Checks.requestDecoded 3000
      Station.Checks.checks arpRequest)) q' ∧ q'.failed4 = [] := by
  obtain ⟨missed, deadline⟩ := exists_missedAt Checks.y arpCooling.nd 3000
  exact ⟨_, ⟨_, missed, ⟨⟨.envelope, false, Or.inl Station.Checks.request_decodes⟩, .inr (.inr (.inl rfl)), rfl,
    Station.Checks.request_packet, Nat.le_refl _, .inl rfl, Station.Checks.request_sender_ordinary, rfl⟩,
    deadline, rfl, (fun _ _ _ h => by cases h), .inr rfl, nofun⟩, by dsimp only; decide +kernel⟩

/-- Refused: a station that learns the sender's pair and still holds the sender's address as failed. -/
theorem arp_cooldown_after_learning_refuted {c : Config} {q learned : State} {b : Bytes} {frame : Eth.Frame} {t : Nat}
    {chk : Arp.OptionalChecks} {p : Arp.Packet} (receive : Step c q (.station (.arp b frame t chk p)) learned)
    (mapping : q.arp.learns p.spa t learned.arp.table = true) : ¬ learned.ArpCoolingDown p.spa := by
  obtain ⟨_, _, _, _, rfl, _, _⟩ := receive
  rintro ⟨_, member, _⟩
  dsimp only at mapping member
  simp [mapping] at member

/-- A packet ends no cooldown but its sender's, and one that teaches nothing ends none. -/
theorem arp_learning_keeps_other_cooldowns {c : Config} {q learned : State} {b : Bytes} {frame : Eth.Frame} {t : Nat}
    {chk : Arp.OptionalChecks} {p : Arp.Packet} (receive : Step c q (.station (.arp b frame t chk p)) learned)
    {row : Bytes × Nat} (other : row.1 ≠ p.spa ∨ q.arp.learns p.spa t learned.arp.table = false) :
    row ∈ learned.failed4 ↔ row ∈ q.failed4 := by
  obtain ⟨_, _, _, _, rfl, _, _⟩ := receive
  dsimp only at other ⊢
  split <;> simp_all

open Link.Examples in
/-- X's request to Y gives X's pair, so `arp_cooldown_after_learning_refuted` is of a step that there is. -/
example : ∃ q', Step Checks.y arpCooling (.station (.arp Station.Checks.requestFrame Station.Checks.requestDecoded 3000
    Station.Checks.checks arpRequest)) q' ∧ ¬ q'.ArpCoolingDown arpRequest.spa := by
  obtain ⟨q', step, empty⟩ := arp_learning_ends_the_cooldown
  refine ⟨q', step, arp_cooldown_after_learning_refuted step (Bool.of_not_eq_false fun no => ?_)⟩
  have still := (arp_learning_keeps_other_cooldowns step (.inr no)).mpr (List.mem_singleton_self _)
  rw [empty] at still
  cases still

open Link.Examples in
/-- X's lookup failed at 3010, its pair was learned and lost again, and three more requests went unanswered. With the
cooldown gone since the pair was learned, the second failure is allowed. -/
theorem arp_second_failure_after_learning :
    ∃ q', Step Checks.y (arpProbing 7100 [4100, 5100, 6100]) (.arpResolutionFailed xIp) q' :=
  ⟨_, rfl, rfl, by decide, by decide, by simp [State.ArpCoolingDown, arpProbing, State.initial],
    ⟨by decide, 6100, rfl, by decide⟩, by simp [arpProbing, State.initial], by decide, rfl⟩

open Link.Examples in
/-- Refused: the same failure while the first cooldown, to 6010, is left in place. Only one request counts then. -/
theorem arp_second_failure_with_the_cooldown_left_refuted (q' : State) :
    ¬ Step Checks.y { arpProbing 7100 [4100, 5100, 6100] with failed4 := [(xIp, 6010)] } (.arpResolutionFailed xIp) q' :=
  fun step => absurd step.2.2.2.2.2.1.1 (by decide)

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
      table := [(⟨etherTypeIPv4, xIp, Link.Examples.xMac.toList⟩, ⟨clock, clock, false⟩)] } }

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
    Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨192, 0, 2, 255, rfl, rfl, List.mem_cons_self⟩), rfl⟩),
    broadcast_encodes⟩, rfl⟩

/-- The limited broadcast still maps to the Ethernet broadcast address with no configuration. -/
theorem limited_broadcast_send_allowed :
    Step Checks.y Checks.afterTook
      (.send ⟨[255, 255, 255, 255], broadcastDatagram, 0⟩ broadcastWire) Checks.afterTook :=
  ⟨⟨rfl, broadcast, yMac, rfl, Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩), broadcast_encodes⟩, rfl⟩

/-- Even a configured address whose low bits are not both set is not a broadcast. -/
theorem ordinary_unicast_not_broadcast :
    ¬ ({ Checks.y with ipv4Broadcasts := [xIp] } : Config).isIpv4Broadcast xIp := by
  rintro (limited | linkLocal | ⟨a, b, d, last, address, bits, _⟩)
  · exact (by decide : xIp ≠ [255, 255, 255, 255]) limited
  · exact (by decide : xIp ≠ [169, 254, 255, 255]) linkLocal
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
  · rcases hb with limited | linkLocal | ⟨_, _, _, _, _, _, listed⟩
    · exact (by decide : xIp ≠ [255, 255, 255, 255]) limited
    · exact (by decide : xIp ≠ [169, 254, 255, 255]) linkLocal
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
  rw [ite_eq_left (show xGroups.Recognizes (groupFrame yMac).dst ∧ (groupFrame yMac).NoVlan ∧
    ¬ OwnMulticast xGroups (groupFrame yMac) from ⟨hr, (fun _ tagged => nomatch tagged), ho⟩)]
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
    ¬ Step Checks.y Checks.afterTook (.flush 59999 e ⟨0, 0, false⟩) q' := by
  rintro ⟨-, -, hle, -⟩
  simp [Checks.y] at hle

end ClassWitnesses
end Station
end Link

