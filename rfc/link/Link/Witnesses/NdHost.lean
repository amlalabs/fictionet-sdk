import Link.Facts.Liveness
import Link.Witnesses.Fixtures

section

namespace Link
namespace Nd
namespace Host
example : MulticastRaSpacing [0, 3000, 7000] := by unfold MulticastRaSpacing; decide
example : ¬ MulticastRaSpacing [0, 1000] := by unfold MulticastRaSpacing; decide
example : SolicitedRaDelay 100 400 500 := by unfold SolicitedRaDelay; decide
example : ¬ SolicitedRaDelay 100 600 700 := by unfold SolicitedRaDelay; decide

/-- Advertised timers as the host takes them, on the values of the native
test `advertised_neighbour_timers_are_kept_within_bounds`: Reachable Time
and Retrans Timer of 1 ms set both to 100 ms (with a new ReachableTime
drawn); a Reachable Time of `u32::MAX` sets BaseReachableTime to
3,600,000 ms; zero keeps both. -/
example :
    raVariables ⟨1500, 64, reachableTimeDefault, 15000, retransTimerDefault⟩ 64 1 1 [] 1500 120
        = ⟨1500, 64, 100, 120, 100⟩
    ∧ (raVariables ⟨1500, 64, 100, 120, 100⟩ 64 4294967295 2000 [] 1500 2000000).baseReachableTime
        = 3600000
    ∧ raVariables ⟨1500, 64, 100, 120, 100⟩ 64 0 0 [] 1500 0 = ⟨1500, 64, 100, 120, 100⟩ := by
  decide

end Host
end Nd
namespace Arp
end Arp
namespace Nd.Host.Checks
/-- The Router Solicitation rule is satisfiable: three solicitations at 500,
4500 and 8500 milliseconds after enabling at 0 meet it. -/
example : RsTimes 0 [500, 4500, 8500] [] := by
  refine ⟨by decide, ?_, by decide, by simp⟩
  intro t ht
  simp at ht
  subst ht
  decide

/-- A host first asked for a frame five seconds after enabling solicits then. -/
example : RsTimes 0 [5000, 9000, 13000] [] := by
  refine ⟨by decide, ?_, by decide, by simp⟩
  intro t ht
  simp at ht
  subst ht
  decide

/-- The first solicitation is owed from the end of the longest delay, and not before. -/
example : RsOwed 0 [] [] 1000 ∧ ¬ RsOwed 0 [] [] 999 := by
  simp [RsOwed, maxRtrSolicitationDelay]

/-- No solicitation follows an answering advertisement. -/
example : ¬ RsTimes 0 [500, 4500] [600] := by
  intro ⟨_, _, _, h⟩
  exact h 500 (by simp) 600 (by simp) 4500 (by simp) (by decide) (by decide)

/-- The Duplicate Address Detection timing is satisfiable. -/
example : DadTimes 1 1000 0 300 true [300] := by
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · intro t ht; simp at ht; omega
  · intro i h; simp at h

/-- A duplicate is never assigned. -/
example : ¬ Assigns [.pending, .duplicate] true := fun h => h.2 (by decide) rfl

/-- ReachableTime of the default base is satisfiable at both ends of its
range. -/
example : ReachableTimeOk reachableTimeDefault 15000 ∧ ReachableTimeOk reachableTimeDefault 45000 := by
  simp only [ReachableTimeOk, reachableTimeDefault]; omega

/-- Flushing is satisfiable: the timeout mechanism of a minute. -/
example : Arp.FlushOk [.timeout 60000] := ⟨by simp, by simp⟩

end Nd.Host.Checks
end Link

end

section

namespace Link.Model
end Link.Model
namespace Link.HostModel
open Nd Nd.Host
/-- Satisfiable: one run of station X meets every rule of `LinkHostRules` and
`LinkNdHost` that applies to it, at once, and does the work they ask for. X
answers Y's ARP request and broadcasts its own; tests `xLl` with one
solicitation and assigns it once unique; is in its groups; solicits routers
three times and concludes there are none; answers Y's valid Neighbor
Solicitation with the advertisement section 7.2.4 gives, which is a message
X may send; records Y's address; resolves Z with two solicitations and the
advertisement that answers them. -/
theorem host_run :
    -- RFC 826 and RFC 1122 section 2.3.2
    Arp.Receives station [] yAsks tableAfter (some xAnswers)
    ∧ Arp.EthReplyEncodes station ⟨true, true, true⟩ [] tableAfter yAsks xAnswers replyFrame
        (Model.frame replyFrame)
    ∧ Arp.EthRequestEncodes station tableAfter Eth.etherTypeIPv4 zIp xAsksZ requestFrame
        (Model.frame requestFrame)
    ∧ Arp.FlushOk [.timeout 60000] ∧ Arp.RequestSpacing [0, 1000]
    ∧ Arp.saveLatest 1 [(1 : Nat)] 2 = [2]
    -- RFC 4862 section 5.4
    ∧ NeedsDad 1 false = true ∧ DadTimes 1 retransTimerDefault 0 0 true [300]
    ∧ dadDone 1 retransTimerDefault 300 1300 ⟨1, 0⟩ = .unique
    ∧ Assigns [.pending, .unique] true
    -- RFC 4861 section 7.2.1
    ∧ Memberships [xLl] joined
    -- RFC 4861 section 6.3.7
    ∧ RsTimes 0 [500, 4500, 8500] [] ∧ NoRoutersAt [500, 4500, 8500] [] 9500
    -- RFC 4861 sections 7.2.3 and 7.2.4
    ∧ Valid receiverX nsIp nsWire ⟨.ns xLl, [interpret yLinkOpt]⟩
    ∧ Answers false xMac (fun _ => false) (fun _ => false) [(2000, yLl, solicitedNode xLl, xLl)]
        [(2000, naReply false xMac yLl (solicitedNode xLl) xLl false false false)]
    ∧ naReply false xMac yLl (solicitedNode xLl) xLl false false false
        = ⟨naIp.dst, false, true, true, xLl, some xMac⟩
    ∧ Encodes senderX (.answers nsIp nsWire) naBody [xLinkOpt] naIp naWire
    ∧ nsLearn yLl (some yMac) none = some ⟨.stale, some yMac, false⟩
    -- RFC 4861 sections 7.2.2 and 7.2.5
    ∧ nudStep none (.send false) = (some ⟨.incomplete, none, false⟩, [.multicastNs])
    ∧ NsSpacing retransTimerDefault [3000, 4000]
    ∧ naUpdate false true true (some zMac) (some ⟨.incomplete, none, false⟩)
        = (some ⟨.reachable, some zMac, false⟩, [.sendQueued])
    ∧ QueueCapacity 1
    -- RFC 4861 sections 6.3.2, 6.3.4 and 7.2.6
    ∧ ReachableTimeOk reachableTimeDefault 15000 ∧ RouterRetention 2
    ∧ UnsolicitedNaTimes retransTimerDefault []
    -- RFC 4861 sections 6.3.4 and 4.6.2, RFC 4862 section 5.5.3
    ∧ Encodes (Examples.advertiser 600) .none raBody [rLinkOpt, pio] raIp raWire
    ∧ ReceivesWithOnLink receiverX raIp raWire
        (.accept raBody [.sourceLinkAddr yMac.toList, .prefixInfo prefixInfo]) prefixAddr 64 none
        (some (.seconds 86400))
    ∧ raLearn (some yMac) none = some ⟨.stale, some yMac, true⟩
    ∧ routerUpdate 0 1800 none = some 1800000
    ∧ slaac 0 64 false prefixInfo none = .form prefixAddr 64 (some 86400000) (some 14400000)
    ∧ addressState 20000000 (some 86400000) (some 14400000) = .deprecated := by
  refine ⟨⟨_, arp_answers⟩, arp_reply_sent, arp_request_sent, ⟨by simp, by simp⟩, by simp [Arp.RequestSpacing],
    by decide, by decide, ?_, by decide, ?_, ?_, ?_, ?_, ns_valid, ?_, by decide, na_encodes, by decide,
    by decide, by simp [NsSpacing, retransTimerDefault], by decide, by simp [QueueCapacity],
    by simp [ReachableTimeOk, reachableTimeDefault], by simp [RouterRetention],
    by simp [UnsolicitedNaTimes, maxNeighborAdvertisement], ra_encodes, ra_received, by decide,
    by decide, by decide +kernel, by decide⟩
  · refine ⟨rfl, by decide, by decide, ?_, ?_⟩
    · intro t ht; simp at ht; subst ht; decide
    · intro i h; simp at h
  · exact ⟨fun _ => by decide, fun h => absurd h (by decide)⟩
  · refine ⟨by decide, fun a m => ?_⟩
    simp at m; subst m; simp [joined]
  · refine ⟨by decide, ?_, by decide, by simp⟩
    intro t ht; simp at ht; subst ht; decide
  · exact ⟨by decide, by simp, ⟨8500, rfl, rfl⟩⟩
  · refine ⟨id, Function.injective_id, fun i => ?_⟩
    fin_cases i
    exact ⟨le_refl _, fun h => by simp at h, false, rfl⟩

/-- The same run, for the remaining rules of `LinkHostRules` and `LinkNdHost`:
X picks its own address as the source of its solicitations; selects and
rotates its one default router; leaves no group; keeps its variables when the
advertisement leaves them unspecified; receives the advertisement without
touching routes; follows a Redirect to Z; drops a router's destinations when
it goes; loops its own DAD solicitation back without a duplicate; refreshes
its autoconfigured address from a second advertisement; and resolves only
unicast next hops. -/
theorem host_run_rest :
    solicitationSource (· == xLl) xLl xLl
    ∧ SelectsRouter [Examples.routerLl]
        (fun a => if a = Examples.routerLl then some ⟨.stale, some yMac, true⟩ else none) Examples.routerLl
    ∧ RoundRobin [Examples.routerLl] [Examples.routerLl, Examples.routerLl]
    ∧ Leaves [xLl] joined joined
    ∧ raVariables ⟨1500, 64, reachableTimeDefault, 15000, retransTimerDefault⟩ 64 0 0 [] 1500 15000
        = ⟨1500, 64, reachableTimeDefault, 15000, retransTimerDefault⟩
    ∧ ReceivesWithRoutes receiverX raIp raWire
        (.accept raBody [.sourceLinkAddr yMac.toList, .prefixInfo prefixInfo]) () ()
    ∧ DestinationCache.redirect (fun _ => none) prefixAddr zLl prefixAddr = some zLl
    ∧ redirectLearn zLl prefixAddr (some zMac) none = some ⟨.stale, some zMac, true⟩
    ∧ DestinationCache.dropRouter (fun _ => some Examples.routerLl) Examples.routerLl prefixAddr = none
    ∧ dadOnNs true unspecified ⟨1, 0⟩ = (⟨1, 1⟩, .pending)
    ∧ TentativeAccepts false = true ∧ autoconfigureDefault = true
    ∧ slaac 1000 64 false prefixInfo (some ⟨prefixAddr, 64, some 86400000, some 14400000⟩)
        = .update (some 86401000) (some 14401000)
    ∧ resolvableHop zLl zLl = true ∧ resolvableHop zLl allNodes = false := by
  refine ⟨⟨by simp, fun _ => rfl⟩, ⟨by simp, fun _ => ⟨⟨.stale, some yMac, true⟩, by simp, by decide⟩⟩,
    ⟨by simp, fun i => ?_⟩, fun g a b => absurd a (by simp [b]), by decide, ⟨ra_received.1, ?_⟩,
    by simp [DestinationCache.redirect], by decide, by simp [DestinationCache.dropRouter], by decide, rfl, rfl,
    by decide +kernel, by decide, by decide⟩
  · rcases i with _ | _ | i <;> simp
  · intro h; cases h

/-- Selection in turn over a Default Router List of two routers, the
router of the examples and Z, as the native test
`a_router_whose_resolution_failed_passes_the_default_to_the_next` runs it:
the first listed is selected; once it is passed over, the second; once the
second is passed over, the first again, wrapping. An empty place is
skipped. -/
theorem routers_selected_in_turn :
    nextInTurn [some Examples.routerLl, some zLl] 0 = some Examples.routerLl
    ∧ passOver [some Examples.routerLl, some zLl] 0 Examples.routerLl = 1
    ∧ nextInTurn [some Examples.routerLl, some zLl] 1 = some zLl
    ∧ passOver [some Examples.routerLl, some zLl] 1 zLl = 0
    ∧ nextInTurn [some Examples.routerLl, some zLl] 0 = some Examples.routerLl
    ∧ nextInTurn [none, some zLl] 0 = some zLl := by
  decide +kernel

/-- RFC 4861 section 7.2.2: a node with a packet for an unknown neighbor must
start address resolution. -/
theorem must_resolve : ¬ NudAllows none (.send false) (none, []) := by
  rintro (h | ⟨h, -⟩) <;> simp [nudStep] at h

/-- RFC 4862 section 5.4.2: a node that sends no solicitation does not test
an address. -/
theorem must_solicit : ¬ DadTimes 1 retransTimerDefault 0 0 true [] := fun h => by
  cases h.1

/-- RFC 4861 section 7.2.1: an interface in no group. -/
theorem must_join : ¬ Memberships [xLl] (fun _ => false) := fun h => by
  cases h.1

/-- RFC 1122 section 2.3.2.1: no flushing mechanism. -/
theorem must_flush : ¬ Arp.FlushOk [] := fun h => h.1 rfl

/-- RFC 4861 section 7.2.2: a queue that keeps no packet. -/
theorem must_queue : ¬ QueueCapacity 0 := by simp [QueueCapacity]

end Link.HostModel

end

section

namespace Link.Nd.Host.Machine
/-- The premise of `dad_ends` holds: the default schedule of one solicitation. -/
example : DadTimes 1 retransTimerDefault 0 0 false [0] ∧ [0].head? = some 0 :=
  ⟨by simpa using dad_schedule 1 retransTimerDefault 0, rfl⟩

end Link.Nd.Host.Machine
namespace Link.Arp
end Link.Arp

end
