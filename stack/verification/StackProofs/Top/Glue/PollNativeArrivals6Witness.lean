import IpLayer.Top.InitialState
import IpLayer.Top.WrongHeader6
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Top.Glue.PollNativeAccounted6
import StackProofs.Top.Glue.PollNativeKeptFragment6
import StackProofs.Top.Glue.PollNativeCompletedSilence6

/-! # What is said of an IPv6 arrival can hold and can fail

A host with one address and nothing owed. Silence is right about a packet for another host and wrong about
a UDP datagram for this one. A fragment with data is kept; one without may not be. One of a
new datagram may be dropped when the table is full, not when a slot is free. A reassembly whose last
fragment is passed by another may be dropped; one that only waits for more may not. An Echo Request the
host can answer may not go without an answer, to an address of its own or to a group. A host with no address
does not answer one to a group, and the reply to one comes from an address of the host. A packet with too
much padding is dropped, also one to a group whose unknown option comes first, for which the host owes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerAcceptance.Runs
open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- 2001:db8::1, the host. -/
private def here : U128 := 0x20010db8000000000000000000000001#u128
/-- 2001:db8::2, on its link. -/
private def there : U128 := 0x20010db8000000000000000000000002#u128

private def host : HostConfig := hostOf (initStackIpConfig 1500#usize false) [] [⟨here, 64#u8⟩] [] []

private def idle : Whole.State := initialWholeState 4 4 (arenaData4 := some 1480)

/-- A packet with the next header `next` and the payload `data`, from `there` to `destination`. -/
private def packet (next : UInt8) (destination : U128) (data : List UInt8) : List UInt8 :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat data.length, next, 64] ++ natBytes 16 there.val ++ natBytes 16 destination.val ++ data

/-- An empty UDP datagram. -/
private def datagram (destination : U128) : List UInt8 := packet 17 destination [0, 7, 0, 9, 0, 8, 0, 0]
/-- The first fragment of a UDP datagram, with the data `data`. -/
private def fragment (data : List UInt8) : List UInt8 := packet 44 here ([17, 0, 0, 1, 0, 0, 0, 9] ++ data)
/-- An Echo Request without data. -/
private def ask : List UInt8 := packet 58 here [128, 0, 0x24, 0x48, 0, 0, 0, 0]

/-- Silence about a packet for another host has its reason. -/
theorem silent6_foreign (now : Nat) : Silent6 host idle now (datagram there) :=
  .inl (.inr (.inr (.inl (.inl (by unfold Addressed6; decide +kernel)))))

/-- A packet whose headers are all right has no error that ends its processing. -/
private theorem no_stop {p : List UInt8} {tail : Ipv6Tail} (right : (ipv6Walk (protocolConfig6 host) p).result = .ok tail)
    (options : (ipv6Walk (protocolConfig6 host) p).soft = []) (early_ : v6EarlyHbhError (protocolConfig6 host) p = none)
    (e : Ipv6Error) : ¬ Stops6 host p e := by
  intro stops
  rcases (wrong6_met stops.1 stops.2.2.1 stops.2.2.2.1).2.2 with early | ⟨-, soft | ⟨es, stop, -⟩⟩
  · rw [early_] at early; cases early
  · rw [options] at soft; cases soft
  · rw [right] at stop; cases stop

/-- Silence about a datagram for this host has none. -/
theorem silent6_datagram_refused (now : Nat) : ¬ Silent6 host idle now (datagram here) := by
  have walk : walked host (datagram here) = .upper 17 40 := by decide +kernel
  rintro (dropped | ⟨e, stops, _⟩ | ⟨position, field, other, _⟩)
  · exact not_dropped6 (by unfold WellFormed6; decide +kernel) (by unfold Addressed6; decide +kernel) (.inl ⟨_, _, walk⟩) (by decide +kernel) (by decide +kernel) dropped
  · exact no_stop (tail := .upper 17 40) (by decide +kernel) (by decide +kernel) (by decide +kernel) e stops
  · rw [walk] at other; cases other

/-- A fragment with data is one the host keeps. -/
theorem kept6_fragment : Kept6 host idle (fragment [1, 2, 3, 4, 5, 6, 7, 8]) 40 :=
  ⟨by unfold DroppedFirst6; decide +kernel, .inr (by decide +kernel)⟩

/-- To keep a fragment without data is refused. -/
theorem told6_empty_fragment_refused (now most : Nat) (hop : Prop) :
    ¬ Told6 host idle now hop most (.frag6 now (fragment []) false 40 6) :=
  fun told => told.2 (.inl (by decide +kernel))

/-- A fragment that a reassembly makes is not one to drop whatever it is, so silence about it is refused. -/
theorem completed_fragment_not_dropped : ¬ Dropped6 host idle.loopback (fragment [0, 7, 0, 9, 0, 16, 0, 0]) := by
  have walk : walked host (fragment [0, 7, 0, 9, 0, 16, 0, 0]) = .fragment 40 6 := by decide +kernel
  exact not_dropped6 (by unfold WellFormed6; decide +kernel) (by unfold Addressed6; decide +kernel)
    (.inr ⟨_, _, walk⟩) (by decide +kernel) (by decide +kernel)

/-- No error ends the processing of it either, so no message about it is one the rules know. -/
theorem completed_fragment_not_stopped (e : Ipv6Error) : ¬ Stops6 host (fragment [0, 7, 0, 9, 0, 16, 0, 0]) e := by
  intro stops
  rcases (wrong6_met stops.1 stops.2.2.1 stops.2.2.2.1).2.2 with early | ⟨-, soft | ⟨es, stop, -⟩⟩
  · rw [show v6EarlyHbhError (protocolConfig6 host) (fragment [0, 7, 0, 9, 0, 16, 0, 0]) = none by decide +kernel] at early
    cases early
  · rw [show (ipv6Walk (protocolConfig6 host) (fragment [0, 7, 0, 9, 0, 16, 0, 0])).soft = [] by decide +kernel] at soft
    cases soft
  · have right : (match (ipv6Walk (protocolConfig6 host) (fragment [0, 7, 0, 9, 0, 16, 0, 0])).result with
        | .ok _ => true | .error _ => false) = true := by decide +kernel
    rw [stop] at right; cases right

private def piece (start : Nat) (more : Bool) : Fragment :=
  { start, bytes := [0, 0, 0, 0, 0, 0, 0, 0], more, ecn := 0, nextHeader := 17, headers := [] }

private def held (fragments : List Fragment) : Reassembly :=
  { first := 0, deadline := 60000, fragments, last := none, zero := none, abandoned := false }

/-- A reassembly with a fragment past its last one may be dropped. -/
theorem reasmDrop6_past_last : ReasmDrop6 host idle (held [piece 0 false, piece 8 true]) :=
  .inr (.inl ⟨piece 0 false, by simp [held], rfl, piece 8 true, by simp [held], by decide⟩)

/-- One that waits for more may not. -/
theorem reasmDrop6_waiting_refused : ¬ ReasmDrop6 host idle (held [piece 0 true]) := by
  rintro (ecn | ⟨f, member, last, _⟩ | ⟨_, _, ⟨last, _⟩, _⟩)
  · exact ecn ⟨0, by unfold ReassemblyEcn EcnReassembly; decide +kernel⟩
  · rw [List.mem_singleton.mp member] at last; cases last
  · cases last

/-- One slot, held by a datagram of another identification. -/
private def full : Whole.State :=
  { idle with slots := 1, reasm := [(.v6 (natBytes 16 there.val) (natBytes 16 here.val) 8, held [piece 0 true])] }

/-- A fragment of a new datagram may be dropped when the table is full. -/
theorem told6_full_table (most : Nat) (hop : Prop) :
    Told6 host full 5 hop most (.dropFull6 5 (fragment [1, 2, 3, 4, 5, 6, 7, 8]) false) := by
  refine .inr (.inr ⟨40, 6, by decide +kernel, by unfold Queueable Aligned; decide +kernel, .inr (.inr (.inr ⟨?_, ?_, ?_⟩))⟩)
  · intro e member
    rw [List.mem_singleton.mp member]
    decide +kernel
  · decide +kernel
  · intro e member
    rw [List.mem_singleton.mp member]
    decide +kernel

/-- With a free slot it may not. -/
theorem told6_free_slot_refused (now most : Nat) (hop : Prop) :
    ¬ Told6 host idle now hop most (.dropFull6 now (fragment [1, 2, 3, 4, 5, 6, 7, 8]) false) := by
  have walk : walked host (fragment [1, 2, 3, 4, 5, 6, 7, 8]) = .fragment 40 6 := by decide +kernel
  rintro (dropped | ⟨e, stops, _⟩ | ⟨position, field, other, _, drop⟩)
  · exact not_dropped6 (by unfold WellFormed6; decide +kernel) (by unfold Addressed6; decide +kernel) (.inr ⟨_, _, walk⟩) (by decide +kernel) (by decide +kernel) dropped
  · exact no_stop (tail := .fragmentData 48) (by decide +kernel) (by decide +kernel) (by decide +kernel) e stops
  · rw [walk] at other; cases other
    exact kept6_fragment.no_reason now drop

/-- ff02::1, all nodes on the link. -/
private def allNodes : U128 := 0xff020000000000000000000000000001#u128
/-- An Echo Request without data to all nodes. -/
private def askAll : List UInt8 := packet 58 allNodes [128, 0, 0x52, 0xfe, 0, 0, 0, 0]

private theorem own_here : (nodeAddresses host).ownUnicast here.bv := by
  change host.own6 (natBytes 16 here.val) = true
  decide +kernel

/-- An Echo Request that the host can answer may not go without an answer. -/
theorem told6_unanswered_refused (now : Nat) (group : Bool) (out : Upward) (act : Icmp6Action) (p : List UInt8)
    (one : p = ask ∨ p = askAll) : ¬ Told6 host idle now True 1280 (.icmp6 now p group out act []) := by
  have walk : walked host p = .upper 58 40 := by rcases one with rfl | rfl <;> decide +kernel
  have asked : EchoRequest6 host p := by
    refine ⟨40, walk, ?_⟩
    rcases one with rfl | rfl <;> exact ⟨by unfold WellFormed6; decide +kernel, fun e => by
      cases e <;> (unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies; decide +kernel),
      0, 0, 0, [], by decide +kernel⟩
  rintro ⟨_, told⟩
  rcases (told asked).mp rfl with full | none_ | loop | hop | ⟨position, there_, long⟩ | ⟨_, none_⟩
  · exact absurd full (by decide +kernel)
  · rcases one with rfl | rfl <;> exact absurd none_ (by decide +kernel)
  · rcases one with rfl | rfl <;> exact absurd loop (by decide +kernel)
  · exact hop trivial
  · rw [walk] at there_
    injection there_ with _ same
    subst same
    rcases one with rfl | rfl <;> exact absurd long (by decide +kernel)
  · exact none_ ⟨_, own_here⟩

/-- A host without an address may leave one to a group unanswered, and not one to an address. -/
theorem echoDrop6_no_address (hop : Prop) (path : hop) :
    EchoDrop6 (hostOf (initStackIpConfig 1500#usize false) [] [] [] []) idle hop 1280 askAll ∧
      ¬ EchoDrop6 (hostOf (initStackIpConfig 1500#usize false) [] [] [] []) idle hop 1280 ask := by
  refine ⟨.inr (.inr (.inr (.inr (.inr ⟨by decide +kernel, ?_⟩)))), ?_⟩
  · rintro ⟨a, own⟩
    change (hostOf (initStackIpConfig 1500#usize false) [] [] [] []).own6 (natBytes 16 a.toNat) = true at own
    rw [hostOf_own6] at own
    cases own
  · rintro (full | none_ | loop | no | ⟨position, there_, long⟩ | ⟨group, _⟩)
    · exact absurd full (by decide +kernel)
    · exact absurd none_ (by decide +kernel)
    · exact absurd loop (by decide +kernel)
    · exact no path
    · have walk : walked (hostOf (initStackIpConfig 1500#usize false) [] [] [] []) ask = .upper 58 40 := by decide +kernel
      rw [walk] at there_
      injection there_ with _ same
      subst same
      exact absurd long (by decide +kernel)
    · exact absurd group (by decide +kernel)

/-- The reply to a group's Echo Request does not come from the group, nor from another node. -/
theorem group_reply6_other_source_refused {cfg : Ipv6Config} {request reply : List UInt8} (source : U128)
    (other : source = allNodes ∨ source = there) (from_ : v6Src reply = source.val) :
    ¬ Icmp6EchoReplyFor cfg (nodeAddresses host) there.bv allNodes.bv request reply := by
  rintro ⟨-, -, -, _, _, _, _, -, -, -, own, -⟩
  have mine := (own (.inl (by decide +kernel))).2.1
  rw [from_] at mine
  change host.own6 (natBytes 16 (BitVec.ofNat 128 source.val).toNat) = true at mine
  rcases other with rfl | rfl <;> exact absurd mine (by decide +kernel)

/-- The same when it came in fragments. -/
theorem told6_unanswered_completed_refused (now : Nat) (k : Key) (out : Upward) (act : Icmp6Action) :
    ¬ Told6 host idle now True 1280 (.completeReasmIcmp6 now k ask false out act []) :=
  told6_unanswered_refused now false out act ask (.inl rfl)

/-- An empty UDP datagram after a Destination Options header with an unknown option that asks for a message. -/
private def wrong : List UInt8 := packet 60 here [17, 0, 0x9e, 4, 0, 0, 0, 0, 0, 7, 0, 9, 0, 8, 0, 0]

/-- The host may answer the error of a packet that came in fragments. -/
theorem told6_completed_error (now most : Nat) (hop : Prop) (k : Key) (owe : Option StackBoundary.Frame) :
    Told6 host idle now hop most (.completeReasmReject6 now k wrong false (.optionUnrecognized 42 2) owe) := by
  refine ⟨Refused6.not_dropped (e := .optionUnrecognized 42 2) ⟨?_, ?_, ?_, ?_⟩ rfl, ?_⟩
  case refine_1 | refine_5 =>
    exact ⟨⟨by decide +kernel, by decide +kernel, .inr ⟨by decide +kernel, .inr ⟨[.optionUnrecognized 42 2],
      by decide +kernel, List.mem_singleton_self _⟩⟩⟩, .inl rfl, nofun, nofun, nofun⟩
  · unfold Addressed6; decide +kernel
  · decide +kernel
  · unfold OverPadded6; decide +kernel

/-- It may not name an error the packet does not have. -/
theorem told6_completed_no_error_refused (now most : Nat) (hop : Prop) (k : Key) (owe : Option StackBoundary.Frame) :
    ¬ Told6 host idle now hop most (.completeReasmReject6 now k (datagram here) false (.optionUnrecognized 42 2) owe) :=
  fun told => no_stop (tail := .upper 17 40) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ told.2

/-- The same datagram after an unknown option that says to discard the packet and send nothing. -/
private def discarded : List UInt8 := packet 60 here [17, 0, 0x5e, 4, 0, 0, 0, 0, 0, 7, 0, 9, 0, 8, 0, 0]

private theorem discarded_walk :
    (ipv6Walk (protocolConfig6 host) discarded).result = .error [.optionUnrecognized 42 1] := by decide +kernel

/-- The host may refuse a completed packet for an error that needs no message, and send none. -/
theorem told6_completed_quiet_error (now most : Nat) (hop : Prop) (k : Key) :
    Told6 host idle now hop most (.completeReasmReject6 now k discarded false (.optionUnrecognized 42 1) none) := by
  have stops : Stops6 host discarded (.optionUnrecognized 42 1) :=
    ⟨⟨by decide +kernel, by decide +kernel, .inr ⟨by decide +kernel, .inr ⟨_, discarded_walk,
      List.mem_singleton_self _⟩⟩⟩, .inl rfl, nofun, nofun, nofun⟩
  exact ⟨Refused6.not_dropped ⟨stops, by unfold Addressed6; decide +kernel, by decide +kernel,
    by unfold OverPadded6; decide +kernel⟩ rfl, stops⟩

/-- Silence is a wrong record of it: the packet has none of the reasons to say nothing. -/
theorem silentEnd6_quiet_error_refused : ¬ SilentEnd6 host idle.loopback discarded := by
  have ends : (ipv6Walk Ipv6Walk.C discarded).result = .error [.optionUnrecognized 42 1] := by decide +kernel
  rintro (dropped | ⟨_, _, ipsec⟩ | ⟨_, ipsec⟩ | ⟨_, _, again⟩)
  · exact (told6_completed_quiet_error 0 0 True (.v6 [] [] 0)).1 dropped
  · cases ipsec.symm.trans ends
  · rcases (wrong6_met ipsec nofun nofun).2.2 with early | ⟨-, soft | ⟨es, stop, member⟩⟩
    · cases early.symm.trans (show v6EarlyHbhError Ipv6Walk.C discarded = none by decide +kernel)
    · rw [show (ipv6Walk Ipv6Walk.C discarded).soft = [] by decide +kernel] at soft
      cases soft
    · cases stop.symm.trans ends
      cases List.mem_singleton.mp member
  · have none_ : (match walked host discarded with | .fragment .. => true | _ => false) = false := by decide +kernel
    rw [again] at none_; cases none_

/-- An empty UDP datagram after a Destination Options header of 14 octets of padding. -/
private def overPad : List UInt8 := packet 60 here ([17, 1] ++ List.replicate 14 0 ++ [0, 7, 0, 9, 0, 8, 0, 0])

/-- The host drops it in silence, and the decoder's limit is the reason. -/
theorem silent6_over_limit (now : Nat) : Silent6 host idle now overPad :=
  .inl (.inr (.inr (.inr (.inl (overPadded6_of_limit (at_ := 49) (by decide +kernel))))))

/-- With seven octets of it in a row, the packet keeps the limits. -/
theorem within_limit6 : ¬ OverPadded6 host (packet 60 here ([17, 1] ++ List.replicate 7 0 ++ [0x1e, 5, 0, 0, 0, 0, 0] ++
    [0, 7, 0, 9, 0, 8, 0, 0])) := by
  unfold OverPadded6; decide +kernel

/-- The same to all nodes, with an unknown option of action 11 ahead of 12 octets of padding. -/
private def optionFirst : List UInt8 :=
  packet 60 allNodes ([17, 1, 0xde, 0] ++ List.replicate 12 0 ++ [0, 7, 0, 9, 0, 8, 0, 0])

/-- The rules count it as over the limits, and the decoder reports the option. -/
theorem limits_differ : OverPadded6 host optionFirst ∧ ipv6OptionLimitAt Ipv6Walk.C 8 optionFirst = none ∧
    (ipv6Walk Ipv6Walk.C optionFirst).result = .error [.optionUnrecognized 42 3] :=
  ⟨by unfold OverPadded6; decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Silence about it is right. -/
theorem silent6_option_first (now : Nat) : Silent6 host idle now optionFirst :=
  .inl (.inr (.inr (.inr (.inl limits_differ.1))))

/-- A refusal of it is no event the rules allow. -/
theorem told6_option_first_refused (now most : Nat) (hop : Prop) (owe : Option StackBoundary.Frame) :
    ¬ Told6 host idle now hop most (.reject6 now optionFirst true (.optionUnrecognized 42 3) owe) :=
  fun told => told.1 (.inr (.inr (.inr (.inl limits_differ.1))))

/-- Silence about a packet whose options break a limit is covered, whatever header stands behind them. -/
theorem over_limit_covered (c₀ : Config) {p : List UInt8} (limit : ipv6OptionLimitAt Ipv6Walk.C 8 p ≠ none) :
    SilentCovered6 c₀ p :=
  ⟨fun within => absurd within limit, fun within => absurd within limit, fun _ _ _ _ walk => by
    have over := overPadded6_of_native_limit (c := c₀) (e4 := []) (e6 := []) (g4 := []) (g6 := []) (taken := {}) limit
    rw [hostConfigTaking_none] at over
    rcases OverPadded6.not_read over with ⟨_, _, _, other⟩ | other <;> cases walk.symm.trans other⟩

/-- So is one with an ESP header behind 14 octets of padding. -/
theorem over_limit_esp_covered (c₀ : Config) :
    SilentCovered6 c₀ (packet 60 here ([50, 1] ++ List.replicate 14 0 ++ [0, 0, 0, 1, 0, 0, 0, 1])) :=
  over_limit_covered c₀ (by decide +kernel)

/-- Silence about the ESP header alone is not covered. -/
theorem esp_not_covered (c₀ : Config) : ¬ SilentCovered6 c₀ (packet 50 here [0, 0, 0, 1, 0, 0, 0, 1]) :=
  fun covered => covered.read (by decide +kernel) 50 40 (by decide +kernel)

#print axioms silent6_over_limit
#print axioms over_limit_covered
#print axioms over_limit_esp_covered
#print axioms esp_not_covered
#print axioms within_limit6
#print axioms limits_differ
#print axioms silent6_option_first
#print axioms told6_option_first_refused
#print axioms silent6_foreign
#print axioms silent6_datagram_refused
#print axioms kept6_fragment
#print axioms told6_empty_fragment_refused
#print axioms completed_fragment_not_dropped
#print axioms completed_fragment_not_stopped
#print axioms reasmDrop6_past_last
#print axioms reasmDrop6_waiting_refused
#print axioms told6_full_table
#print axioms told6_free_slot_refused
#print axioms told6_unanswered_refused
#print axioms told6_unanswered_completed_refused
#print axioms echoDrop6_no_address
#print axioms group_reply6_other_source_refused
#print axioms told6_completed_error
#print axioms told6_completed_no_error_refused
#print axioms told6_completed_quiet_error
#print axioms silentEnd6_quiet_error_refused

end StackGlue.Poll
