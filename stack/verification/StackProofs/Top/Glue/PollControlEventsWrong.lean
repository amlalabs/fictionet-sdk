import StackProofs.Top.Control.History
import StackProofs.Top.Glue.PollControlEndV6
import StackProofs.Top.Glue.PollControlOther
import StackProofs.Top.Glue.PollControlRejectedV6
import StackProofs.Top.Glue.PollInitialIfaceReadback

/-! # The text refuses a wrong refusal and a wrong end over IPv6

2001:db8::1 is a host with a node, 2001:db8::2, on its link, and a UDP datagram came from there. The
host owes nothing and has sent no error. It may then not be silent about the refused datagram, nor
send its error to another node, nor end the reassembly of it in silence. With the ring of owed
messages full it may be silent, and so it may at the end of the reassembly when the first fragment did
not come. A message that appears when the clock moves goes by its own route too. A Parameter Problem
answers a packet with an option to refuse, and never one whose headers are right. The host may be silent
about an option that asks for silence, and not about one that asks for a message. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

private def hereWire : List UInt8 := natBytes 16 0x20010db8000000000000000000000001
private def thereWire : List UInt8 := natBytes 16 0x20010db8000000000000000000000002

/-- An empty UDP datagram from the node to the host. -/
private def came : List UInt8 :=
  [0x60, 0, 0, 0, 0, 8, 17, 64] ++ thereWire ++ hereWire ++ [0, 7, 0, 9, 0, 8, 0, 0]

private def settings : Config := initStackIpConfig 1500#usize false

/-- The host, with `q` for the rest of its state. -/
private def hostWith (q : Whole.State) : IpEvolvedState :=
  { anyIp := false, groups4 := [], groups6 := [], timeout4 := 60000#u64, gateway4 := 0#u32, addrs4 := []
    routes4 := [], routes6 := [], places6 := 4
    q := { q with six := ⟨[], [(hereWire, 64)], none, none⟩ } }

private def idle : Whole.State := initialWholeState 4 4

private theorem not_forbidden : ¬ Icmp6ErrorForbidden
    ⟨came, false, ((hostWith idle).hostConfig settings).anycast6 (source6 came), false⟩ false := by
  have upper : chainUpperBy true (v6NextHeader came) 40
      (slice came 40 (v6ErrorInspectLength came - 40)) = some (17, 40) := by decide +kernel
  rintro (⟨_, carried, -⟩ | rest)
  · rw [upper] at carried
    injection carried with same
    exact absurd (congrArg Prod.fst same) (by decide : (17 : Nat) ≠ nhIcmpv6)
  · revert rest
    decide +kernel

private theorem no_quiet (q : Whole.State) (errors : q.errors6 = []) (owed : q.owed = []) (ring : q.ring = 4)
    (now : Nat) : ¬ StackAccept.QuietError6 settings (hostWith q) now came false := by
  rintro (forbidden | limit | ring_ | hop | address)
  · exact not_forbidden forbidden
  · apply limit
    show Icmp6RateLimited _ _ ((q.errors6 ++ [now]).map _)
    rw [errors]
    intro t w
    refine (List.length_filter_le _ _).trans ?_
    show 1 ≤ 9 + 1 * w
    omega
  · have : q.ring ≤ q.owed.length := ring_
    rw [ring, owed] at this
    exact absurd this (by decide)
  · refine hop ⟨_, .onLink ?_⟩
    show direct ((hostWith idle).hostConfig settings) true (destination6 came) (source6 came) = true
    decide
  · exact address ⟨0x20010db8000000000000000000000001#128,
      (by decide : ((hostWith idle).hostConfig settings).own6 hereWire = true)⟩

/-- A host that owes nothing may not be silent about the refused datagram. -/
theorem silent_refusal6_refused (past : List Nat) (now : Nat) (why : HandBack) :
    ¬ Explained settings past (hostWith idle)
      (.evolved (.normal (.handBack6 now came .unicast why none))) :=
  fun explained => no_quiet idle rfl rfl rfl now (explained.2 rfl)

/-- With four messages owed and four places for them, it may. -/
theorem silent_refusal6_full_ring (past : List Nat) (now : Nat) (why : HandBack) (f : StackBoundary.Frame) :
    Explained settings past (hostWith { idle with owed := [f, f, f, f] })
      (.evolved (.normal (.handBack6 now came .unicast why none))) :=
  ⟨by decide, fun _ => .ring (Nat.le_refl 4)⟩

/-- The datagram of the error goes back to the node on the link: `hop` is another one. -/
private def answer (hop : List UInt8) : StackBoundary.Frame :=
  ⟨hop, [0x60, 0, 0, 0, 0, 0, 58, 64] ++ hereWire ++ thereWire, 0⟩

/-- A message to `hop`, which is no first hop to where it is sent, is refused at any event that takes
in no address. -/
private theorem wrong_hop (e : IpNativeRoutedEv) (judged : wholeEvent e ≠ none) (takes : takenIn e = {})
    (hop : List UInt8) (other : hop ≠ thereWire) :
    ¬ RoutedOwn settings (hostWith idle) (hostWith { idle with owed := [answer hop] }) e := by
  intro routed
  obtain ⟨at_, -, goes⟩ := routed judged [answer hop] rfl _ (List.mem_singleton_self _)
  have six : version (answer hop).bytes = 6 := by show version (answer []).bytes = 6; decide
  rw [ite_eq_left six, takes] at goes
  have near : direct (hostConfigTaking ((hostWith idle).hostConfig settings) {}) true
      (Whole.key6 (answer hop).bytes).source (Whole.key6 (answer hop).bytes).destination = true := by
    show direct (hostConfigTaking ((hostWith idle).hostConfig settings) {}) true
      (Whole.key6 (answer []).bytes).source (Whole.key6 (answer []).bytes).destination = true
    decide
  have there : (Whole.key6 (answer hop).bytes).destination = thereWire := by
    show (Whole.key6 (answer []).bytes).destination = thereWire
    decide
  generalize nextHop : (answer hop).nextHop = next at goes
  have same : next = hop := nextHop.symm
  cases goes with
  | onLink => exact other (same.symm.trans there)
  | cached _ far | static6 _ _ far | byDefault _ far => exact absurd (near.symm.trans far) (by decide)
  | static4 _ four => cases four

/-- The error may not go to a node that is no first hop to where it is sent. -/
theorem wrong_hop6_refused (now : Nat) (why : HandBack) (hop : List UInt8) (other : hop ≠ thereWire) :
    ¬ RoutedOwn settings (hostWith idle) (hostWith { idle with owed := [answer hop] })
      (.evolved (.normal (.handBack6 now came .unicast why (some (answer hop))))) :=
  wrong_hop _ (by intro none_; cases none_) rfl hop other

/-- The datagram behind a Hop-by-Hop header with an option to refuse, at octet 42. -/
private def optioned : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 0, 64] ++ thereWire ++ hereWire ++ [17, 0, 0x80, 4, 0, 0, 0, 0] ++ [0, 7, 0, 9, 0, 8, 0, 0]

/-- The host's configuration at an event that takes in `taken`. -/
private abbrev host (taken : TakenAddress) : HostConfig := hostConfigTaking ((hostWith idle).hostConfig settings) taken

private theorem optioned_refused : Refused6 (host {}) optioned (.optionUnrecognized 42 2) :=
  ⟨⟨⟨by decide, by decide, .inr ⟨by decide +kernel, .inr ⟨[.optionUnrecognized 42 2], by decide +kernel,
    List.mem_singleton_self _⟩⟩⟩, .inl rfl, nofun, nofun, nofun⟩, by unfold Addressed6; decide +kernel, by decide +kernel,
    by unfold IpLayerAcceptance.Runs.OverPadded6; decide +kernel⟩

/-- What the text says of a packet with a wrong header holds of it. -/
theorem wrong_header6_arrived (now : Nat) (owe : Option StackBoundary.Frame) :
    Arrived settings (hostWith idle)
      (.evolved (.normal (.reject6 now optioned false (.optionUnrecognized 42 2) owe))) :=
  ⟨optioned_refused.not_dropped rfl, optioned_refused.stops⟩

/-- It holds of no answer to a datagram whose headers are right. -/
theorem right_header6_refused (now : Nat) (owe : Option StackBoundary.Frame) :
    ¬ Arrived settings (hostWith idle)
      (.evolved (.normal (.reject6 now came false (.optionUnrecognized 42 2) owe))) := by
  rintro ⟨-, stops⟩
  have right : (ipv6Walk (protocolConfig6 (host {})) came).result = .ok (.upper 17 40) := by decide +kernel
  rcases (wrong6_met (cfg := protocolConfig6 (host {})) stops.1 nofun nofun).2.2 with early | ⟨-, soft | ⟨errors, wrong, -⟩⟩
  · exact absurd early (by decide +kernel)
  · exact absurd soft (by decide +kernel)
  · rw [right] at wrong
    cases wrong

/-- The datagram behind an option that asks to discard the packet, and for no message. -/
private def hushed : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 0, 64] ++ thereWire ++ hereWire ++ [17, 0, 0x40, 4, 0, 0, 0, 0] ++ [0, 7, 0, 9, 0, 8, 0, 0]

/-- The host may be silent about it. -/
theorem silent_error6_arrived : Arrived settings (hostWith idle) (.evolved (.normal (.recv6 hushed false .none))) :=
  .inr (.inl ⟨.optionUnrecognized 42 1, ⟨⟨by decide, by decide, .inr ⟨by decide +kernel, .inr ⟨[.optionUnrecognized 42 1],
    by decide +kernel, List.mem_singleton_self _⟩⟩⟩, .inl rfl, nofun, nofun, nofun⟩, .inr rfl⟩)

/-- It may not be about the option that asks for a message. -/
theorem silent_error6_refused : ¬ Arrived settings (hostWith idle) (.evolved (.normal (.recv6 optioned false .none))) := by
  have errors : (ipv6Walk (protocolConfig6 (host {})) optioned).result = .error [.optionUnrecognized 42 2] := by
    decide +kernel
  rintro (dropped | ⟨e, stops, allowed⟩ | ⟨_, _, walk, _⟩)
  · exact optioned_refused.not_dropped rfl dropped
  · rcases (wrong6_met (cfg := protocolConfig6 (host {})) stops.1 stops.2.2.1 stops.2.2.2.1).2.2 with
      early | ⟨-, soft | ⟨es, stop, member⟩⟩
    · rw [show v6EarlyHbhError (protocolConfig6 (host {})) optioned = none by decide +kernel] at early
      cases early
    · rw [show (ipv6Walk (protocolConfig6 (host {})) optioned).soft = [] by decide +kernel] at soft
      cases soft
    · rw [errors] at stop
      cases stop
      cases List.mem_singleton.1 member
      rcases allowed with ⟨-, _, _, same, far⟩ | allowed
      · obtain ⟨-, rfl⟩ : 2 = _ ∧ 42 = _ := by simpa [Ipv6Error.report] using same
        exact absurd far (by decide)
      · cases allowed
  · have none_ : (match IpLayerAcceptance.Runs.walked (host {}) optioned with | .fragment .. => false | _ => true) = true := by
      decide +kernel
    rw [show IpLayerAcceptance.Runs.walked (host {}) optioned = _ from walk] at none_
    cases none_

/-- The reassembly of the datagram, with `zero` for its first fragment. -/
private def kept (zero : Option Zero) : FictionetSpec.Ip.Host.Reassembly := ⟨0, 60000, [], none, zero, false⟩

private def keptKey : Key := .v6 thereWire hereWire 1

private def firstCame : Zero := ⟨came.take 40, 6, 17, came, true, false⟩

/-- When the first fragment came, the reassembly may not end in silence. -/
theorem silent_end6_refused (past : List Nat) (now : Nat) :
    ¬ Explained settings past (hostWith { idle with reasm := [(keptKey, kept (some firstCame))] })
      (.evolved (.normal (.expireReasm6 now keptKey none))) := by
  rintro ⟨r, member, quiet⟩
  obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 member)
  rcases quiet with first | overlap | ⟨z, first, quiet⟩
  · cases first
  · cases overlap
  · cases first
    exact no_quiet { idle with reasm := [(keptKey, kept (some firstCame))] } rfl rfl rfl now quiet

/-- When it did not, it may. -/
theorem silent_end6_no_first (past : List Nat) (now : Nat) :
    Explained settings past (hostWith { idle with reasm := [(keptKey, kept none)] })
      (.evolved (.normal (.expireReasm6 now keptKey none))) :=
  ⟨kept none, List.mem_singleton_self _, .noFirst rfl⟩

/-- A message that appears when the clock moves may not go to such a node either. -/
theorem wrong_hop_clock_refused (now : Nat) (hop : List UInt8) (other : hop ≠ thereWire) :
    ¬ RoutedOwn settings (hostWith idle) (hostWith { idle with owed := [answer hop] })
      (.evolved (.normal (.age now (fun _ => true) (fun _ => true)))) :=
  wrong_hop _ (by intro none_; cases none_) rfl hop other

/-- The clock of this host moves, and all three hold. -/
theorem clock_controlled (now : Nat) :
    ∃ st', IpNativeRoutedStep settings (hostWith idle)
        (.evolved (.normal (.age now (fun _ => true) (fun _ => true)))) st' ∧
      Accounted settings [] (hostWith idle)
        (.evolved (.normal (.age now (fun _ => true) (fun _ => true)))) st' := by
  have step : ∃ st', IpNativeRoutedStep settings (hostWith idle)
      (.evolved (.normal (.age now (fun _ => true) (fun _ => true)))) st' :=
    ⟨_, .normal (by nofun) _ (by nofun) ⟨nofun, nofun, rfl⟩, rfl, trivial⟩
  obtain ⟨st', step⟩ := step
  exact ⟨st', step, controlled_plain step fun ev same => by cases same; rfl⟩

private theorem optioned_errors {e : Ipv6Error} (wrong : Ipv6HasError Ipv6Walk.C optioned e) :
    e = .truncated ∨ e = .badVersion ∨ e = .optionUnrecognized 42 2 := by
  by_cases whole : e = .truncated
  · exact .inl whole
  by_cases right : e = .badVersion
  · exact .inr (.inl right)
  refine .inr (.inr ?_)
  rcases (wrong6_met wrong whole right).2.2 with early | ⟨-, soft | ⟨es, stop, member⟩⟩
  · rw [show v6EarlyHbhError Ipv6Walk.C optioned = none by decide +kernel] at early
    cases early
  · rw [show (ipv6Walk Ipv6Walk.C optioned).soft = [] by decide +kernel] at soft
    cases soft
  · rw [show (ipv6Walk Ipv6Walk.C optioned).result = .error [.optionUnrecognized 42 2] by decide +kernel] at stop
    cases stop
    exact List.mem_singleton.1 member

/-- The packet with an option to refuse is covered. -/
theorem optioned_covered : CoveredEvent settings (.evolved (.normal (.recv6 optioned false .none))) := by
  intro ev p known judges
  cases known
  cases judges
  refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun _ _ same => by cases same⟩
  · intro _ protocol position
    rw [show (ipv6Walk Ipv6Walk.C optioned).result = .error [.optionUnrecognized 42 2] by decide +kernel]
    exact nofun
  · intro _ position wrong
    rcases optioned_errors wrong with same | same | same <;> cases same
  · exact fun small => absurd small (by decide)

/-- **The host may not leave it in silence**: no record with that event alone is one in which every covered
event is explained. -/
theorem silent_record6_refused (st : IpEvolvedState) :
    ¬ Controlled settings (· = hostWith idle) [.evolved (.normal (.recv6 optioned false .none))] st := by
  intro controlled
  have run := controlled fun e member => List.mem_singleton.1 member ▸ optioned_covered
  generalize one : [IpNativeRoutedEv.evolved (.normal (.recv6 optioned false .none))] = log at run
  cases run with
  | nil => cases one
  | next before _ _ _ arrived =>
    obtain ⟨rfl, same⟩ := List.append_inj' (s₁ := []) one rfl
    cases same
    generalize none_ : ([] : List IpNativeRoutedEv) = log at before
    cases before with
    | nil here => subst here; exact silent_error6_refused arrived
    | next => simp at none_

#print axioms silent_refusal6_refused
#print axioms silent_refusal6_full_ring
#print axioms wrong_hop6_refused
#print axioms wrong_header6_arrived
#print axioms right_header6_refused
#print axioms silent_error6_arrived
#print axioms silent_error6_refused
#print axioms silent_end6_refused
#print axioms silent_end6_no_first
#print axioms wrong_hop_clock_refused
#print axioms clock_controlled
#print axioms optioned_covered
#print axioms silent_record6_refused

end StackGlue.Poll
