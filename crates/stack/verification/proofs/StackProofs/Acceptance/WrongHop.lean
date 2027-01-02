import StackProofs.Acceptance.WrongArp
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Lemmas.SampleRoom

/-! # A stack that sends a datagram to the wrong station

On an Ethernet a program sets the address 192.0.2.1/24 and a route to 198.51.100.0/24 by the router 192.0.2.7, names
the stations of 192.0.2.7 and 192.0.2.8, and sends a datagram from port 1024 to 198.51.100.5. `wrongHop` is the stack that
runs, but the one frame of its poll goes to the station of 192.0.2.8, whatever its records say of the next hop. To the
station of 192.0.2.7 the same frame is right (`right_station`). The native run of these calls is
`accept_next_hop_of_one_datagram`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-! ## The program -/

/-- To 198.51.100.0/24 by 192.0.2.7. -/
def byRouter : GivenRoute := ⟨⟨.V4 (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 0#u8] (by decide)), 24#u8⟩, there.address, none⟩

/-- The station 02:00:00:00:00:`last`. -/
def stationOf (last : U8) : Std.Array U8 6#usize := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, last] (by simp)

def beyond : sockets.udp.UdpTo := ⟨⟨.V4 (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 5#u8] (by decide)), 53#u16⟩, none⟩

/-- The datagram with "abc" from port 1024 to port 53 of 198.51.100.5, for a station. -/
def datagramTo (last : U8) : List U8 :=
  [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, last,
    2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 8#u8, 0#u8, 69#u8, 0#u8, 0#u8, 31#u8, 0#u8, 0#u8, 64#u8, 0#u8,
    64#u8, 17#u8, 78#u8, 148#u8, 192#u8, 0#u8, 2#u8, 1#u8, 198#u8, 51#u8, 100#u8, 5#u8, 4#u8, 0#u8, 0#u8, 53#u8,
    0#u8, 11#u8, 75#u8, 6#u8, 97#u8, 98#u8, 99#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

/-- The calls of the program are taken. -/
def takenAll : ProgramCall → ProgramCall
  | .routes asked _ => .routes asked true
  | .udpBind h at_ _ => .udpBind h at_ (.Ok ())
  | .udpSend h data to_ _ => .udpSend h data to_ (.Ok ())
  | call => obliging call

/-- The stack that runs, but that a poll shows one frame, for the station of 192.0.2.8. -/
def wrongHop (step : Step) : Step :=
  { step with
    call := takenAll step.call
    wrote := match step.call with
      | .poll .. => [datagramTo 8#u8]
      | _ => step.wrote }

/-! ## What the program knows -/

/-- The program has these addresses, routes and named neighbours, and no frame came. -/
structure Knows (g : Program) (held : List (Nat × Nat)) (routes : List GivenRoute) (named : List (Nat × List U8)) : Prop where
  held : g.addrs false = held
  routes : g.routes = routes
  named : g.named = named
  got : g.got = []

/-- The calls of this program: on no socket, or on a UDP socket, and taken. -/
def OfUdp (call : ProgramCall) : Prop :=
  onInterface call = true ∨ (∃ buffers h, call = .udpAdd buffers (.Ok h)) ∨ (∃ h at_, call = .udpBind h at_ (.Ok ())) ∨
    ∃ h data to_, call = .udpSend h data to_ (.Ok ())

theorem knows_next {o : Offsets} {s : Settings} {steps : List Step} {step : Step} {held : List (Nat × Nat)}
    {routes : List GivenRoute} {named : List (Nat × List U8)}
    (before : ∀ g r, Replay o s steps g r → Knows g held routes named) (quiet : step.read = []) (call : OfUdp step.call) :
    ∀ g r, Replay o s (steps ++ [step]) g r → Knows g
      (match step.call with | .addresses asked true => askedOf asked false | _ => held)
      (match step.call with | .routes asked true => asked | _ => routes)
      (match step.call with | .learn4 a m => named ++ [(a.val, m.val)] | _ => named) := by
  intro g r replay
  obtain ⟨g₀, r₀, more, told, n, replay₀, rfl, rfl, _, shown, tells, _⟩ := Replay.last replay
  have k := before g₀ r₀ replay₀
  have same : told.routes = g₀.routes ∧ told.named = g₀.named ∧ told.got = g₀.got := by
    rcases call with on | ⟨buffers, h, is⟩ | ⟨h, at_, is⟩ | ⟨h, data, to_, is⟩
    · rw [tells.1.2.2 on]; exact ⟨rfl, rfl, rfl⟩
    · have udp := tells.1.2.1
      rw [is] at udp
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := udp
      exact ⟨rfl, rfl, rfl⟩
    · have udp := tells.1.2.1
      rw [is] at udp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := udp
      exact ⟨rfl, rfl, rfl⟩
    · have udp := tells.1.2.1
      rw [is] at udp
      obtain ⟨_, rfl, _⟩ := udp
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (shown.settings.addresses false).trans ?_
    rw [k.held]
    generalize step.call = c
    cases c <;> rfl
  · show (match step.call with | .routes asked true => asked | _ => told.routes) = _
    rw [same.1, k.routes]
  · show (match step.call with | .learn4 a m => told.named ++ [(a.val, m.val)] | _ => told.named) = _
    rw [same.2.1, k.named]
  · show told.got ++ step.read.map _ = []
    rw [same.2.2, k.got, quiet]; rfl

/-! ## The next hop -/

/-- With no Redirect from the router that the routes give, a packet goes by the routes. -/
theorem GoesBy.plain {came : List (List U8)} {held : List (Nat × Nat)} {routes : List GivenRoute} {clock : Int} {src dst hop : Nat}
    (goes : GoesBy came held routes clock src dst hop)
    (none_ : ∀ first to_, NextHop held routes clock src dst first → ¬ RedirectedTo came dst first to_) :
    NextHop held routes clock src dst hop := by
  obtain ⟨first, next, rfl | ⟨-, steps⟩⟩ := goes
  · exact next
  · obtain ⟨_, one, -⟩ := Relation.TransGen.head'_iff.mp steps
    exact (none_ _ _ next one).elim

theorem goesBy_none {held : List (Nat × Nat)} {routes : List GivenRoute} {clock : Int} {src dst hop : Nat} :
    GoesBy [] held routes clock src dst hop ↔ NextHop held routes clock src dst hop :=
  ⟨(·.plain fun _ _ _ ⟨_, no, _⟩ => List.not_mem_nil no), fun next => ⟨_, next, .inl rfl⟩⟩

/-- The network of the interface does not reach 198.51.100.5, and the route does. -/
theorem not_straight : ¬ Straight [(3221225985, 24)] 3221225985 3325256709 := by
  rintro (no | no | ⟨c, mem, _, no⟩)
  · revert no; decide
  · revert no; decide
  · rw [List.mem_singleton] at mem
    subst mem
    unfold Shares widthOf at no
    revert no; decide

theorem route_leads (clock : Int) : Leads clock 3325256709 byRouter := by
  refine ⟨rfl, rfl, ?_, by decide, fun _ no => by simp [byRouter] at no, ?_⟩
  · show valueOf there.address ≠ 0; rw [value_there]; decide
  · show Shares false (valueOf (.V4 _), 24) _
    simp only [valueOf]
    rw [CodecMeaning.u32_from_be_bytes]
    unfold Shares widthOf
    decide

theorem to_one_station {held : List (Nat × Nat)} (is : held = [(3221225985, 24)]) :
    ¬ ToAll held 3325256709 ∧ ¬ 3325256709 / 2 ^ 28 = 14 := by
  subst is
  refine ⟨?_, by decide⟩
  rintro (no | no | ⟨c, mem, _, no, _⟩)
  · revert no; decide
  · revert no; decide
  · rw [List.mem_singleton] at mem
    subst mem
    unfold Shares widthOf at no
    revert no; decide

/-- What the calls of this program say. -/
abbrev Set (g : Program) : Prop :=
  Knows g [(3221225985, 24)] [byRouter] [(3221225991, (stationOf 7#u8).val), (3221225992, (stationOf 8#u8).val)]

theorem reads_as (last : U8) (one : last = 7#u8 ∨ last = 8#u8) : long (datagramTo last) 26 = 3221225985 ∧ long (datagramTo last) 30 = 3325256709 ∧
    word (datagramTo last) 12 = 0x0800 ∧ octet (datagramTo last) 23 = 17 ∧ (datagramTo last).take 6 = (stationOf last).val := by
  rcases one with rfl | rfl <;> decide

theorem right_station {g : Program} {step : Step} (k : Set g) (held : heldBy step.addressing false = [(3221225985, 24)]) :
    RightStation g step [] (datagramTo 7#u8) := by
  obtain ⟨src, dst, _, _, station_⟩ := reads_as 7#u8 (.inl rfl)
  obtain ⟨one, two_⟩ := to_one_station held
  rw [← dst] at one two_
  unfold RightStation
  rw [ite_eq_right (by decide), ite_eq_right one, ite_eq_right two_, src, dst, station_, held, k.routes, k.named]
  refine ⟨3221225991, List.mem_append_left _ List.mem_cons_self, .inl ⟨_, .inr ⟨not_straight, byRouter, List.mem_singleton.mpr rfl,
    route_leads _, value_there.symm, fun other mem _ => ?_⟩, .inl rfl⟩⟩
  rw [List.mem_singleton.mp mem]

/-- The router of the route, and no other, is the first hop. -/
theorem first_hop {clock : Int} {hop : Nat} (next : NextHop [(3221225985, 24)] [byRouter] clock 3221225985 3325256709 hop) :
    hop = 3221225991 := by
  rcases next with ⟨no, _⟩ | ⟨_, r, mem, _, is, _⟩
  · exact absurd no not_straight
  · rw [is, List.mem_singleton.mp mem]; exact value_there

/-- The frame is for the wrong station, whatever frames came, if none was an ARP packet or a Redirect of that router for this
destination. -/
theorem to_other_station {g : Program} {step : Step} {came : List (List U8)} (routes : g.routes = [byRouter])
    (named : g.named = [(3221225991, (stationOf 7#u8).val), (3221225992, (stationOf 8#u8).val)])
    (held : heldBy step.addressing false = [(3221225985, 24)]) (is : g.got.map Prod.snd ++ step.read = came)
    (silent : came.filterMap claims = []) (none_ : ∀ to_, ¬ RedirectedTo came 3325256709 3221225991 to_) :
    ¬ RightStation g step [] (datagramTo 8#u8) := by
  obtain ⟨src, dst, _, protocol, station_⟩ := reads_as 8#u8 (.inr rfl)
  obtain ⟨one, two_⟩ := to_one_station held
  rw [← dst] at one two_
  unfold RightStation
  rw [ite_eq_right (by decide), ite_eq_right one, ite_eq_right two_, src, dst, protocol, station_, held, routes, named, is, silent]
  rintro ⟨hop, mem, goes | ⟨no, _⟩⟩
  · rw [first_hop (goes.plain fun _ to_ next => first_hop next ▸ none_ to_)] at mem
    revert mem; decide
  · revert no; decide

theorem wrong_station {g : Program} {step : Step} (k : Set g) (held : heldBy step.addressing false = [(3221225985, 24)])
    (quiet : step.read = []) : ¬ RightStation g step [] (datagramTo 8#u8) :=
  to_other_station k.routes k.named held (by rw [k.got, quiet]; rfl) rfl fun _ ⟨_, no, _⟩ => List.not_mem_nil no

/-! ## The run -/

theorem wrongHop_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed wrongHop) := by
  intro meets
  obtain ⟨i, ss, old, run, _⟩ := owned_loopback_exchange_runs sources ports ipv4Ids ⟨0#u64⟩ 1#u32 (Std.Array.repeat 32#usize 0#u8)
    (Std.Array.repeat 32#usize 0#u8) 1024#u16 80#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  let dev : PeerState := ⟨[], false, none⟩
  obtain ⟨fresh, made, _⟩ := standard_ethernet_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room (peer ethernet silent) dev false station old.linkSources
    old.ports old.ipv4Ids old.now rfl (by decide)
  let start := onNet old dev (some station) made
  let calls₁ : PublicTrace (PeerNet ethernet silent) (atNet (withReceiveLimit fresh 1514#usize) dev ss) _ :=
    .cons (.addUdp (p := PeerNet ethernet silent) _ (.Ok run.handleA) run.added₁ run.addA) (.nil _)
  obtain ⟨taken, set, told, ranSet⟩ := public_net_calls_return start calls₁ (.setIpAddrs hereCidrs) (addressesSet_owned _ _ _)
  let calls₂ := join calls₁ (.cons (.setIpAddrs hereCidrs taken set told ranSet) (.nil _))
  obtain ⟨routed, set₃, ranRoutes⟩ := public_net_calls_return start calls₂ (.setRoutes (Slice.from [byRouter] (by scalar_tac))) trivial
  let calls₃ := join calls₂ (.cons (.setRoutes _ routed set₃ ranRoutes) (.nil _))
  obtain ⟨set₄, told₄, ran₄⟩ := public_net_calls_return start calls₃ (.learnNeighbour4 3221225991#u32 (stationOf 7#u8)) trivial
  let calls₄ := join calls₃ (.cons (.learnNeighbour4 _ _ set₄ told₄ ran₄) (.nil _))
  obtain ⟨set₅, told₅, ran₅⟩ := public_net_calls_return start calls₄ (.learnNeighbour4 3221225992#u32 (stationOf 8#u8)) trivial
  let calls₅ := join calls₄ (.cons (.learnNeighbour4 _ _ set₅ told₅ ran₅) (.nil _))
  obtain ⟨bound, set₆, ran₆⟩ := public_net_calls_return start calls₅ (.bindUdp run.handleA run.mintedA ⟨none, 1024#u16⟩)
    (addressesSet_owned _ _ .Off)
  let calls₆ := join calls₅ (.cons (.bindUdp run.handleA run.mintedA _ bound set₆ ran₆) (.nil _))
  obtain ⟨sent, set₇, ran₇⟩ := public_net_calls_return start calls₆
    (.udpSendSlice run.handleA run.mintedA (Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)) beyond) trivial
  let calls₇ := join calls₆ (.cons (.udpSendSlice run.handleA run.mintedA _ _ sent set₇ ran₇) (.nil _))
  obtain ⟨said, next, ran⟩ := peer_poll_returns start calls₇ ⟨0#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, asked, all, _, _, replay⟩ := meets _ start (join calls₇ (.cons (.poll ⟨0#u64⟩ said next ran) (.nil _)))
  have last {a b c : (PeerNet ethernet silent).State} {x : PublicTrace _ a b} {call : PublicCall _ b c} {steps : List Step}
      (all : StepsOf (changed wrongHop _) (join x (.cons call (.nil _))) steps) :
      ∃ early real, steps = early ++ [wrongHop real] ∧ StepOf call real ∧ StepsOf (changed wrongHop _) x early := by
    obtain ⟨early, _, rfl, first, rest⟩ := steps_join _ _ all
    obtain ⟨_, _, rfl, ⟨real, is, rfl⟩, none_⟩ := steps_cons rest
    obtain rfl := steps_nil none_
    exact ⟨early, real, rfl, is, first⟩
  obtain ⟨_, z, rfl, isZ, all⟩ := last all
  obtain ⟨_, q₇, rfl, is₇, all⟩ := last all
  obtain ⟨_, q₆, rfl, is₆, all⟩ := last all
  obtain ⟨_, q₅, rfl, is₅, all⟩ := last all
  obtain ⟨_, q₄, rfl, is₄, all⟩ := last all
  obtain ⟨_, q₃, rfl, is₃, all⟩ := last all
  obtain ⟨_, q₂, rfl, is₂, all⟩ := last all
  obtain ⟨_, _, rfl, ⟨q₁, is₁, rfl⟩, none_⟩ := steps_cons all
  obtain rfl := steps_nil none_
  have ethernet_ : s.medium = .Ethernet := by
    obtain ⟨caps, run, medium, _⟩ := asked.device
    obtain rfl := Result.ok_injective (show ok ethernet = ok caps from run)
    exact medium
  obtain ⟨called, read, _, _⟩ := peer_poll isZ
  have call {x : ProgramCall} {q : Step} (is : q.call = x) : (wrongHop q).call = takenAll x := congrArg takenAll is
  have c₁ := call is₁.said
  have c₂ := call is₂.said
  have c₃ := call is₃.said
  have c₄ := call is₄.said
  have c₅ := call is₅.said
  have c₆ := call is₆.said
  have c₇ := call is₇.said
  have cZ := call isZ.said
  have k₀ : ∀ g r, Replay o s [] g r → Knows g [] [] [] := fun g r none_ => by
    obtain ⟨rfl, _⟩ := replay_nil none_; exact ⟨rfl, rfl, rfl, rfl⟩
  have k₁ := knows_next k₀ (step := wrongHop q₁) (by obtain ⟨_, _, _, device⟩ := is₁.device; exact device.1) (.inr (.inl ⟨_, _, c₁⟩))
  have k₂ := knows_next k₁ (step := wrongHop q₂) (by obtain ⟨_, _, _, device⟩ := is₂.device; exact device.1) (.inl (by rw [c₂]; rfl))
  have k₃ := knows_next k₂ (step := wrongHop q₃) (by obtain ⟨_, _, _, device⟩ := is₃.device; exact device.1) (.inl (by rw [c₃]; rfl))
  have k₄ := knows_next k₃ (step := wrongHop q₄) (by obtain ⟨_, _, _, device⟩ := is₄.device; exact device.1) (.inl (by rw [c₄]; rfl))
  have k₅ := knows_next k₄ (step := wrongHop q₅) (by obtain ⟨_, _, _, device⟩ := is₅.device; exact device.1) (.inl (by rw [c₅]; rfl))
  have k₆ := knows_next k₅ (step := wrongHop q₆) (by obtain ⟨_, _, _, device⟩ := is₆.device; exact device.1) (.inr (.inr (.inl ⟨_, _, c₆⟩)))
  have k₇ := knows_next k₆ (step := wrongHop q₇) (by obtain ⟨_, _, _, device⟩ := is₇.device; exact device.1) (.inr (.inr (.inr ⟨_, _, _, c₇⟩)))
  rw [c₁, c₂, c₃, c₄, c₅, c₆, c₇] at k₇
  obtain ⟨g₀, r₀, _, _, _, before, _, _, _, shown, _, _⟩ := Replay.last replay
  have k : Set g₀ := by
    have k := k₇ g₀ r₀ before
    exact ⟨k.held.trans asked_here, k.routes, k.named, k.got⟩
  have quiet : (wrongHop z).read = [] := read
  have held : heldBy (wrongHop z).addressing false = [(3221225985, 24)] := by
    have held := shown.settings.addresses false
    rw [cZ] at held
    exact held.trans k.held
  have wrote : (wrongHop z).wrote = [datagramTo 8#u8] := by simp only [wrongHop]; rw [called]
  obtain ⟨src, _, type, _, _⟩ := reads_as 8#u8 (.inr rfl)
  refine wrong_station k held quiet (shown.stations ethernet_ [] _ [] wrote type ?_)
  rw [src, held]; exact List.mem_singleton.mpr rfl

end

end StackAccept

#print axioms StackAccept.right_station
#print axioms StackAccept.wrongHop_refuted
