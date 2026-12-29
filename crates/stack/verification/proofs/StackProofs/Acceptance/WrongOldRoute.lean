import StackProofs.Acceptance.WrongHop
import StackProofs.Lemmas.SampleRoom

/-! # A stack that answers by a route that had expired before the packet came

On an Ethernet a program sets the address 192.0.2.1/24 and a route to 198.51.100.0/24 by the router 192.0.2.7 that
expires after 1 ms, and names the station of the router. At 5 ms it polls, and an Echo Request from 198.51.100.5 comes.
`byOldRoute` is the stack that runs, but in that poll it sends the reply to the router. The reply was never made at a
time at which the route led. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-- To 198.51.100.0/24 by 192.0.2.7, for 1 ms. -/
def oldRoute : GivenRoute := { byRouter with expires_at := some 1000#i64 }

/-- 198.51.100.5 asks 192.0.2.1 for an echo. -/
def asksFromFar : List U8 :=
  [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8, 8#u8, 0#u8, 69#u8, 0#u8, 0#u8, 28#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    64#u8, 1#u8, 142#u8, 167#u8, 198#u8, 51#u8, 100#u8, 5#u8, 192#u8, 0#u8, 2#u8, 1#u8, 8#u8, 0#u8, 247#u8, 247#u8, 0#u8, 7#u8, 0#u8, 1#u8]

/-- The reply, for the station of 192.0.2.7. -/
def repliesFar : List U8 :=
  [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 8#u8, 0#u8, 69#u8, 0#u8, 0#u8, 28#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    64#u8, 1#u8, 142#u8, 167#u8, 192#u8, 0#u8, 2#u8, 1#u8, 198#u8, 51#u8, 100#u8, 5#u8, 0#u8, 0#u8, 255#u8, 247#u8, 0#u8, 7#u8, 0#u8, 1#u8]

/-- The stack that runs, but that a poll shows one frame, the reply. -/
def byOldRoute (step : Step) : Step :=
  { step with
    call := takenAll step.call
    wrote := match step.call with
      | .poll .. => [repliesFar]
      | _ => step.wrote }

/-- The request carries its IPv4 packet behind a header with no tag. -/
private theorem asks_carried : _root_.Link.Eth.carried (asksFromFar.map _root_.Link.ofWire) =
    some (_root_.Link.Eth.etherTypeIPv4, (asksFromFar.drop 14).map _root_.Link.ofWire) := by
  decide +kernel

/-- The frame is the reply to the request: it is refused for its route alone. -/
theorem replies_far : RepliesTo asksFromFar repliesFar :=
  ⟨_, asks_carried, by decide +kernel⟩

/-- From 2 ms on no route leads anywhere. -/
theorem none_leads {clock : Int} (late : 2000 ≤ clock) {dst hop : Nat}
    (away : ¬ Straight [(3221225985, 24)] 3221225985 dst) :
    ¬ NextHop [(3221225985, 24)] [oldRoute] clock 3221225985 dst hop := by
  rintro (⟨straight, _⟩ | ⟨_, r, mem, ⟨_, _, _, _, lasts, _⟩, _⟩)
  · exact away straight
  · rw [List.mem_singleton.mp mem] at lasts
    have := lasts _ rfl
    rw [show (1000#i64 : I64).val.toNat / 1000 = 1 from by decide] at this
    omega

theorem old_route_wrong {g : Program} {step : Step} (got : g.got = []) (routes : g.routes = [oldRoute])
    (held : heldBy step.addressing false = [(3221225985, 24)]) (late : 2000 ≤ step.now) : ¬ RightStation g step repliesFar := by
  have src : long repliesFar 26 = 3221225985 := by decide
  have dst : long repliesFar 30 = 3325256709 := by decide
  obtain ⟨one, two_⟩ := to_one_station held
  rw [← dst] at one two_
  unfold RightStation
  rw [ite_eq_right one, ite_eq_right two_, src, dst, held, routes, got]
  rintro ⟨hop, _, goes | ⟨_, came, mem, _, made, from_, _, goes⟩⟩
  · exact none_leads late not_straight goes
  · rw [List.nil_append] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact none_leads (Int.le_trans late from_) not_straight goes

theorem byOldRoute_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed byOldRoute) := by
  intro meets
  obtain ⟨i, ss, old, _, _, _, _, _, began, _⟩ := tcp_loopback_rearmed_runs sources ports ipv4Ids 1#u32
    (Std.Array.repeat 32#usize 0#u8) 80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  let dev : PeerState := ⟨[Slice.from asksFromFar (by simp [asksFromFar]; scalar_tac)], false, none⟩
  obtain ⟨fresh, made, _⟩ := standard_ethernet_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room (peer ethernet silent) dev false station old.linkSources
    old.ports old.ipv4Ids old.now rfl (by decide)
  let start := onNet old dev (some station) made
  obtain ⟨taken, set, told, ranSet⟩ := public_net_calls_return start (.nil _) (.setIpAddrs hereCidrs) (addressesSet_owned _ _ _)
  let calls₁ : PublicTrace (PeerNet ethernet silent) _ _ := .cons (.setIpAddrs hereCidrs taken set told ranSet) (.nil _)
  obtain ⟨routed, set₂, ranRoutes⟩ := public_net_calls_return start calls₁ (.setRoutes (Slice.from [oldRoute] (by scalar_tac))) trivial
  let calls₂ := join calls₁ (.cons (.setRoutes _ routed set₂ ranRoutes) (.nil _))
  obtain ⟨set₃, told₃, ran₃⟩ := public_net_calls_return start calls₂ (.learnNeighbour4 3221225991#u32 (stationOf 7#u8)) trivial
  let calls₃ := join calls₂ (.cons (.learnNeighbour4 _ _ set₃ told₃ ran₃) (.nil _))
  obtain ⟨said, next, ran⟩ := peer_poll_returns start calls₃ ⟨5000#i64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, asked, all, _, _, replay⟩ := meets _ start (join calls₃ (.cons (.poll ⟨5000#i64⟩ said next ran) (.nil _)))
  have last {a b c : (PeerNet ethernet silent).State} {x : PublicTrace _ a b} {call : PublicCall _ b c} {steps : List Step}
      (all : StepsOf (changed byOldRoute _) (join x (.cons call (.nil _))) steps) :
      ∃ early real, steps = early ++ [byOldRoute real] ∧ StepOf call real ∧ StepsOf (changed byOldRoute _) x early := by
    obtain ⟨early, _, rfl, first, rest⟩ := steps_join _ _ all
    obtain ⟨_, _, rfl, ⟨real, is, rfl⟩, none_⟩ := steps_cons rest
    obtain rfl := steps_nil none_
    exact ⟨early, real, rfl, is, first⟩
  obtain ⟨_, z, rfl, isZ, all⟩ := last all
  obtain ⟨_, q₃, rfl, is₃, all⟩ := last all
  obtain ⟨_, q₂, rfl, is₂, all⟩ := last all
  obtain ⟨_, _, rfl, ⟨q₁, is₁, rfl⟩, none_⟩ := steps_cons all
  obtain rfl := steps_nil none_
  have ethernet_ : s.medium = .Ethernet := by
    obtain ⟨caps, run, medium, _⟩ := asked.device
    obtain rfl := Result.ok_injective (show ok ethernet = ok caps from run)
    exact medium
  obtain ⟨called, read, _, _⟩ := peer_poll isZ
  have call {x : ProgramCall} {q : Step} (is : q.call = x) : (byOldRoute q).call = takenAll x := congrArg takenAll is
  have c₁ := call is₁.said
  have c₂ := call is₂.said
  have c₃ := call is₃.said
  have cZ := call isZ.said
  have k₀ : ∀ g r, Replay o s [] g r → Knows g [] [] [] := fun g r none_ => by
    obtain ⟨rfl, _⟩ := replay_nil none_; exact ⟨rfl, rfl, rfl, rfl⟩
  have k₁ := knows_next k₀ (step := byOldRoute q₁) (by obtain ⟨_, _, _, device⟩ := is₁.device; exact device.1) (.inl (by rw [c₁]; rfl))
  have k₂ := knows_next k₁ (step := byOldRoute q₂) (by obtain ⟨_, _, _, device⟩ := is₂.device; exact device.1) (.inl (by rw [c₂]; rfl))
  have k₃ := knows_next k₂ (step := byOldRoute q₃) (by obtain ⟨_, _, _, device⟩ := is₃.device; exact device.1) (.inl (by rw [c₃]; rfl))
  rw [c₁, c₂, c₃] at k₃
  obtain ⟨g₀, r₀, _, _, _, before, _, _, _, shown, _, _⟩ := Replay.last replay
  have k := k₃ g₀ r₀ before
  have held : heldBy (byOldRoute z).addressing false = [(3221225985, 24)] := by
    have held := shown.settings.addresses false
    rw [cZ] at held
    exact held.trans (k.held.trans asked_here)
  have late : 2000 ≤ (byOldRoute z).now := by
    have clock := shown.clock
    unfold Clocked at clock
    rw [cZ] at clock
    rw [clock]
    exact Int.le_trans (by decide) (Int.le_max_right ..)
  have wrote : (byOldRoute z).wrote = [repliesFar] := by simp only [byOldRoute]; rw [called]
  refine old_route_wrong k.got k.routes held late
    (shown.stations ethernet_ ?_ _ (by rw [wrote]; exact List.mem_singleton.mpr rfl) (by decide) ?_)
  · rw [k.got, show (byOldRoute z).read = [asksFromFar] from read]
    refine List.forall_mem_singleton.mpr ?_
    rintro ⟨_, carries, redirect⟩
    cases asks_carried.symm.trans carries
    exact absurd redirect (by decide +kernel)
  · rw [held]; decide

end

end StackAccept

#print axioms StackAccept.replies_far
#print axioms StackAccept.byOldRoute_refuted
