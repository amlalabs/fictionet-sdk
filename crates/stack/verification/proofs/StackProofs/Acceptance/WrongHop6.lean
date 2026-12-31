import StackProofs.Acceptance.WrongHop
import StackProofs.Acceptance.WrongRouter6

/-! # A stack that sends an IPv6 datagram to the wrong router

A program sets the address 2001:db8::1/64 and the two routes of `WrongRouter6.lean`, and sends a datagram to 2001:db8:1::5. The
Neighbor Advertisements of both routers are on their way. `wrongHop6` is the stack that runs, but the one frame of its poll goes
to the station of the router of the other route. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

def here6 : Slice addresses.Cidr := Slice.from [⟨global 0#u8 1#u8, 64#u8⟩] (by scalar_tac)

def beyond6 : sockets.udp.UdpTo := ⟨⟨global 1#u8 5#u8, 53#u16⟩, none⟩

def wrongHop6 (step : Step) : Step :=
  { step with
    call := takenAll step.call
    wrote := match step.call with
      | .poll .. => [datagram6 8#u8]
      | _ => step.wrote }

/-- The IPv6 addresses the program knows of. -/
theorem held6_next {o : Offsets} {s : Settings} {steps : List Step} {step : Step} {held : List (Nat × Nat)}
    (before : ∀ g r, Replay o s steps g r → g.addrs true = held) :
    ∀ g r, Replay o s (steps ++ [step]) g r →
      g.addrs true = match step.call with | .addresses asked true => askedOf asked true | _ => held := by
  intro g r replay
  obtain ⟨g₀, r₀, _, _, _, replay₀, rfl, rfl, _, shown, _, _⟩ := Replay.last replay
  refine (shown.settings.addresses true).trans ?_
  rw [before g₀ r₀ replay₀]
  generalize step.call = c
  cases c <;> rfl

theorem wrongHop6_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed wrongHop6) := by
  intro meets
  obtain ⟨i, ss, old, run, _⟩ := owned_loopback_exchange_runs sources ports ipv4Ids ⟨0#i64⟩ 1#u32 (Std.Array.repeat 32#usize 0#u8)
    (Std.Array.repeat 32#usize 0#u8) 1024#u16 80#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  let dev : PeerState := ⟨[Slice.from (advert false) (by simp [advert]; scalar_tac),
    Slice.from (advert true) (by simp [advert]; scalar_tac)],
    false, none⟩
  obtain ⟨fresh, made, _⟩ := standard_ethernet_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room
    (peer ethernet silent) dev false station old.linkSources old.ports old.ipv4Ids old.now rfl (by decide)
  let start := onNet old dev (some station) made
  let calls₁ : PublicTrace (PeerNet ethernet silent) (atNet (withReceiveLimit fresh 1514#usize) dev ss) _ :=
    .cons (.addUdp (p := PeerNet ethernet silent) _ (.Ok run.handleA) run.added₁ run.addA) (.nil _)
  obtain ⟨taken, set₂, told₂, ran₂⟩ := public_net_calls_return start calls₁ (.setIpAddrs here6) (addressesSet_owned _ _ _)
  let calls₂ := join calls₁ (.cons (.setIpAddrs here6 taken set₂ told₂ ran₂) (.nil _))
  obtain ⟨routed, set₃, ran₃⟩ := public_net_calls_return start calls₂
    (.setRoutes (Slice.from twoRoutes (by simp [twoRoutes]; scalar_tac))) trivial
  let calls₃ := join calls₂ (.cons (.setRoutes _ routed set₃ ran₃) (.nil _))
  obtain ⟨bound, set₄, ran₄⟩ := public_net_calls_return start calls₃ (.bindUdp run.handleA run.mintedA ⟨none, 1024#u16⟩)
    (addressesSet_owned _ _ .Off)
  let calls₄ := join calls₃ (.cons (.bindUdp run.handleA run.mintedA _ bound set₄ ran₄) (.nil _))
  obtain ⟨sent, set₅, ran₅⟩ := public_net_calls_return start calls₄
    (.udpSendSlice run.handleA run.mintedA (Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)) beyond6) trivial
  let calls₅ := join calls₄ (.cons (.udpSendSlice run.handleA run.mintedA _ _ sent set₅ ran₅) (.nil _))
  obtain ⟨said, next, ran⟩ := peer_poll_returns start calls₅ ⟨0#i64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, asked, all, _, _, replay⟩ := meets _ start (join calls₅ (.cons (.poll ⟨0#i64⟩ said next ran) (.nil _)))
  have last {a b c : (PeerNet ethernet silent).State} {x : PublicTrace _ a b} {call : PublicCall _ b c} {steps : List Step}
      (all : StepsOf (changed wrongHop6 _) (join x (.cons call (.nil _))) steps) :
      ∃ early real, steps = early ++ [wrongHop6 real] ∧ StepOf call real ∧ StepsOf (changed wrongHop6 _) x early := by
    obtain ⟨early, _, rfl, first, rest⟩ := steps_join _ _ all
    obtain ⟨_, _, rfl, ⟨real, is, rfl⟩, none_⟩ := steps_cons rest
    obtain rfl := steps_nil none_
    exact ⟨early, real, rfl, is, first⟩
  obtain ⟨_, z, rfl, isZ, all⟩ := last all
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
  have call {x : ProgramCall} {q : Step} (is : q.call = x) : (wrongHop6 q).call = takenAll x := congrArg takenAll is
  have c₁ := call is₁.said
  have c₂ := call is₂.said
  have c₃ := call is₃.said
  have c₄ := call is₄.said
  have c₅ := call is₅.said
  have cZ := call isZ.said
  have k₀ : ∀ g r, Replay o s [] g r → Knows g [] [] [] := fun g r none_ => by
    obtain ⟨rfl, _⟩ := replay_nil none_; exact ⟨rfl, rfl, rfl, rfl⟩
  have k₁ := knows_next k₀ (step := wrongHop6 q₁)
    (by obtain ⟨_, _, _, device⟩ := is₁.device; exact device.1) (.inr (.inl ⟨_, _, c₁⟩))
  have k₂ := knows_next k₁ (step := wrongHop6 q₂)
    (by obtain ⟨_, _, _, device⟩ := is₂.device; exact device.1) (.inl (by rw [c₂]; rfl))
  have k₃ := knows_next k₂ (step := wrongHop6 q₃)
    (by obtain ⟨_, _, _, device⟩ := is₃.device; exact device.1) (.inl (by rw [c₃]; rfl))
  have k₄ := knows_next k₃ (step := wrongHop6 q₄)
    (by obtain ⟨_, _, _, device⟩ := is₄.device; exact device.1) (.inr (.inr (.inl ⟨_, _, c₄⟩)))
  have k₅ := knows_next k₄ (step := wrongHop6 q₅)
    (by obtain ⟨_, _, _, device⟩ := is₅.device; exact device.1) (.inr (.inr (.inr ⟨_, _, _, c₅⟩)))
  have h₀ : ∀ g r, Replay o s [] g r → g.addrs true = [] := fun g r none_ => by
    obtain ⟨rfl, _⟩ := replay_nil none_; rfl
  have h₅ := held6_next (step := wrongHop6 q₅) (held6_next (step := wrongHop6 q₄) (held6_next (step := wrongHop6 q₃)
    (held6_next (step := wrongHop6 q₂) (held6_next (step := wrongHop6 q₁) h₀))))
  rw [c₁, c₂, c₃, c₄, c₅] at k₅ h₅
  obtain ⟨g₀, r₀, _, _, _, before, _, _, _, shown, _, _⟩ := Replay.last replay
  have k := k₅ g₀ r₀ before
  have held : heldBy (wrongHop6 z).addressing true = [(valueOf (global 0#u8 1#u8), 64)] := by
    have held := shown.settings.addresses true
    rw [cZ] at held
    exact held.trans (h₅ g₀ r₀ before)
  have two : TwoRouters g₀ (wrongHop6 z) := ⟨held, k.routes, by rw [k.got]; exact read⟩
  have wrote : (wrongHop6 z).wrote = [datagram6 8#u8] := by simp only [wrongHop6]; rw [called]
  exact wrong_router two [] (shown.stations6 ethernet_ [] _ [] wrote (by decide) (.inr (by decide)) (global 0#u8 1#u8)
    (global 1#u8 5#u8) rfl rfl (by decide) (by decide) (by rw [held]; exact List.mem_singleton.mpr rfl))

end

end StackAccept

#print axioms StackAccept.wrongHop6_refuted
