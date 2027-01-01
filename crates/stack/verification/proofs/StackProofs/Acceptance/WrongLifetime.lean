import StackProofs.Acceptance.ListedRouter
import StackProofs.Acceptance.WrongHop6

/-! # A stack that keeps a default router after its lifetime

A program sets the address 2001:db8::1/64 and no route. The router fe80::7 says in a Router Advertisement that it is a default
router for one second. Two seconds later the program's datagram to 2001:db8:1::5 has no router: "Whenever the Lifetime of an entry
in the Default Router List expires, that entry is discarded" (RFC 4861 6.3.5). `lateHop6` is the stack that runs, but its polls
from one second on send the datagram to that router (`lateHop6_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-- The router fe80::7 at 02:00:00:00:00:07 tells every host that it is a default router for one second. -/
def oneSecond : List U8 :=
  [51#u8, 51#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8, 134#u8, 221#u8,
    96#u8, 0#u8, 0#u8, 0#u8, 0#u8, 24#u8, 58#u8, 255#u8,
    254#u8, 128#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8,
    255#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    134#u8, 0#u8, 57#u8, 24#u8, 64#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    1#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8]

theorem oneSecond_alone : NdAlone (oneSecond.map _root_.Link.ofWire) .routerAdvertisement
    ⟨.ra (some 64) false false 1 none none, [.sourceLinkAddr ((oneSecond.drop 72).map _root_.Link.ofWire)]⟩ := by
  constructor <;> decide +kernel

/-- With no route the next hop beyond the link is a listed router. -/
theorem no_route_iff {failed : addresses.Address → Prop} {listed : Nat → Prop} {clock : Int} {hop : Nat} :
    NextHop6 [(valueOf (global 0#u8 1#u8), 64)] [] failed listed clock (global 1#u8 5#u8) hop ↔ listed hop := by
  unfold NextHop6
  rw [ite_eq_right beyond_the_link]
  constructor
  · rintro (⟨before, _, _, no, _⟩ | ⟨_, is⟩)
    · cases before <;> cases no
    · exact is
  · exact fun is => .inr ⟨fun _ no => (List.not_mem_nil no).elim, is⟩

/-! ## The run -/

def lateHop6 (step : Step) : Step :=
  { step with
    call := takenAll step.call
    wrote := match step.call with
      | .poll asked _ => if asked.micros.val < 1000000 then [] else [datagram6 7#u8]
      | _ => step.wrote }

/-- Up to now the program set no route and polled at 0 only, and every frame that came is the advertisement. -/
structure AtOnce (g : Program) : Prop where
  now : g.now ≤ 0
  routes : g.routes = []
  got : ∀ came ∈ g.got, came.1 ≤ 0 ∧ came.2 = oneSecond

def SetsNoRoute : ProgramCall → Prop
  | .poll asked _ => (asked.micros.val : Int) ≤ 0
  | .pollEgress .. | .pollOne .. | .routes .. => False
  | _ => True

variable {o : Offsets} {s : Settings} {steps : List Step} {g told : Program} {r more : Records} {step : Step} {tcpNow : Nat}

theorem Replay.atOnce (replay : Replay o s steps g r) (started : s.started ≤ 0)
    (calm : ∀ step ∈ steps, SetsNoRoute step.call ∧ ∀ frame ∈ step.read, frame = oneSecond) : AtOnce g := by
  induction replay with
  | nil => exact ⟨started, rfl, fun _ no => nomatch no⟩
  | @next steps g r before step more told _ _ shown tells _ ih =>
    have ih := ih fun step mem => calm step (List.mem_append_left _ mem)
    obtain ⟨call, read⟩ := calm step (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have now : step.now ≤ 0 := by
      have clock := shown.clock
      have now := ih.now
      unfold Clocked at clock
      rw [clock]
      generalize step.call = c at call
      cases c <;> first | exact now | exact max_le now call | exact call.elim
    refine ⟨now, ?_, fun came mem => ?_⟩
    · show (match step.call with | .routes asked true => asked | _ => told.routes) = _
      rw [show told.routes = [] from tells.1.routes.trans ih.routes]
      generalize step.call = c at call
      cases c <;> first | rfl | exact call.elim
    · rcases List.mem_append.mp (show came ∈ told.got ++ step.read.map (step.now, ·) from mem) with mem | mem
      · exact ih.got came (tells.1.got ▸ mem)
      · obtain ⟨frame, inside, rfl⟩ := List.mem_map.mp mem
        exact ⟨now, read frame inside⟩

/-- After its lifetime the router is no hop. -/
theorem lifetime_over (before : Replay o s steps g r) (hold : RecordsHold o s (r.and more))
    (shown : CallShows o s g told r more step tcpNow) (once : AtOnce g) (quiet : step.read = []) (late : 2000000 ≤ step.now)
    (held : heldBy step.addressing true = [(valueOf (global 0#u8 1#u8), 64)]) :
    ¬ RightStation6 s g r more step [] (datagram6 7#u8) (global 1#u8 5#u8) := by
  unfold RightStation6
  rw [ite_eq_right (by decide), ite_eq_right (by decide), held, once.routes]
  rintro ⟨hop, _, next⟩
  obtain ⟨came, mem, ip, m, _, _, _, life, _, _, brings, body, _, left_⟩ := (no_route_iff.mp next).advertised before hold shown
  rw [quiet, List.map_nil, List.append_nil] at mem
  obtain ⟨early, is⟩ := once.got came mem
  rw [is] at brings
  obtain rfl := oneSecond_alone.says brings
  cases body
  have now : 2000 ≤ msOf step.now := Nat.le_trans (by unfold msOf; scalar_tac) (msOf_mono late)
  have then_ : msOf came.1 ≤ 0 := msOf_mono early
  omega

theorem lateHop6_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed lateHop6) := by
  intro meets
  obtain ⟨i, ss, old, run, _, begun, _⟩ := owned_loopback_exchange_runs sources ports ipv4Ids ⟨0#u64⟩ 1#u32
    (Std.Array.repeat 32#usize 0#u8) (Std.Array.repeat 32#usize 0#u8) 1024#u16 80#u16 (by decide) (by decide) (by decide)
    hello hello (by decide) (by decide)
  let dev : PeerState := ⟨[Slice.from oneSecond (by simp [oneSecond]; scalar_tac)], false, none⟩
  obtain ⟨fresh, made, _⟩ := standard_ethernet_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room
    (peer ethernet silent) dev false station old.linkSources old.ports old.ipv4Ids old.now rfl (by decide)
  let start := onNet old dev (some station) made
  let calls₁ : PublicTrace (PeerNet ethernet silent) (atNet (withReceiveLimit fresh 1514#usize) dev ss) _ :=
    .cons (.addUdp (p := PeerNet ethernet silent) _ (.Ok run.handleA) run.added₁ run.addA) (.nil _)
  obtain ⟨taken, set₂, told₂, ran₂⟩ := public_net_calls_return start calls₁ (.setIpAddrs here6) (addressesSet_owned _ _ _)
  let calls₂ := join calls₁ (.cons (.setIpAddrs here6 taken set₂ told₂ ran₂) (.nil _))
  obtain ⟨said₃, set₃, ran₃⟩ := peer_poll_returns start calls₂ ⟨0#u64⟩
  let calls₃ := join calls₂ (.cons (.poll ⟨0#u64⟩ said₃ set₃ ran₃) (.nil _))
  obtain ⟨bound, set₄, ran₄⟩ := public_net_calls_return start calls₃ (.bindUdp run.handleA run.mintedA ⟨none, 1024#u16⟩)
    (addressesSet_owned _ _ .Off)
  let calls₄ := join calls₃ (.cons (.bindUdp run.handleA run.mintedA _ bound set₄ ran₄) (.nil _))
  obtain ⟨sent, set₅, ran₅⟩ := public_net_calls_return start calls₄
    (.udpSendSlice run.handleA run.mintedA (Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)) beyond6) trivial
  let calls₅ := join calls₄ (.cons (.udpSendSlice run.handleA run.mintedA _ _ sent set₅ ran₅) (.nil _))
  obtain ⟨said, next, ran⟩ := peer_poll_returns start calls₅ ⟨2000000#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, asked, all, _, _, replay⟩ := meets _ start (join calls₅ (.cons (.poll ⟨2000000#u64⟩ said next ran) (.nil _)))
  have last {a b c : (PeerNet ethernet silent).State} {x : PublicTrace _ a b} {call : PublicCall _ b c} {steps : List Step}
      (all : StepsOf (changed lateHop6 _) (join x (.cons call (.nil _))) steps) :
      ∃ early real, steps = early ++ [lateHop6 real] ∧ StepOf call real ∧ StepsOf (changed lateHop6 _) x early := by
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
  have call {x : ProgramCall} {q : Step} (is : q.call = x) : (lateHop6 q).call = takenAll x := congrArg takenAll is
  have c₁ := call is₁.said
  have c₂ := call is₂.said
  have c₃ := call is₃.said
  have c₄ := call is₄.said
  have c₅ := call is₅.said
  have cZ := call isZ.said
  obtain ⟨-, read₃, -, after₃⟩ := peer_poll is₃
  obtain ⟨called, read, -, -⟩ := peer_poll isZ
  have h₀ : ∀ g r, Replay o s [] g r → g.addrs true = [] := fun g r none_ => by
    obtain ⟨rfl, _⟩ := replay_nil none_; rfl
  have h₅ := held6_next (step := lateHop6 q₅) (held6_next (step := lateHop6 q₄) (held6_next (step := lateHop6 q₃)
    (held6_next (step := lateHop6 q₂) (held6_next (step := lateHop6 q₁) h₀))))
  rw [c₁, c₂, c₃, c₄, c₅] at h₅
  obtain ⟨g₀, r₀, _, _, _, before, _, _, hold, shown, _, _⟩ := Replay.last replay
  have once : AtOnce g₀ := by
    refine before.atOnce (by rw [asked.started]; show (old.now.micros.val : Int) ≤ 0; rw [begun]; decide) ?_
    simp only [List.mem_append, List.mem_singleton]
    rintro _ ((((rfl | rfl) | rfl) | rfl) | rfl)
    · exact ⟨by rw [c₁]; trivial, by obtain ⟨_, _, _, device⟩ := is₁.device; exact device.1 ▸ nofun⟩
    · exact ⟨by rw [c₂]; trivial, by obtain ⟨_, _, _, device⟩ := is₂.device; exact device.1 ▸ nofun⟩
    · exact ⟨by rw [c₃]; exact Int.le_refl 0, by rw [show (lateHop6 q₃).read = [oneSecond] from read₃]; simp⟩
    · exact ⟨by rw [c₄]; trivial, by obtain ⟨_, _, _, device⟩ := is₄.device; exact device.1 ▸ nofun⟩
    · exact ⟨by rw [c₅]; trivial, by obtain ⟨_, _, _, device⟩ := is₅.device; exact device.1 ▸ nofun⟩
  have late : 2000000 ≤ (lateHop6 z).now := by
    have clock := shown.clock
    unfold Clocked at clock
    rw [cZ] at clock
    rw [clock]
    exact Int.le_max_right ..
  have held : heldBy (lateHop6 z).addressing true = [(valueOf (global 0#u8 1#u8), 64)] := by
    have held := shown.settings.addresses true
    rw [cZ] at held
    exact held.trans (h₅ g₀ r₀ before)
  have quiet : (lateHop6 z).read = [] := by
    rw [show set₃.dev = { dev with queue := [] } from after₃.trans (tookAll_silent _ rfl _)] at read
    exact read
  have wrote : (lateHop6 z).wrote = [datagram6 7#u8] := by simp only [lateHop6]; rw [called]; rfl
  exact lifetime_over before hold shown once quiet late held (shown.stations6 ethernet_ [] _ [] wrote (by decide) (.inr (by decide))
    (global 0#u8 1#u8) (global 1#u8 5#u8) rfl rfl (by decide) (by decide) (by rw [held]; exact List.mem_singleton.mpr rfl))

end

end StackAccept

#print axioms StackAccept.lateHop6_refuted
