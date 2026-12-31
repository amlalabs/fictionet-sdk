import StackProofs.Acceptance.WrongSends
import StackProofs.Lemmas.SampleRoom

/-! # Stacks that answer a question wrongly

Each is the stack that runs, but for the answers of the calls that only read, or for the time it says
it needs a poll.

* `hidesGroups`: it never says that it is in a group: here, in the one the program joined.
* `hidesAddresses`: it takes addresses, and reads as if it had none.
* `alwaysListens`: every socket is in LISTEN: here, one that never opened a connection.
* `forgetsNagle`: Nagle's algorithm reads as off, though the program never turned it off.
* `neverWakes`: no poll is ever needed: here, with a SYN that waits to go. A program that waits as
  long as it is told never polls again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

def hidesGroups : ProgramCall → ProgramCall
  | .group change _ => .group change true
  | .reads (.group v6 group _) => .reads (.group v6 group false)
  | call => call

def hidesAddresses : ProgramCall → ProgramCall
  | .addresses asked _ => .addresses asked true
  | .reads (.addresses _) => .reads (.addresses [])
  | call => call

def alwaysListens : ProgramCall → ProgramCall
  | .reads (.tcpStatus h (.Ok status)) => .reads (.tcpStatus h (.Ok { status with state := .Listen, is_listening := true }))
  | .reads (.tcpStatus h (.Err e)) => .reads (.tcpStatus h (.Err e))
  | call => call

def forgetsNagle : ProgramCall → ProgramCall
  | .reads (.tcpOptions h (.Ok options)) => .reads (.tcpOptions h (.Ok { options with nagle_enabled := false }))
  | call => call

def neverWakes : ProgramCall → ProgramCall
  | .wakeAt asked _ => .wakeAt asked none
  | .wakeIn asked _ => .wakeIn asked none
  | call => call

/-- A new network on bare IP, over the peer that says nothing, and a socket for it. -/
theorem add_run (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ∃ (initial added : (PeerNet bareIp silent).State) (_ : PublicNetStart _ initial) (h : sockets.TcpHandle)
      (_ : h.tag ≠ 0#u64) (add : PublicCall _ initial added), shownBy add = .tcpAdd loopbackTcpBuffers (.Ok h) := by
  obtain ⟨i, ss, old, run, _⟩ := tcp_loopback_rearmed_runs sources ports ipv4Ids 1#u32
    (Std.Array.repeat 32#usize 0#u8) 80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  obtain ⟨_, made, _⟩ := standard_bare_ip_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room (peer bareIp silent) idle false old.linkSources old.ports old.ipv4Ids
    old.now rfl
  obtain ⟨added, add⟩ := run.adds
  exact ⟨_, _, onNet old idle none made, run.server, run.mintedServer,
    .addTcp (p := PeerNet bareIp silent) _ (.Ok run.server) added add, rfl⟩

/-- What two calls of a new network show, on a stack that answers as `say` makes it. -/
theorem two_calls {say : ProgramCall → ProgramCall} (meets : MeetsRfc (saying say)) {p : PublicProfile} {a b c : p.State}
    (start : PublicNetStart p a) (one : PublicCall p a b) (two : PublicCall p b c) :
    ∃ (o : Offsets) (s : Settings) (x y : Step) (r₁ more₁ more₂ : Records) (told₁ told₂ : Program) (n₁ n₂ : Nat),
      MadeAsAsked o start s ∧
      x.call = say (shownBy one) ∧ y.call = say (shownBy two) ∧
      CallShows o s { limit := s.receiveLimit, now := s.started } told₁ {} more₁ x n₁ ∧
      Tells o s {} more₁ { limit := s.receiveLimit, now := s.started } told₁ x ∧
      CallShows o s (told₁.after o s x r₁ more₁ n₁) told₂ (Records.and {} more₁) more₂ y n₂ ∧
      Tells o s (Records.and {} more₁) more₂ (told₁.after o s x r₁ more₁ n₁) told₂ y := by
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, _, _, replay⟩ := meets p start (.cons one (.cons two (.nil _)))
  obtain ⟨_, _, rfl, ⟨x, isX, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨y, isY, rfl⟩, all₂⟩ := steps_cons all₁
  obtain rfl := steps_nil all₂
  obtain ⟨_, _, _, _, _, before, _, _, _, shown₂, tells₂, _⟩ := Replay.last (steps := [_]) replay
  obtain ⟨_, _, _, _, _, first, rfl, rfl, _, shown₁, tells₁, _⟩ := Replay.last (steps := []) before
  obtain ⟨rfl, rfl⟩ := replay_nil first
  exact ⟨o, s, _, _, _, _, _, _, _, _, _, made, congrArg say isX.said, congrArg say isY.said, shown₁, tells₁, shown₂, tells₂⟩

theorem hidesGroups_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying hidesGroups) := by
  intro meets
  obtain ⟨_, _, start, _⟩ := add_run sources ports ipv4Ids
  obtain ⟨_, _, ran⟩ := public_net_calls_return start (.nil _) (.joinGroup4 3758162177#u32) trivial
  obtain ⟨_, ran'⟩ := public_net_calls_return start (.cons (.joinGroup4 _ _ _ ran) (.nil _)) (.hasGroup4 3758162177#u32) trivial
  obtain ⟨_, _, x, _, _, _, _, _, _, _, _, _, callX, callY, _, tells, shown, _⟩ :=
    two_calls meets start (.joinGroup4 _ _ _ ran) (.hasGroup4 _ _ ran')
  have joins : x.call = .group (.join4 3758162177#u32) true := callX
  obtain rfl := tells.1.2.2 (by rw [joins]; rfl)
  have reads : false = true ↔ _ := shown.reads _ callY
  refine absurd (reads.mpr ?_) (by decide)
  show _ ∈ groupsAfter _ x.call
  rw [joins]
  exact List.mem_cons_self ..

theorem hidesAddresses_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying hidesAddresses) := by
  intro meets
  obtain ⟨_, _, start, _⟩ := add_run sources ports ipv4Ids
  obtain ⟨_, _, _, ran⟩ := public_net_calls_return start (.nil _) (.setIpAddrs hereCidrs) (addressesSet_owned _ _ _)
  obtain ⟨_, ran'⟩ := public_net_calls_return start (.cons (.setIpAddrs _ _ _ _ ran) (.nil _)) .readIpAddrs trivial
  obtain ⟨_, _, x, _, _, _, _, _, _, _, _, _, callX, callY, _, _, shown, _⟩ :=
    two_calls meets start (.setIpAddrs _ _ _ _ ran) (.readIpAddrs _ ran')
  have sets : x.call = .addresses hereCidrs.val true := callX
  have reads : [] = _ := shown.reads _ callY
  simp only [Program.after] at reads
  rw [sets] at reads
  simp [hereCidrs] at reads

/-- What the program knows of the socket it added. -/
theorem added_knows {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step} {h : sockets.TcpHandle}
    {buffers : sockets.layout.TcpBuffers} (tells : Tells o s r more g told step) (call : step.call = .tcpAdd buffers (.Ok h)) :
    h ∈ told.tcps ∧ told.nm h = none ∧ told.options h = newTcpOptions := by
  have tcp := tells.1.1
  rw [call] at tcp
  obtain ⟨_, _, _, _, _, _, rfl⟩ := tcp
  exact ⟨List.mem_cons_self .., by simp [Program.withoutTcp, put], by simp [Program.withoutTcp, put]⟩

theorem alwaysListens_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying alwaysListens) := by
  intro meets
  obtain ⟨_, _, start, h, minted, add, is⟩ := add_run sources ports ipv4Ids
  obtain ⟨answer, ran⟩ := public_net_calls_return start (.cons add (.nil _)) (.tcpStatus h minted) trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, callX, callY, _, tells, shown, _⟩ :=
    two_calls meets start add (.tcpStatus h minted answer ran)
  rw [is] at callX
  obtain ⟨has, none_, _⟩ := added_knows tells callX
  cases answer with
  | Err e => exact (show h ∉ _ from shown.reads (.tcpStatus h (.Err e)) callY) has
  | Ok status =>
    obtain ⟨_, truth⟩ := shown.reads (.tcpStatus h (.Ok { status with state := .Listen, is_listening := true })) callY
    have state := truth.state
    unfold TcpStateNow at state
    rw [show (Program.after _ _ _ _ _ _ _).nm h = none from none_] at state
    cases state

theorem forgetsNagle_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying forgetsNagle) := by
  intro meets
  obtain ⟨_, _, start, h, minted, add, is⟩ := add_run sources ports ipv4Ids
  obtain ⟨answer, ran⟩ := public_net_calls_return start (.cons add (.nil _)) (.tcpOptions h minted) trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, callX, callY, _, tells, shown, _⟩ :=
    two_calls meets start add (.tcpOptions h minted answer ran)
  rw [is] at callX
  obtain ⟨has, _, options⟩ := added_knows tells callX
  cases answer with
  | Err e => exact (show h ∉ _ from shown.reads (.tcpOptions h (.Err e)) callY) has
  | Ok read =>
    obtain ⟨_, same⟩ := shown.reads (.tcpOptions h (.Ok { read with nagle_enabled := false })) callY
    have nagle : false = ((Program.after _ _ _ _ _ _ _).options h).nagle_enabled := same.nagle
    rw [show (Program.after _ _ _ _ _ _ _).options h = _ from options] at nagle
    cases nagle

/-- The program dialled at 0, and asks at once when to poll. The SYN has not gone. -/
theorem neverWakes_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed fun step => { step with call := neverWakes (obliging step.call) }) := by
  intro meets
  obtain ⟨_, _, start, h, _, dial, _, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨due, next, ran⟩ := public_net_calls_return start dial (.pollDelay ⟨0#i64⟩) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start (join dial (.cons (.pollDelay ⟨0#i64⟩ due next ran) (.nil _)))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  have obliges : Obliges fun step => { step with call := neverWakes (obliging step.call) } :=
    { addresses := fun is => by simp only []; rw [is]; rfl
      add := fun is => by simp only []; rw [is]; rfl
      connect := fun is => by simp only []; rw [is]; rfl
      still := fun _ still_ => still_ }
  obtain ⟨bare, _, known⟩ := reads obliges made
  obtain ⟨g₀, r₀, more, _, _, before, rfl, _, _, shown, _, _⟩ := Replay.last replay
  obtain ⟨outward, d, k⟩ := known early before
  have call : neverWakes (obliging b.call) = .wakeIn ⟨0#i64⟩ none := congrArg (neverWakes ∘ obliging) isB.said
  have clock := shown.clock
  unfold Clocked at clock
  simp only [call] at clock
  have now : b.now = 0 := clock.trans k.fresh.now
  have wakes := shown.polled
  unfold PollSays at wakes
  simp only [call, now] at wakes
  rcases wakes.now with no | left
  · cases no
  · have w := k.waiting
    obtain ⟨_, _, _, device⟩ := isB.device
    obtain ⟨back, inside, -⟩ := replay.none_went_inside (d := d) bare.plain
      (List.forall_mem_append.mpr ⟨outward, List.forall_mem_singleton.mpr (.quiet call device.1)⟩) (by rw [w.remote]; rfl)
    rcases (left.syns d (by rw [w.dials]; exact List.mem_singleton.mpr rfl)).1 with ⟨seq, ⟨_, _, _, went, _⟩ | gone, _⟩ | why
    · rw [k.fresh.sent] at went; simp at went
    · exact inside seq gone
    · have held := shown.settings.addresses false
      simp only [call] at held
      exact absurd why (w.no_excuse bare held (by simp) back (by rw [k.now]; decide))

end

end StackAccept

#print axioms StackAccept.hidesGroups_refuted
#print axioms StackAccept.hidesAddresses_refuted
#print axioms StackAccept.alwaysListens_refuted
#print axioms StackAccept.forgetsNagle_refuted
#print axioms StackAccept.neverWakes_refuted
