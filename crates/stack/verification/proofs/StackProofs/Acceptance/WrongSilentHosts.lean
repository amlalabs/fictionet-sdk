import StackProofs.Acceptance.AskedOnDevice
import StackProofs.Acceptance.WrongHop
import StackProofs.Lemmas.SampleRoom

/-! # A stack that asks for eight silent hosts for ever, and never for a ninth

On an Ethernet a program with the address 192.0.2.1/24 sends a datagram to 192.0.2.7 and polls once a second. `asksEight` is
the stack that runs, but each poll writes eight ARP requests and nothing else: one for each of 192.0.2.10 to 192.0.2.17, which
never answer. So the eight places of its table are kept by lookups that go on past three requests, and the datagram stays
queued without a request for its own hop. The eight are the choice of the stack itself: the program sends them nothing. That is
where this stack differs from the native run of the planted link, whose program sends to the eight hosts itself. In the fourth
poll no address is left whose lookup may keep a place (`NoRequestYet`, `Asks.no_excuse`), and the stack is refused.
`ninth_lookup.rs` in the tests of `net` has the run of the stack that is right. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-! ## The frames -/

/-- 192.0.2.1 asks who has 192.0.2.`last`. -/
def askFor (last : U8) : List U8 :=
  [255#u8, 255#u8, 255#u8, 255#u8, 255#u8, 255#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 8#u8, 6#u8,
    0#u8, 1#u8, 8#u8, 0#u8, 6#u8, 4#u8, 0#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 192#u8, 0#u8, 2#u8, 1#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 192#u8, 0#u8, 2#u8, last, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

def eight : List (List U8) := [10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8].map askFor

def silent8 : List _root_.Link.Bytes :=
  [[192, 0, 2, 10], [192, 0, 2, 11], [192, 0, 2, 12], [192, 0, 2, 13], [192, 0, 2, 14], [192, 0, 2, 15], [192, 0, 2, 16], [192, 0, 2, 17]]

theorem eight_ask : eight.filterMap asksFor = silent8 := by decide

theorem eight_four : ∀ frame ∈ eight, ForIpv4 (frame.map _root_.Link.ofWire) := by unfold ForIpv4; decide

/-! ## The stack -/

/-- The datagram goes from 192.0.2.1 to port 53 of 192.0.2.7. -/
def ninth : sockets.udp.UdpTo := ⟨⟨there.address, 53#u16⟩, none⟩

def abc : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)

/-- The calls are taken, and the status of the socket has the three octets as queued to send. -/
def stillQueued : ProgramCall → ProgramCall
  | .reads (.udpStatus h (.Ok status)) => .reads (.udpStatus h (.Ok { status with send_queue := 3#usize }))
  | call => takenAll call

def asksEight (step : Step) : Step :=
  { step with
    call := stillQueued step.call
    refused := []
    wrote := match step.call with
      | .poll .. => eight
      | _ => step.wrote }

/-! ## The datagram that waits -/

/-- The one datagram of the program is the one to 192.0.2.7, from the socket `h`. -/
structure OneWaits (g : Program) (r : Records) (h : sockets.UdpHandle) : Prop where
  has : h ∈ g.udps
  one : ∃ sent port, acceptedIn r.udpLog = [sent] ∧ g.port h = some (sent.slot, port) ∧ sent.source = here ∧ sent.to_ = ninth ∧
    sent.data.length = 3

/-- The socket is bound to 192.0.2.1 and has sent nothing. -/
structure Ready (g : Program) (r : Records) (h : sockets.UdpHandle) : Prop where
  has : h ∈ g.udps
  none_ : acceptedIn r.udpLog = []
  bound : g.bound h = some here

theorem interface_sends {s : Settings} {r : Records} {addressing : iface.Addressing} {clock : Nat} {denied : Denied → Prop} {sends : List Datagram}
    {calls : List UdpCall} {g g' : Program} {call : ProgramCall} (on : onInterface call = true)
    (tells : TellsUdp s r addressing clock denied sends calls g g' call) : sends = [] := by
  cases call <;> first | exact tells.1 | cases on

theorem accepted_and (r more : Records) : acceptedIn (r.and more).udpLog = acceptedIn r.udpLog ++ acceptedIn more.udpLog :=
  List.filterMap_append

/-- A call on the interface sends nothing. -/
theorem interface_next {o : Offsets} {s : Settings} {steps : List Step} {step : Step} (on : onInterface step.call = true)
    {g : Program} {r : Records} (replay : Replay o s (steps ++ [step]) g r) :
    ∃ g₀ r₀, Replay o s steps g₀ r₀ ∧ acceptedIn r.udpLog = acceptedIn r₀.udpLog ∧ g.udps = g₀.udps ∧ g.port = g₀.port ∧
      g.bound = g₀.bound := by
  obtain ⟨g₀, r₀, more, told, n, before, rfl, rfl, _, _, tells, _⟩ := Replay.last replay
  obtain rfl := tells.1.2.2 on
  exact ⟨_, r₀, before, by rw [accepted_and, interface_sends on tells.1.2.1, List.append_nil], rfl, rfl, rfl⟩

theorem still_waits {o : Offsets} {s : Settings} {steps : List Step} {step : Step} {h : sockets.UdpHandle}
    (before : ∀ g r, Replay o s steps g r → OneWaits g r h) (on : onInterface step.call = true) :
    ∀ g r, Replay o s (steps ++ [step]) g r → OneWaits g r h := by
  intro g r replay
  obtain ⟨g₀, r₀, replay₀, accepted, udps, port, -⟩ := interface_next on replay
  obtain ⟨has, one⟩ := before g₀ r₀ replay₀
  exact ⟨udps ▸ has, by rw [accepted, port]; exact one⟩

theorem ready {o : Offsets} {s : Settings} {a b c : Step} {h : sockets.UdpHandle}
    {buffers : sockets.layout.UdpBuffers} (add : a.call = .udpAdd buffers (.Ok h))
    (second : onInterface b.call = true) (bind : c.call = .udpBind h ⟨some here, 1024#u16⟩ (.Ok ())) :
    ∀ g r, Replay o s ([a] ++ [b] ++ [c]) g r → Ready g r h := by
  intro g r replay
  obtain ⟨g₂, r₂, m₃, told₃, _, replay₂, rfl, rfl, _, _, tells₃, _⟩ := Replay.last replay
  obtain ⟨g₁, r₁, replay₁, accepted, -⟩ := interface_next (steps := [a]) second replay₂
  obtain ⟨g₀, r₀, m₁, told₁, _, replay₀, rfl, rfl, _, _, tells₁, _⟩ := Replay.last (steps := []) replay₁
  obtain ⟨rfl, rfl⟩ := replay_nil replay₀
  have tells₁ := tells₁.1.2.1
  have tells₃ := tells₃.1.2.1
  rw [add] at tells₁
  rw [bind] at tells₃
  obtain ⟨sends₁, -⟩ := tells₁
  obtain ⟨sends₃, has, -, _, _, -, -, -, -, -, rfl⟩ := tells₃
  refine ⟨has, ?_, by simp [Program.after, put]⟩
  rw [accepted_and, accepted, accepted_and, sends₁, sends₃]
  rfl

theorem waits {o : Offsets} {s : Settings} {steps : List Step} {step : Step} {h : sockets.UdpHandle}
    (before : ∀ g r, Replay o s steps g r → Ready g r h) (send : step.call = .udpSend h abc.val ninth (.Ok ())) :
    ∀ g r, Replay o s (steps ++ [step]) g r → OneWaits g r h := by
  intro g r replay
  obtain ⟨g₀, r₀, more, told, n, replay₀, rfl, rfl, _, _, tells, _⟩ := Replay.last replay
  obtain ⟨has, none_, bound⟩ := before g₀ r₀ replay₀
  have tells := tells.1.2.1
  rw [send] at tells
  obtain ⟨-, rfl, sent, sends, queued⟩ := tells
  refine ⟨has, sent, sent.srcPort, ?_, queued.port, queued.source here ?_, queued.dest, ?_⟩
  · rw [accepted_and, none_, sends]; rfl
  · show (none : Option addresses.Address).orElse (fun _ => g₀.bound h) = some here
    rw [bound]; rfl
  · rw [queued.data]; rfl

/-! ## The next hop -/

theorem here_octets : RfcFormIpReading.ipAddrOf here = [192, 0, 2, 1] := by
  simp only [RfcFormIpReading.ipAddrOf]; decide

theorem there_octets : RfcFormIpReading.ipAddrOf there.address = [192, 0, 2, 7] := by
  simp only [RfcFormIpReading.ipAddrOf]; decide

/-- 192.0.2.7 is on the network of 192.0.2.1/24. -/
theorem there_direct {c₀ : fictionet_layer_ip.Config} {st : IpEvolvedState} (addrs : st.addrs4 = [⟨3221225985#u32, 24#u8⟩]) :
    direct (st.hostConfig c₀) false [192, 0, 2, 1] [192, 0, 2, 7] = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := st
  cases addrs
  rfl

theorem held_one {addressing : iface.Addressing} (held : heldBy addressing false = [(3221225985, 24)]) :
    addressing.v4.val.take addressing.n4.val = [⟨3221225985#u32, 24#u8⟩] := by
  unfold heldBy at held
  rw [ite_eq_right (by decide)] at held
  obtain ⟨c, is, same⟩ := List.map_eq_singleton_iff.mp held
  rw [is]
  obtain ⟨address, long⟩ := c
  simp only [Prod.mk.injEq] at same
  rw [show address = 3221225985#u32 from UScalar.eq_of_val_eq same.1, show long = 24#u8 from UScalar.eq_of_val_eq same.2]

/-- On its record IP holds what the interface shows. -/
theorem addrs_one {s : Settings} {r : Records} {step : Step} {asked : fictionet_core.Time} {said : iface.PollResult}
    (inForce : InForce s r step) (call : step.call = .poll asked said) (held : heldBy step.addressing false = [(3221225985, 24)])
    {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) r.ipLog st) : st.addrs4 = [⟨3221225985#u32, 24#u8⟩] := by
  obtain ⟨set, ran, is⟩ := inForce.settings
  rw [call] at is
  rw [run_addresses (runs_any_start run.runs), ← run_addresses (runs_any_start ran.runs), is.1, held_one held]

/-- So 192.0.2.1 is an address it holds. -/
theorem here_held {s : Settings} {r : Records} {step : Step} {asked : fictionet_core.Time} {said : iface.PollResult}
    (inForce : InForce s r step) (call : step.call = .poll asked said) (held : heldBy step.addressing false = [(3221225985, 24)]) :
    ¬ NotHeld s r [192, 0, 2, 1] := by
  rintro ⟨st, run, no⟩
  have addrs := addrs_one inForce call held run
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := st
  cases addrs
  cases no

/-- A packet from 192.0.2.1 to 192.0.2.7 goes to 192.0.2.7 first. -/
theorem straight_there {s : Settings} {r : Records} {step : Step} {asked : fictionet_core.Time} {said : iface.PollResult}
    (inForce : InForce s r step) (call : step.call = .poll asked said) (held : heldBy step.addressing false = [(3221225985, 24)])
    {now : Nat} {hop : List UInt8} (goes : GoesTo s r now (pathOf [192, 0, 2, 1] [192, 0, 2, 7] 0) hop) : hop = [192, 0, 2, 7] := by
  obtain ⟨st, run, -, goes⟩ := goes
  have direct_ := there_direct (c₀ := s.ip) (addrs_one inForce call held run)
  generalize is : pathOf [192, 0, 2, 1] [192, 0, 2, 7] 0 = path at goes
  cases goes with
  | onLink => rw [← is]; rfl
  | cached _ remote | static4 _ _ remote | byDefault _ remote => subst is; exact absurd (direct_.symm.trans remote) (by decide)
  | static6 _ v6 => subst is; cases v6

/-! ## The run -/

theorem asksEight_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) : ¬ MeetsRfc (changed asksEight) := by
  intro meets
  obtain ⟨i, ss, old, run, _, begun, _⟩ := owned_loopback_exchange_runs sources ports ipv4Ids ⟨0#u64⟩ 1#u32
    (Std.Array.repeat 32#usize 0#u8) (Std.Array.repeat 32#usize 0#u8) 1024#u16 80#u16 (by decide) (by decide) (by decide)
    hello hello (by decide) (by decide)
  let dev : PeerState := ⟨[], false, none⟩
  obtain ⟨fresh, made, _⟩ := standard_ethernet_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room (peer ethernet silent) dev false station old.linkSources
    old.ports old.ipv4Ids old.now rfl (by decide)
  let start := onNet old dev (some station) made
  let calls₁ : PublicTrace (PeerNet ethernet silent) (atNet (withReceiveLimit fresh 1514#usize) dev ss) _ :=
    .cons (.addUdp (p := PeerNet ethernet silent) _ (.Ok run.handleA) run.added₁ run.addA) (.nil _)
  obtain ⟨taken, set, told, ranSet⟩ := public_net_calls_return start calls₁ (.setIpAddrs hereCidrs) (addressesSet_owned _ _ _)
  let calls₂ := join calls₁ (.cons (.setIpAddrs hereCidrs taken set told ranSet) (.nil _))
  obtain ⟨bound, set₃, ran₃⟩ := public_net_calls_return start calls₂ (.bindUdp run.handleA run.mintedA ⟨some here, 1024#u16⟩)
    (addressesSet_owned _ _ .Off)
  let calls₃ := join calls₂ (.cons (.bindUdp run.handleA run.mintedA _ bound set₃ ran₃) (.nil _))
  obtain ⟨sent, set₄, ran₄⟩ := public_net_calls_return start calls₃ (.udpSendSlice run.handleA run.mintedA abc ninth) trivial
  let calls₄ := join calls₃ (.cons (.udpSendSlice run.handleA run.mintedA _ _ sent set₄ ran₄) (.nil _))
  obtain ⟨said₅, set₅, ran₅⟩ := peer_poll_returns start calls₄ ⟨0#u64⟩
  let calls₅ := join calls₄ (.cons (.poll ⟨0#u64⟩ said₅ set₅ ran₅) (.nil _))
  obtain ⟨said₆, set₆, ran₆⟩ := peer_poll_returns start calls₅ ⟨1000000#u64⟩
  let calls₆ := join calls₅ (.cons (.poll ⟨1000000#u64⟩ said₆ set₆ ran₆) (.nil _))
  obtain ⟨said₇, set₇, ran₇⟩ := peer_poll_returns start calls₆ ⟨2000000#u64⟩
  let calls₇ := join calls₆ (.cons (.poll ⟨2000000#u64⟩ said₇ set₇ ran₇) (.nil _))
  obtain ⟨said₈, set₈, ran₈⟩ := peer_poll_returns start calls₇ ⟨3000000#u64⟩
  let calls₈ := join calls₇ (.cons (.poll ⟨3000000#u64⟩ said₈ set₈ ran₈) (.nil _))
  obtain ⟨status, ran₉⟩ := public_net_calls_return start calls₈ (.udpStatus run.handleA run.mintedA) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, asked, all, _, _, replay⟩ := meets _ start
    (join calls₈ (.cons (.udpStatus run.handleA run.mintedA status ran₉) (.nil _)))
  have last {a b c : (PeerNet ethernet silent).State} {x : PublicTrace _ a b} {call : PublicCall _ b c} {steps : List Step}
      (all : StepsOf (changed asksEight _) (join x (.cons call (.nil _))) steps) :
      ∃ early real, steps = early ++ [asksEight real] ∧ StepOf call real ∧ StepsOf (changed asksEight _) x early := by
    obtain ⟨early, _, rfl, first, rest⟩ := steps_join _ _ all
    obtain ⟨_, _, rfl, ⟨real, is, rfl⟩, none_⟩ := steps_cons rest
    obtain rfl := steps_nil none_
    exact ⟨early, real, rfl, is, first⟩
  obtain ⟨_, q₉, rfl, is₉, all⟩ := last all
  obtain ⟨_, q₈, rfl, is₈, all⟩ := last all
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
  obtain ⟨_, _, link, -⟩ := asked.link
  rw [ethernet_] at link
  have call {x : ProgramCall} {q : Step} (is : q.call = x) : (asksEight q).call = stillQueued x := congrArg stillQueued is
  have c₁ := call is₁.said
  have c₂ := call is₂.said
  have c₃ := call is₃.said
  have c₄ := call is₄.said
  have c₅ := call is₅.said
  have c₆ := call is₆.said
  have c₇ := call is₇.said
  have c₈ := call is₈.said
  have c₉ := call is₉.said
  have idle {q : Step} (wrote : q.wrote = []) (no : ∀ t a, q.call ≠ .poll t a) : (asksEight q).wrote = [] := by
    unfold asksEight
    dsimp only
    split
    · exact absurd (by assumption) (no _ _)
    · exact wrote
  have w₁ := idle (q := q₁) (by obtain ⟨_, _, _, device⟩ := is₁.device; exact device.2.2) (by rw [is₁.said]; intro _ _ no; cases no)
  have w₂ := idle (q := q₂) (by obtain ⟨_, _, _, device⟩ := is₂.device; exact device.2.2) (by rw [is₂.said]; intro _ _ no; cases no)
  have w₃ := idle (q := q₃) (by obtain ⟨_, _, _, device⟩ := is₃.device; exact device.2.2) (by rw [is₃.said]; intro _ _ no; cases no)
  have w₄ := idle (q := q₄) (by obtain ⟨_, _, _, device⟩ := is₄.device; exact device.2.2) (by rw [is₄.said]; intro _ _ no; cases no)
  have asking {q : Step} {t : fictionet_core.Time} {a : iface.PollResult} (is : q.call = .poll t a) : (asksEight q).wrote = eight := by
    simp only [asksEight]; rw [is]
  have w₅ := asking is₅.said
  have w₆ := asking is₆.said
  have w₇ := asking is₇.said
  have w₈ := asking is₈.said
  have empty {before next : (PeerNet ethernet silent).State} {t said ran} {q : Step}
      (is : StepOf (p := PeerNet ethernet silent) (.poll (before := before) t said next ran) q) (same : before.dev = dev) :
      q.read = [] ∧ next.dev = dev := by
    obtain ⟨-, read, -, after⟩ := peer_poll is
    rw [same] at read after
    exact ⟨read, after.trans (tookAll_silent dev rfl _)⟩
  have e₅ := empty is₅ rfl
  have e₆ := empty is₆ e₅.2
  have e₇ := empty is₇ e₆.2
  have e₈ := empty is₈ e₇.2
  have each : ∀ step ∈ [asksEight q₁] ++ [asksEight q₂] ++ [asksEight q₃] ++ [asksEight q₄] ++ [asksEight q₅] ++ [asksEight q₆] ++
      [asksEight q₇] ++ [asksEight q₈], step.read = [] ∧ step.refused = [] ∧ Calm step.call := by
    simp only [List.mem_append, List.mem_singleton]
    rintro _ (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact ⟨by obtain ⟨_, _, _, device⟩ := is₁.device; exact device.1, rfl, by rw [c₁]; trivial⟩
    · exact ⟨by obtain ⟨_, _, _, device⟩ := is₂.device; exact device.1, rfl, by rw [c₂]; exact asked_here⟩
    · exact ⟨by obtain ⟨_, _, _, device⟩ := is₃.device; exact device.1, rfl, by rw [c₃]; trivial⟩
    · exact ⟨by obtain ⟨_, _, _, device⟩ := is₄.device; exact device.1, rfl, by rw [c₄]; trivial⟩
    · exact ⟨e₅.1, rfl, by rw [c₅]; show (0#u64 : U64).val ≤ 3000000; decide⟩
    · exact ⟨e₆.1, rfl, by rw [c₆]; show (1000000#u64 : U64).val ≤ 3000000; decide⟩
    · exact ⟨e₇.1, rfl, by rw [c₇]; show (2000000#u64 : U64).val ≤ 3000000; decide⟩
    · exact ⟨e₈.1, rfl, by rw [c₈]; show (3000000#u64 : U64).val ≤ 3000000; decide⟩
  have outward : ∀ step ∈ [asksEight q₁] ++ [asksEight q₂] ++ [asksEight q₃] ++ [asksEight q₄] ++ [asksEight q₅] ++ [asksEight q₆]
      ++
      [asksEight q₇] ++ [asksEight q₈], Outward s.medium step := by
    refine fun step inside => ⟨?_, by rw [(each step inside).1]; nofun⟩
    simp only [List.mem_append, List.mem_singleton] at inside
    rcases inside with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · rw [c₁]; trivial
    · rw [c₂]; exact here_only
    · rw [c₃]; trivial
    · rw [c₄]; exact ⟨rfl, by decide⟩
    · rw [c₅]; trivial
    · rw [c₆]; trivial
    · rw [c₇]; trivial
    · rw [c₈]; trivial
  -- The datagram waits still.
  have waits₄ := waits (o := o) (s := s) (ready c₁ (by rw [c₂]; rfl) c₃) c₄
  have waits₈ := still_waits (still_waits (still_waits (still_waits waits₄ (by rw [c₅]; rfl)) (by rw [c₆]; rfl)) (by rw [c₇]; rfl))
    (by rw [c₈]; rfl)
  obtain ⟨g₈, r₈, m₉, _, _, replay₈, _, _, _, shown₉, tells₉, _⟩ := Replay.last replay
  obtain ⟨has, sent, port, accepted, at_, source, dest, long⟩ := waits₈ g₈ r₈ replay₈
  have first : waiting r₈ sent.slot = [(0, sent)] := by
    have queued : 3 = ((waiting (r₈.and m₉) sent.slot).map fun x => x.2.options.length + x.2.data.length).sum := by
      cases status with
      | Ok status => exact (shown₉.reads _ c₉).2.queued _ _ at_
      | Err => exact absurd has (shown₉.reads _ c₉)
    have same : acceptedIn (r₈.and m₉).udpLog = [sent] := by
      rw [accepted_and, interface_sends (by rw [c₉]; cases status <;> rfl) tells₉.1.2.1, accepted]; rfl
    have unended : 0 ∉ r₈.ended.map Prod.fst := by
      intro no
      have no : 0 ∈ (r₈.and m₉).ended.map Prod.fst := by
        show 0 ∈ (r₈.ended ++ m₉.ended).map Prod.fst
        rw [List.map_append]; exact List.mem_append_left _ no
      unfold waiting at queued
      rw [same] at queued
      rw [List.filter_eq_nil_iff.mpr (by simpa using no)] at queued
      cases queued
    unfold waiting
    rw [accepted]
    exact List.filter_eq_self.mpr (by simpa using unended)
  -- The fourth poll.
  have steady := replay₈.steady (by rw [asked.started]; show (old.now.micros.val : Int) ≤ 3000000; rw [begun]; decide)
    fun step mem => (each step mem).2.2
  have wrote : g₈.sent.map Prod.snd = eight ++ eight ++ eight ++ eight := by
    rw [replay₈.went.2]; simp [w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈]
  have asks {x : LinkHost} (runs : Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) r₈.linkLog x) :
      Asks x (silent8 ++ silent8 ++ silent8 ++ silent8) := by
    have all : (g₈.sent.map Prod.snd).filterMap asksFor = silent8 ++ silent8 ++ silent8 ++ silent8 := by
      rw [wrote]; simp only [List.filterMap_append, eight_ask]
    rw [← all]
    refine replay₈.asks (by simp) steady (by rw [link]; rfl) (by rw [link]; rfl) (fun step mem => (each step mem).1)
      (fun step mem => (each step mem).2.1) (fun frame mem _ => eight_four frame ?_) (by rw [all]; decide) runs
    rw [wrote] at mem
    simpa using mem
  have held {a : Step} {early : List Step} (before : ∀ g r, Replay o s early g r → g.addrs false = [(3221225985, 24)])
      (no : ∀ asked, a.call ≠ .addresses asked true) : ∀ g r, Replay o s (early ++ [a]) g r → g.addrs false = [(3221225985, 24)] := by
    intro g r replay
    obtain ⟨g₀, r₀, _, _, _, replay₀, rfl, rfl, _, shown, _, _⟩ := Replay.last replay
    refine (shown.settings.addresses false).trans ?_
    rw [before g₀ r₀ replay₀]
    split
    · exact absurd (by assumption) (no _)
    · rfl
  have held₂ : ∀ g r, Replay o s ([asksEight q₁] ++ [asksEight q₂]) g r → g.addrs false = [(3221225985, 24)] := by
    intro g r replay
    obtain ⟨_, _, _, _, _, _, rfl, rfl, _, shown, _, _⟩ := Replay.last replay
    have given := shown.settings.addresses false
    rw [c₂] at given
    exact given.trans asked_here
  have held₈ := held (held (held (held (held (held held₂ (by rw [c₃]; intro _ no; cases no))
    (by rw [c₄]; intro _ no; cases no)) (by rw [c₅]; intro _ no; cases no)) (by rw [c₆]; intro _ no; cases no))
    (by rw [c₇]; intro _ no; cases no)) (by rw [c₈]; intro _ no; cases no) g₈ r₈ replay₈
  have early := steady.now
  obtain ⟨g₇, r₇, m₈, _, _, replay₇, rfl, rfl, _, shown₈, _, does⟩ := Replay.last replay₈
  have early : msOf (asksEight q₈).now ≤ 3000 := by
    have early : (asksEight q₈).now ≤ 3000000 := early
    unfold msOf; omega
  have left := (does (by rw [c₈]; rfl)).left.datagrams sent.slot (0, sent) [] first
  dsimp only at left
  rw [source, dest, show ninth.remote.address = there.address from rfl, there_octets] at left
  rcases left with ⟨from_, from_here, hop, goes, why⟩ | no | ⟨no, _⟩ | ⟨no, _⟩ | ⟨_, no, _⟩
  · rw [GoesFrom, source, ite_eq_right (fun zero => absurd zero.1 (by unfold Unspecified; decide))] at from_here
    rw [from_here, here_octets] at goes
    obtain rfl := straight_there shown₈.inForce c₈ held₈ goes
    have fine {x : LinkHost} (asks : Asks x (silent8 ++ silent8 ++ silent8 ++ silent8)) :=
      asks.no_excuse (all := silent8) (msOf (asksEight q₈).now) early asked.has_places (by decide) (by decide) (hop := [192, 0, 2, 7]) (by decide)
    have short (a : _root_.Link.Nd.Ip6) : a.toList ≠ [192, 0, 2, 7] := fun is => by
      have := congrArg List.length is
      simp at this
    rcases why with ⟨x, runs, ⟨at_, asked⟩ | ⟨a, _, is, _⟩⟩ | ⟨_, x, runs, _, some_⟩ | ⟨_, _, _, ⟨a, is, _⟩ | ⟨a, is, _⟩⟩
    · exact (fine (asks runs)).1 at_ asked
    · exact short a is
    · exact (fine (asks runs)).2 some_
    · exact short a is
    · exact short a is
  · exact no.elim (absurd rfl) (not_full (replay₈.none_sent_inside (made_plain asked) outward))
  · cases no
  · cases no
  · rw [source, here_octets] at no
    exact here_held shown₈.inForce c₈ held₈ no

end

end StackAccept

#print axioms StackAccept.asksEight_refuted
