import StackProofs.OnePair.ListenerCall
import StackProofs.OnePair.ListenerAnswers
import StackProofs.Top.Accept.Final
import TcpLayer.Top.Calls.OpenedNames

/-! # Each host of a run has its records

`hosts_on_record`: the first half of the statement on one pair of connections. The calls of one program on its network have the
records that the whole-stack statement gives them, one state after each call (`Trail`, by `calls_through`), and the run of both
programs passes through these states at the calls of this one (`Trail.onRecord`). The reading of TCP's record is the one that the
rules of the records ask for (`reads_of_replay`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Streams (Side)
open TcpProtoSpec.HostForm (HostReads Inc subLog)
open TcpProtoSpec.HostCalls (tcpEndpointConfig toHostLog)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll

variable {o : Offsets} {s : Settings}

/-- The RFC's reading of all that TCP has on record after a replay. -/
theorem reads_of_replay {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r) :
    ∃ cs, HostReads (tcpHost o (s.after r.tcpLog)) s.tcpKey 0 tcpEndpointConfig (toHostLog (TcpLayerTopJoin.project r.tcpLog)) cs
      (s.cookieKey.map o.cookie) := by
  cases replay with
  | nil =>
    show (TcpProtoSpec.HostForm.form _ (tcpHost o s) s.tcpKey 0 tcpEndpointConfig (s.cookieKey.map o.cookie)).Allowed []
    exact TcpProtoSpec.HostForm.form_allowed_nil
  | next _ _ _ _ _ hold => exact hold.crossed.tcp.allowed.1.1.1.imp fun _ => And.left

/-- The calls so far have a trail, and the numbers of its connections stand. -/
private def NumbersHeld {p : PublicProfile} (s : Settings) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (steps : List Step)
    (g : Program) (r : Records) : Prop :=
  ∃ states, Trail codeOffsets s steps states ∧ states[steps.length]? = some (g, r) ∧
    DialsHeld s (TcpTop.DialClock p.tcp.fictionet_layer_tcpmemoryMemoryInst host) steps states r ∧ ListenersHeld s host steps states r

/-- An OPEN is the first event that TCP has on record of its name. -/
def OpensFirst (r : Records) : Prop :=
  ∀ nm k x, (subLog nm (toHostLog (TcpLayerTopJoin.project r.tcpLog)))[k]? = some x → x.ev.isOpen = true → k = 0

/-- **The calls of a made network have a trail**, with the settings that its constructors were given, and the clock numbers
each dial of it and each connection of a listener. -/
theorem trail_of_calls {p : PublicProfile} {initial : p.State} (start : PublicNetStart p initial) {last : p.Iface} {final : p.Sockets}
    {calls : ProgramTrace p initial.ifaceState initial.sockets last final} {steps : List Step}
    (shown : ProgramSteps (fun _ _ _ => RunStepOf) calls steps) :
    ∃ settings states g r, MadeAsAsked codeOffsets start settings ∧ Trail codeOffsets settings steps states ∧
      states[steps.length]? = some (g, r) ∧ OpensFirst r ∧ TcpTop.RecordRules (toHostLog (TcpLayerTopJoin.project r.tcpLog)) ∧
      ClockNumbers settings steps states ∧ ListenerNumbers settings steps states r := by
  obtain ⟨s, run⟩ := made_as_run start
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  have stands := stands_start start run made reached
  have ⟨_, _, first⟩ := stands
  obtain ⟨_, g, r, listed, ⟨states, trail, last, dials, listeners⟩, _, _, stood⟩ :=
    calls_through s m.linkLog.length (Holds := fun sockets => NumbersHeld (p := p) s sockets.tcp.host)
      (fun one c tells placed ⟨_, trail, last, dials, listeners⟩ =>
        have ⟨hold, shows, does⟩ := c.replays one tells placed
        have early := (c.stoodAfter one shows tells placed).tcp_clock
        ⟨_, trail.step last _ _ _ _ hold shows (c.told one tells placed) does, trail.last_state,
          dials.ran trail.length last c tells early, listeners.ran trail last c early⟩)
      (fun {_ _ _ _ _ _ _ call} _ _ _ _ _ _ one stands at_ on device kept ran ⟨_, trail, last, dials, listeners⟩ =>
        ⟨_, trail.step last _ _ _ _ ran.along.hold (ran.shows stands at_ on device kept) (ran.tells on)
            (by simp [(quiet_of_listener on).1]),
          trail.last_state, dials.listener stands call one on ran last trail.length,
          listeners.listener stands call one ran last trail⟩)
      calls ⟨_, .start, rfl, fun _ _ _ _ _ none_ => (nomatch none_), (ListenersHeld.start first :)⟩ stands
  obtain rfl := ProgramSteps.unique (shows := fun _ _ _ => RunStepOf) (fun _ _ _ _ _ _ => RunStepOf.unique) shown listed
  have rel := stood.with_.reached.tcp.1
  rw [← stood.with_.records.tcpLog] at rel
  exact ⟨s, states, g, r, run.asked, trail, last, fun _ _ _ => TcpTop.TcpRel.open_first rel,
    TcpTop.TcpRel.record_rules rel, .of_held dials, listeners.numbers⟩

/-! ## The run of both programs -/

/-- The host that the states of one end's calls give the run: at a call of the other end nothing changes. -/
def hostOf (run : Run) (e : Side) (settings : Settings) (states : List (Program × Records))
    (conns : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)) : Host where
  settings := settings
  before i := states[(callsOf (run.take i) e).length]?.getD ({ limit := settings.receiveLimit, now := settings.started }, {})
  conns := conns

theorem Trail.onRecord {shows : ∀ p, Shows p} {run : Run} {e : Side} {ran : Ran shows (callsOf run e)} {settings : Settings}
    {states : List (Program × Records)} {g : Program} {r : Records} (made : MadeAsAsked o ran.start settings)
    (trail : Trail o settings (callsOf run e) states) (last : states[(callsOf run e).length]? = some (g, r))
    (opens : OpensFirst r) :
    ∃ host, OnRecord o run e ran host ∧ host.settings = settings ∧ (host.before run.length).2 = r ∧
      ∀ i ≤ run.length, states[(callsOf (run.take i) e).length]? = some (host.before i) := by
  have long := trail.length
  have at_ (conns) (i : Nat) : ∃ state, states[(callsOf (run.take i) e).length]? = some state ∧
      (hostOf run e settings states conns).before i = state := by
    obtain ⟨later, whole⟩ := callsOf_take run e i
    have := congrArg List.length whole
    rw [List.length_append] at this
    have inside : (callsOf (run.take i) e).length < states.length := by omega
    exact ⟨_, List.getElem?_eq_getElem inside, by
      show states[(callsOf (run.take i) e).length]?.getD _ = _
      rw [List.getElem?_eq_getElem inside]
      rfl⟩
  have final (conns) : (hostOf run e settings states conns).before run.length = (g, r) := by
    show states[(callsOf (run.take run.length) e).length]?.getD _ = (g, r)
    rw [List.take_length, last]
    rfl
  obtain ⟨cs, reads⟩ := reads_of_replay (trail.replay _ _ last)
  refine ⟨hostOf run e settings states cs, ⟨made, fun i _ => ?_, fun i step turn => ?_, ?_, fun i step turn => ?_, ?_⟩, rfl,
    congrArg Prod.snd (final cs), fun i _ => let ⟨_, is, same⟩ := at_ cs i; same ▸ is⟩
  · obtain ⟨state, is, same⟩ := at_ cs i
    obtain ⟨later, whole⟩ := callsOf_take run e i
    have replay := trail.replay _ _ is
    rw [whole, List.take_left] at replay
    rw [same]
    exact replay
  · obtain ⟨state, is, same⟩ := at_ cs i
    have grown := callsOf_succ turn e
    simp only [↓reduceIte] at grown
    obtain ⟨later, whole⟩ := callsOf_take run e (i + 1)
    obtain ⟨more, told, now, tells, bare, after⟩ := trail.next _ step state
      (by rw [whole, grown, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) is
    rw [same]
    refine ⟨more, told, now, tells, bare, ?_⟩
    show states[(callsOf (run.take (i + 1)) e).length]?.getD _ = _
    rw [grown, List.length_append, List.length_singleton, after]
    rfl
  · rw [Host.tcp, final]
    exact opens
  · have grown : callsOf (run.take (i + 1)) e = callsOf (run.take i) e := by
      simpa [show e.other ≠ e by cases e <;> decide] using callsOf_succ turn e
    show states[(callsOf (run.take (i + 1)) e).length]?.getD _ = states[(callsOf (run.take i) e).length]?.getD _
    rw [grown]
  · rw [Host.tcp, final]
    exact reads

/-- **Each host of a run has records that the whole-stack statement allows for its calls**, and in them the connections that answer
a SYN have their numbers. -/
theorem hosts_on_record {run : Run} (ran : ∀ e, Ran (fun _ _ _ => RunStepOf) (callsOf run e)) (e : Side) :
    ∃ host, OnRecord codeOffsets run e (ran e) host ∧ AnswersNumbered run e host := by
  obtain ⟨_, _, _, _, made, trail, last, opens, rules, _, numbers⟩ := trail_of_calls (ran e).start (ran e).shown
  obtain ⟨host, on, rfl, rfl, before⟩ := trail.onRecord made last opens
  exact ⟨host, on, .of_calls on before numbers rules⟩

end StackAccept.OnePair
