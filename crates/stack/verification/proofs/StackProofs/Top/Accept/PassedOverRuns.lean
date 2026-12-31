import StackProofs.Acceptance.WrongQuestions
import StackProofs.Top.Accept.AcceptWaits
import StackProofs.Top.Accept.Final
import StackProofs.Top.Accept.PassedOverWrong
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleReached
import StackProofs.Top.Glue.PollPublicNetAcceptOne
import TcpLayer.Top.Calls.EstablishedEveryReading

/-! # Runs that meet the premises of `PassedOverWrong.lean`

For each refutation there is a program on this stack whose calls lead to a listener as it asks.

* `later_first_run`: a host on a loopback adds two sockets, listens with the first and connects with the second. Four polls carry
  the handshake. The listener has the first socket, whose handshake is done, and the second is another one.
* `left_closed_run`: a program adds a socket. The listener has that socket, which is CLOSED, and `accept` made no call of TCP's
  user yet.

Neither program made its listener with `openListener`: `listener` is the one that holds that one socket, and a program can give it
to `accept` (`ListenerMinted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

/-- A socket in ESTABLISHED waits for no handshake and is not CLOSED, whichever way TCP's record is read. -/
theorem StandsWith.established {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat} {s : Settings} {g : Program}
    {r : Records} (stands : StandsWith codeOffsets s n before m g r) {h : sockets.TcpHandle} (minted : h.tag ≠ 0#u64)
    {status : sockets.tcp.TcpStatus} (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok status))
    (is : status.state = .Established) : ¬ Young codeOffsets s r g h ∧ ¬ TcpStateNow codeOffsets s r g h .Closed := by
  obtain ⟨_, at_, -⟩ := tcpSockets_status_ok_spec ran
  have now := (stands.state_now minted ⟨at_, tcp_status_state at_ ran⟩).2
  cases has : g.nm h with
  | none => rw [TcpStateNow, has, is] at now; cases now
  | some nm =>
    obtain ⟨row, read, owned, state, -⟩ := stands.status_row minted has ran
    have state : row.incarnation.state = .Established := by
      cases st : row.incarnation.state <;> simp_all [tcpSocketState]
    have every {P} (log : ConnectionNow codeOffsets s r nm P) : ∃ c log, P c log ∧ handshakeDone c.agreed log = true ∧
        ended (proj (entries log)) = false ∧ awaitingRstClose (proj (entries log)) = false := by
      obtain ⟨_, c, log, -, reads, now, -, holds⟩ := log
      rw [tcpHost_code, codeOffsets_cookie] at reads
      exact ⟨c, log, holds, TcpTop.established_every_reading (tcpRel_of_reached stands.reached stands.records stands.holds)
        read owned.1 state reads now⟩
    constructor
    · rintro ⟨_, is, young⟩
      cases has.symm.trans is
      obtain ⟨_, _, young, done, -⟩ := every young
      cases young.1.symm.trans done
    · intro closed
      rw [TcpStateNow, has] at closed
      obtain ⟨_, _, closed, done, going, quiet⟩ := every closed
      rcases closed with closed | ⟨waits, -⟩
      · simp only [stateOf, going, phase_synchronized_of_established done] at closed
        split at closed <;> grind
      · cases waits.symm.trans quiet

/-- The listener that has one socket `h`, on the port 80. -/
private def holding (h : sockets.TcpHandle) : sockets.listener.Listening :=
  listenerOfOne (some h) ⟨none, 80#u16⟩ loopbackTcpBuffers listenerOptions

private theorem holding_minted {h : sockets.TcpHandle} (minted : h.tag ≠ 0#u64) : ListenerMinted (holding h) where
  first _ is := Option.some.inj is ▸ minted
  last _ is := Option.some.inj is ▸ minted
  port := (by decide : (80#u16 : U16) ≠ 0#u16)
  hop := (by decide : listenerOptions.hop_limit ≠ some 0#u8)
  buffers := by
    simp only [TcpMisfit, holding, listenerOfOne, loopbackTcpBuffers]
    scalar_tac

/-- Calls from the constructors have steps, a replay of them, and what stands after it. -/
private theorem replay_of {p : PublicProfile} {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) :
    ∃ s n steps g r, MadeAsAsked codeOffsets start s ∧ StepsOf (fun _ _ => StepOf) calls steps ∧ Replay codeOffsets s steps g r ∧
      Stands codeOffsets s n final.ifaceState final.sockets g r := by
  obtain ⟨s, run⟩ := made_as_run start
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  obtain ⟨steps, g, r, listed, replay, stands⟩ := CallReplays.through (callReplays (p := p) s m.linkLog.length)
    (Done := Replay codeOffsets s) (fun step more told tcpNow before => .next before step more told tcpNow) (onOneDevice calls)
    .nil (stands_start start run made reached)
  exact ⟨s, _, steps, g, r, run.asked, (onOneDevice_steps calls listed).mono fun _ _ _ _ step => step.shown, replay, stands⟩

variable (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey)

include sources ports ipv4Ids

theorem later_first_run : ∃ (initial final : Net.State) (start : PublicNetStart Net initial)
    (calls : PublicTrace Net initial final) (s : Settings) (steps : List Step) (g : Program) (now : Records)
    (first later : sockets.TcpHandle) (listener : sockets.listener.Listening),
    MadeAsAsked codeOffsets start s ∧ StepsOf (fun _ _ => StepOf) calls steps ∧ ListenerMinted listener ∧
    Replay codeOffsets s steps g now ∧ first ≠ later ∧ g.socketsOf listener = [first] ∧
    ¬ Young codeOffsets s now g first ∧ ¬ TcpStateNow codeOffsets s now g first .Closed := by
  obtain ⟨iface0, ss, start, o, _, _, _, _, -, facts, -⟩ := full_echoed sources ports ipv4Ids 0#u32 (Array.repeat 32#usize 0#u8)
    80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  obtain ⟨s, _, steps, g, r, asked, listed, replay, _, _, stood⟩ := replay_of start o.calls
  refine ⟨_, _, start, o.calls, s, steps, g, r, o.server, o.client, holding o.server, asked, listed,
    holding_minted o.mintedServer, replay, fun same_ => ?_, rfl, stood.with_.established o.mintedServer o.status facts.accepted⟩
  exact absurd (facts.serverRow.symm.trans ((congrArg (·.row) same_).trans facts.clientRow)) (by decide)

theorem left_closed_run : ∃ (p : PublicProfile) (initial final : p.State) (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) (s : Settings) (steps : List Step) (g : Program) (now : Records)
    (first : sockets.TcpHandle) (listener : sockets.listener.Listening),
    MadeAsAsked codeOffsets start s ∧ StepsOf (fun _ _ => StepOf) calls steps ∧ ListenerMinted listener ∧
    Replay codeOffsets s steps g now ∧ g.socketsOf listener = [first] ∧ first ∈ g.tcps ∧
    TcpStateNow codeOffsets s now g first .Closed ∧ ¬ Young codeOffsets s now g first := by
  obtain ⟨_, _, start, h, minted, add, is⟩ := add_run sources ports ipv4Ids
  obtain ⟨s, _, _, _, _, asked, listed, replay, -⟩ := replay_of start (.cons add (.nil _))
  obtain ⟨_, _, rfl, shown, last⟩ := steps_cons listed
  obtain rfl := steps_nil last
  obtain ⟨_, _, _, _, _, -, rfl, rfl, -, -, tells, -⟩ := Replay.last (steps := []) replay
  obtain ⟨has, none_, -⟩ := added_knows tells (shown.said.trans is)
  refine ⟨_, _, _, start, _, s, _, _, _, h, holding h, asked, listed, holding_minted minted, replay, rfl, has, ?_, ?_⟩
  · simp only [TcpStateNow, Program.after, none_]
  · rintro ⟨_, named, -⟩
    cases none_.symm.trans named

end StackAccept
