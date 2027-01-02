import StackProofs.Acceptance.WrongRuns
import StackProofs.Top.Accept.Final
import StackProofs.Top.Accept.PassedOverWrong
import TcpLayer.Top.Calls.EstablishedEveryReading

/-! # What stands after the calls of a run

For the runs that show a premise can be met, or that an answer is refused: the calls have steps and a replay, and a socket
that `status` calls ESTABLISHED is so whichever way TCP's record is read. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- A socket in ESTABLISHED waits for no handshake, is not CLOSED and does not listen, whichever way TCP's record is read. -/
theorem StandsWith.established {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat} {s : Settings} {g : Program}
    {r : Records} (stands : StandsWith codeOffsets s n before m g r) {h : sockets.TcpHandle} (minted : h.tag ≠ 0#u64)
    {status : sockets.tcp.TcpStatus} (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok status))
    (is : status.state = .Established) : ¬ Young codeOffsets s r g h ∧ ¬ TcpStateNow codeOffsets s r g h .Closed ∧
    ¬ TcpStateNow codeOffsets s r g h .Listen := by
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
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, is, young⟩
      cases has.symm.trans is
      obtain ⟨_, _, young, done, -⟩ := every young
      cases young.1.symm.trans done
    all_goals
      intro other
      rw [TcpStateNow, has] at other
      obtain ⟨_, _, other, done, going, quiet⟩ := every other
      rcases other with other | ⟨waits, -⟩
      · simp only [stateOf, going, phase_synchronized_of_established done] at other
        split at other <;> grind
      · cases waits.symm.trans quiet

/-- Calls from the constructors have steps, a replay of them, and what stands after it. -/
theorem replay_of {p : PublicProfile} {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) :
    ∃ s n steps g r, MadeAsAsked codeOffsets start s ∧ StepsOf (fun _ _ => StepOf) calls steps ∧ Replay codeOffsets s steps g r ∧
      Stands codeOffsets s n final.ifaceState final.sockets g r := by
  obtain ⟨s, run⟩ := made_as_run start
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  obtain ⟨steps, g, r, listed, replay, stands⟩ := CallReplays.through (callReplays (p := p) s m.linkLog.length)
    (Done := Replay codeOffsets s) (fun step more told tcpNow before => .next before step more told tcpNow) (onOneDevice calls)
    .nil (stands_start start run made reached)
  exact ⟨s, _, steps, g, r, run.asked, (onOneDevice_steps calls listed).mono fun _ _ _ _ step => step.shown, replay, stands⟩

end StackAccept
