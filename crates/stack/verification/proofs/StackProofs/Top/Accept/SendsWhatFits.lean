import StackProofs.Acceptance.SendsWhatFits
import StackProofs.Top.Accept.CallsThrough
import StackProofs.Top.Accept.Final
import StackProofs.Top.Accept.ReadsTcpStatus

/-! # `SendsWhatFits`, of the stack that runs

What the status said still stands when the send comes, for `status` changes nothing. TCP's `write_send_at` takes what fits past the octets
that its own `status` counts (`TcpTop.write_send_at_fills`), and the program reads the two numbers from there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec.HostCalls (tcpNameId)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- What a send takes in the state that a status was read in. -/
private theorem takes_what_fits {before : p.State} {m : PublicModel p} {n : Nat} {s : Settings} {g : Program} {r : Records}
    (stands : StandsWith codeOffsets s n before m g r) {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64)
    {status : sockets.tcp.TcpStatus} (asked : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok status))
    {data : Slice U8} {count : Usize} {next : p.TcpTable}
    (ran : sockets.calls.TcpCallsMutATcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (.Ok count, next)) :
    count.val = min data.length (status.send_capacity.val - status.send_queue.val) := by
  rw [StackEffect.tcp_view_send_slice] at ran
  obtain ⟨_, -, case_⟩ := tcp_send_slice_cases p.storage.tcpLayer ran
  cases case_ with
  | taken row wrote =>
    have rel := tcpRel_of_reached stands.reached stands.records stands.holds
    have wrote := TcpTop.write_send_at_any_mtu wrote s.mtu
    rcases stands.found minted row with ⟨-, unnamed⟩ | ⟨nm, has, rfl, owns⟩
    · exact (TcpTop.write_send_at_unnamed rel unnamed wrote).elim
    obtain ⟨slot, entry, place⟩ := tcpStatus_at asked
    have held := (stands.program.tcps handle).mpr ⟨entry, tcpNamed_of_at minted place⟩
    have memory := stands.memory_known handle held
    obtain ⟨_, row, seen⟩ := tcpStatus_seen stands minted has memory asked
    obtain ⟨_, live, took⟩ := TcpTop.write_send_at_fills rel owns wrote
    have open_ : row.incarnation.state ≠ .Closed := fun closed =>
      nomatch Library.ok_inj (live.symm.trans (TcpTop.status_none seen.at_.rowAt fun _ is _ => Option.some.inj is ▸ closed))
    obtain ⟨_, again, said, -⟩ := TcpTop.status_live seen.at_.rowAt ⟨seen.generation, seen.at_.owned⟩ open_
      (TcpTop.row_wf_of_rel rel seen.at_.rowAt seen.at_.owned).1.sized.2.1
    obtain rfl := Option.some.inj (Library.ok_inj (live.symm.trans again))
    rw [seen.said.send_capacity, seen.said.send_queue open_, ← said.queued, ← memory, Program.memory, has]
    exact took

/-- A call that shows a status read it, and left the sockets as they were. -/
private theorem status_ran {before after : p.State} (call : PublicCall p before after) {handle : sockets.TcpHandle}
    {status : sockets.tcp.TcpStatus} (is : shownBy call = .reads (.tcpStatus handle (.Ok status))) :
    handle.tag ≠ 0#u64 ∧ sockets.tcp.TcpSockets.status p.tcp after.sockets.tcp handle = ok (.Ok status) := by
  cases call with
  | tcpStatus _ minted _ ran => cases is; exact ⟨minted, ran⟩
  | _ => cases is

/-- What stands after the calls `done`: every send so far took what fitted, and a status read last is still the status. -/
private structure FitsKept (held : p.Sockets) (done : List Step) : Prop where
  fits : TakesWhatFits done
  status : ∀ {asked : Step} {handle : sockets.TcpHandle} {status : sockets.tcp.TcpStatus}, [asked] <:+ done →
    asked.call = .reads (.tcpStatus handle (.Ok status)) →
    handle.tag ≠ 0#u64 ∧ sockets.tcp.TcpSockets.status p.tcp held.tcp handle = ok (.Ok status)

/-- One more call. -/
private theorem FitsKept.next {held held' : p.Sockets} {done : List Step} {step : Step} (kept : FitsKept held done)
    (reads : ∀ {handle status}, step.call = .reads (.tcpStatus handle (.Ok status)) →
      handle.tag ≠ 0#u64 ∧ sockets.tcp.TcpSockets.status p.tcp held'.tcp handle = ok (.Ok status))
    (sends : ∀ {handle status data count}, handle.tag ≠ 0#u64 → sockets.tcp.TcpSockets.status p.tcp held.tcp handle = ok (.Ok status) →
      step.call = .tcpSend handle data (.Ok count) → count.val = min data.length (status.send_capacity.val - status.send_queue.val)) :
    FitsKept held' (done ++ [step]) where
  fits := fun {asked sent _ _ _ _} next read sent_ => by
    rcases List.infix_concat_iff.mp next with ⟨front, whole⟩ | before
    · obtain ⟨rfl, last⟩ := List.append_inj' (show (front ++ [asked]) ++ [sent] = done ++ [step] by simpa using whole) rfl
      obtain rfl := List.singleton_inj.mp last
      obtain ⟨minted, ran⟩ := kept.status (List.suffix_append _ _) read
      exact sends minted ran sent_
    · exact kept.fits before read sent_
  status := fun ⟨_, whole⟩ read => by
    obtain rfl := List.singleton_inj.mp (List.append_inj' whole rfl).2
    exact reads read

/-- **On the stack that runs, a send takes what fits in the room that the status showed.** -/
theorem sendsWhatFits : SendsWhatFits fun _ _ _ => RunStepOf := by
  intro p initial start last final calls steps shown
  obtain ⟨s, run⟩ := made_as_run start
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  obtain ⟨_, _, _, listed, kept, -⟩ := calls_through s m.linkLog.length (Holds := fun sockets done _ _ => FitsKept sockets done)
    (fun {_ _ _ _ _ _ _ _ call _ _ _ _ _ _ _ _ _ _ _} _ c _ _ kept => kept.next (fun is => status_ran call (c.ran.shown.said.symm.trans is))
      fun minted asked is => by
        have said := c.ran.shown.said.symm.trans is
        cases call with
        | tcpSendSlice _ _ _ _ _ ran => cases said; exact takes_what_fits c.stood.with_ minted asked ran
        | _ => cases said)
    (fun _ _ _ on _ _ _ kept => kept.next (fun is => by rw [is] at on; cases on) fun _ _ is => by rw [is] at on; cases on)
    calls (done := []) ⟨fun none_ => by simp at none_, fun none_ => by simp at none_⟩ (stands_start start run made reached)
  obtain rfl := ProgramSteps.unique (shows := fun _ _ _ => RunStepOf) (fun _ _ _ _ _ _ => RunStepOf.unique) shown listed
  exact kept.fits

end StackAccept
