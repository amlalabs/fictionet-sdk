import StackProofs.Top.Accept.KeepsTcpUnopened
import StackProofs.Top.Accept.TcpRowAdded

/-! # The ledger after a call that found no row for a new socket

`StandsWith.keeps_no_row`: the table may have grown, and TCP may have been asked to settle the row for memory that it has
no use for. The ledger stays as it was. It is the step of `add_tcp`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {s : Settings} {n : Nat}
  {m : PublicModel p} {g : Program} {r : Records} {step : Step} {tcpNow : Nat} {steps : List TcpLayerTopJoin.TcpSettleEv}
  {buffers : sockets.layout.TcpBuffers}
  {calls : List (TcpSettleCall × TcpSettleAnswer)}

theorem StandsWith.keeps_no_row {e : sockets.Full} (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p after (m.tcpRan steps calls)) (has : call.TcpCallsOf calls)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Err e, after.sockets))
    (named : tcpAddCalls p.tcp before.sockets.tcp buffers = ok calls) (shown : StepOf call step)
    (tells : TellsOne codeOffsets s r
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g g step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf codeOffsets s after
      (g.after codeOffsets s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  have laws := p.storage.tcpLayer
  have sized := stands.table.seated.sized
  obtain ⟨larger, looked⟩ := StackEffect.add_tcp_refused laws p.storage.tcpMemory p.storage.tcpEntries sized add
  obtain ⟨_, grown, given, -⟩ := looked.took laws p.storage.tcpMemory sized
  obtain ⟨_, _, -, again, -, ran⟩ := looked.calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu) p.storage.tcpMemory
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨host, is⟩ := given.only
  have alone := tcp_add_only add
  rw [is] at alone ran
  have unsettled := stands.unsettled add named
  have table := stands.table_grown grown
  have from_ := stands.tableFrom.grown grown
  have grew : TcpGrewRan p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) before.sockets.tcp calls after.sockets.tcp :=
    ⟨_, _, grown, is ▸ ran⟩
  have quiet {opens : Usize → Prop} : ∀ c ∈ calls, NumbersWithin opens c.1 c.2 := fun c mem => by
    obtain ⟨_, _, rfl⟩ := unsettled c mem
    trivial
  have unread : ∀ who count data answer, (.inl (.ReceiveRead who count, data), answer) ∉ calls := fun _ _ _ _ mem => by
    obtain ⟨_, _, no⟩ := unsettled _ mem
    cases no
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries larger.entries
  refine stands.keeps_tcp has shown tells clock (congrArg (·.udp) alone) (by rw [is]; exact congrArg (·.now) grown.fields)
    (.refl _) (table.reported read (es' := es) ?_ (is ▸ (from_.live stands.holds).heldBut_of ran quiet) rfl
      (fun c mem n setting data asks => ?_)
      (fun _ _ over has => stands.over_after reached grew rfl rfl over has)
      (fun k => stands.shown_after reached grew rfl rfl (k := k) (taken := []) (fun _ _ => quiet)
        fun _ _ => gave_nothing fun _ _ _ _ mem => (unread _ _ _ _ mem).elim)
      fun k e nm named has => is ▸ (table.ahead k e nm named has).ran from_ stands.holds ran (List.prefix_append _ _)
        fun _ _ _ _ mem => (unread _ _ _ _ mem).elim)
  · rw [is]
    exact
      { set := rfl, count := rfl, now := rfl, epoch := rfl, read, length := rfl
        entry := fun j e here => by
          rwa [tcpEntryAfterCalls_of_no_reports j e fun c mem _ up => by
            obtain ⟨_, _, rfl⟩ := unsettled c mem
            cases up] }
  · obtain ⟨_, _, rfl⟩ := unsettled c mem
    cases asks

end StackAccept
