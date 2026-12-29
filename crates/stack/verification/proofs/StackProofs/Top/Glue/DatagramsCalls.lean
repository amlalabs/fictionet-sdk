import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.DatagramsWait
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollNetTraceUdpSendWritten
import UdpLayer.Top.Returns
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import StackProofs.Top.Glue.PollPublicUdpGiveUpRoom
import StackProofs.Top.Glue.PollPublicUdpEffect
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFill
import StackProofs.Top.Glue.PublicCallSets
import UdpLayer.Top.PutOffCalls
import UdpLayer.Top.Wake

/-! # The calls on the sockets put no datagram off

`PublicCall.puts_off_none`: a public call that leaves the stack puts no datagram off. One that was put off is the same
after the call, or it is gone. So what holds of every datagram put off still does (`EachPutOff.public_call`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

local notation "udpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation "udpRow" => p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row

private theorem eq_ite_of {α : Type} {f g : Usize → α} {slot : Usize} {new : α} (at_ : f slot = new)
    (others : ∀ i, i ≠ slot → f i = g i) (i : Usize) : f i = if i = slot then new else g i := by
  split
  · next here => exact here ▸ at_
  · exact others i ‹_›

private theorem permitted {ss next : p.Sockets} {handle answer} {n : Usize} (table : TableReads udpMem n ss.udp.udp)
    (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp ss handle = ok (answer, next)) :
    SendsKept udpMem ss.udp.udp next.udp.udp := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap at ran
  obtain ⟨found, -, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err => cases Library.ok_inj ran; exact .of_rows rfl rfl
  | Ok =>
    obtain ⟨⟨permitted, _⟩, permits, ran⟩ := Library.bind_ok_inv ran
    have kept := permit_bootstrap_kept (.of_chain p.storage.udpLayer.metas) (udpRowsOkOfLawful p.storage.udpLayer.rows) table permits
    cases permitted with
    | Err => cases Library.ok_inj ran; exact kept
    | Ok => obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran; cases Library.ok_inj ran; exact kept

private theorem bound {handle endpoint answer} {next : p.Sockets}
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (answer, next)) :
    SendsKept udpMem before.sockets.udp.udp next.udp.udp := by
  have laws := udpRowsOkOfLawful p.storage.udpLayer.rows
  obtain ⟨_, copied, _, copy, bind, rfl⟩ := public_bind_of_run ran
  have checked : SendsKept udpMem before.sockets.udp.udp copied.udp := by
    obtain ⟨_, _, stored, checks, rfl⟩ := copy_to_udp_iff.1 copy.2
    have kept := check_sources_kept (.of_chain p.storage.udpLayer.metas) laws checks
    exact .trans (.of_rows rfl rfl) kept
  cases udpSockets_checked_bind_of_run bind with
  | invalidHandle | missingRow | occupiedRow => exact checked
  | checked _ _ _ _ _ _ _ binds => exact checked.trans (bind_at_kept (.of_chain p.storage.udpLayer.metas) laws binds)

private theorem PublicCall.sends_kept (call : PublicCall p before after) (alone : call.setsStack = false)
    (none_ : ¬ call.AddsUdp) (reached : PublicUdpReached p before.sockets m) : SendsKept udpMem before.sockets.udp.udp after.sockets.udp.udp := by
  have entries := p.storage.udpEntries
  have layer := p.storage.udpLayer
  have laws := udpRowsOkOfLawful layer.rows
  have table := reached.carrier.table
  obtain ⟨_, _, state, -⟩ := reached.aligned
  have same {next : p.UdpTable} (is_ : next.udp = before.sockets.udp.udp) :
      SendsKept udpMem before.sockets.udp.udp next.udp := .of_rows (by rw [is_]) (by rw [is_])
  have closed {next : p.UdpTable} {handle : sockets.UdpHandle} {answer} (minted : handle.tag ≠ 0#u64)
      (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)) :
      SendsKept udpMem before.sockets.udp.udp next.udp := by
    have done := (udpSockets_close_outcome layer.rows entries table minted ran).2
    cases answer with
    | Err _ => exact same (by rw [done.2])
    | Ok _ =>
      obtain ⟨slot, _, _, row, done⟩ := done
      have time : next.udp.deferred_at = before.sockets.udp.udp.deferred_at := by rw [done.fields]
      cases row with
      | none =>
        refine SendsKept.of_reads time fun i => ?_
        by_cases here : i = slot
        · exact here ▸ ((done.rows slot).trans (ite_eq_left rfl)).trans done.priorRow.symm
        · exact (done.rows i).trans (ite_eq_right here)
      | some row =>
        refine .row time done.priorRow done.rows ?_
        unfold udpRowAfterClose
        split
        · exact ⟨.of_tx rfl, fun on => absurd rfl on⟩
        · exact .same rfl rfl
  cases call with
  | addTcp _ _ ran => exact same (congrArg _ (socketSet_add_tcp_keeps_udp ran))
  | removeTcp _ _ _ _ ran => exact same (congrArg _ (socketSet_remove_tcp_keeps_udp ran))
  | releaseTcp _ _ _ _ ran => exact same (congrArg _ (socketSet_release_tcp_keeps_udp ran))
  | accept _ _ _ _ _ ran =>
    obtain ⟨_, _, _, alone⟩ :=
      public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu) p.storage.tcpLayer.rows ran
    exact same (congrArg (·.udp.udp) alone)
  | addUdp => exact (none_ trivial).elim
  | removeUdp _ minted _ _ ran => exact closed minted (socketSet_remove_udp_closes ran).1
  | closeUdp _ minted _ _ ran => exact closed minted (StackEffect.udp_view_close p.udp ▸ ran)
  | bindUdp _ _ _ _ _ ran => exact bound ran
  | setUdpOptions _ _ _ _ _ ran =>
    rw [StackEffect.udp_view_set_options] at ran
    exact same (by rw [(udp_set_options_of_run entries ran).2])
  | takeUdpError _ _ _ _ ran =>
    rw [StackEffect.udp_view_take_error] at ran
    exact same (by rw [(udp_take_error_of_run entries ran).2])
  | giveUpUdpRoom _ _ _ _ ran =>
    rw [StackEffect.udp_view_give_up_room] at ran
    exact same (by rw [(udpSockets_give_up_room_call entries ran).rest])
  | permitBootstrap _ _ _ _ ran => exact permitted state.body.reads ran
  | endBootstrap _ _ _ _ ran =>
    rcases socketSet_end_ipv4_bootstrap_layer ran with ⟨-, -, rfl⟩ | ⟨_, _, -, ends, -, rfl⟩
    · exact .of_rows rfl rfl
    · exact end_bootstrap_kept laws ends
  | udpSendSlice _ _ _ _ answer _ ran =>
    rw [StackEffect.udp_view_send_slice] at ran
    cases answer with
    | Err _ =>
      have rows := (udp_send_slice_refused_of_run layer entries ran).2.1
      exact SendsKept.of_reads (by rw [rows.sameFields]) rows.rowEq
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, _, push, wrote⟩ := udpSockets_send_slice_pushed layer entries ran
      exact .row (by rw [wrote.fields]) wrote.read (eq_ite_of wrote.written wrote.other) (push_kept (.of_chain layer.metas) (.of_chain layer.payload) push)
  | udpSendRoom _ _ _ _ answer _ written ran length =>
    rw [StackEffect.udp_view_send_room] at ran
    have filled := (udpSockets_send_room_call layer entries ran written length).filled length
    rw [← show loanReturned answer written = udpRoomReturned answer written by cases answer <;> rfl] at filled
    intro i new read
    obtain ⟨slot, _, access⟩ := laws.law.agree before.sockets.udp.udp.rows i
    cases slot with
    | none => exact nomatch Library.ok_inj ((filled.none_ i access.row).symm.trans read)
    | some row =>
      obtain ⟨_, wrote, octets⟩ := filled.some_ i row access.row
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans read))
      refine ⟨row, access.row, fun _ _ _ view => ?_, fun on => ⟨by rw [filled.fields], on, fun ⟨_, _, _, view, most, is_⟩ => ?_⟩⟩
      all_goals obtain ⟨_, view, size, -⟩ := octets.octets _ _ _ view
      · exact ⟨_, _, _, view, rfl, size⟩
      · exact ⟨_, ⟨_, _, _, view, most, is_⟩, fun m here => ⟨m, here, rfl, rfl, rfl⟩⟩
  | udpSendWritten _ _ answer _ ran =>
    rw [StackEffect.udp_view_send_written] at ran
    have done := udpSockets_send_written_call layer entries ran
    cases answer with
    | Err _ => have rows := done.refusal_rows; exact SendsKept.of_reads (by rw [rows.sameFields]) rows.rowEq
    | Ok _ =>
      cases done with
      | queued _ _ _ reserve _ wrote _ frame =>
        exact .row (by rw [frame]) wrote.read (eq_ite_of wrote.wrote wrote.other) (reserve_kept (.of_chain layer.metas) (.of_chain layer.payload) reserve)
  | udpRecv _ _ answer _ ran =>
    rw [StackEffect.udp_view_recv] at ran
    have done := native_udp_recv_of_run layer (reached.carrier.rows.readable layer) ran
    cases answer with
    | Err _ =>
      cases done with
      | stale | missing => exact .of_rows rfl rfl
      | empty _ _ access => exact .write laws.law access rfl rfl (.same rfl rfl)
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, _, _, found, _, rfl, _⟩ := done
      exact .write laws.law found.access rfl rfl (.same rfl rfl)
  | udpRecvSlice _ _ _ answer _ _ ran =>
    rw [StackEffect.udp_view_recv_slice] at ran
    have done := native_udp_recv_slice_of_run layer (reached.carrier.rows.readable layer) ran
    cases answer with
    | Err why =>
      cases why with
      | Truncated =>
        obtain ⟨_, _, _, _, _, _, _, _, found, _, rfl⟩ := done
        exact .write laws.law found.access rfl rfl (.same rfl rfl)
      | _ =>
        obtain ⟨_, done⟩ := done
        cases done <;> first
          | exact .of_rows rfl rfl
          | exact .write laws.law (by assumption) rfl rfl (.same rfl rfl)
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, _, _, found, _, rfl, _⟩ := done
      exact .write laws.law found.access rfl rfl (.same rfl rfl)
  | _ => first | exact .of_rows rfl rfl | cases alone

/-- **A call on the sockets** puts no datagram off. -/
theorem PublicCall.puts_off_none (call : PublicCall p before after) (alone : call.setsStack = false)
    (reached : PublicUdpReached p before.sockets m) :
    PutsOffNone udpMem before.sockets.udp.udp after.sockets.udp.udp := by
  cases call with
  | addUdp _ _ ran =>
    have rows := p.storage.udpLayer.rows
    obtain ⟨_, add, _⟩ :=
      socketSet_add_udp_native_exact rows p.storage.udpEntries p.storage.udpGrow reached.carrier.table ran
    obtain ⟨_, added⟩ := add.added rows p.storage.udpEntries
    intro i new read on
    obtain ⟨old, _, was, -⟩ := rows.1 before.sockets.udp.udp.rows i
    cases old with
    | none =>
      rcases added.none_ i was with none_ | ⟨_, _, now, fresh⟩
      · cases Library.ok_inj (read.symm.trans none_)
      · cases Library.ok_inj (read.symm.trans now); exact (on fresh.idle.1).elim
    | some old =>
      obtain ⟨_, now, one⟩ := added.some_ i old was
      cases Library.ok_inj (read.symm.trans now)
      rcases one with rfl | ⟨_, rfl⟩
      · exact ⟨_, was, by rw [added.layer], .same on rfl rfl⟩
      · exact (on rfl).elim
  | _ => exact (PublicCall.sends_kept _ alone id reached).putsOffNone

/-- What holds of every datagram UDP put off does after a call on the sockets: a socket with a datagram still counts. -/
theorem EachPutOff.public_call {Q : stackOn! p.link p.ip → U64 → addresses.Address → addresses.Address → U8 → Prop}
    {a : stackOn! p.link p.ip} {next : PublicModel p} (call : PublicCall p before after) (alone : call.setsStack = false)
    (reached : PublicUdpReached p before.sockets m) (there : PublicUdpReached p after.sockets next)
    (put : EachPutOff p Q a before.sockets) : EachPutOff p Q a after.sockets := by
  intro t
  have kept := PutOffOnly.kept (put t) (call.puts_off_none alone reached)
  refine ⟨kept.timed, fun read on => ?_⟩
  obtain ⟨off, are, holds⟩ := kept.rows read on
  refine ⟨off, are, fun now_ m here => ⟨fun zero => ?_, (holds now_ m here).2⟩⟩
  have table := there.carrier.table
  have few := kept.within read
  rw [table.physically_empty_of_zero_count zero _ _ (udp_row_inside p.storage.udpLayer.rows table.rowCount read) read] at few
  exact on (by scalar_tac)

#print axioms PublicCall.puts_off_none
#print axioms EachPutOff.public_call

end StackGlue.Poll
