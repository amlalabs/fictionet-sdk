import IpLayer.Top.HeaderHop6
import IpLayer.Top.HeaderReplay6
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.PathsWaitStand
import StackProofs.Top.Accept.SourceHeldNow
import StackProofs.Top.Glue.StillPutOff
import TcpLayer.Top.Calls.NothingLeftReset

/-! # At rest on bare IP TCP owes no reset

A reset still owed at rest was put off. On bare IP Link has no lookup to wait for, so IP put it off, and it does that only for an IPv6
source still under test. With no IPv6 address on the interface none is under test. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop StackAcceptJoin
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {t : U64}

/-- A reset that IP puts off has an IPv6 source that the interface shows. -/
private theorem source_shown (reached : PublicReached p state m) {owed : fictionet_layer_tcp.Owed}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (asks : TcpTop.OwedRequest owed request)
    (later : (StackDriven.Prepare.ipTakes p.ip).LayerInst.header state.ifaceState.stack.ip request =
      ok (.Later, state.ifaceState.stack.ip)) : heldBy state.ifaceState.cx.asked true ≠ [] := by
  replace later := (header_ready.mp later).1
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached.ipRel.1
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨_, to_, -⟩ := header_later later
  obtain ⟨source, destination, -⟩ := asks.fields
  rw [to_] at destination
  cases ends : owed.ends.network with
  | V4 => rw [ends] at destination; cases destination
  | V6 =>
    cases from_ : request.source with
    | V4 => rw [from_, ends] at source; cases source
    | V6 =>
      obtain ⟨-, _, here, named⟩ := at_.inv.routed.header_later_source6 reads from_ to_ later
      obtain ⟨_, shown, -⟩ := configured_shown reached reads here named
      exact List.ne_nil_of_mem shown

theorem AtRest.owes_no_reset (rest : AtRest state t.val) (small : t.val < U64.max) (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) (link : LinkStand state m)
    (clock : state.sockets.tcp.host.clock.val ≤ state.ifaceState.stack.last_now.val)
    (paths : PathsWait p state.ifaceState.stack state.sockets) (bare : state.ifaceState.stack.link.medium = .Ip)
    (six : heldBy state.ifaceState.cx.asked true = []) : state.sockets.tcp.host.owed_len = 0#usize := by
  by_contra some_
  obtain ⟨_, selected, -⟩ := reached.wake_in_time table
  obtain ⟨_, _, _, -, -, run, past, -⟩ := rest.layers selected
  have put := TcpTop.owed_put_off run (past.elim (small.trans_eq ·.symm) id) (by scalar_tac)
  obtain ⟨owed, -, since, waits⟩ := (paths _ clock).first p.storage.tcpLayer put.2
    ⟨TcpTop.mask_of_owed put.2, congrArg _ put.1.symm, le_rfl⟩
  have now_ : state.sockets.tcp.host.clock = state.ifaceState.stack.last_now := UScalar.eq_of_val_eq
    (Nat.le_antisymm clock (callTime_eq_val_of_lt_max (rest.clock.trans_lt small) ▸ since))
  obtain ⟨_, asks, later | ⟨_, -, ethernet, -⟩⟩ := (waits now_).2.lacks reached.ipRel.1
    (rest.routes_now reached table link small)
  · exact source_shown reached asks later six
  · cases bare.symm.trans ethernet

#print axioms AtRest.owes_no_reset

end StackAccept
