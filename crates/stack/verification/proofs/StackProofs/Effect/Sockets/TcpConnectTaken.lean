import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Sockets.TcpConnect

/-! # `TcpSockets::connect`, where it is taken

A connect that answers `Ok` made one active OPEN the host named, between the ends chosen, and gave the entry that
name. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_streams.tcp (TcpHostCall TcpName)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory} {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {a b : sockets.tcp.TcpSockets TM TE B G C O} {slot : Usize} {ends : sockets.tcp_calls.Active} {nm : TcpName}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The host gave the name `nm` to the OPEN `call`, asked on some table, and `after` is that table with the host it
left. -/
def TcpNamedBy (tcp : sockets.TcpMemory TM TE B G C O) (call : TcpHostCall) (nm : TcpName) (after : TcpSocks) : Prop :=
  ∃ (asked : TcpSocks) (host : _), after = { asked with host } ∧
    fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst asked.host asked.now call =
      ok (.Named nm, host)

private theorem once_named (run : sockets.tcp_calls.TcpSockets.open_active_once tcp a slot ends = ok (.Ok nm, b)) :
    TcpNamedBy tcp (activeOpen slot ends) nm b := by
  have named {said : fictionet_interface_streams.tcp.TcpHostAnswer} (is : .Ok nm = openAnswer said) :
      said = .Named nm := by
    cases said <;> cases is; rfl
  obtain ⟨said, host, called, ⟨_, _, again⟩ | ⟨-, is, rfl⟩⟩ := tcpSockets_open_active_once_ran run
  · obtain ⟨-, none_, -⟩ | ⟨-, _, _, _, ⟨-, none_, -⟩ | ⟨-, _, _, called, is, rfl⟩⟩ := tcpSockets_open_refused_ran again
    · cases none_
    · cases none_
    · exact ⟨_, _, rfl, named is ▸ called⟩
  · exact ⟨_, _, rfl, named is ▸ called⟩

private theorem EphemeralTries.named {tries : U32} {answer} (tried : EphemeralTries tcp slot a ends tries answer b) :
    answer = .Ok nm → ∃ port, TcpNamedBy tcp (activeOpen slot { ends with «local».port := port }) nm b := by
  induction tried with
  | over => exact nofun
  | last _ _ _ _ opened => rintro rfl; exact ⟨_, once_named opened⟩
  | more _ _ _ _ _ _ rest => exact rest

/-- A connect that is taken. `drawn`: the stack chose the port. -/
theorem tcp_connect_taken {i i' : ifaceOn! lm im} {handle : sockets.TcpHandle} {remote : addresses.Endpoint}
    {endpoint : sockets.ListenEndpoint}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem a handle i remote endpoint = ok (.Ok (), b, i')) :
    ∃ slot source drawn port nm mid, sockets.tcp.TcpSockets.row_of tcp a handle = ok (.Ok slot) ∧
      sockets.tcp_calls.active_ends lm.mem im.mem i.cx i.stack remote endpoint = ok (.Ok (source, drawn)) ∧
      (drawn = false → port = endpoint.port) ∧
      TcpNamedBy tcp (.OpenActive slot source port remote.address remote.port) nm mid ∧
      sockets.tcp.TcpSockets.finish_open tcp mid slot nm { address := none, port := 0#u16 } = ok b := by
  cases tcpSockets_connect_ran run with
  | @asked slot _ source drawn _ port _ _ opened mid _ _ row _ _ chosen port_ _ _ open_ ended =>
    cases opened with
    | Err _ => cases ended.1
    | Ok nm =>
      obtain ⟨first, _, once, ⟨-, rfl, rfl⟩ | ⟨rfl, -, tried⟩⟩ := tcpSockets_open_active_ran open_
      · exact ⟨slot, source, drawn, port, nm, mid, row, chosen,
          fun fixed => (tcpConnectPort_ran port_).elim (·.2.1) fun drew => (nomatch fixed.symm.trans drew.1),
          once_named once, ended.2⟩
      · obtain ⟨port, named⟩ := tried.named rfl
        exact ⟨slot, source, true, port, nm, mid, row, chosen, nofun, named, ended.2⟩

#print axioms tcp_connect_taken

end StackEffect
