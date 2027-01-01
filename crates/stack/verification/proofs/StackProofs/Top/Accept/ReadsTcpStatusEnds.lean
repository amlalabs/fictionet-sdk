import StackProofs.Top.Accept.ReadsTcpStatusRow
import TcpLayer.Top.Calls.RowStatus

/-! # The status of a TCP socket: the two ends of its connection

The field `ends` of `TcpStatusOf` for a socket that names a connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Classical

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records} {handle : sockets.TcpHandle} {nm : TcpName}
  {entry : sockets.TcpEntry} {row : fictionet_layer_tcp.conn.Conn p.B p.G} {status : sockets.tcp.TcpStatus}

/-- An address and a port are the endpoint of their socket. -/
private theorem isEnd_socket (address : addresses.Address) (port : U16) :
    IsEnd ⟨tcpToAddr address, .ofNat port.val⟩ (some ⟨address, port⟩) :=
  ⟨_, rfl, (UInt16.toNat_ofNat_of_lt port.hBounds).symm, by cases address <;> rfl⟩

/-- "The local end of the connection, once it has one", and the remote one. -/
theorem tcpStatus_ends (stands : StandsWith codeOffsets s n before m g r)
    (hasNm : g.nm handle = some nm) (seen : TcpSeen p before g handle nm entry row status) :
    if status.state = .Closed ∨ status.state = .Listen then status.«local» = none ∧ status.remote = none
    else ∀ nm, g.nm handle = some nm → ConnectionNow codeOffsets s r nm fun c _ =>
      IsEnd c.pair.localSocket status.«local» ∧ IsEnd c.pair.remoteSocket status.remote := by
  rw [tcpStatus_closed_iff seen.said, tcpStatus_listen_iff seen.said]
  split
  · next none_ => exact seen.said.no_ends none_.symm
  · next past =>
    obtain ⟨open_, past⟩ := not_or.mp past
    intro nm' hasNm'
    obtain rfl := Option.some.inj (hasNm.symm.trans hasNm')
    have rel := tcpRel_of_reached stands.reached stands.records stands.holds
    refine connectionNow_of_log (TcpTop.open_connectionLog rel seen.at_.rowAt seen.generation open_
      fun cs c log reads now _ _ _ _ _ _ => ?_)
    obtain ⟨-, -, all⟩ := TcpTop.open_row_reads rel stands.table.listens seen.at_.rowAt seen.generation open_
    obtain ⟨c', log', now', said⟩ := all cs reads
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
    obtain ⟨here, there, made, localEnd, remoteEnd⟩ := seen.said.ends past open_
    have pair : c.pair = ⟨⟨tcpToAddr here, .ofNat row.incarnation.ends.local_port.val⟩,
        ⟨tcpToAddr there, .ofNat row.incarnation.ends.remote_port.val⟩⟩ := by
      have ends := said.ends
      cases is : row.incarnation.state <;> rw [is] at ends <;> first | exact ends here there made | exact absurd is past
    rw [pair, localEnd, remoteEnd]
    exact ⟨isEnd_socket .., isEnd_socket ..⟩

end StackAccept
