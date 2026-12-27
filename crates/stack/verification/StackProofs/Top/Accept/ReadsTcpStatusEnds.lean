import StackProofs.Top.Accept.ReadsTcpStatusRow
import TcpLayer.Top.Calls.RowStatus
import TcpLayer.Top.Calls.Status

/-! # The status of a TCP socket: the two ends of its connection

The field `ends` of `TcpStatusOf` for a socket that names a connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv (endsToPair)
open Classical

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records} {handle : sockets.TcpHandle} {nm : TcpName}
  {entry : sockets.TcpEntry} {row : fictionet_layer_tcp.conn.Conn p.B p.G} {status : sockets.tcp.TcpStatus}

/-- The two endpoints made of a row's ends are the two sockets of its pair. -/
private theorem isEnd_of_ends {ends : fictionet_layer_tcp.conn.Ends} {here there : addresses.Address}
    (made : fictionet_layer_tcp.addresses_of ends.network = ok (here, there)) :
    IsEnd (endsToPair ends).localSocket (some ⟨here, ends.local_port⟩) ∧
      IsEnd (endsToPair ends).remoteSocket (some ⟨there, ends.remote_port⟩) := by
  have port (x : U16) : x.val = (UInt16.ofNat x.val).toNat := by
    rw [UInt16.toNat_ofNat']; exact (Nat.mod_eq_of_lt x.hBounds).symm
  rw [TcpTop.addresses_of_pair made]
  exact ⟨⟨_, rfl, port _, by cases here <;> rfl⟩, ⟨_, rfl, port _, by cases there <;> rfl⟩⟩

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
    have pair : c.pair = endsToPair row.incarnation.ends := by
      have ends := said.ends
      cases is : row.incarnation.state <;> rw [is] at ends <;> first | exact ends | exact absurd is past
    obtain ⟨here, there, made, localEnd, remoteEnd⟩ := seen.said.ends past open_
    rw [pair, localEnd, remoteEnd]
    exact isEnd_of_ends made

#print axioms tcpStatus_ends

end StackAccept
