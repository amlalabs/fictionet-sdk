import AddressOctets
import StackProofs.Top.Accept.ReadsTcpStatusRow
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Top.Calls.RowStatus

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
  have four (a : U32) : a.bv.toNat = (core.num.U32.from_be_bytes (core.num.U32.to_be_bytes a)).val := by
    rw [AddressOctets.u32_from_to]; rfl
  have six (a : U128) : a.bv.toNat = (core.num.U128.from_be_bytes (core.num.U128.to_be_bytes a)).val := by
    rw [AddressOctets.u128_from_to]; rfl
  cases net : ends.network with
  | V4 a b =>
    rw [net, TcpEffect.addresses_of_v4] at made
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj made
    simp only [endsToPair, net]
    exact ⟨⟨_, rfl, port _, four a⟩, ⟨_, rfl, port _, four b⟩⟩
  | V6 a b =>
    rw [net, TcpEffect.addresses_of_v6] at made
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj made
    simp only [endsToPair, net]
    exact ⟨⟨_, rfl, port _, six a⟩, ⟨_, rfl, port _, six b⟩⟩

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
    obtain ⟨-, -, all⟩ := TcpTop.open_row_reads rel seen.empty seen.at_.rowAt seen.generation open_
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
