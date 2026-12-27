import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

private abbrev checkedMem (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

private abbrev checkedRows (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  (checkedMem udp).fictionet_corelayerRowsSelf_RowsSocketInst

theorem udpSockets_checked_bind_not_local {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before : UdpSocks} {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {slot : Usize} {row : Socket U P} {address : addresses.Address}
    (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (read : (checkedRows udp).row before.udp.rows slot = ok (some row))
    (free : row.port = 0#u16)
    (named : endpoint.address = some address)
    (notOwned : Udp.own (checkedMem udp) before.udp address = ok false) :
    sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (.Err .NotLocal, before) := by
  have invalid : Udp.bind_invalid (checkedMem udp) before.udp
      { address := endpoint.address, port := endpoint.port, remote := none } = ok (some .NotLocal) := by
    simp only [Udp.bind_invalid, named, notOwned, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  have run : Udp.bind_at (checkedMem udp) before.udp slot
      { address := endpoint.address, port := endpoint.port, remote := none } =
      ok (.Refused .NotLocal, before.udp) := by
    simp only [Udp.bind_at, invalid, Std.bind_ok]
  exact udpSockets_checked_bind_of_layer_run lookup read free run

theorem udpSockets_checked_bind_in_use {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before : UdpSocks} {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {slot : Usize} {row : Socket U P}
    (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (read : (checkedRows udp).row before.udp.rows slot = ok (some row))
    (free : row.port = 0#u16) (fixed : endpoint.port ≠ 0#u16)
    (localAddress : ∀ address, endpoint.address = some address →
      Udp.own (checkedMem udp) before.udp address = ok true)
    (overlap : Udp.port_overlaps (checkedMem udp) before.udp
      { address := endpoint.address, port := endpoint.port, remote := none } = ok true) :
    sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (.Err .InUse, before) := by
  have invalid : Udp.bind_invalid (checkedMem udp) before.udp
      { address := endpoint.address, port := endpoint.port, remote := none } = ok none := by
    cases named : endpoint.address with
    | none => simp only [Udp.bind_invalid]
    | some address =>
        simp only [Udp.bind_invalid, localAddress address named, Std.bind_ok, ↓reduceIte]
  have run : Udp.bind_at (checkedMem udp) before.udp slot
      { address := endpoint.address, port := endpoint.port, remote := none } =
      ok (.Refused .InUse, before.udp) := by
    have isBound : (row.port != 0#u16) = false := by simp [free]
    dsimp only [checkedRows] at read
    simp only [Udp.bind_at, invalid, Std.bind_ok, read, isBound, Bool.false_eq_true, ↓reduceIte,
      fixed, overlap]
  exact udpSockets_checked_bind_of_layer_run lookup read free run

#print axioms udpSockets_checked_bind_not_local
#print axioms udpSockets_checked_bind_in_use

end StackGlue.Poll
