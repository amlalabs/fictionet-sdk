import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import UdpLayer.Effect.BindAt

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

/-- A fixed wildcard port with an actual nonoverlapping scan writes the
selected row, with the same checked socket and native row writeback. -/
theorem udpSockets_checked_wildcard_fixed_bind
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row bound final : Socket U P}
    {port : U16} {back : Option (Socket U P) → Rows} {answer : ReceivePort}
    (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (read : (checkedRows udp).row before.udp.rows slot = ok (some row))
    (free : UdpLayerSim.Unbound (checkedMem udp) row) (fixed : port ≠ 0#u16)
    (apart : Udp.port_overlaps (checkedMem udp) before.udp ⟨none, port, none⟩ = ok false)
    (write : (checkedRows udp).row_mut before.udp.rows slot = ok (some row, back))
    (bind : Socket.bind (checkedMem udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (checkedMem udp).coreconvertAsMutSelf_MetaSliceMetaInst
      (checkedMem udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (checkedMem udp).coreconvertAsMutSelf_PayloadSliceU8Inst row ⟨none, port, none⟩ = ok (.Bound answer, bound))
    (check : Socket.check_source (checkedMem udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (checkedMem udp).coreconvertAsMutSelf_MetaSliceMetaInst
      (checkedMem udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (checkedMem udp).coreconvertAsMutSelf_PayloadSliceU8Inst (checkedMem udp).AddressListInst
      bound before.udp.source4 before.udp.source6 before.udp.addresses = ok final) :
    sockets.udp_calls.UdpSockets.bind udp before handle ⟨none, port⟩ =
      ok (.Ok (), { before with udp := { before.udp with rows := back (some final) } }) := by
  have run := (UdpLayerSim.bind_at_effect (checkedMem udp) before.udp _ slot
    ⟨none, port, none⟩ (.Bound answer)).mpr
    (.named rfl read free fixed apart (.wrote write bind check))
  exact udpSockets_checked_bind_of_layer_run (endpoint := ⟨none, port⟩) lookup read free.port run

#print axioms udpSockets_checked_wildcard_fixed_bind

end StackGlue.Poll
