import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptDrops
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptBind
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptRooms
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicUdpCheckedBindStandingRooms
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows

/-! # The whole slow sync

Native code writes the host's sources, addresses and sizes, checks every source and clears the
deferrals. No datagram leaves its row, and the standing places stay as they are. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {mem : memory.Memory UM U P Rows Addr} {n : Usize} {entries : List BootstrapUdpTracked}

/-- The whole slow sync: the records, the queues and the standing places stay. -/
theorem bootstrapUdp_sync_slow {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (kept : UdpBootstrapKept udp n entries ss.udp)
    (reads : ∀ written, udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok written →
      ∃ a, ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst written a)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    UdpBootstrapKept udp n entries ss'.udp := by
  have laws := storage.rows
  obtain ⟨addrs, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  obtain ⟨a, reads⟩ := reads addrs steps.setAddresses
  obtain ⟨table₁, plain₁⟩ := bootstrapUdp_same laws kept.records kept.plain
    (u' := syncedUdp s ss.udp.udp addrs) rfl rfl
  obtain ⟨table₂, plain₂, _⟩ := bootstrapUdp_check_sources storage table₁ plain₁ reads steps.checkSources
  have last := steps.unblocked s.stack.turn s.stack.turn
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, s.stack.turn⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at last
  obtain ⟨_, _, last⟩ := Library.bind_ok_inv last
  obtain ⟨uLast, clear, last⟩ := Library.bind_ok_inv last
  have is_ : uLast = ss'.udp.udp := by
    simpa only [layer.Pair.mk.injEq] using congrArg layer.Pair.second (Library.ok_inj last)
  subst is_
  obtain ⟨table₃, plain₃⟩ := bootstrapUdp_unblocked storage table₂ plain₂ clear
  exact ⟨table₃, plain₃, kept.rooms.aged entriesLaw (udpSyncSlow_aged storage run)⟩

/-- Bind keeps the standing places: it writes a free row and no entry. -/
theorem bootstrapUdp_bind_kept {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {before after : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (kept : UdpBootstrapKept udp n entries before) {a : AddressLists}
    (reads : ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst before.udp.addresses a) {handle : sockets.UdpHandle}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError}
    (run : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    UdpBootstrapKept udp n entries after := by
  obtain ⟨records, plain⟩ := bootstrapUdp_bind storage kept.records kept.plain reads run
  exact ⟨records, plain, kept.rooms.steady_same (udpSockets_bind_steady storage run)
    (public_udp_checked_bind_keeps_bound_rows (udpRowsOkOfLawful storage.rows) run).1⟩

end StackGlue.Poll
