import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncState
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync

/-! # `InterfaceOf.sync_sockets` as a public call of its own: the statement

The user calls it between two polls. It reads the interface and writes only the
socket set. It has no answer. The generation check picks one of two branches.
The fast one writes nothing. The slow one installs the interface's configuration
and checks every queued source again. Neither pulls: a datagram that no longer fits
stays queued, and a SEND error owed stays owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The literal public call. The interface is passed by shared reference and the
device is not passed, so both are the caller's own after it. -/
structure PublicSyncCall (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : State) : Prop where
  ran : iface.InterfaceOf.sync_sockets tcp udp before.ifaceState before.sockets = ok after.sockets
  ifaceEq : after.ifaceState = before.ifaceState
  devEq : after.dev = before.dev

/-- The TCP sockets a slow sync returned. No TCP report is pulled. -/
structure PublicSyncTcp (tcp : sockets.TcpMemory TM TE B G C O) (s : iface.InterfaceOf R MB)
    (before after : TcpSocks) : Prop where
  /-- The socket side is told to run TCP again at the next poll. -/
  facade : after = { before with host := after.host, due_at := 0#u64, input := true, touched := true }
  called : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    tcp.fictionet_layer_tcpmemoryMemoryInst { before.host with device_mtu := s.cx.device_ip_mtu } = ok after.host
  host : after.host = { before.host with
    rows := after.host.rows, device_mtu := s.cx.device_ip_mtu, deferred_mask := 0#u8
    deferred_at := if before.host.deferred_mask = 0#u8 then before.host.deferred_at else fictionet_layer_tcp.seq.FAR }
  count : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      after.host.rows =
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      before.host.rows
  /-- A row that was told to wait for the layers below owes its output again.
  Every other row is as it was. -/
  rows : ∀ i row', TcpLayerTopInv.SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst after.host i row' ↔
    ∃ row, TcpLayerTopInv.SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst before.host i row ∧
      row' = TcpLayerTopTimersDeferred.walkRow
        ((before.host.deferred_mask &&& fictionet_layer_tcp.DEFERRED_ROWS) != 0#u8) row

/-- The sources, addresses and limits a slow sync installed in the UDP sockets. -/
structure PublicSyncUdp (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : iface.InterfaceOf R MB)
    (before after : UdpSocks) : Prop where
  facade : after = { before with
    udp := after.udp, payload4_max := after.payload4_max, payload6_max := after.payload6_max }
  host : after.udp = { before.udp with
    rows := after.udp.rows, source4 := (udpSyncLive s.stack).s4, source6 := s.stack.sources.2
    addresses := after.udp.addresses, size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2
    deferred_at := core.num.U64.MAX }
  addresses : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst after.udp.addresses
    (addressListsOf s.stack.addresses)
  payload4 : sockets.udp.payload_max s.stack.sizes.1 fictionet_layer_udp.LENGTH4_MAX = ok after.payload4_max
  payload6 : sockets.udp.payload_max s.stack.sizes.2 fictionet_layer_udp.LENGTH6_MAX = ok after.payload6_max

/-- The branch the generation check took, and the whole state after it. The index
is the native answer of the check. -/
inductive PublicSyncBranch (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : State) : Bool → Prop
  /-- The generations agree but for the bootstrap bit of the sockets. Nothing is
  written, whatever the sockets owe. -/
  | fast (tested : facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen = ok false)
      (generation : before.sockets.config_gen &&& ~~~9223372036854775808#u64 = before.ifaceState.stack.config_gen)
      (unchanged : after = before) : PublicSyncBranch tcp udp before after false
  | slow (tested : facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen = ok true)
      (generation : before.sockets.config_gen &&& ~~~9223372036854775808#u64 ≠ before.ifaceState.stack.config_gen)
      (ran : iface.InterfaceOf.sync_sockets_slow tcp udp before.ifaceState before.sockets = ok after.sockets)
      (whole : after = { before with sockets := after.sockets })
      (fields : after.sockets = { before.sockets with
        tcp := after.sockets.tcp, udp := after.sockets.udp, config_gen := after.sockets.config_gen })
      /- The sockets keep their bootstrap bit and take the interface's generation. -/
      (installed : ∃ flag, facade.has_aux_flag before.sockets.config_gen = ok flag ∧
        facade.aux_gen_set before.ifaceState.stack.config_gen flag = ok after.sockets.config_gen)
      (tcpDone : PublicSyncTcp tcp before.ifaceState before.sockets.tcp after.sockets.tcp) :
      PublicSyncBranch tcp udp before after true

/-- What one public sync did while wildcards may wait for lookups. The index is the
history after it: the pull history, the refusal owed and the lookups are the old
ones, and each wildcard has one event for its new check. -/
inductive PublicSyncResolving (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (history : ColdWildcardResolvingHistory)
    (before after : State) : ColdWildcardResolvingHistory → Prop
  | fast (branch : PublicSyncBranch tcp udp before after false) :
      PublicSyncResolving tcp udp c₀ facts₀ n history before after history
  | slow {oldAddrs : UdpEffect.AddressLists}
      (branch : PublicSyncBranch tcp udp before after true)
      (udpDone : PublicSyncUdp udp before.ifaceState before.sockets.udp after.sockets.udp)
      (synced : ColdWildcardResolvingSynced tcp udp before.ifaceState before.sockets after.sockets c₀ facts₀ n
        history oldAddrs) :
      PublicSyncResolving tcp udp c₀ facts₀ n history before after
        (history.next
          ⟨udpSyncEvents before.ifaceState.stack before.sockets.udp.udp oldAddrs, [],
            coldWildcardSyncEvents (udpSyncLive before.ifaceState.stack) history.base.tracked⟩
          (coldWildcardSynced (udpSyncLive before.ifaceState.stack) history.base.tracked) history.base.refusal
          history.lookups [])

/-- The same when no wildcard waits. A SEND error may be owed, with failed
ordinary heads behind it. -/
inductive PublicSyncOrdinary (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (history : ColdWildcardEgressHistory) (before after : State) : ColdWildcardEgressHistory → Prop
  | fast (branch : PublicSyncBranch tcp udp before after false) :
      PublicSyncOrdinary tcp udp history before after history
  | slow {oldAddrs : UdpEffect.AddressLists}
      (branch : PublicSyncBranch tcp udp before after true)
      (udpDone : PublicSyncUdp udp before.ifaceState before.sockets.udp after.sockets.udp)
      (read : ColdWildcardManySyncRead tcp udp before.ifaceState before.sockets after.sockets oldAddrs) :
      PublicSyncOrdinary tcp udp history before after
        (history.next
          ⟨udpSyncEvents before.ifaceState.stack before.sockets.udp.udp oldAddrs, [],
            coldWildcardSyncEvents (udpSyncLive before.ifaceState.stack) history.tracked⟩
          (coldWildcardSynced (udpSyncLive before.ifaceState.stack) history.tracked) history.refusal)

end StackGlue.Poll
