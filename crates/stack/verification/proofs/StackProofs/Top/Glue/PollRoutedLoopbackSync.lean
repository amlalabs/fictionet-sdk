import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.TcpPullQuiet
import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollOps
import StackProofs.Top.Glue.PollBareIpLoopbackReceiveFinish
import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: socket synchronization and frame cycle

The slow socket synchronization of the routed loopback on a socket set whose
two UDP rows are equal, unbound and empty, and the frame cycle that follows:
the lower drain moves the IP clock, the idle TCP turn finds nothing and the
poll reports no change. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

private abbrev udpSockMem := vecUdpSocketsMemory .Off
/-- A UDP row of the standard owned socket set. -/
abbrev RoutedUdpRow := fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
  (alloc.vec.Vec U8)

/-- A UDP row after the source check of the routed loopback's synchronization:
unbound, IPv4 source held, IPv6 source unchecked. -/
def routedCheckedRow (x : RoutedUdpRow) : RoutedUdpRow := { x with address := none, checked4 := .Held, checked6 := .Unchecked }

/-- The slow socket synchronization on the routed loopback with two equal
unbound, empty UDP rows: the UDP source, addresses, sizes and checked rows are
installed, the TCP host takes the device MTU, and the generation is copied
with the bootstrap bit clear. -/
theorem routed_sync_rows (ifc : ifaceOn! lm R0 MB0) (ss : AppVecSockets) (x : RoutedUdpRow)
    (hSources : ifc.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (hSizes : ifc.stack.sizes = (1480#usize, 1460#usize))
    (hTcpDef : ss.tcp.host.deferred_mask = 0#u8)
    (hClear : (ss.config_gen &&& 9223372036854775808#u64) = 0#u64)
    (hUdpDef : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (hRows : ss.udp.udp.rows.slice.val = [x, x]) (hxAddr : x.address = none) (hxTx : x.tx.len = 0#usize) :
    ∃ (rows : alloc.vec.Vec RoutedUdpRow) (gen : U64),
      iface.InterfaceOf.sync_sockets_slow lm.mem vecTcpSocketsMemory udpSockMem ifc ss =
        ok { ss with
          tcp := { ss.tcp with
            host := { ss.tcp.host with device_mtu := ifc.cx.device_ip_mtu }
            due_at := 0#u64
            input := true
            touched := true },
          udp := { ss.udp with
            udp := { ss.udp.udp with
              source4 := bareIpLoopbackCidr.address
              source6 := 0#u128
              addresses := ifc.stack.addresses
              size4_max := 1480#usize
              size6_max := 1460#usize
              rows } },
          config_gen := gen } ∧
      facade.aux_gen_set ifc.stack.config_gen false = ok gen ∧
      rows.slice.val = [routedCheckedRow x, routedCheckedRow x] := by
  have checked := bare_ip_loopback_check_empty_send x ifc.stack.addresses hxAddr hxTx
  obtain ⟨rows, gen, run, now_, genCall, _⟩ := bare_ip_loopback_sync_pair ifc ss x x _ _ hSources hSizes hRows hTcpDef
    hUdpDef (tcp_loopback_has_aux_flag_false_of_clear _ hClear) checked checked
  exact ⟨rows, gen, run, genCall, now_⟩

end StackGlue.Poll
