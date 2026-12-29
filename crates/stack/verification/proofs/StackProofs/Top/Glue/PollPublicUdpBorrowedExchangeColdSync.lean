import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeColdSetup
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangePull
import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources
import StackProofs.Lemmas.StandardMessages

/-! # The word of the loopback's address, on borrowed sockets

Two borrowed UDP sockets that are bound and have sent nothing learn of the configured bare-IP loopback interface
(`192.0.2.1/32`, MTU `1500`): the TCP table takes the device MTU, UDP takes the source, the addresses and the sizes, both
rows' `checked4` go from `.Unchecked` to `.Held`, and the set has the interface's generation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

theorem borrow_cold_sync_sockets_slow
    {s0 iface1 : ifaceOn! lm R0 MB0}
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {stamp : time.Instant}
    (cfg : BareIpLoopbackConfigured arenas s0 iface1 sources ports ipv4Ids stamp)
    {s : AppBorrowSockets} {portA portB : U16}
    (hRows : s.udp.udp.rows =
      mkSlice [borrowedBoundRow portA .Unchecked, borrowedBoundRow portB .Unchecked] (by simp))
    (hConfigGen0 : s.config_gen = 0#u64)
    (hDefAt : s.udp.udp.deferred_at = core.num.U64.MAX)
    (hTcpDef : s.tcp.host.deferred_mask = 0#u8) :
    iface.InterfaceOf.sync_sockets_slow lm.mem borrowTcpSocketsMemory borrowUdpSockMem iface1 s =
      ok (loopbackTold iface1 s
        (mkSlice [borrowedBoundRow portA .Held, borrowedBoundRow portB .Held] (by simp))
        iface1.stack.config_gen) := by
  let rowA := borrowedBoundRow portA .Unchecked
  let rowB := borrowedBoundRow portB .Unchecked
  let rowA' := borrowedBoundRow portA .Held
  let rowB' := borrowedBoundRow portB .Held
  let u2 : AppBorrowUdpState := { s.udp.udp with
    source4 := bareIpLoopbackCidr.address, source6 := 0#u128, addresses := iface1.stack.addresses
    size4_max := 1480#usize, size6_max := 1460#usize }
  let u3 : AppBorrowUdpState := { u2 with rows := mkSlice [rowA', rowB'] (by simp) }
  have hCount2 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.udp.rows = ok 2#usize := by
    rw [hRows]; exact borrow_rows_count2 rowA rowB
  have hChkSources : Udp.check_sources borrowUdpMem u2 = ok u3 := by
    have hSrc4 : source4_of borrowUdpMem.AddressListInst bareIpLoopbackCidr.address
        iface1.stack.addresses = ok bareIpLoopbackCidr.address := by
      unfold source4_of; simp [bareIpLoopbackAddr_ne_zero]
    have hChk (port : U16) :
        Socket.check_source bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
          (borrowedBoundRow port .Unchecked) bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses =
          ok (borrowedBoundRow port .Held) := by
      unfold Socket.check_source
      simp only [concreteEmptySocket, borrow_check_wildcard4_loopback, borrow_check_wildcard6_zero,
        borrow_check_sources_empty concreteEmptyQueue bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses rfl,
        Std.bind_ok]
      rfl
    have hMut0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut u2.rows 0#usize =
        ok (some rowA, fun o => u2.rows.set_opt 0#usize o) := by
      apply borrow_mutable_row { s.udp with udp := u2 } 0#usize rowA
      change s.udp.udp.rows.val[0]? = _; rw [hRows]; simp [mkSlice_val, rowA]
    have hSet0 : u2.rows.set_opt 0#usize (some rowA') = mkSlice [rowA', rowB] (by simp) := by
      change s.udp.udp.rows.set_opt 0#usize (some rowA') = _
      rw [hRows]; exact mkSlice2_set_opt_0 rowA rowB rowA'
    have hMut1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
        (mkSlice [rowA', rowB] (by simp)) 1#usize =
        ok (some rowB, fun o => (mkSlice [rowA', rowB] (by simp)).set_opt 1#usize o) := by
      apply borrow_mutable_row { s.udp with udp := { u2 with rows := mkSlice [rowA', rowB] (by simp) } }
        1#usize rowB
      simp [mkSlice_val]
    have hSet1 : (mkSlice [rowA', rowB] (by simp)).set_opt 1#usize (some rowB') =
        mkSlice [rowA', rowB'] (by simp) := mkSlice2_set_opt_1 rowA' rowB rowB'
    have hL2 : Udp.check_sources_loop borrowUdpMem (mkSlice [rowA', rowB'] (by simp))
        bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses 2#usize 2#usize =
        ok (mkSlice [rowA', rowB'] (by simp)) := by rw [Udp.check_sources_loop]; simp
    have hL1 : Udp.check_sources_loop borrowUdpMem (mkSlice [rowA', rowB] (by simp))
        bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses 2#usize 1#usize =
        ok (mkSlice [rowA', rowB'] (by simp)) := by
      rw [Udp.check_sources_loop, ite_eq_left (by decide : (1#usize : Usize) < 2#usize)]
      exact thenOk hMut1 (thenOk (thenOk (hChk portB) (congrArg ok hSet1))
        (thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) hL2))
    have hL0 : Udp.check_sources_loop borrowUdpMem u2.rows
        bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses 2#usize 0#usize =
        ok (mkSlice [rowA', rowB'] (by simp)) := by
      rw [Udp.check_sources_loop, ite_eq_left (by decide : (0#usize : Usize) < 2#usize)]
      exact thenOk hMut0 (thenOk (thenOk (hChk portA) (congrArg ok hSet0))
        (thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) hL1))
    unfold Udp.check_sources
    have hCnt' : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count u2.rows = ok 2#usize := hCount2
    apply thenOk hSrc4
    apply thenOk hCnt'
    exact thenOk hL0 rfl
  refine sync_sockets_slow_iff.2 ⟨iface1.stack.addresses, u3, false, _,
    { stored := rfl
      checks := by unfold syncedUdp; rw [cfg.sourcesEq, cfg.sizesEq]; exact hChkSources
      flag := by rw [hConfigGen0]; exact borrowed_has_aux_flag_zero
      keeps := cfg.configGenNoAux
      unblocked := ?_ }⟩
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    sockets.udp.UdpSockets.unblock
  simp [hTcpDef, show u3.deferred_at = _ from hDefAt]
  rfl

#print axioms borrow_cold_sync_sockets_slow
end StackGlue.Poll
