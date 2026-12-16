import StackProofs.Top.Glue.PollUdpAnyIpRecheck
import StackProofs.Top.Glue.PollUdpRetainedSourceRefresh

/-! # The native synchronization and the sends already queued

`sync_sockets_slow` installs the stack's copy of the addresses in UDP,
`any_ip` as it is there, and checks every queued send again. For any valid new
copy, `sync_sockets_slow_held_or_lost` says of each queued send from a named
address: held when the installed copy has its address, lost when it does not.
So it covers turning `any_ip` off and taking an address away. No send is asked
to be compatible with the new addresses. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Each queued send of a checked table, in its place of its row, is held or
lost by the new addresses `cNew`. -/
def QueuedHeldOrLost {UM U P Rows Addr : Type} (mem : memory.Memory UM U P Rows Addr) (cOld cNew : Cfg)
    (s' : Udp UM U P Rows Addr) (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop :=
  ∀ j sock', j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows j = ok (some sock') →
    ∃ (es es' : List Meta) (met' : Slice Meta) (pay : Slice U8),
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx es' met' pay ∧
      es.length = (pendingAtRow j tagged).length ∧ es'.length = (pendingAtRow j tagged).length ∧
      ∀ k (old : k < es.length) (new : k < es'.length) (sent : k < (pendingAtRow j tagged).length),
        ∃ ent : RetainedSendEntry cOld cNew pay.val es[k] es'[k] (pendingAtRow j tagged)[k],
          (toAddress es'[k].local).zero = false →
            (toAddress es'[k].local ∈ hostAddressesOf cNew ∧
                (ent.status.IsOrdinaryHeldCurrent ∨ ent.status.IsOrdinaryHeldImplicitDrift)) ∨
              (toAddress es'[k].local ∉ hostAddressesOf cNew ∧ ent.status.IsOrdinaryLost)

/-- The receipt of a native recheck gives that for the whole table. -/
theorem RetainedCheckSourcesReceipt.held_or_lost {UM U P Rows Addr : Type}
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : Udp UM U P Rows Addr}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (receipt : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged) :
    QueuedHeldOrLost mem cOld cNew s' n tagged := by
  intro j sock' below row
  obtain ⟨sock, _, checked⟩ := receipt.rowSome j sock' below row
  obtain ⟨es, es', _, met', pay, _, view', _, length, length', _, _, entries⟩ := checked.txReadback
  exact ⟨es, es', met', pay, view', length, length', fun k old new sent =>
    ⟨entries k old new sent, (entries k old new sent).held_or_lost⟩⟩

/-- The synchronization from any stable UDP state, at any valid copy of the
addresses in the stack. UDP's copy after the recheck is the stack's, `any_ip`
included, and every queued send that came through it from a named address is
held or lost by exactly that copy. -/
theorem sync_sockets_slow_held_or_lost
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q0 : RunWithConfig} {tagged0 : List (Usize × Udp.Host.PendingSend)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp) (layerFacts : LayerFactsOf c₀ facts₀)
    (sources : StackUdpSourcesValid s.stack)
    (stable : UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q0 tagged0)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ d, RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 d ∧
      d.lvFinal.addrs = addressListsOf s.stack.addresses ∧
      UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst d.uChecked.addresses
        (addressListsOf s.stack.addresses) ∧
      QueuedHeldOrLost udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ d.qDrained.live)
        (cfgWithLive c₀ (some d.lvFinal)) d.uChecked n d.taggedDrained := by
  obtain ⟨d, refresh⟩ := retained_refresh_of_sync_sockets_slow storage addresses layerFacts sources stable returned
  have copy : d.lvFinal.addrs = addressListsOf s.stack.addresses := by rw [refresh.lvFinalEq]
  have reads := refresh.pres.receipt.config.addresses
  simp only [cfgWithLive, copy] at reads
  exact ⟨d, refresh, copy, reads, refresh.pres.receipt.held_or_lost⟩

#print axioms RetainedCheckSourcesReceipt.held_or_lost
#print axioms sync_sockets_slow_held_or_lost

end StackGlue.Poll
