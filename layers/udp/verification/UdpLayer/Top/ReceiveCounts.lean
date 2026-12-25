import UdpLayer.Top.ReceiveOldest

/-! # Datagram count and octet total of a socket's receive ring

A socket's receive ring holds the same number of datagrams and the same total octet length as the
datagrams waiting on its port. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The ring view of a socket's receive queue holds as many datagrams and as many octets as wait
on its socket's port. -/
theorem receive_queue_view_counts {c : Cfg} {rows : R} {n i : Usize} {named : Usize → ReceivePort}
    {host : State} {sock : Socket M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (queues : PortQueues mem c rows n named host) (inside : i.val < n.val)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock))
    (rx : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.rx es met pay) :
    sock.rx.len.val = (waitingOn host (named i)).length ∧
    (es.map (·.len.val)).sum = ((waitingOn host (named i)).map octetsHeld).sum := by
  obtain ⟨count, total, run, sum⟩ := receive_queue_counts queues inside row
  obtain ⟨total', run', sum'⟩ := octets_view
    (mutM := mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (mutP := mem.coreconvertAsMutSelf_PayloadSliceU8Inst) rx
  obtain rfl := Library.ok_inj (run.symm.trans run')
  exact ⟨count, sum'.symm.trans sum⟩

#print axioms receive_queue_view_counts

end UdpLayerTop
