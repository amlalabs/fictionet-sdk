import StackProofs.Top.Glue.PollPublicReachedSettingsRows
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState

/-! # The UDP reads at a state the public source history describes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- After any history of public UDP calls the public source state describes, both
queues of every row read back. -/
theorem udpQueuesRead_of_source_history {history : PublicSourceHistory} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (reached : history.OnRows udp c₀ facts₀ n set) : UdpQueuesRead udp set.udp := by
  obtain ⟨_, q, tagged, state⟩ := reached
  intro slot row read
  have source := state.body.fifo slot row (udp_row_inside storage.rows state.body.count read) read
  obtain ⟨held, metas, octets, received⟩ := source.rx
  obtain ⟨sent, metas', octets', sending⟩ := source.tx
  exact ⟨⟨held, metas, octets, received.view, received.datagrams⟩, ⟨sent, metas', octets', sending.view⟩⟩

#print axioms udpQueuesRead_of_source_history

end StackGlue.Poll
