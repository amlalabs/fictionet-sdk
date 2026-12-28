import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressState
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative

/-! # The oldest datagram of a row across an ingress

Arrivals only add at the end of a receive queue. So a datagram a handle could read
before them is still the one it reads after them, and the first one queued on an
empty row is what its handle reads next. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory}

/-- The receive queues of the sockets a history describes read back. -/
theorem PublicSourceHistory.OnRows.readable (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {set : Socks} (at_ : history.OnRows udp c₀ facts₀ n set) : UdpRxReadable udp set.udp := by
  obtain ⟨_, _, _, st⟩ := at_
  intro slot row read
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (storage.rows.2.2.1 _ _ slot st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨es, met, pay, rx⟩ := (st.body.fifo slot row inside read).rx
  exact ⟨es, met, pay, rx.view, rx.datagrams⟩

end StackGlue.Poll
