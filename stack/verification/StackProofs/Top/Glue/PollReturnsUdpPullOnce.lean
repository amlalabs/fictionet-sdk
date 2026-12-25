import StackProofs.Top.Glue.SocketUdpNotes
import StackProofs.Acceptance.PublicProfile
import UdpLayer.Top.PullWork

/-! # One pull of UDP, from any table that reads back

It returns, the table reads back again, and either less is left to pull at this clock or the pull
answered nothing and kept the turn, which ends every loop of pulls. A datagram that waits for its
source passes its socket's turn and gives no answer; the socket is then out of this clock's round,
so the rows still in it get fewer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- What one pull leaves. -/
structure UdpPulledOnce (mem : memory.Memory UM U P Rows Addr) (n : Usize) (now : U64) (u : UdpState) (had : Bool)
    (next : UdpState) : Prop where
  table : TableReads mem n next
  most : pullWork mem n now next ≤ pullWork mem n now u
  ends : pullWork mem n now next < pullWork mem n now u ∨ had = false ∧ next.turn = u.turn

/-- One pull of the socket set. -/
theorem udp_pull_once_returns {UE : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : StackEffect.StorageSliceVec.UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {n : Usize}
    {us : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (table : TableReads udp.fictionet_layer_udpmemoryMemoryInst n us.udp) (now : U64) :
    ∃ had next, sockets.udp.UdpSockets.pull_once udp us now = ok (had, next) ∧
      UdpPulledOnce udp.fictionet_layer_udpmemoryMemoryInst n now us.udp had next.udp ∧
      (had = false → now < core.num.U64.MAX → FirstsOutbound udp.fictionet_layer_udpmemoryMemoryInst next.udp →
        pullWork udp.fictionet_layer_udpmemoryMemoryInst n now next.udp <
            pullWork udp.fictionet_layer_udpmemoryMemoryInst n now us.udp ∨
          UdpSettled udp.fictionet_layer_udpmemoryMemoryInst now next.udp) := by
  obtain ⟨p, out, pull, afterReads, most, ends⟩ := udp_pull_work storage.metas storage.rows table now
  obtain ⟨next, once, after⟩ := pull_once_of_pull entries us pull
  refine ⟨pullAnswers p, next, once, ?_, fun quiet early firsts => ?_⟩
  · rw [after.udp_eq]
    refine ⟨afterReads, most, ?_⟩
    rcases ends with less | ⟨rfl, same⟩
    · exact .inl less
    · exact .inr ⟨rfl, same⟩
  · obtain rfl : p = .Nothing := by cases p <;> first | rfl | cases quiet
    rw [after.udp_eq] at firsts ⊢
    exact udp_pull_quiet_lowers_or_settles storage.metas storage.rows table early pull firsts

#print axioms udp_pull_once_returns

end StackGlue.Poll
