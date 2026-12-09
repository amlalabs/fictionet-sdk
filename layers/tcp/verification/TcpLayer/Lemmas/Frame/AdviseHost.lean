import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.TcpTopRel

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTakeGeneral

/-- Preserving both advice flags leaves the host advice update unchanged. -/
theorem adviseHost_eq_self_of_slot {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s next : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {i : Usize} {row row' : conn.Conn Bf Rn}
    (queue : HostQueueInv mem laws s l) (slot : SlotSome mem s i row)
    (rowAdvice : row'.incarnation.retrans.negative_advice_owed =
      row.incarnation.retrans.negative_advice_owed)
    (hostAdvice : next.advice_owed = s.advice_owed) :
    adviseHost row' next = next := by
  apply adviseHost_eq_self
  cases h : s.advice_owed
  · exact Or.inl (rowAdvice.trans (queue.advice_owed_sound h i row slot))
  · exact Or.inr (hostAdvice.trans h)

/-- The host's advice flag after the update, read back: as before when the row's flag is the
slot's. -/
theorem advice_back {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s next : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {i : Usize} {row row' : conn.Conn Bf Rn}
    (queue : HostQueueInv mem laws s l) (slot : SlotSome mem s i row)
    (rowAdvice : row'.incarnation.retrans.negative_advice_owed =
      row.incarnation.retrans.negative_advice_owed)
    (hostAdvice : next.advice_owed = s.advice_owed) :
    (adviseHost row' next).advice_owed = s.advice_owed := by
  rw [adviseHost_eq_self_of_slot queue slot rowAdvice hostAdvice]
  exact hostAdvice

end TcpLayerTakeGeneral
