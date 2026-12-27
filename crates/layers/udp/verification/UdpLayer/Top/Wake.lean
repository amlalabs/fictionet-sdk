import UdpLayer.Lemmas.QueueEntries
import UdpLayer.Step.Wake

/-! # UDP asks for a poll at once while it holds a datagram it may send -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A datagram waits that the layer below has not deferred: the wake is 0. -/
theorem wake_ready (rows : UdpLayerSim.RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD}
    {n : Usize} (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) {i : Usize}
    {sock : Socket M P} (busy : UdpLayerSim.BusyRow mem s.rows n i sock)
    (free : s.deferred_at = core.num.U64.MAX ∨ sock.deferred = false) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok 0#u64 :=
  UdpLayerSim.wake_ready mem rows count busy free

/-- A queue that holds a datagram is not empty. -/
theorem queue_busy {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)} {q : Queue M P}
    {e : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (view : UdpQueue.View refM refP q (e :: es) met pay) :
    q.len ≠ 0#usize := by
  intro none_
  have := view.len
  rw [none_] at this
  simp at this

#print axioms wake_ready
#print axioms queue_busy

end UdpLayerTop
