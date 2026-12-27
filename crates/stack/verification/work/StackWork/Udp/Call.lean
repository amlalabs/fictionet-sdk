import UdpWork.Call
import StackWork.Udp.Bounds
import StackWork.Udp.Addresses

/-! # The work of `call`

Under the layer's invariant, with the send queues of the rows at most `E`
long and their tails at most `T`, a request's counted run takes at most `callBound` steps: `n` rows, `A`
the longest address list, the data a send carries, the caller's buffer. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace StackWork.Udp

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem udp_call_work (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)) (out : Slice U8)
    {T E : Nat}
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.tx.len.val ≤ E)
    (hT : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.tx.tail.val ≤ T) :
    Bounded (fictionet_layer_udp.Counted.Udp.call mem s now req out)
      (callBound n.val (addrLen c) T E (fictionet_layer_udp.Counted.toUdpLen req) out.length) := by
  refine (fictionet_layer_udp.Counted.Udp.call.work mem s now req out hRows hs.count
    (addr4_le mem hs) (addr6_le mem hs) hE hT).mono ?_
  unfold callBound
  bound_le

end StackWork.Udp
