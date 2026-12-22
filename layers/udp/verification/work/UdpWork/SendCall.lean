import FictionetLayerUdpCounted.Udp_queue_anywhere_loop
import FictionetLayerUdpCounted.Socket_copied
import FictionetLayerUdpCounted.wrap_slot
import FictionetLayerUdpCounted.Udp_choose_source
import UdpWork.Holds
import UdpWork.Rows
import FictionetLayerUdpCounted.Udp_acquiring_sender
import CoreProofs.Lemmas.Loop.For
import FictionetLayerUdpCounted.Socket_receive
import FictionetLayerUdpCounted.Queue_push
import FictionetLayerUdpCounted.Udp_send
import FictionetLayerUdpCounted.Udp_acquiring_of

/-! # The work of `send` and `receive`

`send` queues the datagram on the first socket that takes it: at most one
try a row, each a push that copies the data (`data.length` octets).
`receive` copies the first queued datagram into the caller's buffer. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_udp.Counted.Queue.push

namespace fictionet_layer_udp.Counted

theorem Udp.queue_anywhere_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) («local» :
    fictionet_core.addresses.Address) (remote : fictionet_core.addresses.Address) (port :
    Std.U16) (entry : Entry) (data : Slice Std.U8) (count : Std.Usize) («at» : Std.Usize) :
    Bounded (Udp.queue_anywhere_loop memoryMemoryInst t «local» remote port entry data count «at»)
        ((count.val - «at».val) * (14 + data.length)) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t «at» with
  | _ k ih =>
  subst hk
  rw [Udp.queue_anywhere_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have hstep := Counted.mul_step (14 + data.length) hnxtv (by scalar_tac : «at».val < count.val)
    have IH : ∀ t, Bounded (Udp.queue_anywhere_loop memoryMemoryInst t «local» remote port entry
        data count nxt) ((count.val - nxt.val) * (14 + data.length)) :=
      fun t => ih _ (by scalar_tac) t nxt rfl
    clear ih
    bound_done
  · bound_done

theorem Socket.receive.work {M : Type _} {P : Type _} (coreconvertAsRefMSliceMetaInst :
    core.convert.AsRef M (Slice Meta)) (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M
    (Slice Meta)) (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice
    Std.U8)) (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice
    Std.U8)) (self : Socket M P) (handle : Std.Usize) (out : Slice Std.U8) :
    Bounded (Socket.receive coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self handle out) (2 * out.length
        + 30) := by
  unfold Socket.receive
  bound_walk
  bound_prep
  all_goals (try simp only [Slice.len_val] at *)
  all_goals scalar_tac

end fictionet_layer_udp.Counted

counted_work fictionet_layer_udp.Counted.Udp.acquiring_sender {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.acquiring_of {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.queue_anywhere {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.send {n : Usize} {A : Nat}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
  (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
