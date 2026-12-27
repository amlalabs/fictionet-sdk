import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_emit
import UdpWork.Rows
import CodecWork.Copy
import ProtoUdpWork.Datagram

/-! # The work of `emit`

`emit` writes the datagram `prepare` chose into `out`: its payload copied
(and summed when the checksum is computed), the header sealed. Its work is
twice `out`'s length and a one scan of the rows (whether the datagram
bootstraps). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

private theorem front_data_len {M : Type _} {P : Type _}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (m : Meta) (data : Slice U8) {frontCost dataCost : Nat}
    (front : (Queue.front refM mutM refP mutP q).run = ok (some m, frontCost))
    (bytes : (Queue.front_data refM mutM refP mutP q).run = ok (data, dataCost)) :
    data.length ≤ m.len.val := by
  have front := (Queue.front.erase refM mutM refP mutP q (some m)).2 ⟨_, front⟩
  have bytes := (Queue.front_data.erase refM mutM refP mutP q data).2 ⟨_, bytes⟩
  unfold fictionet_layer_udp.Queue.front at front
  unfold fictionet_layer_udp.Queue.front_data at bytes
  split at front
  · cases Library.ok_inj front
  · rename_i nonempty
    rw [ite_eq_right nonempty] at bytes
    obtain ⟨_, metaRead, front⟩ := Library.bind_ok_inv front
    rw [metaRead, Std.bind_ok] at bytes
    obtain ⟨_, read, value⟩ := Library.bind_ok_inv front
    rw [read, Std.bind_ok] at bytes
    obtain rfl := Option.some.inj (Library.ok_inj value)
    obtain ⟨_, _, bytes⟩ := Library.bind_ok_inv bytes
    split at bytes
    · obtain rfl := Library.ok_inj bytes
      exact Nat.zero_le _
    · obtain ⟨_, _, bytes⟩ := Library.bind_ok_inv bytes
      obtain ⟨_, start, bytes⟩ := Library.bind_ok_inv bytes
      obtain ⟨_, stop, bytes⟩ := Library.bind_ok_inv bytes
      have len := (Counted.len_index_range bytes).1
      dsimp only at len
      have startValue := Counted.uscalar_add_ok start
      have stopValue := Counted.uscalar_add_ok stop
      omega

theorem Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit.work
    {M : Type _} {Meta : Type _} {Payload : Type _} {Rows : Type _} {Addresses : Type _}
    (mem : memory.Memory M Meta Payload Rows Addresses) (s : Udp M Meta Payload Rows Addresses)
    (now : U64) (out : Slice U8) {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) :
    Bounded (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out)
      (2 * n.val + 2 * out.length + 400) := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
  have dataFits : ∀ q m data frontCost dataCost (size : Usize),
      (Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q).run =
        ok (some m, frontCost) →
      (Queue.front_data mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q).run =
        ok (data, dataCost) →
      HEADER + m.len = ok size → ¬ (out.len != size) = true → data.length ≤ out.length := by
    intro q m data frontCost dataCost size front bytes whole fits
    have dataLen := front_data_len _ _ _ _ q m data front bytes
    have len := Counted.uscalar_add_ok whole
    have same : out.length = size.val := by simpa using fits
    scalar_tac
  bound_walk_split
  bound_prep
  all_goals first
    | scalar_tac
    | have := dataFits _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
      scalar_tac

end fictionet_layer_udp.Counted
