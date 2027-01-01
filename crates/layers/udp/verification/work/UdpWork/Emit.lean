import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_emit
import UdpWork.Rows
import UdpWork.Values
import UdpWork.WriteBehind
import CodecWork.Copy
import ProtoUdpWork.Datagram

/-! # The work of `emit`

`emit` writes the datagram `prepare` chose into `out`: its payload copied
(and summed when the checksum is computed), the header sealed, the datagram
taken out of its queue. Its work is twice `out`'s length, one scan of the rows
(whether the datagram bootstraps), the queue's octets and entries moved, and at
most six steps for each of the IP options in front of the datagram, of which there are at most 40. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

private theorem data_len {M : Type _} {P : Type _}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (m : Meta) (data : Slice U8) {cost : Nat}
    (bytes : (Queue.data refM mutM refP mutP q m).run = ok (data, cost)) :
    data.length ≤ m.len.val := by
  have bytes := (Queue.data.erase refM mutM refP mutP q m data).2 ⟨_, bytes⟩
  unfold fictionet_layer_udp.Queue.data at bytes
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

/-- What `emit` puts in front of a datagram whose options are few is short. -/
private theorem options_few {M P : Type _}
    {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {q : Queue M P} {at_ : Usize} {m : Meta} {e : Entry} {options : Slice U8} {port own : U16} {found kind read : Nat}
    (few : ∀ m, fictionet_layer_udp.Queue.at refM mutM refP mutP q at_ = ok (some m) → (UdpQueue.optionsOf m).val ≤ 40)
    (here : (Queue.at refM mutM refP mutP q at_).run = ok (some m, found))
    (same : (match m.entry with
      | .Outbound source_port _ _ _ _ _ => C.pure (m.entry, source_port)
      | .Datagram _ _ _ => C.pure (m.entry, own)).run = ok ((e, port), kind))
    (is : (Queue.options refM mutM refP mutP q { m with entry := e }).run = ok (options, read)) : options.length ≤ 40 := by
  obtain rfl : e = m.entry := by
    split at same <;> exact (Prod.mk.inj (Prod.mk.inj (Library.ok_inj same)).1).1.symm
  exact (Queue.options_run_len _ _ _ _ _ _ _ _ is).trans (few m ((Queue.at.erase _ _ _ _ _ _ _).2 ⟨_, here⟩))

theorem Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit.work
    {M : Type _} {Meta : Type _} {Payload : Type _} {Rows : Type _} {Addresses : Type _}
    (mem : memory.Memory M Meta Payload Rows Addresses) (s : Udp M Meta Payload Rows Addresses)
    (now : U64) (out : Slice U8) {n : Usize} {T E : Nat}
    (reads : SendQueues mem s.rows T E)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (few : ∀ sock back m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (some sock, back) →
      fictionet_layer_udp.Queue.at mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting =
          ok (some m) → (UdpQueue.optionsOf m).val ≤ 40) :
    Bounded (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out)
      (2 * n.val + 2 * out.length + 4 * T + 5 * E + 680) := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
  have within := reads.write s.chosen
  have dataFits : ∀ q (m : fictionet_layer_udp.Meta) e data cost (size : Usize),
      (Queue.data mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q
        { m with entry := e }).run = ok (data, cost) →
      HEADER + m.len = ok size → ¬ (out.len != size) = true → data.length ≤ out.length := by
    intro q m e data cost size bytes whole fits
    have dataLen := data_len _ _ _ _ q _ data bytes
    have len := Counted.uscalar_add_ok whole
    have same : out.length = size.val := by simpa using fits
    scalar_tac
  bound_walk_split
  bound_prep
  all_goals first
    | omega
    | have := dataFits _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)
      first
        | omega
        | have := options_few (few _ _ · (by assumption)) (by assumption) (by assumption) (by assumption)
          omega

end fictionet_layer_udp.Counted
