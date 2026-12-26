import UdpLayer.Effect.Group4
import UdpLayer.Effect.Group6
import UdpLayer.Top.CheckSources

/-! # `Udp::check_sources` on a host with no address

It changes nothing while no socket names an address and none has a datagram to send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The socket names no address, holds none, and has nothing to send. -/
structure Unsourced (row : Socket M P) : Prop where
  address : row.address = none
  checked4 : row.checked4 = .Unchecked
  checked6 : row.checked6 = .Unchecked
  empty : row.tx.len = 0#usize

private theorem check_unspecified {inst : memory.AddressList AD} (addresses : AD) :
    check inst 0#u32 0#u128 addresses (.V4 (Array.repeat 4#usize 0#u8)) = ok .Unchecked ∧
      check inst 0#u32 0#u128 addresses (.V6 (Array.repeat 16#usize 0#u8)) = ok .Unchecked := by
  have four : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 :=
    UScalar.eq_of_val_eq (by rw [CodecMeaning.u32_from_be_bytes]; decide)
  have six : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 :=
    UScalar.eq_of_val_eq (by rw [CodecMeaning.u128_from_be_bytes]; decide)
  unfold check
  simp [four, six, lift, UdpEffect.group4_eq, UdpEffect.group6_eq]

theorem Unsourced.check_source {row : Socket M P} (unsourced : Unsourced row)
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (addresses : AD) :
    Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
      row 0#u32 0#u128 addresses = ok row := by
  obtain ⟨_, _, read⟩ := metas row.tx.meta
  have queue : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst row.tx 0#u32 0#u128 addresses = ok row.tx := by
    unfold Queue.check_sources
    rw [read.as_ref, Std.bind_ok]
    dsimp only
    rw [Queue.check_sources_loop.eq_def, unsourced.empty, ite_eq_right (by simp), Std.bind_ok, ← unsourced.empty]
  obtain ⟨address, checked4, checked6, -⟩ := unsourced
  obtain ⟨four, six⟩ := check_unspecified (inst := mem.AddressListInst) addresses
  unfold Socket.check_source
  simp only [address, four, six, queue, Std.bind_ok, uncurry_apply_pair]
  cases row
  simp_all

variable (mem) in
/-- Each row of the table has a socket, `Unsourced`, and writing it back changes nothing. -/
def RowsUnsourced (rows : R) : Prop :=
  ∃ count, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok count ∧ ∀ i : Usize, i.val < count.val →
    ∃ row back, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut rows i = ok (some row, back) ∧
      back (some row) = rows ∧ Unsourced row

theorem check_sources_unsourced {u : Udp X M P R AD}
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsUnsourced mem u.rows) (four : u.source4 = 0#u32) (six : u.source6 = 0#u128)
    (none_ : source4_of mem.AddressListInst 0#u32 u.addresses = ok 0#u32) : Udp.check_sources mem u = ok u := by
  obtain ⟨count, counted, each⟩ := rows
  have loop : ∀ (k : Nat) (at_ : Usize), count.val - at_.val = k →
      Udp.check_sources_loop mem u.rows 0#u32 0#u128 u.addresses count at_ = ok u.rows := by
    intro k
    induction k with
    | zero =>
      intro at_ left
      rw [Udp.check_sources_loop.eq_def, ite_eq_right (show ¬ at_ < count by scalar_tac)]
    | succ k ih =>
      intro at_ left
      obtain ⟨next, added, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨row, back, read, kept, unsourced⟩ := each at_ (by omega)
      rw [Udp.check_sources_loop.eq_def, ite_eq_left (show at_ < count by scalar_tac), read, Std.bind_ok]
      simp only [uncurry_apply_pair, unsourced.check_source metas, Std.bind_ok, kept, added]
      exact ih next (by scalar_tac)
  unfold Udp.check_sources
  rw [four, six, none_, Std.bind_ok, show fictionet_core.layer.Rows.count _ u.rows = ok count from counted, Std.bind_ok,
    loop _ _ rfl, Std.bind_ok, ← four, ← six]

#print axioms check_sources_unsourced

end UdpLayerTop
