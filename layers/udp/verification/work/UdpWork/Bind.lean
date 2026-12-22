import FictionetLayerUdpCounted.Socket_receive_port
import FictionetLayerUdpCounted.Udp_bind_loop0
import FictionetLayerUdpCounted.port_family
import UdpWork.Values
import UdpWork.QueueCheck
import UdpWork.Rows
import CoreWork.ChaCha
import CoreProofs.Lemmas.Loop.For
import FictionetLayerUdpCounted.Socket_bind
import FictionetLayerUdpCounted.Udp_select_ephemeral_loop

/-! # The work of `bind`

`bind` scans the rows once for a port in use and a free row, then binds the
free row and checks its sources (`A`, `E`); an ephemeral port is drawn
(a ChaCha20 block) and tried until one is free: at most `EPHEMERAL_COUNT`
tries, each a scan of the rows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Socket.bind_tx {M : Type _} {P : Type _} (coreconvertAsRefMSliceMetaInst :
    core.convert.AsRef M (Slice Meta)) (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M
    (Slice Meta)) (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice
    Std.U8)) (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice
    Std.U8)) (self : Socket M P) (req : fictionet_interface_datagrams_with_ports.BindRequest) {o : fictionet_interface_datagrams_with_ports.BindOutcome}
    {s1 : Socket M P} {c : Nat}
    (h : (Socket.bind coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self req).run = ok ((o, s1),
        c)) : s1.tx.len = self.tx.len := by
  unfold Socket.bind at h
  run_walk h
  all_goals (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; rfl)

end fictionet_layer_udp.Counted

namespace UdpWork

open fictionet_layer_udp fictionet_layer_udp.Counted in
/-- A row bound in place keeps its send queue: its length is at most `E`. -/
theorem bound_tx_le {M : Type _} {Me Pa Ro Ad : Type _}
    (memoryMemoryInst : memory.Memory M Me Pa Ro Ad) (t : Ro)
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst) {E :
        Nat}
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s)
        → s.tx.len.val ≤ E) :
    ∀ j s back r o s1 c, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t j =
        ok (some s, back) →
      (fictionet_layer_udp.Counted.Socket.bind memoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
          memoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
          memoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
          memoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst s r).run = ok ((o, s1),
          c) → s1.tx.len.val ≤ E := by
  intro j s back r o s1 c hm hb
  rw [fictionet_layer_udp.Counted.Socket.bind_tx _ _ _ _ s r hb]
  obtain ⟨o', back', hat⟩ := hRows.law.agree t j
  rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, -⟩ := hm
  exact hE j s hat.row

end UdpWork

namespace fictionet_layer_udp.Counted

theorem Udp.bind_loop0_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (i :
    Std.U32) (i1 : Std.U128) (t1 : Clause0_Addresses) (i2 : Std.U16) (count : Std.Usize) (free :
    Std.Usize) («at» : Std.Usize) {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 t1 = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 t1 = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s)
        → s.tx.len.val ≤ E) :
    Bounded (Udp.bind_loop0 memoryMemoryInst t i i1 t1 i2 count free «at»)
      ((count.val - «at».val) * 8 + (2 * A + 40 + E * (A + 12))) := by
  have hE1 := UdpWork.bound_tx_le memoryMemoryInst t hRows hE
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing free «at» with
  | _ k ih =>
  subst hk
  rw [Udp.bind_loop0]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have IH : ∀ free', Bounded (Udp.bind_loop0 memoryMemoryInst t i i1 t1 i2 count free' nxt)
        ((count.val - nxt.val) * 8 + (2 * A + 40 + E * (A + 12))) :=
      fun free' => ih _ (by scalar_tac) free' nxt rfl
    clear ih
    bound_done_split
  · bound_done_split

theorem Udp.bind_loop1_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (i :
    Std.U32) (i1 : Std.U128) (t1 : Clause0_Addresses) (a : fictionet_core.addresses.Address) (i2 :
    Std.U16) (count : Std.Usize) (free : Std.Usize) («at» : Std.Usize) {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 t1 = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 t1 = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s)
        → s.tx.len.val ≤ E) :
    Bounded (Udp.bind_loop1 memoryMemoryInst t i i1 t1 a i2 count free «at»)
      ((count.val - «at».val) * 8 + (2 * A + 40 + E * (A + 12))) := by
  have hE1 := UdpWork.bound_tx_le memoryMemoryInst t hRows hE
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing free «at» with
  | _ k ih =>
  subst hk
  rw [Udp.bind_loop1]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have IH : ∀ free', Bounded (Udp.bind_loop1 memoryMemoryInst t i i1 t1 a i2 count free' nxt)
        ((count.val - nxt.val) * 8 + (2 * A + 40 + E * (A + 12))) :=
      fun free' => ih _ (by scalar_tac) free' nxt rfl
    clear ih
    bound_done_split
  · bound_done_split

theorem Udp.bind_loop2_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (i :
    Std.U32) (i1 : Std.U128) (t1 : Clause0_Addresses) (i2 : Std.U16) (ra :
    fictionet_core.addresses.Address) (i3 : Std.U16) (count : Std.Usize) (free : Std.Usize) («at» :
    Std.Usize) {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 t1 = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 t1 = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s)
        → s.tx.len.val ≤ E) :
    Bounded (Udp.bind_loop2 memoryMemoryInst t i i1 t1 i2 ra i3 count free «at»)
      ((count.val - «at».val) * 8 + (2 * A + 40 + E * (A + 12))) := by
  have hE1 := UdpWork.bound_tx_le memoryMemoryInst t hRows hE
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing free «at» with
  | _ k ih =>
  subst hk
  rw [Udp.bind_loop2]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have IH : ∀ free', Bounded (Udp.bind_loop2 memoryMemoryInst t i i1 t1 i2 ra i3 count free' nxt)
        ((count.val - nxt.val) * 8 + (2 * A + 40 + E * (A + 12))) :=
      fun free' => ih _ (by scalar_tac) free' nxt rfl
    clear ih
    bound_done_split
  · bound_done_split

theorem Udp.bind_loop3_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (i :
    Std.U32) (i1 : Std.U128) (t1 : Clause0_Addresses) (a : fictionet_core.addresses.Address) (i2 :
    Std.U16) (ra : fictionet_core.addresses.Address) (i3 : Std.U16) (count : Std.Usize) (free :
    Std.Usize) («at» : Std.Usize) {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 t1 = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 t1 = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s)
        → s.tx.len.val ≤ E) :
    Bounded (Udp.bind_loop3 memoryMemoryInst t i i1 t1 a i2 ra i3 count free «at»)
      ((count.val - «at».val) * 8 + (2 * A + 40 + E * (A + 12))) := by
  have hE1 := UdpWork.bound_tx_le memoryMemoryInst t hRows hE
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing free «at» with
  | _ k ih =>
  subst hk
  rw [Udp.bind_loop3]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have IH : ∀ free', Bounded (Udp.bind_loop3 memoryMemoryInst t i i1 t1 a i2 ra i3 count free'
        nxt)
        ((count.val - nxt.val) * 8 + (2 * A + 40 + E * (A + 12))) :=
      fun free' => ih _ (by scalar_tac) free' nxt rfl
    clear ih
    bound_done_split
  · bound_done_split

theorem Udp.select_ephemeral_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (address : Option
    fictionet_core.addresses.Address) (remote : Option (fictionet_core.addresses.Address ×
    Std.U16)) (port : Std.U16) (remaining : Std.U32) {n : Usize}
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n) :
    Bounded (Udp.select_ephemeral_loop memoryMemoryInst self address remote port remaining)
        (remaining.val * (8 * n.val + 3)) := by
  generalize hk : remaining.val = k
  induction k using Nat.strong_induction_on generalizing port remaining with
  | _ k ih =>
  subst hk
  rw [Udp.select_ephemeral_loop]
  bound_ite
  · rename_i h
    obtain ⟨r1, hr1, hr1v⟩ := Library.ok_of_spec
      (UScalar.sub_spec (x := remaining) (y := 1#u32) (by scalar_tac))
    have hstep : remaining.val * (8 * n.val + 3) = r1.val * (8 * n.val + 3) + (8 * n.val + 3) := by
      rw [show remaining.val = r1.val + 1 by scalar_tac, Nat.add_mul, Nat.one_mul]
    have IH : ∀ port, Bounded (Udp.select_ephemeral_loop memoryMemoryInst self address remote port
        r1)
        (r1.val * (8 * n.val + 3)) := fun port => ih _ (by scalar_tac) port r1 rfl
    clear ih
    bound_walk
    all_goals scalar_tac
  · bound_walk

end fictionet_layer_udp.Counted

counted_work fictionet_layer_udp.Counted.Udp.select_ephemeral {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
