import FictionetLayerUdpCounted.Udp_find_free_row_loop
import FictionetLayerUdpCounted.Udp_bind_row
import FictionetLayerUdpCounted.Udp_bind_invalid
import FictionetLayerUdpCounted.ephemeral_draw
import UdpWork.Bind
import UdpWork.Holds

/-! # The work of `bind` and of binding an ephemeral port -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_cost fictionet_layer_udp.Counted.ephemeral_draw

namespace fictionet_layer_udp.Counted

/-- The checks of a bind request: one look at the address lists. -/
theorem Udp.bind_invalid.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (req :
    fictionet_interface_datagrams_with_ports.BindRequest) {A : Nat}
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A) :
    Bounded (Udp.bind_invalid memoryMemoryInst self req) (A + 30) := by
  unfold Udp.bind_invalid
  bound_done

/-- The row bound in place, and its source checks. -/
theorem Udp.bind_row.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) («at» : Std.Usize) (req :
    fictionet_interface_datagrams_with_ports.BindRequest) {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.bind_row memoryMemoryInst self «at» req) (2 * A + 60 + E * (A + 13)) := by
  have hE1 := UdpWork.bound_tx_le memoryMemoryInst self.rows hRows hE
  unfold Udp.bind_row
  bound_done

theorem Udp.bind_at.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) («at» : Std.Usize) (req :
    fictionet_interface_datagrams_with_ports.BindRequest) {n : Usize} {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.bind_at memoryMemoryInst self «at» req) (64512 * (8 * n.val + 3) + 3 * A + 320 + E * (A + 13)) := by
  have invalid := Udp.bind_invalid.work memoryMemoryInst self req hA4 hA6
  have hEC : fictionet_layer_udp.EPHEMERAL_COUNT.val = 64512 := by
    unfold fictionet_layer_udp.EPHEMERAL_COUNT
    simp
  unfold Udp.bind_at
  bound_walk
  bound_prep
  all_goals (try simp only [hEC] at *)
  all_goals scalar_tac

theorem Udp.bind.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
    : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload
    Clause0_Rows Clause0_Addresses) (req :
    fictionet_interface_datagrams_with_ports.BindRequest) {n : Usize} {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.bind memoryMemoryInst self req) ((64512 * (8 * n.val + 3) + 2 * n.val + 2 * A +
        300 + E * (A + 13)) + A + 60) := by
  unfold Udp.bind
  bound_done


end fictionet_layer_udp.Counted
