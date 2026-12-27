import FictionetLayerUdpCounted.Udp_find_free_row_loop
import FictionetLayerUdpCounted.Udp_bind_loop0
import FictionetLayerUdpCounted.ephemeral_draw
import UdpWork.Bind
import UdpWork.Holds
import FictionetLayerUdpCounted.Udp_bind_ephemeral

/-! # The work of `bind` and of binding an ephemeral port -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_cost fictionet_layer_udp.Counted.ephemeral_draw

namespace fictionet_layer_udp.Counted

theorem Udp.bind_ephemeral.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (req :
    fictionet_interface_datagrams_with_ports.BindRequest) {n : Usize} {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.bind_ephemeral memoryMemoryInst self req) (64512 * (8 * n.val + 3) + 2 * n.val + 2
        * A + 300 + E * (A + 12)) := by
  have hE1 := UdpWork.bound_tx_le memoryMemoryInst self.rows hRows hE
  have hEC : fictionet_layer_udp.EPHEMERAL_COUNT.val = 64512 := by
    unfold fictionet_layer_udp.EPHEMERAL_COUNT
    simp
  unfold Udp.bind_ephemeral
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
        300 + E * (A + 12)) + A + 60) := by
  unfold Udp.bind
  bound_done


end fictionet_layer_udp.Counted
