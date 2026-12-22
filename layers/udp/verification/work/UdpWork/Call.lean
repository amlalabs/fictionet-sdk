import FictionetLayerUdpCounted.Udp_bind_loop0
import UdpWork.BindCall
import UdpWork.SendCall
import UdpWork.Rows
import UdpWork.Revoke
import FictionetLayerUdpCounted.Udp_end_bootstrap
import FictionetLayerUdpCounted.Udp_call

/-! # The work of `call`: one request of the socket API

`Bind` (with an ephemeral port: up to `EPHEMERAL_COUNT` scans of the rows),
`Send` (a try at each row, each copying the data), `Receive` (one copy into
`out`), `Close`, `Query` and the bootstrap requests. `toUdpLen` is the length
of the data a send request carries. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace fictionet_layer_udp.Counted

/-- The length of the data a send request carries; 0 for the other requests. -/
def toUdpLen : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) → Nat
  | .Send r => r.data.length
  | _ => 0

theorem Udp.call.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
    : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload
    Clause0_Rows Clause0_Addresses) (_now : Std.U64) (q :
    fictionet_interface_datagrams_with_ports.ToUdp Std.Usize (Slice Std.U8)) (out : Slice
    Std.U8) {n : Usize} {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.call memoryMemoryInst self _now q out) (64512 * (8 * n.val + 3) + 2 * n.val + 3 *
        A + 400 + E * (A + 12) + n.val * (14 + toUdpLen q) + toUdpLen q + 2 * out.length +
        n.val * (E * 8 + 8)) := by
  have h0 : (0#usize : Usize).val = 0 := by simp
  cases q with
  | Bind r =>
    simp only [toUdpLen]
    unfold Udp.call
    bound_walk
    bound_prep
    all_goals (try simp only [h0, Nat.sub_zero] at *)
    all_goals scalar_tac
  | Close h =>
    simp only [toUdpLen]
    unfold Udp.call
    bound_walk
    bound_prep
    all_goals (try simp only [h0, Nat.sub_zero] at *)
    all_goals scalar_tac
  | Send r =>
    simp only [toUdpLen]
    unfold Udp.call
    bound_walk
    bound_prep
    all_goals (try simp only [h0, Nat.sub_zero] at *)
    all_goals scalar_tac
  | Query r =>
    simp only [toUdpLen]
    unfold Udp.call
    bound_walk
    bound_prep
    all_goals (try simp only [h0, Nat.sub_zero] at *)
    all_goals scalar_tac
  | Receive h =>
    simp only [toUdpLen]
    unfold Udp.call
    bound_walk
    bound_prep
    all_goals (try simp only [h0, Nat.sub_zero] at *)
    all_goals scalar_tac
  | PermitBootstrap h =>
    simp only [toUdpLen]
    unfold Udp.call
    bound_walk
    bound_prep
    all_goals (try simp only [h0, Nat.sub_zero] at *)
    all_goals scalar_tac
  | EndBootstrap h =>
    simp only [toUdpLen]
    unfold Udp.call
    bound_walk
    bound_prep
    all_goals (try simp only [h0, Nat.sub_zero] at *)
    all_goals scalar_tac

end fictionet_layer_udp.Counted
