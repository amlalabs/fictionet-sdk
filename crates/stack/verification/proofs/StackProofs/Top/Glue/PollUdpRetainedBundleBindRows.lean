import StackProofs.Top.Glue.PollUdpArriveTxFrame
import UdpLayer.Step.Close
import UdpLayer.Step.Query
import UdpLayer.Step.Receive
import UdpLayer.Step.Boot
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import UdpLayer.Step.Bind

/-! `ToUdp.Bind` (both explicit port and ephemeral port selection) on
`RetainedUdpBundleState` over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedBind

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev uRowsBd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem port_overlaps_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.port_overlaps_loop mem r1 req n at_ = Udp.port_overlaps_loop mem r2 req n at_ := by
  intro k; induction k with
  | zero =>
    intro at_ hk hle; have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.port_overlaps_loop, Udp.port_overlaps_loop]; simp [hge]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.port_overlaps_loop, Udp.port_overlaps_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff at_ hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, hat1]; exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.port, heq.receive_port_eq]
      by_cases hp : (s2.port != 0#u16) = true
      · simp only [hp, ↓reduceIte]
        have sameRest := ih at1 (by omega) (by omega)
        simp only [hat1, bind_ok, sameRest]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok]; exact ih at1 (by omega) (by omega)

/-- Whether a request overlaps a bound port does not read the send queues. -/
theorem port_overlaps_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n : Usize} {s : UdpState} {r0 : Rows} (hSame : SameNonTxRows mem n s.rows r0)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    Udp.port_overlaps mem s req = Udp.port_overlaps mem { s with rows := r0 } req := by
  unfold Udp.port_overlaps
  rw [hSame.count1, hSame.count2, bind_ok, bind_ok]
  exact port_overlaps_loop_sameNonTx rows hSame req n.val 0#usize (by simp) (by scalar_tac)

theorem select_ephemeral_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n : Usize} {s : UdpState} {r0 : Rows}
    (hSame : SameNonTxRows mem n s.rows r0)
    (addr : Option fictionet_core.addresses.Address)
    (rem : Option (fictionet_core.addresses.Address × U16)) (rand : U32) :
    Udp.select_ephemeral mem s addr rem rand =
    Udp.select_ephemeral mem { s with rows := r0 } addr rem rand := by
  have loopEq : ∀ (k : Nat) (remCnt : U32) (port : U16), remCnt.val = k →
      Udp.select_ephemeral_loop mem s addr rem port remCnt =
      Udp.select_ephemeral_loop mem { s with rows := r0 } addr rem port remCnt := by
    intro k; induction k with
    | zero =>
      intro remCnt port hk
      have hng : ¬ remCnt > 0#u32 := by scalar_tac
      rw [Udp.select_ephemeral_loop, Udp.select_ephemeral_loop]; simp [hng]
    | succ k ih =>
      intro remCnt port hk
      have hgt : remCnt > 0#u32 := by scalar_tac
      rw [Udp.select_ephemeral_loop, Udp.select_ephemeral_loop]; simp only [hgt, ↓reduceIte]
      have hOv := port_overlaps_sameNonTx rows hSame { address := addr, port := port, remote := rem }
      obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (U32.sub_spec (x := remCnt) (y := 1#u32) (by scalar_tac))
      simp only [hOv, hr1, bind_ok]
      congr 1; funext bOv; cases bOv with
      | false => rfl
      | true =>
        simp only [↓reduceIte]; congr 1; funext p1
        exact ih r1 p1 (by rw [hr1v.1, hk]; rfl)
  unfold Udp.select_ephemeral
  congr 1; funext off32; congr 1; funext startPort
  congr 1; funext port
  exact loopEq EPHEMERAL_COUNT.val EPHEMERAL_COUNT port rfl

end RetainedBind

end StackGlue.Poll
