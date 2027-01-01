import TcpWork.Calls.TcpEarliest
import TcpWork.Calls.OutputConnPlan
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_wake
import StackWork.Tcp.Facts.Tables
import StackWork.Tcp.Bounds

/-! # The work of `wake`, bounded

`wake` walks the `n` rows and plans each row that owes a segment once
(`Tcp.earliest.work`). Under the invariant each row's plan takes at most
`planBound` (`output.Conn.plan.work`): its SACKed runs fit their `R`
places, its flight its `F` places, and a synchronized row's SND.NXT lies
within its send buffer's `S` octets and two of SND.UNA (`row_tables`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A row of the table under the invariant plans within `planBound`. -/
theorem plan_work_of_inv {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {R F S : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hS : ∀ i row, SlotSome mem s i row →
      ((bufLaw laws).view row.send_buffer.storage).length ≤ S) :
    ∀ j row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) → ∀ r,
      Bounded (fictionet_layer_tcp.Counted.output.Conn.plan
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with reset := r }) (planBound R F S) := by
  intro j row hj r
  have lt : j.val < n.val := by
    by_contra ge
    rw [laws.rows.2.2.1 s.rows n j hn (by omega)] at hj
    simp at hj
  have slot : SlotSome mem s j row := ⟨n, hn, lt, hj⟩
  obtain ⟨hs, -, hf, hb, ho⟩ := row_tables inv slot
  have hsR := hR j row slot
  have hfF := hF j row slot
  have hbS := hS j row slot
  refine (fictionet_layer_tcp.Counted.output.Conn.plan.work _ _ _ _ { row with reset := r }
    ((S + 3) * (13 + 15 * F + 2 * R)) ?_).mono ?_
  · intro hopen
    have hst : fictionet_layer_tcp.Counted.PlansOpen row.incarnation.state := hopen
    have hft : HasFourTuple row.incarnation.state := by
      rcases hst with e | e | e | e | e | e <;> rw [e] <;> trivial
    have hout := ho hft
    show (row.incarnation.send.next.val - row.incarnation.send.una.val + 1) *
      (13 + 15 * row.flight.len.val + 2 * row.sacked.len.val) ≤ _
    exact Nat.mul_le_mul (by omega) (by omega)
  · show 165 + 12 * row.sacked.len.val + _ ≤ _
    unfold planBound
    omega

theorem tcp_wake_bounded {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {R F S : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hS : ∀ i row, SlotSome mem s i row →
      ((bufLaw laws).view row.send_buffer.storage).length ≤ S) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s) (wakeBound n.val R F S) := by
  have earliest := fictionet_layer_tcp.Counted.Tcp.earliest.work mem s n (planBound R F S) hn
    (plan_work_of_inv inv hn hR hF hS)
  unfold fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
  exact (Bounded.bind_tick earliest).mono (by unfold wakeBound; omega)

end StackWork.Tcp
