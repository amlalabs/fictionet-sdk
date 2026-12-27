import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_waiting_for_v6
import UdpLayer.Inv.Sim

/-! # Recording a deferred UDP send

Only the chosen socket can record a resolution wait, and only if its
send queue has a head datagram. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem waiting_for_v6_effect (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : Udp X M P R AD) (t : U128) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s t = ok s' ∧
      ((s' = s ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok none) ∨ ∃ sock,
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock) ∧
        s' = { s with rows := s'.rows } ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s'.rows =
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows ∧
        ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i =
          if i = s.chosen then
            ok (some (if sock.tx.len = 0#usize then sock else { sock with wait_v6 := .Resolving t }))
          else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i) := by
  obtain ⟨slot, back, access⟩ := rows.law.agree s.rows s.chosen
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
  rw [access.row_mut, Std.bind_ok, Std.uncurry_apply_pair]
  cases slot with
  | none =>
    rw [rows.none_back s.rows s.chosen back access.row_mut]
    exact ⟨s, rfl, Or.inl ⟨rfl, access.row⟩⟩
  | some sock =>
    let next := if sock.tx.len = 0#usize then sock else { sock with wait_v6 := .Resolving t }
    have run : (if (sock.tx.len != 0#usize) = true then
        ok ({ s with rows := back (some { sock with wait_v6 := .Resolving t }) } : Udp X M P R AD)
      else ok { s with rows := back (some sock) }) =
        ok { s with rows := back (some next) } := by
      by_cases empty : sock.tx.len = 0#usize
      · simp [next, empty]
      · have nonempty : (sock.tx.len != 0#usize) = true := bne_iff_ne.mpr empty
        simp only [next, empty, ↓reduceIte, nonempty]
    have write := rows.law.write s.rows s.chosen sock back access.row_mut next
    exact ⟨_, run, Or.inr ⟨sock, access.row, rfl, write.count, write.rows⟩⟩

end UdpLayerSim
