import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_waiting_for_v6
import StorageLaws

/-! # Recording a deferred TCP output

Only a prepared connection row can acquire a resolution waiter.
The reset path and the empty prepared path have no connection to mark. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

/-- Record the token on the prepared connection and keep the other rows. -/
theorem waiting_for_v6_effect (s : Tcp M B E R O) (t : U64)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∃ s', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s t = ok s' ∧
      (s' = s ∨ ∃ i conn,
        s.prepared = .Row i ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some conn) ∧
        s' = { s with rows := s'.rows } ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
        ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
          if j = i then ok (some { conn with incarnation.wait_v6 := t })
          else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
  cases prepared : s.prepared with
  | Nothing | Reset => exact ⟨s, rfl, Or.inl rfl⟩
  | Row i =>
    obtain ⟨slot, back, read, edit⟩ := rows.1 s.rows i
    dsimp only
    rw [edit, Std.bind_ok, Std.uncurry_apply_pair]
    cases slot with
    | none =>
      rw [rows.2.2.2 s.rows i back edit]
      refine ⟨s, ?_, Or.inl rfl⟩
      cases s
      cases prepared
      rfl
    | some conn =>
      obtain ⟨count, readBack⟩ := rows.2.1 s.rows i conn back edit
        { conn with incarnation.wait_v6 := t }
      exact ⟨_, rfl, Or.inr ⟨i, conn, rfl, read, rfl, count, readBack⟩⟩

end TcpEffect
