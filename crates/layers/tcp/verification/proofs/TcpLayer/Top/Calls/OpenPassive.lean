import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff.ReportsAndUrgent

/-! # A passive OPEN that is taken

RFC 9293 section 3.9.1.1: "if the active/passive flag is set to passive, then this is a call to
LISTEN for an incoming connection". `open_passive_listens`: the row the answer names is in LISTEN,
under the generation it names, and belongs to its user. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp fictionet_interface_streams.tcp TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem open_passive_listens (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {slot : Usize}
    {port : U16} {bound : TcpBound} {«name» : TcpName}
    (ran : Tcp.host_call mem s now (.OpenPassive slot port bound) = ok (.Named «name», s')) :
    «name».row = slot ∧ ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows slot = ok (some row) ∧
      row.generation = «name».generation ∧ row.orphaned = false ∧ row.incarnation.state = .Listen := by
  rw [TcpEffect.Tcp.host_call_eq] at ran
  obtain ⟨⟨_, s1⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s1 slot port bound _ _).mp ran with
  | opened _ _ _ _ _ _ slot1 _ run =>
    cases (TcpEffect.open_passive_effect _ _ _ _ _ _ _ _ _).mp run with
    | listening _ reset refresh _ _ again =>
      rw [TcpEffect.reset_settings_eq] at reset
      obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ refresh
      rw [TcpEffect.listen_again_eq] at again
      cases Library.ok_inj reset
      cases Library.ok_inj again
      exact ⟨rfl, _, ((laws.rows.2.1 _ _ _ _ slot1 _).2 slot).trans (ite_eq_left rfl), rfl, rfl, rfl⟩

#print axioms open_passive_listens

end TcpTop
