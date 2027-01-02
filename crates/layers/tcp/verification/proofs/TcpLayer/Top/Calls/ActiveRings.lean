import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.StartSending
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff.ReportsAndUrgent
import TcpLayer.Top.Calls.EmptyRing

/-! # The rings of a row after an active OPEN -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Both rings are empty and take all of the row's memory, and the window scale offered is the one for that memory. -/
theorem active_row_rings (law : PoolProofs.Lawful bR bM) {row next : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (ran : user.Conn.open_active_with_mtu bR bM eR eM row ends now generation mtu = ok (.Ok (), next)) :
    next.send_buffer = emptyRing law row.send_buffer.storage ∧
      next.recv_buffer = emptyRing law row.recv_buffer.storage ∧
      output.shift_for (Slice.len (law.view row.recv_buffer.storage)) = ok next.incarnation.agreed.receive_shift := by
  cases TcpEffect.open_active_with_mtu_to_run bR bM eR eM ran with
  | opened _ reset _ _ _ _ start _ refresh =>
    rw [TcpEffect.reset_settings_eq] at reset
    obtain rfl := Library.ok_inj reset
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ refresh
    cases TcpEffect.start_sending_to_run bR bM eR eM start with
    | started seat _ send _ recv _ capacity shift _ _ settle idle again =>
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ again
      rw [TcpEffect.start_idle_eq] at idle
      obtain rfl := Library.ok_inj idle
      rw [TcpLayerSettleIdle.settle_idle_eq] at settle
      obtain rfl := Library.ok_inj settle
      rw [reset_ring law] at send recv
      obtain rfl := Library.ok_inj send
      obtain rfl := Library.ok_inj recv
      rw [TcpEffect.capacity_eq] at capacity
      obtain rfl := Library.ok_inj capacity
      cases TcpEffect.seat_iss_to_run bR bM eR eM seat <;> exact ⟨rfl, rfl, shift⟩

end TcpTop
