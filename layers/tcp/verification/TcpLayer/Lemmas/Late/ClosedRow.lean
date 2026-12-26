import Library
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # The state of a row that ends

`close_row` leaves the row CLOSED, and `passive_back_to_listen` leaves it in LISTEN. The summary bits hold no state. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E}

theorem closed_row (run : arrive.Conn.close_row iR iM eR eM row = ok out) : out.incarnation.state = .Closed := by
  rw [TcpEffect.close_row_eq] at run
  exact Library.ok_inj run ▸ rfl

theorem listening_row (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out) :
    out.incarnation.state = .Listen := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row out).mp run with
  | mk listen =>
    rw [TcpEffect.listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> rfl

theorem refreshed_state (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) :
    out.incarnation.state = row.incarnation.state := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  exact congrArg (·.incarnation.state) (Library.ok_inj (run.symm.trans shaped))

end TcpLayerLate
