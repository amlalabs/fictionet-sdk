import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor

/-! # The tuple step of `sent` keeps the send buffer

`sent_tup_send_buffer`: the row the tuple step of `Conn::sent` answers has
the send buffer of the row it was given, read as `sent_tup_settings` reads
the settings. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-- The send buffer a tuple of `sent` carries. -/
def tupSendBuffer {B E : Type} : SentTup B E → ring.Ring B
  | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sendBuffer, _, _, _) => sendBuffer

/-- `tupSendBuffer` reads the send buffer's place. -/
theorem tupSendBuffer_mk {B E : Type} (t : SentTup B E) :
    tupSendBuffer t = t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-- The row a tuple answers has the tuple's send buffer. -/
theorem tupToConn_send_buffer {B E : Type} (t : SentTup B E) :
    (tupToConn t).send_buffer = tupSendBuffer t := by
  rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-- The tuple step keeps the send buffer. -/
theorem sent_tup_send_buffer {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool)
    (tup : SentTup B E)
    (htup : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc_in = ok tup) :
    (tupToConn tup).send_buffer = self5.send_buffer := by
  unfold sentTupStep at htup
  split at htup
  · obtain ⟨_, _, htup⟩ := bind_ok_inv htup
    obtain ⟨tup2, htup2, htup⟩ := bind_ok_inv htup
    have h2 : (tupToConn tup2).send_buffer = self5.send_buffer := by
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        have h6b : self6_t.send_buffer = self5.send_buffer := by
          split at hs6_t
          · rw [(sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest }
              self6_t plan prev_max end1 now hs6_t).1]
          · rw [← ok_inj hs6_t]
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        rw [← ok_inj htup2]
        exact h6b
      · rw [← ok_inj htup2]; rfl
    rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp only [uncurry_apply_pair] at htup
    obtain ⟨⟨_, _, _, _, _⟩, _, htup⟩ := bind_ok_inv htup; simp only [uncurry_apply_pair] at htup
    rw [← ok_inj htup, tupToConn_send_buffer, tupSendBuffer_mk]
    rw [tupToConn_send_buffer, tupSendBuffer_mk] at h2
    dsimp only at h2 ⊢
    rw [h2]
  · rw [← ok_inj htup]; rfl

end TcpLayerTopTimersBurstSent
