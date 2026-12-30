import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryQueueBody
import Http1Engine.Effect.Http1.RetryFinishSending
import Http1Engine.Effect.Returns.BodyEncoder
import Http1Engine.Effect.Returns.RoomAbove

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineRuns
open fictionet_core.byte_stream.octets

theorem piece_fits (live : s.connection.live = true)
    (room : rules.Http1.room_above aR aM cB hH kK cC s = ok true) :
    s.wire_octets.val + s.config.piece.val ≤ Usize.max := by
  rw [rules.Http1.room_above, takes_command_eq, ite_eq_left live] at room
  cases (command_room_iff aR aM cB hH kK cC s true).mp room with
  | noRoom _ _ _ eq | wireOver _ _ _ _ eq | pieceShort _ _ _ _ _ _ _ eq => cases eq
  | checked _ _ _ _ _ sub fits _ _ _ =>
    have := Http1EngineLengthBody.usub_ok sub
    scalar_tac

private theorem send_counter {next w}
    (sent : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    next.wire_octets = s.wire_octets := by
  cases (send_iff aR aM cB hH kK cC _ _ _).mp sent with
  | front _ _ same | queued _ _ _ _ _ same | overrun _ _ _ _ _ _ same => subst next; rfl

theorem send_piece {bytes : Octets B} {length : Usize} {before out back pref e data}
    (held : RetryQueues s) (fits : s.wire_octets.val + length.val ≤ Usize.max)
    (size : Octets.len aR bytes = ok length)
    (room : Short.room before = ok (out, back))
    (made : fictionet_proto_http1.http1.encoder.Encoder.content kK s.encoder length out =
      ok (.Ok pref, e, data)) :
    ∃ next, Nonempty (SendDataSent aR aM cB hH kK cC s next bytes length before) := by
  let first := { s with encoder := e }
  have start : ∃ mid,
      (if pref != 0#usize then do
        let kept ← Short.keep (back data) pref
        rules.Http1.send aR aM cB hH kK cC first (.Octets (.Short kept) false)
       else ok first) = ok mid ∧ RetryQueues mid ∧ mid.wire_octets = s.wire_octets := by
    split
    · obtain ⟨kept, keep⟩ := short_keep (back data) pref
      obtain ⟨mid, sent⟩ := send_returns aR aM cB hH kK cC (s := first) held (.Octets (.Short kept) false)
      rw [keep, bind_ok]
      exact ⟨mid, sent, send_retryQueues aR aM cB hH kK cC (s := first) held sent,
        send_counter aR aM cB hH kK cC first sent⟩
    · exact ⟨first, rfl, held, rfl⟩
  obtain ⟨s1, hs1, valid, same⟩ := start
  obtain ⟨s2, hs2⟩ := send_returns aR aM cB hH kK cC valid (.Octets bytes true)
  have unchanged := (send_counter aR aM cB hH kK cC s1 hs2).trans same
  obtain ⟨wire_oct, hwire, _⟩ := Http1Bridge.usize_add_ok s2.wire_octets length (by rwa [unchanged])
  have queued := content_queued aR aM cB hH kK cC valid size hs2 hwire
  refine (content_end kK s2.encoder out).elim fun result hce => ?_
  obtain ⟨r1, e1, buf⟩ := result
  have suffix : Returns (sendDataSuffix aR aM cB hH kK cC s2 e1 wire_oct back buf r1) := by
    cases r1 with
    | Err _ => exact ⟨_, rfl⟩
    | Ok n =>
      simp only [sendDataSuffix]
      split
      · obtain ⟨_, keep⟩ := short_keep (back buf) n
        rw [keep, bind_ok]
        exact send_returns aR aM cB hH kK cC (by exact queued) _
      · exact ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ := suffix
  exact ⟨_, ⟨{
    s0 := out, room_back := back, hroom0 := room, pref, e, s0' := data, hcont := made,
    s1, hs1, s2, hs2, wire_oct, hwire, s2_sl := out, room_back1 := back, hroom1 := room,
    r1, e1, s3_sl := buf, hce, s3, hs3, hact := active_eq aR aM cB hH kK cC s3 }⟩⟩

end Http1EngineReturns
