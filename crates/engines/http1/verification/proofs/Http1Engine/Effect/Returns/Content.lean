import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryWriterPublic
import Http1Engine.Effect.Returns.SendPiece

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

theorem send_data_returns (held : RetryQueues s) (safe : WriterSafe s)
    (space : s.wire_octets.val + s.config.piece.val ≤ Usize.max) (bytes : Octets B) :
    Returns (rules.Http1.send_data aR aM cB hH kK cC s bytes) := by
  simp only [Returns, send_data_iff]
  cases hw : s.write with
  | Ready => exact ⟨_, .notBody (.inl hw) rfl⟩
  | Ended => exact ⟨_, .notBody (.inr hw) rfl⟩
  | Body w =>
    let n := OctetsProofs.length bytes
    have size : Octets.len aR bytes = ok n := OctetsProofs.len_spec aR bytes
    cases allow : w.content_allowed
    case false => exact ⟨_, .disallowed w n hw size allow rfl⟩
    by_cases zero : n = 0#usize
    · exact ⟨_, .zeroLen w hw (size.trans (congrArg ok zero)) allow rfl⟩
    by_cases large : n > s.config.piece
    · exact ⟨_, .overPiece w n hw size allow zero large rfl⟩
    have fit : s.wire_octets.val + n.val ≤ Usize.max := by scalar_tac
    obtain ⟨before, made⟩ : Returns Short.new := ⟨_, rfl⟩
    obtain ⟨⟨out, back⟩, room⟩ := short_room before
    refine (content kK s.encoder n out).elim fun result encoded => ?_
    obtain ⟨answer, enc, data⟩ := result
    cases left : w.left with
    | none =>
      cases answer with
      | Err err =>
        exact ⟨_, .noneContentErr w n before out data back err enc hw size allow zero large
          left made room encoded rfl⟩
      | Ok pref =>
        obtain ⟨mid, ⟨sent⟩⟩ := send_piece aR aM cB hH kK cC s held fit size room encoded
        exact ⟨_, .noneSent w n before mid hw size allow zero large left made sent rfl⟩
    | some remaining =>
      let wide := UScalar.cast .U64 n
      by_cases over : wide > remaining
      · exact ⟨_, .overLeft w n remaining wide hw size allow zero large left rfl over rfl⟩
      obtain ⟨rest, sub, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := remaining) (y := wide) (by scalar_tac))
      cases answer with
      | Err err =>
        exact ⟨_, .someContentErr w n remaining wide rest before out data back err enc hw
          size allow zero large left rfl over sub made room encoded rfl⟩
      | Ok pref =>
        obtain ⟨mid, ⟨sent⟩⟩ := send_piece aR aM cB hH kK cC s held fit size room encoded
        by_cases empty : rest = 0#u64
        case neg =>
          exact ⟨_, .someKeep w n remaining wide rest before mid hw size allow zero large
            left rfl over sub empty made sent rfl⟩
        subst rest
        have queued := send_data_sent_retryQueues aR aM cB hH kK cC held size sent
        have current := (WriterSafe.sent aR aM cB hH kK cC rfl sent
          (WriterSafe.watch (request := false) safe)).1
        refine (finish_body kK current.encoderSafe out).elim fun result finish => ?_
        obtain ⟨r, e, buf⟩ := result
        have check : Returns (core.result.Result.is_ok r) := by cases r <;> exact ⟨_, rfl⟩
        obtain ⟨finished, checked⟩ := check
        let final := { w with left := some 0#u64, waiting := none, sent := true }
        obtain ⟨after, done⟩ := finish_sending_returns aR aM cB hH kK cC
          (s := { mid with encoder := e, write := .Body final, overrun := mid.overrun || !finished })
          queued current.1 final
        exact ⟨_, .someFinish w n remaining wide before mid after out buf back r e finished
          hw size allow zero large left rfl over sub made sent room finish checked done rfl⟩

end Http1EngineReturns
