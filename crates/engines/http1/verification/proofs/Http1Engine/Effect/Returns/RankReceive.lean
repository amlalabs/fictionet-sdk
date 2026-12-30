import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.RankRead
import Http1Engine.Effect.Returns.RankSegment
import Http1Engine.Effect.Returns.RankCarry

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts

private theorem read_guard {piece : Held B} {len : Usize}
    (size : fictionet_core.byte_stream.octets.Octets.len aR piece.bytes = ok len)
    (guarded : ¬(piece.at ≥ len) ∨ s.reading.again = true) :
    ¬(piece.at ≥ OctetsProofs.length piece.bytes) ∨ s.reading.again = true := by
  rw [OctetsProofs.len_spec, ok_eq_ok] at size
  rwa [size]

theorem message_less (safe : WriterSafe s) (mode : readingMessages s.read = 1)
    (live : next.connection.live = true) (openLine : next.below ≠ .Failed)
    (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (true, next)) : Less next s := by
  have seen := WriterSafe.watch (request := false) safe
  cases (read_message_iff ..).mp run with
  | eos _ eof => exact eof_less aR aM cB hH kK cC safe eof
  | release => exact release_less aR aM cB hH kK cC (by assumption)
  | extra =>
    rename_i extra eq
    cases eq
    have close := extra_effect aR aM cB hH kK cC _ _ extra
    rw [(close_core aR aM cB hH kK cC _ _ close).not_live] at live
    contradiction
  | stepped piece _ _ size guarded started _ _ _ _ _ _ _ post eq =>
    cases eq
    exact read_step_less aR aM cB hH kK cC safe mode (fun _ => started) rfl rfl live openLine
      (read_guard aR (piece := piece) size guarded) post
  | startedServer piece _ _ size guarded _ _ _ start _ _ _ _ _ _ _ post eq =>
    cases eq
    refine read_step_less aR aM cB hH kK cC ?_ mode ?_ (by rfl) (by rfl) live openLine
      (read_guard aR (piece := piece) size guarded) post
    · exact (seen.decoder (seen.ready.begin start)).1
    · exact fun away => absurd (begin_head start) away
  | startedClient piece _ _ size guarded _ _ _ _ _ start _ _ _ _ _ _ _ post eq =>
    cases eq
    refine read_step_less aR aM cB hH kK cC ?_ mode ?_ (by rfl) (by rfl) live openLine
      (read_guard aR (piece := piece) size guarded) post
    · exact (seen.decoder (seen.ready.response start)).1
    · rw [Http1BridgeDecoder.response_spec] at start
      exact fun away => absurd (begin_head start) away

theorem receive_less (safe : WriterSafe s)
    (live : next.connection.live = true) (openLine : next.below ≠ .Failed)
    (run : rules.Http1.receive aR aM cB hH kK cC s = ok (true, next)) : Less next s := by
  cases (receive_iff ..).mp run with
  | notReadable _ eq => cases eq
  | readHead _ read message | readBody _ _ read _ message =>
    exact message_less aR aM cB hH kK cC safe (by rw [read]; rfl) live openLine message
  | receiveData => exact receive_data_less aR aM cB hH kK cC (by assumption)
  | pausedEos _ _ eof | discardEos _ _ _ eof => exact eof_less aR aM cB hH kK cC safe eof
  | discardUnread _ _ _ _ unread _ ran eq =>
    cases eq
    exact discard_less aR aM cB hH kK cC unread ran
  | discardRelease _ _ _ _ _ release | endedRelease _ _ release =>
    exact release_less aR aM cB hH kK cC release

end Http1EngineReturns
