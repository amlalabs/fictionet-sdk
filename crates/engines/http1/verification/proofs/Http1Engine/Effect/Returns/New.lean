import Millis
import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.RoomAbove
import Http1Engine.Effect.Http1.RetryOfferInit
import Http1BridgeEncoderState
import Queue

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

open fictionet_proto_http1

private theorem fits_returns (HEAD LINES PENDING USER WIRE : Usize) (cfg : Config) (server : Bool) :
    Returns (Http1.fits HEAD LINES PENDING USER WIRE aR aM cB hH kK cC cfg server) := by
  simp only [Http1.fits, reserve_writes, bind_ok]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  obtain ⟨_, sub, _⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := USER) (y := 5#usize) (by scalar_tac))
  simp only [sub, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | split

private theorem decoder_returns (HEAD LINES : Usize) (cfg : Config) (server : Bool) :
    Returns (if server then http1.decoder.Decoder.impl.server HEAD LINES cfg.decoder
      else http1.decoder.Decoder.client HEAD LINES cfg.decoder) := by
  have same : (if server then http1.decoder.Decoder.impl.server HEAD LINES cfg.decoder
      else http1.decoder.Decoder.client HEAD LINES cfg.decoder) =
      http1.decoder.Decoder.new HEAD LINES cfg.decoder server := by cases server <;> rfl
  obtain ⟨_, cap, _⟩ := Http1BridgeDecoder.max_response_spec cfg.decoder.limits
  simp only [same, Http1DecoderBody.new_eq, Http1BridgeDecoder.fits_spec, bind_ok]
  split
  · cases server <;>
      simp [Returns, http1.lines.Scanner.new, http1.lines.Rows.new,
        http1.chunk_line.ChunkLine.new, http1.numeral.Numeral.new, http1.decoder.bounds, cap]
  · exact ⟨_, rfl⟩

theorem new_returns (HEAD LINES PENDING USER WIRE : Usize)
    (opened : fictionet_core.Time) (cfg : Config) (server : Bool) (knowledge : K) (clock : C) :
    Returns (Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened cfg server knowledge clock) := by
  obtain ⟨_, fits⟩ := fits_returns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE cfg server
  obtain ⟨_, decode⟩ := decoder_returns HEAD LINES cfg server
  obtain ⟨_, encode, _⟩ :=
    Http1Bridge.Encoder.new_spec (LINES := LINES) kK knowledge cfg.decoder.limits
  obtain ⟨_, table, _⟩ := TableProofs.new_spec U64 (Exchange H) PENDING
  obtain ⟨_, wire, _⟩ := QueueProofs.new_spec (Wire B) WIRE
  obtain ⟨_, user, _⟩ := QueueProofs.new_spec (Event B) USER
  simp only [Http1.new, fits, Machines.as_micros_eq, decode, encode, table, wire, user, connection.Rules.new, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | split

end Http1EngineReturns
