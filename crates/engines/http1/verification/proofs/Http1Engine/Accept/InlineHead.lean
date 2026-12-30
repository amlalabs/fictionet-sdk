module
public import Http1Engine.Effect.Http1.TakeBelow
import all FictionetCore.Groups.byte_stream_octets_Octets_backing_len
import all FictionetCore.Groups.byte_stream_octets_Octets_len
import all FictionetCore.Groups.byte_stream_octets_Short_impl_len
import all FictionetCore.Groups.byte_stream_octets_Short_new
import all FictionetCore.Groups.byte_stream_octets_Short_room
@[expose] public section

/-! # Inline octets for an ordinary fixed-length request head -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core.byte_stream.octets

namespace Http1AcceptanceInlineHead

/-- The first request head in the engine's stream conformance test. -/
def headText : String := "POST /a HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\n\r\n"

def headBytes : List U8 := headText.toList.map fun c =>
  let b := c.toNat.toUInt8
  U8.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)

theorem headBytes_length : headBytes.length = 48 := by decide

def headSlice : Slice U8 := Slice.from headBytes (by rw [headBytes_length]; scalar_tac)

def shortOfOk (result : Result Short) (success : ∃ s, result = ok s) : Short := by
  have succeeds : ∃ s, result.match = .ok s := by
    obtain ⟨s, rfl⟩ := success
    exact ⟨s, rfl⟩
  generalize read : result.match = view at succeeds
  cases view
  case ok s => exact s
  all_goals
    exfalso
    obtain ⟨s, hs⟩ := succeeds
    cases hs

def shortHead : Short := {
  shortOfOk Short.new (by exact ⟨_, rfl⟩) with
  len := 48#usize
  octets := Array.make 64#usize (headBytes ++ List.replicate 16 0#u8) (by simp [headBytes_length])
}

def headOctets : Octets Unit := .Short shortHead

theorem headOctets_bytes (aR : core.convert.AsRef Unit (Slice U8)) :
    Octets.bytes aR headOctets = ok headSlice := by
  have fits : shortHead.len.val ≤ shortHead.octets.val.length := by
    rw [Array.property]
    decide
  obtain ⟨bytes, read, data⟩ := Http1EngineLengthBody.short_bytes_run aR shortHead fits
  rw [headOctets, read]
  congr 1
  apply Slice.ext
  change bytes.val = headBytes
  change bytes.val = (headBytes ++ List.replicate 16 0#u8).take 48 at data
  rw [← headBytes_length, List.take_left] at data
  exact data

theorem headOctets_len (aR : core.convert.AsRef Unit (Slice U8)) :
    Octets.len aR headOctets = ok 48#usize := by rfl

theorem headOctets_backing_len (aR : core.convert.AsRef Unit (Slice U8)) :
    Octets.backing_len aR headOctets = ok 0#usize := by rfl

theorem take_head {H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef Unit (Slice U8)) (aM : core.convert.AsMut Unit (Slice U8))
    (cB : core.clone.Clone Unit) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s : Http1 Unit H K C HEAD LINES PENDING USER WIRE)
    (initial : s.now = s.last_activity) (off : s.config.idle_timeout = none)
    (empty : s.segment = none) (room : 48#usize ≤ s.config.stream_segment) :
    ∃ held, rules.Http1.receive_stream aR aM cB hH kK cC s (.Data headOctets) =
      ok { s with segment := some held } ∧ held.bytes = headOctets ∧ held.«at» = 0#usize := by
  refine Http1EngineRuns.take_below_data aR aM cB hH kK cC s headOctets 48#usize 0#usize
    (headOctets_len aR) (headOctets_backing_len aR) initial off ?_
  have nonnegative : 0#usize ≤ s.config.stream_backing := by scalar_tac
  simp [empty, core.option.Option.is_some, not_lt_of_ge room, not_lt_of_ge nonnegative]

end Http1AcceptanceInlineHead
