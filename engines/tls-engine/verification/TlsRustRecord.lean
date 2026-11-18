import FictionetEngineTls.Groups.record_decode
import TlsRecordCodec

open Aeneas Aeneas.Std Result
open fictionet_engine_tls

namespace TlsRust

def byte (x : U8) : UInt8 := UInt8.ofNat x.val

@[simp] theorem byte_toNat (x : U8) : (byte x).toNat = x.val := by
  simp [byte, Nat.mod_eq_of_lt x.lt_succ_max]

def bytes (wire : Slice U8) : Tls.Bytes := wire.val.map byte

def frame (wire : Slice U8) : core.result.Result record.Header record.FrameError →
    Except UInt8 Tls.TLSPlaintext
  | .Ok header => .ok ⟨byte header.kind, UInt16.ofNat header.version.val, (bytes wire).drop 5⟩
  | .Err .Overflow => .error 22
  | .Err .Length => .error 50

private theorem decode_short (wire : Slice U8) (short : wire.val.length < 5) :
    record.decode wire = ok (.Err .Length) := by
  have guard : Slice.len wire < record.HEADER := by
    simp [record.HEADER]
    scalar_tac
  simp [record.decode, guard]

private theorem spec_short (wire : Slice U8) (short : wire.val.length < 5) :
    TlsEngine.decodeRecord (bytes wire) = .error 50 := by
  have size : (bytes wire).length < 5 := by simpa [bytes] using short
  unfold TlsEngine.decodeRecord
  split
  · simp_all
    omega
  · rfl

/-- The translated raw decoder preserves the full envelope on success and
uses the specified alert on failure. This holds for every input slice. -/
theorem decode_agrees (wire : Slice U8) :
    record.decode wire ⦃ result => frame wire result = TlsEngine.decodeRecord (bytes wire) ∧
      ∀ header, result = .Ok header → header.length.val = (bytes wire).length - 5 ⦄ := by
  by_cases short : wire.val.length < 5
  · rw [decode_short wire short, spec_short wire short]
    simp [frame]
  · obtain ⟨kind, vh, vl, lh, ll, body, hbytes⟩ :
        ∃ kind vh vl lh ll body, wire.val = kind :: vh :: vl :: lh :: ll :: body := by
      cases h : wire.val with
      | nil => simp_all
      | cons k tail =>
        rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
        all_goals simp_all
    have guard : ¬ Slice.len wire < record.HEADER := by
      simp [record.HEADER]
      scalar_tac
    unfold record.decode
    rw [ite_eq_right guard]
    simp only [record.HEADER, record.CIPHERTEXT_LIMIT]
    step*
    all_goals simp_all [frame, bytes, TlsEngine.decodeRecord]

def overflowWire : Slice U8 := Slice.from [23#u8, 3#u8, 3#u8, 65#u8, 1#u8] (by scalar_tac)

def applicationWire : Slice U8 := Slice.from [23#u8, 3#u8, 3#u8, 0#u8, 1#u8, 42#u8]
  (by scalar_tac)

theorem overflow_witness : record.decode overflowWire = ok (.Err .Overflow) := by
  have run := decode_agrees overflowWire
  cases decoded : record.decode overflowWire with
  | ret out =>
    cases out with
    | Ok _ => simp_all [frame, overflowWire, bytes, byte, TlsEngine.decodeRecord]
    | Err error => cases error <;> simp_all [frame, overflowWire, bytes, byte, TlsEngine.decodeRecord]
  | vis _ _ => simp_all
  | div => simp_all

theorem application_witness : ∃ result, record.decode applicationWire = ok result ∧
    frame applicationWire result = .ok ⟨23, 771, [42]⟩ := by
  have run := decode_agrees applicationWire
  cases decoded : record.decode applicationWire <;> simp_all [applicationWire, bytes, byte,
    TlsEngine.decodeRecord]

end TlsRust
