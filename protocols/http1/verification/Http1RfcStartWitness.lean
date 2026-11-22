import Http1RfcStart
import Http1RfcChunkWitness

/-! # Witnesses and mutants for the start-line and field-grammar theorems

Concrete octets for the theorems of `Http1RfcStart` (`GET / HTTP/1.1`,
`HTTP/1.1 200 OK`, the Host value `a`, the media type `text/plain`, the
protocol `h2`), and the refutation of each theorem with one translated
function broken. The acceptance file checks them; nothing else imports this
module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.Witness

/-- A slice holding `l`. -/
def slice (l : List U8) (h : l.length ≤ Usize.max) : Slice U8 :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList l, h⟩

theorem slice_val (l : List U8) (h : l.length ≤ Usize.max) : (slice l h).val = l :=
  Aeneas.Data.ListN.ListN.from_to_inverse

/-- `GET / HTTP/1.1` -/
def getLine : Slice U8 :=
  slice [71#u8, 69#u8, 84#u8, 32#u8, 47#u8, 32#u8, 72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8,
    46#u8, 49#u8] (by simp; scalar_tac)

/-- `HTTP/1.1 200 OK` -/
def okLine : Slice U8 :=
  slice [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8, 32#u8, 50#u8, 48#u8, 48#u8,
    32#u8, 79#u8, 75#u8] (by simp; scalar_tac)

/-- `a` -/
def hostA : Slice U8 := slice [97#u8] (by simp; scalar_tac)

/-- `text/plain` -/
def textPlain : Slice U8 :=
  slice [116#u8, 101#u8, 120#u8, 116#u8, 47#u8, 112#u8, 108#u8, 97#u8, 105#u8, 110#u8]
    (by simp; scalar_tac)

/-- `h2` -/
def h2 : Slice U8 := slice [104#u8, 50#u8] (by simp; scalar_tac)

theorem getLine_valid : ∃ rl : RequestLine, rl.Valid ∧
    rl.render = getLine.val.map (fun b : U8 => UInt8.ofNat b.val) := by
  rw [getLine, slice_val]
  have h : (Ref.parseRequestLine
      ([71#u8, 69#u8, 84#u8, 32#u8, 47#u8, 32#u8, 72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8,
        46#u8, 49#u8].map (fun b : U8 => UInt8.ofNat b.val))).isSome = true := by decide
  obtain ⟨rl, hrl⟩ := Option.isSome_iff_exists.mp h
  exact ⟨rl, (Ref.parseRequestLine_iff _ _).mp hrl⟩

theorem okLine_valid : ∃ sl : StatusLine, sl.Valid ∧
    sl.render = okLine.val.map (fun b : U8 => UInt8.ofNat b.val) := by
  rw [okLine, slice_val]
  have h : (Ref.parseStatusLine
      ([72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8, 32#u8, 50#u8, 48#u8, 48#u8,
        32#u8, 79#u8, 75#u8].map (fun b : U8 => UInt8.ofNat b.val))).isSome = true := by decide
  obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.mp h
  exact ⟨sl, (Ref.parseStatusLine_iff _ _).mp hsl⟩

theorem okLine_clean : true = (okLine.val.map (fun b : U8 => UInt8.ofNat b.val)).all
    (fun x => isWsp x || isVchar x || isObsText x) := by
  rw [okLine, slice_val]; decide

theorem hostA_value : hostValue (((hostA.val.take 1).drop 0).map (fun b : U8 => UInt8.ofNat b.val)) := by
  rw [hostA, slice_val]
  exact (Ref.hostValueB_iff _).mp (by decide)

theorem textPlain_media : mediaType (textPlain.val.map (fun b : U8 => UInt8.ofNat b.val)) := by
  rw [textPlain, slice_val]
  exact (Ref.mediaTypeB_iff _).mp (by decide)

theorem h2_protocol : protocol (h2.val.map (fun b : U8 => UInt8.ofNat b.val)) := by
  rw [h2, slice_val]
  refine ⟨[104, 50], [], by simp, ?_, ?_⟩
  · exact Http1Spec.token_of _ (by simp) (by decide)
  · exact Or.inl rfl

theorem h2_matches : ProtocolMatches (h2.val.map (fun b : U8 => UInt8.ofNat b.val))
    (h2.val.map (fun b : U8 => UInt8.ofNat b.val)) := by
  rw [h2, slice_val]
  refine ⟨[104, 50], [104, 50], [], Http1Spec.token_of _ (by simp) (by decide),
    Http1Spec.token_of _ (by simp) (by decide), by decide, Or.inl rfl, by simp, by simp⟩

/-- `b 0-1/2`, a Content-Range value. -/
def rangeB : Slice U8 :=
  slice [98#u8, 32#u8, 48#u8, 45#u8, 49#u8, 47#u8, 50#u8] (by simp; scalar_tac)

theorem rangeB_valid : ∃ cr, ContentRangeValue (rangeB.val.map (fun b : U8 => UInt8.ofNat b.val))
    cr ∧ cr.Valid := by
  rw [rangeB, slice_val]
  exact (Ref.contentRangeB_iff _).mp (by decide)

/-- `80`, a CONNECT port. -/
def port80 : Slice U8 := slice [56#u8, 48#u8] (by simp; scalar_tac)

theorem port80_digits : (((port80.val.take (2#usize).val).drop (0#usize).val).map
    (fun b : U8 => UInt8.ofNat b.val)).all isDigit = true := by
  rw [port80, slice_val]
  decide

theorem port80_bound : (2#usize).val ≤ port80.val.length := by
  rw [port80, slice_val]
  decide

theorem port80_valid : connectPortValid (((port80.val.take (2#usize).val).drop (0#usize).val).map
    (fun b : U8 => UInt8.ofNat b.val)) := by
  rw [port80, slice_val]
  unfold connectPortValid
  constructor <;> decide

/-! ## Refutations with one function broken -/

/-- `request_line` with its verdict flipped breaks `request_line_rfc`. -/
theorem request_line_refuted
    (claim : ∀ (line : Slice U8) (no_cr : Bool),
      ∃ r, (do let r ← http1.start.request_line line no_cr; ok { r with valid := !r.valid }) = ok r ∧
        (r.valid = true ↔ ∃ rl : RequestLine, rl.Valid ∧
          rl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val)) ∧
        ∀ rl : RequestLine, rl.Valid → rl.render = line.val.map (fun b : U8 => UInt8.ofNat b.val) →
          r.method_end.val = rl.method.length ∧ r.version.major.val = rl.version.major ∧
            r.version.minor.val = rl.version.minor) : False := by
  obtain ⟨r0, h0, hv0, -⟩ := request_line_rfc getLine false
  obtain ⟨r, hr, hv, -⟩ := claim getLine false
  rw [h0] at hr
  simp only [bind_ok, ok.injEq] at hr
  subst hr
  have h1 : r0.valid = true := hv0.mpr getLine_valid
  have h2 := hv.mpr getLine_valid
  simp [h1] at h2

end Http1Rfc.Witness
