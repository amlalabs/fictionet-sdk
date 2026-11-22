import RfcAcceptance
import ProtoHttp2Small
import ProtoHttp2Emit
import Http2Wire
import ProtoHttp2Top

/-! # RFC acceptance: HTTP/2 framing

The top theorems of `protocols/http2`, each checked against the HTTP/2 spec
(`rfc/http2`: `Http2ProtoSpec`, and the frame properties of `Http2Wire`),
and the coverage of the spec's codec rules. Each mutant gives a wrong answer
that the spec rules out on one concrete input. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

namespace ProtoHttp2Acceptance

/-- A slice of octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

/-- The 24 octets of the client magic, RFC 9113 §3.4. -/
def magic : List U8 :=
  [80#u8, 82#u8, 73#u8, 32#u8, 42#u8, 32#u8, 72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 50#u8,
   46#u8, 48#u8, 13#u8, 10#u8, 13#u8, 10#u8, 83#u8, 77#u8, 13#u8, 10#u8, 13#u8, 10#u8]

#rfc_acceptance ProtoHttp2.preface_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant http2.Preface.parse := fun _ => ok (.Err .Cut))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl magic)
    rw [Result.ok.injEq] at hr
    subst hr
    revert hm
    decide)
  (pin := 12936339775727444829)

/-- SETTINGS_MAX_FRAME_SIZE = 16384, the smallest value §6.5.2 allows. -/
def frameSize : List U8 := [0#u8, 5#u8, 0#u8, 0#u8, 64#u8, 0#u8]

#rfc_acceptance ProtoHttp2.setting_parse_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant http2.Setting.parse := fun _ => ok (.Err .Cut))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl frameSize)
    rw [Result.ok.injEq] at hr
    subst hr
    revert hm
    decide)
  (pin := 5943365871808015961)

/-- A SETTINGS frame header with an empty payload on stream 0. -/
def settingsHeader : http2.FrameHeader := ⟨0#u32, 4#u8, 0#u8, 0#u32⟩

#rfc_acceptance ProtoHttp2.header_emitter_rfc
  (witness := ⟨settingsHeader, trivial⟩)
  (mutant http2.FrameHeader.emitter := fun _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim settingsHeader
    rw [Result.ok.injEq] at hr
    subst hr
    revert hm
    decide)
  (pin := 17344753783028374150)

/-- An empty SETTINGS frame on stream 0, RFC 9113 §6.5: a whole frame. -/
def emptySettings : List U8 := [0#u8, 0#u8, 0#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

/-! The refutation is a reader that ignores every octet, on an empty
SETTINGS frame, which the spec splits off whole: the claim needs a frame or
a refusal for it, and that reader gives neither. -/

#rfc_acceptance ProtoHttp2.frame_reader_rfc
  (witness := ⟨[], trivial⟩)
  (mutant http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, o, s', hrun, hnext, hm⟩ := claim emptySettings
    have hsplit : Http2.splitFrame (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) emptySettings) =
        some (⟨0, 4, 0, false, 0⟩, [], []) := by decide
    rw [hsplit] at hm
    simp [ProtoHttp2.parser_eq, emptySettings, List.foldlM_cons] at hrun
    subst hrun
    rw [ProtoHttp2.next_eq] at hnext
    simp only [Result.ok.injEq, Prod.mk.injEq] at hnext
    obtain ⟨ho, -⟩ := hnext
    rw [← ho] at hm
    exact hm)
  (pin := 4914376246700724604)

/-- The first four octets of a SETTINGS frame header: its type is known, the
frame is not complete. -/
def settingsStart : List U8 := [0#u8, 0#u8, 0#u8, 4#u8]

/-! The refutation is a reader that ignores every octet: on the start of a
SETTINGS frame it gives nothing, and ending the input is then fine. -/

#rfc_acceptance ProtoHttp2.incomplete_settings_rfc
  (witness := ⟨settingsStart, by decide, trivial⟩)
  (mutant http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, o, s', hrun, hnext, -, hend⟩ := claim settingsStart (by decide)
    simp [ProtoHttp2.parser_eq, settingsStart, List.foldlM_cons] at hrun
    subst hrun
    rw [ProtoHttp2.next_eq] at hnext
    simp only [Result.ok.injEq, Prod.mk.injEq] at hnext
    obtain ⟨ho, -⟩ := hnext
    obtain ⟨e, s'', he⟩ := hend ho.symm
    rw [ProtoHttp2.stop_eq _ ProtoHttp2.fits_c0] at he
    simp [ProtoHttp2.c0] at he)
  (pin := 1708537262489411657)

end ProtoHttp2Acceptance

#rfc_coverage (spec := Http2ProtoSpec, Http2Wire)
  Http2.clientMagic => ProtoHttp2.preface_rfc
  Http2.decodeSettings => ProtoHttp2.setting_parse_rfc
  Http2.settingValueViolations => ProtoHttp2.setting_parse_rfc
  Http2.SettingId.ofNat => ProtoHttp2.setting_parse_rfc
  Http2.parseHeader => ProtoHttp2.frame_reader_rfc
  Http2.encodeHeader => ProtoHttp2.header_emitter_rfc
  Http2.splitFrame => ProtoHttp2.frame_reader_rfc
  Http2.decodeFrame => ProtoHttp2.frame_reader_rfc
  Http2.decodeBody => ProtoHttp2.frame_reader_rfc
  Http2.structurallyValid => ProtoHttp2.frame_reader_rfc
  Http2.structuralViolations => ProtoHttp2.frame_reader_rfc
  Http2.padViolations => ProtoHttp2.frame_reader_rfc
  Http2.splitPadded => ProtoHttp2.frame_reader_rfc
  Http2.decodePriority => ProtoHttp2.frame_reader_rfc
  Http2.frameViolations => ProtoHttp2.frame_reader_rfc
  Http2.headerViolations => not covered
  Http2.padHeaderViolations => not covered
  Http2.streamIdViolations => ProtoHttp2.frame_reader_rfc
  Http2.DecodeAllowed => ProtoHttp2.frame_reader_rfc
  Http2.ReadAllowed => ProtoHttp2.frame_reader_rfc
  Http2.encode => not covered
  Http2.Frame.payload => not covered
  Http2.Frame.header => not covered
  Http2.Frame.flagBits => not covered
  Http2.encodePriority => not covered
  Http2.padPrefix => not covered
  Http2.padSuffix => not covered
  Http2.FrameHeader.inRange => ProtoHttp2.header_emitter_rfc
  Http2.FrameHeader.sendValid => ProtoHttp2.header_emitter_rfc
  Http2.FrameType.definedFlags => ProtoHttp2.header_emitter_rfc
  Http2.padSendViolations => not covered
  Http2.prioritySendViolations => not covered
  Http2.settingSendViolations => not covered
  Http2.incompleteSettings => ProtoHttp2.incomplete_settings_rfc
  Http2.ErrorCode.ofNat => ProtoHttp2.frame_reader_rfc
  Http2.ErrorCode.toNat => not covered
  Http2.ErrorCode.valid => not covered
  Http2.ErrorCode.TreatedAs => not covered
  Http2.FrameType.ofNat => ProtoHttp2.header_emitter_rfc
  Http2.FrameType.toNat => not covered
  Http2.beNat => ProtoHttp2.setting_parse_rfc
  Http2.beBytes => ProtoHttp2.header_emitter_rfc
  Http2.Properties.WellFormed => not covered
  Http2.Properties.PadOk => not covered
  Http2.Properties.PriOk => not covered
