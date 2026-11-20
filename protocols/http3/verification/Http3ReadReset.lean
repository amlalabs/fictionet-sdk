module

public import FictionetProtoHttp3

@[expose] public section

/-! # Resetting the frame reader

`ReadFrame::reset` (RFC 9114 section 7.1, one reader for each frame in
turn) does not write the whole `Frame::parser()` again: it leaves the
SETTINGS reader's identifiers as they are, 1 KiB of the reader's state.
`reset_is_parser` says the state it gives is `Frame::parser()` with those
identifiers, and nothing else.

That state reads as the parser's: `ReadSettings::advance_byte` compares an
entry with `ids[..count]` only and writes `ids[count]`, and the fresh count
is zero, so an identifier past the count is written before it is read. -/

open Aeneas Aeneas.Std Result fictionet_proto_http3

namespace Http3ReadReset

/-- `ReadSettings::reset` is `Settings::parser()` with the identifiers it was
given. -/
theorem settings_reset_is_parser (s : http3.ReadSettings) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset s =
      (do
        let p ←
          http3.Settings.Insts.Fictionet_codecLayoutLayoutASettingsErrorReadSettingsPutBytesError.parser
        ok { p with ids := s.ids }) := by
  unfold http3.Settings.Insts.Fictionet_codecLayoutLayoutASettingsErrorReadSettingsPutBytesError.parser
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset
  simp

/-- `ReadFrame::reset` is `Frame::parser()`, but for the SETTINGS reader's
identifiers, which are the ones it was given. -/
theorem reset_is_parser (s : http3.ReadFrame) :
    http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset s =
      (do
        let p ←
          http3.Frame.Insts.Fictionet_codecLayoutLayoutAFrameErrorReadFrameSeqSeqPutIntegerPutIntegerPutPayloadError.parser
        ok { p with settings := { p.settings with ids := s.settings.ids } }) := by
  unfold http3.Frame.Insts.Fictionet_codecLayoutLayoutAFrameErrorReadFrameSeqSeqPutIntegerPutIntegerPutPayloadError.parser
    http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset
  rw [settings_reset_is_parser]
  simp

#print axioms settings_reset_is_parser
#print axioms reset_is_parser

end Http3ReadReset
