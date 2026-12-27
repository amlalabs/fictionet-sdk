import QuicProofs.Effect.FrameRead

/-! # QUIC frames the RFC spec rules out are refused

* `frame_read_rejects_rfc`: when the octets a reader has left do not start
  with any frame of RFC 9000 sections 12.4 and 19 (`QuicSpec.NoFrameAt`: an
  unknown type, a truncated field, a length past the payload, a
  NEW_CONNECTION_ID Length outside 1..20), `Frame::read_from` refuses them.

A translated octet is the spec octet with the same bits (`octs`, a notation
that leaves no constant behind). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts

namespace QuicFrameReject

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- A reader is at the end of its part exactly when nothing is left. -/
theorem at_end_iff (r : quic.wire.Reader) (h : Ok' r) :
    r.at.val = r.end.val ↔ octs (window r) = [] := by
  have hl := window_length r h
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro he
    have : (window r).length = 0 := by omega
    simp [List.length_eq_zero_iff.mp this]
  · intro he
    have : (window r).length = 0 := by simpa using congrArg List.length he
    omega

/-- RFC 9000 12.4 and 19: `Frame::read_from` refuses the octets that the
spec says start with no frame. -/
theorem frame_read_rejects_rfc (r : quic.wire.Reader) (h1 : r.at.val ≤ r.end.val)
    (h2 : r.end.val ≤ r.bytes.length)
    (none : QuicSpec.NoFrameAt (octs ((r.bytes.val.drop r.at.val).take (r.end.val - r.at.val)))) :
    quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res _ =>
      ∃ e, res = .Err e ⦄ := by
  have h : Ok' r := ⟨h1, h2⟩
  apply spec_mono (frame_took r h)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => exact ⟨e, rfl⟩
  | Ok f =>
    exfalso
    obtain ⟨c, F, hfo⟩ := hres
    have hok' := took_ok h hfo.took
    apply none.2
    exists F, true, octs c, octs (window r')
    refine ⟨?_, ?_⟩
    · show octs (window r) = _
      rw [hfo.took.window_eq, List.map_append]
    · have hiff : (r'.at.val = r.end.val) = (octs (window r') = []) := by
        apply propext
        rw [← hfo.took.end_eq]
        exact at_end_iff r' hok'
      rw [← hiff]
      exact hfo.wire

end QuicFrameReject
