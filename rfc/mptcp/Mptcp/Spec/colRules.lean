import Mptcp.Spec.colRules.Part6

section

namespace MptcpSpec

/- RFC 8684 §3.1, verbatim:

   B:            The second bit, labeled "B", is an extensibility flag.
                 It MUST be set to 0 for current implementations.  This
                 flag will be used for an extensibility mechanism in a
                 future specification, and the impact of this flag will
                 be defined at a later date.  It is expected, but not
                 mandated, that this flag would be used as part of an
                 alternative security mechanism that does not require a
                 full version upgrade of the protocol but does require
                 redefining some elements of the handshake.  If
                 receiving a message with the "B" flag set to 1 and this
                 is not understood, then the MP_CAPABLE in this SYN MUST
                 be silently ignored, which triggers a fallback to
                 regular TCP; the sender is expected to retry with a
                 format compatible with this legacy specification.  Note
                 that the length of the MP_CAPABLE option, and the
                 meanings of bits "D" through "H", may be altered by
                 setting B=1.

   A crypto algorithm MUST be specified.  If flag bits "D" through "H"
   are all 0, the MP_CAPABLE option MUST be treated as invalid and
   ignored (that is, it must be treated as a regular TCP handshake).
-/
/-- What a receiver does with a rejected MP_CAPABLE. -/
inductive CapableRejectReaction where
  /-- Ignore the option; the handshake is a regular TCP handshake. -/
  | ignoreOption
  /-- Ignore the whole segment. -/
  | ignoreSegment
  deriving DecidableEq, Repr

/- RFC 8684 §3.1, verbatim:

   B:            The second bit, labeled "B", is an extensibility flag.
                 It MUST be set to 0 for current implementations.  This
                 flag will be used for an extensibility mechanism in a
                 future specification, and the impact of this flag will
                 be defined at a later date.  It is expected, but not
                 mandated, that this flag would be used as part of an
                 alternative security mechanism that does not require a
                 full version upgrade of the protocol but does require
                 redefining some elements of the handshake.  If
                 receiving a message with the "B" flag set to 1 and this
                 is not understood, then the MP_CAPABLE in this SYN MUST
                 be silently ignored, which triggers a fallback to
                 regular TCP; the sender is expected to retry with a
                 format compatible with this legacy specification.  Note
                 that the length of the MP_CAPABLE option, and the
                 meanings of bits "D" through "H", may be altered by
                 setting B=1.

   A crypto algorithm MUST be specified.  If flag bits "D" through "H"
   are all 0, the MP_CAPABLE option MUST be treated as invalid and
   ignored (that is, it must be treated as a regular TCP handshake).
-/
/- RFC 6824 §3.1, verbatim:

   B: The second bit, labeled "B", is an extensibility flag, and MUST be
      set to 0 for current implementations.  This will be used for an
      extensibility mechanism in a future specification, and the impact
      of this flag will be defined at a later date.  If receiving a
      message with the 'B' flag set to 1, and this is not understood,
      then this SYN MUST be silently ignored; the sender is expected to
      retry with a format compatible with this legacy specification.
      Note that the length of the MP_CAPABLE option, and the meanings of
      bits "C" through "H", may be altered by setting B=1.

   A crypto algorithm MUST be specified.  If flag bits C through H are
   all 0, the MP_CAPABLE option MUST be treated as invalid and ignored
   (that is, it must be treated as a regular TCP handshake).
-/
/-- The reactions the RFCs require for a rejected MP_CAPABLE on a segment with
flags `ctx`.

* B = 1, v1 (RFC 8684 §3.1): "the MP_CAPABLE in this SYN MUST be silently
  ignored, which triggers a fallback to regular TCP". This host speaks v1, so
  this also covers a SYN proposing a version above 1.
* B = 1, v0 (RFC 6824 §3.1): "this SYN MUST be silently ignored".
* No crypto bit (RFC 8684 §3.1, RFC 6824 §3.1): "the MP_CAPABLE option MUST be
  treated as invalid and ignored (that is, it must be treated as a regular TCP
  handshake)".
* Both B rules speak of a SYN; for a segment without SYN, and for the other
  rejections, the RFCs state no reaction. -/
def CapableErrorReaction (ctx : SegFlags) : DecodeError → CapableRejectReaction → Prop
  | .capableExtensibility v, r =>
    ctx.syn = true → r = (if v = 0 then .ignoreSegment else .ignoreOption)
  | .capableNoCrypto, r => r = .ignoreOption
  | _, _ => True

/- RFC 6824 §3.1, verbatim:

   B: The second bit, labeled "B", is an extensibility flag, and MUST be
      set to 0 for current implementations.  This will be used for an
      extensibility mechanism in a future specification, and the impact
      of this flag will be defined at a later date.  If receiving a
      message with the 'B' flag set to 1, and this is not understood,
      then this SYN MUST be silently ignored; the sender is expected to
      retry with a format compatible with this legacy specification.
      Note that the length of the MP_CAPABLE option, and the meanings of
      bits "C" through "H", may be altered by setting B=1.
-/
/-- The segment whose MPTCP options `raw` (each option's octets, Kind and
Length included) include one the RFCs require the whole segment to be ignored
for: a rejected MP_CAPABLE whose reaction is not `.ignoreOption`
(`CapableErrorReaction`: a v0 SYN with B = 1, RFC 6824 §3.1, "this SYN MUST
be silently ignored"). -/
def SegmentIgnored (ctx : SegFlags) (raw : List Bytes) : Prop :=
  ∃ b ∈ raw, ∃ e, decode ctx b = .error e ∧ ¬ CapableErrorReaction ctx e .ignoreOption

/-! ## RFC examples and rejected inputs

Section 3.1's checksum example has A=0 in the SYN and A=1 in the
SYN/ACK. The ACK confirms A=1. Keys below instantiate the symbolic keys
in the RFC; they are fixtures, not cryptographic known-answer vectors.
-/
namespace Examples
end Examples

end MptcpSpec

end
