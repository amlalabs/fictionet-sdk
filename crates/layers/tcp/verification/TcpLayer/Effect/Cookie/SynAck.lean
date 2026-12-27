import FictionetLayerTcp.Groups.cookie_CookieCodec_encode
import TcpLayer.Effect.Arrive.Constants
import Library
import TcpSegmentRfc.Constants
import FictionetLayerTcp.Groups.cookie_CookieCodec_issue
import FictionetLayerTcp.Groups.cookie_CookieCodec_syn_ack

/-! # `CookieCodec::syn_ack`, the one place proofs read it

`syn_ack` builds the cookie `<SYN,ACK>` that answers a `<SYN>` with no record
(RFC 4987 3.6): its sequence number is the token `issue` makes for the
peer's MSS, it acknowledges the peer's ISN plus one, it offers window 0 and
carries only the MSS option, set to `advertised` (`synAckOf`). An advertised
MSS of zero, or a peer MSS below the table, gets no reply.

`syn_ack_effect` states a run as `SynAckRun` (`zeroMss`, `noBucket`,
`reply`). The reply's fields are stated one by one (`synAckOf_*`), the terms
the spec's `Cookie.SynAckOk` reads. It is the only proof that unfolds
`cookie.CookieCodec.syn_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Cookie

/-- The options of a cookie `<SYN,ACK>`: the MSS option only. -/
def cookieOptions (advertised : U16) : fictionet_proto_tcp.segment.Summary :=
  { mss := some advertised,
    window_scale := none,
    timestamps := none,
    sack_permitted := .No,
    sack := Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
    sack_len := 0#u8 }

/-- The cookie `<SYN,ACK>` for the pair `ends`, the peer's ISN, the MSS it
advertises and the cookie `sequence`. -/
def synAckOf (ends : conn.Ends) (peerIsn : U32) (advertised : U16) (sequence : U32) :
    fictionet_proto_tcp.segment.Outgoing :=
  { source_port := ends.local_port,
    destination_port := ends.remote_port,
    sequence,
    acknowledgment := core.num.U32.wrapping_add peerIsn 1#u32,
    flags := arrive.SYN ||| arrive.ACK,
    window := 0#u16,
    urgent := 0#u16,
    options := cookieOptions advertised }

/-- A run of `CookieCodec::syn_ack`, one constructor per outcome. -/
inductive SynAckRun (codec : cookie.CookieCodec) (ends : conn.Ends) (peerIsn : U32)
    (peerMss advertised : U16) (now : U64) : Option fictionet_proto_tcp.segment.Outgoing → Prop
  /-- No MSS to advertise: no reply. -/
  | zeroMss (zero : advertised = 0#u16) :
      SynAckRun codec ends peerIsn peerMss advertised now none
  /-- The peer's MSS is below the table: no reply. -/
  | noBucket (nonzero : advertised ≠ 0#u16)
      (issue : cookie.CookieCodec.issue codec ends peerIsn peerMss now = ok none) :
      SynAckRun codec ends peerIsn peerMss advertised now none
  /-- The cookie `<SYN,ACK>`. -/
  | reply {sequence : U32} (nonzero : advertised ≠ 0#u16)
      (issue : cookie.CookieCodec.issue codec ends peerIsn peerMss now = ok (some sequence)) :
      SynAckRun codec ends peerIsn peerMss advertised now
        (some (synAckOf ends peerIsn advertised sequence))

private theorem absent_eq :
    fictionet_proto_tcp.segment.Summary.absent = ok { cookieOptions 0#u16 with mss := none } := by
  unfold cookieOptions; rewrite [fictionet_proto_tcp.segment.Summary.absent_eq]; rfl

/-- The effect lemma of `CookieCodec::syn_ack`. -/
theorem syn_ack_effect (codec : cookie.CookieCodec) (ends : conn.Ends) (peerIsn : U32)
    (peerMss advertised : U16) (now : U64) (r : Option fictionet_proto_tcp.segment.Outgoing) :
    cookie.CookieCodec.syn_ack codec ends peerIsn peerMss advertised now = ok r ↔
      SynAckRun codec ends peerIsn peerMss advertised now r := by
  unfold cookie.CookieCodec.syn_ack
  constructor
  · intro run
    by_cases zero : advertised = 0#u16
    · simp only [zero, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .zeroMss zero
    · simp only [zero, ↓reduceIte] at run
      obtain ⟨o, issue, run⟩ := Library.bind_ok_inv run
      cases o with
      | none =>
        cases Library.ok_inj run
        exact .noBucket zero issue
      | some sequence =>
        simp only [absent_eq, lift, bind_ok] at run
        cases Library.ok_inj run
        exact .reply zero issue
  · intro run
    cases run with
    | zeroMss zero => simp only [zero, ↓reduceIte]
    | noBucket nonzero issue => simp only [nonzero, ↓reduceIte, issue, bind_ok]
    | reply nonzero issue =>
      simp only [nonzero, ↓reduceIte, issue, bind_ok, absent_eq, lift]
      rfl

theorem synAckOf_source_port (ends : conn.Ends) (peerIsn : U32) (advertised : U16) (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).source_port = ends.local_port := rfl

theorem synAckOf_destination_port (ends : conn.Ends) (peerIsn : U32) (advertised : U16)
    (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).destination_port = ends.remote_port := rfl

theorem synAckOf_sequence (ends : conn.Ends) (peerIsn : U32) (advertised : U16) (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).sequence = sequence := rfl

/-- The reply acknowledges the peer's ISN plus one, wrapping at 2^32. -/
theorem synAckOf_acknowledgment (ends : conn.Ends) (peerIsn : U32) (advertised : U16)
    (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).acknowledgment =
      core.num.U32.wrapping_add peerIsn 1#u32 := rfl

/-- The reply's flags are SYN and ACK and nothing else (`0x12`). -/
theorem synAckOf_flags (ends : conn.Ends) (peerIsn : U32) (advertised : U16) (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).flags = 18#u8 := by
  simp only [synAckOf, arrive.SYN_eq, arrive.ACK_eq]
  rfl

theorem synAckOf_window (ends : conn.Ends) (peerIsn : U32) (advertised : U16) (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).window = 0#u16 := rfl

theorem synAckOf_urgent (ends : conn.Ends) (peerIsn : U32) (advertised : U16) (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).urgent = 0#u16 := rfl

theorem synAckOf_options (ends : conn.Ends) (peerIsn : U32) (advertised : U16) (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).options = cookieOptions advertised := rfl

theorem synAckOf_mss (ends : conn.Ends) (peerIsn : U32) (advertised : U16) (sequence : U32) :
    (synAckOf ends peerIsn advertised sequence).options.mss = some advertised := rfl

end TcpEffect.Cookie
