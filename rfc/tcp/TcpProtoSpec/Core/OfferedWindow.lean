import TcpProtoSpec.Core.RecvOctets
import TcpProtoSpec.Core.SendState

/-! # The receive window this end has offered -/

namespace TcpProtoSpec

/- RFC 9293 §3.8.6, verbatim:

   The window sent in each segment indicates the range of sequence
   numbers the sender of the window (the data receiver) is currently
   prepared to accept.
-/

/-- The windows of our own <SYN>s without an ACK, as `sentAcks` keeps those of
our <ACK>s. Such a <SYN> names no number of the peer: its window counts from
the number after the peer's SYN, unscaled (RFC 7323 §2.2). -/
def sentSynWindows (tr : List Event) : List (UInt32 × Nat) :=
  (withPrefix tr).foldl (fun windows pe =>
    match pe.2 with
    | .received r =>
      if (peerSyn pe.1).isSome then windows.filterMap (remainingWindow r.d.rcvNxt)
      else if (peerSyn (pe.1 ++ [pe.2])).isSome then
        (ourSyns pe.1).map fun s => (r.seg.header.seq + 1, s.header.window.toNat)
      else windows
    | _ => windows) []

/-- Of ours only <SYN>s and resets have gone, so no window we sent was scaled
(RFC 7323 §2.2: "The window field in a segment where the SYN bit is set ...
MUST NOT be scaled"). -/
def onlySynsSent (tr : List Event) : Bool := (txs tr).all fun t => t.seg.isSyn || t.seg.header.flags.rst

/-- RCV.WND is no wider than a window we offered, counted from RCV.NXT
(RFC 9293 §3.8.6). While only our <SYN>s have gone it may take up all of
`space`: their field cannot say more than 65535, and no rule holds RCV.WND to
that field. -/
def RcvWndOffered (space : Nat) (a : Agreed) (p : List Event) (next : UInt32) (wnd : Nat) : Prop :=
  wnd = 0 ∨ (onlySynsSent p = true ∧ wnd ≤ space) ∨
  ∃ w ∈ sentAcks a p ++ sentSynWindows p, ∃ left ∈ remainingWindow next w, left.1 = next ∧ wnd ≤ left.2

instance (space : Nat) (a : Agreed) (p : List Event) (next : UInt32) (wnd : Nat) :
    Decidable (RcvWndOffered space a p next wnd) := by
  unfold RcvWndOffered; infer_instance

/-- No window scale was agreed: no window we send can say all of a buffer over
65535 octets (RFC 7323 §1.1), so the right edge of the handshake may stand
until it is used up, at most `space` octets from the peer's first one on. -/
def RcvWndUnscaled (space : Nat) (a : Agreed) (p : List Event) (wnd : Nat) : Prop :=
  windowScaleSeen p = false ∧ (peerOctets a p).length + wnd ≤ space

instance (space : Nat) (a : Agreed) (p : List Event) (wnd : Nat) : Decidable (RcvWndUnscaled space a p wnd) := by
  unfold RcvWndUnscaled; infer_instance

end TcpProtoSpec
