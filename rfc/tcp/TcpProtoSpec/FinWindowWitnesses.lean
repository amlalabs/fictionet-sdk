import TcpProtoSpec.ZeroWindow
import TcpProtoSpec.EndpointSatisfiable

/-!
# The FIN's place in the peer's window: witnesses

A FIN takes a sequence number (RFC 9293 §3.4). RFC 9293 §4, send window:
"The range of new sequence numbers that may be emitted by a TCP
implementation lies between SND.NXT and SND.UNA + SND.WND - 1." The peer
below offers ten octets, the right edge 1011.

* `old_rule_took_the_fin_past_the_edge`: ten octets and the FIN on one
  segment, the FIN at 1011. The rule over data octets alone accepted it. Both
  window rules now reject it.
* `fin_in_the_last_place`: nine octets and the FIN, at 1010, pass.
* `fin_after_the_text_waits`: the ten octets pass without the FIN, and the
  FIN alone behind them does not.
* `fin_again_into_a_shrunk_window`: a FIN that went in the window may go
  again after the peer took the window back (RFC 7323 §2.4 rule 4).
* `fin_waits_for_the_window`: the first FIN alone at SND.UNA into a zero
  window fails both window rules; the probe is the empty segment at
  SND.UNA - 1. `probe_at_once_is_early`, `probe_after_the_timeout`: the timing
  rules of §3.8.6.1 reject the probe 3 ms after the window closed, and accept
  it one retransmission timeout after.
* `fin_before_any_window_is_set`: after a CLOSE in SYN-RECEIVED an ACK of
  nothing new can offer an edge and set no window. That edge does not bound
  the FIN.
* `fin_again_at_the_first_edge`: when the ACK of our SYN offers a zero window,
  that FIN lies at the edge and may go again.
-/

namespace TcpProtoSpec.FinWindowWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable

/-- The peer's <SYN,ACK>, MSS 1460, window 10: the edge is 1011. -/
def synAck10 : Rx := rx 10 (wire rp lp 5000 1001 18 10 mss1460 []) [.mss 1460] 5001

/-- The ACK that completes the open. -/
def openAck : Tx := tx 11 (wire lp rp 1001 5001 16 65535 [] []) []

/-- `n` octets from 1001 on, with a FIN behind them when `fin`. -/
def text (n : Nat) (fin : Bool) : Tx :=
  tx 12 (wire lp rp 1001 5001 (if fin then 25 else 24) 65535 [] (List.replicate n 104)) []

def opened : List Event := [.sent openSyn, .received synAck10, .sent openAck]

/-- The window rule over the data octets alone, as `DataWindowOk` stated it
before it counted the FIN (and before a new octet at SND.UNA into a zero
window was refused). Kept here only to compare. -/
def oldDataWindowOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  if keepAliveForm (sndState a p) s then True else
  s.header.flags.rst = false →
  ∀ i < s.data.length,
    let y := s.firstDataSeq + UInt32.ofNat i
    match peerAckWindow a p with
    | none => s.header.flags.syn = true
    | some (ak, w) =>
      let off := (y - ak).toNat
      let distance := if off < w then 0
        else if lt32 y ak then (ak - y).toNat
        else off - w + 1
      off < w ∨ (w = 0 ∧ off = 0) ∨
      (sentBefore a p y = true ∧ OrigInWindow a p y ∧
        (sendCount a p y = 1 ∨ distance < 2 ^ sndShiftNow a p))

/-- The new rule implies the old one. -/
theorem dataWindowOk_old {a : Agreed} {p : List Event} {s : Segment} (h : DataWindowOk a p s) :
    oldDataWindowOk a p s := by
  unfold oldDataWindowOk
  unfold DataWindowOk at h
  split
  · trivial
  · rename_i form
    simp only [form] at h
    intro rst i hi
    have hi' := (h rst).1 i hi
    revert hi'
    cases peerAckWindow a p with
    | none => exact id
    | some v =>
      obtain ⟨ak, w⟩ := v
      intro hi'
      dsimp only at hi' ⊢
      exact hi'.imp_right (Or.imp_left fun h => ⟨h.1, h.2.1⟩)

/-- **The gap.** Ten octets fill the window and the FIN lies one past it. -/
theorem old_rule_took_the_fin_past_the_edge :
    peerAckWindow agreed opened = some (1001, 10) ∧
    maxOfferedEdge agreed opened = some 1011 ∧
    finSeqOf (text 10 true).seg = 1011 ∧
    oldDataWindowOk agreed opened (text 10 true).seg ∧
    ¬ DataWindowOk agreed opened (text 10 true).seg ∧
    ¬ OfferedEdgeOk agreed opened (text 10 true).seg := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel⟩
  have data : DataWindowOk agreed opened (text 10 false).seg := by decide +kernel
  have old := dataWindowOk_old data
  unfold oldDataWindowOk at old ⊢
  exact old

/-- **Boundary.** The last place of the window takes the FIN. -/
theorem fin_in_the_last_place :
    finSeqOf (text 9 true).seg = 1010 ∧
    DataWindowOk agreed opened (text 9 true).seg ∧ OfferedEdgeOk agreed opened (text 9 true).seg := by
  decide +kernel

/-- The FIN alone behind `n` octets. -/
def finAlone (t : Nat) (seq : UInt32) : Tx := tx t (wire lp rp seq 5001 17 65535 [] []) []

/-- The text fills the window without the FIN; the FIN alone behind it is
past the edge as well. -/
theorem fin_after_the_text_waits :
    DataWindowOk agreed opened (text 10 false).seg ∧
    OfferedEdgeOk agreed opened (text 10 false).seg ∧
    ¬ DataWindowOk agreed (opened ++ [.sent (text 10 false)]) (finAlone 13 1011).seg ∧
    ¬ OfferedEdgeOk agreed (opened ++ [.sent (text 10 false)]) (finAlone 13 1011).seg := by
  decide +kernel

/-- The peer takes its window back to four octets after the FIN went at
1010. -/
def shrinks : Rx := rx 20 (wire rp lp 5001 1001 16 4 [] []) [] 5001

theorem fin_again_into_a_shrunk_window :
    let sent := opened ++ [.sent (text 9 true), .received shrinks]
    finSends agreed sent = [true] ∧
    DataWindowOk agreed sent (finAlone 1012 1010).seg ∧
    OfferedEdgeOk agreed sent (finAlone 1012 1010).seg := by
  decide +kernel

/-! ## The FIN waits; the probe is empty -/

/-- The open with a zero window, the application's CLOSE at 12, then the
empty probe at `t`. -/
def closes (t : Nat) : List (Entry Unit) :=
  [.sent openSyn ZeroWindow.sendMore, .received ZeroWindow.zeroSynAck ZeroWindow.recvMore,
   .sent ZeroWindow.openAck ZeroWindow.sendMore, .user 12 .close,
   .sent (ZeroWindow.emptyProbeAt t) ZeroWindow.sendMore]

/-- The first FIN alone at SND.UNA into a zero window fails both window
rules; the empty segment at SND.UNA - 1 passes them, and with the CLOSE
waiting it is the probe. -/
theorem fin_waits_for_the_window :
    ¬ DataWindowOk agreed ZeroWindow.opened (finAlone 13 1001).seg ∧
    ¬ OfferedEdgeOk agreed ZeroWindow.opened (finAlone 13 1001).seg ∧
    DataWindowOk agreed ZeroWindow.opened (ZeroWindow.emptyProbeAt 13).seg ∧
    OfferedEdgeOk agreed ZeroWindow.opened (ZeroWindow.emptyProbeAt 13).seg ∧
    isWindowProbe agreed ((closes 13).take 4) (ZeroWindow.emptyProbeAt 13).seg = true := by
  decide +kernel

theorem prefixes_closes (t : Nat) : prefixes (closes t) =
    [([], .sent openSyn ZeroWindow.sendMore),
     ((closes t).take 1, .received ZeroWindow.zeroSynAck ZeroWindow.recvMore),
     ((closes t).take 2, .sent ZeroWindow.openAck ZeroWindow.sendMore),
     ((closes t).take 3, .user 12 .close),
     ((closes t).take 4, .sent (ZeroWindow.emptyProbeAt t) ZeroWindow.sendMore)] := rfl

theorem closes_window (t : Nat) :
    zeroSinceEff agreed (proj ((closes t).take 4)) = some 10 := by
  show zeroSinceEff agreed (proj ((closes 0).take 4)) = some 10
  decide +kernel

theorem closes_rto (t : Nat) :
    (rtoAfter EndpointSatisfiable.ecfg.rto agreed ((closes t).take 4)).rto = 1000 := by
  show (rtoAfter EndpointSatisfiable.ecfg.rto agreed ((closes 0).take 4)).rto = 1000
  decide +kernel

/-- The window closed at 10. A probe 3 ms later is before its time. -/
theorem probe_at_once_is_early : ¬ ProbeTimingOk EndpointSatisfiable.ecfg agreed (closes 13) := by
  have at4 : ((closes 13).take 4, Entry.sent (ZeroWindow.emptyProbeAt 13) ZeroWindow.sendMore) ∈
      prefixes (closes 13) := by rw [prefixes_closes]; simp
  intro h
  have h4 := h _ at4 (by decide +kernel) 10 (closes_window 13)
  simp only [closes_rto] at h4
  split at h4
  · exact absurd h4 (by decide +kernel)
  all_goals
    rename_i heq
    have hl := congrArg List.isEmpty heq
    simp only [List.isEmpty_cons] at hl
    exact absurd hl (by decide +kernel)

/-- One retransmission timeout after the window closed the probe may go. -/
theorem probe_after_the_timeout : ProbeTimingOk EndpointSatisfiable.ecfg agreed (closes 1010) := by
  intro pe hpe
  rw [prefixes_closes] at hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · intro h; exact absurd h (by decide +kernel)
  · trivial
  · intro h; exact absurd h (by decide +kernel)
  · trivial
  · intro _ z hz
    cases (closes_window 1010).symm.trans hz
    simp only [closes_rto]
    split
    · decide +kernel
    all_goals
      rename_i heq
      have hl := congrArg List.isEmpty heq
      simp only [List.isEmpty_cons] at hl
      exact absurd hl (by decide +kernel)

/-! ## A FIN before any window is set -/

/-- The peer's <SYN> at 5000 offers two places; our <SYN,ACK> takes the first
and the FIN of a CLOSE in SYN-RECEIVED the second (§3.10.4). Then a segment
from before the peer's <SYN> arrives in FIN-WAIT-1: it acknowledges nothing
new, its window is zero, and its last octet is new to us. -/
def closedEarly : List Event :=
  [.received (rx 10 (wire rp lp 5000 0 2 2 mss1460 []) [.mss 1460] 5001),
   .sent (tx 11 (wire lp rp 1000 5001 18 65535 mss1460 []) [.mss 1460]),
   .sent (finAlone 12 1001),
   .received (rx 13 (wire rp lp 4999 1000 16 0 [] [1, 2, 3]) [] 5001)]

/-- The old segment is older than the peer's <SYN>, so it sets no window, but
it offers the edge 1000. The FIN again at 1001 was inside the window of the
<SYN> and passes; the edge alone would refuse it. -/
theorem fin_before_any_window_is_set :
    peerAckWindow agreed closedEarly = none ∧
    maxOfferedEdge agreed closedEarly = some 1000 ∧
    lt32 (finSeqOf (finAlone 1012 1001).seg) 1000 = false ∧
    adoptedZero agreed closedEarly = false ∧
    OfferedEdgeOk agreed closedEarly (finAlone 1012 1001).seg := by
  decide +kernel

/-- The same CLOSE in SYN-RECEIVED; then the peer acknowledges our SYN alone
and offers a zero window. -/
def closedAtTheEdge : List Event :=
  closedEarly.take 3 ++ [.received (rx 13 (wire rp lp 5001 1001 16 0 [] []) [] 5001)]

/-- The FIN at 1001 lies at the first edge the peer offers. The retransmission
timer sends it again (RFC 6298 (5.4)). -/
theorem fin_again_at_the_first_edge :
    peerAckWindow agreed closedAtTheEdge = some (1001, 0) ∧
    maxOfferedEdge agreed closedAtTheEdge = some 1001 ∧
    finSends agreed closedAtTheEdge = [false] ∧
    DataWindowOk agreed closedAtTheEdge (finAlone 1012 1001).seg ∧
    OfferedEdgeOk agreed closedAtTheEdge (finAlone 1012 1001).seg := by
  decide +kernel

end TcpProtoSpec.FinWindowWitnesses
