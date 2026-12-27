import TcpProtoSpec.TcpAuditR3Witnesses

/-!
# Congestion control: positive and negative witnesses

One section per rule. Each
negative witness is a log the RFC forbids and the rule rejects; each
positive witness is the nearest log the RFC allows, which the rule accepts.

* RFC 9438 §§4.2-4.5, RFC 5681 §3.1: CUBIC congestion avoidance stays
  within RFC 9438's own growth (half an SMSS per ACK, or `W_est` with
  α_cubic up to 3), summed from the log (`CongestionStepOk`,
  `cubicCaBounds`); outside the `W_est` bound (the Reno-friendly region of
  §4.3) one ACK raises cwnd by at most one SMSS; a cwnd kept in whole
  segments is accepted.
* RFC 3168 §§5, 6.1.2: only a reaction to a congestion signal makes a window
  "reduced"; a voluntary cut does not excuse the ECN-Echo response
  (`lastReductionOffset`, `congestionSignal`, `EcnResponseOk`).
* RFC 3042 §2, RFC 5681 §3.2 step 1: on a connection using SACK, no limited
  transmit on a duplicate ACK without new SACK information (`CwndBoundOk`,
  `sackAgreed`).
* RFC 5681 §2: SMSS does not rise again without a confirmed larger path
  (`CongestionRecordsOk`, `pathConfirmedSinceRecord`).
-/

namespace TcpProtoSpec.TcpSweepCcWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses

/-! ## RFC 9438 §§4.2-4.5: CUBIC congestion avoidance -/

namespace Cubic

/-- The peer negotiates a four-octet MSS, so SMSS is 4. -/
def cubicAgreed : Agreed := { TcpAuditR3Witnesses.agreed with sendMss := 4 }
def cubicPeer : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 4])

/-- cwnd 16 above ssthresh 8: congestion avoidance. -/
def cubicStart : CongestionVars := { cwnd := 16, ssthresh := 8, smss := 4 }

def d1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4])
def d2 : Tx := mkTx 13 1005 5001 fAck (data := [5, 6, 7, 8])
def d3 : Tx := mkTx 14 1009 5001 fAck (data := [9, 10, 11, 12])

/-- CUBIC is on; three segments go out in congestion avoidance. -/
def cubicBase : List (Entry Unit) :=
  [.user 0 (.setCubic true),
   .sent openSyn sMore,
   .received cubicPeer rMore,
   .sent synAckAck sMore,
   .congestion 11 cubicStart,
   .sent d1 sMore,
   .sent d2 sMore,
   .sent d3 sMore]

def oneAck : Rx := mkRx 20 5001 1005 fAck 5001
def threeAck : Rx := mkRx 20 5001 1013 fAck 5001

/-- An ACK of one segment (4 octets). -/
def oneSegment : List (Entry Unit) := cubicBase ++ [.received oneAck rMore]

/-- An ACK of three segments (12 octets). -/
def threeSegments : List (Entry Unit) := cubicBase ++ [.received threeAck rMore]

/-- The logs are what they claim: CUBIC on, congestion avoidance, an ACK of
new data outside recovery, and the bounds of `cubicCaBounds` (cwnd, W_est):
after 4 octets `W_est ≤ 16 + ⌈3 * 4 * 4 / 16⌉ = 19` and cwnd at most the larger
of `16 + 2` and that; after 12 octets `16 + ⌈3 * 12 * 4 / 16⌉ = 25`. -/
theorem rfc9438_logs :
    cubicOn oneSegment = true ∧ congestionNow oneSegment = some cubicStart ∧
    caGrowth cubicAgreed oneSegment = true ∧
    cubicCaBounds cubicAgreed oneSegment = (19, 19) ∧
    cubicCaBounds cubicAgreed threeSegments = (25, 25) := by
  decide +kernel

/-- Read off `CongestionStepOk` after the one-segment ACK and decide it. -/
macro "cubic_one" : tactic => `(tactic| (
  unfold CongestionStepOk
  rw [show lastTrigger oneSegment = some (8, .received oneAck rMore) from rfl]
  dsimp only
  decide +kernel))

/-- Read off `CongestionStepOk` after the three-segment ACK and decide it. -/
macro "cubic_three" : tactic => `(tactic| (
  unfold CongestionStepOk
  rw [show lastTrigger threeSegments = some (8, .received threeAck rMore) from rfl]
  dsimp only
  decide +kernel))

/-- RFC 9438 §4.4 adds `(target - cwnd) / cwnd` per new ACK, with target
at most 1.5 * cwnd (§4.2). That is half an SMSS,
2 octets here. cwnd 16 to 18 is accepted. -/
theorem rfc9438_4_4_half_smss_accepted :
    CongestionStepOk cubicAgreed oneSegment (some cubicStart) { cubicStart with cwnd := 18 } := by
  cubic_one

/-- The factor `α_cubic = 3 * (1 - β_cubic) / (1 + β_cubic)` from
RFC 9438 §4.3 is
up to 3 for a β_cubic below 0.7 (a SHOULD, §4.6): `W_est` may grow by 3/4
of a segment on this one-segment ACK, so cwnd 19 is accepted (the
bound holds for any β in RFC 9438's range, not only α ≤ 1), and
cwnd 20 is beyond both `W_est` and the target. -/
theorem coldaudit_row6_alpha_above_one_accepted :
    CongestionStepOk cubicAgreed oneSegment (some cubicStart) { cubicStart with cwnd := 19 } ∧
    ¬ CongestionStepOk cubicAgreed oneSegment (some cubicStart) { cubicStart with cwnd := 20 } := by
  exact ⟨by cubic_one, by cubic_one⟩

/-- Under CUBIC an ACK of new data in congestion
avoidance must not set any cwnd. A jump from 16 to 1,000,000 octets is
rejected. -/
theorem rfc9438_4_4_unbounded_jump_rejected :
    ¬ CongestionStepOk cubicAgreed oneSegment (some cubicStart) { cubicStart with cwnd := 1000000 } := by
  cubic_one

/-- RFC 9438 §4.3: in the Reno-friendly region "_cwnd_ SHOULD be set to
_W_est_ at each reception of a new ACK", a step that may exceed one SMSS.
After a three-segment ACK `W_est` may reach 25, so cwnd 25 is accepted
(more than one SMSS above 16), and 26, beyond the `W_est` bound, is
rejected. -/
theorem rfc9438_4_3_reno_friendly_west :
    CongestionStepOk cubicAgreed threeSegments (some cubicStart) { cubicStart with cwnd := 25 } ∧
    ¬ CongestionStepOk cubicAgreed threeSegments (some cubicStart) { cubicStart with cwnd := 26 } := by
  exact ⟨by cubic_three, by cubic_three⟩

/-- RFC 9438 §4.10: "When _cwnd_ is no more than _ssthresh_, CUBIC MUST employ
a slow start algorithm": below ssthresh a full SMSS per ACK is still
accepted, and more is rejected. -/
theorem rfc9438_4_10_slow_start :
    CongestionStepOk cubicAgreed oneSegment (some { cubicStart with ssthresh := 64 })
      { cubicStart with ssthresh := 64, cwnd := 20 } ∧
    ¬ CongestionStepOk cubicAgreed oneSegment (some { cubicStart with ssthresh := 64 })
      { cubicStart with ssthresh := 64, cwnd := 21 } := by
  exact ⟨by cubic_one, by cubic_one⟩

/-! ### A cwnd kept in whole segments

RFC 9438 §4.1.2: "_cwnd_: Current congestion window in segments", a real
number. A stack that keeps cwnd in whole segments (cwnd 10 segments of 1460
octets, above ssthresh, far below `W_max`, so target = 1.5 * cwnd) leaves
cwnd at 10 on the first one-segment ACK and sets 11 on the second. The RFC's
cwnd is 10.5 then 11, so the stack is never ahead of it. -/

def wideAgreed : Agreed := { TcpAuditR3Witnesses.agreed with sendMss := 1460 }
def widePeer : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 1460])
def wideStart : CongestionVars := { cwnd := 14600, ssthresh := 2920, smss := 1460 }

def w1 : Tx := mkTx 12 1001 5001 fAck (data := List.replicate 1460 1)
def w2 : Tx := mkTx 13 2461 5001 fAck (data := List.replicate 1460 2)
def wAck1 : Rx := mkRx 20 5001 2461 fAck 5001
def wAck2 : Rx := mkRx 21 5001 3921 fAck 5001

def wideBase : List (Entry Unit) :=
  [.user 0 (.setCubic true),
   .sent openSyn sMore,
   .received widePeer rMore,
   .sent synAckAck sMore,
   .congestion 11 wideStart,
   .sent w1 sMore,
   .sent w2 sMore,
   .received wAck1 rMore]

/-- The record after the first ACK keeps cwnd; the second ACK follows. -/
def wideSecond : List (Entry Unit) :=
  wideBase ++ [.congestion 20 wideStart, .received wAck2 rMore]

/-- The bounds: after the first ACK cwnd ≤ 14600 + 730 = 15330; after the
second, from the kept 14600, cwnd ≤ 15330 + 730 = 16060. -/
theorem coldaudit_row6_bounds :
    cubicCaBounds wideAgreed wideBase = (15330, 15038) ∧
    cubicCaBounds wideAgreed wideSecond = (16060, 15476) := by
  decide +kernel

/-- RFC 9438 §§4.1.2, 4.4; RFC 5681 §3.1: the whole-segment
stack's records, cwnd kept at 10 segments after the first ACK and 11 after
the second, are accepted. The old half-SMSS-per-record rule rejected the
second. -/
theorem coldaudit_row6_segment_granular_cwnd_accepted :
    CongestionStepOk wideAgreed wideBase (some wideStart) wideStart ∧
    CongestionStepOk wideAgreed wideSecond (some wideStart) { wideStart with cwnd := 16060 } := by
  refine ⟨?_, ?_⟩
  · unfold CongestionStepOk
    rw [show lastTrigger wideBase = some (7, .received wAck1 rMore) from rfl]
    dsimp only
    decide +kernel
  · unfold CongestionStepOk
    rw [show lastTrigger wideSecond = some (9, .received wAck2 rMore) from rfl]
    dsimp only
    decide +kernel

/-- RFC 9438 §§4.2, 4.4: the RFC's cwnd after one one-segment ACK is at most
10.5 segments, so a whole SMSS on the first ACK (16060) is rejected, and so
is one octet past the bound on the second (16061). -/
theorem coldaudit_row6_ahead_of_rfc_rejected :
    ¬ CongestionStepOk wideAgreed wideBase (some wideStart) { wideStart with cwnd := 16060 } ∧
    ¬ CongestionStepOk wideAgreed wideSecond (some wideStart) { wideStart with cwnd := 16061 } := by
  refine ⟨?_, ?_⟩
  · unfold CongestionStepOk
    rw [show lastTrigger wideBase = some (7, .received wAck1 rMore) from rfl]
    dsimp only
    decide +kernel
  · unfold CongestionStepOk
    rw [show lastTrigger wideSecond = some (9, .received wAck2 rMore) from rfl]
    dsimp only
    decide +kernel

end Cubic

/-! ## RFC 3168 §§5, 6.1.2: only a reaction to congestion excuses an ECN-Echo -/

namespace Ecn

def initial : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }
/-- A voluntary one-octet cut, made after a send, answering no congestion signal. -/
def tokenCut : CongestionVars := { cwnd := 4379, ssthresh := 65535, smss := 1460 }
/-- The halving RFC 3168 §6.1.2 asks for after the token cut. -/
def halvedAfterCut : CongestionVars := { cwnd := 2189, ssthresh := 2920, smss := 1460 }
/-- The halving answering an ECN-Echo from the initial window. -/
def halved : CongestionVars := { cwnd := 2190, ssthresh := 2920, smss := 1460 }

def d1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2]) (ect := true)
def d2 : Tx := mkTx 21 1003 5001 fAckCwr (data := [3, 4]) (ect := true)
def eceAck : Rx := mkRx 20 5001 1003 fAckEce 5001
def eceDup (t : Nat) : Rx := mkRx t 5001 1001 fAckEce 5001

def opened : List (Entry Unit) :=
  [.sent ecnSyn sMore, .received ecnSynAck rMore, .sent ecnAck sMore,
   .congestion 11 initial, .sent d1 sMore]

/-- A voluntary cut, an ECN-Echo ACK, and new data with no halving. -/
def tokenTrace : List (Entry Unit) :=
  opened ++ [.congestion 12 tokenCut, .received eceAck rMore, .sent d2 sMore]

/-- The same, with the halving before the new data. -/
def tokenHalvedTrace : List (Entry Unit) :=
  opened ++ [.congestion 12 tokenCut, .received eceAck rMore, .congestion 20 halvedAfterCut,
    .sent d2 sMore]

/-- An ECN-Echo answered by a halving, then a second ECN-Echo from the same
window, then new data: the second needs no second reduction. -/
def secondEceTrace : List (Entry Unit) :=
  opened ++ [.received (eceDup 15) rMore, .congestion 15 halved, .received (eceDup 16) rMore,
    .sent d2 sMore]

/-- The voluntary cut answers no congestion signal, so the window is not
"reduced" when the ECN-Echo arrives; the halving answering an ECN-Echo does
make it reduced. -/
theorem rfc3168_6_1_2_reduced_states :
    congestionSignal agreed opened = false ∧
    reducedThisWindow agreed (opened ++ [.congestion 12 tokenCut]) = false ∧
    reducedThisWindow agreed (opened ++ [.received (eceDup 15) rMore, .congestion 15 halved]) = true := by
  decide +kernel

/-- RFC 3168 §5: "the congestion control algorithms followed at the
end-systems MUST be essentially the same as the congestion control response
to a *single* dropped packet". A one-octet cut that answers nothing, then an
ECN-Echo, then new data without halving: rejected. -/
theorem rfc3168_5_token_cut_rejected : ¬ EcnResponseOk agreed tokenTrace := by
  intro h
  obtain ⟨k, t', c, hik, hkj, hk, _⟩ :=
    h 6 eceAck rMore tokenCut rfl rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) 7 d2 sMore (by omega) rfl
      (by decide +kernel) (by decide)
  omega

/-- RFC 3168 §6.1.2: with the halving after the ECN-Echo, the log is accepted. -/
theorem rfc3168_6_1_2_halving_accepted : EcnResponseOk agreed tokenHalvedTrace := by
  intro i x m pc hi _ hece hest _ hpc hred j s n hij hs _ _
  have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [tokenHalvedTrace, opened, List.cons_append, List.nil_append] at hi; try cases hi)
  · exact absurd hest (by decide +kernel)
  · have hltj : j < 9 := (List.getElem?_eq_some_iff.1 hs).1
    obtain rfl : j = 8 := by
      rcases (show j = 7 ∨ j = 8 by omega) with rfl | rfl
      · cases hs
      · rfl
    have hpc' : pc = tokenCut := by
      have : congestionNow (tokenHalvedTrace.take 6) = some tokenCut := by decide +kernel
      rw [this] at hpc
      exact (Option.some.inj hpc).symm
    subst hpc'
    exact ⟨7, 20, halvedAfterCut, by omega, by omega, rfl, by decide +kernel, by decide +kernel⟩

/-- RFC 3168 §6.1.2: "TCP should not react to congestion indications more
than once every window of data". After a halving that answers an ECN-Echo,
a second ECN-Echo from the same window needs no second reduction. -/
theorem rfc3168_6_1_2_second_ece_exempt : EcnResponseOk agreed secondEceTrace := by
  intro i x m pc hi _ hece hest _ hpc hred j s n hij hs _ _
  have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [secondEceTrace, opened, List.cons_append, List.nil_append] at hi; try cases hi)
  · exact absurd hest (by decide +kernel)
  · have hltj : j < 9 := (List.getElem?_eq_some_iff.1 hs).1
    obtain rfl : j = 8 := by
      rcases (show j = 6 ∨ j = 7 ∨ j = 8 by omega) with rfl | rfl | rfl
      · cases hs
      · cases hs
      · rfl
    have hpc' : pc = initial := by
      have : congestionNow (secondEceTrace.take 5) = some initial := by decide +kernel
      rw [this] at hpc
      exact (Option.some.inj hpc).symm
    subst hpc'
    exact ⟨6, 15, halved, by omega, by omega, rfl, by decide +kernel, by decide +kernel⟩
  · exact absurd hred (by decide +kernel)

end Ecn

/-! ## RFC 3042 §2: no limited transmit without new SACK information -/

namespace LimitedTransmit

def ltAgreed : Agreed := { TcpAuditR3Witnesses.agreed with sendMss := 4 }

def synSack : Tx := mkTx 1 1000 0 fSyn (opts := [.sackPermitted])
def peerSack : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 4, .sackPermitted])
def peerPlain : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 4])

def ltWindow : CongestionVars := { cwnd := 8, ssthresh := 64, smss := 4 }
def d1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4])
def d2 : Tx := mkTx 13 1005 5001 fAck (data := [5, 6, 7, 8])
/-- New data past cwnd: limited transmit. -/
def d3 : Tx := mkTx 18 1009 5001 fAck (data := [9, 10, 11, 12])
def dupPlain : Rx := mkRx 17 5001 1001 fAck 5001
def dupSack : Rx := mkRx 17 5001 1001 fAck 5001 (opts := [.sack [{ left := 1005, right := 1009 }]])

def windowPlain : Rx := mkRx 17 5001 1001 fAck 5001 (window := 60000)
def windowSack : Rx :=
  mkRx 17 5001 1001 fAck 5001 (window := 60000) (opts := [.sack [{ left := 1005, right := 1009 }]])
/-- It acknowledges `d1` and has a block for `d3`. -/
def advanceSack : Rx := mkRx 17 5001 1005 fAck 5001 (opts := [.sack [{ left := 1009, right := 1013 }]])

def ltLog (peer : Rx) (dup : Rx) : List (Entry Unit) :=
  [.sent synSack sMore, .received peer rMore, .sent synAckAck sMore,
   .congestion 11 ltWindow, .sent d1 sMore, .sent d2 sMore, .received dup rMore, .sent d3 sMore]

/-- The SACK connection: both SYNs carried SACK-Permitted; the first
duplicate ACK carries no SACK block. -/
theorem rfc3042_2_states :
    sackAgreed (proj ((ltLog peerSack dupPlain).take 7)) = true ∧
    sackAgreed (proj ((ltLog peerPlain dupPlain).take 7)) = false ∧
    dupAcks ltAgreed ((ltLog peerSack dupPlain).take 7) = 1 ∧
    newSackInfo ltAgreed ((ltLog peerSack dupPlain).take 7) = false ∧
    newSackInfo ltAgreed ((ltLog peerSack dupSack).take 7) = true := by
  decide +kernel

/-- RFC 3042 §2: "If the connection is using selective acknowledgments
[RFC2018], the data sender MUST NOT send new segments in response to
duplicate ACKs that contain no new SACK information". The SACK connection's
limited transmit on a duplicate ACK with no SACK block is rejected. -/
theorem rfc3042_2_no_new_sack_rejected : ¬ CwndBoundOk ltAgreed (ltLog peerSack dupPlain) := by
  intro bound
  have last := bound ((ltLog peerSack dupPlain).take 7, .sent d3 sMore)
    (by simp [ltLog, prefixes, prefixesAux])
  dsimp only at last
  obtain ⟨c, same, _, _, octets⟩ := last (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have known : congestionNow ((ltLog peerSack dupPlain).take 7) = some ltWindow := by
    decide +kernel
  rw [known] at same
  cases same
  have first := octets 0 (by decide)
  revert first
  decide +kernel

/-- Positive: the same duplicate ACK carrying a new SACK block allows the
limited transmit. -/
theorem rfc3042_2_new_sack_accepted : CwndBoundOk ltAgreed (ltLog peerSack dupSack) := by
  intro pe member
  simp only [ltLog, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide +kernel

/-- Positive: a new SACK block allows the limited transmit also on an ACK that
changes the window, which RFC 5681 §2 does not count as a duplicate. -/
theorem rfc6675_2_new_sack_and_window_accepted :
    CwndBoundOk ltAgreed (ltLog peerSack windowSack) ∧
    dupAcks ltAgreed ((ltLog peerSack windowSack).take 7) = 0 := by
  refine ⟨?_, by decide +kernel⟩
  intro pe member
  simp only [ltLog, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide +kernel

/-- Negative: with a changed window and no SACK block it is no duplicate of
either kind. A repeated ACK takes the allowance away again. -/
theorem rfc6675_2_no_new_sack_not_allowed :
    limitedTransmitAllowed ltAgreed ((ltLog peerSack windowPlain).take 7) = false ∧
    limitedTransmitAllowed ltAgreed ((ltLog peerSack windowSack).take 7) = true ∧
    limitedTransmitAllowed ltAgreed
      ((ltLog peerSack windowSack).take 7 ++ [.received { windowSack with t := 18 } rMore]) = false := by
  decide +kernel

/-- Positive: an ACK that moves SND.UNA and has a new SACK block is the first
duplicate of RFC 6675 after it. -/
theorem rfc6675_2_new_sack_and_advance_allowed :
    let log := (ltLog peerSack dupSack).take 6 ++ [.sent { d3 with t := 14 } sMore, .received advanceSack rMore]
    acksNew ltAgreed (proj log.dropLast) advanceSack = true ∧ dupAcks ltAgreed log = 0 ∧
      limitedTransmitAllowed ltAgreed log = true := by
  decide +kernel

/-- Positive: without SACK (the peer's SYN had no SACK-Permitted), limited
transmit on a plain duplicate ACK is allowed (RFC 5681 §3.2 step 1). -/
theorem rfc5681_3_2_limited_without_sack_accepted : CwndBoundOk ltAgreed (ltLog peerPlain dupPlain) := by
  intro pe member
  simp only [ltLog, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide +kernel

private def ordinaryAfterDuplicate : List (Entry Unit) :=
  [.sent synSack sMore, .received peerPlain rMore, .sent synAckAck sMore,
    .congestion 11 ltWindow, .user 11 (.send [1, 2, 3, 4] false false), .sent d1 sMore,
    .received dupPlain rMore, .user 18 (.send [5, 6, 7, 8] false false),
    .sent { d2 with t := 18 } sMore]

/-- Data queued after a duplicate ACK can use ordinary space in cwnd.
Only the send using the duplicate allowance contributes to Limited Transmit. -/
theorem ordinarySendAfterDuplicateIsNotLimited :
    CwndBoundOk ltAgreed ordinaryAfterDuplicate ∧
    queued ltAgreed (ordinaryAfterDuplicate.take 6) = 0 ∧
    dupAcks ltAgreed ordinaryAfterDuplicate.dropLast = 1 ∧
    flightSize ltAgreed (proj ordinaryAfterDuplicate.dropLast) = 4 ∧
    congestionNow ordinaryAfterDuplicate.dropLast = some ltWindow ∧
    limitedSent ltAgreed ordinaryAfterDuplicate = 0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  intro pe member
  simp only [ordinaryAfterDuplicate, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide +kernel

private def twoLimitedSends : List (Entry Unit) :=
  ltLog peerPlain dupPlain ++ [.received { dupPlain with t := 19 } rMore,
    .sent (mkTx 20 1013 5001 fAck (data := [13, 14, 15, 16])) sMore]

/-- Two sends above cwnd can use the two duplicate ACKs. Another send
would exceed cwnd plus two SMSS while the same ACK count is still in force. -/
theorem limitedSendAllowanceHasByteLimit :
    CwndBoundOk ltAgreed twoLimitedSends ∧
    dupAcks ltAgreed twoLimitedSends = 2 ∧
    limitedSent ltAgreed twoLimitedSends = 8 ∧
    ¬ CwndBoundOk ltAgreed (twoLimitedSends ++
      [.sent (mkTx 21 1017 5001 fAck (data := [17, 18, 19, 20])) sMore]) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro pe member
    simp only [twoLimitedSends, ltLog, List.cons_append, List.nil_append,
      prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    all_goals decide +kernel
  · intro bound
    let next : Entry Unit := .sent (mkTx 21 1017 5001 fAck (data := [17, 18, 19, 20])) sMore
    have member : (twoLimitedSends, next) ∈ prefixes (twoLimitedSends ++ [next]) := by
      simp [twoLimitedSends, ltLog, prefixes, prefixesAux]
    have last := bound _ member
    dsimp only [next] at last
    obtain ⟨c, observed, _, _, octets⟩ := last (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have known : congestionNow twoLimitedSends = some ltWindow := by decide +kernel
    rw [known] at observed
    cases observed
    have first := octets 0 (by decide)
    revert first
    decide +kernel

end LimitedTransmit

/-! ## RFC 5681 §2: SMSS does not rise without a confirmed larger path -/

namespace Smss

def smssAgreed : Agreed := { TcpAuditR3Witnesses.agreed with sendMss := 4 }
def smssPeer : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 4])

def smssFirst : CongestionVars := { cwnd := 16, ssthresh := 8, smss := 4 }
def smssLowered : CongestionVars := { cwnd := 8, ssthresh := 8, smss := 1 }
def smssRaised : CongestionVars := { cwnd := 8, ssthresh := 8, smss := 4 }

def smssPrefix : List (Entry Unit) :=
  [.sent openSyn sMore, .received smssPeer rMore, .sent synAckAck sMore,
   .congestion 11 smssFirst, .congestion 12 smssLowered]

/-- SMSS claimed as 1, then 4 again with no path change. -/
def raisedTrace : List (Entry Unit) := smssPrefix ++ [.congestion 13 smssRaised]

/-- The same with a confirmed larger path before the rise. -/
def confirmedTrace : List (Entry Unit) :=
  smssPrefix ++ [.wire (.pathMtuConfirmed 13 100), .congestion 13 smssRaised]

/-- RFC 5681 §2: "The SMSS is the size of the largest segment that the
sender can transmit." An SMSS smssLowered to 1 (which would let RFC 6675 `IsLost`
fire on 3 SACKed octets, `sackIsLost`) and smssRaised back to 4 with no path
change is rejected. -/
theorem rfc5681_2_smss_rise_rejected : ¬ CongestionRecordsOk exWireConfig rtoStd net smssAgreed raisedTrace := by
  intro h
  have step := h.1 (smssPrefix, .congestion 13 smssRaised) (by simp [raisedTrace, smssPrefix, prefixes, prefixesAux])
  dsimp only at step
  have known : congestionNow smssPrefix = some smssLowered := by decide +kernel
  have mono := step.2.2 smssLowered known
  revert mono
  decide +kernel

/-- RFC 5681 §2 (SMSS "can be based on ... the path MTU discovery [RFC1191,
RFC4821] algorithm"): after a confirmed larger path the rise is accepted. -/
theorem rfc5681_2_smss_rise_after_confirmation_accepted :
    ∀ pc, congestionNow (smssPrefix ++ [.wire (.pathMtuConfirmed 13 100)]) = some pc →
      smssRaised.smss ≤ pc.smss ∨ pathConfirmedSinceRecord (smssPrefix ++ [.wire (.pathMtuConfirmed 13 100)]) = true := by
  intro pc _
  exact Or.inr (by decide +kernel)

/-- Positive: lowering SMSS (a path MTU reduction) is accepted. -/
theorem rfc5681_2_smss_lowering_accepted :
    ∀ pc, congestionNow (smssPrefix.take 4) = some pc →
      smssLowered.smss ≤ pc.smss ∨ pathConfirmedSinceRecord (smssPrefix.take 4) = true := by
  intro pc h
  have known : congestionNow (smssPrefix.take 4) = some smssFirst := by decide +kernel
  rw [known] at h
  cases h
  exact Or.inl (by decide)

end Smss

end TcpProtoSpec.TcpSweepCcWitnesses
