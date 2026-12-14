import TcpProtoSpec.TcpAuditR3Witnesses.RecoveryClose

namespace TcpProtoSpec.TcpAuditR3Witnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide

/-! ## Causal congestion avoidance across a real loss and timeout -/

namespace CausalAvoidance

/-- The peer's four-octet MSS option, taken as `minSendMss` (48); the records
use an SMSS of four within it. -/
def agreed : Agreed := { TcpAuditR3Witnesses.agreed with sendMss := 48 }
def peerInitial : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 4, .sackPermitted])

/-- Use the existing canonical encoder, retaining all non-framing fields. -/
def sent (x : Tx) : Tx :=
  { x with seg := WireRoundTrip.sent net x.seg, bytes := WireRoundTrip.encode net x.seg }

def received (x : Rx) : Rx :=
  { x with
    arrival := { x.arrival with segment := WireRoundTrip.sent net x.seg }
    bytes := WireRoundTrip.encode net x.seg }

def sackSyn : Tx := sent (mkTx 1 1000 0 fSyn (opts := [.sackPermitted]))

def firstData : Tx := sent (mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4]))
def secondData : Tx := sent (mkTx 13 1005 5001 fAck (data := [5, 6, 7, 8]))
def thirdData : Tx := sent (mkTx 14 1009 5001 fAck (data := [9, 10, 11, 12]))
def fourthData : Tx := sent (mkTx 15 1013 5001 fAck (data := [13, 14, 15, 16]))
def duplicate (t : Nat) : Rx := received (mkRx t 5001 1001 fAck 5001)
def partialAck : Rx := received (mkRx 21 5001 1005 fAck 5001)
def ordinary : Rx := received (mkRx 1022 5001 1009 fAck 5001)
def another : Rx := received (mkRx 1023 5001 1013 fAck 5001)
def finalAck : Rx := received (mkRx 1024 5001 1017 fAck 5001)

/-- Four segments fit the initial sixteen-octet window. Three duplicate
ACKs justify loss detection. A partial ACK leaves that loss episode live
while a conservative congestion record deflates cwnd below one SMSS.
The timeout has outstanding data and is followed by an ordinary
ACK and exactly one SMSS of congestion-avoidance growth. -/
def common : List (Entry Unit) :=
  [.sent sackSyn sMore,
   .received (received peerInitial) rMore,
   .sent (sent synAckAck) sMore,
   .congestion 11 { cwnd := 16, ssthresh := 8, smss := 4 },
   .sent firstData sMore,
   .sent secondData sMore,
   .sent thirdData sMore,
   .sent fourthData sMore,
   .received (duplicate 17) rMore,
   .received (duplicate 18) rMore,
   .received (duplicate 19) rMore,
   .lossDetected 19 1001,
   .congestion 19 { cwnd := 20, ssthresh := 8, smss := 4 },
   .sent (sent (mkTx 20 1001 5001 fAck (data := [1, 2, 3, 4]))) sMore,
   .received partialAck rMore,
   .congestion 21 { cwnd := 3, ssthresh := 2, smss := 4 },
   .timerExpired 1021,
   .congestion 1021 { cwnd := 4, ssthresh := 2, smss := 4 },
   .received ordinary rMore,
   .congestion 1022 { cwnd := 8, ssthresh := 2, smss := 4 }]

def positive : List (Entry Unit) := common ++ [.received finalAck rMore]
def negative : List (Entry Unit) :=
  common ++ [.received another rMore,
    .congestion 1023 { cwnd := 12, ssthresh := 2, smss := 4 }, .received finalAck rMore]

/-- The selected loss has three duplicate ACKs and outstanding text. The
partial ACK keeps its episode live, and the timeout is not an idle expiry. -/
theorem loss_and_trigger_states :
    established agreed (proj (common.take 11)) = true ∧
    dupAcks agreed (common.take 11) = 3 ∧
    outstanding (sndState agreed (proj (common.take 11))) 1001 = true ∧
    (lossEpisode agreed (common.take 15)).1.isSome = true ∧
    earliestOutstanding agreed (proj (common.take 16)) ≠ none ∧
    caGrowth agreed (common.take 15) = false ∧
    caGrowth agreed (common.take 17) = false ∧
    caGrowth agreed (common.take 19) = true := by
  decide +kernel

/-- The positive rule is exercised by an actual outstanding fourth segment
and its covering ACK, rather than a vacuous send/receive pair. -/
theorem positive_bound_exercised :
    positive[7]? = some (.sent fourthData sMore) ∧
    positive[20]? = some (.received finalAck rMore) ∧
    streamSend agreed (proj (positive.take 7)) fourthData.seg = true ∧
    occupies fourthData.seg 1013 = true ∧
    outstanding (sndState agreed (proj (positive.take 20))) 1013 = true ∧
    lt32 1013 (sndState agreed (proj (positive.take 21))).una = true := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The prior post-trigger sum counts four octets of fast-entry inflation,
the timeout's one-octet increase and the ordinary ACK's four octets. -/
theorem prior_sum_counts_timeout :
    (((List.range positive.length).filter
        (fun k => 7 < k ∧ k ≤ reactionEnd positive 20 - 1)).map fun k =>
      match positive[k]?, congestionNow (positive.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (positive.take k) = false ∧ pc.ssthresh < pc.cwnd ∧
            inRecovery agreed (positive.take k) = false
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum = 9 ∧
    maxSmssInRange positive 7 (reactionEnd positive 20 - 1) = 4 := by
  decide +kernel

/-- Two ordinary ACK-driven increases in one RTT remain rejected. -/
theorem excess_ack_growth_rejected : ¬ CaPerRttOk agreed negative := by
  intro h
  have bound := h 7 22 fourthData sMore finalAck rMore (by omega) rfl rfl
    (by decide +kernel) ⟨1013, by decide +kernel, fun k h1 h2 => by
      rcases (show k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide +kernel, by decide +kernel⟩
  dsimp only at bound
  revert bound
  decide +kernel

/-- The timeout is excluded and exactly one ordinary SMSS is counted. -/
theorem ordinary_ack_growth_accepted : CaPerRttOk agreed positive := by
  intro i j tx more rx metadata later sendEntry receiveEntry _ _
  dsimp only
  have sendBound : i < 21 := (List.getElem?_eq_some_iff.mp sendEntry).1
  have receiveBound : j < 21 := (List.getElem?_eq_some_iff.mp receiveEntry).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [positive, common, List.append] at sendEntry; try cases sendEntry) <;>
    (rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | omega
      | (dsimp only [positive, common, List.append] at receiveEntry; cases receiveEntry; done)
      | (dsimp only [positive, common, List.append] at receiveEntry; cases receiveEntry; decide +kernel))

/-- Every packet in the positive trace has real checksum-valid octets. -/
theorem packets_encoded :
    ∀ entry ∈ positive, match entry with
    | .sent tx _ => Encodes net tx.seg tx.bytes
    | .received rx _ => Encodes net rx.seg rx.bytes
    | _ => True := by
  have empty : WireRoundTrip.OptionsEncodable [] := by
    refine ⟨?_, by decide +kernel⟩
    intro option member
    cases member
  have sack : WireRoundTrip.OptionsEncodable [.sackPermitted] := by
    refine ⟨?_, by decide +kernel⟩
    intro option member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    trivial
  have mss : WireRoundTrip.OptionsEncodable [.mss 4, .sackPermitted] := by
    refine ⟨?_, by decide +kernel⟩
    intro option member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> trivial
  intro entry member
  simp only [positive, common, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | trivial
    | exact WireRoundTrip.encode_encodes net _ empty (by decide +kernel)
    | exact WireRoundTrip.encode_encodes net _ sack (by decide +kernel)
    | exact WireRoundTrip.encode_encodes net _ mss (by decide +kernel)

/-- The loss detection is backed by the actual duplicate-ACK history. -/
theorem loss_detection_authorized : LossDetectedOk agreed positive := by
  intro pe member
  simp only [positive, common, prefixes, prefixesAux, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  dsimp only
  refine ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel, by decide +kernel⟩⟩, ?_⟩
  intro _
  rfl

/-- Decide one record's `CongestionStepOk` on a concrete log: reduce the
record before it and the trigger it answers to their values first. -/
macro "step_decide" : tactic => `(tactic| (
  dsimp only
  conv in congestionNow _ => whnf
  unfold CongestionStepOk
  dsimp only
  repeat (conv in lastTrigger _ => whnf)
  dsimp only
  decide +kernel))

/-- Initial, loss, deflation, timeout and ACK-driven records all obey the
existing per-step congestion rule. These are not whole endpoint witnesses. -/
theorem congestion_records_legal :
    (∀ pe ∈ prefixes positive, match pe.2 with
      | .congestion _ c => CongestionStepOk agreed pe.1 (congestionNow pe.1) c
      | _ => True) ∧
    (∀ pe ∈ prefixes negative, match pe.2 with
      | .congestion _ c => CongestionStepOk agreed pe.1 (congestionNow pe.1) c
      | _ => True) := by
  constructor
  · intro pe member
    simp only [positive, common, prefixes, prefixesAux, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | step_decide
  · intro pe member
    simp only [negative, common, prefixes, prefixesAux, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | step_decide

/-- The actual encoded peer SYN,ACK's MSS option of four sets SendMSS 48. -/
theorem peer_mss_agreed : SendMss net.version (received peerInitial).seg agreed.sendMss := by
  change true = true ∧ (48 : Nat) ∈ [4].map flooredMss
  decide +kernel

/-- The rejected growth control also retains checksum-valid octets. -/
theorem negative_packets_encoded :
    ∀ entry ∈ negative, match entry with
    | .sent tx _ => Encodes net tx.seg tx.bytes
    | .received rx _ => Encodes net rx.seg rx.bytes
    | _ => True := by
  intro entry member
  simp only [negative, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with commonMember | rfl | rfl | rfl
  · apply packets_encoded entry
    exact List.mem_append_left _ commonMember
  · exact WireRoundTrip.encode_encodes net _ (by
      refine ⟨?_, by decide +kernel⟩
      intro option impossible
      cases impossible) (by decide +kernel)
  · trivial
  · apply packets_encoded (.received finalAck rMore)
    exact List.mem_append_right _ (by simp)

end CausalAvoidance

namespace InitialRecovery

open CausalAvoidance (agreed sent received)

def fastPrefix : List (Entry Unit) := CausalAvoidance.common.take 14

def fifthData : Tx := sent (mkTx 21 1017 5001 fAck (data := [17, 18, 19, 20]))

def fastTrace : List (Entry Unit) := fastPrefix ++ [.sent fifthData sMore]

def startup : List (Entry Unit) :=
  [.sent (sent openSyn) sMore,
   .received (received CausalAvoidance.peerInitial) rMore,
   .sent (sent synAckAck) sMore,
   .congestion 11 { cwnd := 16, ssthresh := 8, smss := 4 },
   .sent (sent (mkTx 12 1001 5001 fAck (data := [1]))) sMore,
   .sent (sent (mkTx 13 1002 5001 fAck (data := [2]))) sMore,
   .sent (sent (mkTx 14 1003 5001 fAck (data := [3]))) sMore,
   .sent (sent (mkTx 15 1004 5001 fAck (data := [4]))) sMore]

def startupFifth : Tx := sent (mkTx 16 1005 5001 fAck (data := [5]))

def startupTrace : List (Entry Unit) := startup ++ [.sent startupFifth sMore]

/-- Loss recovery starts before any data ACK and retains its causal loss record. -/
theorem fast_before_first_data_ack :
    firstDataAcked agreed (proj fastPrefix) = false ∧
    established agreed (proj fastPrefix) = true ∧
    recoveryEntered agreed fastPrefix = true ∧
    (lossEpisode agreed fastPrefix).1.isSome = true ∧
    newOctets agreed (proj fastPrefix) fifthData.seg = 4 := by
  decide +kernel

/-- Fast recovery permits new text within the unchanged byte windows. -/
theorem fast_new_text_accepted : CwndBoundOk agreed fastTrace := by
  intro pe member
  simp only [fastTrace, fastPrefix, CausalAvoidance.common, List.take, List.cons_append, List.nil_append,
    prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide +kernel

/-- With no ACK or recovery, a fifth new segment remains forbidden even
though all five payload octets fit the byte windows. -/
theorem fifth_without_recovery_rejected : ¬ CwndBoundOk agreed startupTrace := by
  intro bound
  have last := bound (startup, .sent startupFifth sMore)
    (by simp [startupTrace, startup, prefixes, prefixesAux])
  dsimp only at last
  obtain ⟨c, same, _, count, _⟩ := last (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have known : congestionNow startup = some { cwnd := 16, ssthresh := 8, smss := 4 } := by
    decide +kernel
  rw [known] at same
  cases same
  have impossible := count (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert impossible
  decide +kernel

/-- The enabling loss record is independently justified by duplicate ACKs. -/
theorem fast_loss_authorized : LossDetectedOk agreed fastTrace := by
  intro pe member
  simp only [fastTrace, fastPrefix, CausalAvoidance.common, List.take,
    List.cons_append, List.nil_append, prefixes, prefixesAux,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  dsimp only
  refine ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel, by decide +kernel⟩⟩, ?_⟩
  intro _
  rfl

/-- The Fast-recovery witness contains checksum-valid packets from the
canonical encoder, including the newly permitted fifth segment. -/
theorem fast_packets_encoded :
    ∀ entry ∈ fastTrace, match entry with
    | .sent tx _ => Encodes net tx.seg tx.bytes
    | .received rx _ => Encodes net rx.seg rx.bytes
    | _ => True := by
  intro entry member
  rcases List.mem_append.mp member with prior | last
  · apply CausalAvoidance.packets_encoded entry
    apply List.mem_append_left
    exact List.mem_of_mem_take prior
  · have same : entry = .sent fifthData sMore := List.mem_singleton.mp last
    subst entry
    have empty : WireRoundTrip.OptionsEncodable [] := by
      refine ⟨?_, by decide +kernel⟩
      intro option member
      cases member
    exact WireRoundTrip.encode_encodes net _ empty (by decide +kernel)

/-- The rejected fifth send has byte-window room; only the startup count
is exhausted, and neither an ACK nor recovery has ended that count. -/
theorem startup_fifth_has_byte_room :
    firstDataAcked agreed (proj startup) = false ∧
    recoveryEntered agreed startup = false ∧
    newOctets agreed (proj startup) startupFifth.seg = 1 ∧
    (startupFifth.seg.firstDataSeq - (sndState agreed (proj startup)).una).toNat <
      min 16 (((peerAckWindow agreed (proj startup)).map (·.2)).getD 0) := by
  decide +kernel

/-- A stale ACK can consume an adopted edge while retaining a positive
literal advertised width; timeout classification uses the effective edge. -/
def staleZero : List (Entry Unit) := startup ++
  [.received (received (mkRx 17 5002 1001 fAck 5001 (window := 3))) rMore,
   .received (received (mkRx 18 5001 1004 fAck 5001)) rMore]

theorem stale_ack_effective_zero_keeps_initial_count :
    ((peerAckWindow agreed (proj staleZero)).map (·.2)).getD 0 = 3 ∧
    ((effectiveWindow agreed (proj staleZero)).map (·.2)).getD 0 = 0 ∧
    dataOutstanding agreed staleZero = true ∧
    recoveryEntered agreed (staleZero ++ [.timerExpired 1000]) = false := by
  decide +kernel

/-- The probe answer is recorded at the effective zero window while the
last literal offer is still positive. The octet is a window probe
(`isProbe`, judged on the effective window, RFC 3168 §6.1.6). -/
theorem stale_window_probe_answer_observers :
    let before := proj staleZero
    let probe := sent (mkTx 1001 1004 5001 fAck (data := [4]))
    let answer := received (mkRx 1002 5001 1004 fAck 5001)
    let after := before ++ [.sent probe, .received answer]
    adoptedZero agreed before = true ∧
    isEffProbe agreed before probe.seg = true ∧
    isProbe agreed before probe.seg = true ∧
    adoptedZero agreed after = true ∧
    peerAckWindow agreed after = some (1004, 3) ∧
    probesAnswered agreed after = true ∧
    Encodes net probe.seg probe.bytes ∧ Encodes net answer.seg answer.bytes := by
  have empty : WireRoundTrip.OptionsEncodable [] := by
    refine ⟨?_, by decide +kernel⟩
    intro option member
    cases member
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact WireRoundTrip.encode_encodes net _ empty (by decide +kernel)
  · exact WireRoundTrip.encode_encodes net _ empty (by decide +kernel)

/-- If a fresh ACK reopens the window, the answered zero-window regime ends. -/
theorem reopened_effective_window_clears_probe_answer :
    let before := proj staleZero
    let probe := sent (mkTx 1001 1004 5001 fAck (data := [4]))
    let answer := received (mkRx 1002 5003 1005 fAck 5001 (window := 3))
    let after := before ++ [.sent probe, .received answer]
    adoptedZero agreed after = false ∧ probesAnswered agreed after = false := by
  decide +kernel

/-- SYN-loss and zero-window timeouts do not end the initial count. -/
theorem non_data_timeouts_keep_initial_count :
    recoveryEntered agreed ([.sent (sent openSyn) sMore, .timerExpired 1000] : List (Entry Unit)) = false ∧
    recoveryEntered agreed (startup ++
      [.received (received (mkRx 17 5001 1001 fAck 5001 (window := 0))) rMore,
       .timerExpired 1000]) = false ∧
    dataOutstanding agreed startup = true ∧
    recoveryEntered agreed (startup ++ [.timerExpired 1000]) = true := by
  decide +kernel

end InitialRecovery

/-! ## Named rule: an effective send MSS of zero (RFC 9293 §3.7.1)

RFC 9293 §3.7.1: "The maximum size of a segment that a TCP endpoint really
sends, the "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
... and the largest transmission size permitted by the IP layer",
Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize. A SYN whose
MSS option leaves no room past TCPhdrsize (`noSendRoom`, the Timestamps option
counted only when both sides would use it) may be answered with a reset
instead of being processed (`ListenOk` in LISTEN and `ActionOk` in SYN-SENT).
The live TIME-WAIT donor follows its ordinary receive rules when the listener
would have no send room. The abort in response to a
<SYN,ACK> with an acceptable ACK answered so in SYN-SENT is an
`AbortCloseOk` cause. A SYN that leaves room is still processed; a segment
with an unacceptable ACK is no cause for an abort. -/

namespace NoSendRoom

/-- A <SYN> to a listener with MSS option `m`, and a Timestamps option when
`ts`. -/
def listenSyn (m : UInt16) (ts : Bool := false) : Arrival :=
  { segment := mkSeg rp lp 5000 0 fSyn
      (opts := [.mss m] ++ (if ts then [.timestamps 7 0] else [])) }

/-- The reset of `RstFormOk` for `listenSyn`:
<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>. -/
def listenRst : Segment := mkSeg lp rp 0 5001 (fRst + fAck)

/-- **Negative (the floor):** an MSS option of 0, or of 12 with Timestamps,
counts as `minSendMss` (48) and leaves room: a listener may not answer such
a <SYN> with a reset, whether or not it offers Timestamps, and opens a
connection for it. -/
theorem listen_reset_floor :
    ¬ ListenOk 1480 false (listenSyn 0) (.reply listenRst) ∧ ¬ ListenOk 1480 true (listenSyn 0) (.reply listenRst) ∧
    ¬ ListenOk 1480 true (listenSyn 12 true) (.reply listenRst) ∧
    ListenOk 1480 true (listenSyn 0) .opens ∧ ListenOk 1480 true (listenSyn 12 true) .opens := by
  simp only [ListenOk]
  decide +kernel

/-- **Negative:** a <SYN> with MSS 536, or with MSS 12 and no Timestamps,
leaves room for data: it may not be answered with a reset, and opening a
connection for it is allowed. A listener that does not offer Timestamps
uses no Timestamps with a <SYN> with MSS 8 and Timestamps (TCPhdrsize is
twenty, Eff.snd.MSS eight): it must process that <SYN>, not reset it. -/
theorem listen_reset_neg :
    ¬ ListenOk 1480 true (listenSyn 536) (.reply listenRst) ∧ ¬ ListenOk 1480 true (listenSyn 12) (.reply listenRst) ∧
    ListenOk 1480 true (listenSyn 536) .opens ∧
    ¬ ListenOk 1480 false (listenSyn 8 true) (.reply listenRst) ∧ ListenOk 1480 false (listenSyn 8 true) .opens := by
  simp only [ListenOk]
  decide +kernel

/-- SYN-SENT after `openSyn` (ISS 1000, no Timestamps): the peer's
<SYN,ACK> acknowledging it (ACK `ack`), with MSS option `m`, and Timestamps
when `ts`. -/
def synAckRx (m : UInt16) (act : RxAction) (ts : Bool := false) (ack : UInt32 := 1001) : Rx :=
  mkRx 10 5000 ack fSynAck 0 (opts := [.mss m] ++ (if ts then [.timestamps 7 0] else []))
    (action := act)

/-- **Negative (the floor):** in SYN-SENT a <SYN,ACK> with MSS 0, taken as
`minSendMss`, is processed; a reset is not allowed. -/
theorem synSent_reset_floor :
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [.sent openSyn] (synAckRx 0 .replyRst) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed [.sent openSyn] (synAckRx 0 .process) := by
  decide +kernel

/-- **Negative:** in SYN-SENT a <SYN,ACK> with MSS 536 is processed; a reset
is not allowed. Our <SYN> carried no Timestamps, so a <SYN,ACK> with MSS 8
and Timestamps uses none and leaves eight octets: it is processed too. -/
theorem synSent_reset_neg :
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [.sent openSyn] (synAckRx 536 .replyRst) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed [.sent openSyn] (synAckRx 536 .process) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [.sent openSyn] (synAckRx 8 .replyRst true) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed [.sent openSyn] (synAckRx 8 .process true) := by
  decide +kernel

/-- **MMS_S (RFC 9293 §3.7.1):** a listener whose MMS_S at OPEN is at most
TCPhdrsize may answer a <SYN> with a reset, and one with more room may not,
whatever the MSS option: MMS_S 20 (an IPv4 device of MTU 40) leaves no room,
21 leaves one octet; with Timestamps used MMS_S 32 (an IPv6 device of MTU 72)
leaves none and 33 one. A listener that does not offer Timestamps counts
twenty at MMS_S 32. -/
theorem listen_reset_mms :
    ListenOk 20 false (listenSyn 1460) (.reply listenRst) ∧
    ¬ ListenOk 21 false (listenSyn 1460) (.reply listenRst) ∧
    ListenOk 32 true (listenSyn 1460 true) (.reply listenRst) ∧
    ¬ ListenOk 33 true (listenSyn 1460 true) (.reply listenRst) ∧
    ¬ ListenOk 32 false (listenSyn 1460 true) (.reply listenRst) := by
  simp only [ListenOk]
  decide +kernel

/-- An IPv6 connection's network. -/
def net6 : Network := .ipv6 1#128 2#128

/-- **MMS_S (RFC 9293 §3.7.1):** in SYN-SENT a <SYN,ACK> with MSS 536 may be
answered with a reset when MMS_S is twenty (no room past the header), and
not at 21. MMS_S is the path limit of the connection's IP version: with an
IPv6 limit of 20 and an IPv4 one of 1500, an IPv6 connection may reset and
an IPv4 one may not. -/
theorem synSent_reset_mms :
    ActionOk net { exWireConfig with initialPathLimit := 20 } agreed [.sent openSyn]
      (synAckRx 536 .replyRst) ∧
    ¬ ActionOk net { exWireConfig with initialPathLimit := 21 } agreed [.sent openSyn]
      (synAckRx 536 .replyRst) ∧
    ActionOk net6 { exWireConfig with initialIpv6PathLimit := some 20 } agreed [.sent openSyn]
      (synAckRx 536 .replyRst) ∧
    ¬ ActionOk net { exWireConfig with initialIpv6PathLimit := some 20 } agreed [.sent openSyn]
      (synAckRx 536 .replyRst) := by
  decide +kernel

/-- SYN-SENT, the <SYN,ACK> with MSS `m` (and ACK `ack`) answered with a
reset, then the connection deleted as by ABORT. -/
def synSentAbortTr (m : UInt16) (ack : UInt32 := 1001) : List (Entry Unit) :=
  [.sent openSyn sMore, .received (synAckRx m .replyRst (ack := ack)) rMore, .wire (.closed 11 .abort)]

/-- No cause but the zero-room one can hold in these logs. -/
theorem abort_only_noRoom (tr : List (Entry Unit)) (h : AbortCloseOk net exWireConfig agreed tr)
    (i t : Nat) (hi : tr[i]? = some (.wire (.closed t .abort)))
    (hno : ∀ j < i, ∀ e, tr[j]? = some e → (∃ x m, e = .sent x m) ∨ (∃ x m, e = .received x m)) :
    ∃ j, inResponse tr j i = true ∧ ∃ x m, tr[j]? = some (.received x m) ∧
      synSentNoRoomAbort net exWireConfig agreed (proj (tr.take j)) x := by
  rcases h i t hi with ⟨j, hj, _, hjt⟩ | ⟨j, hj, _, _, _, hjt, _⟩ | ⟨j, hj, _, _, hjt, _⟩ |
    ⟨j, hj, _, hjt, _⟩ | ⟨j, hj, _, hjt⟩ | hc | ⟨_, hnone, _⟩
  all_goals first
    | exact hc
    | cases hnone
    | (rcases hno j hj _ hjt with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)

theorem abort_with_mss_rejected (m : UInt16) (ack : UInt32) :
    ¬ AbortCloseOk net exWireConfig agreed (synSentAbortTr m ack) := by
  intro h
  obtain ⟨j, hres, _, _, _, hab⟩ := abort_only_noRoom _ h 2 11 rfl (by
    intro j hj e he
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases he
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩)
  obtain ⟨_, _, _, _, _, _, room, _⟩ := hab
  have hdr : ∀ b, synHdrSize b ≤ 32 := fun b => by cases b <;> decide
  have lim : 32 < pathLimit (exWireConfig.pathVersion net.version) (proj ((synSentAbortTr m ack).take j)) := by
    rcases (show j = 0 ∨ j = 1 by have := lt_of_inResponse hres; omega) with rfl | rfl
    · rw [show (synSentAbortTr m ack).take 0 = [] from rfl]; decide +kernel
    · rw [show (synSentAbortTr m ack).take 1 = [.sent openSyn sMore] from rfl]; decide +kernel
  rw [noSendRoom_false _ _ _ (Nat.lt_of_le_of_lt (hdr _) lim)] at room
  cases room

/-- **Negative (the floor):** a <SYN,ACK> with MSS 0 and an acceptable ACK
leaves room (MSS 0 counts as `minSendMss`): answering it with a reset is no
cause for the abort in response to it. -/
theorem abort_cause_floor : ¬ AbortCloseOk net exWireConfig agreed (synSentAbortTr 0) :=
  abort_with_mss_rejected _ _

/-- **Negative:** with MSS 536 there is no cause, and the abort violates
`AbortCloseOk`. -/
theorem abort_cause_neg : ¬ AbortCloseOk net exWireConfig agreed (synSentAbortTr 536) :=
  abort_with_mss_rejected _ _

/-- **Negative (spoofed <SYN,ACK>):** in SYN-SENT a <SYN,ACK> with MSS 0
whose ACK is not acceptable (SEG.ACK = 2000 > SND.NXT = 1001) gets a reset
and is discarded, the connection staying in SYN-SENT (RFC 9293 §3.10.7.3);
it is no cause for an abort. -/
theorem abort_spoofed_neg : ¬ AbortCloseOk net exWireConfig agreed (synSentAbortTr 0 (ack := 2000)) :=
  abort_with_mss_rejected _ _

/-- **Negative (a later abort):** the zero-room <SYN,ACK> answered with a
reset, then the real <SYN,ACK> with MSS 536 processed, then an abort: the
abort is not in response to the zero-room segment, so it has no cause. -/
def lateAbortTr : List (Entry Unit) :=
  [.sent openSyn sMore, .received (synAckRx 0 .replyRst) rMore,
    .received (synAckRx 536 .process) rMore, .wire (.closed 12 .abort)]

theorem abort_late_neg : ¬ AbortCloseOk net exWireConfig agreed lateAbortTr := by
  intro h
  obtain ⟨j, hres, x, m, hjt, hab⟩ := abort_only_noRoom _ h 3 12 rfl (by
    intro j hj e he
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> cases he
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩)
  have hj := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> cases hjt
  all_goals (revert hab hres; simp only [synSentNoRoomAbort]; decide +kernel)

/-- In TIME-WAIT after `c4ActiveTr` (the peer's FIN at 5001): a new <SYN>
at 6000, above the FIN, with MSS option `m` and Timestamps when `ts`. -/
def twSyn (m : UInt16) (act : RxAction) (ts : Bool := false) : Rx :=
  mkRx 40 6000 0 fSyn 5002 (opts := [.mss m] ++ (if ts then [.timestamps 7 0] else []))
    (action := act) (inWindow := false)

/-- The listener's timestamp offer counts toward its send header. -/
def twSynOffered (m : UInt16) (act : RxAction) : Rx :=
  let x := twSyn m act true
  { x with d := { x.d with timestampOffer := true } }

/-- A zero-room listener leaves the fresh SYN on its live TIME-WAIT donor.
Both zero-room cases admit the ordinary ACK, reject a reset, and keep
the donor in TIME-WAIT after the ACK decision. -/
theorem tw_donor_no_room :
    ActionOk TcpProtoSpec.exNet exWireConfig agreed (proj c4ActiveTr) (twSyn 0 .replyAck) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed (proj c4ActiveTr) (twSyn 0 .replyRst) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed (proj c4ActiveTr) (twSynOffered 12 .replyAck) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed (proj c4ActiveTr) (twSynOffered 12 .replyRst) ∧
    timeWait agreed (proj (c4ActiveTr ++ [.received (twSyn 0 .replyAck) rMore])) = true ∧
    timeWait agreed (proj (c4ActiveTr ++ [.received (twSynOffered 12 .replyAck) rMore])) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The donor's local action rule leaves actual listener acceptance to the host. -/
theorem tw_reopen_local :
    ActionOk TcpProtoSpec.exNet exWireConfig agreed (proj c4ActiveTr) (twSyn 0 .reopen) := by
  decide +kernel

/-- **Negative:** a <SYN> with MSS 536 leaves room: it may reopen, not be
reset. With this side's SYN,ACK carrying no Timestamps, a <SYN> with MSS 12
and Timestamps leaves twelve octets: no reset either. -/
theorem tw_reset_neg :
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed (proj c4ActiveTr) (twSyn 536 .replyRst) ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed (proj c4ActiveTr) (twSyn 536 .reopen) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed (proj c4ActiveTr) (twSyn 12 .replyRst true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end NoSendRoom

/-- Changing the path MTU does not re-segment octets that are already in
flight. Two recorded segments still permit only one send in the round. -/
theorem outstanding_budget_after_path_mtu_reduction :
    let first := mkTx 20 1001 5001 fAck (data := [1, 2, 3, 4])
    let second := mkTx 21 1005 5001 fAck (data := [5, 6, 7, 8])
    let flight : List (Entry Unit) := [.sent openSyn sMore, .received peerSynAck rMore,
      .sent synAckAck sMore, .sent first sMore, .sent second sMore]
    let reduced := flight ++ [.wire (.pathMtuReduced 22 536)]
    outstandingSegments agreed flight = 2 ∧ outstandingSegments agreed reduced = 2 ∧
      max (outstandingSegments agreed reduced / 2) 1 = 1 := by
  decide +kernel

section RecoveryEntry

open CausalAvoidance

def blockedEntryPrefix (localSack peerSack : Bool) : List (Entry Unit) :=
  let incoming := mkRx 10 5000 1001 fSynAck 0
    (opts := if peerSack then [.mss 4, .sackPermitted] else [.mss 4])
  [.sent (if localSack then sackSyn else sent openSyn) sMore,
    .received (received incoming) rMore, .sent (sent synAckAck) sMore,
    .sent firstData sMore, .received (duplicate 17) rMore,
    .received (duplicate 18) rMore, .received (duplicate 19) rMore]

def blockedEntryTrace (localSack peerSack : Bool) : List (Entry Unit) :=
  blockedEntryPrefix localSack peerSack ++ [.lossDetected 19 1001]

theorem blocked_third_duplicate_loss_allowed_with_sack :
    LossDetectedOk CausalAvoidance.agreed (blockedEntryTrace true true) := by
  intro pe hp
  simp only [blockedEntryTrace, blockedEntryPrefix, List.cons_append, List.nil_append,
    prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  exact ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel,
    by decide +kernel⟩⟩, fun _ => rfl⟩

theorem blocked_third_duplicate_loss_rejected_with_newreno :
    ¬ LossDetectedOk CausalAvoidance.agreed (blockedEntryTrace false true) := by
  intro h
  have hp : (blockedEntryPrefix false true, Entry.lossDetected 19 1001) ∈
      prefixes (blockedEntryTrace false true) := by
    simp only [blockedEntryTrace, blockedEntryPrefix, List.cons_append, List.nil_append,
      prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial))))))
  have loss := h _ hp
  dsimp only at loss
  rcases loss.2.1 with ⟨hs, _⟩ | ⟨_, hfast⟩ | ⟨hloss, _, _⟩
  · exact absurd hs (by decide +kernel)
  · exact absurd hfast (by decide +kernel)
  · exact absurd hloss (by decide +kernel)

def partialRecoveryWith (ack : UInt32) (useSack : Bool) : List (Entry Unit) :=
  let firstAck := received (mkRx 13 5001 1005 fAck 5001)
  let dup (t : Nat) := received (mkRx t 5001 1005 fAck 5001)
  [.sent (if useSack then sackSyn else sent openSyn) sMore,
    .received (received (if useSack then peerInitial else
      mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 4]))) rMore,
    .sent (sent synAckAck) sMore, .sent firstData sMore, .received firstAck rMore,
    .sent secondData sMore, .sent thirdData sMore, .sent fourthData sMore,
    .received (dup 17) rMore, .received (dup 18) rMore, .received (dup 19) rMore,
    .lossDetected 19 1005, .congestion 19 { cwnd := 20, ssthresh := 8, smss := 4 },
    .sent (sent (mkTx 20 1005 5001 fAck (data := [5, 6, 7, 8]))) sMore,
    .received (received (mkRx 21 5001 ack fAck 5001)) rMore]

def partialRecoveryPrefix := partialRecoveryWith 1013 false

theorem partial_ack_deflation_allowed :
    CongestionStepOk CausalAvoidance.agreed partialRecoveryPrefix
      (congestionNow partialRecoveryPrefix) { cwnd := 16, ssthresh := 8, smss := 4 } := by
  refine ⟨Or.inl (by decide +kernel), ?_⟩
  change 16 ≤ 20 - 8 + 4
  decide +kernel

theorem partial_ack_unchanged_window_rejected :
    ¬ CongestionStepOk CausalAvoidance.agreed partialRecoveryPrefix
      (congestionNow partialRecoveryPrefix) { cwnd := 20, ssthresh := 8, smss := 4 } := by
  intro h
  have hbound := h.2
  change 20 ≤ 20 - 8 + 4 at hbound
  omega

def cubicPartialRecoveryPrefix : List (Entry Unit) :=
  .user 0 (.setCubic true) :: partialRecoveryPrefix

theorem cubic_partial_ack_deflation_allowed :
    CongestionStepOk CausalAvoidance.agreed cubicPartialRecoveryPrefix
      (congestionNow cubicPartialRecoveryPrefix) { cwnd := 16, ssthresh := 8, smss := 4 } := by
  refine ⟨Or.inl (by decide +kernel), ?_⟩
  change 16 ≤ 20 - 8 + 4
  decide +kernel

theorem cubic_partial_ack_unchanged_window_rejected :
    ¬ CongestionStepOk CausalAvoidance.agreed cubicPartialRecoveryPrefix
      (congestionNow cubicPartialRecoveryPrefix) { cwnd := 20, ssthresh := 8, smss := 4 } := by
  intro h
  have hbound := h.2
  change 20 ≤ 20 - 8 + 4 at hbound
  omega

/-- A two-octet ACK deflates NewReno without adding back an SMSS. -/
theorem sub_mss_partial_ack_deflation_allowed :
    let pre := partialRecoveryWith 1007 false
    CongestionStepOk CausalAvoidance.agreed pre (congestionNow pre)
      { cwnd := 18, ssthresh := 8, smss := 4 } := by
  refine ⟨Or.inl (by decide +kernel), ?_⟩
  change 18 ≤ 20 - 2
  decide +kernel

theorem sub_mss_partial_ack_unchanged_window_rejected :
    let pre := partialRecoveryWith 1007 false
    ¬ CongestionStepOk CausalAvoidance.agreed pre (congestionNow pre)
      { cwnd := 20, ssthresh := 8, smss := 4 } := by
  dsimp only
  intro h
  have hbound := h.2
  change 20 ≤ 20 - 2 at hbound
  omega

/-- Both SYNs negotiate SACK, so a partial ACK can leave the window unchanged. -/
theorem sack_partial_ack_unchanged_window_allowed :
    let pre := partialRecoveryWith 1007 true
    CongestionStepOk CausalAvoidance.agreed pre (congestionNow pre)
      { cwnd := 20, ssthresh := 8, smss := 4 } := by
  refine ⟨Or.inl (by decide +kernel), ?_⟩
  change 20 ≤ 20 + 4
  decide +kernel

theorem sack_partial_ack_excess_growth_rejected :
    let pre := .user 0 (.setCubic true) :: partialRecoveryWith 1007 true
    ¬ CongestionStepOk CausalAvoidance.agreed pre (congestionNow pre)
      { cwnd := 25, ssthresh := 8, smss := 4 } := by
  dsimp only
  intro h
  have hbound := h.2
  change 25 ≤ 20 + 4 at hbound
  omega

def sackAck (t : Nat) (ack : UInt32) : Rx :=
  received (mkRx t 5001 ack fAck 5001)

def recoveryRecord : CongestionVars := { cwnd := 4, ssthresh := 8, smss := 4 }

def repeatedRecovery : List (Entry Unit) :=
  [.sent sackSyn sMore, .received (received peerInitial) rMore, .sent (sent synAckAck) sMore,
   .sent firstData sMore,
   .received (sackAck 17 1001) rMore, .received (sackAck 18 1001) rMore, .received (sackAck 19 1001) rMore,
   .lossDetected 19 1001, .congestion 19 recoveryRecord, .sent { firstData with t := 20 } sMore,
   .received (sackAck 30 1005) rMore, .congestion 30 recoveryRecord,
   .sent { secondData with t := 31 } sMore, .received (sackAck 32 1009) rMore,
   .sent { thirdData with t := 33 } sMore,
   .received (sackAck 34 1009) rMore, .received (sackAck 35 1009) rMore, .received (sackAck 36 1009) rMore,
   .lossDetected 36 1009, .congestion 36 recoveryRecord, .sent { thirdData with t := 37 } sMore,
   .received (sackAck 38 1013) rMore, .congestion 38 recoveryRecord, .user 39 .status]

theorem repeatedRecovery_index {i : Nat} {e : Entry Unit}
    (h : repeatedRecovery[i]? = some e) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by
  have hb : i < 24 := (List.getElem?_eq_some_iff.1 h).1
  omega

theorem repeatedRecovery_sent {i : Nat} {x : Tx} {m : SendMore}
    (h : repeatedRecovery[i]? = some (.sent x m)) :
    i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 12 ∨ i = 14 ∨ i = 20 := by
  rcases repeatedRecovery_index h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [repeatedRecovery]

theorem repeatedRecovery_received {i : Nat} {x : Rx} {m : RecvMore}
    (h : repeatedRecovery[i]? = some (.received x m)) :
    i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 10 ∨ i = 13 ∨
      i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 21 := by
  rcases repeatedRecovery_index h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [repeatedRecovery]

theorem repeatedRecovery_loss {i t : Nat} {y : UInt32}
    (h : repeatedRecovery[i]? = some (.lossDetected t y)) : i = 7 ∨ i = 18 := by
  rcases repeatedRecovery_index h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [repeatedRecovery]

theorem repeatedRecovery_congestion {i t : Nat} {c : CongestionVars}
    (h : repeatedRecovery[i]? = some (.congestion t c)) :
    (i = 8 ∨ i = 11 ∨ i = 19 ∨ i = 22) ∧ c = recoveryRecord := by
  rcases repeatedRecovery_index h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [repeatedRecovery]

theorem repeatedRecovery_repairs {i : Nat} {x : Rx} {m : RecvMore}
    (h : repeatedRecovery[i]? = some (.received x m))
    (repairsAck : repairs CausalAvoidance.agreed (repeatedRecovery.take i) x = true) :
    i = 10 ∨ i = 21 := by
  rcases repeatedRecovery_received h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj h)
      exact absurd repairsAck (by decide +kernel)

theorem repeatedRecovery_loss_valid : LossDetectedOk CausalAvoidance.agreed repeatedRecovery := by
  intro pe hp
  simp only [repeatedRecovery, prefixes, prefixesAux, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | trivial
    | exact ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inl
        ⟨by decide +kernel, by decide +kernel⟩⟩, fun _ => rfl⟩

/-- An ACK repairs the first loss and a later clean ACK clears its previous
loss window. The next duplicate-ACK event can open another valid episode. -/
theorem consecutive_recovery_budgets_allowed :
    LossRecoveryOk CausalAvoidance.agreed repeatedRecovery ∧
      LossDetectedOk CausalAvoidance.agreed repeatedRecovery := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, repeatedRecovery_loss_valid⟩
  · intro i t y hi _ _
    rcases repeatedRecovery_loss hi with rfl | rfl
    · exact ⟨8, 19, recoveryRecord, by omega, by decide +kernel, rfl, by decide +kernel⟩
    · exact ⟨19, 36, recoveryRecord, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · unfold RecoveryRoundOk; decide +kernel
  · intro i x m hi repair _
    rcases repeatedRecovery_repairs hi repair with rfl | rfl
    · exact ⟨11, 30, recoveryRecord, by omega, by decide +kernel, rfl, by decide +kernel⟩
    · exact ⟨22, 38, recoveryRecord, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · intro i x m hi repair k t c hk hc _ between pc hpc
    obtain ⟨_, rfl⟩ := repeatedRecovery_congestion hc
    change 4 ≤ pc.cwnd + 4
    omega
  · intro i j s n x m hi repair i' hii' hi'j hsend hstream x' m' hj hcovered
    dsimp only
    intro _
    rcases repeatedRecovery_repairs hi repair with rfl | rfl
    · rcases repeatedRecovery_sent hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
      all_goals
        rcases repeatedRecovery_received hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | omega | decide +kernel
    · rcases repeatedRecovery_sent hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro i t y hi _
    dsimp only
    intro later
    rcases repeatedRecovery_loss hi with rfl | rfl <;>
      exact False.elim (by
        change ((none : Option LossEpisode).isSome = true ∧ _) ∨
          ((none : Option LossEpisode).isNone = true ∧
            ∃ w, (none : Option PrevLossWindow) = some w ∧ _) at later
        rcases later with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h)
  · intro i _ _ _ _ hi _ _ sampled
    have hsample := congrArg Option.isSome sampled
    simp only [Option.isSome_some] at hsample
    rcases repeatedRecovery_sent hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd hsample (by decide +kernel)

end RecoveryEntry


end TcpProtoSpec.TcpAuditR3Witnesses
