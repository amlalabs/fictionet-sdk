import TcpProtoSpec.ZeroWindow

namespace TcpProtoSpec.SynProbeWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable

/-- A simultaneous open whose peer offers no receive window. -/
def peerSyn : Rx := rx 10 (wire rp lp 5000 0 2 0 mss1460 []) [.mss 1460] 5001

def synAck : Tx := tx 11 (wire lp rp 1000 5001 18 65535 mss1460 []) [.mss 1460]

def synAckAgain : Tx := { synAck with t := 3001 }

def opening : List Event :=
  [.sent openSyn, .received peerSyn, .sent synAck, .sent synAckAgain]

def openingEntries : List (Entry Unit) :=
  [.sent openSyn ZeroWindow.sendMore, .received peerSyn ZeroWindow.recvMore,
   .sent synAck ZeroWindow.sendMore, .sent synAckAgain ZeroWindow.sendMore]

/-- Each handshake segment is an actual valid encoded wire operation. -/
theorem opening_valid : ValidTrace exWireCfgOf 0 exNet 0 agreed opening := by
  have h1 : EventOk exNet exWireConfig agreed ([.sent openSyn], .received peerSyn) := by
    event_rules []
  have h2 : EventOk exNet exWireConfig agreed
      ([.sent openSyn, .received peerSyn], .sent synAck) := by
    have hh : synAck.loc.held = fun _ => false := rfl
    have hs : synAck.seg.sackValues = [] := rfl
    have ht : synAck.seg.tsValues = [] := rfl
    have ho : owedReplies agreed [.sent openSyn, .received peerSyn] = [.synAck] := by decide +kernel
    event_rules [hh, hs, ht, ho]
  have h3 : EventOk exNet exWireConfig agreed
      ([.sent openSyn, .received peerSyn, .sent synAck], .sent synAckAgain) := by
    have hh : synAckAgain.loc.held = fun _ => false := rfl
    have hs : synAckAgain.seg.sackValues = [] := rfl
    have ht : synAckAgain.seg.tsValues = [] := rfl
    have ho : owedReplies agreed [.sent openSyn, .received peerSyn, .sent synAck] = [] := by decide +kernel
    event_rules [hh, hs, ht, ho]
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩,
    ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · have hp : withPrefix opening =
        [([], .sent openSyn), ([.sent openSyn], .received peerSyn),
         ([.sent openSyn, .received peerSyn], .sent synAck),
         ([.sent openSyn, .received peerSyn, .sent synAck], .sent synAckAgain)] := rfl
    rw [hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, h1, h2, h3⟩

/-- The SYN's normal retransmission clock reaches R2 even with a zero peer
window. Neither the SYN nor either SYN,ACK is a zero-window probe. -/
theorem opening_reaches_r2 :
    ValidTrace exWireCfgOf 0 exNet 0 agreed opening ∧
    peerAckWindow agreed (proj openingEntries) = some (1000, 0) ∧
    zeroWindowRegime agreed (proj openingEntries) = false ∧
    probeTransmissions agreed openingEntries 1000 = (0, none) ∧
    effectiveTransmissions agreed openingEntries 1000 = (3, some 1) ∧
    stalledSince agreed openingEntries 1000 = some 1 ∧
    reached agreed openingEntries 1000 180001 (.elapsed 180000) = true := by
  exact ⟨opening_valid, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A synchronized zero-window connection still accounts for its actual
one-octet probe; excluding handshake retransmissions does not waive probing. -/
theorem synchronized_probe_counted :
    ValidTrace exWireCfgOf 0 exNet 0 agreed
      (ZeroWindow.opened ++ [.sent (ZeroWindow.probeAt 4000)]) ∧
    zeroWindowRegime agreed (proj
      ([.sent openSyn ZeroWindow.sendMore,
        .received ZeroWindow.zeroSynAck ZeroWindow.recvMore,
        .sent ZeroWindow.openAck ZeroWindow.sendMore,
        .sent (ZeroWindow.probeAt 4000) ZeroWindow.sendMore] : List (Entry Unit))) = true ∧
    probeTransmissions agreed
      ([.sent openSyn ZeroWindow.sendMore,
        .received ZeroWindow.zeroSynAck ZeroWindow.recvMore,
        .sent ZeroWindow.openAck ZeroWindow.sendMore,
        .sent (ZeroWindow.probeAt 4000) ZeroWindow.sendMore] : List (Entry Unit)) 1001 =
      (1, some 4000) := by
  exact ⟨ZeroWindow.probed_valid, by decide +kernel, by decide +kernel⟩

end TcpProtoSpec.SynProbeWitnesses

#print axioms TcpProtoSpec.SynProbeWitnesses.opening_valid
#print axioms TcpProtoSpec.SynProbeWitnesses.opening_reaches_r2
#print axioms TcpProtoSpec.SynProbeWitnesses.synchronized_probe_counted
