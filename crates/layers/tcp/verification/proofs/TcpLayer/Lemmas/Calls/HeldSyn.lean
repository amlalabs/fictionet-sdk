import RfcFormTcpHeldReadings
import TcpLayer.Lemmas.Handshake.SynSent.SynTrace
import TcpLayer.Lemmas.PeerFirstSyn

/-! # What a connection that holds its pair says of a peer's SYN

It has processed one SYN and processes no other, or it was opened actively. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerCalls

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {net net' : Network} {a : Agreed} {reopened reopened' handedOff handedOff' cookie cookie' : Bool}
  {staleOffer staleOffer' : Nat → List (Option Bool)} {rx : Rx} {m : RecvMore}

/-- After a connection processed a SYN it takes none without an ACK. -/
theorem untaken_after_heard {before after : List (Entry Message)}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (before ++ .received rx m :: after) reopened staleOffer handedOff cookie)
    (known : (peerSyn (proj before)).isSome = true) (process : rx.d.action = .process) : rx.seg.isInitialSyn = false := by
  have ok := trace.events_ok (proj before, .received rx) (by rw [proj_append]; exact mem_withPrefix_split _ _ _)
  simp [Segment.isInitialSyn, TcpLayerPeerFirstSyn.ack_of_processed known ok.recv_ok process]

/-- A SYN without an ACK that a connection processes while it holds its pair is taken after an active OPEN. -/
theorem activeOpen_of_held {c : Inc Message} {after : List (Entry Message)}
    (was : EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log) reopened staleOffer handedOff cookie)
    (grown : EndpointTraceUntimed cfgOf secret net' tolPpm cfg a (entries c.log ++ .received rx m :: after) reopened' staleOffer'
      handedOff' cookie')
    (live : ended c.proto = false) (holds : tcbsOf c ≠ []) (initial : rx.seg.isInitialSyn = true)
    (process : rx.d.action = .process) : rx.d.activeOpen = true := by
  have unheard : peerSyn (proj (entries c.log)) = none := Option.not_isSome_iff_eq_none.mp fun known =>
    nomatch initial.symm.trans (untaken_after_heard grown known process)
  have syn : rx.seg.isSyn = true := (Bool.and_eq_true_iff.mp initial).1
  rw [((grown.syn_requires_open _ (mem_prefixes_split _ _ _)).2 (by rw [unheard]; rfl) syn process).1]
  by_cases start : phase c.agreed c.proto = .start
  · by_contra no
    exact holds (by simp [tcbsOf, start, show activeOpen c.log = false from Bool.eq_false_iff.mpr no])
  · refine TcpLayerTopHandshakeSynSentSynTrace.openedActively_of_phase_synSent was unheard ?_ live
    unfold phase at start ⊢
    simp_all [established, Conn.proto]

end TcpLayerCalls
