import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen

/-! # What a processed segment leaves of the handshake

`HandshakeKept`: the peer's first SYN, the crossing of SYNs, the timestamps in use, and whether a
SYN was lost stay. A segment without SYN leaves all four (`HandshakeKept.of_no_syn`). -/

open TcpProtoSpec
open TcpLayerTopDataRfcRx (ourSyns_snoc_received rxs_snoc_received)

set_option autoImplicit false

/-- After `x` the log `p` has the same first SYN of the peer, crossed SYNs or not as before, the
same use of timestamps, and the same answer to whether a SYN or SYN,ACK was lost. -/
structure HandshakeKept (a : Agreed) (p : List Event) (x : Rx) : Prop where
  peerSyn : TcpProtoSpec.peerSyn (p ++ [.received x]) = TcpProtoSpec.peerSyn p
  crossing : crossingSyns (p ++ [.received x]) = crossingSyns p
  stamps : tsOkNow a (p ++ [.received x]) = tsOkNow a p
  lost : synLost (p ++ [.received x]) = synLost p

theorem HandshakeKept.of_no_syn {a : Agreed} {p : List Event} {x : Rx}
    (noSyn : x.seg.header.flags.syn = false) : HandshakeKept a p x := by
  obtain ⟨first, all, crossed, ours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x noSyn
  refine ⟨first, crossed, by unfold tsOkNow handshakeSeen; rw [first, all, ours], ?_⟩
  have initial : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, noSyn]
  have synAck : x.seg.isSynAck = false := by simp [Segment.isSynAck, noSyn]
  unfold synLost
  rw [ourSyns_snoc_received, rxs_snoc_received, List.filter_append, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, initial, synAck, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, List.append_nil]
