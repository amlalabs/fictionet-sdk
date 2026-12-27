import TcpLayer.Lemmas.Data.EcnRefused
import RfcFormTcp.Theorems
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvEntryEcnSyncRow
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Entered
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.PeerSyns
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PassiveNoSyn

/-! # The ECN agreement after a processed segment in SYN-RECEIVED

An old SYN with a good ACK is the peer's first SYN,ACK (`peerSyns_snoc_first`). With ECE and without
CWR it agrees on ECN as the peer's SYN did; any other pair of bits is a non-ECN-setup SYN,ACK, after
which no data is marked and no CE mark must be answered (RFC 3168 section 6.1.1). -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralGoAdvEcnRow (EcnAgreed)

set_option autoImplicit false

namespace TcpLayerOldSyn

/-- A SYN,ACK ends ECN exactly when it is a non-ECN-setup SYN,ACK. -/
theorem ecnEnds_eq {sg : arrive.Seg} {s : Segment} (rel : SegRel sg s)
    (synAck : s.isSynAck = true) : ecnEnds sg = s.isNonEcnSetup := by
  simp only [Segment.isSynAck, Bool.and_eq_true] at synAck
  unfold ecnEnds
  rw [← rel.flags]
  simp [Segment.isNonEcnSetup, Segment.isEcnSetup, Segment.isEcnSetupSyn,
    Segment.isEcnSetupSynAck, Segment.isInitialSyn, Segment.isSynAck, Segment.isSyn,
    synAck.1, synAck.2]

/-- A segment processed in SYN-RECEIVED that does not end ECN leaves the endpoint free to mark its
segments: the peer's first SYN,ACK is then an ECN-setup one (RFC 3168 section 6.1.1). -/
theorem ecnMayMark_process {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {x : Rx} {sg : arrive.Seg} (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived)
    (noOwn : x.seg.header.flags.syn = true → ∀ s ∈ ourSyns p, s.isInitialSyn = false)
    (rel : SegRel sg x.seg) (hasAck : x.seg.header.flags.ack = true) (taken : x.d.action = .process)
    (stays : ecnEnds sg = false) (may : ecnMayMark p = true) :
    ecnMayMark (p ++ [.received x]) = true := by
  have sent : txs (p ++ [.received x]) = txs p := TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx _ _
  cases syn : x.seg.header.flags.syn with
  | false =>
    rwa [TcpLayerTopDataGeneralGoSameAckFields.ecnMayMark_snoc_nonsyn _ _ syn]
  | true =>
    have synAck : x.seg.isSynAck = true := by simp [Segment.isSynAck, syn, hasAck]
    have setup : x.seg.isNonEcnSetup = false := (ecnEnds_eq rel synAck).symm.trans stays
    have peers := peerSyns_snoc_first valid waiting (noOwn syn) taken synAck
    unfold ecnMayMark at may ⊢
    rw [sent, TcpLayerEcnRefused.ecnRefused_snoc_peerSyn peers
      (TcpLayerEcnRefused.refusesEcn_of_ack hasAck), peers, List.any_append]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at may
    simp [may, setup]

variable {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- `EcnAgreed` of the row a processed segment leaves in SYN-RECEIVED. -/
theorem ecnAgreed_go {deviceMtu : Aeneas.Std.U32} {cfgOf : Std.Array U8 32#usize → LocalConfig}
    {key : Std.Array U8 32#usize} {net : Network}
    {nm : Nat} {l : List (CallsEv Msg)} {c c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool} {sg : arrive.Seg} {x : Rx}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc)
    (htr : EndpointTraceUntimed cfgOf key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv deviceMtu lwB lwE c
      inc.agreed inc.proto rs)
    (past : PastSyn c sg x.seg) (rel : SegRel sg x.seg)
    (hasAck : x.seg.header.flags.ack = true) (taken : x.d.action = .process)
    (noEct : ectEver inc.proto = false) (settled : c'.agreed = agreedAfter sg c.agreed) :
    EcnAgreed c' inc.proto x := by
  have live : HasFourTuple c.state := by rw [env.state]; trivial
  cases syn : x.seg.header.flags.syn with
  | false =>
    exact .of_no_syn hm live syn
      (settled.trans (agreedAfter_of_no_syn (by rw [← rel.flags]; exact syn) _))
  | true =>
    have old := past syn
    have synAck : x.seg.isSynAck = true := by simp [Segment.isSynAck, syn, hasAck]
    obtain ⟨peer, known, -⟩ := env.peer_irs
    have passive : passiveOpen inc.proto = true :=
      env.passive.mpr ((TcpLayerReturnsToListen.returnsToListen_iff c).mp old.passive).1
    have events := htr.events_ok
    have noOwn := TcpLayerTopTimersRowEmitResidual.passive_noInitialSyn events
      htr.user_calls_state htr.syn_requires_open htr.1 hm.not_ended (by
        rw [show peerSyn (proj (entries inc.log)) = some peer from known]; rfl)
      (hm .syn_recv_reopen_log (by decide) env.state) passive
    have peers : peerSyns (inc.proto ++ [.received x]) = peerSyns inc.proto ++ [x.seg] :=
      peerSyns_snoc_first events env.phase noOwn taken synAck
    have sent : txs (inc.proto ++ [.received x]) = txs inc.proto :=
      TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx _ _
    have refusal := TcpLayerEcnRefused.ecnRefused_snoc_peerSyn peers
      (TcpLayerEcnRefused.refusesEcn_of_ack hasAck)
    cases ends : ecnEnds sg with
    | true =>
      have non : x.seg.isNonEcnSetup = true := (ecnEnds_eq rel synAck).symm.trans ends
      refine ⟨fun ect => absurd (noEct.symm.trans ect) (by decide), ?_, ?_⟩ <;>
      · intro may
        simp [ecnMayMark, ecnRequired, refusal, non] at may
    | false =>
    have same : c'.agreed = c.agreed := by rw [settled, agreedAfter, ends]; rfl
    refine ⟨fun ect => absurd (noEct.symm.trans ect) (by decide), ?_, ?_⟩ <;> rw [same]
    · -- The peer's SYN was an ECN-setup SYN too.
      intro may
      refine (hm.ecn_sync live).2.1 ?_
      have member : ∃ s ∈ peerSyns inc.proto, s.isSyn = true := by
        rcases peerSyns_snoc_ack (x := x) (p := inc.proto) (by rw [known]; rfl) hasAck with
          kept | first
        · have := congrArg List.length (kept.symm.trans peers)
          simp at this
        · obtain ⟨s, found⟩ := Option.isSome_iff_exists.mp first
          refine ⟨s, by unfold peerSyns; unfold peerInitialSyn at found; simp [found], ?_⟩
          unfold peerInitialSyn at found
          obtain ⟨r, isFirst, rfl⟩ := Option.map_eq_some_iff.mp found
          have := List.find?_some isFirst
          simp only [Segment.isInitialSyn, Bool.and_eq_true] at this
          exact this.1.1
      obtain ⟨s, inPeers, isSyn⟩ := member
      unfold ecnMayMark at may ⊢
      rw [sent, refusal, peers, List.any_append] at may
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at may ⊢
      obtain ⟨⟨⟨ours, -⟩, oursNot⟩, theirsNot, -⟩ := may
      refine ⟨⟨⟨ours, List.any_eq_true.mpr ⟨s, inPeers, ?_⟩⟩, oursNot⟩, theirsNot⟩
      have := List.any_eq_false.mp (TcpLayerEcnRefused.peerSyns_of_not_refused theirsNot) s inPeers
      simpa [Segment.isNonEcnSetup, isSyn] using this
    · intro must _
      refine (hm.ecn_sync live).2.2.1 ?_ (by rw [known]; rfl)
      unfold ecnRequired at must ⊢
      rw [sent, refusal] at must
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at must ⊢
      exact ⟨must.1, must.2.1⟩

end TcpLayerOldSyn
