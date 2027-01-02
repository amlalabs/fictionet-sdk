import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.Handshake.SynRecv.SynCheck

/-! # The decision on a segment processed in SYN-RECEIVED

`processedRx` is `openRx` with the action `process`. An old SYN with an ACK is the peer's first
SYN,ACK, whose decision names its own TSval even with Timestamps off, when no check reads it; a
SYN,ACK that crosses ours has the same (`crossingDecision`). The decision meets `RecvOk`
(`recvOk_processedRx`), and a processed segment has no SYN or an old one (`pastSyn_of_process`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopHandshakeSynRecvClassifyEnv TcpLayerTopHandshakeSynRecvClassifyRfc

set_option autoImplicit false

namespace TcpLayerOldSyn

variable {B E : Type}

/-- The decision on the segment `arv`, processed on the SYN-RECEIVED row `c`. -/
def processedRx (c : conn.Conn B E) (t : Nat) (bytes : Bytes) (arv : Arrival) (ceHon : Bool)
    (queued : List UInt32) (samp : Option UInt32) : Rx :=
  { openRx c t bytes arv .process ceHon queued samp with
    d.tsVal := if arv.segment.isSynAck then (arv.segment.tsValues.map (·.1)).head?
      else rxTsVal c arv.segment }

/-- With Timestamps on the decision names the TSval the row reads. -/
theorem processedRx_tsVal {c : conn.Conn B E} (on : rxTsOn c = true) (t : Nat) (bytes : Bytes)
    (arv : Arrival) (ceHon : Bool) (queued : List UInt32) (samp : Option UInt32) :
    (processedRx c t bytes arv ceHon queued samp).d.tsVal = rxTsVal c arv.segment := by
  show (if arv.segment.isSynAck then _ else _) = _
  simp only [rxTsVal, on, ↓reduceIte, ite_self]

/-- `ActionOk` does not read the TSval. -/
theorem actionOk_processedRx {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {c : conn.Conn B E} {t : Nat} {bytes : Bytes} {arv : Arrival} {ceHon : Bool}
    {queued : List UInt32} {samp : Option UInt32}
    (ok : ActionOk net cfg a p (openRx c t bytes arv .process ceHon queued samp)) :
    ActionOk net cfg a p (processedRx c t bytes arv ceHon queued samp) := by
  have same (x : Rx) (v : Option UInt32) :
      ActionOk net cfg a p { x with d.tsVal := v } = ActionOk net cfg a p x := rfl
  exact (same (openRx c t bytes arv .process ceHon queued samp) _).mpr ok

variable {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- A segment processed in SYN-RECEIVED has no SYN, or an old one. -/
theorem pastSyn_of_process {deviceMtu : Aeneas.Std.U32} {net : Network} (rb : Usize)
    (key : Std.Array U8 32#usize) {nm : Nat} {l : List (CallsEv Msg)} {c : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (env : SynRecvEnv deviceMtu lwB lwE c inc.agreed inc.proto rs) (open_ : c.recv.fin = false)
    {t : Nat} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} (rel : SegRel sg arv.segment)
    (rst : arv.segment.header.flags.rst = false) {ceHon : Bool} {q : List UInt32}
    {samp : Option UInt32}
    (ok : ActionOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto
      (openRx c t bts arv .process ceHon q samp)) :
    PastSyn c sg arv.segment := by
  intro syn
  obtain ⟨inWindow, listens, before, -⟩ :=
    TcpLayerTopHandshakeSynRecvSynCheck.actionOk_synRecv_syn_process
      (tcpLocalConfigOf rb deviceMtu key) rfl inc.agreed inc.proto _ env.phase env.time_wait ok rfl
      syn rst
  have inWindow : rxInWin c arv.segment = true := inWindow
  rw [TcpLayerTopHandshakeSynRecvClassify.synInWindow_open env] at before
  have cycle := env.recv_cycle
  have near := env.recv_irs_nxt
  have limit := env.recv_nxt_lim
  rw [seq.CYCLE_val] at cycle
  rw [seq.LIMIT_val] at limit
  obtain ⟨pos, lifts, value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by omega))
  have number := syn_pos_iff c rel (by omega) (by omega) env.recv_win syn inWindow pos lifts
  have four : HasFourTuple c.state := by rw [env.state]; trivial
  have sent : c.state ≠ .SynSent := by rw [env.state]; nofun
  have octets := hm.recv_buf_bytes four sent
  dsimp only at octets
  rw [TcpLayerTopHandshakeSynRecv.rcvdData_zero_of_synReceived env.phase, open_] at octets
  have urgent := (hm.rx_urgent_floor four sent open_).1
  exact {
    inWindow
    old := by
      rw [← value]
      by_contra past
      rw [number.mp (by omega)] at before
      cases before
    state := env.state
    passive := env.relistens_row.symm.trans listens
    empty := by omega
    urgent := by have := octets.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at this; omega }

/-- The decision on a segment processed in SYN-RECEIVED meets `RecvOk`. -/
theorem recvOk_processedRx {deviceMtu : Aeneas.Std.U32} (rb : Usize) (key : Std.Array U8 32#usize)
    (net : Network) {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (received : Received net bts (.accept arv.segment)) (now : t = c.now.val)
    (kept : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (rst : arv.segment.header.flags.rst = false) (hasAck : arv.segment.header.flags.ack = true)
    (first : (peerSyns p).any (·.isSynAck) = false ∨ arv.segment.header.flags.syn = false)
    {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (stamps : tsOkNow a (p ++ [.received (processedRx c t bts arv ceHon q samp)]) = tsOkNow a p)
    (ceOn : ceHon = true → arv.ce = true)
    (ceTaken : arv.ce = true → rxInWin c arv.segment = true → ecnRequired p = true → ceHon = true)
    (action : ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (processedRx c t bts arv ceHon q samp))
    (queue : ReceiveQueueOk a p (processedRx c t bts arv ceHon q samp))
    (sampled : ∀ sample, samp = some sample →
      tsOkNow a p = true ∧ acksNew a p (processedRx c t bts arv ceHon q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort t - v.2) :
    RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (processedRx c t bts arv ceHon q samp) := by
  have rtt : RttmOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (processedRx c t bts arv ceHon q samp) := by
    refine TcpLayerTopDataProcRecvOk.rttmOk_open net _ a p _ stamps fun sample isSome => ?_
    obtain ⟨on, acks, v, member, named, value⟩ := sampled sample isSome
    exact ⟨rfl, hasAck, rst, on, acks, v, member,
      (processedRx_tsVal (env.ts_now.symm.trans on) ..).trans named, value⟩
  have option : if isHandshakeSyn p (processedRx c t bts arv ceHon q samp) then
        OptionChoice (arv.segment.tsValues.map (·.1))
          (if arv.segment.isSynAck then (arv.segment.tsValues.map (·.1)).head?
            else rxTsVal c arv.segment)
      else PawsTsInput (tsOkNow a p) arv.segment
          (if arv.segment.isSynAck then (arv.segment.tsValues.map (·.1)).head?
            else rxTsVal c arv.segment) := by
    have later : arv.segment.isInitialSyn = false := by simp [Segment.isInitialSyn, hasAck]
    have handshake : isHandshakeSyn p (processedRx c t bts arv ceHon q samp) =
        (arv.segment.isSynAck && !(peerSyns p).any (·.isSynAck)) := by
      unfold isHandshakeSyn
      rw [show (processedRx c t bts arv ceHon q samp).seg = arv.segment from rfl,
        show (processedRx c t bts arv ceHon q samp).d.action = .process from rfl, later, rst]
      simp
    rw [handshake]
    cases synAck : arv.segment.isSynAck
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact TcpLayerTopDataGeneralRxRecv.pawsTsInput_open a p c _ env.ts_now
    · have none : (peerSyns p).any (·.isSynAck) = false := first.resolve_right fun noSyn => by
        simp [Segment.isSynAck, noSyn] at synAck
      simp only [none, Bool.not_false, Bool.and_self, ↓reduceIte]
      exact TcpLayerTopDataGeneralRxRecv.optionChoice_head _
  exact recvOk_sr_tsVal net rb key a p c t bts arv .process ceHon q samp
    (rxReplyPaced c arv.segment .process) rs _
    (fun on => by simp only [rxTsVal, on, ↓reduceIte, ite_self]) rfl received
    (synced_of_sr a p env.phase) (peerSyn_of_sr a p env.phase) env.paws env.ts_now env.ts_some
    env.ts_sync env.lr_le now env.rcv env.rcv_next (env.in_window _) (env.offered.wider (Nat.zero_le _)) option kept
    action queue rtt (fun h => ⟨ceOn h, rst⟩)
    (fun marked accepted _ _ required => ceTaken marked (rxInWin_of_accept accepted) required)

end TcpLayerOldSyn
