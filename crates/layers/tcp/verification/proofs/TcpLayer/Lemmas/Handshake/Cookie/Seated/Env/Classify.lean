import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Segs
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.LogClauses
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env

/-!
# The SYN-RECEIVED classifier's facts for the seated row

`seated_synRecvEnv`: the row a cookie confirmation seats (RFC 4987 §3.6) and
the record's log `[.received r, .sent s]` (the rebuilt <SYN> and <SYN,ACK>)
meet `SynRecvEnv`, with the receive state RCV.NXT = SEG.SEQ+1 of `r`,
nothing held. `synRecvEnv_of_slot` reads these from a host's invariant; here
the row is not yet in a host with this log, so each field is read from the
seated row (`Accepted`, the seat) and the log's state functions (`Proto.lean`,
`Log.lean`), the numbers tied by `Segs.lean`:

* SYN-RECEIVED, ISS = SND.UNA = SEG.ACK-1, SND.NXT = SND.MAX = ISS+1
  (`Accepted.seatConnected`); no FIN; IRS = SEG.SEQ-1, RCV.NXT = IRS+1, the
  window edge at RCV.NXT (RCV.WND 0, the window the <SYN,ACK> announced);
* a passive open from the listener (`Opening.listenerPassive`) with no CLOSE,
  so it goes back to LISTEN (`relistens_rs`, `returnsToListen`);
* no Timestamps (the rebuilt <SYN> carries none, `Run.stampsOff`), no window
  shift, no invalid-ACK attempt (`invalid_ack_at` FAR);
* SND.UNA, SND.NXT and MAX.SND.WND as the log's (`sndState_rs`, `maxWnd_rs`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx
open TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerCookieTrace

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {host : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- The seated row and the log of the rebuilt <SYN> and <SYN,ACK> meet the
SYN-RECEIVED classifier's facts. -/
theorem seated_synRecvEnv
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    (op : Seating deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y) :
    SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) (TcpEffect.cookieSynAckSent seatedRow sent eff) a
      [.received r, .sent s]
      { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  obtain ⟨start, hstart, hsent, heq⟩ := run.closed
  rw [heq]
  have acc := run.acceptedFacts
  have sh := op.shape
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  obtain ⟨c1, c2, c3, c4, c5, c6, _, c8, c9, _, c11, c12, _, c14, _, c16, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _⟩ :=
    acc.seatConnected (ackOwed := ackOwed) (by omega) (by omega) hsent trivial
  have stOff : (seatRow accepted ackOwed start sent eff).agreed.stamps = .Off := run.stampsOff
  have rxOff : rxTsOn (seatRow accepted ackOwed start sent eff) = false := by
    unfold rxTsOn; rw [stOff]
  have passiveC : (seatRow accepted ackOwed start sent eff).opened = .Passive :=
    acc.facts.opened_eq.trans (op.listenerPassive run.listening)
  have back : TcpLayerReturnsToListen.returnsToListen (seatRow accepted ackOwed start sent eff) = true :=
    (TcpLayerReturnsToListen.returnsToListen_iff _).mpr ⟨passiveC, acc.fin⟩
  have rel := relistens_rs a sh op.synPassive
  have nxt : r.seg.header.seq + 1 = rxRcvNxt (seatRow accepted ackOwed start sent eff) :=
    op.seq_next (accepted := accepted) acc
  have ackNxt : s.seg.header.ack = rxRcvNxt (seatRow accepted ackOwed start sent eff) :=
    op.synAckAck.trans nxt
  have hrem : ∀ sa ∈ sentAcks a [.received r, .sent s], ∀ w,
      remainingWindow (rxRcvNxt (seatRow accepted ackOwed start sent eff)) sa = some w →
        w.1 = rxRcvNxt (seatRow accepted ackOwed start sent eff) ∧
          w.2 ≤ rxRcvWnd (seatRow accepted ackOwed start sent eff) := by
    intro sa hsa w hw
    rw [sentAcks_rs a sh op.synAckWindow, List.mem_singleton] at hsa
    subst hsa
    rw [ackNxt] at hw
    unfold remainingWindow at hw
    simp [le32_self'] at hw
  obtain ⟨_, huna, hnxt, hsa⟩ := sndState_rs a sh
  exact
    { state := acc.facts.state
      send_cycle := c1
      send_iss_una := c2
      send_una_nxt := c3
      send_nxt_max := c4
      send_max_lim := c5
      send_span := span_of_room c6
      send_max_win := c8
      send_shift := c9
      recv_cycle := c11
      recv_irs_nxt := c12
      irs_near := by
        show accepted.recv.next.val - accepted.recv.irs.val ≤ 2147483648
        rw [acc.rnext]; omega
      recv_nxt_lim := Nat.lt_of_lt_of_le c16 (Nat.sub_le _ _)
      recv_win := c14
      cold := acc.facts.coldMask
      challenge_le := acc.facts.challengeBound
      una_iss := rfl
      fin := Or.inl acc.fin
      phase := phase_rs a sh
      time_wait := timeWait_rs a sh
      passive := ⟨fun _ => passiveC, fun _ => passiveOpen_rs sh op.synPassive⟩
      relistens_row := rel.trans back.symm
      peer_irs := ⟨r, peerSyn_rs sh, op.seq_irs (accepted := accepted) acc⟩
      retry_listener := ⟨fun _ => ⟨rel, reopenedLog_rs sh op.synFresh⟩, fun _ => back⟩
      paws := op.agreedPaws
      ts_now := (tsOkNow_rs a op.agreedTs).trans rxOff.symm
      ts_some := fun h => by rw [rxOff] at h; cases h
      ts_sync := fun h => by rw [rxOff] at h; cases h
      lr_le := tsState_rs_le a (op.synAt.trans op.synAckAt.symm)
      rcv := receiveState_rs a sh op.synAccepted op.synQueued
      rcv_next := nxt
      in_window := fun x => TcpLayerTopDataProcRecvOk.inWindowOk_of_remainingWindow_le _ x hrem
      windows := hrem
      eff_wnd := by
        intro x hxn hxw
        rw [← hxw]
        apply TcpLayerTopDataProcRecvOk.effectiveRcvWnd_eq_of_remainingWindow_le
        rw [hxn, hxw]
        exact hrem
      wnd_bound := by
        show accepted.recv.next.val - accepted.recv.next.val ≤ _
        rw [Nat.sub_self]
        exact Nat.zero_le _
      snd_una := by rw [huna]; exact op.synAck_seq hstart
      snd_nxt := by
        rw [hnxt, op.synAck_seq hstart]
        show UInt32.ofNat start.val + 1 = UInt32.ofNat sent.val
        rw [hsent, UInt32.ofNat_add, UInt32.ofNat_one]
      snd_max_wnd := by
        rw [maxWnd_rs a sh, op.synSeg]
        show y.seg.header.window.toNat = accepted.send.max_window.val
        rw [op.ackSeg.window, UInt16.toNat_ofNat', acc.maxWindow]
        have hb : sg.window.val < 65536 := sg.window.hBounds
        exact Nat.mod_eq_of_lt hb
      syn_unacked := hsa
      our_syns := by rw [ourSyns_rs sh]; rfl
      listener_sent_syn_ack := fun _ => by rw [ourSyns_rs sh]; simp [s_isSynAck sh]
      listener_initial := fun _ => SeatedFacts.initialSyns_rs sh
      invalid_ack_sync := fun rb k => by
        rw [invalidAckAt_rs]
        exact acc.invalidAck }

#print axioms seated_synRecvEnv

end TcpLayerCookieSeatedPremises
