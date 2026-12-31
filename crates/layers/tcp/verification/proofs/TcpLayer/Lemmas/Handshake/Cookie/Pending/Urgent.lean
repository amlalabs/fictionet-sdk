import TcpLayer.Lemmas.Handshake.Cookie.Final.Facts
import TcpLayer.Lemmas.Handshake.Cookie.Path.AckGo
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Receive
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.SlotWf
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Host
import TcpLayer.Lemmas.Data.General.Go.Urgent

/-!
# The urgent report a seated cookie confirmation owes is queued

RFC 9293 §3.10.7.4, sixth check: "If the URG bit is set, RCV.UP <-
max(RCV.UP,SEG.UP), and signal the user that the remote side has urgent
data if the urgent pointer (RCV.UP) is in advance of the data consumed."
The seated row (`cookieSynAckSent seatedRow sent`, SYN-RECEIVED) takes the
confirming <ACK> `y` on the SYN-RECEIVED go path (RFC 4987 §3.6).

`seated_urgent_owed`: whenever the log before `y` (the listener's log and
the rebuilt pair) owes `y` an urgent report, the go step queues one
(`urgentReport c c' sg`), with the remaining count the rule names. It is the
second half of `go_urgent_report_log` on the seated row's match
(`seated_butKarn`), as `TcpLayerCookieFinal.seated_urgent` is the first.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerCookieSeatedPremises
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookiePending

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff free : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- **The urgent report owed is queued** on the seated row. `hnxt` is the
record's decision on the <ACK> (RCV.NXT, the seated row's). -/
theorem seated_urgent_owed
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (localPort : ends.local_port = row.ends.local_port)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    (hnxt : y.d.rcvNxt = UInt32.ofNat (TcpEffect.cookieSynAckSent seatedRow sent eff).recv.next.val) :
    let tr := entries inc.log ++ [Entry.received r rm, Entry.sent s sm]
    phase a (proj tr ++ [.received y]) = .synchronized →
    (peerFinSeq a (proj tr)).isNone = true →
    ∀ uOff, rxUrgentOffset a (proj tr) y = some uOff →
    (receivedStream tr).length < uOff →
    (match rcvUpOffset a (proj tr) with
     | none => true
     | some v => decide (v ≤ (receivedStream tr).length) || decide (v < uOff)) = true →
    ∃ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport (TcpEffect.cookieSynAckSent seatedRow sent eff)
        c' sg = some n ∧ n = uOff - (receivedStream tr).length := by
  obtain ⟨st0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept
      run.seatIss run.synAckEnd
  obtain ⟨wf, -⟩ := seated_slotWfWith run (matched := True) (fun _ => trivial)
  have recv := seated_receive run
  obtain ⟨-, hverd, ⟨hrst, hsyn, hack⟩, ack, -, -, -, -, -, hlift, hadv, hmax, hlow, -⟩ :=
    TcpLayerCookieSeatedAck.seated_ack_go run.listening run.accept run.seatIss run.synAckEnd op.acked rfl wf
      bits op.ackSeg sack sackLen
  obtain ⟨-, -, -, -, -, hrem⟩ :=
    TcpLayerTopHandshakeSynRecvGoHost.synRecv_go_host st0 wf recv.hrfin recv.hnoKept op.ackSeg
      hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hack hverd hbytes hlift hadv hmax hlow hrun
  have hm := TcpLayerCookieFinal.seated_butKarn run op localPort
  have hst : (TcpEffect.cookieSynAckSent seatedRow sent eff).state = .SynReceived := st0
  have hft : HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent eff).state := by
    rw [hst]; trivial
  have hnss : (TcpEffect.cookieSynAckSent seatedRow sent eff).state ≠ .SynSent := by
    rw [hst]; intro h; cases h
  have sh := op.shape
  have hph : phase (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto ≠ .synSent := by
    show phase a (seatInc inc p a r rm s sm).proto ≠ .synSent
    rw [op.proto, TcpLayerCookieTrace.phase_rs a sh]; intro h; cases h
  have hest : phase (seatInc inc p a r rm s sm).agreed
      ((seatInc inc p a r rm s sm).proto ++ [.received y]) = .synchronized := by
    show phase a ((seatInc inc p a r rm s sm).proto ++ [.received y]) = .synchronized
    rw [op.proto]; exact TcpLayerCookieTrace.phase_rsy a sh op.ackTaken
  have urg := (TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
    hm hft hnss hph recv.hrfin op.ackSeg hest hnxt hrem).2
  rw [← seatInc_entries inc p a r rm s sm]
  exact urg

#print axioms seated_urgent_owed

end TcpLayerCookiePending
