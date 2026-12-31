import TcpLayer.Lemmas.Handshake.Cookie.Records.Ctx
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecords
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory

/-!
# The final row's learned path and SACK scoreboard after a seated cookie confirmation

RFC 4987 section 3.6, RFC 9293 section 3.10.7.4. The record's log after the
confirmation is `openInc ..`: the listener's log, the rebuilt <SYN> `r`, the
rebuilt <SYN,ACK> `s`, the <ACK> `y` and its reaction entries `es`
(`ReactEntry`: an urgent report, a congestion record and the like).

* `seated_final_rowPathCong`: the seated row learned no path (`accept_syn`
  leaves `SendCold::EMPTY`, `path_mss = FAR`), the go path keeps it
  (`synRecv_go_path_mss_any`), and the log holds no path-MTU event, so the
  final row is fresh on the path (`RowPathCong.fresh`).
* `seated_final_rowSackCong`: the rebuilt <SYN> offers no SACK (RFC 4987
  section 3.6: a cookie carries the MSS only), so the log never agrees SACK
  and nothing is reported on it (`sackReport_not_agreed`); after the
  <ACK> SND.UNA = SND.MAX, so the scoreboard holds no run
  (`synRecv_go_tail_rows`) and no first segment is owed
  (`FirstOwed.of_none_out`).

Native check (`cookie_seat_fact.rs`, 210,698 seated
confirmations): no SACK run on any final row, SND.UNA = SND.MAX, SACK and
Timestamps off.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieRecords

variable {M Bf Rn Rw Ow : Type}
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- **The final row's learned path** (see the module comment). -/
theorem seated_final_rowPathCong
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    {ym : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    TcpLayerTopRowPath.RowPathCong deviceMtu c' (openInc inc p a r rm s sm y ym es) := by
  obtain ⟨c2, g⟩ := seated_go run op bits hbytes hrun
  have hpm := TcpLayerTopRowsInvPlusArriveSynRecvRowRecords.synRecv_go_path_mss_any g.state g.wf
    g.recv.hlo g.recv.hwnd g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst (TcpLayerOldSyn.past_of_no_syn g.syn) g.ack
    g.goVerdict g.recv.hrfin g.recv.hnoKept hbytes g.go hrun
  have far : (TcpEffect.cookieSynAckSent seatedRow sent eff).send_cold.path_mss = seq.FAR := by
    obtain ⟨start, -, -, heq⟩ := run.closed
    rw [heq]
    change accepted.send_cold.path_mss = seq.FAR
    rw [run.acceptedCold]
    simp [conn.SendCold.EMPTY_eq]
  have f := g.facts
  have notFast : (TcpEffect.cookieSynAckSent seatedRow sent eff).congestion.recovery ≠ .Fast := by
    rw [f.recovery]; intro h; cases h
  have cg := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native g.state g.wf g.recv.hlo
    g.recv.hwnd g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst (TcpLayerOldSyn.past_of_no_syn g.syn) g.ack g.goVerdict
    g.recv.hrfin g.recv.hnoKept hbytes g.go hrun notFast f.prevLoss f.una (Nat.le_of_eq f.max)
  refine TcpLayerTopRowPath.RowPathCong.fresh
    (csend := fun _ _ => by rw [cg.mss, g.keep.agreed]; exact f.congMss) (csendTw := fun _ => by rw [cg.mss, g.keep.agreed]; exact f.congMss) (opening := fun syn => by rcases g.keep.live_state with e | e | e | e | e <;> rw [e] at syn <;> cases syn) (hpm.trans far) (fun cfg => ?_)
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  rw [openInc_proto op.listenClean,
    TcpLayerTopRowPath.pathLimit_append_quiet _ _ _ (fun e he t n => by
      obtain ⟨t', rfl⟩ := hws e he
      exact ⟨nofun, nofun⟩)]
  exact TcpLayerTopRowPath.pathLimit_append_quiet cfg [] [.received r, .sent s, .received y]
    (fun e he t n => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact ⟨nofun, nofun⟩)

/-- **The final row's SACK scoreboard** (see the module comment). -/
theorem seated_final_rowSackCong
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    (ym : RecvMore) (es : List (Entry Msg)) :
    TcpLayerTopRowSack.RowSackCong (runsLaw laws) c' (openInc inc p a r rm s sm y ym es) := by
  obtain ⟨c2, g⟩ := seated_go run op bits hbytes hrun
  obtain ⟨heq, -⟩ := g.una_max
  obtain ⟨-, -, -, -, -, -, -, hsack, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_tail_rows g.state g.wf g.recv.hlo g.recv.hwnd
      g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst (TcpLayerOldSyn.past_of_no_syn g.syn) g.ack (fun _ => g.recv.hfin0)
      g.goVerdict g.recv.hrfin g.recv.hnoKept hbytes g.go hrun
  have hruns' : TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked c'.send.una.val
      c'.send.una.val := by
    have h' : TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked c'.send.una.val c'.send.max.val :=
      TcpLayerSackInv.runsInv_mono hsack (Nat.le_succ _) (Nat.le_refl _)
    rwa [← heq] at h'
  have noSack : r.seg.hasSackPermitted = false := by rw [op.synSeg]; rfl
  have unsent : (TcpEffect.cookieSynAckSent seatedRow sent eff).send_cold.rxt = 0#u64 := by
    obtain ⟨start, -, -, heq⟩ := run.closed
    rw [heq]
    change accepted.send_cold.rxt = 0#u64
    rw [run.acceptedCold]
    simp [conn.SendCold.EMPTY_eq]
  have cold := TcpLayerTopRowsInvPlusArriveSynRecvRowRecords.synRecv_go_send_cold g.state g.wf g.recv.hlo g.recv.hwnd
    g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst (TcpLayerOldSyn.past_of_no_syn g.syn) g.ack g.goVerdict
    g.recv.hrfin g.recv.hnoKept hbytes g.go hrun (congrArg UScalar.val g.facts.una) (Nat.le_of_eq g.facts.max)
    (.of_zero unsent)
  refine TcpLayerTopRowSack.RowSackCong.of_empty
    (TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq hruns') (fun _ => ?_)
    (TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (congrArg UScalar.val heq).symm))
    (fun _ => cold.1) (fun _ => .of_answered (by
      unfold TcpLayerSackInv.Unanswered; rcases g.keep.live_state with e | e | e | e | e <;> rw [e] <;> nofun) cold.2)
  apply TcpLayerTopRowSack.sackReport_not_agreed
  change sackAgreed (openInc inc p a r rm s sm y ym es).proto = false
  rw [openInc_proto op.listenClean]
  have sh := op.shape
  simp [sackAgreed, peerSyn, rxs, Event.rx?, Segment.isSyn, sh.r_flags, Cookie.synOnly, sh.r_taken,
    noSack]

#print axioms seated_final_rowPathCong
#print axioms seated_final_rowSackCong

end TcpLayerCookieRecords
