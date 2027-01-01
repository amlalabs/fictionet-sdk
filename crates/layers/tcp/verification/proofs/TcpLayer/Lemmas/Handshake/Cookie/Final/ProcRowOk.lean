import TcpLayer.Lemmas.Handshake.Cookie.Final.Facts
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Events
import TcpLayer.Lemmas.Handshake.Cookie.Path.AckGo
import TcpLayer.Lemmas.Handshake.Cookie.SeatNoPending
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Classify
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.LogPremises
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Receive
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Clauses
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.SlotWf
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Timers
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.ListenEntry
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Open.SynRecvGoEcnSync
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Timers

/-!
# The final row of a seated cookie confirmation meets `ProcRowOk`

RFC 4987 section 3.6 with RFC 9293 section 3.10.7.4: one `takeGeneral`
seats the connection a SYN cookie stood for on the LISTEN row `row`
(`TcpLayerCookieSeatedPremises.Run`: the rebuilt <SYN> accepted, ISS at
SEG.ACK - 1, the rebuilt <SYN,ACK> sent) and gives the seated row `c` the
confirming <ACK> `y` in the same call. SYN-RECEIVED takes it: SND.UNA < SEG.ACK
= SND.NXT, so the row enters ESTABLISHED (`TcpLayerCookieSeatedAck.seated_ack_go`)
and runs `arrive_open_general_with` (`hrun`) to the final row `c'`.

`seated_final_procRowOk`: the final row meets `ProcRowOk` against the record's
log after the call, `openInc` (the listener's log, the rebuilt pair, `y` and
its reactions `es`) and the call log `l ++ openEvs .. ++ rest`. It is
`TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_procRowOk` on the seated row
with part (a)'s facts of the seated row against the seated log: every field
of its match but `karn_sync` (`seated_butKarn`; the rebuilt <SYN,ACK> is
untimed), the four row reads, the slot rows, SYN-RECEIVED's classifier facts
and the timer, log and receive premises; the final row's `karn_sync` is the
go lemma's own (after the <ACK> SND.UNA = SND.MAX and the Karn timer was off:
`Run.karnOff`). Derived here: no CLOSE on the wire in the seated log (the
listener's log holds listener entries only, the rebuilt pair is no wire
entry), and the ECN hold clause of the final row (`synRecv_go_ecn_hold_clock`:
the seated row holds no ECN timer, and the host's clock is at least the
call's time, `hclk`).

The final record's pending obligations are one named hypothesis, `npo`
(`TcpLayerCookieShape.SeatNoPending` of the final record), used for the go
lemma's `hnpo` (its `no_pending_obl` and `pending_report_pullable`).

The other hypotheses past the run and the record's side (`run`, `op`) are the
<ACK>'s segment and arrival (`bits`, `hbytes`, `hrun`), the listener's port
(`localPort`, `seated_localPort`), the seated log's endpoint trace (`htr`,
`TcpLayerCookieTrace.cookie_seat_trace_of_listen` at `cookie := true`), the
record's decision on `y` and the reaction entries (`hdata` .. `hone`), and
the step's facts after the call (`hawaits`, `named`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open Machines Machines.Calls
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcRow (ProcRowOk)
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerSackInv (boardOf)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieFinal

variable {M Bf Rn Rw Ow : Type}

/-- **The final row of a seated cookie confirmation meets `ProcRowOk`.** -/
theorem seated_final_procRowOk
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {eff free : U64} {sg : arrive.Seg} {ends : conn.Ends}
    {peerMss : U16} {peerIsn : U32} {accepted seatedRow c' : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net net' : Network} {tag : Cookie.Tag} {localMss : Nat}
    {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore}
    {y : Rx} {ym : RecvMore} {es : List (Entry Msg)} {rest : List (CallsEv Msg)}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    -- the seat (part (a)) and the record's side
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (hnm : slotRecordId at_ row = nm)
    (localPort : ends.local_port = row.ends.local_port)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net' 0 tcpEndpointConfig
      (seatInc inc p a r rm s sm).agreed (entries (seatInc inc p a r rm s sm).log)
      (seatInc inc p a r rm s sm).start.isReopened offer handed cookie)
    -- the <ACK> and its arrival on the seated row (part (d))
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply}
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    -- the record's decision on `y` and the reaction entries
    (hdata : ∀ i, i < sg.text.val →
      y.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hacc : y.d.verdict = rxVerd (TcpEffect.cookieSynAckSent seatedRow sent eff) y.seg)
    (hnxt : y.d.rcvNxt = UInt32.ofNat (TcpEffect.cookieSynAckSent seatedRow sent eff).recv.next.val)
    (hrwnd : y.d.rcvWnd = (TcpEffect.cookieSynAckSent seatedRow sent eff).recv.edge.val -
      (TcpEffect.cookieSynAckSent seatedRow sent eff).recv.next.val)
    (hq : y.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (htsv : y.d.tsVal = rxTsVal (TcpEffect.cookieSynAckSent seatedRow sent eff) y.seg)
    (hinv : y.d.invalidate = rxInv (TcpEffect.cookieSynAckSent seatedRow sent eff) y.seg)
    (hinw : y.d.inWindow = rxInWin (TcpEffect.cookieSynAckSent seatedRow sent eff) y.seg)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hone : ∀ i t c, es[i]? = some (.congestion t c) →
      ∀ e ∈ es.take i, ∀ t' c', e ≠ .congestion t' c')
    -- the final record's pending obligations, as one named statement
    (npo : SeatNoPending (openInc inc p a r rm s sm y ym es))
    -- the step's facts after the call
    (hawaits : awaitsAt nm (toHostLog (seatCalls l nm p r rm s sm ++ procEv nm p y ym :: rest)) =
      awaitsAt nm (toHostLog (seatCalls l nm p r rm s sm)))
    (named : TcpLayerTopHandshakeSynRecvGoMatch.SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws)
      (seatCalls l nm p r rm s sm ++ procEv nm p y ym :: rest) nm c'
      (procInc (seatInc inc p a r rm s sm) (.received y ym :: es)))
    (hclk : eff.val ≤ s'.clock.val)
    (hclock : eff.val < seq.FAR.val)
    (hxp : y.d.throttled = rxReplyPaced (TcpEffect.cookieSynAckSent seatedRow sent eff) y.seg
      .process := by rfl) :
    ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s' (l ++ (openEvs nm p r rm s sm y ym ++ rest)) at_ c'
      (openInc inc p a r rm s sm y ym es) := by
  -- the seated row
  obtain ⟨st0, -, -, gen0, -, now0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss
      run.synAckEnd
  have hid : slotRecordId at_ (TcpEffect.cookieSynAckSent seatedRow sent eff) = nm := by
    rw [← hnm]; unfold slotRecordId; rw [gen0]
  obtain ⟨wf, hgen⟩ := seated_slotWfWith run
    (matched := (TcpEffect.cookieSynAckSent seatedRow sent eff).generation.val > 0) id
  have recv := seated_receive run
  have timers := seated_timers run
  have logs := seated_log run op.toSeating (l' := seatCalls l nm p r rm s sm) (nm' := nm)
  have env := seated_synRecvEnv run op.toSeating
  have hproto := op.proto
  have hst : (TcpEffect.cookieSynAckSent seatedRow sent eff).state = .SynReceived := st0
  have hft : HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent eff).state := by
    rw [hst]; trivial
  -- the <ACK> (part (d))
  obtain ⟨-, hverd, ⟨hrst, hsyn, hack⟩, -, -, -, -, -, c2, -, -, -, -, -, -, -, -, -, -, hgo, -⟩ :=
    TcpLayerCookieSeatedAck.seated_ack_go run.listening run.accept run.seatIss run.synAckEnd op.acked rfl wf
      bits op.ackSeg sack sackLen
  have hid' : slotRecordId at_ c' = nm := by
    rw [← hid]; unfold slotRecordId
    rw [(TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep st0 wf recv.hlo recv.hwnd recv.hruns
      recv.hroom recv.hnot op.ackSeg hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hack (fun _ => recv.hfin0) hverd recv.hrfin
      recv.hnoKept hbytes hgo hrun).generation]
  have hxt : y.t = (TcpEffect.cookieSynAckSent seatedRow sent eff).now.val := by
    rw [op.ackAt, now0]
  -- no CLOSE on the wire in the seated log: listener entries and the rebuilt pair
  have hwire : ∀ t, Entry.wire (.closeRequested t) ∉ entries (seatInc inc p a r rm s sm).log := by
    intro t he
    rw [seatInc_entries] at he
    rcases List.mem_append.mp he with he | he
    · have h := TcpLayerCookieTrace.listenEntry_of_listenEntryOk (op.clean.2.2.1 _ he)
      simp [TcpLayerCookieTrace.ListenEntry] at h
    · simp at he
  -- the final record's pending obligations, as the go lemma reads them
  have hnpo : NoPendingEndpointObligations tcpEndpointConfig (seatInc inc p a r rm s sm).agreed
      (entries (seatInc inc p a r rm s sm).log ++ Entry.received y ym :: es)
      (seatInc inc p a r rm s sm).start.isReopened ((seatInc inc p a r rm s sm).own.any Ev.isRebuilt) := by
    have h := npo
    unfold SeatNoPending at h
    rw [TcpLayerCookieInv.openInc_eq_procInc, TcpLayerTopDataGeneralGoLog.procInc_entries] at h
    refine h.cookie_eq ?_
    show ((seatInc inc p a r rm s sm).own ++ (Entry.received y ym :: es).map Ev.entry).any
      Ev.isRebuilt = _
    rw [List.any_append, TcpLayerCookie.any_isRebuilt_map_entry, Bool.or_false]
  -- the ECN hold clause of the final row: the seated row holds no ECN timer
  have prior : EcnHoldClock (TcpEffect.cookieSynAckSent seatedRow sent eff) s'.clock :=
    EcnHoldClock.of_free (run.seatedFacts).timerHold
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrto0, -⟩ := wf.connected hft
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hrtoL, hrto1, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoTimers.synRecv_go_timer_clauses st0 wf
      (fun hold => by rw [(run.seatedFacts).timerHold] at hold; cases hold)
      timers.old_persist_floor timers.old_unowed
      timers.old_tw_only timers.old_idle timers.old_wake timers.old_kam timers.old_utm
      timers.old_iff timers.old_kaf timers.old_os timers.old_lh timers.old_ps
      recv.hlo recv.hwnd recv.hruns recv.hroom recv.hnot op.ackSeg hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hack
      (fun _ => recv.hfin0) hverd recv.hrfin recv.hnoKept hbytes hgo hrun timers.old_cfg.2
      (by rw [now0]; exact hclock)
  have hecn : EcnHoldClock c' s'.clock :=
    TcpLayerTopHandshakeSynRecvGoOpen.synRecv_go_ecn_hold_clock st0 wf recv.hfin0 recv.hlo
      recv.hwnd recv.hruns recv.hroom recv.hnot op.ackSeg hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hack hverd recv.hrfin
      recv.hnoKept hbytes hgo hrun prior hrto0 hrto1 (wf.connected hft).rto_min hrtoL (Nat.le_refl _) (by rw [now0]; exact hclk)
  have hok := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_procRowOk (cookieKey := cookieKey) (deviceMtu := deviceMtu)
    (l := seatCalls l nm p r rm s sm) (rest := rest) (at_ := at_)
    (c := TcpEffect.cookieSynAckSent seatedRow sent eff) (c' := c') (inc := seatInc inc p a r rm s sm)
    (s' := s') (clk := s'.clock) (x := y) (m := ym) (es := es)
    htr st0 wf (by rw [hid]; exact seated_butKarn run op localPort)
    (fun h => absurd (h.symm.trans run.karnOff) Bool.noConfusion) hgen
    (by rw [hproto]; exact env) (by rw [hproto]; exact logs.hph) recv.hui recv.hfin0
    (by rw [hproto]; exact logs.hshift) timers.old_smb (seated_goReads run op)
    (seated_rowClauses run) timers.old_cfg
    (fun hold => by rw [(run.seatedFacts).timerHold] at hold; cases hold)
    timers.old_persist_floor timers.old_unowed
    timers.old_tw_only timers.old_idle timers.old_wake timers.old_kam timers.old_utm timers.old_iff
    timers.old_kaf timers.old_os timers.old_lh timers.old_ps (logs.old_owed _)
    (by rw [hid, hproto]; exact logs.old_armed _)
    recv.hlo recv.hwnd recv.hruns recv.hroom recv.hnot op.ackSeg hrst
    (TcpLayerOldSyn.past_of_no_syn hsyn) hack hverd recv.hrfin
    recv.hnoKept hbytes hgo hrun rfl hdata op.ackTaken hacc hnxt hrwnd hq (fun _ => htsv) hinv hinw hxt
    hes hone hwire hnpo (by rw [hid]; exact hawaits)
    (by rw [hid', hid]; exact named) hecn (by rw [now0]; exact hclock) hxp
  rw [hid, seated_places run] at hok
  rw [TcpLayerCookieInv.open_log_eq, TcpLayerCookieInv.openInc_eq_procInc]
  exact hok

#print axioms seated_final_procRowOk

end TcpLayerCookieFinal
