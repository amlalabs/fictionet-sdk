import TcpLayer.Lemmas.Frame.Outer.OpenGeneralDeferredFirst
import TcpLayer.Inv.TopInv.RtoFloor
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralInitialNone
import TcpLayer.Lemmas.Data.General.Rx.PacedLog
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk.TailAndAlive
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoMatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}


section Match

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}

open TcpLayerTopFrame (Part rowMatchesInc_step)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- **`RowMatchesInc` of the processed SYN-RECEIVED row** against the record's
new last log `procInc inc (.received x m :: es)`, for any call log `l ++ r`,
by `TcpLayerTopFrame.rowMatchesInc_step`: `snd_sync` (`synRecv_go_snd_sync`),
`edge_sync` (`synRecv_go_edge_sync`),
the log-observer fields (`synRecv_go_log_fields`), the receive-side fields
(`synRecv_go_recv_fields`), `settings_reads` (`synRecv_go_settings_reads`),
`early_above_next` and `kept_fin_backed` (`synRecv_go_early_fields`),
`written_eq` and `send_buf_bytes` (`synRecv_go_send_fields`), `ts_sync`
(`synRecv_go_ts_sync`, on the old row's `SynRecvEnv`), `ack_allowance_sync`
and `ack_timer_unacked` (`synRecv_go_ack_fields`), `rx_urgent_sync` and
`rx_urgent_floor` (`synRecv_go_urgent_fields`), `urgent_sync`
(`synRecv_go_urgent_sync` on the old log's endpoint trace `htr`), the fields
of nothing outstanding after the ACK (`sent_before`, `retrans_sync`,
`retrans_timer_ge_lastSend`, `last_send_rto`; SND.MAX <= ISS + 1 is the old row's
`RowReads.synrecv_max`, `hreads`), `alive_sync` (`synRecv_go_alive_sync`, on the
old row's `RowReads`), `no_pending_obl` from the step's endpoint trace (`hnpo`,
`synRecv_go_no_pending_obl`), and the fields `SynRecvGoOpenFields` names. `hph`, `hui` and `hfin0` are the old row's
`SynRecvEnv.phase`, `una_iss` and `fin`; `hshift` the send shift in force;
`hsmb` the old row's
`RowsInv.send_max_le_buf`; the receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_rowMatchesInc {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {nm : Nat} {l r : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hkarn0 : c.karn.active = true → c.karn.seq.val ≤ c.send.max.val)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hreads : TcpLayerTopRowReads.SynRecvGoReads c inc)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg)
    (hdata : ∀ i, i < sg.text.val →
      seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (htsv : rxTsOn c = true → x.d.tsVal = rxTsVal c x.seg) (hinv : x.d.invalidate = rxInv c x.seg)
    (hinw : x.d.inWindow = rxInWin c x.seg) (hxt : x.t = c.now.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hone : ∀ i t c, es[i]? = some (.congestion t c) →
      ∀ e ∈ es.take i, ∀ t' c', e ≠ .congestion t' c')
    (hwire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    -- no endpoint obligation pending after the arrival and its reactions
    (hnpo : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    -- the events after the old log open nothing for the record
    (hawaits : awaitsAt nm (toHostLog (l ++ r)) = awaitsAt nm (toHostLog l))
    -- the fields still named
    (named : SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) nm c'
      (procInc inc (.received x m :: es)))
    (hclock : c.now.val < seq.FAR.val)
    (hxp : x.d.throttled = rxReplyPaced c seg .process := by rfl) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) nm c' (procInc inc (.received x m :: es)) := by
  obtain ⟨port, bound⟩ := TcpLayerOuter.open_general_keeps_binding hrun
  have hnu : ∀ e ∈ Entry.received x m :: es, ∀ t c0, e ≠ Entry.user t c0 := by
    intro e he t c0 same
    subst same
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases hes _ h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hst : c.state = .SynReceived := state
  have hsynmax : c.send.max.val ≤ c.send.iss.val + 1 := hreads.synrecv_max hst
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  have hsnd := synRecv_go_snd_sync (l' := l ++ r) (nm' := nm) (m := m) state wf hm hui hshift hlo hwnd hruns
    hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hact hes
  have hedge := synRecv_go_edge_sync (l' := l ++ r) (nm' := nm) (m := m) state wf hm hui
    (by obtain ⟨_, same, -⟩ := env.peer_irs; rw [same]; rfl) hshift hlo
    hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hact hes
  have hest1 := synRecv_go_established k hph hui hes hsnd
  obtain ⟨-, hrcv, hbuf, hearly⟩ := synRecv_go_recv_fields (l' := l ++ r) (nm' := nm) (m := m)
    state wf hm hph hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hdata
    hact hacc hnxt hrwnd hq hes hest1
  have logf := synRecv_go_log_fields k hm hst hph hui hfin0 hrfin hact
    (hverd.imp (fun h => hacc.trans h) (fun h => hacc.trans h.1))
    (by rw [hxseg]; exact hack) (by rw [hxseg]; exact hseg.window) hes
    hsnd hrcv hwire
  have hsr := synRecv_go_settings_reads (l' := l ++ r) (nm' := nm) (x := x) (m := m) k hm hes
  obtain ⟨hearlyA, hkept, hefin⟩ := synRecv_go_early_fields (l' := l ++ r) (nm' := nm)
    (inc' := procInc inc (.received x m :: es)) state wf hlo hwnd hruns hroom hnot hseg hrst past
    hack hverd hrfin hnoKept
    ((hm.early_fin_below_edge (by rw [hst]; trivial) hrfin).imp id And.right) hbytes hgo hrun
  have hts := synRecv_go_ts_sync (l' := l ++ r) (nm' := nm) (m := m) state wf hm env hlo hwnd hruns
    hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hact htsv hinv hinw
    hxt hes
  obtain ⟨hallow, hackunack⟩ := synRecv_go_ack_fields (l' := l ++ r) (nm' := nm) (x := x) (m := m)
    state wf hm hfin0 hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes
    hgo hrun hph hxseg hact hacc hes hxp
  obtain ⟨hrxurg, hrxfloor⟩ := synRecv_go_urgent_fields (l' := l ++ r) (nm' := nm) (m := m)
    state wf hm hph hfin0 hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept
    hbytes hgo hrun hxseg hact hnxt hes hest1
  obtain ⟨hwritten, hsendbuf⟩ := synRecv_go_send_fields (l' := l ++ r) (nm' := nm) (x := x) (m := m)
    state wf hm hui hfin0 hsmb hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept
    hbytes hgo hrun hes
  have hacked : c'.send.iss.val < c'.send.una.val ∧ c'.send.una.val ≤ c'.send.max.val := by
    have := k.una_gt; have := congrArg UScalar.val k.iss; have := congrArg UScalar.val hui
    exact ⟨by omega, k.una_le⟩
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have withheldEq := TcpLayerTopHandshakeSynRecvGoTail.withheld_eq hxseg hact hacc hxp hverd
  have hreply := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_reply state wf hlo hwnd hseg hrst past
    hack hverd hgo hrun (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> nofun)
    (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> nofun)
  obtain ⟨-, hu1, -⟩ := synRecv_go_una_max k hui hsynmax
  have hlen := synRecv_go_send_len state wf hlo hwnd hruns hroom hnot hseg hrst past hack
    hverd hrfin hnoKept hbytes hgo hrun (by unfold textStart; omega)
  have hsent := synRecv_go_sent_before (l' := l ++ r) (nm' := nm) (x := x) (m := m) htr hm hft hui
    hsynmax k hes hlen hsnd
  obtain ⟨hurg, huact⟩ := synRecv_go_cold_urgent state wf hfin0 hlo hwnd hruns hroom hnot hseg hrst
    past hack hverd hrfin hnoKept hbytes hgo hrun
  have hurgent := synRecv_go_urgent_sync (l' := l ++ r) (nm' := nm) htr hm hft hfin0 hui hsmb
    env.send_span k hes hsnd hurg huact
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, r_karn, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  have hkarn := synRecv_go_karn_sync (deviceMtu := deviceMtu) (lwB := bufLaw laws) (lwE := runsLaw laws) (l' := l ++ r) (nm' := nm)
    (inc' := procInc inc (.received x m :: es)) k hui hsynmax hkarn0 r_karn
  have halive := synRecv_go_alive_sync (l' := l ++ r) (nm' := nm) (m := m) state wf hm hreads hui
    hfin0 hshift hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg
    hact hxt hes
  have hProbeAt : c'.retrans.probe_at = c.retrans.probe_at := k.probe_at
  refine TcpLayerTopFrame.rowMatchesInc_step_butKarn hm hkarn synRecvGoChanged
    (by
      intro p hp
      cases p <;> try exact (hp (by decide)).elim
      case repair => exact k.repair
      case probeAt => exact hProbeAt
      case orphaned => exact k.orphaned
      case ended => exact (k.ended hm.release_orphaned.2).trans hm.release_orphaned.2.symm
      case listenerPort => exact port) ⟨rfl, rfl⟩
    [] (fun _ h => absurd h List.not_mem_nil) [] (fun _ h => absurd h List.not_mem_nil)
    true (fun _ => hacked) ?_
  intro f _
  cases f with
  | passive_binding_sync =>
    exact TcpLayerTopFrame.passive_binding_sync_kept hm.passive_binding_sync
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) hnu port bound hawaits
  | release_orphaned =>
    exact TcpLayerTopFrame.release_orphaned_kept (l := l) (nm := nm) hm.release_orphaned
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) hnu k.orphaned
      ((k.ended hm.release_orphaned.2).trans hm.release_orphaned.2.symm)
  | orphan_release =>
    intro _ _ fin released
    have notTw : c.state ≠ .TimeWait := by rw [hst]; exact conn.State.noConfusion
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact (hm.orphan_release hft notTw (k.fin ▸ fin) (k.orphaned ▸ released)).append
      (congrArg (·.fin_timeout_ms) k.settings)
  | probe_at_sync =>
    have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inr state)
    have hneFar : c.send.una ≠ seq.FAR := by
      have h1 := (wf.connected hft).una_le_next
      have h2 := (wf.connected hft).next_le_max
      have h3 := (wf.connected hft).max_lt_limit
      have h4 : seq.LIMIT.val < seq.FAR.val := by rw [seq.LIMIT_val, seq.FAR_val]; decide
      intro h0; have := congrArg UScalar.val h0; omega
    have hpl0 := TcpLayerTopFrame.probeAt_presync_unlatched hm.probe_at_sync (Or.inr state) hneFar
    exact TcpLayerTopFrame.probeAt_far (hProbeAt.trans hfar) (fun _ _ => by
      have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
      change TcpLayerTopInv.probeLatched inc.agreed (procInc inc (Entry.received x m :: es)).proto = false
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
        TcpLayerTopDataGeneralGoAdvRow.cwnd_list (TcpLayerTopInv.probeLatched inc.agreed)
          (fun q t => TcpLayerTopInv.probeLatched_snoc_of _ q _
            (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0)) _ _ hws]
      exact TcpLayerTopInv.probeLatched_snoc_received_of_false _ _ _ hpl0)
  | in_names => exact logf.in_names
  | not_ended => exact logf.not_ended
  | not_awaiting_rst => exact logf.not_awaiting_rst
  | not_pending_abort => exact logf.not_pending_abort
  | no_abort_call => exact logf.no_abort_call
  | no_owed_rst => exact logf.no_owed_rst
  | no_pending_obl => exact synRecv_go_no_pending_obl hnpo
  | sent_le_now => exact logf.sent_le_now
  | pair_eq => exact logf.pair_eq
  | phase_eq => exact logf.phase_eq
  | listening_eq => exact logf.listening_eq
  | listen_sync => exact logf.listen_sync
  | syn_sent_syns => exact logf.syn_sent_syns
  | syn_recv_passive => exact logf.syn_recv_passive
  | syn_recv_reopened => exact logf.syn_recv_reopened
  | syn_recv_reopen_log =>
    exact TcpLayerTopFrame.Fld.off_holds _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl)
  | syn_recv_not_resumed => exact logf.syn_recv_not_resumed
  | syn_recv_listen_carried => exact logf.syn_recv_listen_carried
  | agreed_scaling_sync => exact logf.agreed_scaling_sync
  | agreed_sack_sync => exact logf.agreed_sack_sync
  | repair_sack_sync => exact logf.repair_sack_sync
  | live_sync => exact logf.live_sync
  | state_sync => exact logf.state_sync
  | fin_called_iff => exact logf.fin_called_iff
  | fin_in_closing => exact logf.fin_in_closing
  | fin_sent_iff => exact logf.fin_sent_iff
  | snd_sync => exact hsnd
  | edge_sync => exact hedge
  | unsent_syn_no_syns => exact logf.unsent_syn_no_syns
  | rcv_sync => exact hrcv
  | rx_ack_window_sync => exact logf.rx_ack_window_sync
  | rx_urgent_sync => exact hrxurg
  | agreed_sync => exact logf.agreed_sync
  | our_syns_ws => exact logf.our_syns_ws
  | ts_sync => exact hts
  | settings_sync => exact logf.settings_sync
  | cong_sync => exact named.cong_sync
  | cubic_sync => exact named.cubic_sync
  | ecn_sync => exact named.ecn_sync
  | owed_sync => exact named.owed_sync
  | receive_mss_ok => exact logf.receive_mss_ok
  | device_mss_sync => exact logf.device_mss_sync
  | v6_device => exact logf.v6_device
  | smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_frame hm.smss_le_send_mss (fun _ => hft)
      (by rw [k.mss]) (by rw [k.agreed])
  | path_room => exact logf.path_room
  | syn_unacked_no_text => exact logf.syn_unacked_no_text
  | early_fin_below_edge => exact hefin
  | syn_unacked_fin_sent => exact logf.syn_unacked_fin_sent
  | syn_unacked_syn_acks => exact logf.syn_unacked_syn_acks
  | syn_ack_peer_sync => exact logf.syn_ack_peer_sync
  | ecn_setup_syn_ack => exact logf.ecn_setup_syn_ack
  | urgent_sync => exact hurgent
  | alive_sync => exact halive
  | ack_allowance_sync => exact hallow
  | ack_owed_read =>
    exact TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc_of (deviceMtu := deviceMtu) (l := l ++ r) (nm := nm) (before := c)
      inc x m es hes hm.ack_owed_read hft (by rw [hst]; nofun)
      (fun withheld noAck => by
        cases owed : (owedReplies inc.agreed inc.proto).any Reply.isAck with
        | false => rfl
        | true =>
          rw [synRecv_go_owed_ack_kept hph hact (Or.inr withheld)
            (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes) owed] at noAck
          cases noAck)
      (fun withheld => (hreply.2 ((withheldEq).symm.trans withheld)).ack_owed)
  | ack_timer_unacked => exact hackunack
  | syn_probe_unanswered => exact logf.syn_probe_unanswered
  | tw_una_max => exact logf.tw_una_max
  | tw_retransmit_clear => exact logf.tw_retransmit_clear
  | settings_reads => exact hsr
  | retrans_sync => exact synRecv_go_retrans_sync k hui hsynmax
  | rto_sync => exact named.rto_sync
  | retrans_timer_ge_lastSend => exact synRecv_go_retrans_timer_ge_lastSend k hui hsynmax
  | last_send_rto => exact synRecv_go_last_send_rto k hui hsynmax hsnd
  | karn_sync => exact hkarn
  | sent_before => exact hsent
  | written_eq => exact hwritten
  | send_buf_bytes => exact hsendbuf
  | recv_buf_bytes => exact hbuf
  | recv_early_bytes => exact hearly
  | early_above_next => exact hearlyA
  | kept_fin_backed => exact hkept
  | rx_urgent_floor => exact hrxfloor
  | crossing_offers => exact logf.crossing_offers
  | syn_ack_ts_stamps => exact logf.syn_ack_ts_stamps
  | syn_sent_edge => exact logf.syn_sent_edge
  | syn_ack_ts_offer => exact logf.syn_ack_ts_offer
  | unacked_rx_le =>
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    -- (`synRecv_go_tail_rows`); the reaction events are no arrivals
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, t_nx, -, t_ed, -⟩ :=
      synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0)
        hverd hrfin hnoKept hbytes hgo hrun
    have hnss' : c'.state ≠ .SynSent := by
      rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
    have hft0 : HasFourTuple c.state := by rw [hst]; trivial
    have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
    have hproto := TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es
    show UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc.agreed
      (procInc inc (.received x m :: es)).proto
    refine unackedRxLe_arrival hm.unacked_rx_le (fun _ => hft0) (fun h => absurd h hnss')
      (fun _ => ⟨rfl, t_nx, Nat.le_of_eq (by rw [t_ed])⟩) x (proj es) hproto
      (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht) (fun h => absurd h hnss') ?_
      (fun _ => by
        rw [t_ed]
        have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
        omega)
    intro hft' _
    obtain ⟨rs', h1, h2, -⟩ := hrcv hft' hnss'
    rw [hproto] at h1
    exact ⟨rs', h1, h2⟩
  | syn_recv_crossing_offer =>
    exact Fld.off_holds .syn_recv_crossing_offer
      (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl)
  | early_last_newest =>
    obtain ⟨h2, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2cms⟩ :=
      TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo
    have wf0 := wf
    have recvRing := wf0.recv_ring
    have hConnected := wf0.connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
    have edge : c.recv.edge.val < seq.LIMIT.val := by omega
    obtain ⟨-, c3, c4, p, c5, c6, -, -, -, -, -, -, h5st, h5recv, h5buf, h5early, h5fin, run6, -,
      hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.past_tail_any
        (ackKept := TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_ack_kept state wf hgo)
        (bufLaw laws) (runsLaw laws)
        hlo (nxtEdge.trans_lt edge) hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst past
        hack hverd hrfin hbytes hgo hrun h2 h2recv (fun _ => h2cms)
    have hc'early : c'.early = c6.early ∧ c'.recv_cold.early_last = c6.recv_cold.early_last ∧
        keptPeerFin c' = keptPeerFin c6 := by
      rw [TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal]; exact ⟨rfl, rfl, rfl⟩
    have hnss : c.state ≠ .SynSent := by rw [hst]; exact nofun
    obtain ⟨rs1, hrs1, -, -, hkeptf, -, hsa, -⟩ := hm.rcv_sync hft hnss
    have oldRx : TcpLayerOldSyn.OldRx inc.agreed inc.proto x :=
      .of_past (by rw [hxseg]; exact past) (by rw [hxseg]; exact hseg) hnxt
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) (by rw [hrs1]; rfl)
    have reactions : ∀ e ∈ proj es, e.rx? = none := fun e he => by
      obtain ⟨t, rfl⟩ := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes e he; rfl
    have ofText := TcpLayerTopDataGeneralGoEarlyLast.earlyLastNewest_of_text
      (bufLaw laws) (runsLaw laws) (x := TcpLayerOldSyn.textRx x)
      (inc' := procInc inc (.received (TcpLayerOldSyn.textRx x) m :: es))
      run6 h5recv h5buf h5early h5fin (by rw [h5st]; exact h2) hrfin
      (TcpLayerOldSyn.textSeg_rel (by rw [hxseg]; exact hseg))
      (TcpLayerOldSyn.textSegment_syn x.seg) recvRing hruns hroom hlo nxtEdge edge hwnd hnxt hrwnd
      (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) hrs1 (hkeptf hrfin) hsa
      (TcpLayerTopDataGeneralGoAckObs.proto_procInc inc _ m es) rfl reactions
      hc'early.1 hc'early.2.1 hc'early.2.2 hq
    intro tuple some y newest
    refine ofText tuple some y ?_
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc] at newest ⊢
    rw [TcpLayerTopSackNewest.newestOctet_append_nonrx _ _ _ reactions] at newest ⊢
    exact (TcpLayerOldSyn.newestOctet_text oldRx y).trans newest
  | ka_owed_rxs_due =>
    exact TcpLayerTopDataGeneralGoAckObs.kaOwedRxsDue_of_alive_sync hact hes halive
  | invalid_ack_sync =>
    intro _ rb' k'
    have hproto := TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es
    have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
    change match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb' deviceMtu k') inc.agreed
        (procInc inc (.received x m :: es)).proto with
      | none => c'.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => c'.incarnation.recv_cold.invalid_ack_at.val = t
    rw [hproto, TcpLayerTopInv.invalidAckAt_append_nonReceived _ _ _ (proj es)
      (fun e he y h => by obtain ⟨t, rfl⟩ := hws e he; cases h)]
    refine invalidAckSync_snoc_received_proto (fun _ => hm.invalid_ack_sync hft) hft hclock hxt
      (fun rb' key' => ?_) rb' k'
    rw [TcpLayerPacedLog.eligible_process (Or.inl hph) hact, hreply.1,
      TcpLayerTopHandshakeSynRecvGoTail.empty_eq hxseg hact hacc hverd]
    rfl
  | stream_closed =>
    -- before the arrival the log was never established, so it holds no congestion state
    -- (`CongestionRecordsOk`); the reaction logs at most its first congestion record
    have hnest : established inc.agreed inc.proto = false := by
      cases h : established inc.agreed inc.proto
      · rfl
      · rw [phase_synchronized_of_established h] at hph; cases hph
    have hnoCong := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr.congestion_records hnest
    have hft0 : HasFourTuple c.state := by rw [hst]; trivial
    have htw0 : twLive inc.agreed (proj (entries inc.log)) = false := by
      have h := (hm.state_sync hft0).1
      rw [hst] at h
      show (timeWait inc.agreed inc.proto && _) = false
      rw [h]; rfl
    show StreamClosed deviceMtu _ _ (entries (procInc inc (.received x m :: es)).log)
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact StreamClosed.noCong_rx hnoCong htw0
      (by rw [TcpLayerTopStreamClosed.established_agreed _ inc.agreed]; exact hnest) (fun e he => by
      rcases hes e he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
      · exact Or.inr ⟨trivial, fun _ _ h => by cases h⟩
      · exact Or.inr ⟨trivial, fun _ _ h => by cases h⟩
      · exact Or.inl ⟨t, c, rfl⟩
      · exact Or.inr ⟨trivial, fun _ _ h => by cases h⟩
      · exact Or.inr ⟨trivial, fun _ _ h => by cases h⟩) hone

#print axioms synRecv_go_rowMatchesInc

end Match

section Proc

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M B E Rw Ow : Type}

/-! ## `ProcRowOk` of the processed row -/

/-- **`slot_wf` of the processed SYN-RECEIVED row**, as `ProcRowOk` states it: the
slot rows the run leaves (`synRecv_go_tail_rows`), the old row's slot rows for what
the run keeps (ISS, SND.MAX, the shifts, IRS, the receive edge, the RTT
configuration, the buffer sizes), SND.UNA = ISS + 1 after the ACK, no FIN sent
(`hfin0`), the timer and clock rows (`TcpLayerTopHandshakeSynRecvGoTimers.synRecv_go_timer_clauses`,
given as `t_*`) and the row's match (`hrm`). -/
theorem synRecv_go_slot_wf {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm' : Nat} {l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc' : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the timer and clock rows
    (t_kam : c'.keep_alive_ms = seq.FAR ∨
      (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (t_utm : c'.user_timeout_ms = seq.FAR ∨
      (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (t_iff : c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR))
    (t_rlo : 1000 ≤ c'.rtt.rto.val) (t_rhi : c'.rtt.rto.val ≤ 60000)
    (t_kaf : c'.keep_alive_from.val ≤ c'.now.val) (t_us : c'.retrans.una_since.val ≤ c'.now.val)
    (t_os : c'.outstanding_since.val ≤ c'.now.val) (t_lh : c'.last_heard.val ≤ c'.now.val)
    (t_ps : c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val)
    (hgen : c.generation.val > 0)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc') :
    RowSlotWfWith laws config (RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧ c'.generation.val > 0) c' := by
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨-, r_rring, r_sring, r_rlen, r_slen, r_elen, r_klen, r_board, r_runs, r_ad, r_ch,
    r_irs, r_nmono, r_nedge, r_edge, r_room, r_un, r_nm, r_win, r_mw, r_rcfg, r_rtt, r_tx, r_cong,
    -, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  have w_rc := wf.recv_storage
  have w_sc := wf.send_storage
  have w_ec := wf.early_rows
  have w_kc := wf.sacked_rows
  have w_ad := wf.ack_delay_le
  have w_ch := wf.challenge_le
  have w_four := wf.connected
  have hft : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  obtain ⟨o_ci, -, -, -, o_ml, o_span, -, -, o_ss, o_rs, o_cirs, o_in, -, o_ew, o_es, o_el,
    o_rv, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := w_four hft
  have hncl' : c'.state ≠ .Closed := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnl' : c'.state ≠ .Listen := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hiu := congrArg UScalar.val hui
  have hki := congrArg UScalar.val k.iss
  have hkm := congrArg UScalar.val k.max
  have hgt := k.una_gt
  have hnofin : ∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
      (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
      (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0) := by
    intro at' hs
    rw [k.fin] at hs
    rcases hfin0 with h | h <;> rw [h] at hs <;> cases hs
  refine {
    recv_ring := r_rring, send_ring := r_sring,
    recv_storage := by rw [r_rlen]; exact w_rc, send_storage := by rw [r_slen]; exact w_sc,
    early_rows := by rw [r_elen]; exact w_ec, sacked_rows := by rw [r_klen]; exact w_kc,
    sack_board := r_board, early_runs := r_runs,
    ack_delay_le := by rw [r_ad]; exact w_ad, challenge_le := by rw [r_ch, k.settings]; exact w_ch,
    keep_alive_ms_ok := t_kam, user_timeout_ms_ok := t_utm,
    keep_alive_intvl_ms_ok := by rw [k.settings]; exact wf.keep_alive_intvl_ms_ok,
    keep_alive_probes_ok := by rw [k.settings]; exact wf.keep_alive_probes_ok,
    idle_off_iff := t_iff,
    closed := fun h => absurd h hncl', listener := fun h => absurd h hnl',
    -- The ACK of our SYN acknowledges the table and the receive tail keeps it.
    flight := (TcpLayerTopHandshakeSynRecvGoFlight.synRecv_go_flight_post state wf hlo hwnd hruns
      hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun).2,
    initial_none := TcpLayerOuter.open_general_initial_none wf.initial_none hrun k.iss k.max,
    unconnected_empty := .of_live hncl' hnl',
    deferred_first := TcpLayerOuter.open_general_deferred_first wf.deferred_first hrun (fun _ => hui) (r_un.trans r_nm),
    connected := fun _ => ?_ }
  have hfrk : finRoom c'.send.fin = finRoom c.send.fin := by rw [k.fin]
  have hceil : sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val := by
    have hse := o_span.2
    rw [isnRoom_congr k.isn]
    have hl := synRecv_go_send_len state wf hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin
      hnoKept hbytes hgo hrun (by
        have := k.una_le; have := congrArg UScalar.val k.max
        unfold textStart; omega)
    have hule := k.una_le
    unfold sendEnd textStart at hse ⊢
    rw [k.fin, k.iss]
    rcases hfin0 with h | h <;> rw [h] at hse ⊢ <;> dsimp only at hse ⊢ <;> omega
  refine ⟨by rw [k.iss]; exact o_ci, by omega, r_un, r_nm, by rw [k.max]; exact o_ml,
    ⟨by have := o_span.1; omega, hceil⟩,
    r_win, r_mw, by rw [k.agreed]; exact o_ss, by rw [k.agreed]; exact o_rs,
    by rw [r_irs]; exact o_cirs, by rw [r_irs]; omega, r_nedge,
    by rw [r_edge]; omega, by rw [r_edge, k.agreed]; dsimp only; omega, by rw [r_edge]; exact o_el,
    by rw [r_rcfg]; exact o_rv, r_rtt, t_rlo, t_rhi, t_kaf, t_us, t_os, t_lh, r_tx, r_cong,
    hnofin, r_room, t_ps, hrm, by rw [k.generation]; exact hgen⟩

#print axioms synRecv_go_slot_wf

open TcpLayerTopDataGeneralProcRow (ProcRowOk)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- **`ProcRowOk` of the processed SYN-RECEIVED row** against the call log
`l ++ procEv .. :: rest` and the record's new last log: the row's match
(`synRecv_go_rowMatchesInc`, on the old log's endpoint trace `htr` and the
old row's `RowReads`, `old_reads`), the row clauses
(`TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_row_clauses`), the timer clauses
(`TcpLayerTopHandshakeSynRecvGoTimers.synRecv_go_timer_clauses`, with the RTT
configuration from `old_cfg`, `NotBeforeInv.rtt_min_floor`), `time_wait_exact`
(the row is ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2), and the delayed-ACK
deadlines (`synRecv_go_ack_armed` on the old row's `DueInv.ack_deadline_armed`,
`old_armed`, carried over the reaction by `ack_armed_react`). The slot rows come from `synRecv_go_slot_wf` and
`synRecv_go_tail_rows` (the cold mask, unsent octets raise `owes`, which with
nothing outstanding gives `zwp_armed` and `unsent_progress`); no endpoint
obligation is pending (`hnpo`, the step's endpoint trace:
`TcpLayerTopHandshakeSynRecvGoStep.go_no_pending_synRecv`), so no report need be pulled; the
replies owed after the arrival are owed before it (`synRecv_go_owed_ne`), so the
old row's `DueInv.owed_conn_replies` (`old_owed`) carries over. The old row `c`
(the slot's row with its clock step) meets the clauses given as `old_*`, against
the host clock `clk`, at most the new one. -/
theorem synRecv_go_procRowOk
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {l rest : List (CallsEv Msg)}
    {at_ : Usize}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {s' : Tcp M B E Rw Ow} {clk : U64}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hkarn0 : c.karn.active = true → c.karn.seq.val ≤ c.send.max.val)
    (hgen : c.generation.val > 0)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    -- the old row's clauses
    (old_smb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (old_reads : TcpLayerTopRowReads.SynRecvGoReads c inc)
    (old : RowClauses laws config key c)
    (old_cfg : 1000 ≤ c.rtt_config.minimum.val ∧
      c.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 })
    (old_hold_floor : c.ecn.timer_hold = true →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + 1000) seq.FAR.val ≤ c.ecn.hold_end.val)
    (old_persist_floor : c.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c.timers.persist.val)
    (old_persist_wake : PersistWake clk c)
    (old_tw_only : c.timers.time_wait = seq.FAR ∧ c.incarnation.tw_at_far = false)
    (old_idle : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val ∧
      (c.keep_alive_ms = seq.FAR → c.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.idle = conn.Idle.Off →
        c.keep_alive_at = seq.FAR ∧ c.user_timeout_at = seq.FAR ∧
        c.keep_alive_owed = conn.KeepAlive.No))
    (old_wake : c.timers.wake.val =
      min c.timers.retransmit.val
        (min c.timers.ack.val (min c.timers.time_wait.val
          (min c.timers.persist.val c.timers.idle.val))))
    (old_kam : c.keep_alive_ms = seq.FAR ∨
      (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (old_utm : c.user_timeout_ms = seq.FAR ∨
      (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (old_iff : c.idle = conn.Idle.Off ↔ (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (old_kaf : c.keep_alive_from.val ≤ c.now.val)
    (old_os : c.outstanding_since.val ≤ c.now.val)
    (old_lh : c.last_heard.val ≤ c.now.val)
    (old_ps : c.retrans.probe_since = seq.FAR ∨ c.retrans.probe_since.val ≤ c.now.val)
    (old_owed : TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] →
      RowReadyOrDeferred c ∨ SynAckHeld c inc clk)
    (old_armed : TcpLayerTopCloseArriveClosingGoMatch.AckArmed c inc.agreed inc.proto l
      (slotRecordId at_ c) clk.val)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log and the call log after it
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg)
    (hdata : ∀ i, i < sg.text.val →
      seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (htsv : rxTsOn c = true → x.d.tsVal = rxTsVal c x.seg) (hinv : x.d.invalidate = rxInv c x.seg)
    (hinw : x.d.inWindow = rxInWin c x.seg) (hxt : x.t = c.now.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hone : ∀ i t c, es[i]? = some (.congestion t c) →
      ∀ e ∈ es.take i, ∀ t' c', e ≠ .congestion t' c')
    (hwire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    (hclk : clk.val ≤ s'.clock.val)
    -- no endpoint obligation pending after the arrival and its reactions
    (hnpo : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    -- the arrival and its reactions open nothing for the record
    (hawaits : awaitsAt (slotRecordId at_ c)
      (toHostLog (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)) =
        awaitsAt (slotRecordId at_ c) (toHostLog l))
    -- the fields still named
    (fields : SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (slotRecordId at_ c') c'
      (procInc inc (.received x m :: es)))
    (hecn_hold_clock : EcnHoldClock c' s'.clock)
    (hclock : c.now.val < seq.FAR.val)
    (hxp : x.d.throttled = rxReplyPaced c seg .process := by rfl) :
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) at_ c'
      (procInc inc (.received x m :: es)) := by
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  have hid : slotRecordId at_ c' = slotRecordId at_ c := by
    unfold slotRecordId
    rw [k.generation]
  have hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (slotRecordId at_ c') c'
      (procInc inc (.received x m :: es)) := by
    rw [hid] at fields ⊢
    exact synRecv_go_rowMatchesInc htr state wf hm hkarn0 env hph hui hfin0 hshift old_smb old_reads
      hlo hwnd hruns hroom
      hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hdata hact hacc hnxt
      hrwnd hq htsv hinv hinw hxt hes hone hwire hnpo hawaits fields hclock hxp
  obtain ⟨t_rto, t_persist, t_wake_p, t_tw, t_utv, t_idle_pos, t_idle_exact, t_wake, t_from_tw,
    t_kam, t_utm, t_iff, t_rlo, t_rhi, t_kaf, t_us, t_os, t_lh, t_ps⟩ :=
    TcpLayerTopHandshakeSynRecvGoTimers.synRecv_go_timer_clauses (clk' := s'.clock) state wf
      old_hold_floor old_persist_floor old_persist_wake old_tw_only old_idle old_wake old_kam old_utm old_iff
      old_kaf old_os old_lh old_ps hlo hwnd hruns hroom hnot hseg hrst past hack
      (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo hrun old_cfg.2 hclk
  have hntw : c'.state ≠ .TimeWait := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨heq, hu1, -⟩ := synRecv_go_una_max k hui (old_reads.synrecv_max state)
  have hki := congrArg UScalar.val k.iss
  -- nothing outstanding after the ACK: SND.MAX = ISS + 1 is the text start
  have hsmb' : c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) := by
    have hm0 : (match c'.send.fin with
        | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) = 0 := by
      rw [k.fin]; rcases hfin0 with h | h <;> rw [h]
    have hmu := congrArg UScalar.val heq
    rw [hm0]; unfold textStart; omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfinOwes, outsideOwes, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨r_cms, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r_un, r_nm, -, -, -, -, -, -, r_owes,
    r_ready, -, -, -, -, -, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  -- the delayed-ACK deadlines: the arrival's, carried over the reaction
  have harm := (synRecv_go_ack_armed (l0 := l) (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
    (clock' := s'.clock.val) (m := m) state wf hm env hph hui hfin0 hshift hlo hwnd hruns hroom hnot hseg hrst
    past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hdata hact hacc hnxt hrwnd hq hxt
    old_armed).1
  have hp0 : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoProcAlive.proto_procInc inc x m []]; exact List.append_nil _
  have hreact := TcpLayerTopDataGeneralGoAdvRow.ack_armed_react (row := c')
    (clock := s'.clock.val) (l0 := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (nm := slotRecordId at_ c)
    (inc := inc) (x := x) (m := m) hes (fun _ h => h) (by rw [hp0]; exact harm)
  have hnxt_eq : c'.send.next.val = c'.send.una.val := by
    have := congrArg UScalar.val heq; omega
  have hbuffered : 0 < c'.send_buffer.len.val → c'.owes = true := fun h => r_owes (by omega)
  obtain ⟨-, -, -, -, r_rows, r_cfg, r_syn_due, r_reset_owes⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_row_clauses (key := key) state wf hui old old_cfg
      hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo
      hrun r_cms (fun _ => hsmb')
  exact
    { toRowClauses := r_rows
      slot_wf := synRecv_go_slot_wf state wf hui hfin0 (old_reads.synrecv_max state) hlo hwnd hruns hroom hnot hseg hrst
        past hack hverd hrfin hnoKept hbytes hgo hrun t_kam t_utm t_iff t_rlo t_rhi t_kaf t_us t_os
        t_lh t_ps hgen hrm
      rto_floor := t_rto
      persist_floor := t_persist
      persist_at_una := t_wake_p
      time_wait_exact := fun h => absurd h hntw
      time_wait_only := t_tw
      user_timeout_valid := t_utv
      idle_positive_and_eligible := t_idle_pos
      idle_deadlines_exact := t_idle_exact
      rtt_min_floor := r_cfg
      timers_wake_eq := t_wake
      owed_conn_replies := fun hne => by
        have hverd0 := hverd
        have settled : (x.d.verdict = .accept ∨ x.replyWithheld = true) ∨
            (rxVerd c seg = .outsideWindow ∧ x.replyWithheld = false) := by
          rcases hverd0 with h0 | ⟨h0, -, -⟩
          · exact Or.inl (Or.inl (hacc.trans h0))
          · cases withheld : x.replyWithheld
            · exact Or.inr ⟨h0, rfl⟩
            · exact Or.inl (Or.inr rfl)
        rcases settled with h0 | ⟨h0, answered⟩
        · rcases old_owed (synRecv_go_owed_ne hph hact h0 hes hne) with ready | held
          · exact Or.inl (r_ready ready)
          · -- a held SYN,ACK has gone, so the acknowledgment of our SYN ends its debt: nothing
            -- is owed after the arrival
            exfalso
            have hft0 : HasFourTuple c.state := by
              rw [show c.state = .SynReceived from state]; trivial
            have sent : (ourSyns inc.proto).any (·.isSynAck) = true := by
              cases any : (ourSyns inc.proto).any (·.isSynAck) with
              | true => rfl
              | false =>
                have read := (old_reads.first_syn_ack hft0).1 (Or.inl state) hui held.2.2.2.2.1
                simp [any, held.2.2.2.2.2.1] at read
            have hsnd' := synRecv_go_snd_sync
              (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
              (nm' := slotRecordId at_ c) (m := m) (es := es) state wf hm hui hshift hlo hwnd
              hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hact hes
            have hest := synRecv_go_established k hph hui hes hsnd'
            exact hne (synRecv_go_owed_nil_of_sent hph hact h0 hes hest sent held.1)
        · have hrej : rxPawsRej c seg = false := by
            cases h1 : rxPawsRej c seg
            · rfl
            · simp [rxVerd, h1] at h0
          have hout : rxInWin c seg = false := by
            cases h1 : rxInWin c seg
            · rfl
            · simp [rxVerd, hrej, h1] at h0
          exact Or.inl (Or.inl (outsideOwes hout
            ((TcpLayerTopHandshakeSynRecvGoTail.withheld_eq hxseg hact hacc hxp hverd).symm.trans answered)).2)
      active_open_syn_due := fun state next => Or.inl (r_syn_due state next)
      ack_deadline_armed := by rw [hid]; exact hreact
      unacked_rto_armed := fun t0 h => by
        rw [TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hrm hft' (by omega) heq] at h
        cases h
      unacked_retransmit_armed := fun hlt => absurd hlt (by have := congrArg UScalar.val heq; omega)
      zwp_armed := fun _ _ buffered =>
        ⟨fun _ => Or.inl (Or.inl (hbuffered buffered)), fun hlt => by omega⟩
      window_waits := sorry
      fin_queued_progress := fun hq => Or.inl (Or.inl (hfinOwes (by rw [hq]; intro h; cases h)))
      fin_queued_ready := fun hq _ _ _ => .inl (Or.inl (hfinOwes (by rw [hq]; intro h; cases h)))
      text_kept := fun _ _ _ buffered _ _ _ => .inl (Or.inl (hbuffered buffered))
      resend_owed := .of_waits (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> nofun) (by omega) hsmb'
        (fun start => by have := congrArg UScalar.val start; omega) (fun _ buffered => .inl (hbuffered buffered))
        fun _ sent => .inl (hfinOwes (by rw [sent]; nofun))
      unsent_progress := fun _ _ buffered _ => Or.inl (Or.inl (hbuffered buffered))
      pending_reset_tracked := r_reset_owes
      pending_report_pullable := fun h => absurd
        (synRecv_go_no_pending_obl (deviceMtu := deviceMtu) (lwB := bufLaw laws) (lwE := runsLaw laws)
          (l := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest) (nm := slotRecordId at_ c')
          (row := c') hnpo) h
      from_tw_clear := t_from_tw
      ecn_hold_clock := hecn_hold_clock
      fresh_isn := by rcases k.live_state with h0 | h0 | h0 | h0 | h0 <;> exact FreshIsnClock.of_state_eq h0 ⟨nofun, nofun⟩ }

#print axioms synRecv_go_procRowOk

end Proc
end TcpLayerTopHandshakeSynRecvGoMatch
