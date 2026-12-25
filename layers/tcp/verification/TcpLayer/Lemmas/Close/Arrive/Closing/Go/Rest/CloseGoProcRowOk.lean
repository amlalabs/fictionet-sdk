import TcpLayer.Lemmas.Frame.Outer.OpenGeneralDeferredFirst
import TcpLayer.Lemmas.Row.Edge.GoEdge
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoProcRowOk.FinAndSent
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralInitialNone
import TcpLayer.Lemmas.Data.General.Go.Paced

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc CwndOnly)
open TcpLayerTopFrame (Fld Part Obs RowBounds)
open TcpLayerTopCloseArriveClosingGoMatch (CloseGoKeep AckArmed)

set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoRest

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}



section Assemble

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`RowMatchesInc` of the processed CLOSING or LAST-ACK row** against the
record's new last log, for any segment the ACK check takes (acceptable, or outside the
window with the zero-window allowance; `hacc`: the log's verdict is the row's), with or without
a FIN. The fields come from
`TcpLayerTopCloseArriveClosingGoMatch` (`close_go_log_fields`,
`close_go_recv_fields`, `close_go_state_fields`, `close_go_send_fields`,
`close_go_ack_allowance`, `snd_sync` by `close_go_snd_sync` when ISS <
SND.UNA or SND.UNA = ISS stays, and `close_go_snd_sync_syn` when the ACK of our SYN
advances SND.UNA), this module (`crossing_offers` and
`sent_before` by `close_go_sent_before` from the endpoint trace `htr`) and the
named inputs: the Snd.Wind.Shift in force (`hshift`), the old row's facts
`close_go_state_fields` and
`close_go_send_fields` take (`hiss_max`, `hsmb`, `hfinpos`, `hfin_flight`:
`close_fin_flight`), no keep-alive owed in TIME-WAIT (`hkao`), and the fields
of `CloseGoOpenFields`. -/
theorem close_go_rowMatchesInc (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {l r : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hsyn_una : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hkao : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hawaits : awaitsAt nm (toHostLog (l ++ r)) = awaitsAt nm (toHostLog l))
    (named : CloseGoOpenFields deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (cubic : Fld.cubic_sync.holds deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received x m :: es) 0 (Entry.received x m))
    (hscEs : ∀ j e, es[j]? = some e → TcpLayerTopStreamClosed.QuietEntry e ∨
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log) (Entry.received x m :: es)
        (j + 1) e)
    (hxt : x.t = c.now.val := by rfl)
    (hxp : x.d.throttled = rxReplyPaced c x.seg .process := by rfl) :
    RowMatchesInc deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hno_syn : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have lf := close_go_log_fields (r := r) (m := m) lwB lwE env hm hst hrfin hsyn_una hseg hrst hsyn hack
    hverd hxa hact hacc hgo hrun hes
    (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized htr.2.2.2.2.1 hm.not_ended env.phase)
  obtain ⟨rf1, rf2, rf3, rf4, rf5⟩ := close_go_recv_fields (l' := l ++ r) (nm' := nm) (m := m)
    lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun hes hnxt hq hle
  have hsnd : Fld.snd_sync.holds deviceMtu lwB lwE (l ++ r) nm c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync lwB lwE env hm hst hrfin
        (Or.inl hsa) hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes
    · have hui : c.send.una = c.send.iss :=
        UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      by_cases hadv : c.send.una.val < c'.send.una.val
      · exact go_snd_sync_syn lwB lwE env hm hft hui hiss_max hshift hseg hsyn hack hxa hact hgo
          (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg
            hrst hsyn hack hverd hgo hrun).1
          hes hadv
      · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync lwB lwE env hm hst hrfin
          (Or.inr (UScalar.eq_of_val_eq (by have := k.una_ge; omega)))
          hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes
  obtain ⟨sf1, sf2, sf3⟩ := close_go_state_fields (l' := l ++ r) (nm' := nm) (m := m) lwB lwE
    env hm hst hrfin hseg hrst hsyn hack hverd hxa hgo hrun hes hq hsnd hiss_max
    hfin_flight hkao
  obtain ⟨wf1, wf2⟩ := close_go_send_fields (l' := l ++ r) (nm' := nm) (x := x) (m := m) lwB lwE
    env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun hes hiss_max hsmb hfinpos
  have aa := close_go_ack_allowance (l' := l ++ r) (nm' := nm) (m := m) lwB lwE env hm hst hrfin
    hseg hrst hsyn hack hverd hxa hact hacc hxp hgo hrun hes
  have co := close_go_crossing_offers (l' := l ++ r) (nm' := nm) (m := m) lwB lwE k hm hst
    hno_syn hes
  have sb := close_go_sent_before lwB lwE htr env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun
    hes hiss_max hsmb hfinpos hsnd
  have hb : HasFourTuple c.state → TcpLayerTopFrame.RowBounds c :=
    fun _ => ⟨env.iss_le_una, env.una_le_max, env.flight_le⟩
  have hws := cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  obtain ⟨-, -, -, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  have e_cu : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled ∧
      c'.recv_cold.consumed = c.recv_cold.consumed := by rw [k.recv_cold]; exact ⟨rfl, rfl⟩
  have e_cf : c'.recv_cold.early_fin = c.recv_cold.early_fin := by rw [k.recv_cold]
  have e_cl : c'.recv_cold.early_last = c.recv_cold.early_last := by rw [k.recv_cold]
  have paced := TcpLayerGoPaced.paced_fields lwB lwE (x := x) (ce' := false) env hm.not_ended
    (by rw [hxseg]; exact hseg)
    (by rw [hxseg]; exact hverd.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, rfl, h2, h3⟩)
    (by rw [hxseg]; exact hrst) (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hack) hgo hrun
    (by rcases k.state with h | h | h | h <;> rw [h] <;> nofun)
    (by rcases k.state with h | h | h | h <;> rw [h] <;> nofun)
    hxt hact (by rw [hxseg]; exact hacc) hxp m hes
  have hProbeAt : c'.retrans.probe_at = c.retrans.probe_at := by
    obtain ⟨-, -, -, -, -, t_retrans, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
        hack hverd hgo hrun
    rw [t_retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hgo
  have hbind := TcpLayerOuter.open_general_keeps_binding hrun
  have sameEnd : c'.incarnation.ended = c.incarnation.ended :=
    (k.ended hm.release_orphaned.2).trans hm.release_orphaned.2.symm
  have hrow : ∀ p, p ∉ closeGoChanged → p.Same c c' := by
    intro p hp
    cases p
    all_goals first
      | exact (hp (by decide)).elim
      | simp only [TcpLayerTopFrame.Part.Same, hProbeAt, hbind.1, k.ends, k.now, k.opened, k.agreed, k.iss, k.max,
          k.fin, k.recv, k.recv_buffer, k.early, e_cu, e_cf, e_cl, k.nagle, k.settings,
          k.user_timeout_ms, k.keep_alive_ms, k.tos, k.hop_limit, k.repair, k.idle, k.orphaned,
          sameEnd,
          Nat.le_refl, and_self]
  have hlog : ∀ o ∈ closeGoKept, o.Kept deviceMtu nm l inc (l ++ r)
      ((Entry.received x m :: es).map Ev.entry) := by
    intro o ho
    simp only [closeGoKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · intro n hn
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
      exact Or.inl hn
    · intro t
      change bytesSent (procInc inc (Entry.received x m :: es)).proto t = bytesSent inc.proto t
      rw [hproto]; exact o_bytes t
    · dsimp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
      rw [TcpLayerTopFrame.appendOwn_entries, entries_map_entry]
      apply settingsReads_append_noSettings
      intro e member
      rcases List.mem_cons.mp member with rfl | reaction
      · rfl
      · rcases hes e reaction with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          rfl
  refine TcpLayerTopFrame.rowMatchesInc_frame hm hb closeGoChanged hrow closeGoKept hlog ?_
  frame_rest
  case passive_binding_sync =>
    -- the arrival keeps the row's binding, and neither it nor its reactions open or close
    -- the record
    have hlistens : listens (procInc inc (Entry.received x m :: es)).log = listens inc.log := by
      unfold listens
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries,
        TcpLayerTopDataGeneralGoAdvCong.lastCall_append_noUser]
      intro e member t call same
      subst same
      rcases List.mem_cons.mp member with arrival | reaction
      · cases arrival
      · rcases hes _ reaction with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    show (listens (procInc inc (Entry.received x m :: es)).log = true → ∃ p, c'.listener_port = some p ∧
        awaitsAt nm (toHostLog (l ++ r)) = some ⟨boundToAddr c'.bound, UInt16.ofNat p.val, none⟩) ∧
      (listens (procInc inc (Entry.received x m :: es)).log = false → c'.listener_port = none)
    rw [hawaits, hlistens, hbind.1, hbind.2]
    exact hm.passive_binding_sync
  case early_last_newest =>
    -- the peer's FIN is consumed: the arrival names no newest octet
    refine TcpLayerTopSackNewest.earlyLastNewest_of_none fun y hy _ => ?_
    have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> exact nofun
    obtain ⟨rs1, hrs1, -, hrfd, -⟩ := hm.rcv_sync hft hnss
    rw [env.rcv] at hrs1
    obtain rfl := Option.some.inj hrs1
    have hfinAt := TcpLayerTopCloseArriveTwSpec.receiveState_fin_of_finDone htr.events_ok env.rcv
      (hrfd.trans hrfin)
    have hy' : newestOctet inc.agreed (inc.proto ++ [.received x] ++ proj es) y = true := by
      rw [← hproto]; exact hy
    rw [TcpLayerTopSackNewest.newestOctet_append_nonrx _ _ _
        (fun e he => by obtain ⟨t, rfl⟩ := hws e he; rfl),
      TcpLayerTopSackNewest.newestOctet_snoc_received_finDone _ _ x env.rcv hfinAt env.peer_syn
        (by rw [hnxt, env.rcv_next]; rfl)] at hy'
    cases hy'
  case release_orphaned =>
    -- the arrival and its reactions hold no user call
    have hsame : releasedIn (procInc inc (Entry.received x m :: es)).log = releasedIn inc.log := by
      simp only [TcpLayerLogReleased.releasedIn_eq_lastCall]
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries,
        TcpLayerTopDataGeneralGoAdvCong.lastCall_append_noUser]
      intro e member t call same
      subst same
      rcases List.mem_cons.mp member with arrival | reaction
      · cases arrival
      · rcases hes _ reaction with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    obtain ⟨released, quiet⟩ := hm.release_orphaned
    exact ⟨fun given => k.orphaned.trans (released (hsame.symm.trans given)), k.ended quiet⟩
  case orphan_release =>
    intro _ _ hasFin released
    have notTw : c.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> rw [h] <;> exact conn.State.noConfusion
    rw [TcpLayerTopFrame.appendOwn_entries, entries_map_entry]
    exact (hm.orphan_release hft notTw (k.fin ▸ hasFin) (k.orphaned ▸ released)).append
      (congrArg (·.fin_timeout_ms) k.settings)
  case probe_at_sync =>
    have hft' : HasFourTuple c'.state := by
      rcases k.state with h | h | h | h <;> rw [h] <;> trivial
    have hntw : c.state ≠ .TimeWait := by rcases hst with h | h | h <;> rw [h] <;> exact nofun
    show ProbeAtSync c' inc.agreed (procInc inc (Entry.received x m :: es)).proto
    rw [hproto]
    refine probeAt_after_rx hm.probe_at_sync hft hntw hProbeAt k.una_ge (by rw [k.max]) ?_ ?_ hws ?_ ?_
    · rcases k.state with h | h | h | h <;> rw [h] <;> exact nofun
    · intro hs
      rcases k.state with h | h | h | h <;> rw [h] at hs <;> rcases hs with hs | hs <;> cases hs
    · intro he
      have hs1 := (hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)).2.1
      change (sndState inc.agreed (procInc inc (Entry.received x m :: es)).proto).una = _ at hs1
      rw [hproto, (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es)
        hws).1, ← TcpLayerTopDataUserHelpers.sndState_snoc, he] at hs1
      rw [hs1, env.snd_una]
    · intro hadv
      have hs1 := (hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)).2.1
      change (sndState inc.agreed (procInc inc (Entry.received x m :: es)).proto).una = _ at hs1
      rw [hproto, (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es)
        hws).1, ← TcpLayerTopDataUserHelpers.sndState_snoc] at hs1
      rw [hs1, env.snd_una]
      intro heq
      have hto := congrArg UInt32.toNat heq
      simp only [UInt32.toNat_ofNat'] at hto
      have hsr := env.flight_le
      have hle_max : c'.send.una.val ≤ c.send.max.val := by
        have := k.una_le; rw [k.max] at this; exact this
      omega
  case not_ended => exact lf.not_ended
  case not_awaiting_rst => exact lf.not_awaiting_rst
  case not_pending_abort => exact lf.not_pending_abort
  case no_abort_call => exact lf.no_abort_call
  case no_owed_rst => exact lf.no_owed_rst
  case no_pending_obl => exact named.no_pending_obl
  case pair_eq => exact lf.pair_eq
  case phase_eq => exact lf.phase_eq
  case listening_eq => exact lf.listening_eq
  case listen_sync => exact lf.listen_sync
  case syn_sent_syns => exact lf.syn_sent_syns
  case syn_recv_passive => exact lf.syn_recv_passive
  case syn_recv_reopened => exact lf.syn_recv_reopened
  case syn_recv_reopen_log =>
    exact TcpLayerTopFrame.Fld.off_holds _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl)
  case syn_recv_not_resumed => exact lf.syn_recv_not_resumed
  case syn_recv_listen_carried => exact lf.syn_recv_listen_carried
  case agreed_scaling_sync => exact lf.agreed_scaling_sync
  case agreed_sack_sync => exact lf.agreed_sack_sync
  case repair_sack_sync => exact lf.repair_sack_sync
  case live_sync => exact lf.live_sync
  case state_sync => exact sf1
  case fin_called_iff => exact lf.fin_called_iff
  case fin_in_closing => exact lf.fin_in_closing
  case fin_sent_iff => exact lf.fin_sent_iff
  case snd_sync => exact hsnd
  case edge_sync =>
    exact TcpLayerEdge.go_edge_sync lwB lwE env hm.butKarn hiss_max hshift hseg hack hxseg hact hgo
      (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg
        hrst hsyn hack hverd hgo hrun).1 hes
  case unsent_syn_no_syns => exact lf.unsent_syn_no_syns
  case rcv_sync => exact rf1
  case rx_ack_window_sync => exact lf.rx_ack_window_sync
  case rx_urgent_sync => exact lf.rx_urgent_sync
  case agreed_sync => exact lf.agreed_sync
  case our_syns_ws => exact lf.our_syns_ws
  case ts_sync => exact named.ts_sync
  case settings_sync => exact lf.settings_sync
  case cong_sync => exact named.cong_sync
  case cubic_sync => exact cubic
  case ecn_sync => exact named.ecn_sync
  case owed_sync => exact named.owed_sync
  case receive_mss_ok => exact lf.receive_mss_ok
  case device_mss_sync => exact lf.device_mss_sync
  case v6_device => exact lf.v6_device
  case smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_of_mss hm.smss_le_send_mss (fun _ => hft) k.agreed k.mss
  case path_room => exact lf.path_room
  case syn_unacked_no_text => exact lf.syn_unacked_no_text
  case early_fin_below_edge => exact lf.early_fin_below_edge
  case syn_unacked_fin_sent => exact lf.syn_unacked_fin_sent
  case syn_unacked_syn_acks => exact lf.syn_unacked_syn_acks
  case syn_ack_ts_stamps => exact lf.syn_ack_ts_stamps
  case syn_sent_edge => exact lf.syn_sent_edge
  case syn_ack_ts_offer => exact lf.syn_ack_ts_offer
  case unacked_rx_le =>
    -- after the peer's FIN the receive tail keeps RCV.NXT and the right edge; the reaction
    -- events are no arrivals
    have hnss' : c'.state ≠ .SynSent := by
      rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
    have hwnd := env.wnd_le
    have hnx : c'.recv.next = c.recv.next := by rw [k.recv]
    have hed : c'.recv.edge = c.recv.edge := by rw [k.recv]
    show UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc.agreed
      (procInc inc (Entry.received x m :: es)).proto
    refine unackedRxLe_arrival hm.unacked_rx_le (fun _ => hft) (fun h => absurd h hnss')
      (fun _ => ⟨rfl, Nat.le_of_eq (by rw [hnx]), Nat.le_of_eq (by rw [hed])⟩) x (proj es) hproto
      (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht) (fun h => absurd h hnss') ?_
      (fun _ => by
        rw [hnx, hed]
        have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
        omega)
    intro hft' _
    obtain ⟨rs', h1, h2, -⟩ := rf1 hft' hnss'
    rw [hproto] at h1
    exact ⟨rs', h1, h2⟩
  case syn_ack_peer_sync => exact lf.syn_ack_peer_sync
  case ecn_setup_syn_ack => exact lf.ecn_setup_syn_ack
  case urgent_sync => exact named.urgent_sync
  case alive_sync => exact named.alive_sync
  case ack_allowance_sync => exact aa
  case ack_owed_read => exact paced.ack_owed_read _ _ hm.ack_owed_read
  case ack_timer_unacked =>
    exact close_go_ack_timer_unacked (l' := l ++ r) (nm' := nm) (x := x) (m := m) (es := es) lwB lwE
      env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun
  case syn_probe_unanswered => exact named.syn_probe_unanswered
  case tw_una_max => exact sf2
  case tw_retransmit_clear => exact sf3
  case retrans_sync => exact named.retrans_sync
  case rto_sync => exact named.rto_sync
  case retrans_timer_ge_lastSend => exact named.retrans_timer_ge_lastSend
  case last_send_rto => exact named.last_send_rto
  case karn_sync => exact named.karn_sync
  case sent_before => exact sb
  case written_eq => exact wf1
  case send_buf_bytes => exact wf2
  case recv_buf_bytes => exact rf2
  case recv_early_bytes => exact rf3
  case early_above_next => exact rf4
  case kept_fin_backed => exact rf5
  case rx_urgent_floor => exact lf.rx_urgent_floor
  case crossing_offers => exact co
  case syn_recv_crossing_offer =>
    exact Fld.off_holds .syn_recv_crossing_offer
      (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl)
  case stream_closed =>
    show StreamClosed deviceMtu (network inc.pair) inc.agreed
      (entries (procInc inc (Entry.received x m :: es)).log)
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    have hntw : c.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    exact hm.stream_closed.rx_append (TcpLayerTopStreamClosedRx.twLive_false_of_row hm hft hntw)
      hscRx hscEs
  case ka_owed_rxs_due =>
    exact TcpLayerTopDataGeneralGoAckObs.kaOwedRxsDue_of_alive_sync hact hes named.alive_sync
  case invalid_ack_sync => exact paced.invalid_ack_sync _ _

#print axioms close_go_rowMatchesInc

end Assemble

section ProcRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralProcRow (ProcRowOk)

variable {M Bf Rn Rw Ow : Type}

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`ProcRowOk` of the processed CLOSE-WAIT, CLOSING or LAST-ACK row** (a segment the
receive test accepts or one outside the window with the zero-window allowance, with or
without a FIN, the ACK moving the row to TIME-WAIT or not) against the record's new
last log `procInc inc (.received x m :: es)` and the call log `l ++ r`, whose
events after `l` name only this record (`hr_names`). From
`close_go_row_clauses`, `close_go_timer_clauses` (with
`closing_time_wait_exact` for the 2 MSL timer against the new log),
`close_go_ack_armed_owed` and `ack_armed_react` for the ACK deadlines,
`close_go_slot_rows`, `close_go_window`, `close_go_fin_rows` and
`close_go_rowMatchesInc`, with the old row's facts read off `RowsInv` and the
endpoint trace (`close_fin_flight`,
`TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot`, `snd_shift_of_slot`).
No keep-alive is owed on the row (`heard` clears it with the idle state on;
with it off it is off, `idle_deadlines_exact`); data outstanding has the row
ready to send (`owes`, as in CLOSING and LAST-ACK our FIN is queued or sent).
In CLOSE-WAIT our FIN is not queued (`closeWait_fin_of_match`), so the clauses
that read `owes` take `closeWait_go_ready` (an earlier ready row stays ready,
unsent text and a segment outside the window raise `owes`), `DueInv`'s
`owed_conn_replies` for an acceptable segment (it owes no new reply,
`ended_and_owed_snoc_process_open`), and `hcw_rto` for the retransmission
timer;
with no endpoint obligation pending (`no_pending_obl`) no report need be
pulled. The timer clauses derive the RTO range after the ACK of our SYN.
The old row's reads (`hreads`) give its running delayed-ACK timer an ACK owed
(`close_finAck_of_reads`). Snd.Wind.Shift in force while SND.UNA = ISS is the
row's by the settled crossing options (`close_shift_of_settled`), and
`sent_before` comes from the record's endpoint trace. Named inputs: the fields
of `CloseGoOpenFields`. -/
theorem close_go_procRowOk {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l r : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hxt : x.t = c.now.val)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (holdClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val)
    (_hr_names : ∀ n ∈ names (toHostLog r), n = slotRecordId at_ c)
    -- the retransmission timer of a CLOSE-WAIT row with data outstanding
    -- (`TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed` with `close_go_old_rto`)
    (hcw_rto : c.state = .CloseWait → c'.send.una.val < c'.send.max.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock)
    -- the retransmission timer of the processed row with data outstanding (RFC 6298 5.1;
    -- `TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed`)
    (hretx : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        c'.state = .Listen)
    -- named inputs
    (hreads : TcpLayerTopRowReads.RowReads deviceMtu c inc)
    (hawaits : awaitsAt (slotRecordId at_ c) (toHostLog (l ++ r)) =
      awaitsAt (slotRecordId at_ c) (toHostLog l))
    (named : CloseGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)))
    (hecn_hold_clock : EcnHoldClock c' s'.clock)
    (cubic : Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)))
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received x m :: es) 0 (Entry.received x m))
    (hscEs : ∀ j e, es[j]? = some e → TcpLayerTopStreamClosed.QuietEntry e ∨
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log) (Entry.received x m :: es)
        (j + 1) e)
    (hxp : x.d.throttled = rxReplyPaced c x.seg .process := by rfl) :
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ r) at_ c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any (bufLaw laws) (runsLaw laws) env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin) hseg hrst hsyn hack hverd
    hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hncl : c.state ≠ .Closed := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h <;> simp [h]
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hrid : slotRecordId at_ c' = slotRecordId at_ c := by
    unfold slotRecordId; rw [k.generation]
  -- the old row's facts
  have w_rr := (hRows.slot_wf at_ c hslot).recv_ring
  have w_rc := (hRows.slot_wf at_ c hslot).recv_storage
  have w_ec := (hRows.slot_wf at_ c hslot).early_rows
  have w_er := (hRows.slot_wf at_ c hslot).early_runs
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨o_ci, o_iu, -, -, o_ml, o_fl, -, -, o_ss, o_rs, o_cirs, o_in, hle, o_ew, o_es, o_el,
    -, -, -, -, -, -, -, -, -, -, hfinpos, o_er2, -, -, -, -, o_gen⟩ := w_four hft
  have hsmb := hRows.send_max_le_buf at_ c hslot hft
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast
    hmatch0
  have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hst6 hlast hmatch0 hsa
        env.una_le_max
    · exact close_shift hR hlast hmatch0 hst hreads.shift_off
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  obtain ⟨t_rto, t_persist, t_pw, t_tw, t_two, t_ut, t_idle, t_ide, t_wake, t_ftw, t_kam, t_utm,
    t_iff, t_rlo, t_rhi, t_kaf, t_us, t_os, t_lh, t_ps⟩ :=
    TcpLayerTopCloseArriveClosingGoTimers.close_go_timer_clauses hRows hNB hslot hcs_nm hmatch0 env
      hst hrfin hseg hrst hsyn hack hverd hgo hrun holdClock hclk
  -- no keep-alive owed: `heard` clears it with the idle state on, and it is off with it off
  have hkao0 : c'.keep_alive_owed = .No := by
    obtain ⟨-, -, -, a_now, -, -, a_os, -, a_send, -, a_idle, a_kam, a_utm, -, a_on, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst
        hrfin hseg hrst hsyn hack hverd hgo hrun
    cases hid : c2.idle with
    | Off => exact (t_ide.2.2.1 (by rw [a_idle, hid])).2.2
    | On =>
      refine (a_on hid (by rw [← a_kam]; exact t_kam) (by rw [← a_utm]; exact t_utm) ?_ ?_ ?_).1
      · intro hb
        rw [← a_kam, ← a_utm] at hb
        have h0 := t_iff.mpr hb
        rw [a_idle, hid] at h0
        cases h0
      · rw [← a_send]
        have := k.una_ge
        have hi := congrArg UScalar.val k.iss
        have := env.iss_le_una
        omega
      · rw [← a_os, ← a_now]; exact t_os
  have hkao : c'.state = .TimeWait → c'.keep_alive_owed = .No := fun _ => hkao0
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases hst with h | h | h
    · intro at' hs
      exact absurd hs
        (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 h hrfin at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inl h)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inl h))
  obtain ⟨⟨f_smb, f_fp⟩, f_end, f_isn⟩ := close_go_fin_rows (bufLaw laws) (runsLaw laws) env hst hrfin
    (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin) hseg hrst
    hsyn hack hverd hgo hrun hsmb hfinpos hfin_flight
  obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? hlast)
  have hM := close_go_rowMatchesInc (r := r) (m := m) (hawaits := hawaits) (bufLaw laws) (runsLaw laws) htr env hmatch0 hst
    hrfin ((hRows.syn_una_iss_sync at_ c hslot hft).2) hseg hrst hsyn hack hverd hxa hact hacc hgo hrun hes hnxt hq
    hle hiss_max hsmb hfinpos hfin_flight hkao hshift named cubic hscRx hscEs hxt hxp
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hncl' : c'.state ≠ .Closed := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnl' : c'.state ≠ .Listen := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have rc :=
    TcpLayerTopCloseArriveClosingGoRow.close_go_row_clauses
      (inc' := procInc inc (Entry.received x m :: es)) (s' := s') hRows hNB hslot hmatch0 env hst
      hrfin hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨g_sr, g_sc, g_kc, g_ad, g_ch, g_un, g_nm, g_mw, g_rv, g_rb, g_tx, g_cw, g_sb⟩ :=
    close_go_slot_rows hRows hslot env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  -- the ACK deadlines
  have hactive : ActiveRowInc deviceMtu mem laws s cs l at_ c inc := ⟨hslot, hncl, hlast, hmatch0⟩
  have hold : AckArmed c inc.agreed inc.proto l (slotRecordId at_ c) s.clock.val :=
    fun idx rx h1 h2 h3 => hDue.ack_deadline_armed at_ c inc idx rx hactive h1 h2 h3
  have harm := close_go_ack_armed_owed (x := x) (l' := l) (clock' := s'.clock.val)
    (bufLaw laws) (runsLaw laws) env hmatch0 hst hrfin hseg hrst hsyn hack hverd hgo hrun
    (fun _ h => h) hclk hold (close_finAck_of_reads hreads hst hrfin)
  have hp0 : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  have hreact := TcpLayerTopDataGeneralGoAdvRow.ack_armed_react (row := c')
    (clock := s'.clock.val) (l0 := l) (l' := l ++ r) (nm := slotRecordId at_ c) (inc := inc)
    (x := x) (m := m) hes (fun e he => List.mem_append_left _ he) (by rw [hp0]; exact harm)
  -- TIME-WAIT
  have hws := cwndOnly_proj hes
  -- CLOSE-WAIT: `owes` is not forced (our FIN is not queued)
  have hcw_ready : c.state = .CloseWait →
      (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
      (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
      (rxInWin c arv.segment = false → TcpLayerGoReply.goReplyPaced c arv.segment = false →
        c'.owes = true) := fun hcw => by
    obtain ⟨-, -, hr, hu, hout, -⟩ :=
      TcpLayerTopCloseArriveClosingGoRow.closeWait_go_ready (bufLaw laws) (runsLaw laws) env hcw
        hrfin hseg hrst hsyn hack hverd hgo hrun
    exact ⟨hr, hu, hout⟩
  have h_rto : c'.send.una.val < c'.send.max.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock := by
    intro hlt
    by_cases hcw : c.state = .CloseWait
    · exact hcw_rto hcw hlt
    · exact Or.inl (Or.inl (rc.owes_of_ne_closeWait hcw))
  have h_ocr : TcpProtoSpec.owedReplies (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto ≠ [] → RowReadyOrDeferred c' := by
    by_cases hcw : c.state = .CloseWait
    · intro hne
      obtain ⟨hr, -, hout⟩ := hcw_ready hcw
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch0.phase_eq]; unfold rowPhase; rw [hcw]
      have ready : owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred c' := fun before => by
        rcases hDue.owed_conn_replies at_ c inc hactive before with ready | held
        · exact hr ready
        · exact absurd held.state_eq (by rw [hcw]; nofun)
      rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl, proto_procInc,
        TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws] at hne
      obtain ⟨r0, member⟩ := List.exists_mem_of_ne_nil _ hne
      rcases TcpLayerOwedReplies.owed_processed (c := c) (ce := false) hph hmatch0.not_ended hact
        (by rw [hxseg]; exact hacc) hxp
        (by rw [hxseg]; exact hverd.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, rfl, h2, h3⟩) r0 member with
        old | ⟨outside, unpaced, -⟩
      · exact ready (List.ne_nil_of_mem old)
      · rw [hxseg] at outside unpaced
        exact Or.inl (hout outside unpaced)
    · exact rc.owed_conn_replies hcw
  refine
    { cold_mask_sound := rc.cold_mask_sound
      live_no_reset := rc.live_no_reset
      live_no_close_report := rc.live_no_close_report
      est_fin_none := rc.est_fin_none
      est_recv_fin := fun h => by rcases k.state with h0 | h0 | h0 | h0 <;> rw [h0] at h <;> cases h
      closed_fin_none := rc.closed_fin_none
      iss_lt := rc.iss_lt
      rx_shift_eq := rc.rx_shift_eq
      retrans_limits_wf := rc.retrans_limits_wf
      next_rtt_default := rc.next_rtt_default
      syn_una_iss_sync := fun four => ?_
      ts_offset_sync := rc.ts_offset_sync
      receive_shift_sync := rc.receive_shift_sync
      pre_sync_clean := rc.pre_sync_clean
      send_max_le_buf := fun _ => f_smb
      slot_wf := ⟨by rw [k.recv_buffer]; exact w_rr, g_sr,
        by rw [k.recv_buffer]; exact w_rc, g_sc, by rw [k.early]; exact w_ec,
        g_kc, g_sb, by rw [k.early, k.recv, k.recv_buffer]; exact w_er,
        g_ad, g_ch, t_kam, t_utm,
        by rw [k.settings]; exact (hRows.slot_wf at_ c hslot).keep_alive_intvl_ms_ok,
        by rw [k.settings]; exact (hRows.slot_wf at_ c hslot).keep_alive_probes_ok,
        t_iff,
        fun h => absurd h hncl',
        fun h => absurd h hnl', fun _ => ⟨by rw [k.iss]; exact o_ci,
          by have := k.una_ge; have hi := congrArg UScalar.val k.iss; omega,
          g_un, g_nm, by rw [k.max]; exact o_ml,
          ⟨by
            have := k.una_ge; have hx := congrArg UScalar.val k.max
            have hfr : finRoom c'.send.fin = finRoom c.send.fin := by rw [k.fin]
            have := o_fl.1
            omega, by
            have := o_fl.2
            rw [isnRoom_congr f_isn]
            omega⟩,
          close_go_window hRows hslot env hst hrfin hseg hrst hsyn hack hverd hgo hrun,
          g_mw, by rw [k.agreed]; exact o_ss,
          by rw [k.agreed]; exact o_rs, by rw [k.recv]; exact o_cirs, by rw [k.recv]; exact o_in,
          by rw [k.recv]; exact hle, by rw [k.recv]; exact o_ew, by rw [k.recv, k.agreed]; exact o_es,
          by rw [k.recv]; exact o_el, g_rv, g_rb, t_rlo, t_rhi, t_kaf,
          t_us, t_os, t_lh, g_tx, g_cw, f_fp,
          by rw [k.recv, k.recv_buffer]; exact o_er2, t_ps, by rw [hrid]; exact hM,
          by rw [k.generation]; exact o_gen⟩,
        (close_go_flight (bufLaw laws) (runsLaw laws) env hst hrfin hseg hrst hsyn hack hverd
          hgo hrun).slot,
        TcpLayerOuter.open_general_initial_none (hRows.slot_wf at_ c hslot).initial_none hrun k.iss k.max,
        fun h => absurd h hnl',
        TcpLayerOuter.open_general_deferred_first (hRows.slot_wf at_ c hslot).deferred_first hrun env.syn_una
          (g_un.trans g_nm)⟩
      rto_floor := t_rto
      persist_floor := t_persist
      persist_at_una := t_pw
      time_wait_exact := fun htw => ?_
      time_wait_only := t_two
      user_timeout_valid := t_ut
      idle_positive_and_eligible := t_idle
      idle_deadlines_exact := ⟨t_ide.1, t_ide.2.1, t_ide.2.2.1, t_ide.2.2.2, KaOwedDue.of_no hkao0⟩
      rtt_min_floor := rc.rtt_min_floor
      timers_wake_eq := t_wake
      owed_conn_replies := fun owed => Or.inl (h_ocr owed)
      active_open_syn_due := fun state next => Or.inl (rc.active_open_syn_due state next)
      ack_deadline_armed := by rw [hrid]; exact hreact
      unacked_rto_armed := fun t0 ht0 => ?_
      unacked_retransmit_armed := hretx
      zwp_armed := fun b peer buffered => by
        by_cases hcw : c.state = .CloseWait
        · obtain ⟨-, hu, -⟩ := hcw_ready hcw
          exact ⟨fun same => Or.inl (Or.inl (hu (by rw [same]; omega))),
            fun hlt => h_rto (Nat.lt_of_lt_of_le hlt g_nm)⟩
        · obtain ⟨persist, retransmit⟩ := rc.zwp_armed hcw b peer buffered
          exact ⟨fun same => (persist same).imp id
              (fun armed => armed.imp id (fun near => Or.inr (Or.inl near))),
            fun hlt => (retransmit hlt).imp id (fun h => h.imp id Or.inl)⟩
      window_waits := sorry
      fin_queued_progress := rc.fin_queued_progress
      fin_queued_ready := fun q u e _ => .inl (rc.fin_queued_ready q u e)
      text_kept := fun _ _ same buffered _ _ _ => by
        by_cases hcw : c.state = .CloseWait
        · obtain ⟨-, hu, -⟩ := hcw_ready hcw
          refine .inl (Or.inl (hu ?_))
          have e : c'.send.una.val = c'.send.max.val := by rw [same]
          have := g_nm
          omega
        · exact .inl (Or.inl (rc.owes_of_ne_closeWait hcw))
      resend_owed := by
        by_cases hcw : c.state = .CloseWait
        · refine .of_waits (fun h => by rcases k.state with h0 | h0 | h0 | h0 <;> rw [h0] at h <;> cases h)
            ((congrArg UScalar.val k.iss).le.trans (env.iss_le_una.trans k.una_ge)) f_smb (fun start => ?_)
            (fun back buffered => .inl ((hcw_ready hcw).2.1 (by rw [back]; omega)))
            fun at' sent => absurd (k.fin.symm.trans sent)
              (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin hcw at')
          have := congrArg UScalar.val (start.trans k.iss)
          have := k.una_ge
          have := env.iss_le_una
          rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 (UScalar.eq_of_val_eq (by omega)) with h | h | h | h <;>
            rw [hcw] at h <;> cases h
        · exact .of_ready (.inl (rc.owes_of_ne_closeWait hcw))
      unsent_progress := fun four nss buffered same => by
        by_cases hcw : c.state = .CloseWait
        · obtain ⟨-, hu, -⟩ := hcw_ready hcw
          refine Or.inl (Or.inl (hu ?_))
          have e : c'.send.una.val = c'.send.max.val := by rw [same]
          have := g_nm
          omega
        · exact rc.unsent_progress hcw four nss buffered same
      pending_reset_tracked := rc.pending_reset_tracked
      pending_report_pullable := fun h => absurd named.no_pending_obl h
      from_tw_clear := t_ftw
      ecn_hold_clock := hecn_hold_clock
      fresh_isn := by rcases k.state with h0 | h0 | h0 | h0 <;> exact FreshIsnClock.of_state_eq h0 ⟨nofun, nofun⟩ }
  · by_cases htw : c'.state = .TimeWait
    · refine ⟨fun h => (by rw [htw] at h; rcases h with h | h <;> cases h), fun hui => ?_⟩
      exfalso
      have hum := (hM.tw_una_max htw)
      have hm1 := congrArg UScalar.val k.max
      have hi1 := congrArg UScalar.val k.iss
      have hu1 := congrArg UScalar.val hui
      have hu2 := congrArg UScalar.val hum
      omega
    · exact rc.syn_una_iss_sync htw four
  · obtain ⟨htw0, hfar0⟩ := t_tw htw
    have hpost : timeWait inc.agreed (inc.proto ++ [.received x] ++ proj es) = true := by
      have h0 := (hM.state_sync hft').1
      rw [proto_procInc, htw] at h0
      exact h0
    rw [← hxt] at htw0 hfar0
    have e := TcpLayerTopCloseArriveClosingGoTimers.closing_time_wait_exact inc.agreed inc.proto
      (proj es) x c' env.time_wait hws hpost htw0 hfar0
    rw [proto_procInc]
    exact e
  · suffices hlt : c'.send.una.val < c'.send.max.val from ⟨hlt, h_rto hlt⟩
    have hiss' : c'.send.iss.val < c'.send.max.val := by rw [k.iss, k.max]; exact hiss_max
    obtain ⟨-, s_una, s_nxt, -⟩ := hM.snd_sync hft' hiss'
    have hne : (sndState (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto).una ≠
        (sndState (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto).nxt := by
      intro he
      simp [TcpProtoSpec.earliestOutstanding, he] at ht0
    rw [s_una, s_nxt] at hne
    have hle' := k.una_le
    by_contra hlt
    apply hne
    have heq : c'.send.una.val = c'.send.max.val := by omega
    rw [heq]

#print axioms close_go_procRowOk

end ProcRow
end TcpLayerTopCloseArriveClosingGoRest
