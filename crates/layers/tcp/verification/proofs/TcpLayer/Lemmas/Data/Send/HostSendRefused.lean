import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Data.User.Helpers.DataUserPreservesSync
import TcpLayer.Lemmas.Data.User.Helpers.LiveDataUserStepInvs
import TcpLayer.Lemmas.Data.User.Kept
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

/-! # SEND on a live row, refused

`send_refused_live_step`: `Conn::send_written_urgent` refuses the SEND on a live row. It is the live-row
branch of `host_send_records`, and the refused write in place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopDataUserHelpers

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataSend

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The SEND on a live (not CLOSED) row of the named generation, refused with `e`: `s2` is the host with
that row as it was. The row's clock is `at_`, between the row's own and the call's: the host call moves it
up, the table's write in place leaves it. The log records the refused SEND, and every invariant holds. -/
theorem send_refused_live_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (urgent : Bool) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    {now1 at_ : U64} (hnow1_val : now1.val = max (callTime now) s.clock.val)
    {s2 : Tcp M Bf Rn Rw Ow}
    (h2_clk' : s2.clock = now1) (h2_owed' : s2.owed = s.owed)
    (h2_start' : s2.owed_start = s.owed_start) (h2_len' : s2.owed_len = s.owed_len)
    (h2_key' : s2.key = s.key) (h2_turn' : s2.turn = s.turn)
    (h2_rep' : s2.reports_owed = s.reports_owed) (h2_adv' : s2.advice_owed = s.advice_owed)
    (h2_dm' : s2.deferred_mask = s.deferred_mask) (h2_da' : s2.deferred_at = s.deferred_at)
    (h2_cnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (h2_other' : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i)
    {row : conn.Conn Bf Rn} (hslot : SlotSome mem s nm.row row)
    (owned : TcpEffect.ownsName row nm.generation) (hcl : ¬ row.state = .Closed)
    {res : core.result.Result Unit user.CallError} {row' : conn.Conn Bf Rn}
    (hsd : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := at_ } (Slice.len data) urgent =
        ok (res, row'))
    (hrow'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row = ok (some row'))
    (hrec_id : slotRecordId nm.row row = tcpNameId nm)
    {init : List (Inc Msg)} {last : Inc Msg}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row last)
    (hgen_pos : row.generation.val > 0)
    (hsplit_c : cs (tcpNameId nm) = init ++ [last])
    (hlast_tr : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own)) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt))
    (hlast_time : ∀ x ∈ entries (last.carried ++ last.own),
      x.time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hnow_mono : row.now.val ≤ at_.val) (hnow_le : at_.val ≤ now1.val)
    (e : user.CallError) (hres : res = .Err e)
    {te : fictionet_interface_streams.tcp.TcpError} (hte_eq : tcp_error_of e = ok te)
    (hs'_gen : s2.generation = s.generation := by first | rfl | assumption)
    (h2_ck' : s2.cookies = s.cookies := by first | rfl | assumption)
    (h2_am' : s2.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (h2_dev' : s2.device_mtu = s.device_mtu := by first | rfl | assumption) :
    ∃ es, es = TcpLayerTopRowsInvPlus.sendSteps mem s nm count urgent data
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.Refused te, []) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s2 (l ++ es)
        (h ++ [.above (.call (.SendWritten nm count urgent, data)), .up (.answer (.Refused te, []))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s2 (l ++ es) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let q : HostQ := (.SendWritten nm count urgent, data)
  have hicmp := hrel.kept.allowed.2.2.2.2.1
  have hpathOk := hrel.kept.allowed.2.2.2.2.2.2
  have hask_send : tcpReading.above (ups h) (.call q) =
      .call (tcpNameId nm) (.send (tcpOcts data.val) urgent false) := rfl
  set row0 : conn.Conn Bf Rn := { row with now := at_ }
  have hwf0 := hrows.slot_wf nm.row row hslot
  obtain ⟨res0, row0', hsd0, -, -, -, -, herr_spec, -⟩ :=
    user_send_written_spec
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row0 (Slice.len data) urgent hwf0.send_ring
  rw [hsd0] at hsd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hsd)
  obtain ⟨oref, href, href_none, href_dne, href_rsu, href_cl⟩ := user_send_refusal_spec row0
  subst hres
  obtain ⟨hrow'_eq, herr_disj⟩ := herr_spec e rfl
  have hnot_dne : e ≠ .ConnectionDoesNotExist := by
    intro heq; subst heq
    rcases herr_disj with h1 | ⟨_, h2, _⟩
    · rw [href] at h1
      have hcl0 := (href_dne.mp (TcpLayerArrive.ok_inj h1)).2
      exact hcl hcl0
    · cases h2
  have hvalid_e : e = .RemoteSocketUnspecified ∨ e = .ConnectionClosing ∨ e = .InsufficientResources := by
    rcases herr_disj with h1 | ⟨_, h2, _⟩
    · rw [href] at h1
      have ho_eq : oref = some e := TcpLayerArrive.ok_inj h1
      cases e with
      | RemoteSocketUnspecified => exact Or.inl rfl
      | ConnectionClosing => exact Or.inr (Or.inl rfl)
      | InsufficientResources => exact Or.inr (Or.inr rfl)
      | ConnectionDoesNotExist => exact absurd rfl hnot_dne
      | ConnectionAlreadyExists | InvalidRemote | PortInUse | ConnectionReset | ConnectionRefused |
        ConnectionTimedOut =>
        exfalso
        by_cases hf : row0.send.fin = .None
        · cases hst : row0.state with
          | Closed => exact hcl hst
          | Listen =>
            have := href_rsu.mpr ⟨hf, hst⟩; rw [ho_eq] at this; cases this
          | SynSent | SynReceived | Established | CloseWait =>
            have := href_none.mpr ⟨hf, by simp [hst]⟩; rw [ho_eq] at this; cases this
          | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
            have := href_cl.mpr (Or.inr (by simp [hst])); rw [ho_eq] at this; cases this
        · have := href_cl.mpr (Or.inl hf); rw [ho_eq] at this; cases this
    · exact Or.inr (Or.inr h2)
  obtain ⟨why, hwhy_m, hwhy_rsu, hwhy_cl, hwhy_ir⟩ := map_send_call_error e te hte_eq hnot_dne hvalid_e
  let ent : Entry Msg := .refused t (.send (tcpOcts data.val) urgent false) why
  have hent_du : IsDataUserEntry ent := Or.inr (Or.inr (Or.inl ⟨t, tcpOcts data.val, urgent, false, why, rfl⟩))
  let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
  let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
  have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
    last.start.isReopened hent_du
  have htr_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own) ++ [ent]) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt) := by
    intro net hnet
    refine endpointTraceUntimed_snoc_dataUser hent_du (hlast_tr net hnet)
      hmatch0.no_pending_obl hlast_time trivial trivial trivial ?_
    dsimp only [ent]
    rcases hvalid_e with rfl | rfl | rfl
    · have hwhy_eq := hwhy_rsu rfl; subst hwhy_eq
      rcases herr_disj with h1 | ⟨_, h2, _⟩
      · rw [href] at h1
        have hlis : row.state = .Listen := (href_rsu.mp (TcpLayerArrive.ok_inj h1)).2
        exact (hmatch0.listen_sync hlis).2.1
      · cases h2
    · have hwhy_eq := hwhy_cl rfl; subst hwhy_eq
      rcases herr_disj with h1 | ⟨_, h2, _⟩
      · rw [href] at h1
        have hcl_cond := href_cl.mp (TcpLayerArrive.ok_inj h1)
        have hnot_lis : row.state ≠ .Listen := by
          intro hlis
          have hps := (hrows.pre_sync_clean nm.row row hslot).2.1 hlis
          rcases hcl_cond with hfin | hst <;> (try exact hfin hps.1)
          have hlis' : row0.incarnation.state = .Listen := hlis
          rcases hst with h | h | h | h | h <;> rw [hlis'] at h <;> cases h
        have hft : HasFourTuple row.state := by
          cases hst : row.state <;> first | exact absurd hst hcl | exact absurd hst hnot_lis | exact trivial
        have hfin_ne : row.send.fin ≠ .None := by
          rcases hcl_cond with hfin | hst
          · exact hfin
          · exact hmatch0.fin_in_closing hst
        exact ⟨(hmatch0.live_sync hft).1, (hmatch0.fin_called_iff hft).mp hfin_ne⟩
      · cases h2
    · have hwhy_eq := hwhy_ir rfl; subst hwhy_eq
      rcases herr_disj with h1 | ⟨h1, _, _⟩
      · rw [href] at h1
        exfalso
        have ho_eq : oref = some .InsufficientResources := TcpLayerArrive.ok_inj h1
        by_cases hf : row0.send.fin = .None
        · cases hst : row0.state with
          | Closed => exact hcl hst
          | Listen => have := href_rsu.mpr ⟨hf, hst⟩; rw [ho_eq] at this; cases this
          | SynSent | SynReceived | Established | CloseWait =>
            have := href_none.mpr ⟨hf, by simp [hst]⟩; rw [ho_eq] at this; cases this
          | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
            have := href_cl.mpr (Or.inr (by simp [hst])); rw [ho_eq] at this; cases this
        · have := href_cl.mpr (Or.inl hf); rw [ho_eq] at this; cases this
      · rw [href] at h1
        obtain ⟨hfin0, hst0⟩ := href_none.mp (TcpLayerArrive.ok_inj h1)
        have hft : HasFourTuple row.state := by
          change HasFourTuple row0.incarnation.state
          rcases hst0 with h | h | h | h <;> simp [HasFourTuple, h]
        have hnot_cl : (entries last.log).any Entry.closeCall ≠ true := by
          intro hc
          exact (hmatch0.fin_called_iff hft).mpr hc hfin0
        have hnot_lis : listening (entries last.log) = false := by
          rw [hmatch0.listening_eq]
          rcases hst0 with h | h | h | h <;> rw [show row.state = _ from h]
        exact ⟨(hmatch0.live_sync hft).1, hnot_cl, hnot_lis⟩
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row0' last' := by
    rw [hrow'_eq]
    have hlog0 : last.log = last.carried ++ last.own := rfl
    have hlog_eq : last'.log = last.log ++ [.entry ent] := by
      unfold Conn.log; simp [last', List.append_assoc]
    have hent_eq : entries last'.log = entries last.log ++ [ent] := by
      rw [hlog_eq, entries_snoc_entry]
    have hproto_eq : last'.proto = last.proto := by
      unfold Conn.proto; rw [hlog_eq]; exact hmeta.1
    have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn (tcpNameId nm) ⟨none, none, .entry ent⟩] := by
      rw [toHostLog_append]; rfl
    obtain ⟨hsync_set, hsync_cong, hsync_ecn, hsync_karn⟩ :=
      dataUser_preserves_sync (bufLaw laws) (runsLaw laws) hent_du hmatch0
        rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hrr := retrans_rto_snoc_dataUser tcpEndpointConfig.rto last.agreed (entries last.log) hent_du
    refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hmatch0
      (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot) []
      (fun p _ => by
        cases p <;> first
          | exact hnow_mono
          | exact ⟨rfl, id⟩
          | repeat' constructor)
      TcpLayerTopDataUserKept.dataUserKept
      (TcpLayerTopDataUserKept.dataUser_log_kept (tcpNameId nm) l last hent_du
        (noPending_snoc_dataUser hent_du hmatch0.no_pending_obl)) ?_
    frame_rest
    case listen_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .listen_sync
      exact fun hst => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .listen_sync) hst
        refine ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans a1,
          by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.1.trans a2,
          by rw [hproto_eq]; exact a3, ?_, ?_, ?_⟩
        · rw [hto_snoc, awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l) _ rfl]
          exact a4
        · intro e0 he0
          rw [hent_eq, List.mem_append, List.mem_singleton] at he0
          rcases he0 with he0 | rfl
          · exact a5 e0 he0
          · trivial
        · intro x hx
          let lev : Tagged Msg := ⟨none, none, .entry ent⟩
          have hsub_eq : subLog (tcpNameId nm) (toHostLog (l ++ [ev])) =
              subLog (tcpNameId nm) (toHostLog l) ++ [lev] := by
            rw [hto_snoc, subLog_append]; simp [subLog, lev]
          have hlen_own : last'.own.length = last.own.length + 1 := by simp [last']
          rw [hsub_eq, hlen_own] at hx
          have hsub_len : (subLog (tcpNameId nm) (toHostLog l) ++ [lev]).length =
              (subLog (tcpNameId nm) (toHostLog l)).length + 1 := by simp
          rw [hsub_len] at hx
          have hdiff_eq : (subLog (tcpNameId nm) (toHostLog l)).length + 1 - (last.own.length + 1) =
              (subLog (tcpNameId nm) (toHostLog l)).length - last.own.length := by omega
          rw [hdiff_eq] at hx
          have hdrop_app : (subLog (tcpNameId nm) (toHostLog l) ++ [lev]).drop
              ((subLog (tcpNameId nm) (toHostLog l)).length - last.own.length) =
              (subLog (tcpNameId nm) (toHostLog l)).drop
                ((subLog (tcpNameId nm) (toHostLog l)).length - last.own.length) ++
              [lev] := by
            rw [List.drop_append_of_le_length (Nat.sub_le _ _)]
          rw [hdrop_app, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact a6 x hx
          · rfl
    case syn_recv_listen_carried =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .syn_recv_listen_carried
      exact fun hsr hop => by
        have hph_snoc : phase last.agreed (proj (entries (last.log ++ [.entry ent]))) ≠ .start := by
          rw [entries_snoc_entry, proj_snoc_dataUser _ hent_du]
          show phase last.agreed last.proto ≠ .start
          rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]; dsimp only; decide
        have hlc : listenCarried last.agreed last'.log = listenCarried last.agreed last.log := by
          rw [hlog_eq]
          exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by dsimp only [ent] at h; cases h)
        rw [show last'.agreed = last.agreed from rfl, hlc, hto_snoc,
          awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry ent⟩ rfl]
        exact hmatch0.syn_recv_listen_carried hsr hop
    case rx_urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .rx_urgent_sync
      exact fun hft hne hnf => by
        rw [hproto_eq, hent_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
        exact hmatch0.rx_urgent_sync hft hne hnf
    case cong_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .cong_sync
      exact hsync_cong
    case ecn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .ecn_sync
      exact hsync_ecn
    case urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .urgent_sync
      exact fun hft => by
        rw [hent_eq, hproto_eq, urgentEndOffset_snoc_refused]; exact hmatch0.urgent_sync hft
    case karn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .karn_sync
      exact hsync_karn
    case written_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .written_eq
      exact fun hft => by
        rw [hent_eq, written_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h),
            sentNew_snoc_dataUser _ _ hent_du]
        exact hmatch0.written_eq hft
    case send_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .send_buf_bytes
      exact fun hft => by
        rw [hent_eq, sendStream_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h)]
        exact (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .send_buf_bytes) hft
    case recv_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .recv_buf_bytes
      exact fun hft hne => by
        rw [hent_eq, hproto_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
        exact hmatch0.recv_buf_bytes hft hne
    case rx_urgent_floor =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .rx_urgent_floor
      exact fun hft hne hnf => by
        rw [hproto_eq, hent_eq, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
        exact hmatch0.rx_urgent_floor hft hne hnf
  obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
    live_dataUser_step_invs (hr_window := by rw [hrow'_eq]) (hr_answered := by rw [hrow'_eq]) (hr_rxt := by rw [hrow'_eq])
      (hr_resend := by rw [hrow'_eq]) (hr_room := .inl (by rw [hrow'_eq]))
      (hr_sent := .inl trivial) (hr_text := .inl (by rw [hrow'_eq])) (hr_max_window := by rw [hrow'_eq]) (hr_ts_bytes := by rw [hrow'_eq]) (hr_ts_bytes_at := by rw [hrow'_eq])
      (hr_taken := by rw [hrow'_eq]) (hr_edge := by rw [hrow'_eq]) (hr_owner := by rw [hrow'_eq]) (hr_isn := by rw [hrow'_eq]) (hr_active := by rw [hrow'_eq]) (hr_chosen := by rw [hrow'_eq])
      (hr_ka_owed := by rw [hrow'_eq]) (hr_ka_from := by rw [hrow'_eq]) (hr_lka := by rw [hrow'_eq])
      (hr_next_rtt := by rw [hrow'_eq])
      (hr_lh := by rw [hrow'_eq])
      (hr_first := by rw [hrow'_eq]) (hr_ack_syn := fun _ => by rw [hrow'_eq])
      hrel.clock_inv hrel.host_queue hicmp hpathOk hreads hrows hnb hdue
      now now1 nm row row0' init last ent hent_du hnow1_val rfl hslot owned.1 hcl hsplit_c hmatch0
      h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
      h2_cnt' h2_other' hrow'_at (by rw [hrow'_eq]) (by rw [hrow'_eq])
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) (.of_same (by rw [hrow'_eq]) (by rw [hrow'_eq]) fun x => by rw [hrow'_eq]; exact x) (by rw [hrow'_eq])
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq]; exact hnow_le)
      (by rw [hrow'_eq])
      (fun x => by rw [hrow'_eq]; exact x) (fun x => by rw [hrow'_eq]; exact x)
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
      (by rw [hrow'_eq]) (by rw [hrow'_eq])
      (by
        rw [hrow'_eq]
        obtain ⟨d1, d2, d3, d4, -⟩ := hnb.idle_deadlines_exact nm.row row hslot
        exact ⟨d1, d2, d3, d4⟩)
      (by rw [hrow'_eq]; exact hnb.rtt_min_floor nm.row row hslot)
      (by rw [hrow'_eq])
      (fun x => Or.inl (by rw [hrow'_eq] at x; exact x))
      (by rw [hrow'_eq]; exact hrows.cold_mask_sound nm.row row hslot)
      (by rw [hrow'_eq]; exact hrows.rx_shift_eq nm.row row hslot)
      (by rw [hrow'_eq])
      (by rw [hrow'_eq]; exact hrows.pre_sync_clean nm.row row hslot)
      (by rw [hrow'_eq]; exact hrows.est_recv_fin nm.row row hslot)
      (by rw [hrow'_eq]; exact hrows.send_max_le_buf nm.row row hslot)
      htr_ok hmatch' (by
        rw [hrow'_eq]
        refine { hwf0 with
            listener := fun hst => ⟨(hwf0.listener hst).1, hgen_pos⟩
            connected := fun hft => ?_ }
        have hfw := hwf0.connected hft
        have clocks := (hrows.connected hslot hft)
        exact { hfw with
            keep_alive_from := Nat.le_trans clocks.keep_alive_from hnow_mono
            una_since := Nat.le_trans clocks.una_since hnow_mono
            retry_since := Nat.le_trans clocks.retry_since hnow_mono
            last_heard := Nat.le_trans clocks.last_heard hnow_mono
            tx_checksum_mtu := ((hrows.connected hslot hft).tx_checksum_mtu :)
            congestion_wf := ((hrows.connected hslot hft).congestion_wf :)
            fin_sent := ((hrows.connected hslot hft).fin_sent :)
            window_storage := ((hrows.connected hslot hft).window_storage :)
            probe_since := ((hrows.connected hslot hft).probe_since).imp id (fun h => Nat.le_trans h hnow_mono)
            matched := hgen_pos })
  obtain ⟨hkept', hat'⟩ := kept_snoc_call_refused hrel.kept t q (tcpNameId nm)
    (.send (tcpOcts data.val) urgent false) te why [] hwhy_m hask_send hallowed
  have hlogE : entries last'.log = entries last.log ++ [ent] := by
    have hlog_eq : last'.log = last.log ++ [.entry ent] := by
      unfold Conn.log; simp [last', List.append_assoc]
    rw [hlog_eq, entries_snoc_entry]
  have hproto' : last'.proto = last.proto := by
    change proj (entries last'.log) = proj (entries last.log)
    rw [hlogE]
    exact TcpLayerTopDataUserHelpers.proj_snoc_dataUser _ hent_du
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s2
        (fun n => if n = tcpNameId nm then init ++ [last'] else cs n) := by
    intro hrec
    refine TcpLayerTopRowsInvPlus.recordsInv_step hrec h2_cnt' h2_other'
      (fun n hn => ite_eq_right (by rw [← hrec_id]; exact hn)) hslot hrow'_at ?_
      (fun _ => .of_open (by rw [hrow'_eq]; exact hcl))
    intro old
    have hid' : slotRecordId nm.row row0' = tcpNameId nm := by
      rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (show row0'.generation = row.generation by rw [hrow'_eq])]; exact hrec_id
    rw [hrec_id, hsplit_c] at old
    have key : ∀ L, L = init ++ [last'] → TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) row0' L := by
      intro L hL
      subst hL
      exact old.of_snoc (row' := row0') (inc' := last')
        (fun rr => TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser (row' := row0') (inc' := last')
          (ackSource := fun _ h => by rwa [hrow'_eq] at h) (rxtEq := by rw [hrow'_eq]) (opened := by rw [hrow'_eq]) (persist := fun _ => by rw [hrow'_eq]) (resendEq := by rw [hrow'_eq]) (creditEq := by rw [hrow'_eq]) (limitedEq := fun h => by rw [hrow'_eq]; exact h) (budgetEq := by rw [hrow'_eq]) (sentEq := by rw [hrow'_eq]) (partialEq := by rw [hrow'_eq]) (cursor := fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])) rr hent_du (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq (by rw [hrow'_eq])) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq])
          (fun oldF => TcpLayerTopRowReads.synSent_of_same oldF (fun h0 => by rw [hrow'_eq]; exact h0) (fun h0 => by rw [hrow'_eq]; exact h0) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
            (fun o => by rw [hproto']; exact o) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
            (fun b => by rw [hproto']; exact b) (by rw [hrow'_eq]) (by rw [hrow'_eq])
            (fun o => by rw [hproto']; exact TcpLayerTopRowReads.ourSynIss_of_send o (by rw [hrow'_eq]))
            (by rw [hrow'_eq]) (by rw [hrow'_eq])
            (fun h => by rw [hrow'_eq]; exact h) (fun h => by rw [hrow'_eq]; exact h)
            (fun h => by rw [hrow'_eq]; exact h)
            (fun _ h => by rw [hrow'_eq]; exact h))
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) rfl hlogE
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun h => by rw [hrow'_eq]; exact h)
          (by rw [hrow'_eq]) (by rw [hrow'_eq]; rfl) (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (fun old => TcpLayerTopRowReads.closingNoText_of_same old (by rw [hrow'_eq])
            (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
        (TcpLayerTopRowsInvPlusSteps.orphanDeadlineStep_dataUser hent_du hlogE rfl
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
        (fun r => r.of_silent_one (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun h => by rw [hrow'_eq] at h; exact h) rfl hlogE
          (TcpLayerTopDataRfc.isDataUserEntry_event?_none hent_du))
        (expiry := fun expiry => TcpLayerTopRowsInvPlusSteps.expiry_of_dataUser expiry hent_du
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) hlogE rfl)
    exact key _ (ite_eq_left hid')
  have named : [ev] = TcpLayerTopRowsInvPlus.sendSteps mem s nm count urgent data t (.Refused te, []) := by
    simp only [TcpLayerTopRowsInvPlus.sendSteps, TcpLayerTopRowsInvPlus.liveRow_live (let ⟨_, _, _, read⟩ := hslot; read) owned hcl,
      TcpLayerTopRowsInvPlus.recordRefused_of hwhy_m]
    rfl
  exact ⟨[ev], named,
    ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩,
      hrel.only_logged.appendCalls (OnlyLogged.entry rfl),
      hrel.opened.appendCalls (NoOpenOrTimer.conn (by intro _ _ _ _ equal; simp [ent] at equal))⟩, hat', hot',
    _, hreads', hrows', hnb', hdue', hrecs⟩

end TcpLayerTopDataSend
