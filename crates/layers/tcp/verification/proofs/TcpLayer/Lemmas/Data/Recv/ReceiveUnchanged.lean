import RfcFormTcpReading
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Recv.LiveReceive
import TcpLayer.Lemmas.Data.Recv.MayReceive
import TcpLayer.Lemmas.Data.Rfc.EndpointTraceUntimedSnocDataUser
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.User.Helpers.DataUserPreservesSync
import TcpLayer.Lemmas.Data.User.Helpers.LiveDataUserStepInvs
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.Kept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

/-! # A RECEIVE that leaves the row: refused, or with no octet to give -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataUserHelpers

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A RECEIVE that leaves a live row as it was, but for its clock: it is refused because the peer closed
(`.connectionClosing`), or it gives no octet. `traced` says that the RFC allows the entry. -/
theorem receive_unchanged
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {data : Slice U8}
    {cs : Nat → List (Inc Msg)} {now1 at_ : U64} {s2 : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {last : Inc Msg}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {out' : List U8}
    (C : LiveReceive mem laws config key cookieKey deviceMtu s l h now nm cs now1 at_ s2 row init last)
    {ent : Entry Msg}
    (said : ent = .refused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        (.receive []) .connectionClosing ∨
      ent = .user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.receive []))
    (named : [.host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)] =
      TcpLayerTopRowsInvPlus.receiveSteps mem s nm (.ReceiveRead nm count, data)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (ans, out'))
    (traced : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own) ++ [ent]) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt))
    (kept : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
        (l ++ [.host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)]) →
      Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
        (l ++ [.host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)])
        (h ++ [.above (.call (.ReceiveRead nm count, data)), .up (.answer (ans, out'))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        [.host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)])
    (hrow'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row =
      ok (some { row with now := at_ })) :
    ReceiveStep mem laws config key cookieKey deviceMtu s cs l h now nm
      (.ReceiveRead nm count, data) (ans, out') s2 := by
  obtain ⟨hrel, hreads, hrows, hnb, hdue, hnow1_val, hslot, owned, hcl, hsplit_c, hmatch0, hgen_pos,
    hlast_tr, hlast_time, hnow_mono, hnow_le, h2_clk', h2_owed', h2_start', h2_len', h2_key', h2_turn', h2_rep',
    h2_adv', h2_dm', h2_da', h2_cnt', h2_other', h2_gen', h2_ck', h2_am', h2_dev'⟩ := C
  set t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  set q : HostQ := ((.ReceiveRead nm count, data) : HostQ)
  set row0 : conn.Conn Bf Rn := { row with now := at_ }
  have hicmp := hrel.kept.allowed.2.2.2.2.1
  have hpathOk := hrel.kept.allowed.2.2.2.2.2.2
  have hwf0 := hrows.slot_wf nm.row row hslot
  have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId tcpNameId; rw [owned.1]
  have hent_du : IsDataUserEntry ent := by
    rcases said with rfl | rfl
    · exact .inr (.inr (.inr ⟨t, [], .connectionClosing, rfl⟩))
    · exact .inr (.inl ⟨t, [], rfl⟩)
  have notOpen : (⟨none, none, .entry ent⟩ : Tagged Msg).ev.isOpen = false := by rcases said with rfl | rfl <;> rfl
  have hent_t : ent.time = t := by rcases said with rfl | rfl <;> rfl
  have received : receivedStream (entries last.log ++ [ent]) = receivedStream (entries last.log) := by
    rcases said with rfl | rfl
    · exact receivedStream_snoc_nonReceive _ fun _ _ is => nomatch is
    · rw [receivedStream_snoc_receive, List.append_nil]
  have noSend : ∀ t' d p u, ent ≠ .user t' (.send d p u) := by
    rcases said with rfl | rfl <;> exact fun _ _ _ _ is => nomatch is
  have urgentOffset : urgentEndOffset (entries last.log ++ [ent]) = urgentEndOffset (entries last.log) := by
    rcases said with rfl | rfl
    · exact urgentEndOffset_snoc_refused ..
    · unfold urgentEndOffset
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
  let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
  have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
    last.start.isReopened hent_du
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row0 last' := by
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
        · rw [hto_snoc, awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l) _ notOpen]
          exact a4
        · intro e0 he0
          rw [hent_eq, List.mem_append, List.mem_singleton] at he0
          rcases he0 with he0 | rfl
          · exact a5 e0 he0
          · rcases said with rfl | rfl <;> trivial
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
          exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ is => by (rcases said with rfl | rfl <;> cases is); rfl)
        rw [show last'.agreed = last.agreed from rfl, hlc, hto_snoc,
          awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry ent⟩ notOpen]
        exact hmatch0.syn_recv_listen_carried hsr hop
    case rx_urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .rx_urgent_sync
      exact fun hft hne hnf => by
        rw [hproto_eq, hent_eq, received]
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
        rw [hent_eq, hproto_eq, urgentOffset]; exact hmatch0.urgent_sync hft
    case karn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .karn_sync
      exact hsync_karn
    case written_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .written_eq
      exact fun hft => by
        rw [hent_eq, written_snoc_nonSend _ (fun t' d p u => noSend t' d p u),
            sentNew_snoc_dataUser _ _ hent_du]
        exact hmatch0.written_eq hft
    case send_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .send_buf_bytes
      exact fun hft => by
        rw [hent_eq, sendStream_snoc_nonSend _ (fun t' d p u => noSend t' d p u)]
        exact (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .send_buf_bytes) hft
    case recv_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .recv_buf_bytes
      exact fun hft hne => by
        rw [hent_eq, hproto_eq, received]
        exact hmatch0.recv_buf_bytes hft hne
    case rx_urgent_floor =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0 last' .rx_urgent_floor
      exact fun hft hne hnf => by
        rw [hproto_eq, hent_eq, received]
        exact hmatch0.rx_urgent_floor hft hne hnf
  obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
    live_dataUser_step_invs (hr_window := rfl) (hr_answered := rfl) (hr_rxt := rfl) (hr_resend := rfl)
      (hr_room := .inl rfl) (hr_sent := .inl (by rcases said with rfl | rfl <;> trivial)) (hr_text := .inl rfl) (hr_max_window := rfl) (hr_ts_bytes := rfl) (hr_ts_bytes_at := rfl)
      (hr_taken := rfl) (hr_edge := rfl) (hr_owner := rfl) (hr_isn := rfl) (hr_active := rfl) (hr_chosen := rfl) (hr_ka_owed := rfl) (hr_ka_from := rfl)
      (hr_lka := rfl) (hr_lh := rfl) hrel.clock_inv hrel.host_queue hicmp hpathOk hreads hrows hnb hdue
      now now1 nm row row0 init last ent hent_du hnow1_val hent_t hslot owned.1 hcl hsplit_c hmatch0
      h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
      h2_cnt' h2_other' hrow'_at rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.of_same rfl rfl id) rfl rfl rfl hnow_mono hnow_le rfl id id rfl rfl rfl rfl rfl rfl
      (by
        obtain ⟨d1, d2, d3, d4, -⟩ := hnb.idle_deadlines_exact nm.row row hslot
        exact ⟨d1, d2, d3, d4⟩)
      (hnb.rtt_min_floor nm.row row hslot)
      (Nat.le_refl _)
      (fun x => Or.inl x)
      (hrows.cold_mask_sound nm.row row hslot)
      (hrows.rx_shift_eq nm.row row hslot)
      rfl
      (hrows.pre_sync_clean nm.row row hslot)
      (hrows.est_recv_fin nm.row row hslot)
      (hrows.send_max_le_buf nm.row row hslot)
      traced hmatch' (by
        refine { hwf0 with
            listener := fun hst => ⟨(hwf0.listener hst).1, hgen_pos⟩
            connected := fun hft' => ?_ }
        have hfw := hwf0.connected hft'
        have w21 := hfw.keep_alive_from
        have w22 := hfw.una_since
        have w23 := hfw.retry_since
        have w24 := hfw.last_heard
        have w29 := hfw.probe_since
        refine { hfw with
            keep_alive_from := Nat.le_trans w21 hnow_mono
            una_since := Nat.le_trans w22 hnow_mono
            retry_since := Nat.le_trans w23 hnow_mono
            last_heard := Nat.le_trans w24 hnow_mono
            probe_since := ?_
            matched := hgen_pos }
        rcases w29 with never | before
        · exact Or.inl never
        · exact Or.inr (Nat.le_trans before hnow_mono))
  obtain ⟨hkept', hat'⟩ := kept hallowed
  have hlogE : entries last'.log = entries last.log ++ [ent] := by
    have hlog_eq : last'.log = last.log ++ [.entry ent] := by
      unfold Conn.log; simp [last', List.append_assoc]
    rw [hlog_eq, entries_snoc_entry]
  have hproto' : last'.proto = last.proto := by
    change proj (entries last'.log) = proj (entries last.log)
    rw [hlogE]
    exact proj_snoc_dataUser _ hent_du
  have fresh : (row.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row last) →
      row0.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row0 last' := by
    intro oldFresh st
    obtain ⟨a, u, g, f, o, tb, ta, pl, ec, ho, ef, bz, so, pf, os, ae, op, ri, hs, nf, ut, rt, lc⟩ := oldFresh st
    exact ⟨a, u, g, f, by rw [hproto']; exact o, tb, Nat.le_trans ta hnow_mono, pl, ec, ho, ef, by rw [hproto']; exact bz,
      so, pf, by rw [hproto']; exact TcpLayerTopRowReads.ourSynIss_of_send os rfl, ae, op, ri, hs, nf, ut, rt, lc⟩
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s2
        (fun n => if n = tcpNameId nm then init ++ [last'] else cs n) := by
    intro hrec
    refine TcpLayerTopRowsInvPlus.recordsInv_step hrec h2_cnt' h2_other'
      (fun n hn => ite_eq_right (by rw [← hrec_id]; exact hn)) hslot hrow'_at ?_
    intro old
    have hid' : slotRecordId nm.row row0 = tcpNameId nm := hrec_id
    rw [hrec_id, hsplit_c] at old
    have key : ∀ L, L = init ++ [last'] → TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) row0 L := by
      intro L hL
      subst hL
      exact old.of_snoc (row' := row0) (inc' := last') (fun rr =>
        TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser (row' := row0) (inc' := last') rr hent_du rfl rfl rfl rfl
          (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl hnow_mono rfl fresh rfl rfl rfl rfl rfl rfl
          hlogE rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl id rfl rfl rfl)
        (TcpLayerTopRowsInvPlusSteps.orphanDeadlineStep_dataUser hent_du hlogE rfl
          rfl rfl rfl rfl)
        (fun r => r.of_silent_one rfl rfl rfl rfl rfl id rfl hlogE
          (isDataUserEntry_event?_none hent_du))
        (expiry := fun expiry => TcpLayerTopRowsInvPlusSteps.expiry_of_dataUser expiry hent_du
          rfl rfl hlogE rfl)
    exact key _ (ite_eq_left hid')
  exact ⟨[ev], named,
    ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩,
      hrel.only_logged.appendCalls (OnlyLogged.entry (by rcases said with rfl | rfl <;> rfl)),
      hrel.opened.appendCalls (NoOpenOrTimer.conn (by rcases said with rfl | rfl <;> intro _ _ _ _ equal <;> simp at equal)
        (by rcases said with rfl | rfl <;> rfl))⟩, hat', hot',
    ⟨_, hreads', hrows', hnb', hdue', hrecs⟩,
      fun e listed loud => on_record e listed loud⟩

/-- A live row whose peer has closed and that has nothing unread refuses with "connection closing". -/
theorem receive_closing
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {data : Slice U8}
    {cs : Nat → List (Inc Msg)} {now1 at_ : U64} {s2 : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {last : Inc Msg}
    (C : LiveReceive mem laws config key cookieKey deviceMtu s l h now nm cs now1 at_ s2 row init last)
    (hrf : row.recv.fin = true) (hlen0 : row.recv_buffer.len.val = 0)
    (hrow'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row =
      ok (some { row with now := at_ })) :
    ReceiveStep mem laws config key cookieKey deviceMtu s cs l h now nm
      (.ReceiveRead nm count, data) (.Refused .ConnectionClosing, []) s2 := by
  have notListen : row.state ≠ .Listen := fun is => by
    have := ((C.hrows.pre_sync_clean nm.row row C.hslot).2.1 is).2.1; rw [hrf] at this; cases this
  have notSynSent : row.state ≠ .SynSent := fun is => by
    have := ((C.hrows.pre_sync_clean nm.row row C.hslot).2.2 is).1; rw [hrf] at this; cases this
  have four : HasFourTuple row.state := by
    cases is : row.state <;> first | exact absurd is C.hcl | exact absurd is notListen | exact trivial
  refine receive_unchanged C (.inl rfl) (.symm (TcpLayerTopRowsInvPlus.receiveSteps_refused
    (let ⟨_, _, _, read⟩ := C.hslot; read) C.owned
    (fun zero => absurd C.hgen_pos (by rw [zero]; decide)) (why := .connectionClosing) trivial)) (fun net known => ?_) (fun allowed => kept_snoc_call_refused C.hrel.kept _
    (.ReceiveRead nm count, data) (tcpNameId nm) (.receive []) .ConnectionClosing .connectionClosing [] trivial rfl allowed)
    hrow'_at
  refine endpointTraceUntimed_snoc_dataUser (.inr (.inr (.inr ⟨_, [], .connectionClosing, rfl⟩))) (C.hlast_tr net known)
    C.hmatch0.no_pending_obl C.hlast_time trivial trivial trivial ?_
  obtain ⟨_, _, _, _, _, peer, _⟩ := C.hmatch0.rcv_sync four notSynSent
  refine ⟨.inl (C.hmatch0.live_sync four).1, by
    show (peerFinSeq last.agreed last.proto).isSome = true; rw [peer, hrf], ?_⟩
  have octets := (C.hmatch0.recv_buf_bytes four notSynSent).1
  show (receivedStream (entries last.log)).length = rcvdData last.agreed last.proto
  rw [hlen0] at octets
  omega

/-- A RECEIVE that gives no octet: none is unread and the data has not ended, or the caller has no room. -/
theorem receive_none
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {data : Slice U8}
    {cs : Nat → List (Inc Msg)} {now1 at_ : U64} {s2 : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {last : Inc Msg}
    (C : LiveReceive mem laws config key cookieKey deviceMtu s l h now nm cs now1 at_ s2 row init last)
    (goesOn : 0 < row.recv_buffer.len.val ∨ row.recv.fin = false)
    (hrow'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row =
      ok (some { row with now := at_ })) :
    ReceiveStep mem laws config key cookieKey deviceMtu s cs l h now nm
      (.ReceiveRead nm count, data) (.Received 0#usize, []) s2 := by
  refine receive_unchanged C (.inr rfl) rfl (fun net known => ?_)
    (fun allowed => kept_snoc_call_receive C.hrel.kept _ nm count data [] 0#usize allowed) hrow'_at
  have trace := C.hlast_tr net known
  exact endpointTraceUntimed_snoc_dataUser (.inr (.inl ⟨_, [], rfl⟩)) trace C.hmatch0.no_pending_obl C.hlast_time
    (.inl (C.may_receive goesOn net known)) trivial
    ⟨receivedStream_le_rcvdData_of_trace trace.receive_data, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩ trivial

end TcpLayerTopDataRecv
