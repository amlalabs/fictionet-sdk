import RfcFormTcpReading
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Recv.LiveReceive
import TcpLayer.Lemmas.Data.Rfc.EndpointTraceUntimedSnocDataUser
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.User.Helpers.DataUserPreservesSync
import TcpLayer.Lemmas.Data.User.Helpers.LiveDataUserStepInvs
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.Kept
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataUserHelpers

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The `Received` branch of `call_receive_records`: a live row with octets
ready (or not yet closed by the peer) hands over `n = min count len` octets,
consumes them from the receive ring, and logs the user receive. -/
theorem receive_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {data : Slice U8}
    {cs : Nat → List (Inc Msg)} {now1 : U64} {s2 : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {last : Inc Msg}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {out' : List U8}
    (C : LiveReceive mem laws config key cookieKey deviceMtu s l h now nm count data cs now1 s2 row init last ans out')
    {s1 : Tcp M Bf Rn Rw Ow} {ra rb : Slice U8}
    (hclosing : ¬ (row.recv_buffer.len.val = 0 ∧
      (row.recv.fin = true ∨ row.state = .Closing ∨ row.state = .LastAck ∨ row.state = .TimeWait)))
    (hopen_br : row.state ≠ .Closed →
      (0 < row.recv_buffer.len.val ∨
        (row.recv.fin = false ∧ row.state ≠ .Closing ∧ row.state ≠ .LastAck ∧ row.state ≠ .TimeWait)) →
      ∃ n row', ans = .Received n ∧
        n.val = min count.val row.recv_buffer.len.val ∧
        user.Conn.consume
          mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := if now1 > row.now then now1 else row.now } n = ok row' ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows nm.row = ok (some row'))
    (hrow_s : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (hout' : out' = ra.val ++ rb.val)
    (hread_some : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        (TcpEffect.ownsName row nm.generation → row.state ≠ .Closed →
          ra.val ++ rb.val = ringBytes (bufLaw laws) row.recv_buffer) ∧
        (¬ TcpEffect.ownsName row nm.generation ∨ row.state = .Closed →
          ra.val ++ rb.val = []))
    (hs1_rows : s1.rows = s.rows)
    (hwf_recv : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.recv_buffer ∧
      (row.state ≠ .Closed → row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
      (row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 →
        row.agreed.receive_shift.val ≤ 14 ∧ row.recv.next.val ≤ seq.LIMIT.val - 2)) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now
      (.ReceiveRead nm count, data) := by
  obtain ⟨hrel, hreads, hrows, hnb, hdue, hnow1_val, hslot, owned, hcl, hsplit_c, hmatch0, hgen_pos,
    hlast_tr, hlast_time, hnow_mono, h2_clk', h2_owed', h2_start', h2_len', h2_key', h2_turn', h2_rep',
    h2_adv', h2_dm', h2_da', h2_cnt', h2_other', hcall_ok, h2_gen', h2_ck', h2_am', h2_dev'⟩ := C
  set t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  set now' : U64 := if now1 > row.now then now1 else row.now
  set row0 : conn.Conn Bf Rn := { row with now := now' }
  have hicmp := hrel.kept.allowed.2.2.2.2.1
  have hpathOk := hrel.kept.allowed.2.2.2.2.2.2
  have hwf0 := hrows.slot_wf nm.row row hslot
  have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId tcpNameId; rw [owned.1]
  have hgood : 0 < row.recv_buffer.len.val ∨
      (row.recv.fin = false ∧ row.state ≠ .Closing ∧ row.state ≠ .LastAck ∧ row.state ≠ .TimeWait) := by
    by_cases hpos : 0 < row.recv_buffer.len.val
    · exact Or.inl hpos
    · right
      have hzero : row.recv_buffer.len.val = 0 := by omega
      have hnone : ¬ (row.recv.fin = true ∨ row.state = .Closing ∨ row.state = .LastAck ∨ row.state = .TimeWait) :=
        fun h => hclosing ⟨hzero, h⟩
      exact ⟨Bool.eq_false_iff.mpr (fun h => hnone (Or.inl h)),
        fun h => hnone (Or.inr (Or.inl h)),
        fun h => hnone (Or.inr (Or.inr (Or.inl h))),
        fun h => hnone (Or.inr (Or.inr (Or.inr h)))⟩
  have hready_br := hopen_br hcl hgood
  have hready_cond : 0 < row.recv_buffer.len.val ∨ row.recv.fin = false :=
    hgood.imp_right And.left
  obtain ⟨n, row', hans, hnv, hcons, hrow'_at⟩ := hready_br
  have hout_take : out'.take n.val = (ringBytes (bufLaw laws) row.recv_buffer).take n.val := by
    rw [hout', (hread_some row hrow_s).1 owned hcl]
  subst hans
  have hwin_rx : row0.recv.edge.val - row0.recv.next.val ≤ 1073741824 :=
    (hwf_recv row (by rw [hs1_rows]; exact hrow_s)).2.1 hcl
  obtain ⟨row1, hcons1, hrow'_eq, hwf_rbuf', hst_rbuf', hlen_rbuf', hrb_drop', hdef', hlim', hiw',
    howes_mono, hack_mono, hwindow_credit, hack_syn⟩ :=
    user_consume_spec
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row0 n hwf0.recv_ring hwin_rx
      (fun state => ((hwf_recv row (by rw [hs1_rows]; exact hrow_s)).2.2 state).1)
      (fun state => ((hwf_recv row (by rw [hs1_rows]; exact hrow_s)).2.2 state).2)
  rw [hcons1] at hcons
  obtain rfl := TcpLayerArrive.ok_inj hcons
  obtain ⟨hcold', hstart_early, hurg0, hurg1, htsra', marker, hlast', hinv'⟩ :=
    user_consume_urgent_and_cold _ _ (bufLaw laws) row0 row1 n hwf0.recv_ring hcons1
      (hrows.cold_mask_sound nm.row row hslot)
  have hn_le_buf : n.val ≤ row.recv_buffer.len.val := by
    rw [hnv]; exact Nat.min_le_right _ _
  have hmin_n : min n.val row.recv_buffer.len.val = n.val := Nat.min_eq_left hn_le_buf
  have hlen_rbuf'' : row1.recv_buffer.len.val = row.recv_buffer.len.val - n.val := by
    rw [hlen_rbuf', hmin_n]
  simp only [row0] at hurg1 hwindow_credit
  let d : Bytes := tcpOcts (out'.take n.val)
  let ent : Entry Msg := .user t (.receive d)
  have hent_du : IsDataUserEntry ent := Or.inr (Or.inl ⟨t, d, rfl⟩)
  let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
  let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
  have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
    last.start.isReopened hent_du
  have hd_len : d.length = n.val := by
    dsimp only [d]; rw [tcpOcts_length, hout_take, List.length_take]
    have hrbl : (ringBytes (bufLaw laws) row.recv_buffer).length = row.recv_buffer.len.val := by
      by_cases hc : 0 < ((bufLaw laws).view row.recv_buffer.storage).length
      · exact ringSlice_length _ _ _ hc
      · have h0 := (hwf0.recv_ring.2.2.2 (by omega)).2
        show (ringSlice _ _ row.recv_buffer.len.val).length = _
        rw [h0, ringSlice_zero, List.length_nil]
    rw [hrbl]
    exact Nat.min_eq_left hn_le_buf
  -- Field projections from `hrow'_eq`
  have hr_state : row1.state = row.state := by rw [hrow'_eq]
  have hr_gen : row1.generation = row.generation := by rw [hrow'_eq]
  have hr_ends : row1.ends = row.ends := by rw [hrow'_eq]
  have hr_bound : row1.bound = row.bound := by rw [hrow'_eq]
  have hr_timers : row1.timers = row.timers := by rw [hrow'_eq]
  have hr_reset : row1.reset = row.reset := by rw [hrow'_eq]
  have hr_reports : row1.reports = row.reports := by rw [hrow'_eq]
  have hr_now : row1.now = now' := by rw [hrow'_eq]
  have hr_send : row1.send = row.send := by rw [hrow'_eq]
  have hr_sbuf : row1.send_buffer = row.send_buffer := by rw [hrow'_eq]
  have hr_agreed : row1.agreed = row.agreed := by rw [hrow'_eq]
  have hr_rto : row1.rtt.rto = row.rtt.rto := by rw [hrow'_eq]
  have hr_rnext : row1.recv.next = row.recv.next := by rw [hrow'_eq]
  have hr_rirs : row1.recv.irs = row.recv.irs := by rw [hrow'_eq]
  have hr_redge : row1.recv.edge = row.recv.edge := by rw [hrow'_eq]
  have hr_rfin : row1.recv.fin = row.recv.fin := by rw [hrow'_eq]
  have hr_rearly : row1.early = row.early := by rw [hrow'_eq]
  have consumed_after (signaled : row.recv_cold.urgent_signaled = true)
      (fin0 : row.recv.fin = false) (hft : HasFourTuple row.state)
      (hne : row.state ≠ .SynSent) :
      row1.recv_cold.consumed.val =
        row.recv.irs.val + 1 + ((receivedStream (entries last.log)).length + n.val) := by
    have consumed := (hurg1 signaled).1
    change row1.recv_cold.consumed.val =
      row1.recv.next.val - (row1.recv_buffer.len.val + if row1.recv.fin then 1 else 0) at consumed
    rw [hr_rnext, hlen_rbuf'', hr_rfin, fin0] at consumed
    obtain ⟨count, next, _, _⟩ := hmatch0.recv_buf_bytes hft hne
    rw [fin0] at next
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at consumed next
    exact consumed.trans (by omega)
  -- Prove `EndpointTraceUntimed` on `entries last.log ++ [ent]`
  have htr_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own) ++ [ent]) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt) := by
    intro net hnet
    have htr0 := hlast_tr net hnet
    refine endpointTraceUntimed_snoc_dataUser hent_du htr0 hmatch0.no_pending_obl
      hlast_time ?_ trivial ?_ trivial
    · -- `UserCallsStateOk` for `.receive d`
      by_cases hpre : row.state = .Listen ∨ row.state = .SynSent
      · rcases hpre with hlis | hss
        · have hlive : connectionLive last.agreed (entries last.log) last.start.isReopened = true :=
            connectionLive_of_listening (hmatch0.listen_sync hlis).2.1
          have hps : peerSyn last.proto = none := by
            have hph := hmatch0.phase_eq; unfold rowPhase at hph; rw [hlis] at hph
            unfold phase at hph
            cases hps0 : peerSyn last.proto with
            | none => rfl
            | some _ =>
              have : (peerSyn last.proto).isSome = true := by rw [hps0]; rfl
              cases h1 : established last.agreed last.proto <;> cases h2 : (ourFinSeq last.proto).isSome <;>
                simp [h1, h2, this] at hph
          exact ⟨hlive, Or.inl (by rw [peerFinSeq_none_of_peerSyn_none _ _ htr0.events_ok hps]; rfl)⟩
        · have hft : HasFourTuple row.state := by simp [HasFourTuple, hss]
          have hps : peerSyn last.proto = none := by
            have hph := hmatch0.phase_eq; unfold rowPhase at hph; rw [hss] at hph
            unfold phase at hph
            cases hps0 : peerSyn last.proto with
            | none => rfl
            | some _ =>
              have : (peerSyn last.proto).isSome = true := by rw [hps0]; rfl
              by_cases hlt : row.send.iss.val < row.send.max.val <;>
                (simp only [hlt, ↓reduceIte] at hph;
                 cases h1 : established last.agreed last.proto <;> cases h2 : (ourFinSeq last.proto).isSome <;>
                   simp [h1, h2, this] at hph)
          exact ⟨(hmatch0.live_sync hft).1, Or.inl (by rw [peerFinSeq_none_of_peerSyn_none _ _ htr0.events_ok hps]; rfl)⟩
      · have hft : HasFourTuple row.state := by
          cases hst : row.state <;>
            first | exact absurd hst hcl | exact absurd (Or.inl hst) hpre | exact absurd (Or.inr hst) hpre | exact trivial
        have hne_ss : row.state ≠ .SynSent := fun h => hpre (Or.inr h)
        obtain ⟨_, _, _, _, _, hpf, _⟩ := hmatch0.rcv_sync hft hne_ss
        refine ⟨(hmatch0.live_sync hft).1, ?_⟩
        cases hrf : row.recv.fin with
        | false =>
          left
          show (peerFinSeq last.agreed last.proto).isNone = true
          rw [hrf] at hpf
          cases hp : peerFinSeq last.agreed last.proto with
          | none => rfl
          | some _ => rw [hp] at hpf; cases hpf
        | true =>
          right
          have hpos : 0 < row.recv_buffer.len.val := hready_cond.resolve_right (by rw [hrf]; simp)
          have hrb := (hmatch0.recv_buf_bytes hft hne_ss).1
          show (receivedStream (entries last.log)).length < rcvdData last.agreed last.proto
          omega
    · -- `ReceiveDataOk` for `.receive d`
      by_cases hpre : row.state = .Listen ∨ row.state = .SynSent
      · have hbuf0 : row.recv_buffer.len.val = 0 := by
          rcases hpre with hlis | hss
          · rw [(hrows.pre_sync_clean nm.row row hslot).2.1 hlis |>.2.2.1]; rfl
          · rw [(hrows.pre_sync_clean nm.row row hslot).2.2 hss |>.2.1]; rfl
        have hd0 : d.length = 0 := by omega
        have hle_rd : (receivedStream (entries last.log)).length ≤ rcvdData last.agreed last.proto :=
          receivedStream_le_rcvdData_of_trace htr0.receive_data
        exact ⟨by show (receivedStream (entries last.log)).length + d.length ≤ rcvdData last.agreed last.proto; omega, fun i hi => by omega⟩
      · have hft : HasFourTuple row.state := by
          cases hst : row.state <;>
            first | exact absurd hst hcl | exact absurd (Or.inl hst) hpre | exact absurd (Or.inr hst) hpre | exact trivial
        have hne_ss : row.state ≠ .SynSent := fun h => hpre (Or.inr h)
        obtain ⟨hrcvd_eq, _, _, hbytes⟩ := hmatch0.recv_buf_bytes hft hne_ss
        refine ⟨by show (receivedStream (entries last.log)).length + d.length ≤ rcvdData last.agreed last.proto; omega, fun i hi => ?_⟩
        have hi_n : i < n.val := by omega
        have hi_buf : i < row.recv_buffer.len.val := by omega
        have hdi : d.getD i 0 = ringByteAt (bufLaw laws) row.recv_buffer i := by
          dsimp only [d]
          rw [hout_take]
          have hcap_pos : 0 < ((bufLaw laws).view row.recv_buffer.storage).length := by
            have := hwf0.recv_ring.2.1; omega
          have hrb_len : (ringBytes (bufLaw laws) row.recv_buffer).length = row.recv_buffer.len.val :=
            ringSlice_length _ _ _ hcap_pos
          have h1 := (ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row.recv_buffer hwf0.recv_ring hi_buf).2
          rw [← h1, tcpOcts_getD _ _ (by rw [List.length_take, hrb_len]; omega),
              tcpOcts_getD _ _ (by rw [hrb_len]; exact hi_buf),
              List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt hi_n]
        rw [hdi]
        exact hbytes i hi_buf
  -- Prove `RowMatchesInc` for `(row1, last')`
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row1 last' := by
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
        hr_state hr_ends hr_agreed
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_timers
        (by rw [hr_send]) (by rw [hr_send]) (by rw [hr_send]) (by rw [hr_send])
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reports
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
    have hrr := retrans_rto_snoc_dataUser tcpEndpointConfig.rto last.agreed (entries last.log) hent_du
    have urgentOffset : urgentEndOffset (entries last.log ++ [ent]) = urgentEndOffset (entries last.log) := by
      unfold urgentEndOffset
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hmatch0
      (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot) [.recvBuffer, .ackOwed, .recvColdUrgent]
      (fun p hp => by
        cases p <;> first
          | exact absurd (by decide) hp
          | (rw [hrow'_eq]; exact hnow_mono)
          | (rw [hrow'_eq]; simp [TcpLayerTopFrame.Part.Same, row0, TcpLayerUser.connSynTimestampOffer, conn.Conn.recv_cold, htsra', marker, hlast', hinv']))
      TcpLayerTopDataUserKept.dataUserKept
      (TcpLayerTopDataUserKept.dataUser_log_kept (tcpNameId nm) l last hent_du
        (noPending_snoc_dataUser hent_du hmatch0.no_pending_obl)) ?_
    frame_rest
    case listen_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .listen_sync
      exact fun hst => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .listen_sync) (hr_state ▸ hst)
        refine ⟨by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.2.1.trans a1,
          by rw [hlog_eq]; exact hmeta.2.2.2.2.2.2.1.trans a2,
          by rw [hproto_eq]; exact a3, ?_, ?_, ?_⟩
        · rw [hr_bound, hr_ends, hto_snoc,
            awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l) _ rfl]
          exact a4
        · intro e0 he0
          rw [hent_eq, List.mem_append, List.mem_singleton] at he0
          rcases he0 with he0 | rfl
          · simpa only [hr_bound] using a5 e0 he0
          · have empty : d = [] := by
              apply List.eq_nil_of_length_eq_zero
              have zero := (hrows.pre_sync_clean nm.row row hslot).2.1 (hr_state ▸ hst)
              rw [hd_len, hnv, zero.2.2.1]
              simp
            simp [ent, empty]
        · intro x hx
          let lev : Tagged Msg := ⟨none, none, .entry ent⟩
          have sub : subLog (tcpNameId nm) (toHostLog (l ++ [ev])) =
              subLog (tcpNameId nm) (toHostLog l) ++ [lev] := by
            rw [hto_snoc, subLog_append]; simp [subLog, lev]
          have length : last'.own.length = last.own.length + 1 := by simp [last']
          rw [sub, length, List.length_append, List.length_singleton] at hx
          have offset : (subLog (tcpNameId nm) (toHostLog l)).length + 1 - (last.own.length + 1) =
              (subLog (tcpNameId nm) (toHostLog l)).length - last.own.length := by omega
          rw [offset, List.drop_append_of_le_length (Nat.sub_le _ _), List.mem_append,
            List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact a6 x hx
          · rfl
    case syn_sent_syns =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .syn_sent_syns
      exact fun hs => by
        rw [hproto_eq, hr_agreed,
          show TcpLayerUser.connSynTimestampOffer row1 = TcpLayerUser.connSynTimestampOffer row from by
            rw [hrow'_eq]; rfl,
          show row1.ecn = row.ecn from by rw [hrow'_eq],
          show row1.recv_buffer.storage = row.recv_buffer.storage from hst_rbuf']
        exact hmatch0.syn_sent_syns (hr_state ▸ hs)
    case syn_recv_listen_carried =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .syn_recv_listen_carried
      exact fun hs passive => by
        have phaseNotStart : phase last.agreed (proj (entries (last.log ++ [.entry ent]))) ≠ .start := by
          rw [entries_snoc_entry, proj_snoc_dataUser _ hent_du]
          show phase last.agreed last.proto ≠ .start
          rw [hmatch0.phase_eq]; unfold rowPhase; rw [show row.state = .SynReceived from hr_state ▸ hs]
          simp
        have carried : listenCarried last.agreed last'.log = listenCarried last.agreed last.log := by
          rw [hlog_eq]
          exact listenCarried_snoc_nonSetting phaseNotStart (fun _ _ impossible => by dsimp only [ent] at impossible; cases impossible; rfl)
        rw [show last'.agreed = last.agreed from rfl, carried, hr_bound, hr_ends, hto_snoc,
          awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l) _ rfl]
        exact hmatch0.syn_recv_listen_carried (hr_state ▸ hs)
          (by rw [← show row1.opened = row.opened from by rw [hrow'_eq]]; exact passive)
    case rx_urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .rx_urgent_sync
      exact fun hft hne hfin => by
        have hft0 : HasFourTuple row.state := hr_state ▸ hft
        have hne0 : row.state ≠ .SynSent := hr_state ▸ hne
        have fin0 : row.recv.fin = false := hr_rfin ▸ hfin
        have original := hmatch0.rx_urgent_sync hft0 hne0 fin0
        have urgent : row1.recv.urgent = row.recv.urgent := by rw [hrow'_eq]
        rw [hproto_eq, hent_eq, receivedStream_snoc_receive, List.length_append, hd_len]
        refine ⟨?_, ?_⟩
        · intro noOffset
          obtain ⟨clear, bound⟩ := original.1 noOffset
          exact ⟨hurg0 clear, by rw [urgent, hr_rirs]; exact bound⟩
        · intro offset hasOffset
          obtain ⟨position, _⟩ := original.2 offset hasOffset
          refine ⟨by rw [urgent, hr_rirs]; exact position, ?_⟩
          intro delivered
          by_cases signaled : row.recv_cold.urgent_signaled = true
          · have clear := (hurg1 signaled).2
            have consumed := consumed_after signaled fin0 hft0 hne0
            have reached : row.recv.urgent.val ≤ row1.recv_cold.consumed.val := by
              rw [position]
              omega
            rw [ite_eq_left reached] at clear
            exact clear
          · exact hurg0 (Bool.eq_false_iff.mpr signaled)
    case cong_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .cong_sync
      exact hsync_cong
    case ecn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .ecn_sync
      exact hsync_ecn
    case owed_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .owed_sync
      exact fun hft reply mem => by
        rw [hproto_eq] at mem
        rcases hmatch0.owed_sync (hr_state ▸ hft) reply mem with ack | dataAck | syn
        · obtain ⟨seq, eq, owed, bound⟩ := ack
          exact Or.inl ⟨seq, eq, hack_mono owed, by rw [hr_rnext, hr_redge]; exact bound⟩
        · exact Or.inr (Or.inl ⟨dataAck.1, hack_mono dataAck.2.1, by
            rw [hr_send, show row1.incarnation.resend = row.incarnation.resend by rw [hrow'_eq]]
            exact dataAck.2.2⟩)
        · exact Or.inr (Or.inr ⟨syn.1, by rw [hr_send]; exact syn.2⟩)
    case urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .urgent_sync
      exact fun hft => by
        rw [hent_eq, urgentOffset, hproto_eq, hr_send,
          show row1.send_cold = row.send_cold from by rw [hrow'_eq]]
        exact hmatch0.urgent_sync (hr_state ▸ hft)
    case ack_allowance_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .ack_allowance_sync
      exact fun hft hne => by
        obtain ⟨count, forced, credit⟩ := hmatch0.ack_allowance_sync (hr_state ▸ hft) (hr_state ▸ hne)
        have unack : row1.recv.unacknowledged = row.recv.unacknowledged := by rw [hrow'_eq]
        dsimp only [OfferOpens] at credit ⊢
        rw [hproto_eq, unack, hr_redge, hr_rnext, hr_agreed, hst_rbuf']
        refine ⟨count, forced, ?_⟩
        intro ack
        by_cases oldAck : row.ack_owed = true
        · rcases credit oldAck with allowance | owed | window
          · exact Or.inl allowance
          · exact Or.inr (Or.inl owed)
          · right; right
            have room : ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val ≤
                ((bufLaw laws).view row.recv_buffer.storage).length - row1.recv_buffer.len.val := by
              rw [hlen_rbuf'']
              omega
            exact wndOf_scaled_mono room window
        · right; right
          exact (hwindow_credit (Bool.eq_false_iff.mpr oldAck) ack).2
    case ack_owed_read =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .ack_owed_read
      exact fun hft hne hao h0 hno => by
        rw [hproto_eq] at h0 hno
        rw [hent_eq]
        by_cases oldAck : row.ack_owed = true
        · exact readSinceAck_append (by simp [AckSend, ent])
            (hmatch0.ack_owed_read (hr_state ▸ hft) (hr_state ▸ hne) oldAck h0 hno)
        · have hpos := (hwindow_credit (Bool.eq_false_iff.mpr oldAck) hao).1
          refine readSinceAck_snoc_receive _ t d ?_
          rw [hd_len]
          omega
    case karn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .karn_sync
      exact hsync_karn
    case written_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .written_eq
      exact fun hft => by
        rw [hent_eq, hr_send, hr_sbuf, show textStart row1 = textStart row from by unfold textStart; rw [hr_send],
            written_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h),
            sentNew_snoc_dataUser _ _ hent_du]
        exact hmatch0.written_eq (hr_state ▸ hft)
    case send_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .send_buf_bytes
      exact fun hft => by
        rw [hent_eq, hr_send, hr_sbuf, show textStart row1 = textStart row from by unfold textStart; rw [hr_send],
            sendStream_snoc_nonSend _ (fun _ _ _ _ h => by dsimp only [ent] at h; cases h)]
        exact (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .send_buf_bytes) (hr_state ▸ hft)
    case recv_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .recv_buf_bytes
      exact fun hft hne => by
        have hft0 : HasFourTuple row.state := hr_state ▸ hft
        have hne0 : row.state ≠ .SynSent := hr_state ▸ hne
        obtain ⟨hrcvd, hnext_eq, hurg_prev, hbytes⟩ := hmatch0.recv_buf_bytes hft0 hne0
        rw [hent_eq, hproto_eq, show last'.agreed = last.agreed from rfl,
            receivedStream_snoc_receive, List.length_append, hd_len,
            hr_rnext, hr_rfin, hr_rirs, hlen_rbuf'']
        refine ⟨by omega, hnext_eq, fun hus hrf => ?_, fun k hk => ?_⟩
        · have hus0 : row.recv_cold.urgent_signaled = true := by
            cases h0 : row.recv_cold.urgent_signaled
            · exact absurd (hurg0 h0) (by rw [hus]; simp)
            · rfl
          exact consumed_after hus0 hrf hft0 hne0
        · have hk0 : n.val + k < row.recv_buffer.len.val := by omega
          have hpos0 : 0 < ((bufLaw laws).view row.recv_buffer.storage).length := by
            have := hwf0.recv_ring.2.1; omega
          have hpos1 : 0 < ((bufLaw laws).view row1.recv_buffer.storage).length := by
            rw [hst_rbuf']; exact hpos0
          have h1 := (ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row1.recv_buffer hwf_rbuf'
            (by rw [hlen_rbuf'']; exact hk)).2
          have h2 := (ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row.recv_buffer hwf0.recv_ring hk0).2
          have hrb_eq : ringByteAt (bufLaw laws) row1.recv_buffer k =
              ringByteAt (bufLaw laws) row.recv_buffer (n.val + k) := by
            rw [← h1, ← h2,
                tcpOcts_getD _ _ (by rw [ringBytes, ringSlice_length _ _ _ hpos1, hlen_rbuf'']; exact hk),
                tcpOcts_getD _ _ (by rw [ringBytes, ringSlice_length _ _ _ hpos0]; exact hk0),
                List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                hrb_drop', hmin_n, List.getElem?_drop]
          rw [hrb_eq, Nat.add_assoc]
          exact hbytes (n.val + k) hk0
    case recv_early_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .recv_early_bytes
      exact fun hft hne r_run hr_mem p hp_lo hp_hi => by
        have hft0 : HasFourTuple row.state := hr_state ▸ hft
        have hne0 : row.state ≠ .SynSent := hr_state ▸ hne
        rw [hr_rearly] at hr_mem
        rw [hproto_eq, show last'.agreed = last.agreed from rfl, hr_rnext, hr_rirs]
        have hne_early : 0 < row.early.len.val := by
          by_contra h0
          have hz : row.early.len = 0#usize := by
            apply UScalar.eq_of_val_eq
            change row.early.len.val = 0; omega
          rw [hz] at hr_mem
          simp [TcpLayerSackInv.boardOf] at hr_mem
        have hrun_wf := hwf0.early_runs
        have hr_bounds := hrun_wf.within r_run hr_mem
        have hcap_pos : 0 < ((bufLaw laws).view row.recv_buffer.storage).length := by omega
        have hstart_eq := hstart_early hne_early hcap_pos
        rw [hmin_n] at hstart_eq
        have hbyte_eq := ringByteAt_consume_early (bufLaw laws) row.recv_buffer row1.recv_buffer
          n.val (p - row.recv.next.val) hcap_pos hn_le_buf hst_rbuf' hstart_eq hlen_rbuf''
        dsimp only
        rw [hbyte_eq]
        exact hmatch0.recv_early_bytes hft0 hne0 r_run hr_mem p hp_lo hp_hi
    case rx_urgent_floor =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row1 last' .rx_urgent_floor
      exact fun hft hne hfin => by
        have hft0 : HasFourTuple row.state := hr_state ▸ hft
        have hne0 : row.state ≠ .SynSent := hr_state ▸ hne
        have fin0 : row.recv.fin = false := hr_rfin ▸ hfin
        have original := hmatch0.rx_urgent_floor hft0 hne0 fin0
        have sync := hmatch0.rx_urgent_sync hft0 hne0 fin0
        have urgent : row1.recv.urgent = row.recv.urgent := by rw [hrow'_eq]
        rw [hproto_eq, hent_eq, receivedStream_snoc_receive, List.length_append, hd_len]
        refine ⟨by rw [urgent, hr_rirs]; exact original.1, ?_⟩
        intro quiet offset hasOffset
        obtain ⟨position, _⟩ := sync.2 offset hasOffset
        by_cases signaled : row.recv_cold.urgent_signaled = true
        · have clear := (hurg1 signaled).2
          have consumed := consumed_after signaled fin0 hft0 hne0
          by_cases reached : row.recv.urgent.val ≤ row1.recv_cold.consumed.val
          · omega
          · rw [ite_eq_right reached] at clear
            rw [clear] at quiet
            cases quiet
        · have := original.2 (Bool.eq_false_iff.mpr signaled) offset hasOffset
          omega
  obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
    live_dataUser_step_invs (hr_owner := by rw [hrow'_eq]) (hr_isn := by rw [hrow'_eq]) (hr_active := by rw [hrow'_eq]) (hr_chosen := by rw [hrow'_eq])
      (hr_ka_owed := by rw [hrow'_eq]) (hr_ka_from := by rw [hrow'_eq]) (hr_lka := by rw [hrow'_eq])
      (hr_next_rtt := by rw [hrow'_eq])
      (hr_lh := by rw [hrow'_eq])
      (hr_first := by rw [hrow'_eq]) (hr_ack_syn := fun syn => hack_syn syn)
      hrel.clock_inv hrel.host_queue hicmp hpathOk hreads hrows hnb hdue
      now now1 nm row row1 init last ent hent_du hnow1_val rfl hslot owned.1 hcl hsplit_c hmatch0
      h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
      h2_cnt' h2_other' hrow'_at (by rw [hrow'_eq])
      hr_state hr_gen hr_ends hr_bound hr_agreed (by rw [hrow'_eq]) hr_timers
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reset hr_reports
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
      (by rw [hrow'_eq]) hr_now hdef'
      howes_mono hack_mono
      (fun hel => by
        unfold IdleEligibleOrUserTimeoutActive at hel ⊢
        rw [show row1.idle = row.idle from by rw [hrow'_eq],
            show row1.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
            show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
            show row1.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
            hr_state, hr_send,
            show row1.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
            show row1.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq],
            show row1.probe_answered = row.probe_answered from by rw [hrow'_eq],
            show row1.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq]]
        exact hel)
      (by rw [hr_send]) (by rw [hr_send]) (by rw [hr_send]) (by rw [hr_send])
      (by rw [hr_send]) hr_rto
      (by
        obtain ⟨e1, e2, e3, e4, -⟩ := hnb.idle_deadlines_exact nm.row row hslot
        refine ⟨by rw [hr_timers, show row1.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
            show row1.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq]]; exact e1,
          (fun far => by
            rw [show row1.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]
            exact e2 (by rw [← show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact far)),
          (fun off => by
            rw [show row1.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
              show row1.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
              show row1.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]
            exact e3 (by rw [← show row1.idle = row.idle from by rw [hrow'_eq]]; exact off)),
          fun hon => ?_⟩
        obtain ⟨ek, eu⟩ := e4 (by rw [← show row1.idle = row.idle from by rw [hrow'_eq]]; exact hon)
        refine ⟨?_, ?_⟩
        · unfold keepAliveDeadline at ek ⊢
          rw [show row1.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq], hr_state,
              show row1.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
              show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq], hr_send,
              show row1.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq],
              show row1.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq], hr_rto,
              show row1.last_keep_alive = row.last_keep_alive from by rw [hrow'_eq],
              show row1.last_heard = row.last_heard from by rw [hrow'_eq],
              show row1.settings.keep_alive_intvl_ms = row.settings.keep_alive_intvl_ms from by rw [hrow'_eq]]; exact ek
        · unfold userTimeoutDeadline at eu ⊢
          rw [show row1.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq], hr_state,
              show row1.probe_answered = row.probe_answered from by rw [hrow'_eq],
              show row1.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq], hr_send,
              show row1.outstanding_since = row.outstanding_since from by rw [hrow'_eq],
              show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
              show row1.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq],
              show row1.last_heard = row.last_heard from by rw [hrow'_eq],
              show row1.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_rto]; exact eu)
      (by rw [show row1.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact hnb.rtt_min_floor nm.row row hslot)
      (by rw [hr_sbuf])
      (fun x => Or.inl (by rw [hr_sbuf] at x; exact x))
      hcold'
      (by rw [hst_rbuf']; exact hrows.rx_shift_eq nm.row row hslot)
      (by rw [hst_rbuf'])
      (by
        refine ⟨fun hcl' => absurd (hr_state ▸ hcl') hcl, fun hlis => ?_, fun hss => ?_⟩
        · have hps := (hrows.pre_sync_clean nm.row row hslot).2.1 (hr_state ▸ hlis)
          refine ⟨by rw [hr_send]; exact hps.1, by rw [hr_rfin]; exact hps.2.1,
            UScalar.eq_of_val_eq (by rw [hlen_rbuf'', hps.2.2.1]; simp),
            by rw [hr_redge, hr_rnext]; exact hps.2.2.2⟩
        · have hps := (hrows.pre_sync_clean nm.row row hslot).2.2 (hr_state ▸ hss)
          refine ⟨by rw [hr_rfin]; exact hps.1,
            UScalar.eq_of_val_eq (by rw [hlen_rbuf'', hps.2.1]; simp),
            by rw [hr_send]; exact hps.2.2.1,
            by rw [hr_agreed]; exact hps.2.2.2.1,
            by rw [hr_rearly]; exact hps.2.2.2.2⟩)
      (fun hest => by
        rw [hr_rfin]; exact hrows.est_recv_fin nm.row row hslot (by rw [← hr_state]; exact hest))
      (fun hft => by
        rw [hr_send, hr_sbuf, show textStart row1 = textStart row from by unfold textStart; rw [hr_send]]
        exact hrows.send_max_le_buf nm.row row hslot (hr_state ▸ hft))
      htr_ok hmatch' (by
        refine ⟨hwf_rbuf', by rw [hr_sbuf]; exact hwf0.send_ring,
          by rw [hst_rbuf']; exact hwf0.recv_storage,
          by rw [hr_sbuf]; exact hwf0.send_storage,
          by rw [hr_rearly]; exact hwf0.early_rows,
          by rw [show row1.sacked = row.sacked from by rw [hrow'_eq]]; exact hwf0.sacked_rows,
          by
            unfold TcpLayerSackInv.SackBoardInv
            rw [show row1.sacked = row.sacked from by rw [hrow'_eq], show row1.incarnation.send = row.incarnation.send from hr_send]
            exact hwf0.sack_board,
          by
            rw [hr_rearly, hr_rnext, hr_redge, hst_rbuf',
                show row0.recv_buffer.storage = row.recv_buffer.storage from rfl, hlen_rbuf'']
            exact TcpLayerTopDataArriveText.runsInv_mono_hi hwf0.early_runs (by omega),
          by rw [show row1.ack_delay_ms = row.ack_delay_ms from by rw [hrow'_eq]]; exact hwf0.ack_delay_le,
          by rw [show row1.challenge = row.challenge from by rw [hrow'_eq],
              show row1.settings = row.settings from by rw [hrow'_eq]]; exact hwf0.challenge_le,
          by rw [show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact hwf0.keep_alive_ms_ok,
          by rw [show row1.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]; exact hwf0.user_timeout_ms_ok,
          by rw [show row1.settings = row.settings from by rw [hrow'_eq]]; exact hwf0.keep_alive_intvl_ms_ok,
          by rw [show row1.settings = row.settings from by rw [hrow'_eq]]; exact hwf0.keep_alive_probes_ok,
          by rw [show row1.idle = row.idle from by rw [hrow'_eq],
                 show row1.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                 show row1.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]
             exact hwf0.idle_off_iff,
          fun hst => by rw [hr_state] at hst; exact absurd hst hcl,
          fun hst => ⟨by rw [hr_timers]; exact (hwf0.listener (hr_state ▸ hst)).1,
                      by rw [hr_gen]; exact hgen_pos⟩,
          fun hft => ?_, by rw [hrow'_eq]; exact hwf0.flight⟩
        have hfw := hwf0.connected (hr_state ▸ hft)
        have receiveRoom := hfw.window_storage
        have issCycle := hfw.iss_min
        have issUna := hfw.iss_le_una
        have unaNext := hfw.una_le_next
        have nextMax := hfw.next_le_max
        have maxLimit := hfw.max_lt_limit
        have flight := hfw.send_room
        have window := hfw.send_window_limit
        have maxWindow := hfw.max_window_limit
        have sendShift := hfw.send_shift_le
        have receiveShift := hfw.receive_shift_le
        have irsCycle := hfw.irs_min
        have irsNext := hfw.irs_le_next
        have nextEdge := hfw.next_le_edge
        have edgeGap := hfw.window_limit
        have scaledGap := hfw.window_fits_shift
        have edgeLimit := hfw.edge_lt_limit
        have rttConfig := hfw.config_valid
        have rttBound := hfw.estimate_bounded
        have rtoLow := hfw.rto_min
        have rtoHigh := hfw.rto_max
        have keepAliveTime := hfw.keep_alive_from
        have unaTime := hfw.una_since
        have outstandingTime := hfw.outstanding_since
        have heardTime := hfw.last_heard
        have checksum := hfw.tx_checksum_mtu
        have congestion := hfw.congestion_wf
        have finBounds := hfw.fin_sent
        have probeTime := hfw.probe_since
        exact ⟨by rw [hr_send]; exact issCycle,
          by rw [hr_send]; exact issUna,
          by rw [hr_send]; exact unaNext,
          by rw [hr_send]; exact nextMax,
          by rw [hr_send]; exact maxLimit,
          by rw [hr_send, sendEnd_congr hr_send hr_sbuf, isnRoom_congr (by rw [hrow'_eq])]; exact flight,
          by rw [hr_send]; exact window,
          by rw [hr_send]; exact maxWindow,
          by rw [hr_agreed]; exact sendShift,
          by rw [hr_agreed]; exact receiveShift,
          by rw [hr_rirs]; exact irsCycle,
          by rw [hr_rirs, hr_rnext]; exact irsNext,
          by rw [hr_rnext, hr_redge]; exact nextEdge,
          by rw [hr_redge, hr_rnext]; exact edgeGap,
          by rw [hr_redge, hr_rnext, hr_agreed]; exact scaledGap,
          by rw [hr_redge]; exact edgeLimit,
          by rw [show row1.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact rttConfig,
          by rw [show row1.rtt = row.rtt from by rw [hrow'_eq]]; exact rttBound,
          by rw [hr_rto]; exact rtoLow,
          by rw [hr_rto]; exact rtoHigh,
          by rw [show row1.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_now]; exact keepAliveTime.trans hnow_mono,
          by rw [show row1.retrans = row.retrans from by rw [hrow'_eq], hr_now]; exact unaTime.trans hnow_mono,
          by rw [show row1.outstanding_since = row.outstanding_since from by rw [hrow'_eq], hr_now]; exact outstandingTime.trans hnow_mono,
          by rw [show row1.last_heard = row.last_heard from by rw [hrow'_eq], hr_now]; exact heardTime.trans hnow_mono,
          by unfold TxChecksumAndMtuOk; rw [hr_ends, show row1.tx_base_sum = row.tx_base_sum from by rw [hrow'_eq], show row1.tx_max_len = row.tx_max_len from by rw [hrow'_eq]]; exact checksum,
          by rw [show row1.congestion = row.congestion from by rw [hrow'_eq], show row1.cc = row.cc from by rw [hrow'_eq]]; exact congestion,
          by rw [hr_send, hr_sbuf, show textStart row1 = textStart row from by unfold textStart; rw [hr_send]]; exact finBounds,
          by
            rw [hr_redge, hr_rnext, hst_rbuf', hlen_rbuf'']
            change row.recv.edge.val - row.recv.next.val ≤
              ((bufLaw laws).view row.recv_buffer.storage).length -
                (row.recv_buffer.len.val - n.val)
            omega,
          by rw [show row1.retrans = row.retrans from by rw [hrow'_eq]]; exact probeTime.imp_right (fun time => time.trans (by rw [hr_now]; exact hnow_mono)),
          by rw [hr_gen]; exact hgen_pos⟩)
  obtain ⟨hkept', hat'⟩ := kept_snoc_call_receive hrel.kept t nm count data out' n hallowed
  have hlogE : entries last'.log = entries last.log ++ [ent] := by
    have hlog_eq : last'.log = last.log ++ [.entry ent] := by
      unfold Conn.log; simp [last', List.append_assoc]
    rw [hlog_eq, entries_snoc_entry]
  have hproto' : last'.proto = last.proto := by
    change proj (entries last'.log) = proj (entries last.log)
    rw [hlogE]
    exact TcpLayerTopDataUserHelpers.proj_snoc_dataUser _ hent_du
  have hsc : row1.send_cold = row.send_cold := by rw [hrow'_eq]
  have hecn : row1.ecn = row.ecn := by rw [hrow'_eq]
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s2
        (fun n => if n = tcpNameId nm then init ++ [last'] else cs n) := by
    intro hrec
    refine TcpLayerTopRowsInvPlus.recordsInv_step hrec h2_cnt' h2_other'
      (fun n hn => ite_eq_right (by rw [← hrec_id]; exact hn)) hslot hrow'_at ?_
    intro old
    have hid' : slotRecordId nm.row row1 = tcpNameId nm := by
      rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation hr_gen]; exact hrec_id
    rw [hrec_id, hsplit_c] at old
    have fresh : (row.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row last) →
        row1.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row1 last' := by
      intro oldFresh st
      obtain ⟨a, u, g, f, o, tb, ta, pl, ec, ho, ef, bz, so, pf, os, ae, op, ri, hs, nf, ut, rt, lc⟩ := oldFresh (hr_state ▸ st)
      refine ⟨by rw [hr_timers]; exact a, by rw [show row1.recv = row.recv from by rw [hrow'_eq]]; exact u,
        hurg0 g, by rw [hr_rnext, hr_redge, marker]; exact f, by rw [hproto']; exact o,
        by rw [hsc]; exact tb, by rw [hsc, hr_now]; exact Nat.le_trans ta hnow_mono,
        by rw [hsc]; exact pl, by rw [hecn]; exact ec, by rw [hecn]; exact ho,
        by rw [marker]; exact ef, by rw [hproto']; exact bz, by rw [hr_agreed]; exact so,
        by rw [show row1.retrans = row.retrans from by rw [hrow'_eq]]; exact pf,
        by rw [hproto']; exact TcpLayerTopRowReads.ourSynIss_of_send os hr_send,
        by rw [hr_agreed]; exact ae,
        by rw [show row1.opened = row.opened from by rw [hrow'_eq]]; exact op,
        by rw [show row1.congestion = row.congestion from by rw [hrow'_eq], hr_send]; exact ri,
        by rw [show row1.retrans = row.retrans from by rw [hrow'_eq], hr_send]; exact hs,
        by rw [show row1.congestion = row.congestion from by rw [hrow'_eq]]; exact nf,
        by rw [hsc, hr_send]; exact ut,
        by rw [show row1.congestion = row.congestion from by rw [hrow'_eq], hr_send]; exact rt,
        by rw [hsc]; exact lc⟩
    have key : ∀ L, L = init ++ [last'] → TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) row1 L := by
      intro L hL
      subst hL
      exact old.of_snoc (row' := row1) (inc' := last')
        (fun rr => TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser (row' := row1) (inc' := last')
          (ackSource := fun hs h => by rw [← hack_syn hs]; exact h)
          (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_same h (fun f => hr_state ▸ f)
            (by rw [hr_send]) (by rw [hr_send]) (by rw [hr_send]) (by rw [hr_send])
            (by rw [hr_sbuf]) hiw' (by rw [hsc]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
            (by rw [hrow'_eq]) (TcpLayerTopRowIwCount.IwLogKept.rfl _)
            (fun t => by rw [hr_state] at t; exact t))
          (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (fun f => hr_state ▸ f)
            (by rw [hrow'_eq]) (TcpLayerTopRowIwCount.LtLogKept.rfl _)
            (fun t => by rw [hr_state] at t; exact t)) (rxtEq := by rw [hrow'_eq]) (fsaEq := by rw [hrow'_eq]) (advisedKept := fun _ a s => ⟨by rw [hrow'_eq] at a; exact a, by rw [hrow'_eq] at s; exact s⟩) (opened := by rw [hrow'_eq]) (persist := by rw [hrow'_eq]) (resendEq := by rw [hrow'_eq]) (creditEq := by rw [hrow'_eq]) (limitedEq := fun h h0 => h (hlim'.symm.trans h0)) (budgetEq := by rw [hrow'_eq]) (sentEq := by rw [hrow'_eq]) (partialEq := by rw [hrow'_eq]) (cursor := fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])) rr hent_du hr_state hr_send
          (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq hsc) hr_agreed hr_ends (by rw [hrow'_eq])
          (by rw [hrow'_eq]) hecn (by rw [hr_now]; exact hnow_mono) (by rw [hrow'_eq]) fresh
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) rfl hlogE hr_rnext hr_redge (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) (by rw [hr_timers]) hack_mono
          (by rw [hrow'_eq]) (by rw [hrow'_eq]; rfl) (by rw [hsc]) (by rw [hsc])
          (fun old => TcpLayerTopRowReads.closingNoText_of_same old hr_state
            (by rw [hr_send]) (by rw [hr_send]) (by rw [hrow'_eq]))
          (by rw [hr_timers]) (by rw [hrow'_eq]) marker)
        (TcpLayerTopRowsInvPlusSteps.orphanDeadlineStep_dataUser hent_du hlogE rfl
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
        (fun r => r.of_silent_one (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun h => by rw [hrow'_eq] at h; exact h) rfl hlogE
          (TcpLayerTopDataRfc.isDataUserEntry_event?_none hent_du))
    exact key _ (ite_eq_left hid')
  exact ⟨(.Received n, out'), s2, [ev], hcall_ok,
    ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩,
      hrel.no_wire_close.appendCalls (NoWireClose.conn (by intro _ equal; simp [ent] at equal)), hrel.no_rtt_cleared.appendCalls (NoRttClearLog.conn (by intro _ equal; simp [ent] at equal)),
      hrel.open_first.appendCalls (NoActiveOpen.conn (by intro _ _ _ _ equal; simp [ent] at equal))⟩, hat', hot',
    _, hreads', hrows', hnb', hdue', hrecs⟩

#print axioms receive_taken
end TcpLayerTopDataRecv
