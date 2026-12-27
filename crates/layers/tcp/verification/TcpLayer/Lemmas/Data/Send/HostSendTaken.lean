import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Data.User.Helpers.DataUserPreservesSync
import TcpLayer.Lemmas.Data.User.Helpers.LiveDataUserStepInvs
import TcpLayer.Lemmas.Data.User.Kept
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowDefs.FlightSlotWfUna
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

/-! # SEND in place on a live row, taken

`host_send_live_taken`: the live-row branch of `host_send_records` where
`Conn::send_written_urgent` takes the SEND. -/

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

/-- The SEND of `data` on a live (not CLOSED) row of the named generation, taken: `s2` is the
host with that row's send done, the octets in the room (`hwrit`) counted. The row's clock is
`at_`, between the row's own and the call's: the host call moves it up (`host_send_live_taken`),
the table's write in place leaves it. The log records the SEND, and every invariant holds. -/
theorem send_written_live_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (urgent : Bool) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own)) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt))
    (hlast_time : ∀ x ∈ entries (last.carried ++ last.own),
      x.time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hnow_mono : row.now.val ≤ at_.val) (hnow_le : at_.val ≤ now1.val)
    (hwrit : ∀ r₁, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r₁) →
      r₁.state ≠ .Closed → TcpEffect.ownsName r₁ nm.generation →
      data.val.length ≤ ((bufLaw laws).view r₁.send_buffer.storage).length - r₁.send_buffer.len.val →
      ∀ lnew : Usize, lnew.val = r₁.send_buffer.len.val + data.val.length →
        ringBytes (bufLaw laws) { r₁.send_buffer with len := lnew } =
          ringBytes (bufLaw laws) r₁.send_buffer ++ data.val)
    (hrow_s : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (hres : res = .Ok ())
    (hs'_gen : s2.generation = s.generation := by first | rfl | assumption)
    (h2_ck' : s2.cookies = s.cookies := by first | rfl | assumption)
    (h2_am' : s2.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (h2_dev' : s2.device_mtu = s.device_mtu := by first | rfl | assumption) :
    ∃ es, es = TcpLayerTopRowsInvPlus.sendSteps mem s nm count urgent data
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.Taken, []) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s2 (l ++ es)
        (h ++ [.above (.call (.SendWritten nm count urgent, data)), .up (.answer (.Taken, []))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s2 (l ++ es) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have hicmp := hrel.kept.allowed.2.2.2.2.1
  have hpathOk := hrel.kept.allowed.2.2.2.2.2.2
  set row0 : conn.Conn Bf Rn := { row with now := at_ }
  have hwf0 := hrows.slot_wf nm.row row hslot
  obtain ⟨res0, row0', hsd0, hwf_sbuf', hscap', hdef', hlim', -, hok_spec⟩ :=
    user_send_written_spec
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row0 (Slice.len data) urgent hwf0.send_ring
  rw [hsd0] at hsd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hsd)
  obtain ⟨oref, href, href_none, -, -, -⟩ := user_send_refusal_spec row0
  subst hres
  obtain ⟨href_ok, hroom_ok0, hlim_ok, hrow'_eq, hsb', hlen'0, hurg_f, hurg_t, howes_kept,
    hcount_owes⟩ := hok_spec rfl
  have hdlen : (Slice.len data).val = data.val.length := Slice.len_val data
  have hlen' : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := by
    rw [hlen'0, hdlen]
  have hroom_ok : data.val.length ≤
      ((bufLaw laws).view row.send_buffer.storage).length - row.send_buffer.len.val := by
    have h0 := hroom_ok0
    rw [hdlen] at h0
    exact h0
  -- The octets held after the commit: those held, then the octets the caller wrote
  -- in the room (`Tcp::send_room`).
  have hrb' : ringBytes (bufLaw laws) row0'.send_buffer =
      ringBytes (bufLaw laws) row.send_buffer ++ data.val := by
    rw [hsb']
    exact hwrit row hrow_s hcl owned hroom_ok _ hlen'
  rw [href] at href_ok
  obtain ⟨hfin_none, hst_ok⟩ := href_none.mp (TcpLayerArrive.ok_inj href_ok)
  have hft : HasFourTuple row.state := by
    rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] <;> simp [HasFourTuple]
  have hnot_cl : (entries last.log).any Entry.closeCall = false := by
    cases hc : (entries last.log).any Entry.closeCall
    · rfl
    · exact absurd hfin_none ((hmatch0.fin_called_iff hft).mpr hc)
  have hnot_lis : listening (entries last.log) = false := by
    rw [hmatch0.listening_eq]
    rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h]
  let ent : Entry Msg := .user t (.send (tcpOcts data.val) urgent false)
  have hent_du : IsDataUserEntry ent := Or.inl ⟨t, tcpOcts data.val, urgent, false, rfl⟩
  let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry ent⟩)
  let last' : Inc Msg := { last with own := last.own ++ [.entry ent] }
  have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed (last.carried ++ last.own)
    last.start.isReopened hent_du
  have htr_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own) ++ [ent]) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt) := by
    intro net hnet
    exact endpointTraceUntimed_snoc_dataUser hent_du (hlast_tr net hnet)
      hmatch0.no_pending_obl hlast_time
      ⟨(hmatch0.live_sync hft).1, by show (entries last.log).any Entry.closeCall ≠ true; rw [hnot_cl]; simp, hnot_lis⟩
      hnot_cl trivial trivial
  -- Field projections from `hrow'_eq`
  have hr_state : row0'.state = row.state := by rw [hrow'_eq]
  have hr_gen : row0'.generation = row.generation := by rw [hrow'_eq]
  have hr_ends : row0'.ends = row.ends := by rw [hrow'_eq]
  have hr_bound : row0'.bound = row.bound := by rw [hrow'_eq]
  have hr_timers : row0'.timers = row.timers := by rw [hrow'_eq]
  have hr_reset : row0'.reset = row.reset := by rw [hrow'_eq]
  have hr_reports : row0'.reports = row.reports := by rw [hrow'_eq]
  have hr_now : row0'.now = at_ := by rw [hrow'_eq]
  have hr_owes : row.owes = true → row0'.owes = true := howes_kept
  have hr_ack : row0'.ack_owed = row.ack_owed := by rw [hrow'_eq]
  have hr_iss : row0'.send.iss = row.send.iss := by rw [hrow'_eq]
  have hr_una : row0'.send.una = row.send.una := by rw [hrow'_eq]
  have hr_next : row0'.send.next = row.send.next := by rw [hrow'_eq]
  have hr_max : row0'.send.max = row.send.max := by rw [hrow'_eq]
  have hr_fin : row0'.send.fin = row.send.fin := by rw [hrow'_eq]
  have hr_recv : row0'.recv = row.recv := by rw [hrow'_eq]
  have hr_rbuf : row0'.recv_buffer = row.recv_buffer := by rw [hrow'_eq]
  have hr_early : row0'.early = row.early := by rw [hrow'_eq]
  have hr_rcold : row0'.recv_cold = row.recv_cold := by rw [hrow'_eq]
  have hr_agreed : row0'.agreed = row.agreed := by rw [hrow'_eq]
  have hr_rto : row0'.rtt.rto = row.rtt.rto := by rw [hrow'_eq]
  have hr_ts : textStart row0' = textStart row := by unfold textStart; rw [hr_una, hr_iss]
  have hmax_le_buf0 : row.send.max.val ≤ textStart row + row.send_buffer.len.val := by
    have hmb := hrows.send_max_le_buf nm.row row hslot hft
    rw [hfin_none] at hmb; simpa using hmb
  have hfw := hwf0.connected hft
  have clocks := (hrows.connected hslot hft)
  have receiveBounds := (hrows.connected hslot hft)
  have rttBounds := (hrows.connected hslot hft)
  have hcold' : ColdMaskSound row0' :=
    user_send_written_cold_sound _ _ (bufLaw laws) row0 row0' (Slice.len data) urgent (.Ok ())
      hwf0.send_ring hsd0 (hrows.cold_mask_sound nm.row row hslot)
  -- Prove `RowMatchesInc` for `(row0', last')`
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row0' last' := by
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
        hr_una hr_max (by rw [hrow'_eq]) (by rw [hrow'_eq])
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reports
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
        (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
    have hrr := retrans_rto_snoc_dataUser tcpEndpointConfig.rto last.agreed (entries last.log) hent_du
    refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hmatch0
      (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot) [.sendBuffer, .sendColdUrgent]
      (fun p hp => by
        cases p <;> first
          | exact absurd (by decide) hp
          | (rw [hrow'_eq]; exact hnow_mono)
          | (rw [hrow'_eq]; simp [TcpLayerTopFrame.Part.Same, row0, TcpLayerUser.connSynTimestampOffer]))
      TcpLayerTopDataUserKept.dataUserKept
      (TcpLayerTopDataUserKept.dataUser_log_kept (tcpNameId nm) l last hent_du
        (noPending_snoc_dataUser hent_du hmatch0.no_pending_obl)) ?_
    frame_rest
    case listen_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .listen_sync
      exact fun hst => by rw [hr_state] at hst; exact False.elim (by rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hst <;> cases hst)
    case syn_recv_listen_carried =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .syn_recv_listen_carried
      exact fun hsr hop => by
        have hsr0 : row.state = .SynReceived := hr_state ▸ hsr
        have hph_snoc : phase last.agreed (proj (entries (last.log ++ [.entry ent]))) ≠ .start := by
          rw [entries_snoc_entry, proj_snoc_dataUser _ hent_du]
          show phase last.agreed last.proto ≠ .start
          rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr0]; dsimp only; decide
        have hlc : listenCarried last.agreed last'.log = listenCarried last.agreed last.log := by
          rw [hlog_eq]
          exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by dsimp only [ent] at h; cases h; rfl)
        rw [show last'.agreed = last.agreed from rfl, hlc, hr_bound, hr_ends, hto_snoc,
          awaitsAt_snoc_nonOpen (tcpNameId nm) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry ent⟩ rfl]
        exact hmatch0.syn_recv_listen_carried hsr0
          (by rw [← show row0'.opened = row.opened from by rw [hrow'_eq]]; exact hop)
    case rx_urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .rx_urgent_sync
      exact fun _ hne hnf => by
        rw [hproto_eq, hent_eq, hr_recv, hr_rcold,
            receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
        exact hmatch0.rx_urgent_sync hft (hr_state ▸ hne) (hr_recv ▸ hnf)
    case cong_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .cong_sync
      exact hsync_cong
    case ecn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .ecn_sync
      exact hsync_ecn
    case syn_unacked_no_text =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .syn_unacked_no_text
      exact fun _ _ hfw => by
        have hfw0 : row0.incarnation.state = .FinWait1 := by
          change row.state = .FinWait1
          rwa [hr_state] at hfw
        rcases hst_ok with h | h | h | h <;> rw [h] at hfw0 <;> cases hfw0
    case urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .urgent_sync
      exact fun _ => by
        rw [hent_eq, hproto_eq, urgentEndOffset_snoc_send, hr_iss]
        cases urgent with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hsc_eq, -⟩ := hurg_f rfl
          rw [show row0'.send_cold = row.send_cold from hsc_eq]
          exact hmatch0.urgent_sync hft
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hua, hurg_val⟩ := hurg_t rfl
          have hsb := (hmatch0.send_buf_bytes hft).1
          rw [hfin_none] at hsb; simp only [Nat.sub_zero] at hsb
          have hwr_eq : written (entries last.log) = (sendStream (entries last.log)).length := rfl
          have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
          have hok_tr := (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hsplit_c]; simp)
          obtain ⟨net0, _, _, htr0⟩ := hok_tr
          have hack_eq := ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
            (config := config) (key := key) htr0 hmatch0.butKarn hft (Or.inl hfin_none)
            hfw.iss_le_una (Nat.le_trans hfw.una_le_next hfw.next_le_max) (span_of_room hfw.send_room) hmax_le_buf0
          have hu64_max : U64.max = 2 ^ 64 - 1 := by simp [U64.max_def, U64.numBits]
          have hmax_us : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [UScalar.max, U64.max_def, U64.numBits]
          have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          have hmax_lt : row.send.max.val < seq.LIMIT.val := hfw.max_lt_limit
          have hbuf_le : row0'.send_buffer.len.val ≤ Usize.max / 2 :=
            Nat.le_trans hwf_sbuf'.2.1 hwf_sbuf'.1
          have husize_le : Usize.max ≤ U64.max := usize_max_le_u64_max
          have hts_sat : (if row0.send.una >= core.num.U64.saturating_add row0.send.iss 1#u64
              then row0.send.una else core.num.U64.saturating_add row0.send.iss 1#u64).val =
              textStart row := by
            have hs1 : (core.num.U64.saturating_add row0.send.iss 1#u64).val = row.send.iss.val + 1 := by
              rw [core.num.U64.saturating_add_val_eq]
              have h1v : (1#u64).val = 1 := rfl
              have hiss0 : row0.send.iss = row.send.iss := rfl
              have := hfw.iss_le_una; have := hfw.una_le_next; have := hfw.next_le_max
              rw [hmax_us, hiss0]; omega
            unfold textStart
            by_cases hge : row0.send.una >= core.num.U64.saturating_add row0.send.iss 1#u64
            · have hgev : (core.num.U64.saturating_add row0.send.iss 1#u64).val ≤ row.send.una.val := hge
              simp only [hge, ↓reduceIte]; show row.send.una.val = _; omega
            · have hltv : row.send.una.val < (core.num.U64.saturating_add row0.send.iss 1#u64).val := by
                have : ¬ (core.num.U64.saturating_add row0.send.iss 1#u64).val ≤ row.send.una.val := hge; omega
              simp only [hge, ↓reduceIte, hs1]; omega
          have hcast_len : (UScalar.cast .U64 row0'.send_buffer.len).val = row0'.send_buffer.len.val := by
            rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          have hurg_eq : row0'.send_cold.urgent.val = textStart row + row0'.send_buffer.len.val := by
            rw [hurg_val, core.num.U64.saturating_add_val_eq, hts_sat, hcast_len]
            have hts_le : textStart row ≤ row.send.max.val + 1 := by
              unfold textStart; have := hfw.iss_le_una; have := hfw.una_le_next; have := hfw.next_le_max; omega
            rw [hmax_us]; omega
          have hts_ge : row.send.iss.val + 1 ≤ textStart row := by unfold textStart; omega
          refine ⟨fun _ => by rw [hurg_eq, hwr_eq, hsb, tcpOcts_length]; omega, ?_⟩
          rw [hua, decide_eq_true_eq, hack_eq, hwr_eq, hsb, tcpOcts_length]
          omega
    case karn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .karn_sync
      exact hsync_karn
    case sent_before =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .sent_before
      exact fun _ y hy_lo hy_hi => by
        rw [hproto_eq, hr_max]
        rw [hr_ts] at hy_lo hy_hi; rw [hr_una] at hy_hi
        by_cases hold : y < textStart row + row.send_buffer.len.val
        · exact hmatch0.sent_before hft y hy_lo (by omega)
        · have hge_max : row.send.max.val ≤ y := by omega
          have hdec_f : decide (y < row.send.max.val) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [hdec_f]
          have hok := (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hsplit_c]; simp)
          obtain ⟨net0, _, _, htr0⟩ := hok
          have hv0 := htr0.2.2.2.2.1
          have hiss_or : (sndState last.agreed last.proto).iss = none ∨
              ((sndState last.agreed last.proto).una = UInt32.ofNat row.send.una.val ∧
               (sndState last.agreed last.proto).nxt = UInt32.ofNat row.send.max.val ∧
               row.send.una.val ≤ row.send.max.val ∧
               row.send.max.val - row.send.una.val ≤ 1073741826) := by
            by_cases hlt_im : row.send.iss.val < row.send.max.val
            · right
              have hss := hmatch0.snd_sync hft hlt_im
              exact ⟨hss.2.1, hss.2.2.1, by have := hfw.una_le_next; have := hfw.next_le_max; omega, (span_of_room hfw.send_room)⟩
            · left
              have heq_im : row.send.max.val = row.send.iss.val := by
                have := hfw.iss_le_una; have := hfw.una_le_next; have := hfw.next_le_max; omega
              have hos_nil := (hmatch0.unsent_syn_no_syns hft heq_im).1
              have hiss_none : ∀ p0, ourSyns p0 = [] → (sndState last.agreed p0).iss = none := by
                intro p0
                induction p0 using List.reverseRecOn with
                | nil => intro _; rfl
                | append_singleton pre ev0 ih =>
                  intro hos
                  have hos_pre : ourSyns pre = [] := by
                    unfold ourSyns txs at hos ⊢
                    rw [List.filterMap_append, List.map_append, List.filter_append] at hos
                    exact (List.append_eq_nil_iff.mp hos).1
                  have hpre_none := ih hos_pre
                  rw [sndState_snoc]; unfold sndStep
                  cases ev0 with
                  | sent tx0 =>
                    have hns : tx0.seg.isSyn = false := by
                      by_contra hs
                      have hs' : tx0.seg.isSyn = true := Bool.eq_true_of_not_eq_false hs
                      have hm : tx0.seg ∈ ourSyns (pre ++ [.sent tx0]) := by
                        unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
                        exact List.mem_append_right _ (by simp [Event.tx?, hs'])
                      rw [hos] at hm; cases hm
                    dsimp only; split_ifs with h1 h2 <;>
                      first | exact hpre_none | exact absurd h2 (by rw [hns]; decide) | (rw [hpre_none]; exact hpre_none)
                  | received _ => dsimp only; simp [hpre_none]
                  | _ => exact hpre_none
              exact hiss_none last.proto hos_nil
          exact sentBefore_false_of_ge_max hv0 hiss_or hge_max (by omega)
    case written_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .written_eq
      exact fun _ => by
        have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
        rw [hent_eq, written_snoc_send, sentNew_snoc_dataUser _ _ hent_du,
            show last'.agreed = last.agreed from rfl,
            tcpOcts_length, hr_ts, hr_max, hlen_eq, hmatch0.written_eq hft]
        omega
    case send_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .send_buf_bytes
      exact fun _ => by
        have hlen_eq : row0'.send_buffer.len.val = row.send_buffer.len.val + data.val.length := hlen'
        rw [hent_eq, sendStream_snoc_send, hr_ts, hr_iss, hr_una, hr_fin]
        obtain ⟨hs_len, hs_at⟩ := (TcpLayerTopFrame.rowMatchesInc_field hmatch0 .send_buf_bytes) hft
        refine ⟨by rw [List.length_append, tcpOcts_length, hs_len, hlen_eq]; omega, fun k hk => ?_⟩
        rw [hlen_eq] at hk
        have hpos' : 0 < ((bufLaw laws).view row0'.send_buffer.storage).length := by have := hwf_sbuf'.2.1; omega
        have hrb'_len : (ringBytes (bufLaw laws) row0'.send_buffer).length = row0'.send_buffer.len.val :=
          ringSlice_length _ _ _ hpos'
        by_cases hk0 : k < row.send_buffer.len.val
        · have hpos0 : 0 < ((bufLaw laws).view row.send_buffer.storage).length := by have := hwf0.send_ring.2.1; omega
          have hrb0_len : (ringBytes (bufLaw laws) row.send_buffer).length = row.send_buffer.len.val :=
            ringSlice_length _ _ _ hpos0
          rw [List.getElem?_append_left (by rw [hs_len]; omega), hs_at k hk0]
          congr 1
          have h1 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row0'.send_buffer hwf_sbuf' (by rw [hlen_eq]; omega)
          have h2 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row.send_buffer hwf0.send_ring hk0
          have hget : (ringBytes (bufLaw laws) row0'.send_buffer)[k]? = (ringBytes (bufLaw laws) row.send_buffer)[k]? := by
            rw [hrb', List.getElem?_append_left (by rw [hrb0_len]; exact hk0)]
          rw [← h1.2, ← h2.2,
              tcpOcts_getD _ _ (by rw [hrb0_len]; exact hk0),
              tcpOcts_getD _ _ (by rw [hrb'_len, hlen_eq]; omega),
              List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget]
        · have hge0 : row.send_buffer.len.val ≤ k := by omega
          have hdk : k - row.send_buffer.len.val < data.val.length := by omega
          have hrb0_len : (ringBytes (bufLaw laws) row.send_buffer).length = row.send_buffer.len.val := by
            by_cases hcap0 : ((bufLaw laws).view row.send_buffer.storage).length = 0
            · have := hwf0.send_ring.2.2.2 hcap0; rw [this.2]; simp [ringBytes, ringSlice, hcap0]
            · exact ringSlice_length _ _ _ (Nat.pos_of_ne_zero hcap0)
          rw [hfin_none] at hs_len ⊢
          simp only [Nat.sub_zero] at hs_len ⊢
          rw [List.getElem?_append_right (by rw [hs_len]; omega)]
          have hidx : (textStart row - (row.send.iss.val + 1) + k) -
              (sendStream (entries last.log)).length = k - row.send_buffer.len.val := by
            rw [hs_len]; omega
          rw [hidx]
          have h1 := ringByteAt_eq_of_ringBytes_getElem? (bufLaw laws) row0'.send_buffer hwf_sbuf' (by rw [hlen_eq]; omega)
          rw [← h1.2, tcpOcts_getD _ _ (by rw [hrb'_len, hlen_eq]; omega),
              List.getD_eq_getElem?_getD, hrb', List.getElem?_append_right (by rw [hrb0_len]; exact hge0),
              hrb0_len, List.getElem?_eq_getElem hdk]
          simp [tcpOcts, List.getElem?_map, List.getElem?_eq_getElem hdk]
    case recv_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .recv_buf_bytes
      exact fun _ hne => by
        rw [hent_eq, hproto_eq, hr_recv, hr_rbuf, hr_rcold, receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
        exact hmatch0.recv_buf_bytes hft (hr_state ▸ hne)
    case rx_urgent_floor =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row0' last' .rx_urgent_floor
      exact fun _ hne hnf => by
        rw [hproto_eq, hent_eq, hr_recv, hr_rcold,
            receivedStream_snoc_nonReceive _ (fun _ _ h => by dsimp only [ent] at h; cases h)]
        exact hmatch0.rx_urgent_floor hft (hr_state ▸ hne) (hr_recv ▸ hnf)
  obtain ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hot'⟩ :=
    live_dataUser_step_invs (hr_window := by rw [hrow'_eq]) (hr_answered := by rw [hrow'_eq]) (hr_rxt := by rw [hrow'_eq])
      (hr_resend := by rw [hrow'_eq]) (hr_room := .inr ⟨hft, hfin_none⟩)
      (hr_sent := by
        by_cases hc : 0 < (Slice.len data).val
        · exact .inr (hcount_owes hc)
        · exact .inl (List.length_eq_zero_iff.mp (by simp [tcpOcts] at hc ⊢; exact hc))) (hr_text := by
        by_cases hc : 0 < (Slice.len data).val
        · exact Or.inr (hcount_owes hc)
        · exact Or.inl (UScalar.eq_of_val_eq (by omega))) (hr_max_window := by rw [hrow'_eq]) (hr_ts_bytes := by rw [hrow'_eq]) (hr_ts_bytes_at := by rw [hrow'_eq])
      (hr_taken := by rw [hrow'_eq]) (hr_edge := by rw [hrow'_eq]) (hr_owner := by rw [hrow'_eq]) (hr_isn := by rw [hrow'_eq]) (hr_active := by rw [hrow'_eq]) (hr_chosen := by rw [hrow'_eq])
      (hr_ka_owed := by rw [hrow'_eq]) (hr_ka_from := by rw [hrow'_eq]) (hr_lka := by rw [hrow'_eq])
      (hr_next_rtt := by rw [hrow'_eq])
      (hr_lh := by rw [hrow'_eq])
      (hr_first := by rw [hrow'_eq]) (hr_ack_syn := fun _ => by rw [hrow'_eq])
      hrel.clock_inv hrel.host_queue hicmp hpathOk hreads hrows hnb hdue
      now now1 nm row row0' init last ent hent_du hnow1_val rfl hslot owned.1 hcl hsplit_c hmatch0
      h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da'
      h2_cnt' h2_other' hrow'_at (by rw [hrow'_eq]) (by rw [hrow'_eq])
      hr_state hr_gen hr_ends hr_bound hr_agreed (by rw [hrow'_eq]) hr_timers
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) hr_reset hr_reports
      (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact hnow_mono) (by rw [hrow'_eq]; exact hnow_le) hdef'
      hr_owes (fun x => by rw [hr_ack]; exact x)
      (fun hel => by
        have hund : TcpEffect.undelivered row0' = TcpEffect.undelivered row := by
          unfold TcpEffect.undelivered
          rw [show row0'.incarnation.send.max = row.incarnation.send.max from hr_max,
              show row0'.incarnation.send.una = row.incarnation.send.una from hr_una,
              show row0'.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff from by rw [hrow'_eq]]
        unfold IdleEligibleOrUserTimeoutActive at hel ⊢
        rw [show row0'.idle = row.idle from by rw [hrow'_eq],
            show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
            show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
            show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
            hr_state, hr_max, hr_una, hr_iss, hund,
            show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
            show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq],
            show row0'.send.window = row.send.window from by rw [hrow'_eq],
            show row0'.probe_answered = row.probe_answered from by rw [hrow'_eq],
            show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq]]
        exact hel)
      hr_iss hr_una hr_next hr_max hr_fin hr_rto
      (by
        obtain ⟨e1, e1b, e2, e3, -⟩ := hnb.idle_deadlines_exact nm.row row hslot
        refine ⟨by rw [hr_timers, show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
            show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq]]; exact e1,
          fun hka => by rw [show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]; exact e1b (by rw [← show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact hka),
          fun hoff => by rw [show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq],
            show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq],
            show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq]]; exact e2 (by rw [← show row0'.idle = row.idle from by rw [hrow'_eq]]; exact hoff),
          fun hon => ?_⟩
        obtain ⟨ek, eu⟩ := e3 (by rw [← show row0'.idle = row.idle from by rw [hrow'_eq]]; exact hon)
        refine ⟨?_, ?_⟩
        · unfold keepAliveDeadline at ek ⊢
          rw [show row0'.keep_alive_at = row.keep_alive_at from by rw [hrow'_eq], hr_state,
              show row0'.keep_alive_owed = row.keep_alive_owed from by rw [hrow'_eq],
              show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq], hr_max, hr_una,
              show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq],
              show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq], hr_rto,
              show row0'.last_keep_alive = row.last_keep_alive from by rw [hrow'_eq],
              show row0'.last_heard = row.last_heard from by rw [hrow'_eq],
              show row0'.settings.keep_alive_intvl_ms = row.settings.keep_alive_intvl_ms from by rw [hrow'_eq]]; exact ek
        · have hho_eq : TcpEffect.halfOpenPassive row0' = TcpEffect.halfOpenPassive row := by
            unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
              TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
              TcpLayerReturnsToListen.noFin
            have hs_st : row0'.incarnation.state = row.incarnation.state := hr_state
            have hs_op : row0'.incarnation.opened = row.incarnation.opened := by rw [hrow'_eq]
            have hs_fn : row0'.incarnation.send.fin = row.incarnation.send.fin := by rw [hrow'_eq]
            rw [hs_st, hs_op, hs_fn]
          have hrt_eq : row0'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions := by rw [hrow'_eq]
          have hleft_eq : TcpEffect.resendLeft row0' = TcpEffect.resendLeft row :=
            TcpEffect.resendLeft_congr hr_una (by rw [hrow'_eq]) hdef'
          have htm_eq : TcpEffect.resendUntil row0' = TcpEffect.resendUntil row :=
            TcpEffect.resendUntil_congr (by rw [hrow'_eq]) (by rw [hrow'_eq])
          have hund : TcpEffect.undelivered row0' = TcpEffect.undelivered row := by
            unfold TcpEffect.undelivered
            rw [show row0'.incarnation.send.max = row.incarnation.send.max from hr_max,
                show row0'.incarnation.send.una = row.incarnation.send.una from hr_una,
                show row0'.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff from by rw [hrow'_eq]]
          unfold userTimeoutDeadline at eu ⊢
          rw [show row0'.user_timeout_at = row.user_timeout_at from by rw [hrow'_eq], hr_state,
              show row0'.probe_answered = row.probe_answered from by rw [hrow'_eq],
              show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq],
              show row0'.send.window = row.send.window from by rw [hrow'_eq], hr_iss, hr_una, hund,
              show row0'.retrans.retry_since = row.retrans.retry_since from by rw [hrow'_eq],
              show TcpEffect.undeliveredSince row0' = TcpEffect.undeliveredSince row from by rw [hrow'_eq]; rfl,
              show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
              show row0'.probes_unanswered = row.probes_unanswered from by rw [hrow'_eq],
              show row0'.incarnation.idle_timeout_from = row.incarnation.idle_timeout_from from by rw [hrow'_eq],
              show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_rto,
              hho_eq, hrt_eq, htm_eq, hleft_eq]; exact eu)
      (by rw [show row0'.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact hnb.rtt_min_floor nm.row row hslot)
      (by rw [hlen', show row0.send_buffer.len = row.send_buffer.len from rfl]; omega)
      (fun hpos => by
        by_cases hc : 0 < (Slice.len data).val
        · exact Or.inr (hcount_owes hc)
        · left
          rw [hlen'] at hpos
          rw [hdlen] at hc
          show 0 < row.send_buffer.len.val
          omega) hcold'
      (by rw [hr_rbuf]; exact hrows.rx_shift_eq nm.row row hslot)
      (by rw [hr_rbuf])
      (by
        rw [hr_state, hr_fin, hr_recv, hr_rbuf, hr_early, hr_agreed, hr_max, hr_iss]
        exact hrows.pre_sync_clean nm.row row hslot)
      (by rw [hr_state, hr_recv]; exact hrows.est_recv_fin nm.row row hslot)
      (fun _ => by rw [hr_max, hr_ts, hr_fin, hfin_none, hlen', show row0.send_buffer.len = row.send_buffer.len from rfl]; simp; omega)
      htr_ok hmatch' (by
        refine ⟨by rw [hr_rbuf]; exact hwf0.recv_ring, hwf_sbuf',
          by rw [hr_rbuf]; exact hwf0.recv_storage,
          by rw [hscap']; exact hwf0.send_storage,
          by rw [hr_early]; exact hwf0.early_rows,
          by rw [show row0'.sacked = row.sacked from by rw [hrow'_eq]]; exact hwf0.sacked_rows,
          by
            have hsack_eq : row0'.sacked = row.sacked := by rw [hrow'_eq]
            unfold TcpLayerSackInv.SackBoardInv
            rw [hsack_eq, show row0'.incarnation.send.una = row.incarnation.send.una from hr_una,
              show row0'.incarnation.send.max = row.incarnation.send.max from hr_max]
            exact hwf0.sack_board,
          by rw [hr_early, hr_recv, hr_rbuf]; exact hwf0.early_runs,
          by rw [show row0'.ack_delay_ms = row.ack_delay_ms from by rw [hrow'_eq]]; exact hwf0.ack_delay_le,
          by rw [show row0'.challenge = row.challenge from by rw [hrow'_eq],
              show row0'.settings = row.settings from by rw [hrow'_eq]]; exact hwf0.challenge_le,
          by rw [show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq]]; exact hwf0.keep_alive_ms_ok,
          by rw [show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]; exact hwf0.user_timeout_ms_ok,
          by rw [show row0'.settings = row.settings from by rw [hrow'_eq]]; exact hwf0.keep_alive_intvl_ms_ok,
          by rw [show row0'.settings = row.settings from by rw [hrow'_eq]]; exact hwf0.keep_alive_probes_ok,
          by rw [show row0'.idle = row.idle from by rw [hrow'_eq],
                 show row0'.keep_alive_ms = row.keep_alive_ms from by rw [hrow'_eq],
                 show row0'.user_timeout_ms = row.user_timeout_ms from by rw [hrow'_eq]]
             exact hwf0.idle_off_iff,
          fun hst => by rw [hr_state] at hst; exact absurd hst hcl,
          fun hst => by rw [hr_state] at hst; exact False.elim (by rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hst <;> cases hst),
          fun _ => ⟨by rw [hr_iss]; exact hfw.iss_min,
            by rw [hr_iss, hr_una]; exact hfw.iss_le_una,
            by rw [hr_una, hr_next]; exact hfw.una_le_next,
            by rw [hr_next, hr_max]; exact hfw.next_le_max,
            by rw [hr_max]; exact hfw.max_lt_limit,
            ⟨by rw [hr_max, hr_una, hr_fin]; exact hfw.send_room.1, by
              -- SEND succeeded only below `Conn::send_past_limit`: the queue ends within its
              -- capacity of SND.UNA + 1, and `isnRoom` is at most CYCLE.
              have hlim' : row.send.una.val + ((bufLaw laws).view row.send_buffer.storage).length + 4 +
                  seq.CYCLE.val < seq.LIMIT.val := hlim_ok
              have hroom' : data.length ≤
                  ((bufLaw laws).view row.send_buffer.storage).length - row.send_buffer.len.val := hroom_ok
              have hiu : row.send.iss.val ≤ row.send.una.val := hfw.iss_le_una
              have hlc : row.send_buffer.len.val ≤ ((bufLaw laws).view row.send_buffer.storage).length :=
                hwf0.send_ring.2.1
              have hcy := isnRoom_le row0'
              unfold sendEnd textStart
              rw [hr_iss, hr_una, hr_fin, hfin_none, hlen',
                show row0.send_buffer.len = row.send_buffer.len from rfl]
              dsimp only
              omega⟩,
            by rw [show row0'.send.window = row.send.window from by rw [hrow'_eq]]; exact hfw.send_window_limit,
            by rw [show row0'.send.max_window = row.send.max_window from by rw [hrow'_eq]]; exact hfw.max_window_limit,
            by rw [hr_agreed]; exact hfw.send_shift_le,
            by rw [hr_agreed]; exact hfw.receive_shift_le,
            by rw [hr_recv]; exact receiveBounds.irs_min,
            by rw [hr_recv]; exact receiveBounds.irs_le_next,
            by rw [hr_recv]; exact receiveBounds.next_le_edge,
            by rw [hr_recv]; exact receiveBounds.window_limit,
            by rw [hr_recv, hr_agreed]; exact receiveBounds.window_fits_shift,
            by rw [hr_recv]; exact receiveBounds.edge_lt_limit,
            by rw [show row0'.rtt_config = row.rtt_config from by rw [hrow'_eq]]; exact rttBounds.config_valid,
            by rw [show row0'.rtt = row.rtt from by rw [hrow'_eq]]; exact rttBounds.estimate_bounded,
            by rw [hr_rto]; exact rttBounds.rto_min,
            by rw [hr_rto]; exact rttBounds.rto_max,
            by rw [show row0'.keep_alive_from = row.keep_alive_from from by rw [hrow'_eq], hr_now]
               exact Nat.le_trans clocks.keep_alive_from hnow_mono,
            by rw [show row0'.retrans = row.retrans from by rw [hrow'_eq], hr_now]
               exact Nat.le_trans clocks.una_since hnow_mono,
            by rw [show row0'.retrans.retry_since = row.retrans.retry_since from by rw [hrow'_eq], hr_now]
               exact Nat.le_trans clocks.retry_since hnow_mono,
            by rw [show row0'.last_heard = row.last_heard from by rw [hrow'_eq], hr_now]
               exact Nat.le_trans clocks.last_heard hnow_mono,
            by unfold TxChecksumAndMtuOk
               rw [hr_ends, show row0'.tx_base_sum = row.tx_base_sum from by rw [hrow'_eq],
                   show row0'.tx_max_len = row.tx_max_len from by rw [hrow'_eq]]
               exact ((hrows.connected hslot hft).tx_checksum_mtu),
            by rw [show row0'.congestion = row.congestion from by rw [hrow'_eq],
                   show row0'.cc = row.cc from by rw [hrow'_eq]]
               exact ((hrows.connected hslot hft).congestion_wf),
            (fun at' hfin_s => by rw [hr_fin, hfin_none] at hfin_s; cases hfin_s),
            by rw [hr_recv, hr_rbuf]; exact ((hrows.connected hslot hft).window_storage),
            by rw [show row0'.retrans = row.retrans from by rw [hrow'_eq], hr_now]
               exact ((hrows.connected hslot hft).probe_since).imp id (fun h => Nat.le_trans h hnow_mono),
            by rw [hr_gen]; exact hgen_pos⟩, by
              have kept : FlightSlotWf (runsLaw laws) row0'.flight row0'.send.iss row0'.send.una
                  row0'.send.max row.send_buffer.len := by
                rw [hrow'_eq]; exact hwf0.flight
              exact kept.una_grows (Nat.le_refl _) (by omega),
            by rw [hr_iss, hr_max, show row0'.send_cold.iw_sent = row.send_cold.iw_sent from by rw [hrow'_eq]]
               exact hwf0.initial_none, .of_four (hr_state ▸ hft),
            by rw [hr_una, hr_max, show row0'.retrans = row.retrans from by rw [hrow'_eq]]; exact hwf0.deferred_first⟩)
  obtain ⟨hkept', hat'⟩ := kept_snoc_call_send hrel.kept t nm count urgent data [] hallowed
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
      (fun _ => .of_open (by rw [hr_state]; exact hcl))
    intro old
    have hid' : slotRecordId nm.row row0' = tcpNameId nm := by
      rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (hr_gen)]; exact hrec_id
    rw [hrec_id, hsplit_c] at old
    have key : ∀ L, L = init ++ [last'] → TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) row0' L := by
      intro L hL
      subst hL
      exact old.of_snoc (row' := row0') (inc' := last')
        (fun rr => TcpLayerTopRowsInvPlusSteps.rowRecords_of_snoc_dataUser (row' := row0') (inc' := last')
          (ackSource := fun _ h => by rwa [hrow'_eq] at h)
          (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_pre h (by rw [hrow'_eq]; exact id)
            (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun _ => Or.inl hfin_none)
            (fun b => by
              rw [send_written_iw_kept _ _ (bufLaw laws) row0 row0' (Slice.len data) urgent _ hwf0.send_ring hsd0]
              exact b)
            (by rw [hrow'_eq]) (by rw [hrow'_eq]; exact fun a b => ⟨a, b⟩)
            (TcpLayerTopRowIwCount.IwLogKept.rfl _) (by rw [hrow'_eq]; exact id))
          (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (by rw [hrow'_eq]; exact id)
            (by rw [hrow'_eq]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) (by rw [hrow'_eq]; exact id))
          (rxtEq := by rw [hrow'_eq]) (fsaEq := by rw [hrow'_eq]) (advisedKept := fun _ a s => ⟨by rw [hrow'_eq] at a; exact a, by rw [hrow'_eq] at s; exact s⟩) (opened := by rw [hrow'_eq]) (persist := fun _ => by rw [hrow'_eq]) (resendEq := by rw [hrow'_eq]) (creditEq := by rw [hrow'_eq]) (limitedEq := fun h h0 => h (hlim'.symm.trans h0)) (budgetEq := by rw [hrow'_eq]) (sentEq := by rw [hrow'_eq]) (partialEq := by rw [hrow'_eq]) (cursor := fun o => TcpLayerTopRowReads.timeoutResendCursor_of_same o (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])) rr hent_du (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) (by rw [hrow'_eq])
          ⟨by rw [hrow'_eq], by rw [hrow'_eq], by rw [hrow'_eq],
           by rw [hrow'_eq], by rw [hrow'_eq], by rw [hrow'_eq],
           by rw [hrow'_eq], by rw [hrow'_eq], by rw [hrow'_eq]⟩
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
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
          (fun _ => TcpLayerTopRowReads.closingNoText_of_not_closing (by
            intro hcl; rw [hr_state] at hcl
            rcases hst_ok with h | h | h | h <;> rw [show row.state = _ from h] at hcl <;> cases hcl))
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
        (TcpLayerTopRowsInvPlusSteps.orphanDeadlineStep_dataUser hent_du hlogE rfl
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq]))
        (fun r => r.of_silent_one (by rw [hrow'_eq]) (by rw [hrow'_eq]) (by rw [hrow'_eq])
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) (fun h => by rw [hrow'_eq] at h; exact h) rfl hlogE
          (TcpLayerTopDataRfc.isDataUserEntry_event?_none hent_du))
        (expiry := fun expiry => TcpLayerTopRowsInvPlusSteps.expiry_of_dataUser expiry hent_du
          (by rw [hrow'_eq]) (by rw [hrow'_eq]) hlogE rfl)
    exact key _ (ite_eq_left hid')
  exact ⟨[ev], rfl,
    ⟨hkept', hclock', hqueue', ⟨_, hreads', hrows', hnb', hdue'⟩,
      hrel.only_logged.appendCalls (OnlyLogged.entry rfl),
      hrel.opened.appendCalls (NoOpenOrTimer.conn (by intro _ _ _ _ equal; simp [ent] at equal))⟩, hat', hot',
    _, hreads', hrows', hnb', hdue', hrecs⟩

/-- The SEND in place on a live (not CLOSED) row of the named generation, taken: the host
call records the SEND of `data` (written in the room, `hwrit`) and keeps every invariant. -/
theorem host_send_live_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (urgent : Bool) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    {now1 at_ : U64} (hnow1_val : now1.val = max (callTime now) s.clock.val)
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {s2 : Tcp M Bf Rn Rw Ow}
    (hhost : Tcp.host_call mem s now (.SendWritten nm (Slice.len data) urgent) = ok (ans, s2))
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
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own)) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt))
    (hlast_time : ∀ x ∈ entries (last.carried ++ last.own),
      x.time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hnow_mono : row.now.val ≤ at_.val) (hnow_le : at_.val ≤ now1.val)
    (hwrit : ∀ r₁, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r₁) →
      r₁.state ≠ .Closed → TcpEffect.ownsName r₁ nm.generation →
      data.val.length ≤ ((bufLaw laws).view r₁.send_buffer.storage).length - r₁.send_buffer.len.val →
      ∀ lnew : Usize, lnew.val = r₁.send_buffer.len.val + data.val.length →
        ringBytes (bufLaw laws) { r₁.send_buffer with len := lnew } =
          ringBytes (bufLaw laws) r₁.send_buffer ++ data.val)
    (hrow_s : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (hres_ok : res = .Ok () → ans = .Taken) (hres : res = .Ok ())
    (hs'_gen : s2.generation = s.generation := by first | rfl | assumption)
    (h2_ck' : s2.cookies = s.cookies := by first | rfl | assumption)
    (h2_am' : s2.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (h2_dev' : s2.device_mtu = s.device_mtu := by first | rfl | assumption) :
    ∃ ans s' es, es = TcpLayerTopRowsInvPlus.sendSteps mem s nm count urgent data
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (ans, []) ∧
      Tcp.host_call mem s now (.SendWritten nm (Slice.len data) urgent) = ok (ans, s') ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
        (h ++ [.above (.call (.SendWritten nm count urgent, data)), .up (.answer (ans, []))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
  obtain rfl := hres_ok hres
  obtain ⟨es, named, after⟩ := send_written_live_step now nm count urgent data hrel hreads hrows hnb hdue hnow1_val
    h2_clk' h2_owed' h2_start' h2_len' h2_key' h2_turn' h2_rep' h2_adv' h2_dm' h2_da' h2_cnt' h2_other' hslot
    owned hcl hsd hrow'_at hrec_id hmatch0 hgen_pos hsplit_c hlast_tr hlast_time hnow_mono hnow_le hwrit hrow_s
    hres hs'_gen h2_ck' h2_am' h2_dev'
  exact ⟨.Taken, s2, es, named, hhost, after⟩

end TcpLayerTopDataSend
