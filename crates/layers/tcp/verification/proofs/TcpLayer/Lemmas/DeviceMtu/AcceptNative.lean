import TcpLayer.Lemmas.DeviceMtu.Fresh
import TcpLayer.Lemmas.DeviceMtu.ListenHost
import TcpLayer.Lemmas.DeviceMtu.NumberedRow
import TcpLayer.Top.Answers.NothingToSend
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Wf
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Listen.MssUsable
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Match.AcceptSynRowMatchesIncCore
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Effect.Arrive.HandshakeWaiter

/-! Helpers for passive SYN accept under `TcpEventMtuOpenRel`:
1. `mtu_arrive_listen_syn_native`: runs native `Tcp.take_with_mtu` at any
   nonzero live device MTU `curMtu = effectiveMtu initMtu dynLog ≠ 0#u32`,
   returning `accept_syn_with_mtu` at `curMtu`, exact state frames, and
   `receive_mss = TcpEffect.deviceMss (swapNet net) curMtu`.
2. `MtuHostReads`/`MtuRowsInv` history queries (`mtu_listen_clean_of_history`,
   `mtu_inc_entries_time_le_of_host_le`, `mtu_recordAt_listen`,
   `mtu_mem_held_tcbs_iff`, `mtu_mem_held_listening_iff`).
3. `mtu_accept_syn_row_wf`, `mtu_accepted_syn_row_frame`, and
   `mtu_listen_syn_notBefore_due` for `MtuRowsInv`/`MtuNotBeforeInv`/`MtuDueInv`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopHandshakeListenSynTrace (ListenEntryOk)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpDeviceMtu

section ListenSynHelpers

variable {M Bf Rn Rw Ow : Type}

/-- Native listener SYN acceptance at any nonzero live `curMtu = effectiveMtu initMtu dynLog`:
bypasses the `device_mtu = 0` fast path directly into `take_general_with_mtu` and returns
the accepted `SynReceived` row with `receive_mss = deviceMss (swapNet net) curMtu`. -/
theorem mtu_arrive_listen_syn_native {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {initMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s dynLog h)
    (hcur_nz : effectiveMtu initMtu dynLog ≠ 0#u32)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unmapped : mapped_source net = ok false)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hfin : seg.header.flags.fin = false)
    (hrec_raw : TcpProtoSpec.Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (usableMss : ListenSynMssUsable
      (effectiveMtu initMtu dynLog) net row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    let curMtu := effectiveMtu initMtu dynLog
    ∃ (eff : U64) (ts_off : U32) (s2 : Tcp M Bf Rn Rw Ow) (row' : conn.Conn Bf Rn)
      (sg : arrive.Seg) (ends : conn.Ends) (seated : conn.Conn Bf Rn),
      eff.val = max s.clock.val (callTime now) ∧
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s2) ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      sg.seq = decoded.fields.sequence ∧
      sg.flags = decoded.fields.flags ∧
      sg.window = decoded.fields.window ∧
      sg.stamps = (decoded.options.timestamps.map fun t => (t.value, t.echo)) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      ends.local_port = decoded.fields.destination_port ∧
      ends.remote_port = decoded.fields.source_port ∧
      ends.network = swapNet net ∧
      ts_offset s.key ends = ok ts_off ∧
      user.Conn.accept_syn_with_mtu
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff curMtu = ok row' ∧
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len ∧
      s2.key = s.key ∧ s2.turn = s.turn ∧ s2.reports_owed = s.reports_owed ∧
      s2.advice_owed = s.advice_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ =
        ok (some seated) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      s2.generation = s.generation ∧ s2.cookies = s.cookies ∧
      s2.cookie_ack_mtu = s.cookie_ack_mtu ∧ s2.device_mtu = s.device_mtu ∧
      row'.agreed.send_mss ≠ 0#u64 ∧
      row'.incarnation.agreed.receive_mss = TcpEffect.deviceMss (swapNet net) curMtu ∧
      seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row' with incarnation.send_cold.ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off }
        s.key s.micros eff = ok seated := by
  let curMtu := effectiveMtu initMtu dynLog
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, -, gfl, gwnd, -, -, -, gstamps⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) hdo_le (by simpa [Slice.len_val] using h4do)
  have hmtu : s.device_mtu = curMtu := rel.clock_inv.device_mtu_eq
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rwa [gfl]
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s0 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hreach : ∀ r s', TcpLayerTakeGeneral.Found mem s0 net bytes decoded sg syns ce eff curMtu
      (Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port) r s' →
      Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, s') := by
    intro r s' found
    obtain ⟨-, b, hb, hsynb⟩ := TcpLayerListenMtu.syn_byte_of_received hrec_raw hsyn
    rw [TcpEffect.Tcp.take_with_mtu_general mem s net bytes syns ce now s.device_mtu
      (by rw [hmtu]; exact hcur_nz) (Or.inr ⟨b, hb, hsynb⟩), hmtu]
    exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept hclk hdec hsg hign_sg found)
  obtain ⟨ends, hends, hel, her, hen⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨cs_w, incMtu_w, -, hrows_w, -, hnb_w, -⟩ := rel.witness
  have ⟨_, _, _, hrow_at⟩ := hslot
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
    rw [TcpLayerTopHandshakeSpecs.find_for_congr laws.rows
      (by obtain ⟨n, hn, -⟩ := hrows_w.count_ok; exact ⟨n, hn⟩) rfl (fun _ => rfl)]
    exact hfind
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).listener hlis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (rel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hi_eq : (if eff > row.now then ok eff else ok row.now) = ok eff := by
    split
    · rfl
    · congr 1; apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    rw [hwk_far]; exact TcpLayerTier1.reached_far _
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨ts_off, hts_off, -⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec s0.key ends
  obtain ⟨row', hacc_syn, -, -, -, -, -, -, -, -, -, -, -, hr'_rep,
      -, -, -, -, -, hr'_fin, -, -, hr'_text, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff curMtu
  have hrmss : row'.incarnation.agreed.receive_mss = TcpEffect.deviceMss (swapNet net) curMtu := by
    have hacc_read := (tcp_passive_syn_accept_reads_new_device_mtu (s := s) (s' := s) (newMtu := curMtu)
      (now := now) (tcp_set_device_mtu_eq.mpr (tcp_with_device_mtu_self hmtu).symm)).2 hacc_syn
    rw [hacc_read.2, show ends.network = swapNet net by cases net <;> exact hen]
  have roomNet : (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss net curMtu).val := by
    have same : sg.stamps.isSome = decoded.options.timestamps.isSome := by rw [gstamps, Option.isSome_map]
    rw [same]; exact usableMss
  have roomEnds : (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss ends.network curMtu).val := by
    have sameNet : ends.network = swapNet net := by cases net <;> exact hen
    rw [sameNet]; revert roomNet; generalize net = n; cases n <;> exact id
  have nonzero : row'.agreed.send_mss ≠ 0#u64 :=
    TcpLayerListenMtu.accept_syn_with_mtu_ne_zero _ _ _ _ _ _ _ _ _ sg ends eff curMtu hacc_syn roomEnds
  let row_ts : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hfin_iff : ((sg.flags &&& arrive.FIN) != 0#u8) = true ↔ seg.header.flags.fin = true := by
    rw [flag_test_iff sg.flags arrive.FIN 0 (by simp [arrive.FIN_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hl_ok : listen_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff curMtu = ok (.None, row_ts) :=
    TcpLayerListenMtu.listen_with_mtu_initial_syn_of_accept _ _ _ _ hts_off
      (by
        cases net with
        | V4 _ _ => simp only [mapped_peer, hen]
        | V6 src dst => simp only [mapped_peer, hen]; simpa [mapped_source] using unmapped)
      (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
      (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [hack] at this; cases this)
      (hsyn_iff.mpr hsyn)
      (by by_contra hne; have := hfin_iff.mp (by simp [hne]); rw [hfin] at this; cases this)
      hacc_syn nonzero
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) from hrow_at] at ho_mut
  obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row_ts
  have hrowTicked : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ = ok (some row1) := by
    dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
  have slotTicked : SlotSome mem s0_ticked at_ row1 := by
    obtain ⟨n, counted, below, _⟩ := hslot
    exact ⟨n, hcnt_b1.trans counted, below, hrowTicked⟩
  have guardMtu : Tcp.syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss net curMtu = ok false :=
    TcpLayerListenMtu.syn_would_owe_reset_listen_room mem s0_ticked hrowTicked hlis sg _ net curMtu roomNet
  have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
    have noRst : (sg.flags &&& arrive.RST) = 0#u8 := by
      by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this
    have noAck : (sg.flags &&& arrive.ACK) = 0#u8 := by
      by_contra hne; have := hack_iff.mp (by simp [hne]); rw [hack] at this; cases this
    rw [TcpLayerRowWouldOweReset.listen_eq mem hrowTicked hlis noRst, noAck]; simp
  have hrep_row_idem : (if row.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso; have := rel.host_queue.reports_owed_sound hro at_ row hslot; rw [hp] at this; cases this
  have hadv_row_idem : row.retrans.negative_advice_owed = true → s0.advice_owed = true := by
    intro hna; cases ha : s0.advice_owed with
    | true => rfl
    | false =>
      exfalso; have := rel.host_queue.advice_owed_sound ha at_ row hslot; rw [hna] at this; cases this
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    have noWake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by rw [hwk_far]; simp
    have noTimeWait : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by rw [htw_at_far]; simp
    have openRow : row.state ≠ .Closed := fun closed => by rw [hlis] at closed; cases closed
    have clock : (if eff > row.now then eff else row.now) = eff := by
      split
      · rfl
      · rename_i notLater; simp only [notLater, ↓reduceIte, ok.injEq] at hi_eq; exact hi_eq
    have reports : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
      cases pending : row.reports.pending
      · simp
      · have idem := hrep_row_idem; rw [pending] at idem
        have owed : true = s0.reports_owed := ok_inj idem; simp [← owed]
    have advice : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
      cases pending : row.retrans.negative_advice_owed
      · simp
      · rw [hadv_row_idem pending]; rfl
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec
      mem s0 at_ eff row back hmut noWake noTimeWait openRow, clock, reports, advice]
  have harr_row1 :
      arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key s0.micros decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce
        (TcpEffect.rowSynOffer row1 sg) eff curMtu = ok (.None, row_ts) := by
    rw [TcpEffect.arrive_row_with_mtu_eq]
    refine TcpLayerAnswers.no_wait_answer ?_ (row := row_ts) hr'_text (.of_none hr'_fin)
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    rw [hwk_rch, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_st : row1.incarnation.state = .Listen := hlis
    rw [hr1_st]
    dsimp only
    simp only [hends, bind_ok]
    split
    · rename_i hz; exact absurd hz hcur_nz
    · exact hl_ok
  have hrep_idem : (if row_ts.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    change (if row'.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed
    rw [hr'_rep]; exact hrep_row_idem
  have waits := TcpLayerSynNumbered.accepted_waits (bufLaw laws) hacc_syn
  obtain ⟨seated, settled, sameReports, numbered⟩ := TcpLayerSynNumbered.numbered_accepted laws (t := s0_ticked)
    (row := row_ts) slotTicked hmut2 waits rfl
  let final : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some seated) }
  have owedEq : (if seated.reports.pending
      then { s0_ticked with rows := back2 (some seated), reports_owed := true }
      else { s0_ticked with rows := back2 (some seated) }) = final := by
    rw [sameReports]
    cases pending : row_ts.reports.pending
    · rfl
    · simp only [pending, ↓reduceIte] at hrep_idem ⊢
      have owed : true = s0.reports_owed := ok_inj hrep_idem
      dsimp only [final, s0_ticked]
      rw [← owed]
  have htake_ok : Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (.Row at_, final) := by
    apply hreach
    have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem s0_ticked at_ net
      decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss curMtu row1
      hrowTicked (by rw [show row1.incarnation.state = .Listen from hlis]; nofun)
    have view := (owedLaw laws).as_ref s0_ticked.owed
    have room (_ : s0_ticked.owed_len = Slice.len ((owedLaw laws).view s0_ticked.owed)) :
        Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false ∧
          Tcp.syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss net curMtu = ok false :=
      ⟨hrwor_false, guardMtu⟩
    have arrived := TcpLayerTakeGeneral.Arrive.live (mem := mem) (twOffers := TcpEffect.rowSynOffer row1 sg)
      (prevMax := none) hmut2 harr_row1
      (by rw [show row1.incarnation.state = .Listen from hlis]; exact settled) (.quiet (Or.inl rfl)) (.none rfl)
    rw [owedEq] at arrived
    exact .row hfind0 htick_take
      (TcpLayerCookieQuiet.open_cookie_listener_quiet mem hrowTicked
        (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_syn (hsyn_iff.mpr hsyn)))))
      (.taken handoff view room (.none rfl) arrived)
  exact ⟨eff, ts_off, final, row', sg, ends, seated, heff, htake_arr (.Row at_) final htake_ok, hsg, gseq, gfl, gwnd,
    gstamps, hends, hel, her, (by cases net <;> exact hen), hts_off, hacc_syn, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, numbered.update.count.trans (hcnt_b2.trans hcnt_b1), numbered.update.at_row,
    fun j diff => by
      rw [numbered.update.other j diff, hrow_b2 j, ite_eq_right diff]
      exact (hrow_b1 j).trans (ite_eq_right diff),
    rfl, rfl, rfl, rfl, nonzero, hrmss, numbered.run⟩

private theorem idle_off_of_settings_local (ka ut : U64) :
    (if (ka &&& ut) = seq.FAR then conn.Idle.Off else .On) = conn.Idle.Off ↔
      ka = seq.FAR ∧ ut = seq.FAR := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  by_cases masked : (ka &&& ut) = seq.FAR
  · simp only [masked, ↓reduceIte, true_iff]
    have hbv : ka.bv &&& ut.bv = seq.FAR.bv := congrArg UScalar.bv masked
    have hfar_bv : seq.FAR.bv = BitVec.allOnes 64 := by
      apply BitVec.eq_of_toNat_eq; simpa [BitVec.toNat_allOnes] using hfar
    rw [hfar_bv] at hbv
    have hka : ka.bv = BitVec.allOnes 64 := by
      ext i hi
      have hbit := congrArg (fun x : BitVec 64 => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hbit
      rw [hbit.1, BitVec.getElem_allOnes]
    have hut : ut.bv = BitVec.allOnes 64 := by
      ext i hi
      have hbit := congrArg (fun x : BitVec 64 => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hbit
      rw [hbit.2, BitVec.getElem_allOnes]
    exact ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat (hka.trans hfar_bv.symm)),
           UScalar.eq_of_val_eq (congrArg BitVec.toNat (hut.trans hfar_bv.symm))⟩
  · simp only [masked, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨rfl, rfl⟩; exact False.elim (masked (UScalar.eq_of_val_eq (by rw [UScalar.val_and, hfar]; decide)))

theorem mtu_accept_syn_row_wf {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {incMtu : Nat → Nat → U32} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    (hrows : MtuRowsInv mem laws config key incMtu s cs l)
    (hnb : MtuNotBeforeInv incMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sack_perm sg ends eff deviceMtu = ok row') :
    AcceptedSynRowFacts laws config row row' ends eff := by
  obtain ⟨r1, hacc1, h1_st, h1_gen, h1_ends, -, h1_now, h1_owes, -, h1_tx, -, h1_isn, h1_rst, h1_rep,
      h1_iss, h1_una, h1_nxt, h1_max, -, h1_fin, h1_sbs, h1_sbst, h1_sbl,
      h1_irs, h1_rnxt, h1_red, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, -, h1_sr, h1_sl, h1_ss, h1_rs,
      h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } mss ws sack_perm sg ends eff deviceMtu
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨acceptedFacts, _, _, keepFar, _⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } row' mss ws sack_perm sg ends eff deviceMtu hlis hacc
  obtain ⟨hcms, hrtt_v, hrtt_b, hrto_lo, hrto_hi, hcg_wf, hmw, hwnd, hed_diff, hed_lim,
      hka_fr, huna_s, hout_s, hlh, hidle_f, hka_at, hut_at, hka_ow, hprb,
      hopened, hro_eq, -, hid_eq, had_eq, hka_eq, hut_eq, _, -, -, hch_eq, -,
      -, -, hhold, -, -, -, -, -, -, hrtt_min,
      hed_sh, hed_room, hps_far, hnega_f, -, -, -, hrcfg_eq,
      -, -, -, stamped, -, -, -, _, -, -, synR2Eq, receivedShift, -⟩ := acceptedFacts
  have hwf := hrows.slot_wf at_ row hslot
  have hcl_row := hrows.rows at_ row hslot
  have hcl_rep : row.reports.close = .None := hcl_row.live_no_close_report (by rw [hlis]; intro hc; cases hc)
  have hftw_f : row.reopen.from_tw = false := by
    cases h0 : row.reopen.from_tw with
    | false => rfl
    | true =>
      obtain ⟨-, inc0, hlast0, hrm0, -⟩ := hwf.listener hlis
      have hsync := (hrows.reopen_saved_sync at_ row inc0 ⟨hslot, by rw [hlis]; simp, hlast0, hrm0⟩ h0).1
      rw [hlis] at hsync; cases hsync
  have htw_at_f : row.incarnation.tw_at_far = false :=
    (hnb.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
  have idlePolicy : row'.idle = conn.Idle.Off ↔ row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR := by
    rw [hid_eq, hka_eq, hut_eq]; exact idle_off_of_settings_local row.keep_alive_ms row.user_timeout_ms
  have keepReset : row'.reset = .None := h1_rst.trans (hcl_row.live_no_reset (by rw [hlis]; exact conn.State.noConfusion))
  have hlim : seq.CYCLE.val < seq.LIMIT.val := by simp [seq.CYCLE_eq, seq.LIMIT_eq]
  have hkad : keepAliveDeadline row' = seq.FAR.val := by unfold keepAliveDeadline; simp [h1_st]
  have hfh : row'.incarnation.retrans.first_handoff = .None := by
    match (TcpEffect.accept_syn_with_mtu_effect _ _ _ _ _ _ _ _ _ _ _ _ _).mp hacc with
    | .accepted (agree := agree) (refreshColdMask := masking) (offerSynWindow := offer) .. =>
      obtain ⟨_, mask, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
      cases Library.ok_inj (masking.symm.trans mask)
      cases (TcpEffect.offer_syn_window_effect _ _ _ _ _ _).mp offer with
      | offer _ _ _ =>
        cases (TcpEffect.agree_effect _ _ _ _ _ _ _ _ _ _ _).mp agree with
        | agreed _ _ _ _ href =>
          obtain ⟨_, mask', -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec _ _ _ _ _
          cases Library.ok_inj (href.symm.trans mask')
          rfl
  have hund : TcpEffect.undelivered row' = false :=
    TcpEffect.undelivered_none (h1_max.trans h1_una.symm) hfh
  have hutd : userTimeoutDeadline row' = seq.FAR.val := by
    unfold userTimeoutDeadline; simp [hprb, hund]
  refine ⟨hcms, h1_st, h1_gen, keepReset, h1_rep, by rw [h1_rep]; exact hcl_rep, h1_owes, h1_cd, hnega_f,
    by rw [h1_rbs]; exact hcl_row.rx_shift_eq,
    by unfold textStart; rw [h1_iss, h1_una, h1_max, h1_fin]; exact (Nat.le_max_left _ _).trans (Nat.le_add_right _ _),
    ⟨by rw [h1_rbs]; exact hwf.recv_ring.1, by rw [h1_rbl]; exact Nat.zero_le _,
      ⟨fun hp => by rw [h1_rbst]; exact hp, fun _ => ⟨by rw [h1_rbst]; rfl, by rw [h1_rbl]; rfl⟩⟩⟩,
    ⟨by rw [h1_sbs]; exact hwf.send_ring.1, by rw [h1_sbl]; exact Nat.zero_le _,
      ⟨fun hp => by rw [h1_sbst]; exact hp, fun _ => ⟨by rw [h1_sbst]; rfl, by rw [h1_sbl]; rfl⟩⟩⟩,
    by rw [h1_rbs]; exact hwf.recv_storage, by rw [h1_sbs]; exact hwf.send_storage,
    by rw [h1_er]; exact hwf.early_rows, by rw [h1_sr]; exact hwf.sacked_rows,
    runsInv_zero (runsLaw laws) row'.sacked _ _ h1_sl, runsInv_zero (runsLaw laws) row'.early _ _ h1_el,
    by rw [had_eq]; exact hwf.ack_delay_le, by rw [hch_eq]; simp [conn.ChallengeLimit.DEFAULT_eq],
    by rw [hka_eq]; exact hwf.keep_alive_ms_ok, by rw [hut_eq]; exact hwf.user_timeout_ms_ok, idlePolicy,
    ⟨by rw [h1_iss], by rw [h1_iss, h1_una], by rw [h1_una, h1_nxt], by rw [h1_nxt, h1_max],
      by rw [h1_max]; exact hlim,
      ⟨by rw [h1_una, h1_max, Nat.sub_self]; have := finRoom_le_one row'.send.fin; omega,
        by apply sendCeil_of_cycle; unfold sendEnd textStart; rw [h1_iss, h1_una, h1_sbl, h1_fin]; simp [seq.CYCLE_eq, seq.LIMIT_eq]⟩,
      hwnd, hmw, h1_ss, h1_rs, by rw [h1_irs]; exact Nat.le_add_right _ _, by rw [h1_irs, h1_rnxt]; exact Nat.le_succ _,
      h1_red, hed_diff, hed_sh, hed_lim,
      hrtt_v hcl_row.next_rtt_default, hrtt_b hcl_row.next_rtt_default,
      hrto_lo hcl_row.next_rtt_default, hrto_hi hcl_row.next_rtt_default,
      by rw [hka_fr, h1_now], by rw [huna_s, h1_now], by rw [hout_s, h1_now], by rw [hlh, h1_now],
      h1_tx, hcg_wf, (fun _ hf => by rw [h1_fin] at hf; cases hf), hed_room, Or.inl hps_far⟩,
    ⟨h1_tr, h1_tp, h1_ttw, h1_ta, hidle_f, hka_at, hut_at, hka_ow, keepFar.trans htw_at_f,
      by rw [hro_eq]; exact hftw_f, hkad, hutd, hrtt_min hcl_row.next_rtt_default,
      hrcfg_eq hcl_row.next_rtt_default, by rw [h1_tw, h1_tr, h1_ta, h1_ttw, h1_tp, hidle_f]⟩,
    by rw [synR2Eq]; exact hcl_row.retrans_limits_wf,
    by rw [receivedShift, h1_rbs, hcl_row.rx_shift_eq]; rfl,
    h1_ends, h1_now, h1_una.trans h1_iss.symm, hed_diff, h1_isn,
    h1_max.trans h1_iss.symm, h1_una.trans h1_max.symm, hopened, hhold, h1_iss, stamped⟩

theorem mtu_accepted_syn_row_frame {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {incMtu : Nat → Nat → U32} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l finalLog : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {ts_off : U32} {last : Option (Inc Msg)} {recordId : Nat}
    (hrows : MtuRowsInv mem laws config key incMtu s cs l)
    (hnb : MtuNotBeforeInv incMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok row')
    (offsetRun : ts_offset key ends = ok ts_off)
    (latest : last = some inc') :
    let finalRow := { row' with incarnation.send_cold.ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off }
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) finalLog recordId finalRow inc' →
    RowClauses laws config key finalRow ∧ RowSlotWf deviceMtu laws config last finalLog recordId finalRow := by
  intro finalRow matchedFinalRow
  have rowFacts := mtu_accept_syn_row_wf hrows hnb hslot hlis hacc
  have startIss : row'.send.iss = seq.CYCLE := by
    obtain ⟨accepted, run, _, _, _, _, _, _, _, _, _, _, _, _, iss, _⟩ :=
      TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends eff deviceMtu
    rw [hacc] at run; obtain rfl := ok_inj run
    exact iss
  obtain ⟨_, _, _, _, hgen_pos⟩ := (hrows.slot_wf at_ row hslot).listener hlis
  have offsetValue : ts_off.val = (tcpTsOffset key
      (match ends.network with
        | .V4 source destination => TcpProtoSpec.Network.ipv4 source.bv destination.bv
        | .V6 source destination => TcpProtoSpec.Network.ipv6 source.bv destination.bv)
      (UInt16.ofNat ends.local_port.val) (UInt16.ofNat ends.remote_port.val)) % 4294967296 := by
    obtain ⟨computed, evaluated, value⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec key ends
    rw [offsetRun] at evaluated; obtain rfl := ok_inj evaluated
    exact value.trans (Nat.mod_eq_of_lt (value ▸ ts_off.hBounds)).symm
  constructor
  · have sameNextRtt : finalRow.next_rtt_config = row.next_rtt_config := by
      show row'.next_rtt_config = ({ row with now := eff } : conn.Conn Bf Rn).next_rtt_config
      exact TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_next_rtt_config _ _ _ _ hacc
    exact (hrows.rows at_ row hslot).frame [.coldMask, .coldTx, .coldRx, .state, .reset,
      .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin,
      .recvNext, .recvEdge, .recvStorage, .recvLen, .r2Syn, .ends, .tsOffset,
      .receiveShift, .scaling, .earlyLen, .offerTimestamps, .activeTsOffer, .stamps]
      (by row_same)
      (by
        row_rest
        case coldMaskSound => exact rowFacts.coldMask
        case liveNoReset => exact fun _ => rowFacts.reset
        case liveNoCloseReport => exact fun _ => rowFacts.closeReport
        case estFinNone => exact fun est => by rw [rowFacts.state] at est; cases est
        case closedFinNone => exact fun closed => by rw [rowFacts.state] at closed; cases closed
        case issLt =>
          show row'.send.iss.val < _
          rw [startIss]; have := seq.CYCLE_val; omega
        case estRecvFin => exact fun est => by rw [rowFacts.state] at est; cases est
        case rxShiftEq => exact rowFacts.receiveStorageShift
        case retransLimitsWf => exact rowFacts.synR2
        case synUnaIssSync => exact fun _ => ⟨fun _ => rowFacts.una_iss, fun _ => Or.inr (Or.inl rowFacts.state)⟩
        case tsOffsetSync =>
          exact fun _ hmay => by
            have hon : row'.incarnation.agreed.stamps = .On := hmay.stamps (by
              show row'.incarnation.state ≠ .SynSent; rw [show row'.incarnation.state = .SynReceived from rowFacts.state]; nofun)
            have hoffer := TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_offer_of_stamps _ _ _ _ (bufLaw laws) hlis hacc hon
            dsimp only [finalRow]
            rw [rowFacts.ends_eq, show TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off = ts_off by
              simp [TcpLayerTopHandshakeConnSpecs.listenOffset, hoffer]]
            exact offsetValue
        case receiveShiftSync =>
          exact fun _ => by
            dsimp only [finalRow]; rw [rowFacts.state]
            cases scaling : row'.agreed.scaling <;> simpa only [scaling] using rowFacts.receiveShift
        case preSyncClean => refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> rw [rowFacts.state] at h0 <;> cases h0
        case sendMaxLeBuf => exact fun _ => rowFacts.sendWithinBuffer)
  · have noClosed : finalRow.state ≠ .Closed := fun cl => by rw [rowFacts.state] at cl; cases cl
    have noListen : finalRow.state ≠ .Listen := fun li => by rw [rowFacts.state] at li; cases li
    have hr'_set : row'.settings = row.settings :=
      (TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := eff } row' decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends eff deviceMtu hlis hacc).2.2.1
    have sending := TcpLayerListenMtu.accept_syn_with_mtu_flight (row' := row') hacc
    refine ⟨rowFacts.recvRing, rowFacts.sendRing, rowFacts.receiveCapacity, rowFacts.sendCapacity,
      rowFacts.earlyCapacity, rowFacts.sackedCapacity, rowFacts.sackBoard, rowFacts.earlyRuns,
      rowFacts.ackDelay, rowFacts.challengeBound, rowFacts.keepAliveBound, rowFacts.userTimeoutBound,
      by simpa [finalRow, hr'_set] using (hrows.slot_wf at_ row hslot).keep_alive_intvl_ms_ok,
      by simpa [finalRow, hr'_set] using (hrows.slot_wf at_ row hslot).keep_alive_probes_ok,
      rowFacts.idlePolicy, fun hcl => (noClosed hcl).elim, fun hl => (noListen hl).elim, fun _ => ?_,
      (FlightSlotWf.of_cleared (runsLaw laws) _ _ _ _ _).of_eq
        (show finalRow.flight = _ from sending.1),
      fun _ => sending.2, .of_live noClosed noListen, fun _ => rowFacts.una_max⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩ := rowFacts.liveBounds
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
      inc', latest, matchedFinalRow, by rw [rowFacts.generation]; exact hgen_pos⟩

theorem mtu_listen_syn_clock_and_queue {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {curMtu : U32}
    {s s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {ev : CallsEv Msg}
    {nm : Nat} {pair' : Lookup.Pair AddressesRoutes.Address} {rx : Rx} {more : RecvMore}
    {now eff : U64} {at_ : Usize} {row taken finalRow : conn.Conn Bf Rn} {ends : conn.Ends}
    (clk : DynamicClockInv mem laws config key cookieKey curMtu s l)
    (hq : HostQueueInv mem laws s l)
    (hslot : SlotSome mem s at_ row)
    (hrow_rst0 : row.reset = conn.Reset.None)
    (hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔ (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hrid : slotRecordId at_ finalRow = slotRecordId at_ row)
    (hrowFacts : NumberedSynRow key row taken finalRow ends eff)
    (heff : eff.val = max s.clock.val (callTime now))
    (hev_eq : ev = .host (.conn nm ⟨some pair', none, .entry (.received rx more)⟩))
    (hrx_t : rx.t = (tcpHostForm config.receive_bytes 0#u32 key (tcpCookieTags cookieKey)).clock l now)
    (finalOwed : s2.owed = s.owed) (finalOwedStart : s2.owed_start = s.owed_start)
    (finalOwedLen : s2.owed_len = s.owed_len) (finalKey : s2.key = s.key)
    (finalTurn : s2.turn = s.turn) (finalReports : s2.reports_owed = s.reports_owed)
    (finalAdvice : s2.advice_owed = s.advice_owed)
    (finalDeferred : s2.deferred_mask = s.deferred_mask) (finalDeferredAt : s2.deferred_at = s.deferred_at)
    (finalClock : s2.clock = eff)
    (finalCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (finalCookies : s2.cookies = s.cookies) (finalAckMtu : s2.cookie_ack_mtu = s.cookie_ack_mtu)
    (finalDeviceMtu : s2.device_mtu = s.device_mtu) :
    DynamicClockInv mem laws config key cookieKey curMtu s2 (l ++ [ev]) ∧
    HostQueueInv mem laws s2 (l ++ [ev]) := by
  let r := tcpHostForm config.receive_bytes 0#u32 key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have ht_eff : t = eff.val := by
    rw [heff, clk.clock_eq]
    show max (callTime now) (r.latest l) = max (r.latest l) (callTime now); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm ⟨some pair', none, .entry (.received rx more)⟩] := by
    rw [hev_eq, toHostLog_append]; rfl
  have htime_ev : ev.time = some t := by
    rw [hev_eq]; simp [CallsEv.time, HostEv.time, Ev.time, Entry.time, hrx_t, t, r]
  have hnd' : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopHandshakeSpecs.nonDecreasing_snoc_ev clk.non_decreasing htime_ev (Nat.le_max_right _ _)
  have hlat_eq : r.latest (l ++ [ev]) = t :=
    TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l ev now htime_ev
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    rw [hev_eq]; unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    rw [hev_eq]; unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have ⟨_, _, _, hrow_at⟩ := hslot
  refine ⟨?_, ?_⟩
  · refine .of_clockInv (clk.to_clockInv.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_)
    · clock_same
      case clockLe => rw [finalClock]; exact hclk_le
      case resets => exact fun before => before.append (.of_none (by rw [hev_eq]; rfl))
    · clock_rest
      case non_decreasing => exact hnd'
      case clock_eq =>
        rw [finalClock, ← ht_eff, ← hlat_eq]
        exact tcpHostForm_latest_mtu_indep ..
      case clock_lt_far => rw [finalClock, heff]; exact clk.to_clockInv.max_call_lt_far now
      case host_time_le =>
        intro e he' ta hta
        rw [finalClock]; rw [hthl, List.mem_append, List.mem_singleton] at he'
        rcases he' with hmem | rfl
        · exact Nat.le_trans (clk.host_time_le e hmem ta hta) hclk_le
        · simp only [HostEv.time, Ev.time, Entry.time, hrx_t, Option.some.injEq] at hta
          rw [← hta]; exact Nat.le_of_eq ht_eff
      case row_now_le =>
        intro j rj hsj; rw [finalClock]
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj0⟩
        · rw [hrowFacts.now_eq]
        · exact Nat.le_trans (clk.row_now_le j rj hsj0) hclk_le
      case row_ecn_hold_clock =>
        intro j rj hsj; rw [finalClock]
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj0⟩
        · exact .of_free hrowFacts.ecnHoldOff
        · exact (clk.row_ecn_hold_clock j rj hsj0).clock_mono hclk_le
      case row_fresh_isn =>
        intro j rj hsj; rw [finalClock]
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj0⟩
        · exact hrowFacts.fresh
        · exact (clk.row_fresh_isn j rj hsj0).clock_mono hclk_le
  · exact
      { owed_match := by
          obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hq.owed_match
          refine ⟨ost, by rw [howed_eq]; exact h1, by rw [finalOwedLen]; exact h2,
            fun k hk => by rw [finalOwed, finalOwedStart]; exact h3 k (by rwa [← finalOwedLen]),
            h4, fun nm1 en1 hmem => ?_, fun j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst' => ?_⟩
          · obtain ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', hsj, hid, hrst', hmat⟩ := h5 nm1 en1 hmem
            have hja : j ≠ at_ := by
              intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_at] at hr2
              obtain rfl := Option.some.inj (ok_inj hr2); rw [hrow_rst0] at hrst'; cases hrst'
            exact ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', (hslot2_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst', hmat⟩
          · rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hrowFacts.reset] at hrst'; cases hrst'
            · exact h6 j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
        deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
          rw [finalDeferred]
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact False.elim (hcd hrowFacts.notDeferred)
          · exact hq.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
        deferred_row_logged := fun j rj hsj hne hcd => by
          rw [finalDeferredAt]
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact False.elim (hcd hrowFacts.notDeferred)
          · exact List.mem_append_left _ (hq.deferred_row_logged j rj hsj hne hcd)
        deferred_timers := fun j rj hsj hne hcd => by
          rw [finalDeferredAt]
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact False.elim (hcd hrowFacts.notDeferred)
          · deferred_tw (hq.deferred_timers j rj hsj hne hcd)
        deferred_owed_imp := fun hne => by
          rw [finalOwedLen, finalDeferredAt]
          exact hq.deferred_owed_imp (by rwa [← finalDeferred])
        deferred_mask_bits := by rw [finalDeferred]; exact hq.deferred_mask_bits
        deferred_at_far := fun hz => by rw [finalDeferredAt]; exact hq.deferred_at_far (by rwa [← finalDeferred])
        reports_owed_sound := fun hf j rj hsj => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hrowFacts.reports]
            exact hq.reports_owed_sound (by rwa [← finalReports]) at_ row hslot
          · exact hq.reports_owed_sound (by rwa [← finalReports]) j rj hsj
        advice_owed_sound := fun hf j rj hsj => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hrowFacts.noAdvice
          · exact hq.advice_owed_sound (by rwa [← finalAdvice]) j rj hsj
        pending_reports_match := by
          obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hq.pending_reports_match
          have hrowPend_eq : rowPendingReports finalRow = rowPendingReports row := by
            unfold rowPendingReports; rw [hrowFacts.reports]
          refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
          · rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hrowFacts.reports, hrowPend_eq]; exact h2 at_ row hslot
            · exact h2 j rj hsj
          · rw [h3 nm1 r1]; constructor
            · rintro ⟨j, rj, hsj, hid, hrp⟩
              by_cases hja : j = at_
              · subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_at] at hr2
                obtain rfl := Option.some.inj (ok_inj hr2)
                exact ⟨at_, finalRow, (hslot2_cases at_ finalRow).mpr (Or.inl ⟨rfl, rfl⟩),
                  hrid.trans hid, hrowPend_eq.symm ▸ hrp⟩
              · exact ⟨j, rj, (hslot2_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
            · rintro ⟨j, rj, hsj, hid, hrp⟩
              rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact ⟨at_, row, hslot, hrid.symm.trans hid, hrowPend_eq ▸ hrp⟩
              · exact ⟨j, rj, hsj, hid, hrp⟩ }

end ListenSynHelpers

end TcpDeviceMtu
