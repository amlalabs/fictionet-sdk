import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult

/-! # TcpLayerTopHandshakeArriveListenSyn: stepping Tcp.arrive for LISTEN + SYN to SYN-RECEIVED -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Part 1: Stepping `Tcp.arrive` for `Listen + SYN → SynReceived` -/

def ListenSynMssUsable {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  decoded.options.mss.any (fun m => decide (m.val + 20 ≤
    synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome))) = false

/-- `accept_syn` on a SYN whose MSS option is usable (above the Timestamps
allowance when both sides stamp, RFC 9293 section 3.7.1) agrees a positive
send MSS. -/
theorem accept_syn_send_mss_ne_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM row mss window_scale sack_permitted sg ends now = ok row')
    (usable : mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && sg.stamps.isSome))) = false) :
    row'.agreed.send_mss ≠ 0#u64 := by
  intro zero
  obtain ⟨m, decodedMss, small⟩ :=
    TcpLayerDispatch.accept_syn_zero iR iM eR eM row row' mss window_scale sack_permitted sg ends now h zero
  rw [decodedMss] at usable
  have rejected : m.val + 20 ≤ synHdrSize (row.settings.offer_timestamps && sg.stamps.isSome) := by
    rcases small with atZero | ⟨under, offer, stamp⟩
    · rw [atZero]
      cases stamps : row.settings.offer_timestamps && sg.stamps.isSome <;> decide
    · change row.settings.offer_timestamps = true at offer
      rw [offer, stamp]
      simpa [synHdrSize, fixedHeaderLen] using under
  simp [rejected] at usable

variable {M Bf Rn Rw Ow : Type}

theorem arrive_listen_syn_step {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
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
    (usableMss : ListenSynMssUsable row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ∃ (eff : U64) (ts_off : U32) (s2 : Tcp M Bf Rn Rw Ow) (row' : conn.Conn Bf Rn)
      (sg : arrive.Seg) (ends : conn.Ends),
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
      user.Conn.accept_syn
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok row' ∧
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len ∧
      s2.key = s.key ∧ s2.turn = s.turn ∧ s2.reports_owed = s.reports_owed ∧
      s2.advice_owed = s.advice_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ =
        ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      s2.generation = s.generation := by
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hs
    rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
    obtain ⟨_, _, _, h1⟩ := hslot; obtain ⟨_, _, _, h2⟩ := hs
    obtain rfl := Option.some.inj (ok_inj (h1.symm.trans h2))
    rw [hlis]; intro hc; cases hc
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel hnot_est hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, -, -, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, -, gfl, gwnd, -, -, -, gstamps⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨cs_w, -, hrows_w, hnb_w, -⟩ := hRel.witness
  obtain ⟨n_cnt, hcnt, -⟩ := hrows_w.count_ok
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', hs', hm'⟩ := hsome at_ rfl
    obtain ⟨_, _, _, hr'⟩ := hs'
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    obtain ⟨res0, hres0, hsome0, hnone0⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res0 with
    | none =>
      exfalso
      exact (hnone0 rfl at_ row ⟨n_cnt, hcnt0.trans hcnt, by
        obtain ⟨n1, hn1, hlt1, -⟩ := hslot; rw [hcnt] at hn1; obtain rfl := ok_inj hn1; exact hlt1, hrow0⟩).2 hml.1
    | some j =>
      obtain ⟨rj, hsj0, hmj⟩ := hsome0 j rfl
      have hsj : SlotSome mem s j rj := by
        obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj0
        rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
        exact ⟨n2, hn2, hj_lt, hrj⟩
      rcases hmj with hc | ⟨hlj, -⟩
      · exact False.elim (hml.2 j rj hsj hc)
      · by_cases hja : j = at_
        · subst hja; exact hres0
        · exfalso
          have hnov := hrows_w.unique_listen j at_ rj row hja hsj hslot hlj.1 hlis (hlj.2.1.trans hml.1.2.1.symm)
          have hbd1 := hlj.2.2; have hbd2 := hml.1.2.2
          cases hrb1 : rj.bound <;> cases hrb2 : row.bound <;> cases hnn : net <;>
            simp [hrb1, hrb2, hnn, bounds_overlap] at hbd1 hbd2 hnov
          all_goals (subst hbd1; simp [hbd2] at hnov)
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).listener hlis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by rw [hlis]; intro h; cases h)).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hi_eq : (if eff > row.now then ok eff else ok row.now) = ok eff := by
    split
    · rfl
    · congr 1; apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    unfold seq.reached; rw [hwk_far]; simp
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨ts_off, hts_off, -⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec s0.key ends
  obtain ⟨row', hacc_syn, hr'_st, -, -, -, -, -, -, -, -, -, -, hr'_rep, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff
  let row_ts : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by omega), hseg_hdr, gfl]; rfl
  have stampsPresent : sg.stamps.isSome = decoded.options.timestamps.isSome := by
    rw [gstamps, Option.isSome_map]
  have usableStampMss : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && sg.stamps.isSome))) = false := by
    rw [stampsPresent]
    exact usableMss
  have nonzeroMss : row'.agreed.send_mss ≠ 0#u64 :=
    accept_syn_send_mss_ne_zero _ _ _ _ row1 row' _ _ _ sg ends eff hacc_syn
      usableStampMss
  have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok (.None, row_ts) := by
    have hsp := (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff).2.2.1
      (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
      (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [hack] at this; cases this)
      (hsyn_iff.mpr hsyn)
    rw [hsp, hts_off, bind_ok, hacc_syn, bind_ok]
    simp only [nonzeroMss, ↓reduceIte]
    rfl
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row_ts
  have hrowTicked : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ =
      ok (some row1) := by
    dsimp only [s0_ticked]
    rw [hrow_b1 at_]
    simp
  have guardOpening : Tcp.listen_syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss =
      ok false := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem s0_ticked at_ row1 sg
      decoded.options.mss hrowTicked (show row1.incarnation.state = .Listen from hlis)]
    have guard := usableStampMss
    change decoded.options.mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row1.settings.offer_timestamps && sg.stamps.isSome))) = false at guard
    rw [guard, Bool.and_false]
  have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
    unfold Tcp.row_would_owe_reset
    rw [hrowTicked, bind_ok]; dsimp only
    obtain ⟨br, hbr, hbr_t, -⟩ := has_ok sg.flags arrive.RST
    rw [hbr, bind_ok]
    have hbf : br = false := by
      cases br with
      | false => rfl
      | true => have := hrst_iff.mp (by simp [hbr_t.mp rfl]); rw [hrst] at this; cases this
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, row1, hlis]
    obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
    rw [hba]
    cases ba with
    | false => rfl
    | true => exfalso; have := hack_iff.mp (by simp [hba_t.mp rfl]); rw [hack] at this; cases this
  have hrep_row_idem : (if row.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  have hadv_row_idem : row.retrans.negative_advice_owed = true → s0.advice_owed = true := by
    intro hna
    cases ha : s0.advice_owed with
    | true => rfl
    | false =>
      exfalso
      have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, ha]) at_ row hslot
      rw [hna] at this; cases this
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    have noWake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
      rw [hwk_far]
      simp
    have noTimeWait : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
      rw [htw_at_far]
      simp
    have openRow : row.state ≠ .Closed := fun closed => by rw [hlis] at closed; cases closed
    have clock : (if eff > row.now then eff else row.now) = eff := by
      split
      · rfl
      · rename_i notLater
        simp only [notLater, ↓reduceIte, ok.injEq] at hi_eq
        exact hi_eq
    have reports : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
      cases pending : row.reports.pending
      · simp
      · have idem := hrep_row_idem
        rw [pending] at idem
        have owed : true = s0.reports_owed := ok_inj idem
        simp [← owed]
    have advice : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
      cases pending : row.retrans.negative_advice_owed
      · simp
      · rw [hadv_row_idem pending]
        rfl
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec
      mem s0 at_ eff row back hmut noWake noTimeWait openRow, clock, reports, advice]
  have harr_row1 :
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce eff =
        ok (.None, row_ts) := by
    unfold arrive_row_with
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    rw [hr1_id]
    have hr1_st : row1.incarnation.state = .Listen := hlis
    rw [hr1_st]
    have same : ({ row1 with incarnation.state := .Listen } : conn.Conn Bf Rn) = row1 := by
      rw [← hr1_st]
    simp only [hends, bind_ok, same, hl_ok]
  have hrep_idem : (if row_ts.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    change (if row'.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed
    rw [hr'_rep]; exact hrep_row_idem
  obtain ⟨tos_r, htos_r⟩ : ∃ tos_r : U8,
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_ts 0#u64 0#u64 arrive.RST = ok tos_r := by
    unfold conn.Conn.tx_tos
    cases row_ts.agreed.ecn <;> simp [arrive.has, arrive.RST, arrive.SYN, arrive.ACK, lift]
  let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row_ts), reports_owed := s0.reports_owed }
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
    rw [htk_eq]
    obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
    have sameClock : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by
      rw [← hclk0_eq]
    have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_ts tos_r row_ts.hop_limit := by
      have state : row_ts.incarnation.state = .SynReceived := hr'_st
      refine ⟨?_, fun _ => ⟨htos_r, rfl⟩⟩
      intro closed
      rw [state] at closed
      rcases closed with impossible | impossible <;> cases impossible
    have result := TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws
      s0 net bytes syns ce eff eff decoded sg at_ s0_ticked row1 back2 ends false present echo
      (by rwa [sameClock]) hdec hsg (by rwa [gfl]) stamps
      (by rwa [sameClock]) (by rwa [sameClock]) hmut2 hlis hends
      (fun _ => hrwor_false) (fun _ => guardOpening)
    have reportsKeep : (row_ts.reports.pending || s0.reports_owed) = s0.reports_owed := by
      cases pending : row_ts.reports.pending with
      | false => rfl
      | true =>
        simp only [pending, ↓reduceIte] at hrep_idem
        exact (ok_inj hrep_idem)
    have taken := (result.2 (fun impossible => by cases impossible.2)
      .None row_ts tos_r row_ts.hop_limit harr_row1 marks).1 rfl
    simpa only [s2, s0_ticked, reportsKeep] using taken
  have harr := htake_arr (.Row at_) s2 htake_ok
  refine ⟨eff, ts_off, s2, row', sg, ends, heff, harr, hsg, gseq, gfl, gwnd, gstamps, hends, hel, her,
    (by cases net <;> exact hen), (by rwa [← hk0]), hacc_syn, ho0, hos0, hol0, hk0, ht0, hrep0, hadv0,
    hdm0, hda0, hclk0_eq, (hcnt_b2.trans hcnt_b1).trans hcnt0, ?_, ?_, hgen0⟩
  · dsimp only [s2]
    rw [hrow_b2 at_]
    simp [row_ts]
  · intro j different
    dsimp only [s2]
    rw [hrow_b2 j, ite_eq_right different]
    dsimp only [s0_ticked]
    rw [hrow_b1 j, ite_eq_right different]
    exact hrow0_eq j

end TcpLayerTopHandshakeArriveListenSyn
