import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Local helpers (`recordAt_snoc_non_conn`, `latest_append_eq_clock`, `tcpRowsEquiv_trans`, `tcpTopRel_of_owed_view_eq`) -/

theorem recordAt_snoc_non_conn (cs : Nat → List (Inc Msg)) (pre : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (nm : Nat) :
    HostForm.recordAt cs (pre ++ [he]) nm = HostForm.recordAt cs pre nm := by
  simpa using recordAt_insert_non_conn cs pre [] he hnc nm

/-- A `RowMatchesInc` reads `l` only through `names`, `awaitsAt nm` and `subLog nm`. -/
private theorem rowMatchesInc_of_log_agree {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hn : names (toHostLog l') = names (toHostLog l))
    (ha : awaitsAt nm (toHostLog l') = awaitsAt nm (toHostLog l))
    (hs : subLog nm (toHostLog l') = subLog nm (toHostLog l))
    (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l' nm row inc :=
  { h with
    in_names := by rw [hn]; exact h.in_names
    listen_sync := fun hst => by rw [ha, hs]; exact h.listen_sync hst
    syn_recv_listen_carried := fun h1 h2 h3 => by
      rw [ha]; exact h.syn_recv_listen_carried h1 h2 h3 }

/-- `RowMatchesInc` is unchanged by appending an event whose host image is one non-`.conn` event. -/
theorem rowMatchesInc_snoc_non_conn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {he : HostEv Msg}
    (hthl : toHostLog l' = toHostLog l ++ [he]) (hnc : ∀ n x, he ≠ .conn n x)
    {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} :
    RowMatchesInc lwB lwE l' nm row inc ↔ RowMatchesInc lwB lwE l nm row inc := by
  have hn : names (toHostLog l') = names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have ha : awaitsAt nm (toHostLog l') = awaitsAt nm (toHostLog l) := by
    rw [hthl]; exact awaitsAt_snoc_non_conn nm _ he hnc
  have hs : subLog nm (toHostLog l') = subLog nm (toHostLog l) := by
    rw [hthl]; exact subLog_snoc_non_conn nm _ he hnc
  exact ⟨rowMatchesInc_of_log_agree hn.symm ha.symm hs.symm, rowMatchesInc_of_log_agree hn ha hs⟩

variable {M Bf Rn Rw Ow : Type}

theorem tcpTopRel_of_owed_view_eq {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hview : (owedLaw laws).view s0.owed = (owedLaw laws).view s.owed)
    (hstart : s0.owed_start = s.owed_start) (hlen : s0.owed_len = s.owed_len)
    (hkey : s0.key = s.key) (hturn : s0.turn = s.turn)
    (hrep : s0.reports_owed = s.reports_owed) (hadv : s0.advice_owed = s.advice_owed)
    (hdm : s0.deferred_mask = s.deferred_mask) (hda : s0.deferred_at = s.deferred_at)
    (hclk : s0.clock = s.clock)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hRel : TcpTopRel mem laws config key s l h)
    (hs'_gen : s0.generation = s.generation := by first | rfl | assumption) :
    TcpTopRel mem laws config key s0 l h := by
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := fun i r => by
    simp only [SlotSome, hcnt, hrow]
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s0 cs l i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun i row inc ⟨h1, h2, h3, h4⟩ =>
    ⟨(hslot_iff i row).mp h1, h2, h3, h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s0 l nm inc := fun nm inc ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, (hslot_iff i row).mpr h1, h2, h3, h4⟩
  refine
    { kept := hRel.kept
      no_wire_close := hRel.no_wire_close
      no_rtt_cleared := hRel.no_rtt_cleared
      open_first := hRel.open_first
      clock_inv := by
        refine hRel.clock_inv.frame [.owed, .rows] ?_ ?_
        · clock_same
          case clockLe => exact Nat.le_of_eq (by rw [hclk])
        · clock_rest
          case owed_cap_pos => rw [hview]; exact hRel.clock_inv.owed_cap_pos
          case owed_cap_ok => rw [hview]; exact hRel.clock_inv.owed_cap_ok
          case owed_len_le => rw [hlen, hview]; exact hRel.clock_inv.owed_len_le
          case owed_start_lt => rw [hstart, hview]; exact hRel.clock_inv.owed_start_lt
          case row_now_le =>
            intro i r hs; rw [hclk]; exact hRel.clock_inv.row_now_le i r ((hslot_iff i r).mp hs)
          case row_ecn_hold_clock =>
            intro i r hs; rw [hclk]; exact hRel.clock_inv.row_ecn_hold_clock i r ((hslot_iff i r).mp hs)
          case row_fresh_isn =>
            intro i r hs; rw [hclk]; exact hRel.clock_inv.row_fresh_isn i r ((hslot_iff i r).mp hs)
      host_queue :=
        { owed_match := by
            obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hRel.host_queue.owed_match
            exact ⟨ost, host, by rw [hlen]; exact hl,
              fun k hk => by rw [hview, hstart]; exact hg k (by rwa [← hlen]),
              hnd,
              fun nm e hm => let ⟨i, r, en, sq, ts, hp, tp, tv, te, hs, hi, hr, hm'⟩ := hab1 nm e hm
                ⟨i, r, en, sq, ts, hp, tp, tv, te, (hslot_iff i r).mpr hs, hi, hr, hm'⟩,
              fun i r en sq ts hp tp tv te hs hr =>
                hab2 i r en sq ts hp tp tv te ((hslot_iff i r).mp hs) hr⟩
          deferred_rows_sync := fun ⟨i, r, hs, hne, hcd⟩ => by
            rw [hdm]; exact hRel.host_queue.deferred_rows_sync ⟨i, r, (hslot_iff i r).mp hs, hne, hcd⟩
          deferred_row_logged := fun i r hs hne hcd => by
            rw [hda]; exact hRel.host_queue.deferred_row_logged i r ((hslot_iff i r).mp hs) hne hcd
          deferred_tw_live := fun i r hs hne hcd => by
            rw [hda]; exact hRel.host_queue.deferred_tw_live i r ((hslot_iff i r).mp hs) hne hcd
          deferred_owed_imp := by rw [hdm, hlen]; exact hRel.host_queue.deferred_owed_imp
          deferred_mask_bits := by rw [hdm]; exact hRel.host_queue.deferred_mask_bits
          deferred_at_far := by rw [hdm, hda]; exact hRel.host_queue.deferred_at_far
          reports_owed_sound := fun hf i r hs =>
            hRel.host_queue.reports_owed_sound (by rwa [← hrep]) i r ((hslot_iff i r).mp hs)
          advice_owed_sound := fun hf i r hs =>
            hRel.host_queue.advice_owed_sound (by rwa [← hadv]) i r ((hslot_iff i r).mp hs)
          pending_reports_match := by
            obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hRel.host_queue.pending_reports_match
            exact ⟨prs, hprs, hnd, fun i r hs => hi1 i r ((hslot_iff i r).mp hs),
              fun nm rep => (hi2 nm rep).trans ⟨fun ⟨i, r, hs, h2, h3⟩ => ⟨i, r, (hslot_iff i r).mpr hs, h2, h3⟩,
                fun ⟨i, r, hs, h2, h3⟩ => ⟨i, r, (hslot_iff i r).mp hs, h2, h3⟩⟩⟩ }
      witness := ⟨cs, hreads,
        (hrows.keep (gen := hs'_gen) (fun i g hg => by exact hg)
        { count_ok := by rw [hcnt]; exact hrows.count_ok
          cold_mask_sound := fun i r hs => hrows.cold_mask_sound i r ((hslot_iff i r).mp hs)
          live_no_reset := fun i r hs => hrows.live_no_reset i r ((hslot_iff i r).mp hs)
          live_no_close_report := fun i r hs => hrows.live_no_close_report i r ((hslot_iff i r).mp hs)
          est_fin_none := fun i r hs => hrows.est_fin_none i r ((hslot_iff i r).mp hs)
          est_recv_fin := fun i r hs => hrows.est_recv_fin i r ((hslot_iff i r).mp hs)
          rx_shift_eq := fun i r hs => hrows.rx_shift_eq i r ((hslot_iff i r).mp hs)
          retrans_limits_wf := fun i r hs => hrows.retrans_limits_wf i r ((hslot_iff i r).mp hs)
          syn_una_iss_sync := fun i r hs => hrows.syn_una_iss_sync i r ((hslot_iff i r).mp hs)
          ts_offset_sync := fun i r hs => hrows.ts_offset_sync i r ((hslot_iff i r).mp hs)
          receive_shift_sync := fun i r hs => hrows.receive_shift_sync i r ((hslot_iff i r).mp hs)
          pre_sync_clean := fun i r hs => hrows.pre_sync_clean i r ((hslot_iff i r).mp hs)
          send_max_le_buf := fun i r hs => hrows.send_max_le_buf i r ((hslot_iff i r).mp hs)
          listen_start_clean := hrows.listen_start_clean
          reopen_no_syn_data := hrows.reopen_no_syn_data
          all_syns_ws := hrows.all_syns_ws
          slot_wf := fun i r hs => hrows.slot_wf i r ((hslot_iff i r).mp hs)
          closed_inc_ended := fun nm hnm inc hinc hna =>
            hrows.closed_inc_ended nm hnm inc hinc (fun h => hna (hown_mpr nm inc h))
          unique_tcb := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          unique_listen := fun i j r1 r2 hne h1 h2 =>
            hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
          reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc (hact_mp i r inc ha) }),
        { rto_floor := fun i r inc ha => hnb.rto_floor i r inc (hact_mp i r inc ha)
          persist_at_una := fun i r inc ha => by
            rw [hclk]
            exact hnb.persist_at_una i r inc (hact_mp i r inc ha)
          persist_floor := fun i r inc ha => hnb.persist_floor i r inc (hact_mp i r inc ha)
          time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc (hact_mp i r inc ha)
          time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
          user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
          idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
          idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
          rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
          timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) },
        { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc (hact_mp i r inc ha)
          active_open_syn_due := fun i r inc ha => by
            rw [hclk]; exact hdue.active_open_syn_due i r inc (hact_mp i r inc ha)
          ack_deadline_armed := fun i r inc idx rx ha => by
            rw [hclk]; exact hdue.ack_deadline_armed i r inc idx rx (hact_mp i r inc ha)
          unacked_rto_armed := fun i r inc t0 ha => by
            rw [hclk]; exact hdue.unacked_rto_armed i r inc t0 (hact_mp i r inc ha)
          unacked_retransmit_armed := fun i r inc ha => by
            rw [hclk]; exact hdue.unacked_retransmit_armed i r inc (hact_mp i r inc ha)
          zwp_armed := fun i r inc b ha => by
            rw [hclk]; exact hdue.zwp_armed i r inc b (hact_mp i r inc ha)
          fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc (hact_mp i r inc ha)
          fin_queued_progress := fun i r inc ha => by
            rw [hclk]; exact hdue.fin_queued_progress i r inc (hact_mp i r inc ha)
          unsent_progress := fun i r inc ha => by
            rw [hclk]; exact hdue.unsent_progress i r inc (hact_mp i r inc ha)
          pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot_iff i r).mp hs)
          pending_report_pullable := fun i r inc ha => by
            rw [hrep]; exact hdue.pending_report_pullable i r inc (hact_mp i r inc ha) }⟩ }

/-! ## Peer-match ↔ `Lookup` socket-pair / listener alignment -/

theorem matchesPeerListen_iff_takes {B E : Type} (row : conn.Conn B E)
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hnet_of : network_of srcA dstA = ok (some net)) :
    MatchesPeerListen row net dp ↔
      row.state = .Listen ∧
      (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
        Lookup.Awaits AddressesRoutes.Address).takes
        ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩ := by
  unfold MatchesPeerListen Lookup.Awaits.takes
  cases srcA with
  | V4 a =>
    cases dstA with
    | V6 _ => simp [network_of] at hnet_of
    | V4 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hst, hlp, hbd⟩
        refine ⟨hst, by rw [hlp], ?_, fun _ h => by cases h⟩
        intro addr ha
        cases hrb : row.bound with
        | Any => rw [hrb] at ha; cases ha
        | V4 x =>
          rw [hrb] at ha hbd; subst hbd
          simp only [boundToAddr, Option.some.injEq] at ha; rw [← ha]; rfl
        | V6 _ => rw [hrb] at hbd; exact False.elim hbd
      · rintro ⟨hst, hlp, ha, -⟩
        refine ⟨hst, (TcpLayerDispatch.u16_ofNat_inj _ _).mp hlp, ?_⟩
        cases hrb : row.bound with
        | Any => trivial
        | V4 x =>
          have h1 := ha (.v4 x.bv) (by simp [boundToAddr, hrb])
          exact (TcpLayerDispatch.bv32_inj _ _).mp (AddressesRoutes.Address.v4.inj h1)
        | V6 x =>
          have h1 := ha (.v6 x.bv) (by simp [boundToAddr, hrb])
          simp [tcpToAddr] at h1
  | V6 a =>
    cases dstA with
    | V4 _ => simp [network_of] at hnet_of
    | V6 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hst, hlp, hbd⟩
        refine ⟨hst, by rw [hlp], ?_, fun _ h => by cases h⟩
        intro addr ha
        cases hrb : row.bound with
        | Any => rw [hrb] at ha; cases ha
        | V4 _ => rw [hrb] at hbd; exact False.elim hbd
        | V6 x =>
          rw [hrb] at ha hbd; subst hbd
          simp only [boundToAddr, Option.some.injEq] at ha; rw [← ha]; rfl
      · rintro ⟨hst, hlp, ha, -⟩
        refine ⟨hst, (TcpLayerDispatch.u16_ofNat_inj _ _).mp hlp, ?_⟩
        cases hrb : row.bound with
        | Any => trivial
        | V4 x =>
          have h1 := ha (.v4 x.bv) (by simp [boundToAddr, hrb])
          simp [tcpToAddr] at h1
        | V6 x =>
          have h1 := ha (.v6 x.bv) (by simp [boundToAddr, hrb])
          exact (TcpLayerDispatch.bv128_inj _ _).mp (AddressesRoutes.Address.v6.inj h1)

/-! ## Stateless reset reply construction (`WireRoundTrip.encode`) -/

theorem build_owed_reset_seg (arr : HostForm.Arriving) (net_r : TcpProtoSpec.Network)
    (item : Owed)
    (hnet : HostForm.network arr.pair = some net_r)
    (hitem_net : endsToPair item.ends = arr.pair)
    (hitem_tos : item.tos = 0#u8) (hitem_hop : item.hop_limit = none) :
    ∃ (r : TcpProtoSpec.Segment) (bs : TcpProtoSpec.Bytes),
      HostForm.ReplyOk arr (some (r, bs)) ∧
      OwedItemMatches item (.reply arr r bs) ∧
      r.header.srcPort = arr.seg.header.dstPort ∧
      r.header.dstPort = arr.seg.header.srcPort ∧
      r.header.seq = UInt32.ofNat item.seq.val ∧
      r.header.ack = UInt32.ofNat item.ack.val ∧
      r.header.flags = TcpProtoSpec.Flags.ofNat item.flags.val ∧
      r.data = [] ∧
      r.options = (if item.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat item.ts_val.val) (UInt32.ofNat item.ts_ecr.val)]
      else []) := by
  let raw : TcpProtoSpec.Segment :=
    { header :=
        { srcPort := arr.seg.header.dstPort
          dstPort := arr.seg.header.srcPort
          seq := UInt32.ofNat item.seq.val
          ack := UInt32.ofNat item.ack.val
          dataOffset := 5
          reserved := 0
          flags := TcpProtoSpec.Flags.ofNat item.flags.val
          window := 0
          checksum := 0
          urgent := 0 }
      options := if item.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat item.ts_val.val) (UInt32.ofNat item.ts_ecr.val)]
      else []
      data := [] }
  let r : TcpProtoSpec.Segment := TcpProtoSpec.WireRoundTrip.sent net_r raw
  let bs : TcpProtoSpec.Bytes := TcpProtoSpec.WireRoundTrip.encode net_r raw
  have hopt : TcpProtoSpec.WireRoundTrip.OptionsEncodable raw.options := by
    cases htp : item.ts_present with
    | false =>
      refine ⟨fun _ h => by simp [raw, htp] at h, by simp [raw, htp, TcpProtoSpec.WireRoundTrip.optionAreaOf,
        TcpProtoSpec.WireRoundTrip.optionBytes]⟩
    | true =>
      refine ⟨fun o h => by simp [raw, htp] at h; subst h; trivial,
        by simp [raw, htp, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4]⟩
  have hlen : 20 + (TcpProtoSpec.WireRoundTrip.optionAreaOf raw.options).length + raw.data.length ≤
      TcpProtoSpec.maxSegmentLen net_r := by
    cases htp : item.ts_present <;> cases net_r <;>
      simp [raw, htp, TcpProtoSpec.WireRoundTrip.optionAreaOf,
        TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
        TcpProtoSpec.WireRoundTrip.be4, TcpProtoSpec.maxSegmentLen]
  have henc : TcpProtoSpec.Encodes net_r r bs :=
    TcpProtoSpec.WireRoundTrip.encode_encodes net_r raw hopt hlen
  have hsp : arr.seg.header.dstPort = UInt16.ofNat item.ends.local_port.val :=
    (congrArg (fun p => p.localSocket.port) hitem_net).symm
  have hdp : arr.seg.header.srcPort = UInt16.ofNat item.ends.remote_port.val :=
    (congrArg (fun p => p.remoteSocket.port) hitem_net).symm
  have hsrc : (match item.ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv) = arr.destination := by
    have h1 := congrArg (fun p => p.localSocket.address) hitem_net
    cases hn : item.ends.network <;> simpa [endsToPair, HostForm.Arriving.pair, hn] using h1
  have hdst : (match item.ends.network with
      | .V4 _ r0 => AddressesRoutes.Address.v4 r0.bv
      | .V6 _ r0 => AddressesRoutes.Address.v6 r0.bv) = arr.source := by
    have h1 := congrArg (fun p => p.remoteSocket.address) hitem_net
    cases hn : item.ends.network <;> simpa [endsToPair, HostForm.Arriving.pair, hn] using h1
  have hnet_item : (match item.ends.network with
      | .V4 l r0 => TcpProtoSpec.Network.ipv4 l.bv r0.bv
      | .V6 l r0 => TcpProtoSpec.Network.ipv6 l.bv r0.bv) = net_r := by
    unfold HostForm.network HostForm.Arriving.pair at hnet
    cases hn : item.ends.network with
    | V4 l r0 =>
      rw [hn] at hsrc hdst
      rw [← hsrc, ← hdst] at hnet
      exact Option.some.inj hnet
    | V6 l r0 =>
      rw [hn] at hsrc hdst
      rw [← hsrc, ← hdst] at hnet
      exact Option.some.inj hnet
  have hrep_ok : HostForm.ReplyOk arr (some (r, bs)) := ⟨net_r, hnet, henc⟩
  have hmatch : OwedItemMatches item (.reply arr r bs) := by
    unfold OwedItemMatches
    dsimp only
    refine ⟨hsrc.symm, hdst.symm, by simp [hitem_tos], hitem_hop, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw, hsp]
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw, hdp]
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw]
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw]
    · simp [r, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, raw]
    · cases hn : item.ends.network <;> simp [hn] at hnet_item ⊢ <;> rw [hnet_item] <;> rfl
    · cases hn : item.ends.network <;> simp [hn] at hnet_item ⊢ <;> rwa [hnet_item]
  exact ⟨r, bs, hrep_ok, hmatch, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rstFormOk_of_listen_ack (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment)
    (item : Owed) (r : TcpProtoSpec.Segment)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hfa : s_in.header.flags.ack = true)
    (hitem_seq : item.seq = sg.ack) (hitem_fl : item.flags = arrive.RST)
    (hsp : r.header.srcPort = s_in.header.dstPort)
    (hdp : r.header.dstPort = s_in.header.srcPort)
    (hsq : r.header.seq = UInt32.ofNat item.seq.val)
    (hfl : r.header.flags = TcpProtoSpec.Flags.ofNat item.flags.val) :
    TcpProtoSpec.RstFormOk s_in r := by
  have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 4 := by
    rw [hfl, hitem_fl]; simp [arrive.RST]
  unfold TcpProtoSpec.RstFormOk
  refine ⟨hsp, hdp, by rw [hfl']; rfl, by rw [hfl']; rfl,
    by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
  simp only [hfa, ↓reduceIte]
  exact ⟨by rw [hfl']; rfl, by rw [hsq, hitem_seq, hack]⟩

theorem replace_listen_row_now_rel {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_a s_b : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (at_ : Usize) (eff : U64) (row : conn.Conn Bf Rn)
    (hlis : row.state = .Listen)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start) (h_ol : s_a.owed_len = s_b.owed_len)
    (h_k : s_a.key = s_b.key) (h_t : s_a.turn = s_b.turn)
    (h_rep : s_a.reports_owed = s_b.reports_owed) (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_ca : s_a.clock = eff) (h_cb : s_b.clock = eff)
    (h_cnta : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (h_cntb : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_b.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows at_ = ok (some { row with now := eff }))
    (h_rat_b : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows at_ = ok (some row))
    (hR : TcpTopRel mem laws config key s_b l' h')
    (hs'_gen : s_a.generation = s_b.generation := by first | rfl | assumption) :
    TcpTopRel mem laws config key s_a l' h' := by
  let row2 : conn.Conn Bf Rn := { row with now := eff }
  have listen2 : row2.state = .Listen := hlis
  have noPair : ¬ HasFourTuple row2.state := by rw [listen2]; exact id
  have hcnt_ab : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_b.rows := h_cnta.trans h_cntb.symm
  have hslot_cases : ∀ j r, SlotSome mem s_a j r →
      (j = at_ ∧ r = row2 ∧ SlotSome mem s_b at_ row) ∨ (j ≠ at_ ∧ SlotSome mem s_b j r) := by
    intro j r ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [h_rat_a] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hcnt_ab.symm.trans hn1, hlt1, h_rat_b⟩
    · rw [h_rne j hja] at hr1
      exact Or.inr ⟨hja, n1, hcnt_ab.symm.trans hn1, hlt1, hr1⟩
  have hslot_b_to_a : ∀ j r, SlotSome mem s_b j r →
      (j = at_ ∧ r = row ∧ SlotSome mem s_a at_ row2) ∨ (j ≠ at_ ∧ SlotSome mem s_a j r) := by
    intro j r ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [h_rat_b] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hcnt_ab.trans hn1, hlt1, h_rat_a⟩
    · rw [← h_rne j hja] at hr1
      exact Or.inr ⟨hja, n1, hcnt_ab.trans hn1, hlt1, hr1⟩
  have hrm_iff : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row2) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := fun inc =>
    ⟨fun hrm => { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => by simp [HasFourTuple, hlis] at hf },
     fun hrm => { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => False.elim (noPair hf) }⟩
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hR.witness
  have hact_to_b : ∀ j r inc, ActiveRowInc mem laws s_a cs l' j r inc →
      (j = at_ ∧ r = row2 ∧ ActiveRowInc mem laws s_b cs l' at_ row inc) ∨
      (j ≠ at_ ∧ ActiveRowInc mem laws s_b cs l' j r inc) := by
    rintro j r inc ⟨hs, hne, hlast, hrm⟩
    rcases hslot_cases j r hs with ⟨rfl, rfl, hsb⟩ | ⟨hne_j, hsb⟩
    · exact Or.inl ⟨rfl, rfl, hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
    · exact Or.inr ⟨hne_j, hsb, hne, hlast, hrm⟩
  refine
    { kept := hR.kept
      no_wire_close := hR.no_wire_close
      no_rtt_cleared := hR.no_rtt_cleared
      open_first := hR.open_first
      clock_inv := by
        refine hR.clock_inv.frame [.clock, .rows] ?_ ?_
        · clock_same
          case clockLe => exact Nat.le_of_eq (by rw [h_ca, h_cb])
        · clock_rest
          case clock_lt_far => rw [h_ca, ← h_cb]; exact hR.clock_inv.clock_lt_far
          case clock_eq => rw [h_ca, ← h_cb]; exact hR.clock_inv.clock_eq
          case row_now_le =>
            intro j r hs
            rcases hslot_cases j r hs with ⟨hja, hr2e, -⟩ | ⟨-, hsb⟩
            · subst j; subst r; rw [h_ca]
            · rw [h_ca, ← h_cb]; exact hR.clock_inv.row_now_le j r hsb
          case row_ecn_hold_clock =>
            intro j r hs four notTw hold far
            rcases hslot_cases j r hs with ⟨hja, hr2e, -⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact False.elim (noPair four)
            · rw [h_ca, ← h_cb]; exact hR.clock_inv.row_ecn_hold_clock j r hsb four notTw hold far
          case row_fresh_isn =>
            intro j r hs
            rcases hslot_cases j r hs with ⟨hja, hr2e, -⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact FreshIsnClock.of_no_four noPair
            · rw [h_ca, ← h_cb]; exact hR.clock_inv.row_fresh_isn j r hsb
      host_queue :=
        { owed_match := by
            obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hR.host_queue.owed_match
            refine ⟨ost, host, by rw [h_ol]; exact hl, fun k hk => by rw [h_o, h_os]; exact hg k (by rwa [← h_ol]), hnd, ?_, ?_⟩
            · intro nm e hm
              obtain ⟨j, r, en, sq, ts, hp, tp, tv, te, hs, hi, hr, hm'⟩ := hab1 nm e hm
              rcases hslot_b_to_a j r hs with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, en, sq, ts, hp, tp, tv, te, hsa, hi, hr, hm'⟩
              · exact ⟨j, r, en, sq, ts, hp, tp, tv, te, hsa, hi, hr, hm'⟩
            · intro j r en sq ts hp tp tv te hs hr
              rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact hab2 at_ row en sq ts hp tp tv te hsb hr
              · exact hab2 j r en sq ts hp tp tv te hsb hr
          deferred_rows_sync := fun ⟨j, r, hs, hne, hcd⟩ => by
            rw [h_dm]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_rows_sync ⟨at_, row, hsb, hne, hcd⟩
            · exact hR.host_queue.deferred_rows_sync ⟨j, r, hsb, hne, hcd⟩
          deferred_row_logged := fun j r hs hne hcd => by
            rw [h_da]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_row_logged at_ row hsb hne hcd
            · exact hR.host_queue.deferred_row_logged j r hsb hne hcd
          deferred_tw_live := fun j r hs hne hcd => by
            rw [h_da]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_tw_live at_ row hsb hne hcd
            · deferred_tw (hR.host_queue.deferred_tw_live j r hsb hne hcd)
          deferred_owed_imp := by rw [h_dm, h_ol]; exact hR.host_queue.deferred_owed_imp
          deferred_mask_bits := by rw [h_dm]; exact hR.host_queue.deferred_mask_bits
          deferred_at_far := by rw [h_dm, h_da]; exact hR.host_queue.deferred_at_far
          reports_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) at_ row hsb
            · exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) j r hsb
          advice_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.advice_owed_sound (by rwa [← h_adv]) at_ row hsb
            · exact hR.host_queue.advice_owed_sound (by rwa [← h_adv]) j r hsb
          pending_reports_match := by
            obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hR.host_queue.pending_reports_match
            refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rep => (hi2 nm rep).trans ⟨?_, ?_⟩⟩
            · rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact hi1 at_ row hsb
              · exact hi1 j r hsb
            · rintro ⟨j, r, hsb, hid, hmem⟩
              rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, hsa, hid, hmem⟩
              · exact ⟨j, r, hsa, hid, hmem⟩
            · rintro ⟨j, r, hsa, hid, hmem⟩
              rcases hslot_cases j r hsa with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact ⟨at_, row, hsb, hid, hmem⟩
              · exact ⟨j, r, hsb, hid, hmem⟩ }
      witness := ⟨cs, hreads, ?_, ?_, ?_⟩ }
  · exact
      (hrows.keep (gen := hs'_gen) (fun j g hmem => by
          exact hmem)
      { count_ok := by rw [hcnt_ab]; exact hrows.count_ok
        cold_mask_sound := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.cold_mask_sound at_ row hsb
          · exact hrows.cold_mask_sound j r hsb
        live_no_reset := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.live_no_reset at_ row hsb hne
          · exact hrows.live_no_reset j r hsb hne
        live_no_close_report := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.live_no_close_report at_ row hsb hne
          · exact hrows.live_no_close_report j r hsb hne
        est_fin_none := fun j r hs established => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.est_fin_none at_ row hsb established
          · exact hrows.est_fin_none j r hsb established
        est_recv_fin := fun j r hs established => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.est_recv_fin at_ row hsb established
          · exact hrows.est_recv_fin j r hsb established
        rx_shift_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.rx_shift_eq at_ row hsb
          · exact hrows.rx_shift_eq j r hsb
        retrans_limits_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.retrans_limits_wf at_ row hsb
          · exact hrows.retrans_limits_wf j r hsb
        syn_una_iss_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.syn_una_iss_sync at_ row hsb
          · exact hrows.syn_una_iss_sync j r hsb
        ts_offset_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.ts_offset_sync at_ row hsb
          · exact hrows.ts_offset_sync j r hsb
        receive_shift_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.receive_shift_sync at_ row hsb
          · exact hrows.receive_shift_sync j r hsb
        pre_sync_clean := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.pre_sync_clean at_ row hsb
          · exact hrows.pre_sync_clean j r hsb
        send_max_le_buf := fun j r hs hft => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, -⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact False.elim (noPair hft)
          · exact hrows.send_max_le_buf j r hsb hft
        listen_start_clean := hrows.listen_start_clean
        reopen_no_syn_data := hrows.reopen_no_syn_data
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; have hwf := hrows.slot_wf at_ row hsb
            refine { hwf with
                closed := (fun hc => by change row.state = .Closed at hc; rw [hlis] at hc; cases hc)
                listener := (fun _ => by
                    obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
                    exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩)
                connected := (fun hf => by exact False.elim (noPair hf)) }
          · exact hrows.slot_wf j r hsb
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r, hsb, hne, hid, hrm⟩ => by
            apply hna
            rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
            · subst j; subst r; exact ⟨at_, row2, hsa, hne, hid, by rw [← hid] at hrm ⊢; exact (hrm_iff inc).mpr hrm⟩
            · exact ⟨j, r, hsa, hne, hid, hrm⟩)
        unique_tcb := fun i1 i2 r1 r2 hne h1 h2 hf1 hf2 => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, -⟩ | ⟨-, hb1⟩
          · subst i1; subst r1; exact False.elim (noPair hf1)
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, -⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; exact False.elim (noPair hf2)
            · exact hrows.unique_tcb i1 i2 r1 r2 hne hb1 hb2 hf1 hf2
        unique_listen := fun i1 i2 r1 r2 hne h1 h2 hl1 hl2 hlp => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, hb1⟩ | ⟨-, hb1⟩
          · subst i1; subst r1
            rcases hslot_cases i2 r2 h2 with ⟨hja2, -, -⟩ | ⟨-, hb2⟩
            · exact absurd hja2.symm hne
            · exact hrows.unique_listen at_ i2 row r2 hne hb1 hb2 hlis hl2 hlp
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, hb2⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; exact hrows.unique_listen i1 at_ r1 row hne hb1 hb2 hl1 hlis hlp
            · exact hrows.unique_listen i1 i2 r1 r2 hne hb1 hb2 hl1 hl2 hlp
        reopen_saved_sync := fun j r inc ha hftw => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; have h0 := hrows.reopen_saved_sync at_ row inc hab hftw; rw [hlis] at h0; cases h0.1
          · exact hrows.reopen_saved_sync j r inc hab hftw })
  · exact
      { rto_floor := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; intro hne
            obtain ⟨t_arm, ht1, ht2⟩ := hnb.rto_floor at_ row inc hab hne
            have hle := hR.clock_inv.row_now_le at_ row hab.1
            exact ⟨t_arm, by dsimp only [row2]; rw [h_cb] at hle; omega, ht2⟩
          · exact hnb.rto_floor j r inc hab
        persist_at_una := fun j r inc ha => (hact_to_b j r inc ha).elim
          (fun ⟨hja, hr2e, hab⟩ => by
            subst j; subst r
            exact (hnb.persist_at_una at_ row inc hab).clock_mono
              (by simpa only [h_ca, h_cb] using Nat.le_refl eff.val))
          (fun ⟨_, hab⟩ => (hnb.persist_at_una j r inc hab).clock_mono
            (by simpa only [h_ca, h_cb] using Nat.le_refl eff.val))
        persist_floor := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; intro hne
            obtain ⟨t_arm, ht1, ht2⟩ := hnb.persist_floor at_ row inc hab hne
            have hle := hR.clock_inv.row_now_le at_ row hab.1
            exact ⟨t_arm, by dsimp only [row2]; rw [h_cb] at hle; omega, ht2⟩
          · exact hnb.persist_floor j r inc hab
        time_wait_exact := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, -⟩ | ⟨-, hab⟩
          · subst j; subst r; intro htw; change row.state = .TimeWait at htw; rw [hlis] at htw; cases htw
          · exact hnb.time_wait_exact j r inc hab
        time_wait_only := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.time_wait_only at_ row hsb hne
          · exact hnb.time_wait_only j r hsb hne
        user_timeout_valid := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.user_timeout_valid at_ row hsb hne
          · exact hnb.user_timeout_valid j r hsb hne
        idle_positive_and_eligible := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            obtain ⟨helig, t_arm, ht1, ht2⟩ := hnb.idle_positive_and_eligible at_ row hsb hne
            have hle := hR.clock_inv.row_now_le at_ row hsb
            exact ⟨helig, t_arm, by dsimp only [row2]; rw [h_cb] at hle; omega, ht2⟩
          · exact hnb.idle_positive_and_eligible j r hsb hne
        idle_deadlines_exact := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            obtain ⟨d1, d2, d3, d4, d5⟩ := hnb.idle_deadlines_exact at_ row hsb
            have hle := hR.clock_inv.row_now_le at_ row hsb
            rw [h_cb] at hle
            exact ⟨d1, d2, d3, d4,
              KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl (by dsimp only [row2]; exact hle)⟩
          · exact hnb.idle_deadlines_exact j r hsb
        rtt_min_floor := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.rtt_min_floor at_ row hsb
          · exact hnb.rtt_min_floor j r hsb
        timers_wake_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.timers_wake_eq at_ row hsb
          · exact hnb.timers_wake_eq j r hsb }
  · exact
      { owed_conn_replies := fun j r inc ha => by
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.owed_conn_replies at_ row inc hab
          · exact hdue.owed_conn_replies j r inc hab
        active_open_syn_due := fun j r inc ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.active_open_syn_due at_ row inc hab
          · exact hdue.active_open_syn_due j r inc hab
        ack_deadline_armed := fun j r inc idx rx ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.ack_deadline_armed at_ row inc idx rx hab
          · exact hdue.ack_deadline_armed j r inc idx rx hab
        unacked_rto_armed := fun j r inc t0 ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.unacked_rto_armed at_ row inc t0 hab
          · exact hdue.unacked_rto_armed j r inc t0 hab
        unacked_retransmit_armed := fun j r inc ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.unacked_retransmit_armed at_ row inc hab
          · exact hdue.unacked_retransmit_armed j r inc hab
        zwp_armed := fun j r inc b ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.zwp_armed at_ row inc b hab
          · exact hdue.zwp_armed j r inc b hab
        fin_queued_ready := fun j r inc ha => (hact_to_b j r inc ha).elim
          (fun ⟨hja, hr2e, hab⟩ => by subst j; subst r; exact hdue.fin_queued_ready at_ row inc hab)
          (fun ⟨_, hab⟩ => hdue.fin_queued_ready j r inc hab)
        fin_queued_progress := fun j r inc ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.fin_queued_progress at_ row inc hab
          · exact hdue.fin_queued_progress j r inc hab
        unsent_progress := fun j r inc ha => by
          rw [h_ca, ← h_cb]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.unsent_progress at_ row inc hab
          · exact hdue.unsent_progress j r inc hab
        pending_reset_tracked := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.pending_reset_tracked at_ row hsb
          · exact hdue.pending_reset_tracked j r hsb
        pending_report_pullable := fun j r inc ha => by
          rw [h_rep]
          rcases hact_to_b j r inc ha with ⟨hja, hr2e, hab⟩ | ⟨-, hab⟩
          · subst j; subst r; exact hdue.pending_report_pullable at_ row inc hab
          · exact hdue.pending_report_pullable j r inc hab }

end TcpLayerTopHandshakeArriveDispatch
