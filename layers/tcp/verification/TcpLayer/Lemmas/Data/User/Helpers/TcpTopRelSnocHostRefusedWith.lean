import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataRfc
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUserHelpers

variable {M Bf Rn Rw Ow : Type}

/-- `tcpTopRel_snoc_hostRefused` from a named witness: the refusal keeps the
record logs, so the witness reads the grown log. -/
theorem tcpTopRel_snoc_hostRefused_with
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (now now1 : U64) (q : HostQ)
    (err : fictionet_interface_streams.tcp.TcpError) (why : CallError)
    (out' : List U8) (nm : Nat)
    (hnow1 : now1.val = max (callTime now) s.clock.val)
    (herr : tcpErrorMatches err why)
    (hask_call : ∃ c, tcpReading.above (ups h) (.call q) = .call nm c)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrows_eq : (∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) ∨
      (∃ i0 row0, SlotSome mem s i0 row0 ∧ row0.state = .Closed ∧
        (∀ i, i ≠ i0 → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i0 =
          ok (some { row0 with now := if now1 > row0.now then now1 else row0.now })))
    (hhost_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .hostRefused t (tcpReading.above (ups h) (.call q)) why
    TcpTopRel mem laws config key s' (l ++ [ev])
      (h ++ [.above (.call q), .up (.answer (.Refused err, out'))]) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs ∧
    RowsInv mem laws config key s' cs (l ++ [ev]) ∧ NotBeforeInv mem laws s' cs (l ++ [ev]) ∧
    DueInv mem laws s' cs (l ++ [ev]) := by
  intro r t ev
  have ht_eq : now1.val = t := by
    rw [hnow1, hrel.clock_inv.clock_eq]; rfl
  obtain ⟨hkept', hat'⟩ := kept_snoc_hostRefused hrel.kept now q err why out' nm herr hask_call
  have hontime' := onTime_snoc_hostRefused (receiveBytes := config.receive_bytes) (key := key) (l := l)
    now (tcpReading.above (ups h) (.call q)) why
  have hto_eq : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append]; simp [ev, toHostLog]
  have hlat' : r.latest (l ++ [ev]) = t :=
    latest_snoc_at (latest_le_clock l now) rfl
  have hslot_rel : ∀ i row', SlotSome mem s' i row' →
      SlotSome mem s i row' ∨
      (∃ row0, SlotSome mem s i row0 ∧ row0.state = .Closed ∧
        row' = { row0 with now := if now1 > row0.now then now1 else row0.now }) := by
    intro i row' hs'
    rcases hrows_eq with hall | ⟨i0, row0, hslot0, hcl0, hother, hat0⟩
    · left; obtain ⟨n, hc, hlt, hr⟩ := hs'; rw [hcnt] at hc; rw [hall i] at hr; exact ⟨n, hc, hlt, hr⟩
    · rw [slotSome_update_iff hcnt hother hat0] at hs'
      rcases hs' with ⟨rfl, rfl, _⟩ | ⟨_, hs⟩
      · right; exact ⟨row0, hslot0, hcl0, rfl⟩
      · left; exact hs
  have hslot_fwd : ∀ i row, SlotSome mem s i row →
      SlotSome mem s' i row ∨
      (row.state = .Closed ∧
        SlotSome mem s' i { row with now := if now1 > row.now then now1 else row.now }) := by
    intro i row hs
    rcases hrows_eq with hall | ⟨i0, row0, hslot0, hcl0, hother, hat0⟩
    · left; obtain ⟨n, hc, hlt, hr⟩ := hs; exact ⟨n, by rw [hcnt]; exact hc, hlt, by rw [hall i]; exact hr⟩
    · by_cases heq : i = i0
      · subst heq
        obtain ⟨n, hc, hlt, hr⟩ := hs
        obtain ⟨_, _, _, hr0⟩ := hslot0
        rw [hr0] at hr; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr)
        right; exact ⟨hcl0, n, by rw [hcnt]; exact hc, hlt, hat0⟩
      · left; obtain ⟨n, hc, hlt, hr⟩ := hs
        exact ⟨n, by rw [hcnt]; exact hc, hlt, by rw [hother i heq]; exact hr⟩
  have clockLe : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hnow1]
    exact Nat.le_max_right _ _
  have hclock'_clean : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine hrel.clock_inv.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case non_decreasing => exact hkept'.allowed.2.2.2.1
      case clock_eq => rw [hclk, ht_eq, hlat']
      case clock_lt_far => rw [hclk, hnow1]; exact hrel.clock_inv.call_max_lt_far now
      case host_time_le =>
        intro e he ta hta
        rw [hto_eq] at he
        have := hrel.clock_inv.host_time_le e he ta hta
        rw [hclk, hnow1]; omega
      case row_now_le =>
        intro i row' hs'
        rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
        · have := hrel.clock_inv.row_now_le i row' hs; rw [hclk, hnow1]; omega
        · have := hrel.clock_inv.row_now_le i row0 hs0
          rw [hclk]; dsimp only
          by_cases hgt : now1 > row0.now
          · simp [hgt]
          · have : ¬ row0.now.val < now1.val := hgt; simp [hgt]; omega
      case row_ecn_hold_clock =>
        intro i row' hs'
        rcases hslot_rel i row' hs' with hs | ⟨row0, _, closed, rfl⟩
        · exact (hrel.clock_inv.row_ecn_hold_clock i row' hs).clock_mono clockLe
        · exact EcnHoldClock.of_closed closed
      case row_fresh_isn =>
        intro i row' hs'
        rcases hslot_rel i row' hs' with hs | ⟨row0, _, closed, rfl⟩
        · exact (hrel.clock_inv.row_fresh_isn i row' hs).clock_mono clockLe
        · exact FreshIsnClock.of_closed closed
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) := by
    obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hrel.host_queue.owed_match
    obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hrel.host_queue.pending_reports_match
    refine ⟨⟨ost, owedState_snoc_hostRefused t _ why host, by rw [hlen]; exact hlen_o,
        by rw [howed, hlen, hstart]; exact hrep_o, hnod_o, ?_, ?_⟩,
      ?_, ?_, ?_, by rw [hdm, hlen]; exact hrel.host_queue.deferred_owed_imp,
      by rw [hdm]; exact hrel.host_queue.deferred_mask_bits,
      fun h0 => by rw [hda]; exact hrel.host_queue.deferred_at_far (hdm ▸ h0),
      ?_, ?_, ⟨prs, pendingReports_snoc_hostRefused t _ why hprs, hnod_p, ?_, ?_⟩⟩
    · intro nm' entry hmem
      obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hnm, hrst, hmat⟩ := hab_l nm' entry hmem
      rcases hslot_fwd i row hs with hs' | ⟨_, hs'⟩
      · exact ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
      · exact ⟨i, _, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
    · intro i row' ends seqNo tos hop ts_p ts_v ts_e hs' hrst
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hab_r i row' ends seqNo tos hop ts_p ts_v ts_e hs hrst
      · exact hab_r i row0 ends seqNo tos hop ts_p ts_v ts_e hs0 hrst
    · rintro ⟨i, row', hs', hne, hdef⟩
      rw [hdm]
      rcases hslot_rel i row' hs' with hs | ⟨row0, _, hcl0, rfl⟩
      · exact hrel.host_queue.deferred_rows_sync ⟨i, row', hs, hne, hdef⟩
      · exact absurd hcl0 hne
    · intro i row' hs' hne hdef
      rw [hda]
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact List.mem_append_left _ (hrel.host_queue.deferred_row_logged i row' hs hne hdef)
      · exact absurd hcl0 hne
    · intro i row' hs' hne hdef
      rw [hda]
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrel.host_queue.deferred_tw_live i row' hs hne hdef
      · exact absurd hcl0 hne
    · intro hrf i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrel.host_queue.reports_owed_sound (hrep ▸ hrf) i row' hs
      · exact hrel.host_queue.reports_owed_sound (hrep ▸ hrf) i row0 hs0
    · intro hadvf i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrel.host_queue.advice_owed_sound (hadv ▸ hadvf) i row' hs
      · exact hrel.host_queue.advice_owed_sound (hadv ▸ hadvf) i row0 hs0
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hpend_p i row' hs
      · exact hpend_p i row0 hs0
    · intro nm' rep
      rw [hmem_p nm' rep]
      constructor
      · rintro ⟨i, row, hs, hnm, hmem⟩
        rcases hslot_fwd i row hs with hs' | ⟨_, hs'⟩
        · exact ⟨i, row, hs', hnm, hmem⟩
        · exact ⟨i, _, hs', hnm, hmem⟩
      · rintro ⟨i, row', hs', hnm, hmem⟩
        rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
        · exact ⟨i, row', hs, hnm, hmem⟩
        · exact ⟨i, row0, hs0, hnm, hmem⟩
  have hmatch_iff : ∀ i row' inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i row') row' inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row') row' inc := by
    intro i row' inc
    constructor
    · intro hm
      exact { hm with
        in_names := by have h1 := hm.in_names; rw [hto_eq] at h1; exact h1
        listen_sync := fun hst => by
          have h1 := hm.listen_sync hst; rw [hto_eq] at h1; exact h1
        syn_recv_listen_carried := fun hst hop htw => by
          simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }
    · intro hm
      exact { hm with
        in_names := by rw [hto_eq]; exact hm.in_names
        listen_sync := fun hst => by
          have h1 := hm.listen_sync hst; rw [hto_eq]; exact h1
        syn_recv_listen_carried := fun hst hop htw => by
          simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }
  have hact_iff : ∀ i row' inc, ActiveRowInc mem laws s' cs (l ++ [ev]) i row' inc ↔
      ActiveRowInc mem laws s cs l i row' inc := by
    intro i row' inc
    constructor
    · rintro ⟨hs', hne, hgl, hm⟩
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact ⟨hs, hne, hgl, (hmatch_iff i row' inc).mp hm⟩
      · exact absurd hcl0 hne
    · rintro ⟨hs, hne, hgl, hm⟩
      rcases hslot_fwd i row' hs with hs' | ⟨hcl0, _⟩
      · exact ⟨hs', hne, hgl, (hmatch_iff i row' inc).mpr hm⟩
      · exact absurd hcl0 hne
  have howns_iff : ∀ nm' inc, ActiveRowOwns mem laws s' (l ++ [ev]) nm' inc ↔
      ActiveRowOwns mem laws s l nm' inc := by
    intro nm' inc
    constructor
    · rintro ⟨i, row', hs', hne, hnm, hm⟩
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact ⟨i, row', hs, hne, hnm,
          { hm with
            in_names := by have h1 := hm.in_names; rw [hto_eq] at h1; exact h1
            listen_sync := fun hst => by have h1 := hm.listen_sync hst; rw [hto_eq] at h1; exact h1
            syn_recv_listen_carried := fun hst hop htw => by
              simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }⟩
      · exact absurd hcl0 hne
    · rintro ⟨i, row, hs, hne, hnm, hm⟩
      rcases hslot_fwd i row hs with hs' | ⟨hcl0, _⟩
      · exact ⟨i, row, hs', hne, hnm,
          { hm with
            in_names := by rw [hto_eq]; exact hm.in_names
            listen_sync := fun hst => by have h1 := hm.listen_sync hst; rw [hto_eq]; exact h1
            syn_recv_listen_carried := fun hst hop htw => by
              simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }⟩
      · exact absurd hcl0 hne
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hto_eq]; exact hreads
  have hrows' : RowsInv mem laws config key s' cs (l ++ [ev]) := by
    refine hrows.keep (gen := hhost_gen) (fun i g hnm => by
      rw [hto_eq] at hnm
      exact hnm)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hrows.count_ok; exact ⟨n, by rw [hcnt]; exact hc, hle⟩
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.cold_mask_sound i row' hs
      · exact hrows.cold_mask_sound i row0 hs0
    · intro i row' hs' hne
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.live_no_reset i row' hs hne
      · exact absurd hcl0 hne
    · intro i row' hs' hne
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.live_no_close_report i row' hs hne
      · exact absurd hcl0 hne
    · intro i row' hs' established
      rcases hslot_rel i row' hs' with hs | ⟨row0, _, hcl0, rfl⟩
      · exact hrows.est_fin_none i row' hs established
      · change row0.state = .Established at established
        rw [hcl0] at established
        cases established
    · intro i row' hs' established
      rcases hslot_rel i row' hs' with hs | ⟨row0, _, hcl0, rfl⟩
      · exact hrows.est_recv_fin i row' hs established
      · change row0.state = .Established at established
        rw [hcl0] at established
        cases established
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.rx_shift_eq i row' hs
      · exact hrows.rx_shift_eq i row0 hs0
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.retrans_limits_wf i row' hs
      · exact hrows.retrans_limits_wf i row0 hs0
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.syn_una_iss_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.ts_offset_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.receive_shift_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.pre_sync_clean i row' hs
      · exact hrows.pre_sync_clean i row0 hs0
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.send_max_le_buf i row' hs hft
      · rw [hcl0] at hft; cases hft
    · rw [hto_eq]; exact hrows.reopen_no_syn_data
    · rw [hto_eq]; exact hrows.listen_start_clean
    · rw [hto_eq]; exact hrows.all_syns_ws
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, hcl0, rfl⟩
      · simpa only [RowSlotWf, ConnectedRowWf, LastIncMatched, hmatch_iff] using hrows.slot_wf i row' hs
      · have hwf := hrows.slot_wf i row0 hs0
        refine { hwf with
            listener := (fun hst => by change row0.state = .Listen at hst; rw [hcl0] at hst; cases hst)
            connected := (fun hft => by change HasFourTuple row0.state at hft; rw [hcl0] at hft; cases hft) }
    · intro nm' hnm inc hinc hno
      have hnm_l : nm' ∈ names (toHostLog l) := by rwa [hto_eq] at hnm
      have hno_l : ¬ ActiveRowOwns mem laws s l nm' inc := fun ho => hno ((howns_iff nm' inc).mpr ho)
      obtain ⟨hend, hunt, _⟩ := hrows.closed_inc_ended nm' hnm_l inc hinc hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclock'_clean hreads'
        (by rw [hto_eq]; exact hrows.reopen_no_syn_data)
        (by rw [hto_eq]; exact hrows.listen_start_clean) hnm hinc hend⟩
    · intro i j r1 r2 hne hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with h1 | ⟨_, _, hcl, rfl⟩
      · rcases hslot_rel j r2 hs2 with h2 | ⟨_, _, hcl, rfl⟩
        · exact hrows.unique_tcb i j r1 r2 hne h1 h2 hf1 hf2
        · rw [hcl] at hf2; cases hf2
      · rw [hcl] at hf1; cases hf1
    · intro i j r1 r2 hne hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with h1 | ⟨_, _, hcl, rfl⟩
      · rcases hslot_rel j r2 hs2 with h2 | ⟨_, _, hcl, rfl⟩
        · exact hrows.unique_listen i j r1 r2 hne h1 h2 hl1 hl2
        · rw [hcl] at hl2; cases hl2
      · rw [hcl] at hl1; cases hl1
    · intro i row' inc hact hftw
      exact hrows.reopen_saved_sync i row' inc ((hact_iff i row' inc).mp hact) hftw
  have hnb' : NotBeforeInv mem laws s' cs (l ++ [ev]) := by
    refine ⟨fun i row' inc hact => hnb.rto_floor i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact => hnb.persist_floor i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact =>
        (hnb.persist_at_una i row' inc ((hact_iff i row' inc).mp hact)).clock_mono
          (by rw [hclk, hnow1]; exact Nat.le_max_right _ _),
      fun i row' inc hact => hnb.time_wait_exact i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' hs' hne => ?_,
      fun i row' hs' hcl => ?_,
      fun i row' hs' hidle => ?_,
      fun i row' hs' => ?_,
      fun i row' hs' => ?_,
      fun i row' hs' => ?_⟩
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.time_wait_only i row' hs hne
      · exact hnb.time_wait_only i row0 hs0 hne
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.user_timeout_valid i row' hs hcl
      · exact hnb.user_timeout_valid i row0 hs0 hcl
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.idle_positive_and_eligible i row' hs hidle
      · obtain ⟨hel, t_arm, hta, hlt⟩ := hnb.idle_positive_and_eligible i row0 hs0 hidle
        refine ⟨hel, t_arm, ?_, hlt⟩
        dsimp only; by_cases hgt : now1 > row0.now
        · have : row0.now.val < now1.val := hgt; simp [hgt]; omega
        · simp [hgt]; exact hta
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.idle_deadlines_exact i row' hs
      · obtain ⟨d1, d2, d3, d4, d5⟩ := hnb.idle_deadlines_exact i row0 hs0
        refine ⟨d1, d2, d3, d4, KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl ?_⟩
        dsimp only
        by_cases hgt : now1 > row0.now <;> simp only [hgt, ↓reduceIte] <;>
          first | exact Nat.le_of_lt hgt | exact le_refl _
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.rtt_min_floor i row' hs
      · exact hnb.rtt_min_floor i row0 hs0
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.timers_wake_eq i row' hs
      · exact hnb.timers_wake_eq i row0 hs0
  have hdue' : DueInv mem laws s' cs (l ++ [ev]) := by
    have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
    refine ⟨fun i row' inc hact => hdue.owed_conn_replies i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact hss hnx => (hdue.active_open_syn_due i row' inc ((hact_iff i row' inc).mp hact) hss hnx).imp id
        (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hclk, hnow1]; omega)⟩),
      fun i row' inc idx rx hact hidx hneeds hno => ?_,
      fun i row' inc t0 hact heo => ?_,
      fun i row' inc hact hlt => (hdue.unacked_retransmit_armed i row' inc ((hact_iff i row' inc).mp hact)
        hlt).imp_right (fun h => h.imp_left (fun c => c.clock_mono clockLe)),
      fun i row' inc b hact hpw hpos => ?_,
      fun i row' inc hact hfq => ?_,
      fun i row' inc hact => hdue.fin_queued_ready i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact hft hne hpos heq => ?_,
      fun i row' hs' hrst => ?_,
      fun i row' inc hact hnp => by
        rw [hrep]; exact hdue.pending_report_pullable i row' inc ((hact_iff i row' inc).mp hact) hnp⟩
    · obtain ⟨h1, h2, h3, hor⟩ := hdue.ack_deadline_armed i row' inc idx rx ((hact_iff i row' inc).mp hact) hidx hneeds hno
      refine ⟨h1, h2, h3, ?_⟩
      rcases hor with a | ⟨b1, b2, hdef⟩ | c
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨b1, b2, hdef.imp (ackDeferredBelow_mono hsub) (fun hle => by rw [hclk, hnow1]; omega)⟩)
      · exact Or.inr (Or.inr c)
    · obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed i row' inc t0 ((hact_iff i row' inc).mp hact) heo
      refine ⟨h1, ?_⟩
      rcases hor with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (c.clock_mono clockLe))
    · obtain ⟨ha, hb⟩ := hdue.zwp_armed i row' inc b ((hact_iff i row' inc).mp hact) hpw hpos
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases ha heq with x | y | hrt_zwp | z
        · exact Or.inl x
        · exact Or.inr (Or.inl y)
        · exact Or.inr (Or.inr (Or.inl hrt_zwp))
        · exact Or.inr (Or.inr (Or.inr (z.clock_mono clockLe)))
      · rcases hb hlt with x | y | z
        · exact Or.inl x
        · exact Or.inr (Or.inl y)
        · exact Or.inr (Or.inr (z.clock_mono clockLe))
    · rcases hdue.fin_queued_progress i row' inc ((hact_iff i row' inc).mp hact) hfq with a | b | c | d
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (by rw [hclk, hnow1]; omega)))
    · rcases hdue.unsent_progress i row' inc ((hact_iff i row' inc).mp hact) hft hne hpos heq with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hdue.pending_reset_tracked i row' hs hrst
      · exact hdue.pending_reset_tracked i row0 hs0 hrst
  exact ⟨⟨hkept', hclock'_clean, hqueue', ⟨cs, hreads', hrows', hnb', hdue'⟩,
    hto_eq.symm ▸ hrel.no_wire_close, hto_eq.symm ▸ hrel.no_rtt_cleared,
    hto_eq.symm ▸ hrel.open_first⟩, hat', hontime', hreads', hrows', hnb', hdue'⟩

#print axioms tcpTopRel_snoc_hostRefused_with
end TcpLayerTopDataUserHelpers
