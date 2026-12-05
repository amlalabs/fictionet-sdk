import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeRowSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- The witness half of `tcpTopRel_of_rowsEquiv`: a row-equivalent host keeps
`RowsInv`, `NotBeforeInv` and `DueInv` at the same witness `cs`. -/
theorem witness_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (heq : TcpRowsEquiv mem s0 s)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    RowsInv mem laws config key s0 cs l ∧ NotBeforeInv mem laws s0 cs l ∧
      DueInv mem laws s0 cs l := by
  obtain ⟨-, -, -, -, -, -, -, hrep, -, -, -, hclk, hcnt, hrow, hgen⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  have hown_iff : ∀ nm inc, ActiveRowOwns mem laws s0 l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; simp only [ActiveRowOwns, hslot_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact
      (hrows.keep (gen := hgen) (fun i g hg => by exact hg)
      { count_ok := by
          obtain ⟨n, h1, h2⟩ := hrows.count_ok
          exact ⟨n, hcnt.trans h1, h2⟩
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
        reopen_no_syn_data := hrows.reopen_no_syn_data
        listen_start_clean := hrows.listen_start_clean
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun i r hs => hrows.slot_wf i r ((hslot_iff i r).mp hs)
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun h => hna ((hown_iff nm inc).mpr h))
        unique_tcb := fun i j r1 r2 hne hs1 hs2 =>
          hrows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
        unique_listen := fun i j r1 r2 hne hs1 hs2 =>
          hrows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp hs1) ((hslot_iff j r2).mp hs2)
        reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc ((hact_iff i r inc).mp ha) })
  · exact
      { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hact_iff i r inc).mp ha)
        persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hact_iff i r inc).mp ha)
        persist_at_una := fun i r inc ha => by
          rw [hclk]
          exact hnb.persist_at_una i r inc ((hact_iff i r inc).mp ha)
        time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hact_iff i r inc).mp ha)
        time_wait_only := fun i r hs => hnb.time_wait_only i r ((hslot_iff i r).mp hs)
        user_timeout_valid := fun i r hs => hnb.user_timeout_valid i r ((hslot_iff i r).mp hs)
        idle_positive_and_eligible := fun i r hs => hnb.idle_positive_and_eligible i r ((hslot_iff i r).mp hs)
        idle_deadlines_exact := fun i r hs => hnb.idle_deadlines_exact i r ((hslot_iff i r).mp hs)
        rtt_min_floor := fun i r hs => hnb.rtt_min_floor i r ((hslot_iff i r).mp hs)
        timers_wake_eq := fun i r hs => hnb.timers_wake_eq i r ((hslot_iff i r).mp hs) }
  · exact
      { owed_conn_replies := fun i r inc ha => hdue.owed_conn_replies i r inc ((hact_iff i r inc).mp ha)
        active_open_syn_due := fun i r inc ha => by
          rw [hclk]; exact hdue.active_open_syn_due i r inc ((hact_iff i r inc).mp ha)
        ack_deadline_armed := fun i r inc idx rx ha => by rw [hclk]; exact hdue.ack_deadline_armed i r inc idx rx ((hact_iff i r inc).mp ha)
        unacked_rto_armed := fun i r inc t0 ha => by rw [hclk]; exact hdue.unacked_rto_armed i r inc t0 ((hact_iff i r inc).mp ha)
        unacked_retransmit_armed := fun i r inc ha => by rw [hclk]; exact hdue.unacked_retransmit_armed i r inc ((hact_iff i r inc).mp ha)
        zwp_armed := fun i r inc b ha => by rw [hclk]; exact hdue.zwp_armed i r inc b ((hact_iff i r inc).mp ha)
        fin_queued_progress := fun i r inc ha => by rw [hclk]; exact hdue.fin_queued_progress i r inc ((hact_iff i r inc).mp ha)
        fin_queued_ready := fun i r inc ha => hdue.fin_queued_ready i r inc ((hact_iff i r inc).mp ha)
        unsent_progress := fun i r inc ha => by rw [hclk]; exact hdue.unsent_progress i r inc ((hact_iff i r inc).mp ha)
        pending_reset_tracked := fun i r hs => hdue.pending_reset_tracked i r ((hslot_iff i r).mp hs)
        pending_report_pullable := fun i r inc ha hnp => by
          rw [hrep]; exact hdue.pending_report_pullable i r inc ((hact_iff i r inc).mp ha) hnp }

theorem tcpTopRel_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (heq : TcpRowsEquiv mem s0 s)
    (hRel : TcpTopRel mem laws config key s l h) :
    TcpTopRel mem laws config key s0 l h := by
  have heq0 := heq
  obtain ⟨ho, hos, hol, hk, ht, hp, hb, hrep, hadv, hdm, hda, hclk, hcnt, hrow, _⟩ := heq
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  refine
    { kept := hRel.kept
      no_wire_close := hRel.no_wire_close
      no_rtt_cleared := hRel.no_rtt_cleared
      open_first := hRel.open_first
      clock_inv := by
        refine hRel.clock_inv.frame [.rows] ?_ ?_
        · clock_same
          case clockLe => exact Nat.le_of_eq (by rw [hclk])
        · clock_rest
          case row_now_le =>
            intro i r hs; rw [hclk]; exact hRel.clock_inv.row_now_le i r ((hslot_iff i r).mp hs)
          case row_ecn_hold_clock =>
            intro i r hs; rw [hclk]; exact hRel.clock_inv.row_ecn_hold_clock i r ((hslot_iff i r).mp hs)
          case row_fresh_isn =>
            intro i r hs; rw [hclk]; exact hRel.clock_inv.row_fresh_isn i r ((hslot_iff i r).mp hs)
      host_queue :=
        { owed_match := by
            obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
            exact ⟨ost, h1, by rw [hol]; exact h2,
              fun k hk => by rw [ho, hos]; exact h3 k (by rwa [← hol]),
              h4,
              fun nm entry hmem => by
                obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, rest⟩ := h5 nm entry hmem
                exact ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, (hslot_iff i row).mpr hs, rest⟩,
              fun i row ends seqNo tos hop ts_p ts_v ts_e hs hr =>
                h6 i row ends seqNo tos hop ts_p ts_v ts_e ((hslot_iff i row).mp hs) hr⟩
          deferred_rows_sync := fun ⟨i, r, hs, hr⟩ => by
            rw [hdm]; exact hRel.host_queue.deferred_rows_sync ⟨i, r, (hslot_iff i r).mp hs, hr⟩
          deferred_row_logged := fun i r hs hne hcm => by
            rw [hda]; exact hRel.host_queue.deferred_row_logged i r ((hslot_iff i r).mp hs) hne hcm
          deferred_tw_live := fun i r hs hne hcm => by
            rw [hda]; exact hRel.host_queue.deferred_tw_live i r ((hslot_iff i r).mp hs) hne hcm
          deferred_owed_imp := fun hne => by
            rw [hol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hdm])
          deferred_mask_bits := by rw [hdm]; exact hRel.host_queue.deferred_mask_bits
          deferred_at_far := fun hz => by
            rw [hda]; exact hRel.host_queue.deferred_at_far (by rwa [← hdm])
          reports_owed_sound := fun hf i r hs =>
            hRel.host_queue.reports_owed_sound (by rwa [← hrep]) i r ((hslot_iff i r).mp hs)
          advice_owed_sound := fun hf i r hs =>
            hRel.host_queue.advice_owed_sound (by rwa [← hadv]) i r ((hslot_iff i r).mp hs)
          pending_reports_match := by
            obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
            refine ⟨prs, h1, hnd_p, fun i r hs => h2 i r ((hslot_iff i r).mp hs), fun nm r => ?_⟩
            rw [h3 nm r]
            exact ⟨fun ⟨i, row, hs, rest⟩ => ⟨i, row, (hslot_iff i row).mpr hs, rest⟩,
                   fun ⟨i, row, hs, rest⟩ => ⟨i, row, (hslot_iff i row).mp hs, rest⟩⟩ }
      witness := ?_ }
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  exact ⟨cs, hreads, witness_of_rowsEquiv heq0 hrows hnb hdue⟩

/-- `tcpTopRel_of_rowsEquiv` at a named witness: the relation, and `RowsInv`,
`NotBeforeInv` and `DueInv` at the witness `cs` of `s`. -/
theorem tcpTopRel_of_rowsEquiv_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (heq : TcpRowsEquiv mem s0 s)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key s0 l h ∧ RowsInv mem laws config key s0 cs l ∧
      NotBeforeInv mem laws s0 cs l ∧ DueInv mem laws s0 cs l :=
  ⟨tcpTopRel_of_rowsEquiv heq hRel, witness_of_rowsEquiv heq hrows hnb hdue⟩

/-! ## Arrival of a path probe notice -/

/-- The path probe notice at a named witness: the host clock moves, the rows and
the witness are kept. -/
theorem arrive_probe_due_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (hRel : TcpTopRel mem laws config key s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowsKeptAt mem laws config key s cs) s l h now (.ProbeDue p pn) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ev : CallsEv Msg := .unmatchedPath t (tcpToAddr pn.source) (tcpToAddr pn.destination) pn.tos.val pn.mtu.val
  have harr : (tcpTakes mem).arrive s now (.ProbeDue p pn) = ok (.Done, { s with clock := eff }) := by
    simp only [tcpTakes,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive,
      hclk, bind_ok, uncurry_apply_pair]
  obtain ⟨hRel', hAt, hOT, hwit⟩ := step_noop_event_with (xs := [.below (.ProbeDue p pn)]) now eff ev hRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp [ev] at h)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow, tcpReading])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs]) hreads hrows hnb hdue
  exact ⟨.Done, { s with clock := eff }, harr, trivial, Or.inl ⟨[ev], ⟨hRel', rfl, hwit⟩, hAt, hOT, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem arrive_probe_due {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (pn : fictionet_interface_datagrams.PathNotice)
    (hRel : TcpTopRel mem laws config key s l h) :
    ArriveObl mem laws config key s l h now (.ProbeDue p pn) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowsKept
    (arrive_probe_due_with now p pn hRel hreads hrows hnb hdue)

/-! ## Refused host calls -/

theorem call_refused_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (c : fictionet_interface_streams.tcp.TcpHostCall) (data : Slice U8)
    (te : fictionet_interface_streams.tcp.TcpError) (err : CallError)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hcall : (tcpHostApi mem).call s now (c, data) = ok ((.Refused te, []), s'))
    (heq : TcpRowsEquiv mem s' { s with clock := eff })
    (hmatch : tcpErrorMatches te err) :
    CallObl mem laws config key s l h now (c, data) := by
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ask : HostForm.Above := tcpReading.above (ups h) (.call (c, data))
  let ev : CallsEv Msg := .hostRefused t ask err
  have hup_ev : List.Forall₂ tcpReading.up
      (ups ([.above (.call (c, data)), .up (.answer (.Refused te, []))] : List LayerEv)) ev.up := by
    cases c <;>
      (simp only [ups, ev, ask, tcpReading, CallsEv.up];
       exact .cons (Or.inr ⟨_, err, hmatch, rfl⟩) .nil)
  obtain ⟨hRel1, hAt, hOT⟩ := step_noop_event
    (xs := [.above (.call (c, data)), .up (.answer (.Refused te, []))])
    now eff ev hRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp [ev] at h)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove, ask])
    hup_ev
    (by simp [ev, CallsEv.down, downs])
  exact ⟨(.Refused te, []), s', [ev], hcall, tcpTopRel_of_rowsEquiv heq hRel1, hAt, hOT⟩

/-- `CallObl` for `TcpHostCall.Status` when the slot is absent, has mismatched
generation, or is `Closed`. -/
theorem call_status_refused {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (href : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none ∨
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) ∧
        (row.generation ≠ nm.generation ∨ row.incarnation.state = .Closed)) :
    CallObl mem laws config key s l h now (.Status nm, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hwf_s1 : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer := by
    intro row ho
    obtain ⟨_, _, hrows0, _, _⟩ := hRel.witness
    obtain ⟨n, hn, _⟩ := hrows0.count_ok
    have hlt : nm.row.val < n.val := by
      by_contra hge
      have hnone := laws.rows.2.2.1 s.rows n nm.row hn (Nat.le_of_not_lt hge)
      rw [ho] at hnone; cases ok_inj hnone
    exact (hrows0.slot_wf nm.row row ⟨n, hn, hlt, ho⟩).send_ring
  obtain ⟨ans, hans, hcases⟩ := host_status_spec laws s1 nm hwf_s1
  have hans_eq : ans = .Refused .ConnectionDoesNotExist := by
    rcases hcases with ⟨row, ho, hgen, hne, -⟩ | ⟨-, heq⟩
    · exfalso
      rcases href with hn | ⟨r', hr', hbad⟩
      · rw [ho] at hn; cases ok_inj hn
      · rw [ho] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
        rcases hbad with hg | hst
        · exact hg hgen
        · exact hne hst
    · exact heq
  subst hans_eq
  have hcall : (tcpHostApi mem).call s now (.Status nm, data) =
      ok ((.Refused .ConnectionDoesNotExist, []), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1, hans, bind_ok])
  exact call_refused_of_rowsEquiv now eff (.Status nm) data .ConnectionDoesNotExist
    .connectionDoesNotExist hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

/-- `CallObl` for `TcpHostCall.Set` when the slot is absent, has mismatched
generation, or is `Closed`. -/
theorem call_set_refused {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (href : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none ∨
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) ∧
        (row.generation ≠ nm.generation ∨ row.incarnation.state = .Closed)) :
    CallObl mem laws config key s l h now (.Set nm setting, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s1.rows nm.row
  cases o with
  | none =>
    have hb := laws.rows.2.2.2 s1.rows nm.row back hmut
    have hcall : (tcpHostApi mem).call s now (.Set nm setting, data) =
        ok ((.Refused .ConnectionDoesNotExist, []), s1) :=
      tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1]
        simp only [Tcp.host_set, hmut, bind_ok, uncurry_apply_pair, hb])
    exact call_refused_of_rowsEquiv now eff (.Set nm setting) data .ConnectionDoesNotExist
      .connectionDoesNotExist hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial
  | some row =>
    have hbad : row.generation ≠ nm.generation ∨ row.incarnation.state = .Closed := by
      rcases href with hn | ⟨r', hr', hb⟩
      · rw [ho] at hn; cases ok_inj hn
      · rw [ho] at hr'; obtain rfl := Option.some.inj (ok_inj hr'); exact hb
    have hset : Tcp.host_set mem s1 eff nm setting =
        ok (.Refused .ConnectionDoesNotExist, { s1 with rows := back (some row) }) := by
      unfold Tcp.host_set
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair]
      cases hst : row.incarnation.state with
      | Closed =>
        simp only [bind_ok, Bool.true_or, ↓reduceIte]
      | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        have hg : row.generation ≠ nm.generation := by
          rcases hbad with h | h
          · exact h
          · rw [hst] at h; cases h
        simp only [bind_ok, Bool.false_or, bne_iff_ne, hg, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have hcall : (tcpHostApi mem).call s now (.Set nm setting, data) =
        ok ((.Refused .ConnectionDoesNotExist, []), { s1 with rows := back (some row) }) :=
      tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1, hset])
    obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s1.rows nm.row row back hmut row
    have heq : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_, rfl⟩
      rw [hrow' j]
      by_cases hjn : j = nm.row
      · subst hjn; simp [ho]
      · simp [hjn]
    exact call_refused_of_rowsEquiv now eff (.Set nm setting) data .ConnectionDoesNotExist
      .connectionDoesNotExist hRel heff hcall heq trivial

/-! ## Native settings and unchanged row fields -/

/-- ECN SET stores the requested offer for the next handshake. It changes
the wire offer before a SYN is emitted or while the socket is idle. -/
theorem apply_setting_ecn_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (on : Bool) :
    let offer : conn.Ecn := if on then .On else .Off
    let next := { row with settings := { row.settings with offer_ecn := offer } }
    conn.Conn.apply_setting bR bM eR eM row (.Ecn on) =
      if (match row.incarnation.state with
          | .Closed | .Listen => true
          | .SynSent => decide (row.incarnation.send.max = row.incarnation.send.iss)
          | _ => false)
      then conn.Conn.refresh_cold_mask bR bM eR eM {
        next with incarnation := {
          next.incarnation with ecn := { next.incarnation.ecn with enabled := offer } } }
      else ok next := by
  cases row with
  | mk incarnation =>
    cases incarnation with
    | mk state =>
      cases state <;> cases on <;>
        simp [conn.Conn.apply_setting, conn.Conn.set_ecn, bind_ok, uncurry_apply_pair]

/-- Selecting a different congestion algorithm clears its CUBIC history. -/
theorem apply_setting_cubic_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (on : Bool) :
    let algorithm := if on then congestion.Algorithm.Cubic else .Reno
    let changed := match row.settings.algorithm with
      | .Reno => on
      | .Cubic => !on
    let cc := if changed then { cubic := congestion.Cubic.INITIAL } else row.incarnation.cc
    conn.Conn.apply_setting bR bM eR eM row (.Cubic on) =
      conn.Conn.refresh_cold_mask bR bM eR eM
        { row with settings.algorithm := algorithm, incarnation.cc := cc } := by
  cases on <;> cases old : row.settings.algorithm <;>
    simp [conn.Conn.apply_setting, conn.Conn.set_congestion_control, old, bind_ok]

theorem apply_setting_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val) :
    ∃ c', conn.Conn.apply_setting bR bM eR eM c setting = ok c' ∧ SettingPreserves c c' ∧
      c'.settings.offer_timestamps = (match setting with
        | .Timestamps on => on
        | _ => c.settings.offer_timestamps) ∧
      c'.settings.challenge_limit = (match setting with
        | .ChallengeAckLimit limit => limit
        | _ => c.settings.challenge_limit) ∧
      c'.settings.challenge_interval_ms = (match setting with
        | .ChallengeAckIntervalMs ms => if ms = 0#u64 then 1#u64 else ms
        | _ => c.settings.challenge_interval_ms) := by
  have refreshed {c1 : conn.Conn B E} (frame : SettingPreserves c c1)
      (offer : c1.settings.offer_timestamps = c.settings.offer_timestamps ∧
        c1.settings.challenge_limit = c.settings.challenge_limit ∧
        c1.settings.challenge_interval_ms = c.settings.challenge_interval_ms) :
      ∃ c', conn.Conn.refresh_cold_mask bR bM eR eM c1 = ok c' ∧ SettingPreserves c c' ∧
        c'.settings.offer_timestamps = c.settings.offer_timestamps ∧
        c'.settings.challenge_limit = c.settings.challenge_limit ∧
        c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms := by
    obtain ⟨mask, run, deferred⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM c1
    exact ⟨_, run, settingPreserves_trans frame
      { settingPreserves_refl c1 with cold_deferred := deferred }, offer⟩
  have armAfterSettle {c1 : conn.Conn B E} (frame : SettingPreserves c c1)
      (offer : c1.settings.offer_timestamps = c.settings.offer_timestamps ∧
        c1.settings.challenge_limit = c.settings.challenge_limit ∧
        c1.settings.challenge_interval_ms = c.settings.challenge_interval_ms) :
      ∃ c', (do
        let ready ← alive.Conn.settle_idle bR bM eR eM c1
        alive.Conn.arm_idle bR bM eR eM ready) = ok c' ∧ SettingPreserves c c' ∧
        c'.settings.offer_timestamps = c.settings.offer_timestamps ∧
        c'.settings.challenge_limit = c.settings.challenge_limit ∧
        c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms := by
    obtain ⟨c', operation, preserve, settingsEq⟩ :=
      setting_preserves_arm_after_settle bR bM eR eM c c1 frame hiss
    exact ⟨c', operation, preserve, (congrArg conn.Settings.offer_timestamps settingsEq).trans offer.1,
      (congrArg conn.Settings.challenge_limit settingsEq).trans offer.2.1,
      (congrArg conn.Settings.challenge_interval_ms settingsEq).trans offer.2.2⟩
  cases setting with
  | Nagle on =>
    cases on
    · unfold conn.Conn.apply_setting user.Conn.set_nagle user.Conn.release_nagle
      cases hst : c.incarnation.state <;> simp only [hst, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte, bind_ok, uncurry_apply_pair]
      all_goals try split
      all_goals
        refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
        constructor <;> first | rfl | exact hst.symm | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
    · simp only [conn.Conn.apply_setting, user.Conn.set_nagle, ↓reduceIte, bind_ok]
      refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
      constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | R2Ms ms =>
    refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | R1Ms ms => exact ⟨c, rfl, settingPreserves_refl c, rfl, rfl, rfl⟩
  | UserTimeoutMs ms =>
    unfold conn.Conn.apply_setting alive.Conn.set_user_timeout
    obtain ⟨c1, started, hf, cfg⟩ := setting_preserves_start_keeping bR bM eR eM c
    obtain ⟨_, clamped, _, _⟩ := clamp_idle_ms_spec ms
    dsimp only
    rw [started, bind_ok]
    have offerCfg := And.intro (congrArg conn.Settings.offer_timestamps cfg)
      (And.intro (congrArg conn.Settings.challenge_limit cfg) (congrArg conn.Settings.challenge_interval_ms cfg))
    by_cases disable : c1.settings.user_timeout_ms = seq.FAR <;>
      by_cases outstanding : c1.incarnation.send.max > c1.incarnation.send.una
    all_goals
      simp only [disable, outstanding, ↓reduceIte, bind_ok, uncurry_apply_pair]
      rw [clamped, bind_ok]
      cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
          Bool.false_eq_true, ↓reduceIte] <;>
          exact armAfterSettle (settingPreserves_trans hf (by constructor <;>
            first | rfl | exact hst.symm | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)))
            offerCfg
  | KeepAliveMs ms =>
    unfold conn.Conn.apply_setting alive.Conn.set_keep_alive
    obtain ⟨c1, started, hf, cfg⟩ := setting_preserves_start_keeping bR bM eR eM c
    obtain ⟨_, clamped, _, _⟩ := clamp_idle_ms_spec ms
    dsimp only
    rw [started, bind_ok]
    have offerCfg := And.intro (congrArg conn.Settings.offer_timestamps cfg)
      (And.intro (congrArg conn.Settings.challenge_limit cfg) (congrArg conn.Settings.challenge_interval_ms cfg))
    by_cases disabled : c1.settings.keep_alive_ms = seq.FAR <;> by_cases disable : ms = seq.FAR
    all_goals
      have run := clamped
      try rw [disable] at run
      simp only [disabled, disable, ↓reduceIte, bind_ok, run]
      cases hst : c1.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair,
        Bool.false_eq_true, ↓reduceIte] <;>
        exact armAfterSettle (settingPreserves_trans hf (by constructor <;>
          first | rfl | exact hst.symm | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)))
          offerCfg
  | Reports on =>
    unfold conn.Conn.apply_setting conn.Conn.set_reports
    cases h : c.settings.reports <;> cases on <;>
      simp only [h, bind_ok, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩ <;> constructor <;>
      first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩) | intro h; cases h
  | Tos v =>
    unfold conn.Conn.apply_setting conn.Conn.set_tos
    simp only [lift, bind_ok]
    refine refreshed ?_ ⟨rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | HopLimit limit =>
    unfold conn.Conn.apply_setting conn.Conn.set_hop_limit
    cases limit with
    | Default =>
      dsimp only
      obtain ⟨c', run, frame⟩ := refreshed (c1 := { c with settings.hop_limit := none })
        (by constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)) ⟨rfl, rfl, rfl⟩
      exact ⟨c', by simp [run], frame⟩
    | Set ms =>
      dsimp only
      by_cases zero : ms = 0#u8
      · exact ⟨c, by simp [zero], settingPreserves_refl c, rfl, rfl, rfl⟩
      · obtain ⟨c', run, frame⟩ := refreshed
          (c1 := { c with settings.hop_limit := some ms })
          (by constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)) ⟨rfl, rfl, rfl⟩
        exact ⟨c', by simp [zero, run], frame⟩
  | Timestamps on =>
    unfold conn.Conn.apply_setting
    refine ⟨_, TcpLayerUser.set_timestamps_readback bR bM eR eM c on, ?_, rfl, rfl, rfl⟩
    constructor <;> try first | rfl | exact id | (intro _; exact ⟨rfl, rfl⟩)
    intro hst heq
    have hu : TcpLayerUser.connSynOfferUnsettled c = false := by
      unfold TcpLayerUser.connSynOfferUnsettled
      rw [hst, heq]
      simp
    simp [hu, conn.Conn.send_cold]
  | Ecn on =>
    rw [apply_setting_ecn_readback bR bM eR eM c on]
    dsimp only
    by_cases updateWire : (match c.incarnation.state with
        | .Closed | .Listen => true
        | .SynSent => decide (c.incarnation.send.max = c.incarnation.send.iss)
        | _ => false) = true
    · simp only [updateWire, ↓reduceIte]
      refine refreshed ?_ ⟨rfl, rfl, rfl⟩
      constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
    · simp only [updateWire, ↓reduceIte]
      refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
      constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | AckDelayMs ms =>
    refine ⟨_, (apply_setting_ackDelay_readback bR bM eR eM c ms).1, ?_, rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | Cubic on =>
    rw [apply_setting_cubic_readback bR bM eR eM c on]
    refine refreshed ?_ ⟨rfl, rfl, rfl⟩
    constructor <;> try first | rfl | exact id | (intros; rfl)
    case active_cubic =>
      cases on <;> cases old : c.settings.algorithm <;> intro active <;>
        first
        | exact ⟨rfl, rfl⟩
        | simp [conn.Conn.cc, congestion.Cubic.INITIAL] at active
  | ChallengeAckLimit limit =>
    refine ⟨_, (apply_setting_challengeLimit_readback bR bM eR eM c limit).1, ?_, rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)
  | ChallengeAckIntervalMs ms =>
    refine ⟨_, (apply_setting_challengeInterval_readback bR bM eR eM c ms).1, ?_, rfl, rfl, rfl⟩
    constructor <;> first | rfl | exact id | (intros; rfl) | (intros; exact ⟨rfl, rfl⟩)

/-- The typed call records exactly the future timestamp offer stored by SET. -/
theorem apply_setting_timestamp_trace {B E M : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting)
    (a : Agreed) (tr : List (Entry M)) (reopened : Bool) (t : Nat) (call : UserCall)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (run : conn.Conn.apply_setting bR bM eR eM row setting = ok row')
    (ask : call.toAsk = tcpSettingAsk setting)
    (before : row.settings.offer_timestamps = tsOfferSetting a tr reopened) :
    row'.settings.offer_timestamps = tsOfferSetting a (tr ++ [.user t call]) reopened := by
  obtain ⟨actual, operation, _, offer, -⟩ := apply_setting_spec bR bM eR eM row setting hiss
  rw [operation] at run
  obtain rfl := ok_inj run
  let pick : UserAsk → Option Bool
    | .setTimestampOffer on => some on
    | _ => none
  have asked := congrArg pick ask
  have native : pick (tcpSettingAsk setting) = match setting with
      | .Timestamps on => some on
      | _ => none := by
    cases setting <;> try rfl
    case KeepAliveMs ms =>
      simp only [tcpSettingAsk]
      split <;> rfl
    case HopLimit limit =>
      cases limit with
      | Default => rfl
      | Set ms =>
        simp only [tcpSettingAsk]
        split <;> rfl
  have logged : tsOfferSetting a (tr ++ [.user t call]) reopened =
      (pick call.toAsk).getD (tsOfferSetting a tr reopened) := by
    cases call <;> simp [tsOfferSetting, lastCall, UserCall.toAsk, pick]
  rw [logged, asked, native, ← before]
  exact offer.trans (by cases setting <;> rfl)

#print axioms witness_of_rowsEquiv
#print axioms tcpTopRel_of_rowsEquiv_with

end TcpLayerTopHandshakeRowSpecs
