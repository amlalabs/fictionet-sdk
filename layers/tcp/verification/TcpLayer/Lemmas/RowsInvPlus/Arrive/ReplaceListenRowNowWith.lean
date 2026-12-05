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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Recovery
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArrive

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- An arrival whose every state bumps one row's clock at the old witness: its
obligation at the witness (`lastRecords_of_bump`). -/
theorem recordsStep_of_rowBump {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (hr : RowBumpAt mem laws config key s cs s' l' h') :
    TcpTopRel mem laws config key s' l' h' ∧ RecordsStep mem laws config key s cs s' l' := by
  refine ⟨hr.1, ?_⟩
  obtain ⟨-, reads, rows, notBefore, due, count, at_, row, x, slot, le, other, atRow⟩ := hr
  refine ⟨cs, reads, rows, notBefore, due, fun hold => ?_⟩
  refine recordsInv_step hold count other (fun _ _ => rfl) slot atRow (fun old => ?_)
  have hid : slotRecordId at_ ({ row with now := x } : conn.Conn Bf Rn) = slotRecordId at_ row := rfl
  rw [hid]
  exact TcpLayerTopRowsInvPlusSteps.lastRecords_of_bump x le old

theorem arriveOblRecords_of_rowBump {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : ArriveOblOver mem config key (RowBumpAt mem laws config key s cs) s l h now b) :
    ArriveOblRecords mem laws config key s cs l h now b :=
  ArriveOblOver.mono (fun _ _ _ hr => recordsStep_of_rowBump hr) H

/-- **The carried arrival over a kept row table.** An arrival whose `_with` form reads the
old row table at every witness holds over the carried relation. -/
theorem arriveOblPlus_of_rowsSame {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ArriveOblOver mem config key (RowsSameAt mem laws config key s cs) s l h now b) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_records H fun cs reads rows notBefore due =>
    arriveOblRecords_of_rowsSame (step cs reads rows notBefore due)

/-- **The carried arrival over one row's clock bump.** An arrival whose `_with` form bumps
one row's clock at every witness holds over the carried relation. -/
theorem arriveOblPlus_of_rowBump {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} (H : TcpTopInvPlus mem laws config key s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ArriveOblOver mem config key (RowBumpAt mem laws config key s cs) s l h now b) :
    ArriveOblPlus mem laws config key s l h now b :=
  arriveOblPlus_of_records H fun cs reads rows notBefore due =>
    arriveOblRecords_of_rowBump (step cs reads rows notBefore due)

/-- `recordsInv_gone` when `cs'` agrees with `cs` on every named record `n ∈ names (toHostLog l)`
other than `slotRecordId at_ row`. -/
theorem recordsInv_gone_named {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (cs_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (gone : ¬ HasFourTuple row'.state) :
    RecordsInv laws s' cs' :=
  recordsInv_step_named hold hrows count other cs_other slot at_row
    (fun _ => LastRecords.of_not_four gone)

/-- Any slot step that leaves `row'.state = .Closed ∨ row'.state = .Listen` preserves `RecordsInv`. -/
theorem recordsInv_of_closed_or_listen {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (cs_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (slot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hcl : row'.state = .Closed ∨ row'.state = .Listen) :
    RecordsInv laws s' cs' :=
  recordsInv_gone_named hold hrows count other cs_other slot at_row
    (by rcases hcl with h | h <;> rw [h] <;> exact id)

/-! ## Witness preservation across non-connection host events and row-table equivalences -/

/-- `RowsInv`, `NotBeforeInv`, and `DueInv` depend on `s` only through `s.rows`, `s.clock`,
and `s.reports_owed`. -/
theorem witness_of_rows_clock_rep {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (hrep : s0.reports_owed = s.reports_owed) (hclk : s0.clock = s.clock)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hs'_gen : s0.generation = s.generation := by first | rfl | assumption) :
    RowsInv mem laws config key s0 cs l ∧ NotBeforeInv mem laws s0 cs l ∧
      DueInv mem laws s0 cs l := by
  have hslot_iff : ∀ i r, SlotSome mem s0 i r ↔ SlotSome mem s i r := by
    intro i r; simp only [SlotSome, hcnt, hrow]
  have hact_iff : ∀ i r inc, ActiveRowInc mem laws s0 cs l i r inc ↔ ActiveRowInc mem laws s cs l i r inc := by
    intro i r inc; simp only [ActiveRowInc, hslot_iff]
  have hown_iff : ∀ nm inc, ActiveRowOwns mem laws s0 l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; simp only [ActiveRowOwns, hslot_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact
      (hrows.keep (gen := hs'_gen) (fun i g hg => by exact hg)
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

/-- `tcpTopRel_of_owed_view_eq` at a named witness `cs`. -/
theorem tcpTopRel_of_owed_view_eq_with {s0 s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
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
    (hrows : RowsInv mem laws config key s cs l) (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hs'_gen : s0.generation = s.generation := by first | rfl | assumption) :
    TcpTopRel mem laws config key s0 l h ∧ RowsInv mem laws config key s0 cs l ∧
      NotBeforeInv mem laws s0 cs l ∧ DueInv mem laws s0 cs l :=
  ⟨tcpTopRel_of_owed_view_eq hview hstart hlen hkey hturn hrep hadv hdm hda hclk hcnt hrow hRel,
   witness_of_rows_clock_rep hrep hclk hcnt hrow hrows hnb hdue⟩

/-- Witness preservation (`HostReads`, `RowsInv`, `NotBeforeInv`, `DueInv` at the same `cs`)
when appending a non-`.conn` host event `ev` (`toHostLog [ev] = [he]`) and advancing the host
clock to `eff`. -/
theorem witness_of_non_conn_ev {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hevok : EvOk cs (toHostLog l) he) :
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs ∧
    RowsInv mem laws config key { s with clock := eff } cs (l ++ [ev]) ∧
    NotBeforeInv mem laws { s with clock := eff } cs (l ++ [ev]) ∧
    DueInv mem laws { s with clock := eff } cs (l ++ [ev]) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append, hthl_ev]
  have hnames : HostForm.names (toHostLog (l ++ [ev])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_snoc_eq_clock l ev now htime_ev
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hthl]
    obtain ⟨hrec_r, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ := hreads
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [names_snoc_non_conn _ he hnc] at hnm
      rw [subLog_snoc_non_conn nm _ he hnc]
      exact hrec_r nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hev_all i e hi
      · have heq : i = (toHostLog l).length := by
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          simp at hle; omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; subst hi; rw [List.take_left]; exact hevok
    · constructor
      · intro i nm x hi hop j hj x'
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle; have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnc nm x hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hj hlt)]
        exact hopen_ok.1 i nm x hi hop j hj x'
      · intro i t0 aw la hi
        have hlt : i < (toHostLog l).length := by
          by_contra hge
          have hle : i < (toHostLog l ++ [he]).length := by
            by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
          simp at hle; have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; exact hnot_ref t0 aw la hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hopen_ok.2 i t0 aw la hi
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]; exact huniq_tcb i nm₁ nm₂ p hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        have hr1 : HostForm.recordAt cs (toHostLog l ++ [he]) nm₁ = HostForm.recordAt cs (toHostLog l) nm₁ := by
          simpa using recordAt_insert_non_conn cs (toHostLog l) [] he hnc nm₁
        have hr2 : HostForm.recordAt cs (toHostLog l ++ [he]) nm₂ = HostForm.recordAt cs (toHostLog l) nm₂ := by
          simpa using recordAt_insert_non_conn cs (toHostLog l) [] he hnc nm₂
        rw [htake, hr1, hr2]
        have h1 := huniq_tcb (toHostLog l).length nm₁ nm₂ p hne; rwa [List.take_length] at h1
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      have hlt : i < (toHostLog l).length := by
        by_contra hge
        have hle : i < (toHostLog l ++ [he]).length := by
          by_contra hge2; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hi; cases hi
        simp at hle; have heq : i = (toHostLog l).length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; exact hnc nm x hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      exact hact_open i nm x t0 la b0 r0 p hi hx hp nm' hne
    · intro i n1 n2 aw1 aw2 hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle]; exact hlisU i n1 n2 aw1 aw2 hne
      · have htake : (toHostLog l ++ [he]).take i = toHostLog l ++ [he] :=
          List.take_of_length_le (by simp; omega)
        have hr1 : HostForm.recordAt cs (toHostLog l ++ [he]) n1 = HostForm.recordAt cs (toHostLog l) n1 := by
          simpa using recordAt_insert_non_conn cs (toHostLog l) [] he hnc n1
        have hr2 : HostForm.recordAt cs (toHostLog l ++ [he]) n2 = HostForm.recordAt cs (toHostLog l) n2 := by
          simpa using recordAt_insert_non_conn cs (toHostLog l) [] he hnc n2
        rw [htake, hr1, hr2]
        have h1 := hlisU (toHostLog l).length n1 n2 aw1 aw2 hne; rwa [List.take_length] at h1
    · intro n hn idx c hget hend hns
      rw [names_snoc_non_conn _ he hnc] at hn
      have h0 := htoL n hn idx c hget hend hns
      dsimp only at h0 ⊢
      have hbe := blocked_insert_iff (toHostLog l) [] he hnc cs n
        (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      simp only [List.append_nil] at hbe
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; rw [htime_he] at htb; cases htb
      exact hhost_le a ha ta hta
  have hrm_mp : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mpr hrm
  have hrm_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun _ _ _ hrm =>
    (rowMatchesInc_snoc_non_conn hthl hnc).mp hrm
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s1 cs (l ++ [ev]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := fun _ _ _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s1 (l ++ [ev]) nm inc := fun _ _ ⟨i, row, h1, h2, h3, h4⟩ =>
    ⟨i, row, h1, h2, h3, hrm_mp _ _ _ h4⟩
  refine ⟨hreads', ?_, ?_, ?_⟩
  · exact
      (hrows.keep (fun i g hmem => (by rwa [hnames] at hmem))
      { count_ok := hrows.count_ok
        cold_mask_sound := hrows.cold_mask_sound, live_no_reset := hrows.live_no_reset
        live_no_close_report := hrows.live_no_close_report, est_fin_none := hrows.est_fin_none
        est_recv_fin := hrows.est_recv_fin
        rx_shift_eq := hrows.rx_shift_eq, retrans_limits_wf := hrows.retrans_limits_wf
        syn_una_iss_sync := hrows.syn_una_iss_sync, ts_offset_sync := hrows.ts_offset_sync
        receive_shift_sync := hrows.receive_shift_sync, pre_sync_clean := hrows.pre_sync_clean
        send_max_le_buf := hrows.send_max_le_buf
        listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [← hnames])
        reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [← hnames])
        all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [← hnames])
        slot_wf := fun i row hslot => by
          have hwf := hrows.slot_wf i row hslot
          refine { hwf with
              listener := ?_
              connected := ?_ }
          · intro hlis; obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
            exact ⟨hwk, inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
          · intro hft
            obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
              f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              inc, hlast, hrm, hpos⟩ := hwf.connected hft
            exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
              f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              inc, hlast, hrm_mp _ _ _ hrm, hpos⟩
        closed_inc_ended := fun nm hnm inc hinc hna => by
          obtain ⟨hend, hrest, -⟩ :=
            hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
          exact ⟨hend, hrest, TcpLayerTopHandshakeRecovery.closed_inc_timed_of_old hRel.clock_inv
            hreads hrows hreads' (by rwa [← hnames]) hnm rfl hinc hend (by rw [hlat_eq]; exact hle_lat)⟩
        unique_tcb := hrows.unique_tcb, unique_listen := hrows.unique_listen
        reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) })
  · exact
      { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
        persist_at_una := fun i row inc ha =>
          (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
        persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
        time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
        time_wait_only := hnb.time_wait_only
        user_timeout_valid := hnb.user_timeout_valid
        idle_positive_and_eligible := hnb.idle_positive_and_eligible
        idle_deadlines_exact := hnb.idle_deadlines_exact
        rtt_min_floor := hnb.rtt_min_floor
        timers_wake_eq := hnb.timers_wake_eq }
  · exact
      { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
        active_open_syn_due := fun i row inc ha hss hnx =>
          (hdue.active_open_syn_due i row inc (hact_mp i row inc ha) hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s1]; omega)⟩)
        ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
          obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
          · exact Or.inl ha1
          · exact Or.inr (Or.inl ⟨ha2a, ha2b,
              hdef.imp (ackDeferredBelow_mono (fun e he' => List.mem_append_left _ he'))
                (fun hle => by dsimp only [s1]; omega)⟩)
          · exact Or.inr (Or.inr ha3)
        unacked_rto_armed := fun i row inc t0 ha heo => by
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
          refine ⟨hlt, ?_⟩
          rcases hdisj with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (h3.clock_mono (by dsimp only [s1]; omega)))
        unacked_retransmit_armed := fun i row inc ha hlt =>
          (hdue.unacked_retransmit_armed i row inc (hact_mp i row inc ha) hlt).imp id
            (fun h => h.imp (fun h3 => h3.clock_mono (by dsimp only [s1]; omega)) id)
        zwp_armed := fun i row inc b ha hpw hlen => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with a1 | a2 | hrt_zwp | a3
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (a3.clock_mono (by dsimp only [s1]; omega))))
          · rcases h2 hlt with a1 | a2 | a3
            · exact Or.inl a1
            · exact Or.inr (Or.inl a2)
            · exact Or.inr (Or.inr (a3.clock_mono (by dsimp only [s1]; omega)))
        fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
        fin_queued_progress := fun i row inc ha hq => by
          rcases hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hq with a1 | a2 | a3 | a4
          · exact Or.inl a1
          · exact Or.inr (Or.inl a2)
          · exact Or.inr (Or.inr (Or.inl a3))
          · exact Or.inr (Or.inr (Or.inr (by dsimp only [s1]; omega)))
        unsent_progress := fun i row inc ha hft hns hlen hum => by
          rcases hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen hum with a1 | a2 | a3
          · exact Or.inl a1
          · exact Or.inr (Or.inl a2)
          · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
        pending_reset_tracked := hdue.pending_reset_tracked
        pending_report_pullable := fun i row inc ha =>
          hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }

/-! ## `LISTEN` unmatched / non-SYN / full-queue / rejected zero-MSS SYN arrivals -/

/-- `replace_listen_row_now_rel` at a named witness `cs`. -/
theorem replace_listen_row_now_with {s s_a s_b : Tcp M Bf Rn Rw Ow}
    {l' : List (CallsEv Msg)} {h' : List LayerEv} {cs : Nat → List (Inc Msg)}
    (at_ : Usize) (eff : U64) (row : conn.Conn Bf Rn)
    (hlis : row.state = .Listen)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start)
    (h_ol : s_a.owed_len = s_b.owed_len) (h_k : s_a.key = s_b.key)
    (h_t : s_a.turn = s_b.turn) (h_rep : s_a.reports_owed = s_b.reports_owed)
    (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_ca : s_a.clock = eff) (h_cb : s_b.clock = eff)
    (h_cnta : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (h_cntb : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_b.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows at_ =
      ok (some { row with now := eff }))
    (hslot_b : SlotSome mem s_b at_ row)
    (hR : TcpTopRel mem laws config key s_b l' h')
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs)
    (hrows : RowsInv mem laws config key s_b cs l')
    (hnb : NotBeforeInv mem laws s_b cs l') (hdue : DueInv mem laws s_b cs l')
    (hs'_gen : s_a.generation = s_b.generation := by first | rfl | assumption) :
    TcpTopRel mem laws config key s_a l' h' ∧ RowsInv mem laws config key s_a cs l' ∧
      NotBeforeInv mem laws s_a cs l' ∧ DueInv mem laws s_a cs l' := by
  let row2 : conn.Conn Bf Rn := { row with now := eff }
  have noPair : ¬ HasFourTuple row2.state := by change ¬ HasFourTuple row.state; rw [hlis]; exact id
  have hrm_iff : ∀ inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := fun inc =>
    ⟨fun hrm =>
      { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => False.elim (noPair hf) },
     fun hrm =>
      { hrm with
        sent_le_now := fun _ _ => by rw [(hrm.listen_sync hlis).2.2.1]; rfl
        ts_sync := fun hf => False.elim (noPair hf) }⟩
  have hact_iff : ∀ inc,
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l' at_ row2 inc ↔
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l' at_ row inc := fun inc =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mp h3⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mpr h3⟩⟩
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hR hreads hrows hnb hdue hslot_b
    ⟨h_ca.trans h_cb.symm, h_o, h_os, h_ol, h_k, hs'_gen, h_t, h_dm, h_da, h_cnta.trans h_cntb.symm, h_rne, h_rat_a⟩
    (fun h => h_rep.trans h) (fun h => h_adv.trans h) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hrm => (hrm_iff inc).mpr hrm) (fun hinv => ?_)
  rw [h_ca, h_rep, h_adv]
  have hnow_le : row.now.val ≤ eff.val := by
    have := hinv.row_now_le; rwa [h_cb] at this
  exact
    { hinv with
      row_now_le := Nat.le_refl _
      row_ecn_hold_clock := hinv.row_ecn_hold_clock.of_frame rfl id rfl (by rw [h_cb])
      row_fresh_isn := hinv.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (by rw [h_cb])
      slot_wf := by
        have hwf := hinv.slot_wf
        refine { hwf with
            closed := (fun hc => False.elim (conn.State.noConfusion (hlis.symm.trans hc)))
            listener := (fun _ => by
                obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hlis
                exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩)
            connected := fun hf => False.elim (noPair hf) }
      reopen_saved_sync := fun inc ha hftw => by
        have h0 := hinv.reopen_saved_sync inc ((hact_iff inc).mp ha) hftw
        rw [hlis] at h0; cases h0.1
      rto_floor := fun inc ha hne => by
        obtain ⟨t_arm, ht1, ht2⟩ := hinv.rto_floor inc ((hact_iff inc).mp ha) hne
        exact ⟨t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      persist_floor := fun inc ha hne => by
        obtain ⟨t_arm, ht1, ht2⟩ := hinv.persist_floor inc ((hact_iff inc).mp ha) hne
        exact ⟨t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      persist_at_una := fun inc ha => by
        have hp := hinv.persist_at_una inc ((hact_iff inc).mp ha)
        rwa [h_cb] at hp
      time_wait_exact := fun _ _ htw => by change row.state = .TimeWait at htw; rw [hlis] at htw; cases htw
      idle_positive_and_eligible := fun hne => by
        obtain ⟨helig, t_arm, ht1, ht2⟩ := hinv.idle_positive_and_eligible hne
        exact ⟨helig, t_arm, Nat.le_trans ht1 hnow_le, ht2⟩
      idle_deadlines_exact := ⟨hinv.idle_deadlines_exact.1, hinv.idle_deadlines_exact.2.1,
        hinv.idle_deadlines_exact.2.2.1, hinv.idle_deadlines_exact.2.2.2.1,
        KaOwedDue.frame hinv.idle_deadlines_exact.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl hnow_le⟩
      owed_conn_replies := fun inc ha => hinv.owed_conn_replies inc ((hact_iff inc).mp ha)
      active_open_syn_due := fun _ _ hss => by change row.state = .SynSent at hss; rw [hlis] at hss; cases hss
      ack_deadline_armed := fun inc idx rx ha => by
        have h := hinv.ack_deadline_armed inc idx rx ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      unacked_rto_armed := fun inc t0 ha => by
        have h := hinv.unacked_rto_armed inc t0 ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      unacked_retransmit_armed := fun inc ha => by
        have h := hinv.unacked_retransmit_armed inc ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      zwp_armed := fun inc b ha => by
        have h := hinv.zwp_armed inc b ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      fin_queued_progress := fun inc ha => by
        have h := hinv.fin_queued_progress inc ((hact_iff inc).mp ha)
        rwa [h_cb] at h
      fin_queued_ready := fun inc ha => hinv.fin_queued_ready inc ((hact_iff inc).mp ha)
      unsent_progress := fun _ _ hft => False.elim (noPair hft)
      pending_report_pullable := fun inc ha => hinv.pending_report_pullable inc ((hact_iff inc).mp ha) }

/-- The listener selected in storage owns the RFC listening endpoint for this decoded pair. -/
theorem selected_listener_dispatch_arrive
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (slot : Usize) (row : conn.Conn Bf Rn)
    (network : network_of src dst = ok (some net))
    (find : Tcp.find_for mem host net sp dp = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs)
    (rows : RowsInv mem laws config key host cs log) :
    dp = row.ends.local_port ∧ ∀ incoming : HostForm.Arriving,
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat dp.val⟩, ⟨tcpToAddr src, UInt16.ofNat sp.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener) := by
  obtain ⟨count, countRun, _⟩ := rows.count_ok
  obtain ⟨lookup, lookupRun, found, _⟩ := find_for_spec laws.rows host count countRun net sp dp
  rw [find] at lookupRun
  obtain rfl := ok_inj lookupRun
  obtain ⟨selectedRow, ⟨_, _, _, selectedRead⟩, matchResult⟩ := found slot rfl
  have ⟨_, _, _, rowRead⟩ := selected
  have selectedEq : selectedRow = row := Option.some.inj (ok_inj (selectedRead.symm.trans rowRead))
  subst selectedRow
  obtain ⟨listenerMatch, noConn⟩ : MatchesPeerListen row net dp ∧
      ∀ j other, SlotSome mem host j other → ¬ MatchesPeerConn other net sp dp := by
    rcases matchResult with conn | listener
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, state] at conn)
    · exact listener
  refine ⟨listenerMatch.2.1.symm, fun incoming pair admitted unicast => ?_⟩
  let listener : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have named : Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener) :=
    congrArg Lookup.Records.listening (recordAt_listen reads rows selected state)
  refine ⟨listener, ⟨?_, ?_, ?_, ?_⟩, named⟩
  · simp only [Lookup.discardsIngress]
    exact Bool.or_eq_false_iff.mpr ⟨unicast, admitted⟩
  · intro heldPair
    obtain ⟨j, other, stored, hst, endpoints⟩ :=
      (mem_held_tcbs_iff reads rows incoming.pair).mp heldPair
    rw [pair] at endpoints
    exact noConn j other stored ((matchesPeerConn_iff_endsToPair other src dst net _ _ network).mpr ⟨hst, endpoints⟩)
  · exact (mem_held_listening_iff reads rows listener).mpr ⟨slot, row, selected, state, rfl⟩
  · rw [pair]
    exact ((matchesPeerListen_iff_takes row src dst net _ _ network).mp listenerMatch).2

/-- `RowSackCong` for the accepted `SYN-RECEIVED` row (`sacked.len = 0`). -/
theorem rowSackCong_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32} {inc' : Inc Msg} {rx : Rx}
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hproto' : inc'.proto = [.received rx]) :
    RowSackCong (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } inc' := by
  obtain ⟨actual, ⟨hrun, _, _, _, _, _, _, _, _, _, _, _, _, _, huna0, _, hmax0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsk_len, _⟩, _, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  exact RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (by change row'.send.max.val = row'.send.una.val; rw [hmax0, huna0]))) (by change row'.sacked.len.val = 0; rw [hsk_len]; rfl)
    (fun _ => TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed _ _ (by
      change sackAgreed inc'.proto = false
      rw [hproto']
      exact TcpLayerTopRowSackMerge.sackAgreed_received rx))

/-- `RowPathCong` for the accepted `SYN-RECEIVED` row (`RowPathCong.fresh`). -/
theorem rowPathCong_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {rx : Rx} {inc' : Inc Msg}
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hproto' : inc'.proto = [.received rx]) :
    RowPathCong
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } inc' := by
  obtain ⟨actual, ⟨hrun, -⟩, -, hcold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  have hfar : ({ row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } } :
      conn.Conn Bf Rn).send_cold.path_mss = seq.FAR := by
    change row'.send_cold.path_mss = seq.FAR
    rw [hcold]; simp [conn.SendCold.EMPTY]
  exact TcpLayerTopRowPath.RowPathCong.fresh hfar (fun cfg => by
    rw [hproto']
    simpa using TcpLayerTopRowPath.pathLimit_append_quiet cfg [] [.received rx]
      (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩))

/-- `RecordsInv` preserved across a `SYN-SENT` `dropSilent` arrival. -/
theorem recordsInv_synSent_drop {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} (eff : U64) (ow : Bool)
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (hss : row.state = .SynSent)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := eff, owes := ow }))
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .dropSilent)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RecordsInv laws s' cs' := by
  refine recordsInv_step_named hold hrows count other hcs'_other hslot at_row (fun old => ?_)
  have hid : slotRecordId at_ ({ row with now := eff, owes := ow } : conn.Conn Bf Rn) = slotRecordId at_ row := rfl
  rw [hid, hcs'_nm]; rw [hcs_nm] at old
  exact lastRecords_synSent_drop eff ow old hss hle hact hag hlog

end

#print axioms arriveOblRecords_of_rowBump
#print axioms arriveOblPlus_of_rowsSame
#print axioms arriveOblPlus_of_rowBump
#print axioms recordsInv_gone_named
#print axioms recordsInv_of_closed_or_listen
#print axioms witness_of_rows_clock_rep
#print axioms tcpTopRel_of_owed_view_eq_with
#print axioms witness_of_non_conn_ev
#print axioms replace_listen_row_now_with
#print axioms selected_listener_dispatch_arrive
#print axioms rowSackCong_accept_syn
#print axioms rowPathCong_accept_syn
#print axioms recordsInv_synSent_drop
end TcpLayerTopRowsInvPlusArrive
