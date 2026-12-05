import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec TcpLayerTopClosePull
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseReports TcpLayerTopCloseStale

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopClosePullStep

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Phase 3 (close): `Takes.pull` step (`pull_core`)

Proves the `Takes.pull` transition of `TcpLayerTopAssembly.Phase3Close` for all
valid configs, arenas, memory, and keys:

* When `s.reports_owed = false`: `pull` returns `(.Nothing, s)` with `es = []`.
* When `s.reports_owed = true` and no row has a report: `pull` steps the clock
  to `max s.clock now`, clears `reports_owed`, leaves every row unchanged
  (since `pending = true ↔ rowPendingReports ≠ [] ↔ firstReport ≠ none`), and
  logs `[.clockTick (r.clock l now)]`.
* When `s.reports_owed = true` and row `i` holds a report `rep`: `pull` steps
  the clock, takes `rep` from row `i`, keeps `reports_owed = true`, and logs
  `[.pullReport (r.clock l now) (slotRecordId i r) (tcpReportOf tr')]`.

`pull_core` proves the entire `pull_step` obligation up to the `m.refused`
continuation (which will plug in `CallsEv.upperRefusal` as soon as it lands).
-/

/-! ## `skim` is the identity on every row of a `TcpTopRel` state -/

theorem skim_eq_self {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h) {j : Usize} {o : Option (conn.Conn Bf Rn)}
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok o) :
    skim o = o := by
  cases o with
  | none => rfl
  | some r =>
    unfold skim
    by_cases hcond : r.reports.pending = true ∧ firstReport r.reports = none
    · obtain ⟨hpend, hfirst⟩ := hcond
      obtain ⟨_, _, _, hp1, -⟩ := hrel.host_queue.pending_reports_match
      have hne := (hp1 j r (slot_of_row hrel hrow)).mp hpend
      exact absurd ((firstReport_none_iff r).mp hfirst) hne
    · simp [hcond]

theorem skimmed_rows_eq {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h) {t' : Rw} {lo hi : Nat}
    (hsk : Skimmed mem s.rows t' lo hi) (j : Usize) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  by_cases hrange : lo ≤ j.val ∧ j.val < hi
  · obtain ⟨o, hrow, -, hrow'⟩ := (hsk.2 j).1 hrange.1 hrange.2
    rw [hrow', hrow, skim_eq_self hrel hrow]
  · exact (hsk.2 j).2 hrange

/-! ## Neutral `clockTick` step when `pull_report` finds nothing -/

theorem neutral_clockTick (t : Nat) : Neutral (CallsEv.clockTick (Message := Msg) t) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => nomatch h⟩

theorem kept_clockTick (rb : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    (hlt : (tcpHostForm rb key).latest l ≤ t)
    (hk : Kept (tcpHostForm rb key) tcpReading l h) :
    Kept (tcpHostForm rb key) tcpReading (l ++ [.clockTick t]) h := by
  obtain ⟨hal, hbe, hab, hu, hd⟩ := hk
  refine ⟨allowed_neutral rb key (neutral_clockTick t) rfl hlt hal, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, hbe]; simp [tcpHostForm, HostCalls.form, CallsEv.below]
  · rw [List.flatMap_append, hab]; simp [tcpHostForm, HostCalls.form, CallsEv.above]
  · have hm : (tcpHostForm rb key).madeUp (l ++ [.clockTick t]) = (tcpHostForm rb key).madeUp l := by
      unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; simp [tcpHostForm, HostCalls.form, CallsEv.up]
    rw [hm]; exact hu
  · have hm : (tcpHostForm rb key).madeDown (l ++ [.clockTick t]) = (tcpHostForm rb key).madeDown l := by
      unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; simp [tcpHostForm, HostCalls.form, CallsEv.down]
    rw [hm]; exact hd

/-! ## `RowMatchesInc` and `SlotWf` across changing only `row.reports` (preserving the typed report setting) -/

theorem rmi_reports {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : conn.Reports} (hen : ({ r with reports := rs } : conn.Conn Bf Rn).settings.reports = r.settings.reports)
    (h : RowMatchesInc lwB lwE l nm r inc) (hl : toHostLog l' = toHostLog l) :
    RowMatchesInc lwB lwE l' nm { r with reports := rs } inc :=
  { h with
    in_names := by rw [hl]; exact h.in_names
    listen_sync := by rw [hl]; exact h.listen_sync
    syn_recv_listen_carried := by rw [hl]; exact h.syn_recv_listen_carried
    settings_sync := by
      have _ := hen
      exact h.settings_sync }

theorem slotWf_reports {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {rs : conn.Reports} (hen : ({ r with reports := rs } : conn.Conn Bf Rn).settings.reports = r.settings.reports)
    (h : SlotWf laws config cs l i r) (hl : toHostLog l' = toHostLog l) :
    SlotWf laws config cs l' i { r with reports := rs } := by
  have a15 := h.listener
  have a16 := h.connected
  refine { h with
      listener := ?_
      connected := ?_ }
  · intro hst
    obtain ⟨w, inc, h1, h2, h3⟩ := a15 hst
    exact ⟨w, inc, h1, rmi_reports hen h2 hl, h3⟩
  · intro hf
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, inc, h1, h2, h3⟩ := a16 hf
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, inc, h1, rmi_reports hen h2 hl, h3⟩

/-! ## `Kept` across `pullReport` -/

theorem kept_pullReport (rb : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    {prs prs' : List (Nat × Report)}
    (hprs : pendingReports l = some prs)
    (rr : fictionet_interface_streams.tcp.TcpRowReport)
    (hrem : removeReport (tcpNameId rr.name) (tcpReportOf rr.report) prs = some prs')
    (hlt : (tcpHostForm rb key).latest l ≤ t)
    (hk : Kept (tcpHostForm rb key) tcpReading l h) :
    Kept (tcpHostForm rb key) tcpReading
      (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)])
      (h ++ [.up (.record (.Report rr))]) := by
  obtain ⟨hal, hbe, hab, hu, hd⟩ := hk
  obtain ⟨h1, h2, -, h4, hicmp, hthrottle⟩ := hal
  have hhost : toHostLog (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
      toHostLog l := by rw [toHostLog_append]; simp [toHostLog]
  have howed : owedState (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
      owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  have hpend : pendingReports (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
      some prs' := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp [pendingReportsFrom, reportsStep, hrem]
  have hnd : NonDecreasing (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) := by
    have := nonDecreasing_insert (l := l) (m := [])
      (e := .pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)) (t := t)
      (by simpa using h4) rfl
      (fun x hx tx htx => Nat.le_trans (time_le_latest rb key l x hx tx htx) hlt)
      (fun x hx => by cases hx)
    simpa using this
  refine ⟨⟨?_, by rw [howed]; exact h2, ⟨prs', hpend⟩, hnd, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show (HostForm.form Msg _ key 0 tcpEndpointConfig).Allowed (toHostLog _); rw [hhost]; exact h1
  · exact unmatchedIcmpOk_append hicmp (by
      intro e he t' err same
      rw [List.mem_singleton] at he
      subst e
      cases same)
  · simpa only [HostChallengeThrottleOk, hhost] using hthrottle
  · rw [List.flatMap_append, hbe, tookBelow_append]
    simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow]
  · rw [List.flatMap_append, hab, tookAbove_append]
    simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove]
  · have hups : ups (h ++ [.up (.record (.Report rr))]) = ups h ++ [.record (.Report rr)] := by
      simp [ups, List.filterMap_append, Ev.asUp]
    have hmade : (tcpHostForm rb key).madeUp
        (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
        (tcpHostForm rb key).madeUp l ++ [.user (tcpNameId rr.name) (.report (tcpReportOf rr.report))] := by
      unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; rfl
    rw [hups, hmade]
    exact forall₂_append hu (.cons rfl .nil)
  · have hdowns : downs (h ++ [.up (.record (.Report rr))]) = downs h := by
      simp [downs, List.filterMap_append, Ev.asDown]
    have hmade : (tcpHostForm rb key).madeDown
        (l ++ [.pullReport t (tcpNameId rr.name) (tcpReportOf rr.report)]) =
        (tcpHostForm rb key).madeDown l := by
      unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; simp [tcpHostForm, HostCalls.form, CallsEv.down]
    rw [hdowns, hmade]; exact hd

/-! ## `TcpTopRel` after `pull_report` returns `.Nothing` (clearing `reports_owed`) -/

theorem rel_pull_nothing {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    {now1 : U64} {t' : Rw} {count : Usize}
    (hnow : s.clock.val ≤ now1.val) (hfar : now1.val < seq.FAR.val)
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hsk : Skimmed mem s.rows t' 0 count.val)
    (tEv : Nat) (htEv : tEv = now1.val)
    (hlt : (tcpHostForm config.receive_bytes key).latest l ≤ tEv) :
    TcpTopRel mem laws config key { s with clock := now1, rows := t', reports_owed := false }
      (l ++ [.clockTick tEv]) h := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t', reports_owed := false }
  let l' : List (CallsEv Msg) := l ++ [.clockTick tEv]
  have hrowEq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := skimmed_rows_eq hrel hsk
  have hslotIff : ∀ j r, SlotSome mem s' j r ↔ SlotSome mem s j r := by
    intro j r
    constructor
    · rintro ⟨n, hn, hj, hr⟩
      exact ⟨n, by rw [← hsk.1]; exact hn, hj, by rw [← hrowEq j]; exact hr⟩
    · rintro ⟨n, hn, hj, hr⟩
      exact ⟨n, by rw [hsk.1]; exact hn, hj, by rw [hrowEq j]; exact hr⟩
  have hne := neutral_clockTick tEv
  have hh := toHostLog_neutral hne l []
  have ho := owedState_neutral hne l []
  have hp := pendingReports_neutral hne l []
  simp only [List.append_nil] at hh ho hp
  have hlatle : (tcpHostForm config.receive_bytes key).latest l ≤
      (tcpHostForm config.receive_bytes key).latest l' := by
    rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
  have hlatEq : s'.clock.val = (tcpHostForm config.receive_bytes key).latest l' := by
    show now1.val = _
    rw [TcpLayerTopCloseLog.latest_append, latest_single]
    have h1 := hrel.clock_inv.clock_eq
    change now1.val = max ((tcpHostForm config.receive_bytes key).latest l) tEv
    omega
  have hk := kept_clockTick config.receive_bytes key hlt hrel.kept
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l' :=
    fun _ _ hx => List.mem_append_left _ hx
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) :=
    recoverable_drop_neutral config.receive_bytes key hne (fun _ _ h => nomatch h) hlatle
  have hnoPend : ∀ j r, SlotSome mem s' j r → r.reports.pending = false := by
    intro j r hsl
    have hsl0 := (hslotIff j r).mp hsl
    obtain ⟨n, hn, hj, hr⟩ := hsl0
    rw [hcount] at hn
    obtain rfl := Result.ok_injective hn
    obtain ⟨o, hro, hno, -⟩ := (hsk.2 j).1 (Nat.zero_le _) hj
    rw [hr] at hro
    obtain rfl := Result.ok_injective hro
    cases hp0 : r.reports.pending
    · rfl
    · have hfn := hno r rfl hp0
      obtain ⟨_, _, _, hp1, -⟩ := hrel.host_queue.pending_reports_match
      have hne0 := (hp1 j r ⟨count, hcount, hj, hr⟩).mp hp0
      exact absurd ((firstReport_none_iff r).mp hfn) hne0
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  have hactIff : ∀ j r inc, ActiveRowInc mem laws s' cs l' j r inc ↔
      ActiveRowInc mem laws s cs l j r inc := by
    intro j r inc
    constructor
    · rintro ⟨hsl, hst, hlast, hm⟩
      exact ⟨(hslotIff j r).mp hsl, hst, hlast, rmi_now hm hh.symm r.now (Nat.le_refl _)⟩
    · rintro ⟨hsl, hst, hlast, hm⟩
      exact ⟨(hslotIff j r).mpr hsl, hst, hlast, rmi_now hm hh r.now (Nat.le_refl _)⟩
  refine
    { kept := hk
      clock_inv := ?_
      host_queue := ?_
      witness := ⟨cs, ?_, ?_, ?_, ?_⟩
      no_wire_close := hh.symm ▸ hrel.no_wire_close
      no_rtt_cleared := hh.symm ▸ hrel.no_rtt_cleared
      open_first := hh.symm ▸ hrel.open_first }
  · refine hc.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
      case count => exact hsk.1
    · clock_rest
      case clock_lt_far => exact hfar
      case non_decreasing => exact hk.allowed.2.2.2.1
      case clock_eq => exact hlatEq
      case host_time_le =>
        rw [hh]; intro e he ta ht
        exact Nat.le_trans (hc.host_time_le e he ta ht) hnow
      case row_now_le =>
        exact fun j r hsl => Nat.le_trans (hc.row_now_le j r ((hslotIff j r).mp hsl)) hnow
      case row_ecn_hold_clock =>
        exact fun j r hsl => (hc.row_ecn_hold_clock j r ((hslotIff j r).mp hsl)).clock_mono hnow
      case row_fresh_isn =>
        exact fun j r hsl => (hc.row_fresh_isn j r ((hslotIff j r).mp hsl)).clock_mono hnow
  · obtain ⟨ost, ho', hlen, hk1, hnd, hab1, hab2⟩ := hq.owed_match
    obtain ⟨prs, hp', hpnd, hp1, hp2⟩ := hq.pending_reports_match
    refine
      { owed_match := ⟨ost, by rw [ho]; exact ho', hlen, hk1, hnd,
          fun nm entry hm => by
            obtain ⟨i, r, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hsl, hid, hre, hm'⟩ := hab1 nm entry hm
            exact ⟨i, r, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, (hslotIff i r).mpr hsl, hid, hre, hm'⟩,
          fun i r ends seqNo tos hop ts_p ts_v ts_e hsl hre =>
            hab2 i r ends seqNo tos hop ts_p ts_v ts_e ((hslotIff i r).mp hsl) hre⟩
        deferred_rows_sync := fun ⟨i, r, hsl, hst, hcold⟩ =>
          hq.deferred_rows_sync ⟨i, r, (hslotIff i r).mp hsl, hst, hcold⟩
        deferred_row_logged := fun i r hsl hst hcold =>
          hsub _ _ (hq.deferred_row_logged i r ((hslotIff i r).mp hsl) hst hcold)
        deferred_tw_live := fun i r hsl hst hcold =>
          (hq.deferred_tw_live i r ((hslotIff i r).mp hsl) hst hcold)
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := fun _ => hnoPend
        advice_owed_sound := fun hf i r hsl => hq.advice_owed_sound hf i r ((hslotIff i r).mp hsl)
        pending_reports_match := ⟨prs, by rw [hp]; exact hp', hpnd,
          fun i r hsl => hp1 i r ((hslotIff i r).mp hsl),
          fun nm rr => by
            rw [hp2]
            constructor
            · rintro ⟨i, r, hsl, hid, hin⟩
              exact ⟨i, r, (hslotIff i r).mpr hsl, hid, hin⟩
            · rintro ⟨i, r, hsl, hid, hin⟩
              exact ⟨i, r, (hslotIff i r).mp hsl, hid, hin⟩⟩ }
  · rw [hh]; exact hreads
  · refine
      (hrows.keep (fun i g hnm => by
          rw [hh] at hnm
          exact hnm)
      { count_ok := by
          obtain ⟨n, hn, hle⟩ := hrows.count_ok
          exact ⟨n, hsk.1.trans hn, hle⟩
        cold_mask_sound := fun i r hsl =>
          hrows.cold_mask_sound i r ((hslotIff i r).mp hsl)
        live_no_reset := fun i r hsl hst =>
          hrows.live_no_reset i r ((hslotIff i r).mp hsl) hst
        live_no_close_report := fun i r hsl hst =>
          hrows.live_no_close_report i r ((hslotIff i r).mp hsl) hst
        est_fin_none := fun i r hsl =>
          hrows.est_fin_none i r ((hslotIff i r).mp hsl)
        est_recv_fin := fun i r hsl =>
          hrows.est_recv_fin i r ((hslotIff i r).mp hsl)
        rx_shift_eq := fun i r hsl =>
          hrows.rx_shift_eq i r ((hslotIff i r).mp hsl)
        retrans_limits_wf := fun i r hsl =>
          hrows.retrans_limits_wf i r ((hslotIff i r).mp hsl)
        syn_una_iss_sync := fun i r hsl hft =>
          hrows.syn_una_iss_sync i r ((hslotIff i r).mp hsl) hft
        ts_offset_sync := fun i r hsl hft =>
          hrows.ts_offset_sync i r ((hslotIff i r).mp hsl) hft
        receive_shift_sync := fun i r hsl hft =>
          hrows.receive_shift_sync i r ((hslotIff i r).mp hsl) hft
        pre_sync_clean := fun i r hsl =>
          hrows.pre_sync_clean i r ((hslotIff i r).mp hsl)
        send_max_le_buf := fun i r hsl hft =>
          hrows.send_max_le_buf i r ((hslotIff i r).mp hsl) hft
        reopen_no_syn_data := by rw [hh]; exact hrows.reopen_no_syn_data
        all_syns_ws := by rw [hh]; exact hrows.all_syns_ws
        listen_start_clean := by rw [hh]; exact hrows.listen_start_clean
        slot_wf := fun i r hsl =>
          slotWf_now laws config (hrows.slot_wf i r ((hslotIff i r).mp hsl)) hh (Nat.le_refl _)
        closed_inc_ended := fun nm hnm inc hinc hnot => by
          rw [hh] at hnm
          obtain ⟨hend, ⟨net, hnet, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩, hack⟩ :=
            hrows.closed_inc_ended nm hnm inc hinc (by
              rintro ⟨i, r, hsl, hst, hid, hm⟩
              exact hnot ⟨i, r, (hslotIff i r).mpr hsl, hst, hid, rmi_now hm hh r.now (Nat.le_refl _)⟩)
          refine ⟨hend, ⟨net, hnet, h1, h2, h3, h5, h6, h7, h8, h9, h10⟩, fun hrec => ?_⟩
          obtain ⟨ha, hf⟩ := hack (hrecBack hrec)
          exact ⟨ackDeadlinesOkCalls_mono hsub ha, finishedAckOkCalls_mono hsub hf⟩
        unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
          hrows.unique_tcb i j r1 r2 hij ((hslotIff i r1).mp hs1) ((hslotIff j r2).mp hs2)
        unique_listen := fun i j r1 r2 hij hs1 hs2 =>
          hrows.unique_listen i j r1 r2 hij ((hslotIff i r1).mp hs1) ((hslotIff j r2).mp hs2)
        reopen_saved_sync := fun i r inc ha => hrows.reopen_saved_sync i r inc ((hactIff i r inc).mp ha) })
  · refine
      { rto_floor := fun i r inc ha => hnb.rto_floor i r inc ((hactIff i r inc).mp ha)
        persist_floor := fun i r inc ha => hnb.persist_floor i r inc ((hactIff i r inc).mp ha)
        persist_at_una := fun i r inc ha =>
          (hnb.persist_at_una i r inc ((hactIff i r inc).mp ha)).clock_mono hnow
        time_wait_exact := fun i r inc ha => hnb.time_wait_exact i r inc ((hactIff i r inc).mp ha)
        time_wait_only := fun i r hsl => hnb.time_wait_only i r ((hslotIff i r).mp hsl)
        user_timeout_valid := fun i r hsl => hnb.user_timeout_valid i r ((hslotIff i r).mp hsl)
        idle_positive_and_eligible := fun i r hsl =>
          hnb.idle_positive_and_eligible i r ((hslotIff i r).mp hsl)
        idle_deadlines_exact := fun i r hsl =>
          hnb.idle_deadlines_exact i r ((hslotIff i r).mp hsl)
        rtt_min_floor := fun i r hsl =>
          hnb.rtt_min_floor i r ((hslotIff i r).mp hsl)
        timers_wake_eq := fun i r hsl => hnb.timers_wake_eq i r ((hslotIff i r).mp hsl) }
  · refine
      { owed_conn_replies := fun i r inc ha =>
          hdue.owed_conn_replies i r inc ((hactIff i r inc).mp ha)
        active_open_syn_due := fun i r inc ha hss hnx =>
          (hdue.active_open_syn_due i r inc ((hactIff i r inc).mp ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnow _))⟩)
        ack_deadline_armed := fun i r inc idx rx ha hrx hneed hnot => by
          obtain ⟨h1, h2, h3, h4⟩ :=
            hdue.ack_deadline_armed i r inc idx rx ((hactIff i r inc).mp ha) hrx hneed hnot
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with h4 | ⟨h4a, h4b, h4c⟩ | h4
          · exact Or.inl h4
          · exact Or.inr (Or.inl ⟨h4a, h4b, h4c.imp (ackDeferredBelow_mono hsub) (fun h => Nat.le_trans h hnow)⟩)
          · exact Or.inr (Or.inr h4)
        unacked_rto_armed := fun i r inc t0 ha ht0 => by
          obtain ⟨h1, h2⟩ := hdue.unacked_rto_armed i r inc t0 ((hactIff i r inc).mp ha) ht0
          refine ⟨h1, ?_⟩
          rcases h2 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (h2.clock_mono hnow))
        unacked_retransmit_armed := fun i r inc ha hlt => by
          rcases hdue.unacked_retransmit_armed i r inc ((hactIff i r inc).mp ha) hlt with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl (h2.clock_mono hnow))
          · exact Or.inr (Or.inr h2)
        zwp_armed := fun i r inc b ha hpw hbuf => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed i r inc b ((hactIff i r inc).mp ha) hpw hbuf
          refine ⟨fun he => ?_, fun he => ?_⟩
          · rcases h1 he with h | h | hrt_zwp | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (h.clock_mono hnow)))
          · rcases h2 he with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h.clock_mono hnow))
        fin_queued_ready := fun i r inc ha =>
          hdue.fin_queued_ready i r inc ((hactIff i r inc).mp ha)
        fin_queued_progress := fun i r inc ha hf => by
          rcases hdue.fin_queued_progress i r inc ((hactIff i r inc).mp ha) hf with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hnow _))))
        unsent_progress := fun i r inc ha hft hne hbuf huna => by
          rcases hdue.unsent_progress i r inc ((hactIff i r inc).mp ha) hft hne hbuf huna with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hnow _)))
        pending_reset_tracked := fun i r hsl =>
          hdue.pending_reset_tracked i r ((hslotIff i r).mp hsl)
        pending_report_pullable := fun i r inc ha hno =>
          absurd ha.2.2.2.no_pending_obl hno }

/-! ## Complete `Phase3Close.pull_step` (including `Takes.refused` via `CallsEv.upperRefusal`) -/

theorem neutral_upperRefusal (t : Nat) : Neutral (.upperRefusal t) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => nomatch h⟩

theorem kept_upperRefusal (rb : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    (why : Ur) (hlt : (tcpHostForm rb key).latest l ≤ t)
    (hk : Kept (tcpHostForm rb key) tcpReading l h) :
    Kept (tcpHostForm rb key) tcpReading (l ++ [.upperRefusal t]) (h ++ [.above (.refusal why)]) := by
  obtain ⟨hal, hbe, hab, hu, hd⟩ := hk
  refine ⟨allowed_neutral rb key (neutral_upperRefusal t) rfl hlt hal, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, hbe, tookBelow_append]
    simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow]
  · rw [List.flatMap_append, hab, tookAbove_append]
    simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove, tcpReading]
  · have hups : ups (h ++ [.above (.refusal why)]) = ups h := by
      simp [ups, List.filterMap_append, Ev.asUp]
    have hmade : (tcpHostForm rb key).madeUp (l ++ [.upperRefusal t]) =
        (tcpHostForm rb key).madeUp l := by
      unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
      simp [tcpHostForm, HostCalls.form, CallsEv.up]
    rw [hups, hmade]; exact hu
  · have hdowns : downs (h ++ [.above (.refusal why)]) = downs h := by
      simp [downs, List.filterMap_append, Ev.asDown]
    have hmade : (tcpHostForm rb key).madeDown (l ++ [.upperRefusal t]) =
        (tcpHostForm rb key).madeDown l := by
      unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
      simp [tcpHostForm, HostCalls.form, CallsEv.down]
    rw [hdowns, hmade]; exact hd

theorem step_refl {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h) :
    Step mem s s where
  key := rfl
  owed := rfl
  owed_len := rfl
  owed_start := rfl
  turn := rfl
  deferred_mask := rfl
  deferred_at := rfl
  reports_owed := rfl
  advice_owed := rfl
  clock_le := Nat.le_refl _
  count := rfl
  back := fun j r hr => ⟨r, hr, rfl, Nat.le_refl _,
    hrel.clock_inv.row_now_le j r (by
      obtain ⟨cs, -, hrows, -, -⟩ := hrel.witness
      obtain ⟨n, hn, -⟩ := hrows.count_ok
      refine ⟨n, hn, ?_, hr⟩
      by_contra hlt
      have h0 := laws.rows.2.2.1 s.rows n j hn (by omega)
      rw [hr] at h0
      exact absurd (Result.ok_injective h0) (by simp))⟩
  fwd := fun j r hr => ⟨r, hr, rfl, Nat.le_refl _,
    hrel.clock_inv.row_now_le j r (by
      obtain ⟨cs, -, hrows, -, -⟩ := hrel.witness
      obtain ⟨n, hn, -⟩ := hrows.count_ok
      refine ⟨n, hn, ?_, hr⟩
      by_contra hlt
      have h0 := laws.rows.2.2.1 s.rows n j hn (by omega)
      rw [hr] at h0
      exact absurd (Result.ok_injective h0) (by simp))⟩

end TcpLayerTopClosePullStep
