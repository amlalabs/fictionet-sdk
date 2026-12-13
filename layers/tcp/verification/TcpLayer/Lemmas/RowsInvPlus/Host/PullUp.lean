import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Close.Pull.Step.PullStep
import TcpLayer.Lemmas.Close.Pull.Step.RelPullNothing
import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.Unblocked
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusHost: pull: the rows witness after a pull up, pull_core_plus and pull_step_plus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 3: `pull` (`pull_core_plus`, `pull_step_plus`, `pull_of_same_hostLog`) -/

section Pull

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem pull_keeps_close_report_none (row : conn.Conn Bf Rn) (remaining : conn.Reports)
    (before : row.reports.close = .None) {report : Report}
    (reports : rowPendingReports row = report :: rowPendingReports { row with reports := remaining }) :
    remaining.close = .None := by
  have noClose : ∀ r, (r = .closedNormally ∨ r = .aborted ∨ r = .refused ∨
      r = .userTimeout ∨ r = .closing) → r ∉ rowPendingReports { row with reports := remaining } := by
    intro r kind member
    have oldMember : r ∈ rowPendingReports row := by rw [reports]; exact List.mem_cons_of_mem _ member
    unfold rowPendingReports at oldMember
    rw [before] at oldMember
    simp only [List.nil_append, List.mem_append] at oldMember
    rcases oldMember with ((h | h) | h) | h <;>
      (split at h <;> simp at h; subst r; rcases kind with k | k | k | k | k <;> cases k)
  cases h : remaining.close with
  | None => rfl
  | Normal => exact absurd (by simp [rowPendingReports, h]) (noClose .closedNormally (Or.inl rfl))
  | Aborted => exact absurd (by simp [rowPendingReports, h]) (noClose .aborted (Or.inr (Or.inl rfl)))
  | Refused => exact absurd (by simp [rowPendingReports, h]) (noClose .refused (Or.inr (Or.inr (Or.inl rfl))))
  | UserTimeout => exact absurd (by simp [rowPendingReports, h]) (noClose .userTimeout (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | Closing => exact absurd (by simp [rowPendingReports, h]) (noClose .closing (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- A pull can change the reports of the slot it reads. -/
def PullRowsFrame (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row', SlotSome mem after i row' →
    ∃ row, SlotSome mem before i row ∧ ∃ reports, row' = { row with reports := reports }

private theorem pullRowsFrame_of_same {before after : Tcp M Bf Rn Rw Ow}
    (slots : ∀ i row, SlotSome mem after i row → SlotSome mem before i row) :
    PullRowsFrame mem before after :=
  fun i row slot => ⟨row, slots i row slot, row.reports, rfl⟩

private theorem rowsWitnessAt_of_pull_up
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key cookieKey deviceMtu s l cs)
    {now1 : U64} {t' tr : Rw} {i : Usize} {r : conn.Conn Bf Rn}
    {rep : conn.Report} {rs : conn.Reports}
    {tr' : fictionet_interface_streams.tcp.TcpReport}
    (hnow : s.clock.val ≤ now1.val) (hfar : now1.val < seq.FAR.val)
    (hsk : TcpLayerTopClosePull.Skimmed mem s.rows tr 0 i.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r))
    (hpend : r.reports.pending = true)
    (htake : conn.Conn.take_report mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok (some rep, { r with reports := rs }))
    (hct : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tr)
    (hrows' : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
      if j = i then ok (some { r with reports := rs })
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tr j)
    (htr : tcp_report_of rep = ok tr')
    (hsro : s.reports_owed = true)
    (tEv : Nat) (htEv : tEv = now1.val)
    (hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ tEv) :
    let rr : fictionet_interface_streams.tcp.TcpRowReport :=
      { «name» := { row := i, generation := r.generation }, report := tr' }
    ∃ prs prs', pendingReports l = some prs ∧ TcpLayerTopCloseReports.NoDupSlot prs ∧
      removeReport (tcpNameId rr.name) (tcpReportOf rr.report) prs = some prs' ∧
      TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := now1, rows := t', reports_owed := s.reports_owed }
        (l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)])
        (h ++ [.up (.record (.Report rr))]) ∧
      RowsWitnessAt mem laws config key cookieKey deviceMtu { s with clock := now1, rows := t', reports_owed := s.reports_owed }
        (l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)]) cs ∧
      PullRowsFrame mem s { s with clock := now1, rows := t', reports_owed := s.reports_owed } := by
  let rr : fictionet_interface_streams.tcp.TcpRowReport :=
    { «name» := { row := i, generation := r.generation }, report := tr' }
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t', reports_owed := s.reports_owed }
  obtain ⟨reads, ⟨rows, records⟩, notBefore, due⟩ := witness
  obtain ⟨prs, prs', matched, noDup, popped, rel', reads', rows', notBefore', due', update⟩ :=
    TcpLayerTopClosePullStep.rel_pull_up_with rel reads rows notBefore due hnow hfar hsk hrow
      hpend htake hct hrows' htr hsro tEv htEv hlt
  have selected : SlotSome mem s i r := TcpLayerTopCloseStale.slot_of_row rel hrow
  have records' : RecordsInv deviceMtu laws s' cs := by
    intro j row present
    rcases (TcpLayerTopTimersTickFrame.slot_cases update selected j row).mp present with changed | unchanged
    · obtain ⟨sameSlot, sameRow⟩ := changed
      subst j; subst row
      exact lastRecords_with_owes_cold_reports r.owes r.cold_mask rs (records i r selected) id rfl
    · obtain ⟨_, old⟩ := unchanged
      exact records j row old
  have frame : PullRowsFrame mem s s' := by
    intro j row present
    rcases (TcpLayerTopTimersTickFrame.slot_cases update selected j row).mp present with changed | unchanged
    · obtain ⟨sameSlot, sameRow⟩ := changed
      subst j; subst row
      exact ⟨r, selected, rs, rfl⟩
    · obtain ⟨_, old⟩ := unchanged
      exact ⟨row, old, row.reports, rfl⟩
  exact ⟨prs, prs', matched, noDup, popped, rel', ⟨reads', ⟨rows', records'⟩, notBefore', due'⟩, frame⟩

private theorem pull_core_plus_at {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key cookieKey deviceMtu s l cs) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ p s' es, m.pull s now = ok (p, s') ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      RowsWitnessAt mem laws config key cookieKey deviceMtu s' (l ++ es) cs ∧ PullRowsFrame mem s s' := by
  dsimp only
  have hspec := TcpLayerTopClosePull.takes_pull_spec mem s now
  cases hro : s.reports_owed
  · rw [hro] at hspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec
    refine ⟨.Nothing, s, [], hspec, ?_, ?_, (fun hrec => by simpa using hrec), ?_,
      pullRowsFrame_of_same (fun _ _ slot => slot)⟩
    · simpa [pulled] using H
    · intro e he; cases he
    · simpa using witness
  · obtain ⟨count, hcount, -⟩ := witness.2.1.1.count_ok
    let now1 : U64 := if s.clock.val < (TcpLayerStepClock.clockAt now).val then TcpLayerStepClock.clockAt now else s.clock
    have hnow1Val : now1.val = max s.clock.val (callTime now) := by
      have := TcpLayerStepClock.clockAt_val now
      dsimp only [now1]; split <;> omega
    have hnow1Clk : now1.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hnow1Val, H.clock_inv.clock_eq]
      change max ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) (callTime now) =
        max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
      omega
    have hnowLe : s.clock.val ≤ now1.val := by omega
    have hfar : now1.val < seq.FAR.val := by rw [hnow1Clk]; exact H.clock_inv.call_lt_far now
    have hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ now1.val := by
      rw [← H.clock_inv.clock_eq]; exact hnowLe
    have hs1 : (if s.clock.val < (TcpLayerStepClock.clockAt now).val then { s with clock := TcpLayerStepClock.clockAt now } else s) =
        { s with clock := now1 } := by
      dsimp only [now1]; split <;> rfl
    rw [hs1] at hspec
    have hif : (if s.reports_owed = true then Tcp.pull_report mem { s with clock := now1 }
        else ok (.Nothing, s)) = Tcp.pull_report mem { s with clock := now1 } := by
      rw [hro]; rfl
    rw [hif] at hspec
    obtain ⟨p, t', b', hpr, hout⟩ :=
      TcpLayerTopClosePull.pull_report_spec mem laws.rows { s with clock := now1 } count hcount
    rw [hpr] at hspec
    rcases hout with ⟨rfl, rfl, hsk⟩ |
      ⟨i, r0, rep, rs, tr, -, -, hsk, hrow, hpend, -, htake, hct, hrows', rfl, tr', htr, rfl⟩
    · let tEv := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
      have hRel' := TcpLayerTopClosePullStep.rel_pull_nothing H.toRel hnowLe hfar hcount hsk
        tEv hnow1Clk.symm (Nat.le_max_right _ _)
      have hrowEq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
        TcpLayerTopClosePullStep.skimmed_rows_eq H.toRel hsk
      have hneu : TcpLayerTopCloseLog.Neutral (.clockTick tEv) :=
        ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
      have hlatle : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [.clockTick tEv]) := by
        rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
      have witness' : RowsWitnessAt mem laws config key cookieKey deviceMtu
          { s with clock := now1, rows := t', reports_owed := false }
          (l ++ [.clockTick tEv]) cs :=
        rowsWitnessAt_of_same_rows_same_hostLog witness hsk.1
          (slotSome_iff_of_rows hsk.1 hrowEq)
          (by rw [toHostLog_append]; simp [toHostLog]) hnowLe
          (fun _ _ hx => List.mem_append_left _ hx)
          (TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
            (fun _ _ h0 => nomatch h0) hlatle)
      refine ⟨.Nothing, { s with clock := now1, rows := t', reports_owed := false },
        [.clockTick tEv], hspec, by simpa [pulled] using plus_of_rowsWitness hRel' witness',
        ?_, ?_, witness', pullRowsFrame_of_same (fun i row => (slotSome_iff_of_rows hsk.1 hrowEq i row).mp)⟩
      · intro e he t' ht'; rw [List.mem_singleton] at he; subst he; cases ht'; rfl
      · exact TcpLayerTopCloseLog.onTime_neutral config.receive_bytes key hneu rfl (Nat.le_max_right _ _)
    · let rr : fictionet_interface_streams.tcp.TcpRowReport :=
        { «name» := { row := i, generation := r0.generation }, report := tr' }
      obtain ⟨prs, prs', hprs, hndSlot, hrem, rel', witness', frame⟩ :=
        rowsWitnessAt_of_pull_up H.toRel witness hnowLe hfar hsk hrow hpend htake hct hrows' htr hro
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) hnow1Clk.symm (Nat.le_max_right _ _)
      refine ⟨.Up (.Report rr), { s with clock := now1, rows := t', reports_owed := s.reports_owed },
        [.pullReport ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          (tcpNameId rr.name) (tcpReportOf rr.report)],
        ?_, plus_of_rowsWitness rel' witness', ?_, ?_, witness', frame⟩
      · simpa [hro] using hspec
      · intro e he t' ht'; rw [List.mem_singleton] at he; subst he; cases ht'; rfl
      · exact TcpLayerTopCloseReports.onTime_pullReport config.receive_bytes key hprs hndSlot hrem
          (Nat.le_max_right _ _)

theorem pull_core_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ p s' es, m.pull s now = ok (p, s') ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨_, witness⟩ := H.witness
  obtain ⟨p, s', es, run, rel, atTime, onTime, _, _⟩ := pull_core_plus_at now H witness
  exact ⟨p, s', es, run, rel, atTime, onTime⟩

/-- **Field 4 (`pull_step_plus`)**: exact `TcpTopInvPlus` twin of
`TcpLayerTopClosePullStep.pull_step`, including the `Takes.refused` branch. -/
theorem pull_step_plus_at {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key cookieKey deviceMtu s l cs) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopInvPlus mem laws config key cookieKey deviceMtu
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      RowsWitnessAt mem laws config key cookieKey deviceMtu s' (l ++ es) cs ∧ PullRowsFrame mem s s' ∧
      ∀ x, p = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
        RowsWitnessAt mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es') cs ∧ s'' = s' := by
  obtain ⟨p, s', es, hpull, hPlus', hAt, hOT, witness', frame⟩ := pull_core_plus_at now H witness
  refine ⟨p, s', es, hpull, hPlus', hAt, hOT, witness', frame, ?_⟩
  intro x hp why _
  subst hp
  let t' := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now
  have hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) ≤ t' := Nat.le_max_right _ _
  have hneu : TcpLayerTopCloseLog.Neutral (.upperRefusal t') :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
  have hnow_le : Machines.callTime now ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) := by
    have hes_ne : es ≠ [] := by
      intro hnil
      have hku := hPlus'.kept.up
      have hku0 := H.kept.up
      rw [hnil, List.append_nil] at hku
      have hlen1 := hku.length_eq
      have hlen0 := hku0.length_eq
      simp [pulled, ups, List.filterMap_append, Ev.asUp] at hlen0 hlen1
      omega
    cases hes : es with
    | nil => exact absurd hes hes_ne
    | cons e0 rest =>
      have hmem : e0 ∈ es := by rw [hes]; exact List.mem_cons_self
      have hsome : ∃ t0, e0.time = some t0 := by
        cases e0 with
        | host hev =>
          cases hev with
          | conn _ tx =>
            cases hx : tx.ev with
            | entry e => exact ⟨e.time, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
            | rebuilt e => exact ⟨e.time, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
            | dropped t _ _ => exact ⟨t, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
            | reset t _ _ => exact ⟨t, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
          | _ => exact ⟨_, rfl⟩
        | _ => exact ⟨_, rfl⟩
      obtain ⟨t0, ht0⟩ := hsome
      have ht0eq : t0 = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := hAt e0 hmem t0 ht0
      have hle0 := TcpLayerTopCloseLog.time_le_latest (cookieKey := cookieKey) (deviceMtu := deviceMtu) config.receive_bytes key (l ++ es) e0
        (List.mem_append_right _ hmem) t0 ht0
      rw [ht0eq] at hle0
      rw [← hes]
      exact Nat.le_trans (Nat.le_max_left (Machines.callTime now) _) hle0
  have ht'_eq : t' = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) := by
    dsimp only [t', Machines.Rfc.clock]; omega
  have hclk_eq : s'.clock.val =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es ++ [.upperRefusal t']) := by
    rw [show l ++ es ++ [.upperRefusal t'] = (l ++ es) ++ [.upperRefusal t'] from rfl,
      TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single]
    change s'.clock.val = max ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) t'
    rw [hPlus'.clock_inv.clock_eq, ht'_eq]; clock_max
  have hk' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ es ++ [.upperRefusal t']) (h ++ [.up (.record x), .above (.refusal why)]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hPlus'.kept
    have hal' := TcpLayerTopCloseLog.allowed_neutral config.receive_bytes key hneu rfl hlt hal
    refine ⟨hal', ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append, tookBelow_append]
      simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow, pulled]
    · rw [List.flatMap_append, hab, tookAbove_append, tookAbove_append]
      simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove, tcpReading, pulled]
    · have hups : ups (h ++ [.up (.record x), .above (.refusal why)]) = ups (h ++ pulled (.Up x)) := by
        simp [ups, pulled, List.filterMap_append, Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ es ++ [.upperRefusal t']) =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ es) := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [tcpHostForm, HostCalls.form, CallsEv.up]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.up (.record x), .above (.refusal why)]) = downs (h ++ pulled (.Up x)) := by
        simp [downs, pulled, List.filterMap_append, List.filterMap_cons, Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown (l ++ es ++ [.upperRefusal t']) =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown (l ++ es) := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [tcpHostForm, HostCalls.form, CallsEv.down]
      rw [hdowns, hmade]; exact hd
  have hlatle : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) ≤
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es ++ [.upperRefusal t']) := by
    have h := TcpLayerTopCloseLog.latest_append (cookieKey := cookieKey) (deviceMtu := deviceMtu) config.receive_bytes key (l ++ es) [.upperRefusal t']
    omega
  have hhh := TcpLayerTopCloseLog.toHostLog_neutral hneu (l ++ es) []
  have hho := TcpLayerTopCloseLog.owedState_neutral hneu (l ++ es) []
  have hhp := TcpLayerTopCloseLog.pendingReports_neutral hneu (l ++ es) []
  simp only [List.append_nil] at hhh hho hhp
  have hstep_refl : TcpLayerTopCloseFrame.Step mem s' s' :=
    { key := rfl, owed := rfl, owed_len := rfl, owed_start := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl, reports_owed := rfl, advice_owed := rfl,
      clock_le := Nat.le_refl _, count := rfl,
      back := fun j r hr => ⟨r, hr, rfl, Nat.le_refl _,
        hPlus'.clock_inv.row_now_le j r (by
          obtain ⟨_, -, hrows, -, -⟩ := hPlus'.witness
          obtain ⟨n, hn, -⟩ := hrows.1.count_ok
          refine ⟨n, hn, ?_, hr⟩
          by_contra hlt0
          have h0 := laws.rows.2.2.1 s'.rows n j hn (Nat.le_of_not_lt hlt0)
          rw [hr] at h0; cases ok_inj h0)⟩,
      fwd := fun j r hr => ⟨r, hr, rfl, Nat.le_refl _,
        hPlus'.clock_inv.row_now_le j r (by
          obtain ⟨_, -, hrows, -, -⟩ := hPlus'.witness
          obtain ⟨n, hn, -⟩ := hrows.1.count_ok
          refine ⟨n, hn, ?_, hr⟩
          by_contra hlt0
          have h0 := laws.rows.2.2.1 s'.rows n j hn (Nat.le_of_not_lt hlt0)
          rw [hr] at h0; cases ok_inj h0)⟩ }
  have hRel'' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es ++ [.upperRefusal t'])
      (h ++ [.up (.record x), .above (.refusal why)]) := by
    have hf := TcpLayerTopCloseFrame.frame laws config hPlus'.toRel hstep_refl
      ⟨hhh, hho, hhp, fun _ _ hx => List.mem_append_left _ hx, hk'.allowed.2.2.2.1⟩
      hclk_eq hPlus'.clock_inv.clock_lt_far (by simpa [pulled, List.append_assoc] using hk')
    simpa [pulled, List.append_assoc] using hf
  have witness'' := rowsWitnessAt_of_same_rows_same_hostLog witness' rfl (fun _ _ => Iff.rfl)
    hhh (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx)
    (TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
      (fun _ _ impossible => nomatch impossible) hlatle)
  refine ⟨s', [.upperRefusal t'], rfl, plus_of_rowsWitness hRel'' witness'', ?_, ?_, witness'', rfl⟩
  · intro e he t0 ht0; rw [List.mem_singleton] at he; subst he; cases ht0; rfl
  · exact TcpLayerTopCloseLog.onTime_neutral config.receive_bytes key hneu rfl hlt

theorem pull_step_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopInvPlus mem laws config key cookieKey deviceMtu
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨_, witness⟩ := H.witness
  obtain ⟨p, s', es, run, rel, atTime, onTime, _, _, refused⟩ := pull_step_plus_at now H witness
  refine ⟨p, s', es, run, rel, atTime, onTime, fun x up why admissible => ?_⟩
  obtain ⟨s'', es', refusal, rel', atRefusal, onRefusal, _, _⟩ := refused x up why admissible
  exact ⟨s'', es', refusal, rel', atRefusal, onRefusal⟩

end Pull

#print axioms pull_core_plus

#print axioms pull_step_plus

end TcpLayerTopRowsInvPlusHost
