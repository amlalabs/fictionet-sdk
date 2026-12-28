import RfcFormTcpCalls.PathAndReceive
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Effect.Tcp.TcpReportOf
import TcpLayer.Effect.Conn.IcmpReportNone
import TcpLayer.Effect.Conn.RefreshHasReport
import TcpLayer.Effect.Conn.TakeReport
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 3 (close): row reports as `take_report`, `rowPendingReports`, and `pendingReports`

Bridges `Conn::take_report` (`TcpLayerTopCloseSpec.firstReport`) to the frozen
invariant's `rowPendingReports` and `HostCalls.pendingReports`:

* `firstReport_none_iff`: `firstReport r.reports = none ↔ rowPendingReports r = []`.
* `take_report_pending`: taking a report from a pending row preserves the typed report setting,
  peels the exact head of `rowPendingReports` (translated via `tcp_report_of` and
  `tcpReportOf`), never leaves a duplicate of that report on the row, and updates
  `pending` to match `rowPendingReports ≠ []`.
* `noDupSlot_of_pending_match`: `HostQueueInv.pending_reports_match` implies no
  two distinct entries in `prs` share a record ID and coalescing report slot.
* `onTime_pullReport`: pulling an existing report from a `NoDupSlot` pending
  report list preserves `Recoverable` (`OnTime`) without needing any external
  recoverability lemma.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseReports

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowReports

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Bf Rn : Type}

theorem firstReport_none_iff (r : conn.Conn Bf Rn) :
    firstReport r.reports = none ↔ rowPendingReports r = [] := by
  unfold firstReport rowPendingReports
  cases r.reports.close <;> cases r.reports.urgent <;> cases r.reports.icmp.active <;>
    cases r.reports.r1 <;> by_cases ha : 0 < r.reports.abandoned.val <;> simp [ha]

private theorem take_report_pending_aux
    (iR : core.convert.AsRef Bf (Slice U8)) (iM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (c : conn.Conn Bf Rn) (hpend : c.reports.pending = true)
    (ha : 0 < c.reports.abandoned.val) :
    ∃ o rs', conn.Conn.take_report iR iM eR eM c = ok (o, { c with reports := rs' }) ∧
      ∀ rep' tr'', o = some rep' → tcp_report_of rep' = ok tr'' →
        ({ c with reports := rs' } : conn.Conn Bf Rn).settings.reports = c.settings.reports ∧
        rowPendingReports c = tcpReportOf tr'' :: rowPendingReports { c with reports := rs' } ∧
        tcpReportOf tr'' ∉ rowPendingReports { c with reports := rs' } ∧
        (rs'.pending = true ↔ rowPendingReports { c with reports := rs' } ≠ []) := by
  cases hc : c.reports.close <;>
    cases hu : c.reports.urgent <;>
    cases hi : c.reports.icmp.active <;>
    cases hr : c.reports.r1
  all_goals
    have hn := (rfl : reportNext c.reports = reportNext c.reports)
    conv at hn => rhs; simp [reportNext, hpend, hc, hu, hi, hr, ha]
    first
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.r1BeforeAbort hn), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.close hn
          (by simp [conn.Conn.refresh_has_report_eq]; exact rfl)), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.urgent hn
          (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.icmp hn
          (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.r1 hn
          (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.abandoned hn
          (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
    simp [hpend, hc, hu, hi, hr, ha, conn.IcmpReport.NONE_eq, TcpEffect.tcp_report_of_eq,
      rowPendingReports, tcpReportOf]
    rintro _ _ rfl htr''; obtain rfl := Result.ok_injective htr''; simp [tcpReportOf, ha]

private theorem take_report_pending_aux_zero
    (iR : core.convert.AsRef Bf (Slice U8)) (iM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (c : conn.Conn Bf Rn) (hpend : c.reports.pending = true)
    (ha : ¬ 0 < c.reports.abandoned.val) :
    ∃ o rs', conn.Conn.take_report iR iM eR eM c = ok (o, { c with reports := rs' }) ∧
      ∀ rep' tr'', o = some rep' → tcp_report_of rep' = ok tr'' →
        ({ c with reports := rs' } : conn.Conn Bf Rn).settings.reports = c.settings.reports ∧
        rowPendingReports c = tcpReportOf tr'' :: rowPendingReports { c with reports := rs' } ∧
        tcpReportOf tr'' ∉ rowPendingReports { c with reports := rs' } ∧
        (rs'.pending = true ↔ rowPendingReports { c with reports := rs' } ≠ []) := by
  cases hc : c.reports.close <;>
    cases hu : c.reports.urgent <;>
    cases hi : c.reports.icmp.active <;>
    cases hr : c.reports.r1
  all_goals
    have hn := (rfl : reportNext c.reports = reportNext c.reports)
    conv at hn => rhs; simp [reportNext, hpend, hc, hu, hi, hr, ha]
    first
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.clearPending hn), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.r1BeforeAbort hn), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.close hn
          (by simp [conn.Conn.refresh_has_report_eq]; exact rfl)), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.urgent hn
          (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.icmp hn
          (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
    | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
        (.r1 hn
          (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
    simp [hpend, hc, hu, hi, hr, ha, conn.IcmpReport.NONE_eq, TcpEffect.tcp_report_of_eq,
      rowPendingReports, tcpReportOf]
  all_goals (rintro _ _ rfl htr''; obtain rfl := Result.ok_injective htr''; simp [tcpReportOf])

theorem take_report_pending
    (iR : core.convert.AsRef Bf (Slice U8)) (iM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (c : conn.Conn Bf Rn) (rep : conn.Report) (rs : conn.Reports)
    (tr' : fictionet_interface_streams.tcp.TcpReport)
    (hpend : c.reports.pending = true)
    (htake : conn.Conn.take_report iR iM eR eM c = ok (some rep, { c with reports := rs }))
    (htr : tcp_report_of rep = ok tr') :
    ({ c with reports := rs } : conn.Conn Bf Rn).settings.reports = c.settings.reports ∧
    rowPendingReports c = tcpReportOf tr' :: rowPendingReports { c with reports := rs } ∧
    tcpReportOf tr' ∉ rowPendingReports { c with reports := rs } ∧
    (rs.pending = true ↔ rowPendingReports { c with reports := rs } ≠ []) := by
  have haux : ∃ o rs', conn.Conn.take_report iR iM eR eM c = ok (o, { c with reports := rs' }) ∧
      ∀ rep' tr'', o = some rep' → tcp_report_of rep' = ok tr'' →
        ({ c with reports := rs' } : conn.Conn Bf Rn).settings.reports = c.settings.reports ∧
        rowPendingReports c = tcpReportOf tr'' :: rowPendingReports { c with reports := rs' } ∧
        tcpReportOf tr'' ∉ rowPendingReports { c with reports := rs' } ∧
        (rs'.pending = true ↔ rowPendingReports { c with reports := rs' } ≠ []) := by
    by_cases ha : 0 < c.reports.abandoned.val
    · exact take_report_pending_aux iR iM eR eM c hpend ha
    · exact take_report_pending_aux_zero iR iM eR eM c hpend ha
  obtain ⟨o, rs', htr', hprop⟩ := haux
  rw [htake] at htr'
  obtain ⟨ho, hceq⟩ := Prod.mk.inj (Result.ok_injective htr')
  have hrs : rs' = rs := (congrArg conn.Conn.reports hceq).symm
  subst hrs
  exact hprop rep tr' ho.symm htr

theorem rowPendingReports_sameSlot_eq (r : conn.Conn Bf Rn) {a b : Report}
    (ha : a ∈ rowPendingReports r) (hb : b ∈ rowPendingReports r)
    (hs : sameReportSlot a b = true) : a = b := by
  unfold rowPendingReports at ha hb
  cases hc : r.reports.close <;> cases hu : r.reports.urgent <;>
    cases hi : r.reports.icmp.active <;> cases hr : r.reports.r1 <;>
    by_cases hab : 0 < r.reports.abandoned.val <;>
    simp [hc, hu, hi, hr, hab] at ha hb <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    simp [sameReportSlot] at hs ⊢

end RowReports

/-! ## `NoDupSlot` and `removeReport` / `upsertReport` under `List.Perm` -/

/-- No two distinct elements in `prs` share the same record ID and coalescing
report slot (`sameReportSlot`). -/
def NoDupSlot (prs : List (Nat × Report)) : Prop :=
  prs.Pairwise fun a b => ¬ (a.1 = b.1 ∧ sameReportSlot a.2 b.2 = true)

theorem sameReportSlot_symm {a b : Report} (h : sameReportSlot a b = true) :
    sameReportSlot b a = true := by
  cases a <;> cases b <;> simp [sameReportSlot] at h ⊢

theorem sameReportSlot_trans {a b c : Report}
    (h1 : sameReportSlot a b = true) (h2 : sameReportSlot b c = true) :
    sameReportSlot a c = true := by
  cases a <;> cases b <;> cases c <;> simp [sameReportSlot] at h1 h2 ⊢

theorem noDupSlot_perm {l₁ l₂ : List (Nat × Report)} (hp : l₁.Perm l₂) (h : NoDupSlot l₁) :
    NoDupSlot l₂ := by
  unfold NoDupSlot at *
  exact (List.Perm.pairwise_iff (fun {a b} hab ⟨h1, h2⟩ => hab ⟨h1.symm, sameReportSlot_symm h2⟩) hp).mp h

variable {M Bf Rn Rw Ow : Type}

theorem noDupSlot_of_sub {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {prs : List (Nat × Report)}
    (hnd : prs.Nodup)
    (hsub : ∀ nm r, (nm, r) ∈ prs →
      ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ r ∈ rowPendingReports row) :
    NoDupSlot prs := by
  unfold NoDupSlot
  induction prs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    refine List.Pairwise.cons ?_ (ih hnd.2 (fun nm r hm => hsub nm r (List.mem_cons_of_mem _ hm)))
    intro y hy ⟨hnm, hslot⟩
    obtain ⟨i1, r1, hs1, hid1, hr1⟩ := hsub x.1 x.2 List.mem_cons_self
    obtain ⟨i2, r2, hs2, hid2, hr2⟩ := hsub y.1 y.2 (List.mem_cons_of_mem _ hy)
    have hname : ({ row := i1, generation := r1.generation } :
        fictionet_interface_streams.tcp.TcpName) =
        { row := i2, generation := r2.generation } :=
      tcpNameId_inj (by rw [← slotRecordId, ← slotRecordId, hid1, hid2, hnm])
    have hi : i1 = i2 := congrArg fictionet_interface_streams.tcp.TcpName.row hname
    subst hi
    have hr : r1 = r2 := by
      obtain ⟨_, _, _, h1⟩ := hs1
      obtain ⟨_, _, _, h2⟩ := hs2
      rw [h1] at h2; exact Option.some.inj (Result.ok_injective h2)
    subst hr
    have heq : x.2 = y.2 := rowPendingReports_sameSlot_eq r1 hr1 hr2 hslot
    have hxy : x = y := Prod.ext hnm heq
    subst hxy
    exact hnd.1 hy

theorem noDupSlot_of_pending_match {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {prs : List (Nat × Report)}
    (hnd : prs.Nodup)
    (hmatch : ∀ nm r, (nm, r) ∈ prs ↔
      ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ r ∈ rowPendingReports row) :
    NoDupSlot prs :=
  noDupSlot_of_sub hnd (fun nm r hm => (hmatch nm r).mp hm)

/-! ### `removeReport` -/

theorem removeReport_of_mem {nm : Nat} {r : Report} {prs : List (Nat × Report)}
    (hmem : (nm, r) ∈ prs) :
    ∃ prs', removeReport nm r prs = some prs' ∧ prs.Perm ((nm, r) :: prs') := by
  induction prs with
  | nil => cases hmem
  | cons x xs ih =>
    rcases x with ⟨n, r'⟩
    simp only [removeReport]
    by_cases heq : n = nm ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact ⟨xs, rfl, List.Perm.refl _⟩
    · have hbf : ((n == nm) && (r' == r)) = false := by
        cases h1 : (n == nm) <;> cases h2 : (r' == r) <;> simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩ heq
      · obtain ⟨prs', hrem, hperm⟩ := ih h
        refine ⟨(n, r') :: prs', by simp [hrem], ?_⟩
        exact (List.Perm.cons (n, r') hperm).trans (List.Perm.swap _ _ _)

theorem removeReport_perm {nm : Nat} {r : Report} {prs prs' : List (Nat × Report)}
    (hrem : removeReport nm r prs = some prs') :
    prs.Perm ((nm, r) :: prs') := by
  induction prs generalizing prs' with
  | nil => simp [removeReport] at hrem
  | cons x xs ih =>
    rcases x with ⟨n, r'⟩
    simp only [removeReport] at hrem
    split at hrem
    · rename_i heq
      simp only [Option.some.injEq] at hrem
      subst hrem
      have h1 : n = nm := by
        have := (Bool.and_eq_true _ _).mp heq; exact beq_iff_eq.mp this.1
      have h2 : r' = r := by
        have := (Bool.and_eq_true _ _).mp heq; exact beq_iff_eq.mp this.2
      subst h1 h2
      exact List.Perm.refl _
    · cases hrec : removeReport nm r xs with
      | none => simp [hrec] at hrem
      | some rest' =>
        simp only [hrec, Option.map_some, Option.some.injEq] at hrem
        subst hrem
        exact (List.Perm.cons (n, r') (ih hrec)).trans (List.Perm.swap _ _ _)

theorem removeReport_nodup {nm : Nat} {r : Report} {prs prs' : List (Nat × Report)}
    (hnd : prs.Nodup) (hrem : removeReport nm r prs = some prs') :
    prs'.Nodup ∧ ∀ x, x ∈ prs' ↔ x ∈ prs ∧ x ≠ (nm, r) := by
  have hp := removeReport_perm hrem
  have hnd' : ((nm, r) :: prs').Nodup := (List.Perm.nodup_iff hp).mp hnd
  rw [List.nodup_cons] at hnd'
  refine ⟨hnd'.2, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨hp.symm.subset (List.mem_cons_of_mem _ hx), fun h => ?_⟩
    subst h
    exact hnd'.1 hx
  · rintro ⟨hx, hne⟩
    have hx' : x ∈ (nm, r) :: prs' := hp.subset hx
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact absurd rfl hne
    · exact hx'

theorem removeReport_of_perm {nm : Nat} {r : Report} {prs₁ prs₂ prs₁' : List (Nat × Report)}
    (hp : prs₁.Perm prs₂) (hrem : removeReport nm r prs₁ = some prs₁') :
    ∃ prs₂', removeReport nm r prs₂ = some prs₂' ∧ prs₁'.Perm prs₂' := by
  have hp1 := removeReport_perm hrem
  have hmem : (nm, r) ∈ prs₂ := hp.subset (hp1.symm.subset List.mem_cons_self)
  obtain ⟨prs₂', hrem2, hp2⟩ := removeReport_of_mem hmem
  exact ⟨prs₂', hrem2, (List.perm_cons (nm, r)).mp ((hp1.symm.trans hp).trans hp2)⟩

/-! ### `upsertReport` -/

theorem upsertReport_go_false {nm : Nat} {r : Report} :
    ∀ (prs : List (Nat × Report)),
      (upsertReport.go nm r prs).1 = false →
      (upsertReport.go nm r prs).2 = prs ∧
      ∀ p ∈ prs, ¬ (p.1 = nm ∧ sameReportSlot p.2 r = true)
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | (n, r') :: rest, h => by
    unfold upsertReport.go at h ⊢
    by_cases hm : (n == nm && sameReportSlot r' r) = true
    · simp [hm] at h
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨heq, hall⟩ := upsertReport_go_false rest h
      refine ⟨by rw [heq], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · intro ⟨h1, h2⟩
        dsimp only at h1 h2
        apply hm
        simp [h1, h2]
      · exact hall p hp

theorem upsertReport_go_true {nm : Nat} {r : Report} :
    ∀ (prs : List (Nat × Report)),
      (upsertReport.go nm r prs).1 = true →
      ∃ r0 rest', prs.Perm ((nm, r0) :: rest') ∧ sameReportSlot r0 r = true ∧
        (upsertReport.go nm r prs).2.Perm ((nm, r) :: rest')
  | [], h => by simp [upsertReport.go] at h
  | (n, r') :: rest, h => by
    unfold upsertReport.go at h ⊢
    by_cases hm : (n == nm && sameReportSlot r' r) = true
    · simp only [hm, ↓reduceIte] at h ⊢
      have h1 : n = nm := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm).1
      have h2 : sameReportSlot r' r = true := ((Bool.and_eq_true _ _).mp hm).2
      subst h1
      exact ⟨r', rest, List.Perm.refl _, h2, List.Perm.refl _⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨r0, rest', hp1, hs, hp2⟩ := upsertReport_go_true rest h
      exact ⟨r0, (n, r') :: rest',
        (List.Perm.cons (n, r') hp1).trans (List.Perm.swap _ _ _), hs,
        (List.Perm.cons (n, r') hp2).trans (List.Perm.swap _ _ _)⟩

theorem upsertReport_cases (prs : List (Nat × Report)) (nm : Nat) (r : Report) :
    ((∀ p ∈ prs, ¬ (p.1 = nm ∧ sameReportSlot p.2 r = true)) ∧
      (upsertReport prs nm r).Perm ((nm, r) :: prs)) ∨
    (∃ r0 rest', prs.Perm ((nm, r0) :: rest') ∧ sameReportSlot r0 r = true ∧
      (upsertReport prs nm r).Perm ((nm, r) :: rest')) := by
  unfold upsertReport
  cases h : (upsertReport.go nm r prs).1
  · obtain ⟨heq, hall⟩ := upsertReport_go_false prs h
    simp only [h, Bool.false_eq_true, ↓reduceIte, heq]
    exact Or.inl ⟨hall, List.perm_append_singleton (nm, r) prs⟩
  · obtain ⟨r0, rest', hp1, hs, hp2⟩ := upsertReport_go_true prs h
    simp only [h, ↓reduceIte]
    exact Or.inr ⟨r0, rest', hp1, hs, hp2⟩

theorem noDupSlot_upsert {prs : List (Nat × Report)} (hnd : NoDupSlot prs)
    (nm : Nat) (r : Report) : NoDupSlot (upsertReport prs nm r) := by
  rcases upsertReport_cases prs nm r with ⟨hall, hp⟩ | ⟨r0, rest', hp1, hs, hp2⟩
  · refine noDupSlot_perm hp.symm (List.Pairwise.cons ?_ hnd)
    intro p hp' ⟨h1, h2⟩
    dsimp only at h1 h2
    exact hall p hp' ⟨h1.symm, sameReportSlot_symm h2⟩
  · have hnd1 : NoDupSlot ((nm, r0) :: rest') := noDupSlot_perm hp1 hnd
    rw [NoDupSlot, List.pairwise_cons] at hnd1
    refine noDupSlot_perm hp2.symm (List.Pairwise.cons ?_ hnd1.2)
    intro p hp' ⟨h1, h2⟩
    exact hnd1.1 p hp' ⟨h1, sameReportSlot_trans hs h2⟩

theorem noDupSlot_remove {prs prs' : List (Nat × Report)} {nm : Nat} {r : Report}
    (hnd : NoDupSlot prs) (hrem : removeReport nm r prs = some prs') : NoDupSlot prs' := by
  have hnd1 : NoDupSlot ((nm, r) :: prs') := noDupSlot_perm (removeReport_perm hrem) hnd
  exact (List.pairwise_cons.mp hnd1).2

theorem upsertReport_perm {prs₁ prs₂ : List (Nat × Report)} (hnd : NoDupSlot prs₁)
    (hp : prs₁.Perm prs₂) (nm : Nat) (r : Report) :
    (upsertReport prs₁ nm r).Perm (upsertReport prs₂ nm r) := by
  rcases upsertReport_cases prs₁ nm r with ⟨hall1, hp1⟩ | ⟨r0, rest1, h1, hs1, h1'⟩
  · rcases upsertReport_cases prs₂ nm r with ⟨_, hp2⟩ | ⟨r2, rest2, h2, hs2, _⟩
    · exact hp1.trans ((List.Perm.cons (nm, r) hp).trans hp2.symm)
    · exfalso
      have hmem : (nm, r2) ∈ prs₁ := hp.symm.subset (h2.symm.subset List.mem_cons_self)
      exact hall1 (nm, r2) hmem ⟨rfl, hs2⟩
  · rcases upsertReport_cases prs₂ nm r with ⟨hall2, _⟩ | ⟨r2, rest2, h2, hs2, h2'⟩
    · exfalso
      have hmem : (nm, r0) ∈ prs₂ := hp.subset (h1.symm.subset List.mem_cons_self)
      exact hall2 (nm, r0) hmem ⟨rfl, hs1⟩
    · have hnd1 : NoDupSlot ((nm, r0) :: rest1) := noDupSlot_perm h1 hnd
      rw [NoDupSlot, List.pairwise_cons] at hnd1
      have hmem : (nm, r2) ∈ (nm, r0) :: rest1 :=
        h1.subset (hp.symm.subset (h2.symm.subset List.mem_cons_self))
      rcases List.mem_cons.mp hmem with heq | hrest
      · obtain ⟨-, rfl⟩ := Prod.mk.inj heq
        have hrestPerm : rest1.Perm rest2 := (List.perm_cons (nm, r2)).mp ((h1.symm.trans hp).trans h2)
        exact h1'.trans ((List.Perm.cons (nm, r) hrestPerm).trans h2'.symm)
      · exact absurd ⟨rfl, sameReportSlot_trans hs1 (sameReportSlot_symm hs2)⟩ (hnd1.1 _ hrest)

theorem upsertReport_cons_same {prs₁ prs₂ : List (Nat × Report)} {nm : Nat} {r r' : Report}
    (hnd : NoDupSlot prs₁) (hp : prs₁.Perm ((nm, r) :: prs₂))
    (hs : sameReportSlot r r' = true) :
    (upsertReport prs₁ nm r').Perm (upsertReport prs₂ nm r') := by
  have hnd1 : NoDupSlot ((nm, r) :: prs₂) := noDupSlot_perm hp hnd
  rw [NoDupSlot, List.pairwise_cons] at hnd1
  have hno2 : ∀ p ∈ prs₂, ¬ (p.1 = nm ∧ sameReportSlot p.2 r' = true) := by
    intro p hp2 ⟨h1, h2⟩
    exact hnd1.1 p hp2 ⟨h1.symm, sameReportSlot_trans hs (sameReportSlot_symm h2)⟩
  rcases upsertReport_cases prs₂ nm r' with ⟨_, hp2⟩ | ⟨r2, rest2, h2, hs2, _⟩
  · rcases upsertReport_cases prs₁ nm r' with ⟨hall1, _⟩ | ⟨r0, rest1, h1, hs1, h1'⟩
    · exfalso
      exact hall1 (nm, r) (hp.symm.subset List.mem_cons_self) ⟨rfl, hs⟩
    · have hmem : (nm, r0) ∈ (nm, r) :: prs₂ := hp.subset (h1.symm.subset List.mem_cons_self)
      rcases List.mem_cons.mp hmem with heq | hrest
      · obtain ⟨-, rfl⟩ := Prod.mk.inj heq
        have hrestPerm : rest1.Perm prs₂ := (List.perm_cons (nm, r0)).mp (h1.symm.trans hp)
        exact h1'.trans ((List.Perm.cons (nm, r') hrestPerm).trans hp2.symm)
      · exact absurd ⟨rfl, hs1⟩ (hno2 _ hrest)
  · exfalso
    exact hno2 (nm, r2) (h2.symm.subset List.mem_cons_self) ⟨rfl, hs2⟩

theorem upsertReport_cons_diff {prs₁ prs₂ : List (Nat × Report)} {nm nm' : Nat} {r r' : Report}
    (hnd : NoDupSlot prs₁) (hp : prs₁.Perm ((nm, r) :: prs₂))
    (hdiff : ¬ (nm' = nm ∧ sameReportSlot r r' = true)) :
    (upsertReport prs₁ nm' r').Perm ((nm, r) :: upsertReport prs₂ nm' r') := by
  have hnd1 : NoDupSlot ((nm, r) :: prs₂) := noDupSlot_perm hp hnd
  rw [NoDupSlot, List.pairwise_cons] at hnd1
  rcases upsertReport_cases prs₂ nm' r' with ⟨hall2, hp2⟩ | ⟨r2, rest2, h2, hs2, h2'⟩
  · have hall1 : ∀ p ∈ prs₁, ¬ (p.1 = nm' ∧ sameReportSlot p.2 r' = true) := by
      intro p hp1 ⟨h1, h2⟩
      have hp1' := hp.subset hp1
      rcases List.mem_cons.mp hp1' with rfl | hrest
      · exact hdiff ⟨h1.symm, h2⟩
      · exact hall2 p hrest ⟨h1, h2⟩
    rcases upsertReport_cases prs₁ nm' r' with ⟨_, hp1⟩ | ⟨r0, rest1, h1, hs1, _⟩
    · refine hp1.trans ?_
      refine (List.Perm.cons (nm', r') hp).trans ?_
      refine (List.Perm.swap _ _ _).trans ?_
      exact List.Perm.cons (nm, r) hp2.symm
    · exfalso
      exact hall1 (nm', r0) (h1.symm.subset List.mem_cons_self) ⟨rfl, hs1⟩
  · rcases upsertReport_cases prs₁ nm' r' with ⟨hall1, _⟩ | ⟨r0, rest1, h1, hs1, h1'⟩
    · exfalso
      have hmem : (nm', r2) ∈ prs₁ := hp.symm.subset (List.mem_cons_of_mem _ (h2.symm.subset List.mem_cons_self))
      exact hall1 (nm', r2) hmem ⟨rfl, hs2⟩
    · have hmem : (nm', r0) ∈ (nm, r) :: prs₂ := hp.subset (h1.symm.subset List.mem_cons_self)
      rcases List.mem_cons.mp hmem with heq | hrest
      · obtain ⟨hnm, hr⟩ := Prod.mk.inj heq
        subst hnm hr
        exact absurd ⟨rfl, hs1⟩ hdiff
      · have hnd2 : NoDupSlot ((nm', r2) :: rest2) := noDupSlot_perm h2 hnd1.2
        rw [NoDupSlot, List.pairwise_cons] at hnd2
        have hmem2 : (nm', r0) ∈ (nm', r2) :: rest2 := h2.subset hrest
        rcases List.mem_cons.mp hmem2 with heq2 | hrest2
        · obtain ⟨-, rfl⟩ := Prod.mk.inj heq2
          have h12 : rest1.Perm ((nm, r) :: rest2) :=
            (List.perm_cons (nm', r0)).mp
              ((h1.symm.trans hp).trans ((List.Perm.cons (nm, r) h2).trans (List.Perm.swap _ _ _)))
          refine h1'.trans ?_
          refine (List.Perm.cons (nm', r') h12).trans ?_
          refine (List.Perm.swap _ _ _).trans ?_
          exact List.Perm.cons (nm, r) h2'.symm
        · exact absurd ⟨rfl, sameReportSlot_trans hs2 (sameReportSlot_symm hs1)⟩ (hnd2.1 _ hrest2)

private theorem noDupSlot_recordResolutionReports (names : List Nat)
    {prs : List (Nat × Report)} (unique : NoDupSlot prs) :
    NoDupSlot (recordResolutionReports prs names) := by
  induction names generalizing prs with
  | nil => exact unique
  | cons nm rest ih => exact ih (noDupSlot_upsert unique nm _)

private theorem recordResolutionReports_perm (names : List Nat)
    {prs₁ prs₂ : List (Nat × Report)} (unique : NoDupSlot prs₁) (perm : prs₁.Perm prs₂) :
    (recordResolutionReports prs₁ names).Perm (recordResolutionReports prs₂ names) := by
  induction names generalizing prs₁ prs₂ with
  | nil => exact perm
  | cons nm rest ih => exact ih (noDupSlot_upsert unique nm _) (upsertReport_perm unique perm nm _)

private theorem recordResolutionReports_cons (names : List Nat)
    {prs₁ prs₂ : List (Nat × Report)} {nm : Nat} {r : Report}
    (unique : NoDupSlot prs₁) (perm : prs₁.Perm ((nm, r) :: prs₂)) :
    (recordResolutionReports prs₁ names).Perm (recordResolutionReports prs₂ names) ∨
    (recordResolutionReports prs₁ names).Perm ((nm, r) :: recordResolutionReports prs₂ names) := by
  induction names generalizing prs₁ prs₂ with
  | nil => exact Or.inr perm
  | cons recipient rest ih =>
    by_cases same : recipient = nm ∧ sameReportSlot r (.icmp true 1 3) = true
    · obtain ⟨rfl, same⟩ := same
      exact Or.inl (recordResolutionReports_perm rest (noDupSlot_upsert unique recipient _)
        (upsertReport_cons_same unique perm same))
    · exact ih (noDupSlot_upsert unique recipient _) (upsertReport_cons_diff unique perm same)

/-! ## Replay of a finishing suffix after `pullReport` (`onTime_pullReport`) -/

theorem pendingReportsFrom_perm {ext : List (CallsEv Msg)} {prs₁ prs₂ : List (Nat × Report)}
    (hnd : NoDupSlot prs₁) (hp : prs₁.Perm prs₂)
    (hfin : pendingReportsFrom prs₁ ext = some []) :
    pendingReportsFrom prs₂ ext = some [] := by
  induction ext generalizing prs₁ prs₂ with
  | nil =>
    simp only [pendingReportsFrom, Option.some.injEq] at hfin ⊢
    subst hfin
    exact hp.nil_eq.symm
  | cons e rest ih =>
    simp only [pendingReportsFrom] at hfin ⊢
    cases e with
    | queueReport nm t r =>
      simp only [reportsStep] at hfin ⊢
      exact ih (noDupSlot_upsert hnd nm r) (upsertReport_perm hnd hp nm r) hfin
    | pullReport t nm r =>
      simp only [reportsStep] at hfin ⊢
      cases hrem : removeReport nm r prs₁ with
      | none => simp [hrem] at hfin
      | some prs₁' =>
        simp only [hrem] at hfin
        obtain ⟨prs₂', hrem2, hp'⟩ := removeReport_of_perm hp hrem
        rw [hrem2]
        exact ih (noDupSlot_remove hnd hrem) hp' hfin
    | unsentSeg nm _ _ _ reason lost =>
      cases reason <;> cases lost
      case addressUnreachableReport.true =>
        exact ih (noDupSlot_upsert hnd nm _) (upsertReport_perm hnd hp nm _) hfin
      all_goals exact ih hnd hp hfin
    | resolution event =>
      cases event with
      | failed _ names =>
        exact ih (noDupSlot_recordResolutionReports names hnd)
          (recordResolutionReports_perm names hnd hp) hfin
      | waiting _ _ => exact ih hnd hp hfin
    | _ =>
      simp only [reportsStep] at hfin ⊢
      exact ih hnd hp hfin

theorem replay_after_pull {ext : List (CallsEv Msg)} {prs₁ prs₂ : List (Nat × Report)}
    {nm : Nat} {r : Report}
    (hnd : NoDupSlot prs₁) (hp : prs₁.Perm ((nm, r) :: prs₂))
    (hfin : pendingReportsFrom prs₁ ext = some []) :
    ∃ ext' : List (CallsEv Msg),
      ext'.Sublist ext ∧
      toHostLog ext' = toHostLog ext ∧
      (∀ st, owedFrom st ext' = owedFrom st ext) ∧
      (∀ t' n', CallsEv.deferred t' n' ∈ ext → CallsEv.deferred t' n' ∈ ext') ∧
      pendingReportsFrom prs₂ ext' = some [] := by
  induction ext generalizing prs₁ prs₂ with
  | nil =>
    simp only [pendingReportsFrom, Option.some.injEq] at hfin
    subst hfin
    exact absurd hp.nil_eq (by simp)
  | cons e rest ih =>
    simp only [pendingReportsFrom] at hfin
    have keep {rest' : List (CallsEv Msg)} {next : List (Nat × Report)}
        (sub : rest'.Sublist rest) (host : toHostLog rest' = toHostLog rest)
        (owed : ∀ st, owedFrom st rest' = owedFrom st rest)
        (defer : ∀ t n, CallsEv.deferred t n ∈ rest → CallsEv.deferred t n ∈ rest')
        (step : reportsStep prs₂ e = some next) (finish : pendingReportsFrom next rest' = some []) :
        ∃ ext', ext'.Sublist (e :: rest) ∧ toHostLog ext' = toHostLog (e :: rest) ∧
          (∀ st, owedFrom st ext' = owedFrom st (e :: rest)) ∧
          (∀ t n, CallsEv.deferred t n ∈ e :: rest → CallsEv.deferred t n ∈ ext') ∧
          pendingReportsFrom prs₂ ext' = some [] := by
      refine ⟨e :: rest', List.Sublist.cons_cons e sub, ?_, ?_, ?_, ?_⟩
      · change toHostLog ([e] ++ rest') = toHostLog ([e] ++ rest)
        rw [toHostLog_append, toHostLog_append, host]
      · intro st
        change owedFrom st ([e] ++ rest') = owedFrom st ([e] ++ rest)
        rw [owedFrom_append, owedFrom_append]
        cases owedFrom st [e] with
        | none => rfl
        | some st' => exact owed st'
      · intro t n member
        rcases List.mem_cons.mp member with member | member
        · exact List.mem_cons.mpr (.inl member)
        · exact List.mem_cons_of_mem _ (defer t n member)
      · simpa only [pendingReportsFrom, step] using finish
    have keepUpsert (nm' : Nat) (r' : Report)
        (step₁ : reportsStep prs₁ e = some (upsertReport prs₁ nm' r'))
        (step₂ : reportsStep prs₂ e = some (upsertReport prs₂ nm' r')) :
        ∃ ext', ext'.Sublist (e :: rest) ∧ toHostLog ext' = toHostLog (e :: rest) ∧
          (∀ st, owedFrom st ext' = owedFrom st (e :: rest)) ∧
          (∀ t n, CallsEv.deferred t n ∈ e :: rest → CallsEv.deferred t n ∈ ext') ∧
          pendingReportsFrom prs₂ ext' = some [] := by
      rw [step₁] at hfin
      by_cases same : nm' = nm ∧ sameReportSlot r r' = true
      · obtain ⟨rfl, same⟩ := same
        exact keep (List.Sublist.refl rest) rfl (fun _ => rfl) (fun _ _ h => h) step₂
          (pendingReportsFrom_perm (noDupSlot_upsert hnd nm' r')
            (upsertReport_cons_same hnd hp same) hfin)
      · obtain ⟨rest', sub, host, owed, defer, finish⟩ :=
          ih (noDupSlot_upsert hnd nm' r') (upsertReport_cons_diff hnd hp same) hfin
        exact keep sub host owed defer step₂ finish
    cases e with
    | pullReport t' nm' r' =>
      simp only [reportsStep] at hfin
      cases hrem : removeReport nm' r' prs₁ with
      | none => simp [hrem] at hfin
      | some prs₁' =>
        simp only [hrem] at hfin
        by_cases heq : nm' = nm ∧ r' = r
        · obtain ⟨rfl, rfl⟩ := heq
          have hp' : prs₁'.Perm prs₂ :=
            (List.perm_cons (nm', r')).mp ((removeReport_perm hrem).symm.trans hp)
          refine ⟨rest, List.Sublist.cons _ (List.Sublist.refl _), rfl, fun _ => rfl, ?_, ?_⟩
          · intro t0 n0 hmem
            rcases List.mem_cons.mp hmem with h0 | h0
            · cases h0
            · exact h0
          · exact pendingReportsFrom_perm (noDupSlot_remove hnd hrem) hp' hfin
        · have hmem1 : (nm', r') ∈ (nm, r) :: prs₂ :=
            hp.subset ((removeReport_perm hrem).symm.subset List.mem_cons_self)
          have hmem2 : (nm', r') ∈ prs₂ := by
            rcases List.mem_cons.mp hmem1 with h | h
            · exact absurd (Prod.mk.inj h) heq
            · exact h
          obtain ⟨prs₂', hrem2, hp2⟩ := removeReport_of_mem hmem2
          have hp' : prs₁'.Perm ((nm, r) :: prs₂') :=
            (List.perm_cons (nm', r')).mp
              (((removeReport_perm hrem).symm.trans hp).trans
                ((List.Perm.cons (nm, r) hp2).trans (List.Perm.swap _ _ _)))
          obtain ⟨rest', hsub, hhost, howed, hdef, hpend⟩ :=
            ih (noDupSlot_remove hnd hrem) hp' hfin
          refine ⟨.pullReport t' nm' r' :: rest', List.Sublist.cons_cons _ hsub, hhost, howed, ?_, ?_⟩
          · intro t0 n0 hmem
            rcases List.mem_cons.mp hmem with h0 | h0
            · cases h0
            · exact List.mem_cons_of_mem _ (hdef t0 n0 h0)
          · simp only [pendingReportsFrom, reportsStep, hrem2]
            exact hpend
    | queueReport nm' _ r' => exact keepUpsert nm' r' rfl rfl
    | unsentSeg nm' _ _ _ reason lost =>
      cases reason <;> cases lost
      case addressUnreachableReport.true => exact keepUpsert nm' (.icmp true 1 3) rfl rfl
      all_goals
        obtain ⟨_, sub, host, owed, defer, finish⟩ := ih hnd hp hfin
        exact keep sub host owed defer rfl finish
    | resolution event =>
      cases event with
      | waiting _ _ =>
        obtain ⟨_, sub, host, owed, defer, finish⟩ := ih hnd hp hfin
        exact keep sub host owed defer rfl finish
      | failed _ names =>
        have unique := noDupSlot_recordResolutionReports names hnd
        rcases recordResolutionReports_cons names hnd hp with same | distinct
        · exact keep (List.Sublist.refl rest) rfl (fun _ => rfl) (fun _ _ h => h) rfl
            (pendingReportsFrom_perm unique same hfin)
        · obtain ⟨_, sub, host, owed, defer, finish⟩ := ih unique distinct hfin
          exact keep sub host owed defer rfl finish
    | _ =>
      obtain ⟨_, sub, host, owed, defer, finish⟩ := ih hnd hp hfin
      exact keep sub host owed defer rfl finish

/-- Pulling an existing report `(nm, r)` from a `NoDupSlot` pending-report list
at time `t ≥ latest l` preserves `Recoverable` (`OnTime`). -/
theorem onTime_pullReport (rb : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {prs prs' : List (Nat × Report)} {t nm : Nat} {r : Report}
    (hprs : pendingReports l = some prs) (hnd : NoDupSlot prs)
    (hrem : removeReport nm r prs = some prs')
    (hlt : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t) :
    OnTime (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) l [.pullReport t nm r] t t := by
  intro hrec
  obtain ⟨ext, hown, hfrom, hfin⟩ := hrec
  obtain ⟨⟨cs, hreads, runs, hack, hlive⟩, howed, hpend, hndLog, hicmp, hthrottle, hpath⟩ := hfin
  have hpendExt : pendingReportsFrom prs ext = some [] := by
    unfold pendingReports at hprs hpend
    rw [pendingReportsFrom_append, hprs] at hpend
    simpa using hpend
  obtain ⟨ext', hsub, hhost', howed', hdef', hpend'⟩ :=
    replay_after_pull hnd (removeReport_perm hrem) hpendExt
  refine ⟨ext', fun e he => hown e (hsub.subset he),
    fun e he te hte => hfrom e (hsub.subset he) te hte, ?_⟩
  have hlogEq : toHostLog (l ++ [.pullReport t nm r] ++ ext') = toHostLog (l ++ ext) := by
    rw [toHostLog_append, toHostLog_append, toHostLog_append, hhost']
    simp [toHostLog]
  have hdefSub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l ++ ext →
      CallsEv.deferred t0 n0 ∈ l ++ [.pullReport t nm r] ++ ext' := by
    intro t0 n0 hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ h1)
    · exact List.mem_append_right _ (hdef' t0 n0 h2)
  have hndSub : NonDecreasing (l ++ ext') :=
    List.Pairwise.sublist ((List.Sublist.refl l).append hsub) hndLog
  have hndIns : NonDecreasing (l ++ [.pullReport t nm r] ++ ext') :=
    nonDecreasing_insert hndSub rfl
      (fun x hx tx htx => Nat.le_trans (time_le_latest rb key l x hx tx htx) hlt)
      (fun x hx tx htx => hfrom x (hsub.subset hx) tx htx)
  have howedEq : owedState (l ++ [.pullReport t nm r] ++ ext') = some OwedState.empty := by
    unfold owedState at howed ⊢
    rw [owedFrom_append, owedFrom_append]
    rw [owedFrom_append] at howed
    cases h1 : owedFrom OwedState.empty l with
    | none => simp [h1] at howed
    | some st =>
      simp only [h1, Option.bind_some] at howed ⊢
      simp only [owedFrom, HostCalls.owedStep, Option.bind_some]
      rw [howed']
      exact howed
  have hpendEq : pendingReports (l ++ [.pullReport t nm r] ++ ext') = some [] := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, pendingReportsFrom_append, hprs]
    simp only [Option.bind_some, pendingReportsFrom, reportsStep, hrem]
    exact hpend'
  have hicmp' : UnmatchedIcmpOk (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (l ++ ([CallsEv.pullReport t nm r] ++ ext')) (tcpCookieTags cookieKey) := by
    have prefixSafe := (TcpLayerTopHandshakeSpecs.unmatchedIcmpOk_append_iff.mp hicmp).1
    apply unmatchedIcmpOk_append prefixSafe
    intro e member t' error same
    rw [List.singleton_append, List.mem_cons] at member
    rcases member with first | rest
    · rw [first] at same
      cases same
    · have owned := (hown e (hsub.subset rest)).1
      subst e
      cases owned
  simp only [List.append_assoc] at hlogEq hdefSub hndIns howedEq hpendEq ⊢
  refine ⟨⟨cs, ?_, runs.of_prefix.append (own_keeps_none (List.forall_mem_cons.mpr
    ⟨⟨rfl, rfl⟩, fun e inside => hown e (hsub.subset inside)⟩)), ?_, ?_⟩, howedEq, hpendEq, hndIns, hicmp', ?_, ?_⟩
  · rw [hlogEq]; exact hreads
  · rw [hlogEq]
    intro n hn c hc
    exact ackDeadlinesOkCalls_mono hdefSub (hack n hn c hc)
  · rw [hlogEq]
    intro n hn
    exact incLive_mono (fun c hc => incFinishedCalls_mono hdefSub hc) _ (hlive n hn)
  · simpa only [HostChallengeThrottleOk, hlogEq] using hthrottle
  · refine pathAndReceiveOk_append (pathAndReceiveOk_prefix hpath) (fun e member => ?_)
      fun e member => ?_
    all_goals
      rw [List.singleton_append, List.mem_cons] at member
      rcases member with first | rest
      · subst e; rfl
    · exact CallsEv.sizeQuiet_of_below_nil (hown e (hsub.subset rest)).1
    · exact CallsEv.receiveQuiet_of_above_nil (hown e (hsub.subset rest)).2

/-- Dropping a `pullReport` at `t ≥ latest l` preserves `Recoverable`: any
finishing suffix of `l ++ [.pullReport t nm r]` gives a finishing suffix of `l`
by prepending `.pullReport t nm r` (which is `Own` with time `t ≥ latest l`). -/
theorem recoverable_drop_pullReport (rb : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {t nm : Nat} {r : Report} {t' : Nat}
    (hlt : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t) (hle : t ≤ t')
    (hrec : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ [.pullReport t nm r]) t') :
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Recoverable l ((tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l) := by
  obtain ⟨ext, hown, hfrom, hfin⟩ := hrec
  refine ⟨.pullReport t nm r :: ext, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl, rfl⟩
    · exact hown e he
  · intro e he te hte
    rcases List.mem_cons.mp he with rfl | he
    · cases hte; exact hlt
    · exact Nat.le_trans hlt (Nat.le_trans hle (hfrom e he te hte))
  · simpa [List.append_assoc] using hfin

end TcpLayerTopCloseReports
