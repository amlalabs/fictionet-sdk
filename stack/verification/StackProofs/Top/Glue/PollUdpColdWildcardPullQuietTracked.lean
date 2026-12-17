import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietSelect
import StackProofs.Top.Glue.PollUdpColdWildcardPop

/-! # `Udp.pull` on the cold wildcard itself, at the head of its row

Native code leaves it for `prepare` when it fits and has a source, defers its
row when it fits and waits for one, and drops it when it does not fit. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPullTracked

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem from_be_zero4 : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide

private theorem from_be_zero6 : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide

/-- Native `source_ok` on a family-zero source is the fallback check. -/
theorem coldWildcard_source_ok {fam : ColdWildcardFamily} {remote : addresses.Address}
    (family : coldWildcardFamilyMatches fam remote) (s4 : U32) (s6 : U128) :
    source_ok (coldWildcardZeroAddr fam) remote s4 s6 = ok (coldWildcardFallbackOk fam s4 s6) := by
  cases fam with
  | v4 =>
    obtain ⟨o, rfl, _⟩ := family
    unfold source_ok coldWildcardZeroAddr coldWildcardFallbackOk
    by_cases z : s4 = 0#u32 <;> simp [lift, from_be_zero4, UdpEffect.group4_eq, z]
  | v6 =>
    obtain ⟨o, rfl, _⟩ := family
    unfold source_ok coldWildcardZeroAddr coldWildcardFallbackOk
    by_cases z : s6 = 0#u128 <;> simp [lift, from_be_zero6, UdpEffect.group6_eq, z]

/-- With no fallback, a valid configuration has no address of the family. -/
theorem coldWildcardNoSource_of_no_fallback {c : Cfg} (valid : CfgOk c) {fam : ColdWildcardFamily}
    (none : coldWildcardFallbackOk fam c.s4 c.s6 = false) : coldWildcardNoSource fam c.s4 c.s6 := by
  cases fam with
  | v4 =>
    by_contra nz
    have group := valid.s4_not_group nz
    rw [UdpEffect.group4_eq] at group
    simp [coldWildcardFallbackOk, Library.ok_inj group, show c.s4 ≠ 0#u32 from nz] at none
  | v6 =>
    by_contra nz
    have group := valid.s6_not_group nz
    rw [UdpEffect.group6_eq] at group
    simp [coldWildcardFallbackOk, Library.ok_inj group, show c.s6 ≠ 0#u128 from nz] at none

/-- Native `awaits_source` on a family-zero source: no address yet, and it fits. -/
theorem coldWildcard_awaits_source (mem : memory.Memory UM U P Rows Addr) (s : UdpState) {m : Meta}
    {fam : ColdWildcardFamily} {fit : Bool} (source : m.local = coldWildcardZeroAddr fam)
    (family : coldWildcardFamilyMatches fam m.remote)
    (fits : fits_family m.remote m.len s.size4_max s.size6_max = ok fit) :
    ∃ waits, Udp.awaits_source mem s m = ok waits ∧ (fit = false → waits = false) ∧
      (coldWildcardNoSource fam s.source4 s.source6 → waits = fit) := by
  cases fam with
  | v4 =>
    obtain ⟨o, hr, _⟩ := family
    rw [hr] at fits
    exact ⟨decide (s.source4 = 0#u32) && fit,
      by simp [Udp.awaits_source, source, hr, coldWildcardZeroAddr, lift, from_be_zero4, fits],
      by rintro rfl; simp, fun z => by simp [show s.source4 = 0#u32 from z]⟩
  | v6 =>
    obtain ⟨o, hr, _⟩ := family
    rw [hr] at fits
    exact ⟨decide (s.source6 = 0#u128) && fit,
      by simp [Udp.awaits_source, source, hr, coldWildcardZeroAddr, lift, from_be_zero6, fits],
      by rintro rfl; simp, fun z => by simp [show s.source6 = 0#u128 from z]⟩

/-- The state after a write that changes deferral marks and the sender selection alone. -/
theorem ColdWildcardTableState.with_deferrals {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsPt mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} {wcLog : List ColdWildcardEvent}
    (st : ColdWildcardTableState mem c₀ facts₀ n u l h q tagged occ pos phase wcLog)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld) (frame : UdpPullFrame u u')
    (count : (uRowsPt mem).count u'.rows = ok n)
    (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i) :
    ColdWildcardTableState mem c₀ facts₀ n u' l h q tagged occ pos phase wcLog := by
  have body := st.body.with_deferrals (deferredAt := u'.deferred_at) (turn := u'.turn)
    (chosen := u'.chosen) laws hPhase count rows
  have notUnfit := st.notUnfit
  rw [frame]
  exact ⟨st.run, st.kept, notUnfit, body, st.slotSound⟩

/-- The chosen head is the wildcard itself. -/
theorem ColdWildcardTableState.pull_tracked_head {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk (uRowsPt mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence}
    {phase : ColdWildcardPhase} {wcLog : List ColdWildcardEvent} {sock : Socket U P}
    (st : ColdWildcardTableState mem c₀ facts₀ n u l h q tagged occ 0 phase wcLog)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld) (noError : u.send_error = none)
    (row : (uRowsPt mem).row u.rows occ.slot = ok (some sock)) (now : U64) :
    ∃ m b, Udp.first mem u occ.slot = ok (some m) ∧ udpHeadSendable mem u m = ok b ∧
      (b = false → ∃ p u', Udp.unsendable mem u occ.slot now = ok (p, u') ∧
        ColdWildcardPullQuietOutcome mem c₀ facts₀ n u u' l h q tagged occ 0 phase wcLog now p) := by
  have config := st.body.config
  obtain ⟨sc, hSc, scEq, wRow⟩ : ∃ sc, (sc = SourceCheck.Unchecked ∨ sc = .Held) ∧
      (sc = .Unchecked → phase = .unchecked) ∧
      ColdWildcardRow mem (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h)) occ 0 sc sock
        (pendingAtRow occ.slot tagged) := by
    rcases st.body.queuedRow hPhase row with ⟨e, r⟩ | ⟨_, _, r⟩
    · exact ⟨_, Or.inl rfl, fun _ => e, r⟩
    · exact ⟨_, Or.inr rfl, nofun, r⟩
  obtain ⟨before, m, rest, met, pay, tx⟩ := wRow.tx
  obtain rfl := List.eq_nil_of_length_eq_zero tx.posEq
  have view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay := by simpa using tx.view
  have front := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have first : Udp.first mem u occ.slot = ok (some m) := (first_effect mem _ _ _).mpr (.socket row front)
  have copied := (first_copy_ok mem _ _ _).mpr first
  have named := coldWildcard_not_bootstrap_unspecified (mem := mem) u.bootstrap tx.entry hSc
  have family : coldWildcardFamilyMatches occ.family m.remote := tx.entry.remoteEq ▸ occ.remoteOk
  have sourceOk : source_ok m.local m.remote u.source4 u.source6 =
      ok (coldWildcardFallbackOk occ.family u.source4 u.source6) := by
    rw [tx.entry.localEq]; exact coldWildcard_source_ok family _ _
  obtain ⟨b, sendable, sendableIff⟩ := sendable_spec mem u m
  refine ⟨m, b, first, by simp [udpHeadSendable, named, sendable], ?_⟩
  rintro rfl
  obtain ⟨fit, fits, _⟩ := fits_family_ok m.remote m.len u.size4_max u.size6_max
  obtain ⟨waits, awaits, unfitWaits, noSourceWaits⟩ :=
    coldWildcard_awaits_source mem u tx.entry.localEq family fits
  cases fit with
  | true =>
    have noFallback : coldWildcardFallbackOk occ.family u.source4 u.source6 = false := by
      by_contra yes
      exact Bool.false_ne_true (sendableIff.mpr ⟨Or.inr (by rw [sourceOk, Bool.not_eq_false _ |>.mp yes]), fits⟩)
    have unchecked : phase = .unchecked := by
      rcases hSc with e | rfl
      · exact scEq e
      · exact (Bool.false_ne_true (sendableIff.mpr ⟨Or.inl (by simp [tx.entry.entryEq, checkedOf]), fits⟩)).elim
    have noSource : coldWildcardNoSource occ.family u.source4 u.source6 := by
      rw [config.source4, config.source6] at noFallback ⊢
      exact coldWildcardNoSource_of_no_fallback config.cfg_ok noFallback
    obtain rfl := noSourceWaits noSource
    have held : Udp.held_source mem u m = ok false := by
      unfold Udp.held_source
      rw [tx.entry.localEq, tx.entry.remoteEq, coldWildcard_same_family occ.remoteOk, bind_ok,
        UdpEffect.check_eq config.addresses, coldWildcard_checkOf_eq, noFallback, bind_ok,
        ← tx.entry.remoteEq, fits]
      simp
    obtain ⟨u', defer, frame, count, rows, chosen, deferral⟩ :=
      udp_deferred_chosen_run laws st.body.count st.body.slotLt row now
    exact ⟨.Nothing, u', unsendable_of_run mem (.deferred (.specified copied named held awaits fits) defer),
      .waiting rfl frame rfl unchecked noSource chosen deferral rows
        (st.with_deferrals laws hPhase frame count rows)⟩
  | false =>
    obtain rfl := unfitWaits rfl
    have held := held_source_false_of_unfit mem u m _ config.addresses fits
    obtain ⟨_, back, acc⟩ := laws.law.agree u.rows occ.slot
    obtain rfl := Library.ok_inj (acc.row.symm.trans row)
    obtain ⟨tx', pop, _⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    have refuse := refuse_spec mem u occ.slot sock back acc.row_mut tx' pop
    let popped : Socket U P := { sock with tx := tx', wait_v6 := .None }
    let uRef : UdpState := { u with rows := back (some popped) }
    obtain ⟨_, _, _, _, bodyRef⟩ := st.body.pop_wildcard_at_head laws hPhase noError row refuse
    have refEq : ({ uRef with send_error := none } : UdpState) = uRef := by
      cases u; simp only [uRef] at *; cases noError; rfl
    rw [refEq] at bodyRef
    have write := laws.law.write u.rows occ.slot sock back acc.row_mut popped
    have rowRef : (uRowsPt mem).row uRef.rows occ.slot = ok (some popped) := by simpa using write.rows occ.slot
    obtain ⟨_, back2, acc2⟩ := laws.law.agree uRef.rows occ.slot
    obtain rfl := Library.ok_inj (acc2.row.symm.trans rowRef)
    obtain ⟨sock', recheck, _, _, _, _, _, _, _, _, bodyEnd⟩ :=
      bodyRef.socket_check_source_row hM laws st.body.slotLt rowRef acc2.row_mut
    have write2 := laws.law.write uRef.rows occ.slot popped back2 acc2.row_mut sock'
    let u' : UdpState := { uRef with rows := back2 (some sock') }
    refine ⟨.Up (.Sent (.Refused .DoesNotFit)), u',
      unsendable_of_run mem (.checked (held := false) (notLocal := false)
        (by simpa using Verdict.specified copied named held awaits fits)
        (.dropped refuse) (.some acc2.row_mut recheck)),
      .wildcardRefused rfl rfl rfl (fun len lenEq => ?_) (fun j _ hne => ?_)
        ⟨st.run, st.kept, Or.inl noError, bodyEnd, st.slotSound⟩⟩
    · rw [← tx.entry.remoteEq, show len = m.len from UScalar.eq_of_val_eq (lenEq.trans tx.entry.lenEq.symm)]
      exact fits
    · have keep : (uRowsPt mem).row u'.rows j = (uRowsPt mem).row u.rows j :=
        ((write2.rows j).trans (ite_eq_right hne)).trans ((write.rows j).trans (ite_eq_right hne))
      exact ⟨fun h0 => keep.trans h0, fun sk h0 => ⟨sk.deferred, keep.trans h0⟩⟩

end ColdWildcardPullTracked

#print axioms ColdWildcardTableState.with_deferrals
#print axioms ColdWildcardTableState.pull_tracked_head

end StackGlue.Poll
