import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptQueued
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDropUnfit
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsDrain
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportLimitsNative

/-! # The size drops after the new limits, pull by pull

The rows have no failed lookup here, and rows that wait for one are read as they
are. `set_sizes` and each pull of a `DoesNotFit` run `drop_unfit` once, which
takes the first entry off the first row whose first entry does not fit. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section SecondDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsRd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The entry one native size check took off, from the rows alone. -/
theorem udp_drop_unfit_taken {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsRd mem))
    {u u' : UdpState} {n : Usize} {tracked : List ColdWildcardTracked}
    (count : (uRowsRd mem).count u.rows = ok n) (queued : ColdWildcardRowsQueued mem u.rows tracked)
    (run : Udp.drop_unfit mem u = ok u') :
    u' = u ∨ ∃ d, ColdWildcardDropAt mem u.size4_max u.size6_max u.rows tracked d u'.rows
        (coldWildcardAfterDrops (coldWildcardOneGone d.slot) tracked) ∧
      d.report = .Sent (.Refused .DoesNotFit) ∧ u'.send_error ≠ none ∧ u'.send_error_at = UNFIT := by
  cases drop_unfit_exact mem count run with
  | none _ same_ => exact .inl same_
  | dropped i sock m popped lim lenLim inside earlierFit unfit refuse limEq lenEq next =>
    have nonempty : sock.tx.len ≠ 0#usize := fun h => by
      have := unfit.front; unfold Queue.front at this
      simp only [h, ↓reduceIte] at this; cases Library.ok_inj this
    obtain ⟨m', es, met, pay, view, owns⟩ := queued.head unfit.row nonempty
    obtain rfl : m' = m := Option.some.inj (Library.ok_inj ((front_view
      mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      view).symm.trans unfit.front))
    obtain ⟨tx', taken⟩ := refuse_takes_head rows unfit.row view refuse
    refine .inr ⟨⟨i, m', coldWildcardOccAt tracked i 0, .Sent (.Refused .DoesNotFit)⟩, ?_, rfl, by rw [next]; simp,
      by rw [next]⟩
    rw [show u'.rows = popped.rows by rw [next]]
    exact ⟨⟨sock, tx', es, met, pay, unfit.row, taken.rowAt, .unfit unfit.notFailed unfit.unfit rfl,
      view, taken.view, owns⟩, taken.rowOther, taken.count, rfl, rfl⟩

/-- A drop leaves no failed lookup behind. -/
theorem ColdWildcardDropAt.none_failed {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize} {rows rows' : Rows}
    {tracked tracked' : List ColdWildcardTracked} {d : ColdWildcardManyDrop} {n : Nat}
    (one : ColdWildcardDropAt mem z4 z6 rows tracked d rows' tracked')
    (noneFailed : NoFailedLookupBelow mem rows n) : NoFailedLookupBelow mem rows' n := by
  intro i sk lt here nonempty failed
  by_cases eq : i = d.slot
  · subst eq
    obtain ⟨_, _, _, _, _, _, after, _⟩ := one.head
    obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans here))
    cases failed
  · exact noneFailed i sk lt ((one.other i eq).symm.trans here) nonempty failed

/-- One drop fills the slot, and the pulls after it are the rest of the drain. -/
theorem ColdWildcardDropsPulled.head_drop {mem : memory.Memory UM U P Rows Addr} {now : U64} {limits : Usize × Usize}
    {rows : Rows} {tracked tracked₁ : List ColdWildcardTracked} {u final : UdpState} {d : ColdWildcardManyDrop}
    {later : List ColdWildcardManyDrop}
    (one : ColdWildcardDropAt mem limits.1 limits.2 rows tracked d u.rows tracked₁)
    (report : d.report = .Sent (.Refused .DoesNotFit)) (filled : u.send_error ≠ none) (unfit : u.send_error_at = UNFIT)
    (reports : UdpSendErrorDrainReports mem now u final
      ((coldWildcardOwed u (d.occ.map (·, .NoRoute)) ++ coldWildcardDropReports later).map Prod.fst))
    (rest : ColdWildcardDropsPulled mem now limits u.rows tracked₁ u
      (coldWildcardOwed u (d.occ.map (·, .NoRoute))).length later) :
    UdpSendErrorDrainReports mem now u final ((coldWildcardDropReports (d :: later)).map Prod.fst) ∧
    ColdWildcardDropsPulled mem now limits rows tracked u 0 (d :: later) := by
  obtain ⟨why, slot⟩ := Option.ne_none_iff_exists'.mp filled
  have fills : coldWildcardOwed u (d.occ.map (·, .NoRoute)) = coldWildcardDropReports [d] := by
    simp only [coldWildcardOwed, slot, unfit, ↓reduceIte, coldWildcardDropReports, List.map_cons, List.map_nil, report]
    cases d.occ <;> rfl
  refine ⟨?_, ColdWildcardDropsPulled.refill (drops := [d]) (.cons one (.nil _ _)) fills reports rest⟩
  rw [show coldWildcardDropReports (d :: later) = _ from coldWildcardDropReports_append [d] later, ← fills]
  exact reports

/-- A drain whose slot is empty or holds a size refusal, on rows with no failed
lookup, with each drop tied to the pull that answers for it. -/
theorem udp_unfit_drain_in_order {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsRd mem))
    {now : U64} {u final : UdpState} (drain : UdpSendErrorDrain mem now u final)
    {n : Usize} {tracked : List ColdWildcardTracked}
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (count : (uRowsRd mem).count u.rows = ok n) (queued : ColdWildcardRowsQueued mem u.rows tracked)
    (noneFailed : NoFailedLookupBelow mem u.rows n.val)
    (unfit : u.send_error = none ∨ u.send_error_at = UNFIT) :
    ∃ drops tracked',
      UdpSendErrorDrainReports mem now u final
        ((coldWildcardOwed u refusal ++ coldWildcardDropReports drops).map Prod.fst) ∧
      ColdWildcardDrops mem u.size4_max u.size6_max u.rows tracked drops final.rows tracked' ∧
      ColdWildcardDropsPulled mem now (u.size4_max, u.size6_max) u.rows tracked u
        (coldWildcardOwed u refusal).length drops ∧
      (∀ d ∈ drops, d.report = .Sent (.Refused .DoesNotFit)) ∧ (u.send_error = none → drops = []) := by
  induction drain generalizing tracked refusal with
  | @done u free =>
    refine ⟨[], tracked, ?_, .nil _ _, fun _ _ here => by simp at here, fun _ h => by (cases h), fun _ => rfl⟩
    rw [show coldWildcardOwed u refusal = [] by simp [coldWildcardOwed, free]]
    exact .done free
  | @step u mid final why had owed once rest ih =>
    have atUnfit := unfit.resolve_left (by rw [owed]; simp)
    obtain ⟨p, pull⟩ := pull_once_to_pull mem once
    change (UdpTakes mem).pull u now = ok (p, mid) at pull
    obtain ⟨rfl, checked, dropped, failed⟩ := udp_pull_unfit (by rw [owed]; simp) atUnfit pull
    have slot : coldWildcardOwed u refusal = [(.Sent (.Refused .DoesNotFit), refusal.map Prod.fst)] := by
      simp [coldWildcardOwed, owed, atUnfit]
    rcases udp_drop_unfit_taken rows (u := { u with send_error := none }) count queued dropped with
      rfl | ⟨d, one, report, filled, unfit'⟩
    · obtain rfl : mid = { u with send_error := none } := by
        cases queue_failed_resolution_effect mem { u with send_error := none } mid n count failed with
        | unchanged => rfl
        | @queued i sock _ inside read lost nonempty _ => exact (noneFailed i sock inside read nonempty lost).elim
      obtain ⟨drops, tracked', reports, gone, _, _, none_⟩ := ih none count queued noneFailed (.inl rfl)
      obtain rfl := none_ rfl
      refine ⟨[], tracked', ?_, gone, fun _ _ here => by simp at here, fun _ h => by (cases h), fun _ => rfl⟩
      rw [slot]
      exact .unfit owed atUnfit once pull reports
    · obtain rfl := udp_queue_failed_filled filled failed
      have sizes := (udp_pull_owed_keeps rows (by rw [owed]; simp) pull).1
      obtain ⟨later, tracked', reports, gone, pulled, all_, _⟩ := ih (d.occ.map (·, .NoRoute))
        (one.count.trans count) (one.queued queued) (one.none_failed noneFailed) (.inr unfit')
      rw [sizes.1, sizes.2] at gone pulled
      obtain ⟨reports, pulled⟩ := ColdWildcardDropsPulled.head_drop (limits := (u.size4_max, u.size6_max)) one report
        filled unfit' reports pulled
      refine ⟨d :: later, tracked', ?_, .cons one gone, fun k e here => ?_, fun e he => ?_,
        fun h => by (rw [owed] at h; cases h)⟩
      · rw [slot]; exact .unfit owed atUnfit once pull reports
      · obtain ⟨answers, at_, last, left, pulls, number, chain, taken, answered⟩ := pulled k e here
        refine ⟨_ :: answers, at_, last, left, .cons (by rw [owed]; simp) pull pulls, ?_, chain, taken, answered⟩
        rw [slot, List.length_cons, List.length_singleton]; omega
      · rcases List.mem_cons.mp he with rfl | he
        · exact report
        · exact all_ e he

/-- `set_sizes` with the slot empty, and the drain after it. -/
theorem udp_resized_drain_in_order {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsRd mem))
    {now : U64} {uPre uSized final : UdpState} {b : Usize × Usize}
    (wrote : Udp.set_sizes mem uPre b.1 b.2 = ok uSized) (free : uPre.send_error = none)
    (drain : UdpSendErrorDrain mem now uSized final)
    {n : Usize} {tracked : List ColdWildcardTracked}
    (count : (uRowsRd mem).count uPre.rows = ok n) (queued : ColdWildcardRowsQueued mem uPre.rows tracked)
    (noneFailed : NoFailedLookupBelow mem uPre.rows n.val) :
    ∃ drops tracked',
      UdpSendErrorDrainReports mem now uSized final ((coldWildcardDropReports drops).map Prod.fst) ∧
      ColdWildcardDrops mem b.1 b.2 uPre.rows tracked drops final.rows tracked' ∧
      ColdWildcardDropsPulled mem now b uPre.rows tracked uSized 0 drops ∧
      ∀ d ∈ drops, d.report = .Sent (.Refused .DoesNotFit) := by
  have run : Udp.drop_unfit mem { uPre with size4_max := b.1, size6_max := b.2 } = ok uSized := by
    unfold Udp.set_sizes at wrote
    simpa only [free, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] using wrote
  rcases udp_drop_unfit_taken rows (u := { uPre with size4_max := b.1, size6_max := b.2 }) count queued run with
    rfl | ⟨d, one, report, filled, unfit⟩
  · obtain ⟨drops, tracked', reports, gone, _, _, none_⟩ :=
      udp_unfit_drain_in_order rows drain none count queued noneFailed (.inl free)
    obtain rfl := none_ free
    refine ⟨[], tracked', ?_, gone, fun _ _ here => by simp at here, fun _ h => by (cases h)⟩
    rwa [show coldWildcardOwed ({ uPre with size4_max := b.1, size6_max := b.2 } : UdpState) none = [] by
      simp [coldWildcardOwed, free]] at reports
  · have sizes := udp_drop_unfit_sizes rows run
    obtain ⟨later, tracked', reports, gone, pulled, all_, _⟩ := udp_unfit_drain_in_order rows drain
      (d.occ.map (·, .NoRoute)) (one.count.trans count) (one.queued queued) (one.none_failed noneFailed) (.inr unfit)
    rw [sizes.1, sizes.2] at gone pulled
    obtain ⟨reports, pulled⟩ := ColdWildcardDropsPulled.head_drop (limits := b) one report filled unfit reports pulled
    exact ⟨d :: later, tracked', reports, .cons one gone, pulled, fun e he =>
      (List.mem_cons.mp he).elim (fun h => h ▸ report) (all_ e)⟩

end SecondDrain

#print axioms udp_drop_unfit_taken
#print axioms udp_unfit_drain_in_order
#print axioms udp_resized_drain_in_order

end StackGlue.Poll
