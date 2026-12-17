import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportLimitsRead
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportLimitsNative
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReports
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsDrain

/-! # The native size check that dropped one entry

A slow sync runs `Udp.drop_unfit` in two places: in `set_sizes`, right after the
new limits are written, and in a pull that hands up an earlier `DoesNotFit`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpSizeCheck

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- Where the size check that gave `next` ran, in the drain that starts at `u`:
`checked` is the state it read and `number` the pull, from 0, that reports what
it dropped. `old` is the state the limits were written over, when this drain
follows `set_sizes`. -/
inductive UdpSizeCheckAt (mem : memory.Memory UM U P Rows Addr) (now : U64) (limits : Usize × Usize)
    (old : Option UdpState) (u : UdpState) : Nat → UdpState → UdpState → Prop where
  /-- The check in `set_sizes`, at the limits just written. Pull 0 reports it. -/
  | written {before : UdpState} (old_ : old = some before) (free : before.send_error = none)
      (wrote : Udp.set_sizes mem before limits.1 limits.2 = ok u) :
      UdpSizeCheckAt mem now limits old u 0
        { before with size4_max := limits.1, size6_max := limits.2 } u
  /-- The check in the pull that handed up the `DoesNotFit` before. -/
  | pulled {prior next : UdpState} {answers : List Ab}
      (pulls : UdpReportPulls mem now u prior answers) (owed : prior.send_error ≠ none)
      (unfit : prior.send_error_at = UNFIT)
      (pull : (UdpTakes mem).pull prior now = ok (.Up (.Sent (.Refused .DoesNotFit)), next)) :
      UdpSizeCheckAt mem now limits old u (answers.length + 1) { prior with send_error := none } next

/-- Drop number `rank` of a drain was the queued wildcard `occ`, whose entry was
`d.entry`. `rows` and `tracked` are the rows and wildcards before the first of `drops`. -/
structure ColdWildcardSizeRefused (mem : memory.Memory UM U P Rows Addr) (now : U64)
    (limits : Usize × Usize) (old : Option UdpState) (u : UdpState) (rows : Rows)
    (tracked : List ColdWildcardTracked) (drops : List ColdWildcardManyDrop) (rank number : Nat)
    (d : ColdWildcardManyDrop) (occ : ColdWildcardOccurrence) : Prop where
  /-- The length native code compared is the wildcard's own. -/
  length : d.entry.len.val = occ.payload.length
  remote : d.entry.remote = occ.remote
  /-- The native test and its two numbers. -/
  unfit : fits_family d.entry.remote d.entry.len limits.1 limits.2 = ok false
  over : udpFamilyLength occ.remote < 8 + occ.payload.length ∨
    (udpFamilyLimit limits occ.remote).val < 8 + occ.payload.length
  /-- The size check that dropped the entry, at the limits `limits`, and the pull
  that reports it. The entry was first on its row. The report slot then holds the
  limit; the pull reads that slot and answers `DoesNotFit`, without the limit. -/
  checked : ∃ at_ next before after answers mid,
    UdpSizeCheckAt mem now limits old u number at_ next ∧
    at_.send_error = none ∧ (at_.size4_max, at_.size6_max) = limits ∧
    Udp.drop_unfit mem at_ = ok next ∧
    ColdWildcardDrops mem limits.1 limits.2 rows tracked (drops.take rank) at_.rows before ∧
    ColdWildcardDropAt mem limits.1 limits.2 at_.rows before d next.rows after ∧
    fictionet_interface_datagrams.length (udpFamilyLimit limits occ.remote) =
      ok (udpSlotLimit limits occ.remote) ∧
    next.send_error = some (.TooLarge (udpSlotLimit limits occ.remote)) ∧
    next.send_error_at = UNFIT ∧ (next.size4_max, next.size6_max) = limits ∧
    UdpReportPulls mem now u next answers ∧ answers.length = number ∧
    (UdpTakes mem).pull next now = ok (.Up (.Sent (.Refused .DoesNotFit)), mid)

private abbrev uRowsLc (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The row of a dropped entry had a readable queue before the first drop. -/
theorem ColdWildcardDrops.start_row {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    {d : ColdWildcardManyDrop} (here : d ∈ drops) :
    ∃ sock es met pay, (uRowsLc mem).row rows d.slot = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay := by
  induction gone with
  | nil => cases here
  | @cons _ _ _ _ _ _ e _ first _ ih =>
    by_cases slot : e.slot = d.slot
    · obtain ⟨sock, _, es, met, pay, read, _, _, view, _⟩ := first.head
      exact ⟨sock, _, met, pay, by rw [← slot]; exact read, view⟩
    · have later : d ∈ _ := (List.mem_cons.mp here).resolve_left fun eq => slot (by rw [eq])
      obtain ⟨sock, es, met, pay, read, view⟩ := ih later
      exact ⟨sock, es, met, pay, (first.other _ (Ne.symm slot)).symm.trans read, view⟩

/-- A drop read against the queue its row had before the first one: the entry was
behind those dropped from the row earlier, and a wildcard's octets are in it. -/
theorem ColdWildcardDrops.entry_before {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    {k : Nat} {d : ColdWildcardManyDrop} (here : drops[k]? = some d)
    {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (read : (uRowsLc mem).row rows d.slot = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) :
    es[coldWildcardGone (drops.take k) d.slot]? = some d.entry ∧
      (∀ occ, d.occ = some occ → ∃ check, (check = .Unchecked ∨ check = .Held) ∧
        ColdWildcardEntryMatch occ check pay.val d.entry) ∧
      d.occ = coldWildcardOccAt (coldWildcardAfterDrops (coldWildcardGone (drops.take k)) tracked) d.slot 0 := by
  obtain ⟨rows₁, before, _, _, taken, one⟩ := gone.at_rank here
  obtain ⟨sock₁, _, rest, met₁, pay₁, read₁, _, _, view₁, _, owner⟩ := one.head
  obtain ⟨sock₂, left, read₂, split, view₂, _⟩ := taken.row read view
  obtain rfl := Option.some.inj (Library.ok_inj (read₁.symm.trans read₂))
  obtain ⟨rfl, rfl, rfl⟩ := coldWildcard_view_unique view₁ view₂
  refine ⟨?_, owner, ?_⟩
  · rw [split, coldWildcardGone, ← List.length_map (f := ColdWildcardManyDrop.entry),
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [one.occ, taken.tracked_eq]; rfl

/-- The native check whose result has one more drop than the state it read made
exactly that drop. -/
theorem udp_drop_unfit_drop {mem : memory.Memory UM U P Rows Addr} {limits : Usize × Usize}
    (law : RowsOk (uRowsLc mem)) {at_ next : UdpState} {rows : Rows}
    {tracked before after : List ColdWildcardTracked} {drops : List ColdWildcardManyDrop}
    {k : Nat} {d : ColdWildcardManyDrop} (here : drops[k]? = some d)
    (report : d.report = .Sent (.Refused .DoesNotFit))
    (free : at_.send_error = none) (sizes : (at_.size4_max, at_.size6_max) = limits)
    (run : Udp.drop_unfit mem at_ = ok next) (filled : next.send_error ≠ none)
    (gone : ColdWildcardDrops mem limits.1 limits.2 rows tracked (drops.take k) at_.rows before)
    (more : ColdWildcardDrops mem limits.1 limits.2 rows tracked (drops.take (k + 1)) next.rows after) :
    (∃ after', ColdWildcardDropAt mem limits.1 limits.2 at_.rows before d next.rows after') ∧
      fits_family d.entry.remote d.entry.len limits.1 limits.2 = ok false ∧
      next.send_error = some (.TooLarge (udpSlotLimit limits d.entry.remote)) ∧
      next.send_error_at = UNFIT := by
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have cut : drops.take (k + 1) = drops.take k ++ [d] := by
    rw [List.take_add_one, here]; rfl
  have last : (drops.take (k + 1))[k]? = some d := by rw [List.getElem?_take_of_lt (by omega), here]
  have front : (drops.take (k + 1)).take k = drops.take k := by rw [List.take_take]; congr 1; omega
  obtain ⟨sock, es, met, pay, read, view⟩ := more.start_row (List.mem_of_getElem? last)
  obtain ⟨_, owner, occ⟩ := more.entry_before last read view
  rw [front] at occ
  obtain ⟨sock₁, es₁, read₁, split₁, view₁, _⟩ := gone.row read view
  obtain ⟨sock₂, es₂, read₂, split₂, view₂, _⟩ := more.row read view
  have queue : es₁ = d.entry :: es₂ := by
    have same_ : coldWildcardDropsAt (drops.take (k + 1)) d.slot =
        coldWildcardDropsAt (drops.take k) d.slot ++ [d] := by
      rw [cut]; simp [coldWildcardDropsAt]
    rw [same_, split₁, List.map_append, List.append_assoc] at split₂
    exact List.append_cancel_left split₂
  subst queue
  obtain ⟨n, count⟩ := udp_drop_unfit_count run
  cases drop_unfit_exact mem count run with
  | none _ same_ => rw [same_] at filled; exact (filled free).elim
  | dropped i sock m popped lim lenLim _ _ unfit refuse limEq lenEq next_ =>
    have rowsEq : next.rows = popped.rows := by rw [next_]
    have slot : i = d.slot := by
      by_contra other
      have same_ := (udp_refuse_keeps law refuse).2 d.slot (Ne.symm other)
      rw [← rowsEq, read₁, read₂] at same_
      obtain rfl := Option.some.inj (Library.ok_inj same_)
      have := congrArg List.length (coldWildcard_view_unique view₁ view₂).1
      simp at this
    subst slot
    obtain rfl := Option.some.inj (Library.ok_inj (unfit.row.symm.trans read₁))
    obtain rfl : d.entry = m := Option.some.inj (Library.ok_inj ((front_view
      mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      view₁).symm.trans unfit.front))
    obtain ⟨tx', taken⟩ := refuse_takes_head law read₁ view₁ refuse
    subst sizes
    refine ⟨⟨_, ⟨sock, tx', es₂, met, pay, read₁, by rw [rowsEq]; exact taken.rowAt,
      .unfit unfit.notFailed unfit.unfit report, view₁, taken.view, owner⟩,
      by rw [rowsEq]; exact taken.rowOther, by rw [rowsEq]; exact taken.count,
      by rw [occ, gone.tracked_eq]; rfl, rfl⟩, unfit.unfit, ?_, by rw [next_]⟩
    have read := udpSlotLimit_read (at_.size4_max, at_.size6_max) d.entry.remote
    have : lim = udpFamilyLimit (at_.size4_max, at_.size6_max) d.entry.remote := by
      rw [limEq]; cases d.entry.remote <;> rfl
    rw [← this, lenEq] at read
    rw [next_, Library.ok_inj read]

/-- How a drain starts: with the report owed on entry, before the first of its
drops, or with the check in `set_sizes`, which may have made the first. -/
def UdpDrainStart (mem : memory.Memory UM U P Rows Addr) (limits : Usize × Usize)
    (old : Option UdpState) (u : UdpState) (rows : Rows) (earlier : Nat) : Prop :=
  (earlier = 1 ∧ rows = u.rows) ∨
  (earlier = 0 ∧ ∃ before, old = some before ∧ before.send_error = none ∧
    Udp.set_sizes mem before limits.1 limits.2 = ok u ∧ rows = before.rows)

/-- The size check behind one size refusal of a drain. -/
theorem ColdWildcardDropsPulled.size_refused {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {limits : Usize × Usize} (law : RowsOk (uRowsLc mem)) {old : Option UdpState} {u : UdpState}
    {rows : Rows} {tracked : List ColdWildcardTracked} {earlier : Nat}
    {drops : List ColdWildcardManyDrop} (sizes : (u.size4_max, u.size6_max) = limits)
    (start : UdpDrainStart mem limits old u rows earlier)
    (pulled : ColdWildcardDropsPulled mem now limits rows tracked u earlier drops)
    {k : Nat} {d : ColdWildcardManyDrop} (here : drops[k]? = some d)
    (report : d.report = .Sent (.Refused .DoesNotFit))
    {occ : ColdWildcardOccurrence} (wild : d.occ = some occ) :
    ColdWildcardSizeRefused mem now limits old u rows tracked drops k (earlier + k) d occ := by
  obtain ⟨answers, next, mid, after, pulls, number, more, filled, answer⟩ := pulled k d here
  rw [report] at answer
  have unfit : next.send_error_at = UNFIT := by
    by_contra other
    obtain ⟨⟨_, eq⟩, _⟩ := udp_pull_other filled other answer
    cases eq
  have keep := (pulls.keeps law).1
  have nextSizes : (next.size4_max, next.size6_max) = limits := by rw [keep.1, keep.2, sizes]
  -- The state the check read, with the drops made before it.
  have check : ∃ at_ before, UdpSizeCheckAt mem now limits old u (earlier + k) at_ next ∧
      at_.send_error = none ∧ (at_.size4_max, at_.size6_max) = limits ∧
      Udp.drop_unfit mem at_ = ok next ∧
      ColdWildcardDrops mem limits.1 limits.2 rows tracked (drops.take k) at_.rows before := by
    cases total : earlier + k with
    | zero =>
      obtain ⟨rfl, rfl⟩ : earlier = 0 ∧ k = 0 := by omega
      rcases start with ⟨one, _⟩ | ⟨_, before, old_, free, wrote, rfl⟩
      · cases one
      · obtain rfl := List.length_eq_zero_iff.mp (number.trans total)
        cases pulls
        refine ⟨_, tracked, .written old_ free wrote, free, rfl, ?_, .nil _ _⟩
        unfold Udp.set_sizes at wrote
        simpa only [free, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] using wrote
    | succ m =>
      obtain ⟨prior, earlierAnswers, r, pulls₁, count₁, owed, pull⟩ := pulls.last (number.trans total)
      have prefix_ : ∃ before, ColdWildcardDrops mem limits.1 limits.2 rows tracked (drops.take k)
          prior.rows before := by
        cases k with
        | zero =>
          rcases start with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · obtain rfl := List.length_eq_zero_iff.mp (show earlierAnswers.length = 0 by omega)
            cases pulls₁
            exact ⟨tracked, .nil _ _⟩
          · omega
        | succ j =>
          have lt := (List.getElem?_eq_some_iff.mp here).1
          obtain ⟨answers₂, at₂, _, left, pulls₂, count₂, chain, _⟩ :=
            pulled j drops[j] (List.getElem?_eq_getElem (by omega))
          obtain rfl := pulls₂.unique pulls₁ (by omega)
          exact ⟨left, chain⟩
      obtain ⟨before, gone⟩ := prefix_
      have priorUnfit : prior.send_error_at = UNFIT := by
        by_contra other
        rcases (udp_pull_owed_keeps law owed pull).2 other with none_ | other'
        · exact filled none_
        · exact other' unfit
      obtain ⟨eq, middle, dropped, failed⟩ := udp_pull_unfit owed priorUnfit pull
      have middleFilled : middle.send_error ≠ none := fun free => by
        rcases (udp_queue_failed_keeps law free failed).2 with none_ | other
        · exact filled none_
        · exact other unfit
      obtain rfl := udp_queue_failed_filled middleFilled failed
      rw [eq] at pull
      have keep₁ := (pulls₁.keeps law).1
      exact ⟨_, before, count₁ ▸ .pulled pulls₁ owed priorUnfit pull, rfl,
        by rw [← sizes, ← keep₁.1, ← keep₁.2], dropped, gone⟩
  obtain ⟨at_, before, ran, free, atSizes, run, gone⟩ := check
  obtain ⟨⟨after', one⟩, tooLong, slot, _⟩ :=
    udp_drop_unfit_drop law here report free atSizes run filled gone more
  obtain ⟨_, _, _, _, _, _, _, _, _, _, owner⟩ := one.head
  obtain ⟨_, _, match_⟩ := owner occ wild
  rw [match_.remoteEq] at slot
  refine ⟨match_.lenEq, match_.remoteEq, tooLong, ?_,
    ⟨at_, next, before, after', answers, mid, ran, free, atSizes, run, gone, one,
      udpSlotLimit_read limits occ.remote, slot, unfit, nextSizes, pulls, number, answer⟩⟩
  have numbers := (fits_family_false_iff _ _ _).mp tooLong
  rwa [match_.remoteEq, match_.lenEq] at numbers

end UdpSizeCheck

#print axioms udp_drop_unfit_drop
#print axioms ColdWildcardDropsPulled.size_refused

end StackGlue.Poll
