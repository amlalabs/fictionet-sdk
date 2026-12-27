import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Conn.IncarnationEmpty
import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Effect.Tcp.ArriveSlow
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame
import TcpLayer.Top.Calls.FailedV6
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.DeferredRow
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.PrepareSteps
import TcpLayer.Top.Join.ResolutionHost.HostOpen
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Join.TimersRun
import TcpLayer.Top.Wake.PutOff
import TcpLayer.Top.Wake.Rests

/-! # Quiet unput connections across non-prepare calls

`QuietUnput mem t nm s`: the clock of `s` is at most `t`, and if the connection `nm` has an open row
in `s`, it owes nothing, is not marked deferred, and its timers wake after `t`.

At a host at rest, any connection not put off satisfies `QuietUnput` (`QuietUnput.of_rests`). Every
unblocking, pull, settlement, timer, lookup-failure, probe-due, emit, deferred and unsent call at a
time up to `t` keeps it — even when other rows were deferred and are unblocked or sent — and a quiet
connection is not put off (`QuietUnput.not_put_off`). `NotPreparedFor mem nm s` is preserved by
`waiting_for_v6` and consumed by `emit`, `deferred` and `unsent` to leave `nm` untouched. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open TcpLayerTopTimersWakeStep (isDefRow)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s next : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {t : Nat} {nm : TcpName}

/-! ## Quiet unput connections and `NotPreparedFor` -/

/-- A row of `nm` in `s` that is still open owes nothing, is not marked deferred, and wakes after `t`. -/
def QuietUnput (mem : memory.Memory M Bf Rn Rw Ow) (t : Nat) (nm : TcpName)
    (s : Tcp M Bf Rn Rw Ow) : Prop :=
  s.clock.val ≤ t ∧
    ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation →
      row.incarnation.state ≠ .Closed →
        row.owes = false ∧
        (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        t < row.incarnation.timers.wake.val

/-- Connection `nm` is not the prepared row of `s` while it has an open row. -/
def NotPreparedFor (mem : memory.Memory M Bf Rn Rw Ow) (nm : TcpName)
    (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation →
    row.incarnation.state ≠ .Closed → s.prepared ≠ .Row nm.row

theorem QuietUnput.at_mtu {mtu : U32} :
    QuietUnput mem t nm { s with device_mtu := mtu } ↔ QuietUnput mem t nm s := Iff.rfl

theorem NotPreparedFor.at_mtu {mtu : U32} :
    NotPreparedFor mem nm { s with device_mtu := mtu } ↔ NotPreparedFor mem nm s := Iff.rfl

theorem QuietUnput.weaker {t' : Nat} (earlier : t' ≤ t) (quiet : QuietUnput mem t nm s)
    (clock : s.clock.val ≤ t') : QuietUnput mem t' nm s :=
  ⟨clock, fun row slot gen open_ =>
    let ⟨owes, clear, wake⟩ := quiet.2 row slot gen open_
    ⟨owes, clear, lt_of_le_of_lt earlier wake⟩⟩

/-- A quiet connection is not put off. -/
theorem QuietUnput.not_put_off (quiet : QuietUnput mem t nm s) : ¬ PutOff mem s (tcpNameId nm) := by
  rintro ⟨-, i, row, slot, is, open_, marked⟩
  have same : (⟨i, row.generation⟩ : TcpName) = nm := tcpNameId_inj is
  cases same
  exact marked (quiet.2 row slot rfl open_).2.1

/-- A host at rest leaves every connection that is not put off quiet. -/
theorem QuietUnput.of_rests (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rests : RestsAt mem s t) (clock : s.clock.val ≤ t)
    (unput : ¬ PutOff mem s (tcpNameId nm)) : QuietUnput mem t nm s := by
  obtain ⟨-, _, base, -⟩ := rel
  refine ⟨clock, fun row slot gen open_ => ?_⟩
  have owes : row.owes = false := (rests.rows nm.row row slot).1.resolve_right fun h => open_ h.1
  have unmarked : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    by_contra marked
    have rowsMask := base.toRel.host_queue.deferred_rows_sync ⟨nm.row, row, slot, open_, marked⟩
    have some_ : s.deferred_mask ≠ 0#u8 := fun zero => rowsMask (by simp [zero])
    exact unput ⟨(rests.putOff some_).2.symm, nm.row, row, slot, by unfold slotRecordId; rw [gen], open_, marked⟩
  have notDef : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := fun hDef =>
    hDef.2 unmarked
  exact ⟨owes, unmarked, (rests.rows nm.row row slot).2 notDef⟩

end TcpTop

namespace TcpLayerTopQuietUnput

open TcpTop (QuietUnput NotPreparedFor)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s next : Tcp M Bf Rn Rw Ow} {t : Nat} {nm : TcpName}

/-- A `HeldAs` step that leaves `nm` absent, of another generation, or closed keeps `QuietUnput`. -/
theorem quiet_of_held_inactive (kept : HoldersKept mem s next) (clock : next.clock.val ≤ t)
    (inactive : ∀ row, SlotSome mem s nm.row row → row.generation ≠ nm.generation ∨
      row.incarnation.state = .Closed) : QuietUnput mem t nm next :=
  ⟨clock, fun row slot gen open_ => by
    obtain ⟨old, prior, held⟩ := kept.back nm.row row slot
    rcases inactive old prior with neGen | closed
    · exact absurd (held.generation.symm.trans gen) neGen
    · exact absurd (held.closed closed) open_⟩

/-- A `HeldAs` step that leaves `nm` absent, of another generation, or closed gives `NotPreparedFor`. -/
theorem notPrep_of_held_inactive (kept : HoldersKept mem s next)
    (inactive : ∀ row, SlotSome mem s nm.row row → row.generation ≠ nm.generation ∨
      row.incarnation.state = .Closed) : NotPreparedFor mem nm next :=
  fun row slot gen open_ => by
    obtain ⟨old, prior, held⟩ := kept.back nm.row row slot
    rcases inactive old prior with neGen | closed
    · exact absurd (held.generation.symm.trans gen) neGen
    · exact absurd (held.closed closed) open_

/-- A prepared state other than `.Row nm.row` immediately gives `NotPreparedFor`. -/
theorem notPrep_of_ne (ne : s.prepared ≠ .Row nm.row) : NotPreparedFor mem nm s :=
  fun _ _ _ _ => ne

/-- Changing the rows only at another slot, with `clock ≤ t`, keeps `QuietUnput`. -/
theorem quiet_of_same_slot (quiet : QuietUnput mem t nm s) (clock : next.clock.val ≤ t)
    (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (sameRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows nm.row =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row) :
    QuietUnput mem t nm next :=
  ⟨clock, fun row ⟨n, counted, inside, read⟩ gen open_ =>
    quiet.2 row ⟨n, sameCount.symm.trans counted, inside, sameRow.symm.trans read⟩ gen open_⟩

theorem ok_triple_inj {α β γ : Type _} {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ}
    (h : ok (a1, b1, c1) = ok (a2, b2, c2)) : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 :=
  let ⟨ha, hbc⟩ := Prod.mk.inj (Library.ok_inj h)
  let ⟨hb, hc⟩ := Prod.mk.inj hbc
  ⟨ha, hb, hc⟩

/-- Stepping the clock up to `t` keeps `QuietUnput`. -/
theorem of_step_clock (quiet : QuietUnput mem t nm s) {asked tick : U64}
    (by_ : callTime asked ≤ t) (run : Tcp.step_clock mem s asked = ok (tick, next)) :
    QuietUnput mem t nm next ∧ tick.val ≤ t := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run.symm.trans (TcpLayerStepClock.step_clock_eq mem s asked)))
  have bound : (effNow s asked).val ≤ t := by
    rw [effNow_val]
    exact Nat.max_le.mpr ⟨by_, quiet.1⟩
  refine ⟨⟨?_, fun row slot gen open_ => ?_⟩, bound⟩
  · rw [stepped_eq]; exact bound
  · have slot' : SlotSome mem s nm.row row := by rw [stepped_eq] at slot; exact slot
    exact quiet.2 row slot' gen open_

/-- Clearing deferrals keeps `QuietUnput`: an unmarked row is left untouched. -/
theorem of_clear_deferred (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    (run : Tcp.clear_deferred mem s = ok next) : QuietUnput mem t nm next := by
  have cleared := run
  rw [TcpEffect.Tcp.clear_deferred_eq] at run
  simp only [lift, bind_ok] at run
  split at run
  · obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    obtain ⟨rows', -, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    have rel := RowsRel.of_clear_deferred (R := fun old row =>
      ∃ marked, row = TcpLayerTopTimersDeferred.walkRow marked old)
      laws (fun marked _ => ⟨marked, rfl⟩) counted cleared
    refine ⟨quiet.1, fun row slot gen open_ => ?_⟩
    obtain ⟨old, prior, marked, hEq⟩ := rel.back nm.row row slot
    have holder := SameHolder.of_walk marked old
    have genOld : old.generation = nm.generation := holder.generation.symm.trans (hEq ▸ gen)
    have openOld : old.incarnation.state ≠ .Closed := fun closed => open_ (hEq ▸ holder.closed closed)
    have ⟨owes, clear, wake⟩ := quiet.2 old prior genOld openOld
    have unchanged : TcpLayerTopTimersDeferred.walkRow marked old = old := by
      unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
      have bitOff : ((old.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = false :=
        Bool.eq_false_iff.mpr fun hTrue =>
          (TcpLayerTopTimersDeferred.deferred_bit_iff old.incarnation.cold_mask).mp hTrue clear
      cases marked <;> simp [bitOff]
    rw [unchanged] at hEq
    subst hEq
    exact ⟨owes, clear, wake⟩
  · obtain rfl := Library.ok_inj run
    exact quiet

theorem of_maybe_clear_deferred (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {now : U64} (run : Tcp.maybe_clear_deferred mem s now = ok next) : QuietUnput mem t nm next := by
  rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run
  split at run
  · exact of_clear_deferred laws quiet run
  · obtain rfl := Library.ok_inj run; exact quiet

theorem of_clear_if_needed (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {now : U64}
    (run : (if s.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem s now else ok s) = ok next) :
    QuietUnput mem t nm next := by
  split at run
  · exact of_maybe_clear_deferred laws quiet run
  · obtain rfl := Library.ok_inj run; exact quiet

theorem reset_closed_in_place_state {row1 row2 : conn.Conn Bf Rn}
    (hReset : conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row1 = ok row2) :
    row2.incarnation.state = .Closed := by
  rw [conn.Conn.reset_closed_in_place_eq] at hReset
  obtain ⟨inc, hEmpty, hReset⟩ := Library.bind_ok_inv hReset
  rw [conn.Incarnation.EMPTY_eq] at hEmpty
  obtain ⟨_, _, hEmpty⟩ := Library.bind_ok_inv hEmpty
  obtain ⟨_, _, hEmpty⟩ := Library.bind_ok_inv hEmpty
  obtain rfl := Library.ok_inj hEmpty
  obtain ⟨_, _, hReset⟩ := Library.bind_ok_inv hReset
  obtain ⟨_, _, hReset⟩ := Library.bind_ok_inv hReset
  obtain ⟨_, _, hReset⟩ := Library.bind_ok_inv hReset
  obtain ⟨_, _, hReset⟩ := Library.bind_ok_inv hReset
  obtain ⟨_, _, hReset⟩ := Library.bind_ok_inv hReset
  obtain rfl := Library.ok_inj hReset
  rfl

end TcpLayerTopQuietUnput

namespace TcpTop

open TcpLayerTopQuietUnput

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s next : Tcp M Bf Rn Rw Ow} {t : Nat} {nm : TcpName}

/-- Unblocking TCP keeps a quiet connection quiet, even when other rows were deferred. -/
theorem QuietUnput.of_unblocked (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok next) : QuietUnput mem t nm next := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok next at run
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · exact of_clear_deferred laws quiet run
  · obtain rfl := Library.ok_inj run; exact quiet

/-- A failed IPv6 lookup touches only wait markers, soft errors and reports. -/
theorem QuietUnput.of_failed_v6 (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {now : U64} {token : U128}
    (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok next) : QuietUnput mem t nm next := by
  have run' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token =
      ok next := run
  have frame := (TcpLayerTop.failed_v6_frame run').1
  obtain ⟨sameCount, reads⟩ := TcpLayerTop.failed_v6_rows laws.rows run'
  refine ⟨by rw [frame]; exact quiet.1, fun row ⟨n, counted, inside, read⟩ gen open_ => ?_⟩
  rw [reads nm.row] at read
  obtain ⟨old, priorRead, rfl⟩ : ∃ old,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some old) ∧
      row = (if token ≠ 0#u128 ∧ old.incarnation.wait_v6 = token then
        TcpEffect.failedResolutionRow old else old) := by
    obtain ⟨o, _, hRead, _⟩ := laws.rows.1 s.rows nm.row
    rw [hRead, bind_ok] at read
    cases o with
    | none => cases Library.ok_inj read
    | some old => exact ⟨old, hRead, (Option.some.inj (Library.ok_inj read)).symm⟩
  have prior : SlotSome mem s nm.row old := ⟨n, sameCount.symm.trans counted, inside, priorRead⟩
  by_cases hHit : token ≠ 0#u128 ∧ old.incarnation.wait_v6 = token
  · rw [ite_eq_left hHit] at gen open_ ⊢
    unfold TcpEffect.failedResolutionRow at gen open_ ⊢
    exact quiet.2 old prior gen open_
  · rw [ite_eq_right hHit] at gen open_ ⊢
    exact quiet.2 old prior gen open_

/-- Pulling a report writes reports and advances the clock at most to `now`. -/
theorem QuietUnput.of_pull (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {now : U64} (by_ : callTime now ≤ t) {up}
    (run : (tcpTakes mem).pull s now = ok (up, next)) : QuietUnput mem t nm next := by
  have rel := RowsRel.of_pull laws run
  have clockBound : next.clock.val ≤ t := by
    have spec := TcpLayerTopClosePull.takes_pull_spec mem s now
    change (tcpTakes mem).pull s now = _ at spec
    rw [spec] at run
    split at run
    · let clocked : Tcp M Bf Rn Rw Ow :=
        if s.clock.val < (clockAt now).val then { s with clock := clockAt now } else s
      have clockedBound : clocked.clock.val ≤ t := by
        dsimp only [clocked]
        split
        · rw [clockAt_val]; exact by_
        · exact quiet.1
      have native := run
      rw [TcpEffect.Tcp.pull_report_eq] at native
      obtain ⟨count, counted, _⟩ := Library.bind_ok_inv native
      obtain ⟨_, _, _, pulled, -⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows clocked count counted
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run.symm.trans pulled)
      exact clockedBound
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      have ⟨_, hi⟩ := TcpLayerTopClosePull.quietClock_between s now
      exact le_trans hi (Nat.max_le.mpr ⟨quiet.1, by_⟩)
  refine ⟨clockBound, fun row slot gen open_ => ?_⟩
  obtain ⟨old, prior, _, rfl⟩ := rel.back nm.row row slot
  exact quiet.2 old prior gen open_

/-- Settling a closed row leaves every open row untouched and every closed row closed. -/
theorem QuietUnput.of_settle (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {at_ : Usize} {did : Bool} (run : Tcp.settle mem s at_ = ok (did, next)) :
    QuietUnput mem t nm next := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, hRead, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact quiet
  | some row =>
    obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact quiet
    · rename_i hNotSkip
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have clearTail : ∀ {s1 : Tcp M Bf Rn Rw Ow}, QuietUnput mem t nm s1 →
          (do
            let (p, b2) ←
              match s1.prepared with
              | Prepared.Nothing => ok (Prepared.Nothing, false)
              | Prepared.Reset => ok (Prepared.Reset, false)
              | Prepared.Row p1 => do
                  let b3 ← if p1 = at_ then ok true else ok false
                  ok (s1.prepared, b3)
            let p1 ← if b2 then ok Prepared.Nothing else ok p
            let (o1, row_mut_back) ←
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_
            match o1 with
            | none =>
              let t1 := row_mut_back none
              ok (true, { s1 with rows := t1, prepared := p1 })
            | some row1 =>
              let row2 ← conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row1
              let t1 := row_mut_back (some row2)
              ok (true, { s1 with rows := t1, prepared := p1 })) = ok (did, next) →
          QuietUnput mem t nm next := by
        intro s1 hq hTail
        obtain ⟨⟨_, _⟩, _, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
        obtain ⟨⟨o1, back⟩, hMut, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        cases o1 with
        | none =>
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail
          exact quiet_of_same_slot hq hq.1
            (congrArg _ (laws.rows.2.2.2 _ _ _ hMut))
            (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
              (laws.rows.2.2.2 _ _ _ hMut))
        | some row1 =>
          obtain ⟨row2, hReset, hTail⟩ := Library.bind_ok_inv hTail
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s1.rows at_ row1 back hMut row2
          by_cases here : nm.row = at_
          · refine ⟨hq.1, fun found ⟨_, _, _, hFound⟩ _ open_ => ?_⟩
            rw [reads nm.row, ite_eq_left here] at hFound
            obtain rfl := Option.some.inj (Library.ok_inj hFound)
            exact absurd (reset_closed_in_place_state (mem := mem) hReset) open_
          · exact quiet_of_same_slot hq hq.1 sameCount ((reads nm.row).trans (ite_eq_right here))
      split at run
      · exact clearTail quiet run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact quiet
        · obtain ⟨s1, hFlush, run⟩ := Library.bind_ok_inv run
          have hq1 : QuietUnput mem t nm s1 := by
            have hClosed : row.incarnation.state = .Closed := by
              cases hSt : row.incarnation.state <;> simp [hSt] at hb
              · rfl
              all_goals obtain rfl := hb.symm; simp at hNotSkip
            cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp hFlush with
            | vacant slot =>
              exact quiet_of_same_slot quiet quiet.1
                (congrArg _ (laws.rows.2.2.2 _ _ _ slot))
                (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
                  (laws.rows.2.2.2 _ _ _ slot))
            | quiet slot _ =>
              obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ _ _ slot _
              refine quiet_of_same_slot quiet quiet.1 sameCount ?_
              rw [reads nm.row]
              split
              · rename_i hEq
                subst hEq
                obtain ⟨_, _, hSeen, hEdit⟩ := laws.rows.1 s.rows nm.row
                obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans slot))
                exact hSeen.symm
              · rfl
            | owed slot _ owe =>
              obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
              obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ _ _ slot _
              by_cases here : nm.row = at_
              · refine ⟨quiet.1, fun found ⟨_, _, _, hFound⟩ _ open_ => ?_⟩
                rw [reads nm.row, ite_eq_left here] at hFound
                obtain rfl := Option.some.inj (Library.ok_inj hFound)
                obtain ⟨_, _, hSeen, hEdit⟩ := laws.rows.1 s.rows at_
                obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans slot))
                obtain rfl := Option.some.inj (Library.ok_inj (hRead.symm.trans hSeen))
                exact absurd hClosed open_
              · exact quiet_of_same_slot quiet quiet.1 sameCount
                  ((reads nm.row).trans (ite_eq_right here))
          exact clearTail hq1 run

/-- Taking a pending path-MTU lesson leaves every row and the clock unchanged. -/
theorem QuietUnput.of_learned (quiet : QuietUnput mem t nm s) {lesson}
    (run : (TcpLayerTopJoin.tcpLearns mem).learned s = ok (lesson, next)) : QuietUnput mem t nm next := by
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((TcpLayerTopJoin.learned_eq mem s).symm.trans run)
  exact quiet

/-- A path-MTU probe notice only steps TCP's clock. -/
theorem QuietUnput.of_probe_due (quiet : QuietUnput mem t nm s) {now : U64} (by_ : callTime now ≤ t)
    {proto notice answer}
    (run : (tcpTakes mem).arrive s now (.ProbeDue proto notice) = ok (answer, next)) :
    QuietUnput mem t nm next := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.ProbeDue proto notice) = ok (answer, next) at run
  rw [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  exact (of_step_clock quiet by_ clock).1

/-- Timing held text leaves a row that owes nothing untouched and steps the clock at most to `now`. -/
theorem QuietUnput.of_held_text_waits (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {now : U64} (by_ : callTime now ≤ t) (run : Tcp.held_text_waits mem s now = ok next) :
    QuietUnput mem t nm next := by
  cases untimed : s.text_untimed with
  | false =>
    obtain rfl := Library.ok_inj (((TcpEffect.held_text_waits_effect mem).mpr (.timed untimed)).symm.trans run)
    exact quiet
  | true =>
    have rel := held_text_waits_walked laws untimed run
    have clockBound : next.clock.val ≤ t := by
      cases (TcpEffect.held_text_waits_effect mem).mp run with
      | timed h => exact nomatch untimed.symm.trans h
      | walk => rw [effNow_val]; exact Nat.max_le.mpr ⟨by_, quiet.1⟩
    refine ⟨clockBound, fun row slot gen open_ => ?_⟩
    obtain ⟨old, prior, rfl⟩ := rel.back nm.row row slot
    obtain ⟨_, _, _, -, shape, -⟩ := TcpEffect.heldRow_shape (effNow s now) old
    have genOld : old.generation = nm.generation := by rw [shape] at gen; exact gen
    have openOld : old.incarnation.state ≠ .Closed := by rw [shape] at open_; exact open_
    have ⟨owes, clear, wake⟩ := quiet.2 old prior genOld openOld
    have same : TcpEffect.heldRow (effNow s now) old = old := by simp [TcpEffect.heldRow, owes]
    rw [same]
    exact ⟨owes, clear, wake⟩

/-- Running timers at a time up to `t` leaves a quiet row untouched or closes a timed-out half-open row. -/
theorem QuietUnput.of_run_timers (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {now : U64} (by_ : callTime now ≤ t) (run : Tcp.run_timers mem s now = ok next) :
    QuietUnput mem t nm next := by
  obtain ⟨tick, _, ready, _, clockRun, clearRun, -, walk⟩ := TcpEffect.run_timers_ran mem run
  obtain ⟨quietClocked, tickLe⟩ := of_step_clock quiet by_ clockRun
  have quietReady : QuietUnput mem t nm ready := of_clear_if_needed laws quietClocked clearRun
  refine walk (QuietUnput mem t nm) quietReady fun at_ cur after _ step hq => ?_
  have rest : after = { cur with
      rows := after.rows, reports_owed := after.reports_owed, advice_owed := after.advice_owed } := by
    unfold TcpEffect.timersAt at step
    obtain ⟨⟨slot, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases slot with
    | none => cases Library.ok_inj step; rfl
    | some => obtain ⟨_, _, step⟩ := Library.bind_ok_inv step; cases Library.ok_inj step; rfl
  have clockAfter : after.clock.val ≤ t := by rw [rest]; exact hq.1
  by_cases here : at_ = nm.row
  · subst here
    have orig := step
    unfold TcpEffect.timersAt at step
    obtain ⟨⟨slot, back⟩, hMut, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases slot with
    | none =>
      obtain rfl := Library.ok_inj step
      exact quiet_of_same_slot hq hq.1
        (congrArg _ (laws.rows.2.2.2 _ _ _ hMut))
        (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
          (laws.rows.2.2.2 _ _ _ hMut))
    | some row =>
      by_cases active : row.generation = nm.generation ∧ row.incarnation.state ≠ .Closed
      · obtain ⟨_, _, hRead, hEdit⟩ := laws.rows.1 cur.rows nm.row
        obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans hMut))
        obtain ⟨⟨⟨_, _⟩, left⟩, hRow, step⟩ := Library.bind_ok_inv step
        obtain rfl := Library.ok_inj step
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 cur.rows nm.row row back hMut left
        refine ⟨hq.1, fun found ⟨n, counted, inside, hFound⟩ _ open_ => ?_⟩
        rw [reads nm.row, ite_eq_left rfl] at hFound
        obtain rfl := Option.some.inj (Library.ok_inj hFound)
        have prior : SlotSome mem cur nm.row row := ⟨n, sameCount.symm.trans counted, inside, hRead⟩
        have ⟨owes, clear, wake⟩ := hq.2 row prior active.1 active.2
        have notDue : ¬ row.incarnation.timers.wake ≤ tick := by
          rw [UScalar.le_equiv]; omega
        unfold TcpEffect.rowTimers at hRow
        simp only [notDue, ↓reduceIte, bind_ok, uncurry_apply_pair, TcpEffect.end_half_open_eq] at hRow
        split at hRow
        · simp only [Std.bind_assoc, bind_ok, uncurry_apply_pair] at hRow
          obtain ⟨ended, hDel, hRow⟩ := Library.bind_ok_inv hRow
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hRow
          obtain ⟨_, _, _, -, -, -, hClose⟩ :=
            (TcpEffect.delete_timed_out_effect _ _ _ _ row .UserTimeout ended).mp hDel
          rw [TcpEffect.close_row_eq] at hClose
          obtain rfl := Library.ok_inj hClose
          exact absurd rfl open_
        · simp only [bind_ok, uncurry_apply_pair] at hRow
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hRow
          exact ⟨owes, clear, wake⟩
      · have kept := ((RowsKept.refl cur).of_timers_at (laws := laws) orig).holders
        refine quiet_of_held_inactive kept clockAfter fun found ⟨_, _, _, hFound⟩ => ?_
        obtain ⟨_, _, hRead, hEdit⟩ := laws.rows.1 cur.rows nm.row
        obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans hMut))
        obtain rfl := Option.some.inj (Library.ok_inj (hFound.symm.trans hRead))
        exact Classical.not_and_iff_not_or_not.mp active |>.imp_right Classical.not_not.mp
  · unfold TcpEffect.timersAt at step
    obtain ⟨⟨slot, back⟩, hMut, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases slot with
    | none =>
      obtain rfl := Library.ok_inj step
      exact quiet_of_same_slot hq hq.1
        (congrArg _ (laws.rows.2.2.2 _ _ _ hMut))
        (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
          (laws.rows.2.2.2 _ _ _ hMut))
    | some row =>
      obtain ⟨⟨⟨_, _⟩, left⟩, _, step⟩ := Library.bind_ok_inv step
      obtain rfl := Library.ok_inj step
      obtain ⟨sameCount, reads⟩ := laws.rows.2.1 cur.rows at_ row back hMut left
      exact quiet_of_same_slot hq hq.1 sameCount ((reads nm.row).trans (ite_eq_right (Ne.symm here)))

/-- Recording an IPv6 lookup marker touches only `wait_v6`. -/
theorem QuietUnput.of_waiting_for_v6 (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {token : U128}
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok next) : QuietUnput mem t nm next := by
  have rel := RowsRel.of_marked (R := fun old row => row = old ∨ row = { old with incarnation.wait_v6 := token })
    laws (fun _ => .inl rfl) (fun _ => .inr rfl) run
  have clockEq : next.clock = s.clock := by
    rcases TcpEffect.waiting_v6_effect mem run with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl
  refine ⟨clockEq ▸ quiet.1, fun row slot gen open_ => ?_⟩
  obtain ⟨old, prior, hEq⟩ := rel.back nm.row row slot
  rcases hEq with rfl | rfl
  · exact quiet.2 row prior gen open_
  · exact quiet.2 old prior gen open_

/-- Recording an IPv6 lookup marker keeps `NotPreparedFor`. -/
theorem NotPreparedFor.of_waiting_for_v6 (laws : TcpStorageLaws mem)
    (notPrep : NotPreparedFor mem nm s) {token : U128}
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok next) : NotPreparedFor mem nm next := by
  have rel := RowsRel.of_marked (R := fun old row => row = old ∨ row = { old with incarnation.wait_v6 := token })
    laws (fun _ => .inl rfl) (fun _ => .inr rfl) run
  have prepEq : next.prepared = s.prepared := by
    rcases TcpEffect.waiting_v6_effect mem run with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl
  intro row slot gen open_
  obtain ⟨old, prior, hEq⟩ := rel.back nm.row row slot
  rw [prepEq]
  rcases hEq with rfl | rfl
  · exact notPrep row prior gen open_
  · exact notPrep old prior gen open_

/-- Emitting a segment prepared for another row keeps a quiet connection quiet. -/
theorem QuietUnput.of_emit (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    (notPrep : NotPreparedFor mem nm s) {now : U64} (by_ : callTime now ≤ t) {out out' : Slice U8}
    (run : (tcpTakes mem).LayerInst.emit s now out = ok (next, out')) : QuietUnput mem t nm next := by
  have kept := (RunsKept.of_emit laws run).holders
  change Tcp.write_chosen mem s now out = ok (next, out') at run
  rw [TcpEffect.Tcp.write_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨hq, _⟩ := of_step_clock quiet by_ clockRun
  have prepClocked : clocked.prepared = s.prepared := by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)))
    rw [stepped_eq]
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    exact hq
  · obtain ⟨⟨_, _⟩, reset, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    obtain ⟨_, s1, taken, shape⟩ := TcpEffect.write_reset_frame reset
    obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTopTimersBurst.take_owed_shape mem _ taken
    rcases shape with rfl | rfl <;> exact quiet_of_same_slot hq hq.1 rfl rfl
  · rename_i j hPrep
    obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨table, _⟩, hWrite, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have shape : next.clock = clocked.clock ∧ next.rows = table := by
      split at run <;> (obtain ⟨rfl, _⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl⟩)
    by_cases here : j = nm.row
    · subst here
      refine quiet_of_held_inactive kept (shape.1 ▸ hq.1) fun old prior => ?_
      by_contra active
      have ⟨gen, open_⟩ := not_or.mp active
      exact notPrep old prior (Classical.not_not.mp gen) open_ (prepClocked ▸ hPrep)
    · cases slot with
      | none =>
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
        exact quiet_of_same_slot hq (shape.1 ▸ hq.1)
          (by rw [shape.2, laws.rows.2.2.2 _ _ _ hMut])
          (by rw [shape.2, laws.rows.2.2.2 _ _ _ hMut])
      | some row =>
        obtain ⟨⟨_, _⟩, _, hWrite⟩ := Library.bind_ok_inv hWrite
        simp only [uncurry_apply_pair] at hWrite
        split at hWrite
        · obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
          obtain ⟨conn1, _, hWrite⟩ := Library.bind_ok_inv hWrite
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 clocked.rows j row back hMut conn1
          exact quiet_of_same_slot hq (shape.1 ▸ hq.1) (shape.2 ▸ sameCount)
            (shape.2 ▸ (reads nm.row).trans (ite_eq_right (Ne.symm here)))
        · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 clocked.rows j row back hMut row
          exact quiet_of_same_slot hq (shape.1 ▸ hq.1) (shape.2 ▸ sameCount)
            (shape.2 ▸ (reads nm.row).trans (ite_eq_right (Ne.symm here)))

/-- Deferring a segment prepared for another row keeps a quiet connection quiet. -/
theorem QuietUnput.of_deferred (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    (notPrep : NotPreparedFor mem nm s) {now : U64} (by_ : callTime now ≤ t)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok next) : QuietUnput mem t nm next := by
  have kept := (RunsKept.of_deferred laws run).holders
  change Tcp.deferred_chosen mem s now = ok next at run
  rw [TcpEffect.Tcp.deferred_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨hq, _⟩ := of_step_clock quiet by_ clockRun
  have prepClocked : clocked.prepared = s.prepared := by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)))
    rw [stepped_eq]
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact hq
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      exact quiet_of_same_slot hq hq.1 rfl rfl
    · obtain ⟨⟨_, s2⟩, taken, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain rfl := Library.ok_inj run
      obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTopTimersBurst.take_owed_shape mem _ taken
      exact quiet_of_same_slot hq hq.1 rfl rfl
  · rename_i j hPrep
    obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨table, _⟩, hWrite, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have shape : next.clock = clocked.clock ∧ next.rows = table := by
      split at run <;> (obtain rfl := Library.ok_inj run; exact ⟨rfl, rfl⟩)
    by_cases here : j = nm.row
    · subst here
      refine quiet_of_held_inactive kept (shape.1 ▸ hq.1) fun old prior => ?_
      by_contra active
      have ⟨gen, open_⟩ := not_or.mp active
      exact notPrep old prior (Classical.not_not.mp gen) open_ (prepClocked ▸ hPrep)
    · cases slot with
      | none =>
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
        exact quiet_of_same_slot hq (shape.1 ▸ hq.1)
          (by rw [shape.2, laws.rows.2.2.2 _ _ _ hMut])
          (by rw [shape.2, laws.rows.2.2.2 _ _ _ hMut])
      | some row =>
        obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨c3, _, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 clocked.rows j row back hMut { c3 with owes := false }
        exact quiet_of_same_slot hq (shape.1 ▸ hq.1) (shape.2 ▸ sameCount)
          (shape.2 ▸ (reads nm.row).trans (ite_eq_right (Ne.symm here)))

private theorem of_unsent_chosen (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    (notPrep : NotPreparedFor mem nm s) {now : U64} (by_ : callTime now ≤ t)
    (run : Tcp.unsent_chosen mem s now = ok next) : QuietUnput mem t nm next := by
  have kept := (RunsKept.of_unsent_chosen laws run).holders
  rw [TcpEffect.Tcp.unsent_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨hq, _⟩ := of_step_clock quiet by_ clockRun
  have prepClocked : clocked.prepared = s.prepared := by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)))
    rw [stepped_eq]
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact hq
  · obtain ⟨⟨_, s2⟩, taken, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTopTimersBurst.take_owed_shape mem _ taken
    exact quiet_of_same_slot hq hq.1 rfl rfl
  · rename_i j hPrep
    obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨table, hWrite, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have shape : next.clock = clocked.clock ∧ next.rows = table := by
      split at run <;> (obtain rfl := Library.ok_inj run; exact ⟨rfl, rfl⟩)
    by_cases here : j = nm.row
    · subst here
      refine quiet_of_held_inactive kept (shape.1 ▸ hq.1) fun old prior => ?_
      by_contra active
      have ⟨gen, open_⟩ := not_or.mp active
      exact notPrep old prior (Classical.not_not.mp gen) open_ (prepClocked ▸ hPrep)
    · cases slot with
      | none =>
        obtain rfl := Library.ok_inj hWrite
        exact quiet_of_same_slot hq (shape.1 ▸ hq.1)
          (by rw [shape.2, laws.rows.2.2.2 _ _ _ hMut])
          (by rw [shape.2, laws.rows.2.2.2 _ _ _ hMut])
      | some row =>
        obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨conn2, _, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain rfl := Library.ok_inj hWrite
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 clocked.rows j row back hMut conn2
        exact quiet_of_same_slot hq (shape.1 ▸ hq.1) (shape.2 ▸ sameCount)
          (shape.2 ▸ (reads nm.row).trans (ite_eq_right (Ne.symm here)))

/-- Refusing a segment prepared for another row keeps a quiet connection quiet for every refusal reason. -/
theorem QuietUnput.of_unsent (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    (notPrep : NotPreparedFor mem nm s) {now : U64} (by_ : callTime now ≤ t)
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : (tcpTakes mem).LayerInst.unsent s now why = ok next) : QuietUnput mem t nm next := by
  have kept := (RunsKept.of_unsent laws run).holders
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now why = ok next at run
  rw [TcpEffect.Tcp.layer_unsent_eq] at run
  cases why with
  | Arguments | NoRoute =>
    dsimp only at run
    split at run
    · exact quiet.of_deferred laws notPrep by_ run
    all_goals exact of_unsent_chosen laws quiet notPrep by_ run
  | LocalNetwork =>
    dsimp only at run
    exact of_unsent_chosen laws quiet notPrep by_ run
  | TooLarge _ =>
    dsimp only at run
    rw [TcpEffect.Tcp.too_large_chosen_eq] at run
    split at run
    · exact of_unsent_chosen laws quiet notPrep by_ run
    · exact of_unsent_chosen laws quiet notPrep by_ run
    · rename_i j hPrep
      obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      by_cases here : j = nm.row
      · subst here
        have clockAfter : next.clock.val ≤ t := by
          cases slot with
          | none =>
            rw [TcpEffect.Tcp.unsent_chosen_eq] at run
            obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
            have eq := clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem _ now)
            have rflC : clocked = stepped { s with rows := back none } now :=
              (Prod.mk.inj (Library.ok_inj eq)).2
            have hC : clocked.clock.val ≤ t := by
              rw [rflC, stepped_eq, effNow_val]; exact Nat.max_le.mpr ⟨by_, quiet.1⟩
            simp only [uncurry_apply_pair] at run
            split at run
            · obtain rfl := Library.ok_inj run; exact hC
            · obtain ⟨⟨_, s2⟩, taken, run⟩ := Library.bind_ok_inv run
              simp only [uncurry_apply_pair] at run
              obtain rfl := Library.ok_inj run
              obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTopTimersBurst.take_owed_shape mem _ taken
              exact hC
            · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
              simp only [uncurry_apply_pair] at run
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              split at run <;> (obtain rfl := Library.ok_inj run; exact hC)
          | some row =>
            obtain ⟨conn1, _, run⟩ := Library.bind_ok_inv run
            split at run
            · obtain ⟨⟨_, s1⟩, clockRun, run⟩ := Library.bind_ok_inv run
              obtain rfl := Library.ok_inj run
              have eq := clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem _ now)
              have rflS : s1 = stepped { s with rows := back (some conn1), prepared := .Nothing } now :=
                (Prod.mk.inj (Library.ok_inj eq)).2
              rw [rflS, stepped_eq, effNow_val]
              exact Nat.max_le.mpr ⟨by_, quiet.1⟩
            · rw [TcpEffect.Tcp.unsent_chosen_eq] at run
              obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
              have eq := clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem _ now)
              have rflC : clocked = stepped { s with rows := back (some conn1) } now :=
                (Prod.mk.inj (Library.ok_inj eq)).2
              have hC : clocked.clock.val ≤ t := by
                rw [rflC, stepped_eq, effNow_val]; exact Nat.max_le.mpr ⟨by_, quiet.1⟩
              simp only [uncurry_apply_pair] at run
              split at run
              · obtain rfl := Library.ok_inj run; exact hC
              · obtain ⟨⟨_, s2⟩, taken, run⟩ := Library.bind_ok_inv run
                simp only [uncurry_apply_pair] at run
                obtain rfl := Library.ok_inj run
                obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTopTimersBurst.take_owed_shape mem _ taken
                exact hC
              · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
                simp only [uncurry_apply_pair] at run
                obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
                obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
                obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
                split at run <;> (obtain rfl := Library.ok_inj run; exact hC)
        refine quiet_of_held_inactive kept clockAfter fun old prior => ?_
        by_contra active
        have ⟨gen, open_⟩ := not_or.mp active
        exact notPrep old prior (Classical.not_not.mp gen) open_ hPrep
      · cases slot with
        | none =>
          have hSame := laws.rows.2.2.2 _ _ _ hMut
          have hq1 : QuietUnput mem t nm { s with rows := back none } :=
            quiet_of_same_slot quiet quiet.1
              (congrArg mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count hSame)
              (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) hSame)
          have hNp1 : NotPreparedFor mem nm { s with rows := back none } :=
            fun row ⟨n, counted, inside, read⟩ gen open_ =>
              notPrep row ⟨n, (congrArg mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count hSame).symm.trans counted,
                inside, (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
                  hSame).symm.trans read⟩ gen open_
          exact of_unsent_chosen laws hq1 hNp1 by_ run
        | some row =>
          obtain ⟨conn1, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows j row back hMut conn1
          split at run
          · obtain ⟨⟨_, s1⟩, clockRun, run⟩ := Library.bind_ok_inv run
            obtain rfl := Library.ok_inj run
            have hq1 : QuietUnput mem t nm { s with rows := back (some conn1), prepared := .Nothing } :=
              quiet_of_same_slot quiet quiet.1 sameCount
                ((reads nm.row).trans (ite_eq_right (Ne.symm here)))
            exact (of_step_clock hq1 by_ clockRun).1
          · have hq1 : QuietUnput mem t nm { s with rows := back (some conn1) } :=
              quiet_of_same_slot quiet quiet.1 sameCount
                ((reads nm.row).trans (ite_eq_right (Ne.symm here)))
            have hNp1 : NotPreparedFor mem nm { s with rows := back (some conn1) } :=
              fun found ⟨n, counted, inside, read⟩ gen open_ =>
                notPrep found ⟨n, sameCount.symm.trans counted, inside,
                  ((reads nm.row).trans (ite_eq_right (Ne.symm here))).symm.trans read⟩ gen open_
            exact of_unsent_chosen laws hq1 hNp1 by_ run
  | AddressUnreachable6 =>
    dsimp only at run
    obtain ⟨⟨table, prep, rep⟩, hMark, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have hq1 : QuietUnput mem t nm { s with rows := table, prepared := prep, reports_owed := rep } ∧
        NotPreparedFor mem nm { s with rows := table, prepared := prep, reports_owed := rep } := by
      split at hMark
      · obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark
        exact ⟨quiet, notPrep_of_ne nofun⟩
      · obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark
        exact ⟨quiet, notPrep_of_ne nofun⟩
      · rename_i j hPrep
        obtain ⟨⟨slot, back⟩, hMut, hMark⟩ := Library.bind_ok_inv hMark
        simp only [uncurry_apply_pair] at hMark
        obtain ⟨⟨rows', rep'⟩, hRow, hMark⟩ := Library.bind_ok_inv hMark
        simp only [uncurry_apply_pair] at hMark
        obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark
        cases slot with
        | none =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRow
          have hSame := laws.rows.2.2.2 _ _ _ hMut
          refine ⟨quiet_of_same_slot quiet quiet.1 (congrArg _ hSame)
            (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row) hSame), ?_⟩
          intro row ⟨n, counted, inside, read⟩ gen open_
          exact notPrep row ⟨n, (congrArg _ hSame).symm.trans counted, inside,
            (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
              hSame).symm.trans read⟩ gen open_
        | some conn =>
          obtain ⟨conn1, hFail, hRow⟩ := Library.bind_ok_inv hRow
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRow
          rw [TcpEffect.conn_resolution_failed_v6_eq] at hFail
          obtain rfl := Library.ok_inj hFail
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows j conn back hMut (TcpEffect.failedResolutionRow conn)
          let s1 : Tcp M Bf Rn Rw Ow := { s with
            rows := back (some (TcpEffect.failedResolutionRow conn)),
            prepared := s.prepared,
            reports_owed := s.reports_owed || (TcpEffect.failedResolutionRow conn).reports.pending }
          have slotBack : ∀ found, SlotSome mem s1 nm.row found →
              found.generation = nm.generation → found.incarnation.state ≠ .Closed →
              ∃ old, SlotSome mem s nm.row old ∧ old.generation = nm.generation ∧
                old.incarnation.state ≠ .Closed ∧
                old.owes = found.owes ∧
                old.incarnation.cold_mask = found.incarnation.cold_mask ∧
                old.incarnation.timers.wake = found.incarnation.timers.wake := by
            intro found ⟨n, counted, inside, hFound⟩ gen open_
            dsimp only [s1] at counted hFound
            rw [reads nm.row] at hFound
            by_cases here : nm.row = j
            · rw [ite_eq_left here] at hFound
              obtain rfl := Option.some.inj (Library.ok_inj hFound)
              unfold TcpEffect.failedResolutionRow at gen open_ ⊢
              obtain ⟨_, _, hSeen, hEdit⟩ := laws.rows.1 s.rows j
              obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans hMut))
              exact ⟨conn, ⟨n, sameCount.symm.trans counted, inside, here ▸ hSeen⟩, gen, open_, rfl, rfl, rfl⟩
            · rw [ite_eq_right here] at hFound
              exact ⟨found, ⟨n, sameCount.symm.trans counted, inside, hFound⟩, gen, open_, rfl, rfl, rfl⟩
          refine ⟨⟨quiet.1, fun found slot gen open_ => ?_⟩, fun found slot gen open_ => ?_⟩
          · obtain ⟨old, prior, gO, oO, hOwes, hMask, hWake⟩ := slotBack found slot gen open_
            have ⟨owes, clear, wake⟩ := quiet.2 old prior gO oO
            exact ⟨hOwes ▸ owes, hMask ▸ clear, hWake ▸ wake⟩
          · obtain ⟨old, prior, gO, oO, -⟩ := slotBack found slot gen open_
            exact notPrep old prior gO oO
    exact of_unsent_chosen laws hq1.1 hq1.2 by_ run

end TcpTop
