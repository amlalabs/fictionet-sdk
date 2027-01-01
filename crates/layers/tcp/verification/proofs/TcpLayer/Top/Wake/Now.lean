import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Top.Calls.Relation

/-! # TCP asks for a poll at once while something may go

* `wake_owed_reset`: a queued reset waits that was not passed over, so `Tcp::wake` is `0`.
* `wake_deferred_clock_moved_reset`: a queued reset waits while deferred at an earlier clock, so
  `Tcp::wake` is `0`.
* `wake_ready_row`: a row is not deferred and owes a planned segment (or a reset with room in the
  owed ring when deferred work exists), so `Tcp::wake` is `0`.
* `wake_deferred_row_clock_moved`: a deferred row waits at an earlier clock, so `Tcp::wake` is `0`.
* `wake_timer_due`: a non-deferred row has a timer due at or before the host's clock, so
  `Tcp::wake` is at most the host's clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopTimersWake (Hot HotIn planOf walkEnd earliest_loop_spec)
open TcpLayerTopTimersWakeStep (isDefRow HotD earliest_deferred_spec)
open TcpLayerTopTimersPlan (planOf_total)
open TcpLayerTopTimersChosen (earliest_spec)

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type}

/-- A queued reset waits that was not passed over: TCP's wake is 0. -/
theorem wake_owed_reset (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow}
    (waits : TcpEffect.chosenOwed s < s.owed_len) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64 := by
  rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, ite_eq_left waits]

/-- A queued reset waits while deferred at an earlier clock: TCP's wake is 0. -/
theorem wake_deferred_clock_moved_reset (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow}
    (owed : s.owed_len > 0#usize)
    (moved : s.clock ≠ s.deferred_at) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64 := by
  by_cases waits : TcpEffect.chosenOwed s < s.owed_len
  · exact wake_owed_reset mem waits
  · have some_ : s.owed_len ≠ 0#usize := fun none_ => lt_irrefl _ (none_ ▸ owed)
    have mask : s.deferred_mask ≠ 0#u8 := fun none_ =>
      some_ (TcpEffect.owed_none_of_free none_ (Nat.not_lt.mp waits))
    rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, ite_eq_right waits,
      ite_eq_left (bne_iff_ne.mpr mask), TcpEffect.Tcp.earliest_deferred_eq]
    simp [bne_iff_ne.mpr moved, bne_iff_ne.mpr some_]

/-- A non-deferred row owes a planned segment (or a reset with room in the owed ring when deferred
work exists): TCP's wake is 0. -/
theorem wake_ready_row {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h)
    {count i : Usize} {row : conn.Conn Bf Rn}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (inside : i.val < count.val)
    (present : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (owes : row.owes = true)
    (free : s.deferred_mask = 0#u8 ∨ (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8)
    (ready :
      (∃ p, output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p ∧ p ≠ .Nothing) ∨
      (row.reset ≠ .None ∧
        (s.deferred_mask = 0#u8 ∨
          ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl ∧
            s.owed_len < Slice.len sl))) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64 := by
  by_cases waits : TcpEffect.chosenOwed s < s.owed_len
  · exact wake_owed_reset mem waits
  · obtain ⟨-, _, inv, -⟩ := rel
    obtain ⟨_, -, rows, -⟩ := inv.toRel.witness
    have planAll : ∀ (j : Usize) (r : conn.Conn Bf Rn), j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) →
        ∃ p, planOf mem r = ok p :=
      fun j r hj hr => planOf_total mem laws (config.after l) key rows ⟨count, counted, hj, hr⟩
    by_cases maskZero : s.deferred_mask = 0#u8
    · have noOwed : s.owed_len = 0#usize :=
        TcpEffect.owed_none_of_free maskZero (Nat.not_lt.mp waits)
      rw [TcpEffect.Tcp.layer_wake_eq, earliest_spec mem s count noOwed maskZero counted]
      rcases earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
          (fun j r _ hj hr _ => planAll j r hj hr) with
        ⟨_, zero⟩ | ⟨cold, _⟩
      · exact zero
      · exfalso
        obtain ⟨p, hp⟩ := planAll i row inside present
        apply cold
        refine ⟨i, row, p, Nat.zero_le _, inside, present, hp, owes, ?_⟩
        rcases ready with ⟨p', hp', ne⟩ | ⟨rst, _⟩
        · right; rw [Library.ok_inj (hp.symm.trans hp')]; exact ne
        · left; exact rst
    · have hmask : (s.deferred_mask != 0#u8) = true := bne_iff_ne.mpr maskZero
      rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, ite_eq_right waits, ite_eq_left hmask]
      obtain ⟨w, run, facts⟩ := earliest_deferred_spec mem laws.rows s count counted planAll
        _ ((TcpLayerTopInv.owedLaw laws).as_ref s.owed)
      rw [run]
      rcases facts with rfl | ⟨_, noHot, _⟩
      · rfl
      · exfalso
        have rowFree : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8 :=
          free.resolve_left maskZero
        have notDef : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := by
          intro hdef
          have hv : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
            rw [← UScalar.val_and, rowFree]; rfl
          exact hdef.2 hv
        obtain ⟨p, hp⟩ := planAll i row inside present
        apply noHot
        refine ⟨i, row, Nat.zero_le _, inside, present, .inl ⟨notDef, p, hp, owes, ?_⟩⟩
        rcases ready with ⟨p', hp', ne⟩ | ⟨rst, room⟩
        · right; rw [Library.ok_inj (hp.symm.trans hp')]; exact ne
        · left
          refine ⟨rst, ?_⟩
          obtain ⟨sl, hsl, hlt⟩ := room.resolve_left maskZero
          have hsame := Library.ok_inj (hsl.symm.trans ((TcpLayerTopInv.owedLaw laws).as_ref s.owed))
          subst hsame
          exact decide_eq_true hlt

/-- A deferred row waits while the host's clock has moved past `deferred_at`: TCP's wake is 0. -/
theorem wake_deferred_row_clock_moved {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h)
    {count i : Usize} {row : conn.Conn Bf Rn}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (inside : i.val < count.val)
    (present : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (hasDef : (s.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8)
    (rowDef : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) ≠ 0#u8)
    (moved : s.clock ≠ s.deferred_at) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64 := by
  by_cases waits : TcpEffect.chosenOwed s < s.owed_len
  · exact wake_owed_reset mem waits
  · obtain ⟨-, _, inv, -⟩ := rel
    obtain ⟨_, -, rows, -⟩ := inv.toRel.witness
    have planAll : ∀ (j : Usize) (r : conn.Conn Bf Rn), j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) →
        ∃ p, planOf mem r = ok p :=
      fun j r hj hr => planOf_total mem laws (config.after l) key rows ⟨count, counted, hj, hr⟩
    have maskNe : s.deferred_mask ≠ 0#u8 := by
      intro z
      have hz : (0#u8 &&& DEFERRED_ROWS) = 0#u8 := by
        apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
      exact hasDef (by rw [z]; exact hz)
    have hmask : (s.deferred_mask != 0#u8) = true := bne_iff_ne.mpr maskNe
    rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, ite_eq_right waits, ite_eq_left hmask]
    obtain ⟨w, run, facts⟩ := earliest_deferred_spec mem laws.rows s count counted planAll
      _ ((TcpLayerTopInv.owedLaw laws).as_ref s.owed)
    rw [run]
    rcases facts with rfl | ⟨sameClock, _⟩
    · rfl
    · exfalso
      have hDefRow : isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := by
        refine ⟨bne_iff_ne.mpr hasDef, ?_⟩
        intro z
        exact rowDef (UScalar.eq_of_val_eq (by rw [UScalar.val_and, z]; rfl))
      exact moved (sameClock i row inside present hDefRow)

/-- A non-deferred row has a timer due at or before the host's clock: TCP's wake is at most the
host's clock. -/
theorem wake_timer_due {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h)
    {count i : Usize} {row : conn.Conn Bf Rn}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (inside : i.val < count.val)
    (present : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (free : s.deferred_mask = 0#u8 ∨ (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8)
    (due : row.incarnation.timers.wake ≤ s.clock) :
    ∃ w, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok w ∧
      w.val ≤ s.clock.val := by
  by_cases waits : TcpEffect.chosenOwed s < s.owed_len
  · exact ⟨0#u64, wake_owed_reset mem waits, Nat.zero_le _⟩
  · obtain ⟨-, _, inv, -⟩ := rel
    obtain ⟨_, -, rows, -⟩ := inv.toRel.witness
    have clockLtFar : s.clock.val < seq.FAR.val := inv.toRel.clock_inv.clock_lt_far
    have planAll : ∀ (j : Usize) (r : conn.Conn Bf Rn), j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) →
        ∃ p, planOf mem r = ok p :=
      fun j r hj hr => planOf_total mem laws (config.after l) key rows ⟨count, counted, hj, hr⟩
    by_cases maskZero : s.deferred_mask = 0#u8
    · have noOwed : s.owed_len = 0#usize :=
        TcpEffect.owed_none_of_free maskZero (Nat.not_lt.mp waits)
      rw [TcpEffect.Tcp.layer_wake_eq, earliest_spec mem s count noOwed maskZero counted]
      rcases earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
          (fun j r _ hj hr _ => planAll j r hj hr) with
        ⟨_, zero⟩ | ⟨_, m, hmin, hend⟩
      · exact ⟨0#u64, zero, Nat.zero_le _⟩
      · have hm : m.val ≤ row.incarnation.timers.wake.val :=
          hmin.2.1 i row (Nat.zero_le _) inside present
        have hdue : row.incarnation.timers.wake.val ≤ s.clock.val := due
        have hne : m ≠ seq.FAR := fun eq => by rw [eq] at hm; omega
        rw [hend, walkEnd, ite_eq_right (fun hc => hne hc.1)]
        exact ⟨m, rfl, by omega⟩
    · have hmask : (s.deferred_mask != 0#u8) = true := bne_iff_ne.mpr maskZero
      rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, ite_eq_right waits, ite_eq_left hmask]
      obtain ⟨w, run, facts⟩ := earliest_deferred_spec mem laws.rows s count counted planAll
        _ ((TcpLayerTopInv.owedLaw laws).as_ref s.owed)
      refine ⟨w, run, ?_⟩
      rcases facts with rfl | ⟨_, _, m, hle, hneFar, _⟩
      · exact Nat.zero_le _
      · have rowFree : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8 :=
          free.resolve_left maskZero
        have notDef : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := by
          intro hdef
          have hv : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
            rw [← UScalar.val_and, rowFree]; rfl
          exact hdef.2 hv
        have hm : m.val ≤ row.incarnation.timers.wake.val :=
          hle.2 i row (Nat.zero_le _) inside present notDef
        have hdue : row.incarnation.timers.wake.val ≤ s.clock.val := due
        have hne : m ≠ seq.FAR := fun eq => by rw [eq] at hm; omega
        rw [hneFar hne]
        omega

#print axioms wake_owed_reset
#print axioms wake_deferred_clock_moved_reset
#print axioms wake_ready_row
#print axioms wake_deferred_row_clock_moved
#print axioms wake_timer_due

end TcpLayerTop
