import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Lemmas.NoHangs.Fixed.ChooseKeeps
import TcpLayer.Lemmas.Queue.OwedKeeps
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Effect.RowKept.Lib.PlanRow
import TcpLayer.Effect.RowKept.Lib.TickIfNotDeferred

/-! # `prepare`'s walk keeps `HostKept`

`choose_len` and the walk under it (`offer`, `offer_after_tick`,
`offer_reset`, `clear_deferred`, the cold walk and the two rounds) write a
row only back where `row_mut` read it: the row ticked (`tick_if_not_deferred`),
planned (`plan_row`) or with its reset flushed, each with the send buffer
storage of the row read (`Effect/RowKept`), or the row cleared of its
deferral mark (`walkRow`); and the owed ring only through `owe_with_ts`. Each
keeps `HostKept`: `offer_reset_kept`, `offer_after_tick_kept`, `offer_kept`,
`clear_deferred_kept`, `choose_len_kept` (the walk is `choose_len_keeps`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {s₁ : Tcp M Bf Rn Rw Ow}

/-- A second `row_mut` of the slot just written reads the row written there. -/
theorem row_mut_written (laws : TcpStorageLaws mem) {t : Rw} {i : Usize} {row row1 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {o1 : Option (conn.Conn Bf Rn)}
    {back1 : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (some row, back))
    (hmut1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (back (some row1)) i =
      ok (o1, back1)) : o1 = some row1 := by
  have hread := (laws.rows.2.1 t i row back hmut row1).2 i
  obtain ⟨o2, back2, hrow2, hmut2⟩ := laws.rows.1 (back (some row1)) i
  rw [hmut1] at hmut2
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj hmut2
  rw [hread] at hrow2
  simp only [↓reduceIte, ok.injEq] at hrow2
  exact hrow2.symm

/-- The reset of a row, read back with whether it is none. -/
theorem reset_read {row : conn.Conn Bf Rn} {read : conn.Reset × Bool}
    (h : (match row.reset with
      | .None => ok (.None, true)
      | .Owed _ _ _ _ _ _ _ => ok (row.reset, false)) = ok read) : read.1 = row.reset := by
  split at h <;> obtain rfl := Library.ok_inj h
  · next none_ => exact none_.symm
  · rfl

/-- The row `plan_row` answers, planned again on `PLAN_AGAIN`, has the send
buffer storage of the row planned. -/
theorem plan_again_store {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row row1 row2 : conn.Conn B E} {key : Std.Array U8 32#usize} {micros : Std.U64} {built b1 b2 : output.Built}
    {eff : U64} {planned planned1 : U8}
    (plan : plan_row bR bM eR eM row key micros built eff = ok (planned, row1, b1))
    (again : (if planned = PLAN_AGAIN then do
        let (planned2, row3, b3) ← plan_row bR bM eR eM row1 key micros b1 eff
        ok (b3, row3, planned2)
      else ok (b1, row1, planned)) = ok (b2, row2, planned1)) :
    TcpRowKept.RowKept eM (.clock key micros eff) row2 row := by
  have h1 := TcpRowKept.«fictionet_layer_tcp.plan_row» plan
  split at again
  · obtain ⟨⟨_, row3, _⟩, p2, again⟩ := Library.bind_ok_inv again
    have h2 := TcpRowKept.«fictionet_layer_tcp.plan_row» p2
    try simp only [Aeneas.Std.uncurry_apply_pair] at again
    simp only [ok.injEq, Prod.mk.injEq] at again
    obtain ⟨-, rfl, -⟩ := again
    exact h2.trans h1
  · simp only [ok.injEq, Prod.mk.injEq] at again
    obtain ⟨-, rfl, -⟩ := again
    exact h1

/-- The clock a row is planned at is not before the host's. -/
theorem clock_later {now clock later eff : U64}
    (h : (if now > clock then ok (now, now) else ok (clock, clock)) = ok (later, eff)) :
    now.val ≤ later.val ∧ clock.val ≤ later.val ∧ eff = later := by
  split at h <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
  · exact ⟨le_rfl, Nat.le_of_lt ‹_›, rfl⟩
  · exact ⟨Nat.le_of_not_lt ‹_›, le_rfl, rfl⟩

theorem offer_reset_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {now : U64} {o : Option Usize}
    (h : Tcp.offer_reset mem s at' now = ok (o, s')) (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact hq
  · obtain ⟨⟨_, s0⟩, hsc, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hq := step_clock_kept hsc hq
    obtain ⟨⟨o0, back⟩, hmut, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o0 with
    | none =>
      dsimp only at h
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
      exact hq.of_frame (.none laws hmut)
    | some row =>
      dsimp only at h
      split at h
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact hq.of_frame (.some laws hmut (.same rfl rfl rfl))
      · next owedReset =>
        obtain ⟨⟨_, _⟩, read, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
        have q1 := owe_with_ts_kept laws h1
          (fun was => by simpa only [owedReset, TcpRowKept.PlainReset] using ((hq.plain was).slot laws hmut).reset)
          (hq.of_frame (.some laws hmut
            ⟨rfl, .same rfl rfl rfl (by state_by read), fun plain => { plain with reset := .none_ }, rfl,
              .same rfl (by state_by read) (by state_by read)
                (opening := .imp (by state_by read) (by state_by read))
                (lasts := fun _ => .same (opening := .imp (by state_by read) (by state_by read)))⟩))
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact q1.of_frame (.refl _)

theorem offer_after_tick_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at' : Usize} {now eff : U64} {o : Option Usize}
    (h : Tcp.offer_after_tick mem s at' now eff = ok (o, s')) (later : s.clock.val ≤ eff.val)
    (from_ : scope.start ≤ eff.val) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
  obtain ⟨⟨o0, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    dsimp only at h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact hq.of_frame (.none laws hmut)
  | some row =>
    dsimp only at h
    obtain ⟨⟨⟨reported, advised⟩, row1⟩, htick, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨t, b⟩, ht, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have htb : t = back (some row1) := by
      split at ht <;> exact (Prod.mk.inj (Library.ok_inj ht)).1.symm
    subst htb
    have hs1 := TcpRowKept.«fictionet_layer_tcp.tick_if_not_deferred» (seat := callSeat scope s₁ { s with clock := eff }) htick
    have hq : HostKept mem scope s₁ { s with rows := back (some row1), clock := eff } :=
      hq.of_frame (.some laws hmut hs1)
    obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨o1, back1⟩, hmut1, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain rfl := row_mut_written laws hmut hmut1
    dsimp only at h
    split at h
    · obtain ⟨⟨_, _⟩, read, h⟩ := Library.bind_ok_inv h
      obtain rfl := reset_read read
      simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨⟨_, _⟩, clock, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, past, rfl⟩ := clock_later clock
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨planned, row3, b3⟩, plan, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨b4, row4, planned1⟩, again, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have hs4 := ((plan_again_store plan again).from_written (c := row1) rfl rfl rfl).mono
          (callSeat_clock (s' := { s with clock := _ }) hq.choice (from_.trans past) le_rfl)
        split at h
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
          exact hq.of_frame (.some laws hmut1 hs4)
        · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
          exact hq.of_frame (.some laws hmut1 hs4)
      · exact offer_reset_kept laws h
          (hq.of_frame (.some laws hmut1 (.same rfl rfl rfl)))
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
      exact hq.of_frame (.some laws hmut1 (.same rfl rfl rfl))

theorem offer_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {now : U64} {o : Option Usize}
    (h : Tcp.offer mem s at' now = ok (o, s')) (from_ : scope.start ≤ now.val) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨⟨o0, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    dsimp only at h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact hq.of_frame (.none laws hmut)
  | some row =>
    dsimp only at h
    have back_same : HostKept mem scope s₁ { s with rows := back (some row) } :=
      hq.of_frame (.some laws hmut (.same rfl rfl rfl))
    have plan_branch : ∀ {o s'},
        (if row.owes then do
          let (r, b1) ← match row.reset with
            | conn.Reset.None => ok (conn.Reset.None, true)
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
          if b1 then
            let (i, eff1) ← if now > s.clock then ok (now, now) else ok (s.clock, s.clock)
            let (planned, row1, b2) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { row with reset := r } s.key s.micros s.built eff1
            let (b3, row2, planned1) ←
              if planned = PLAN_AGAIN then do
                let (planned2, row3, b4) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row1 s.key s.micros b2 eff1
                ok (b4, row3, planned2)
              else ok (b2, row1, planned)
            if planned1 != 1#u8 then
              let t := back (some row2)
              ok (none, { s with rows := t, built := b3, clock := i })
            else
              let i1 ← output.Built.length b3
              let t := back (some row2)
              ok (some i1, { s with rows := t, prepared := (Prepared.Row at'), built := b3, clock := i })
          else
            let t := back (some { row with reset := r })
            Tcp.offer_reset mem { s with rows := t } at' now
        else let t := back (some row); ok (none, { s with rows := t })) = ok (o, s') →
        HostKept mem scope s₁ s' := by
      intro o s' h
      split at h
      · obtain ⟨⟨_, _⟩, read, h⟩ := Library.bind_ok_inv h
        obtain rfl := reset_read read
        simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨⟨_, _⟩, clock, h⟩ := Library.bind_ok_inv h
          obtain ⟨past, _, rfl⟩ := clock_later clock
          simp only [uncurry_apply_pair] at h
          obtain ⟨⟨planned, row1, b2⟩, plan, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨⟨b3, row2, planned1⟩, again, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          have hs2 := ((plan_again_store plan again).from_written (c := row) rfl rfl rfl).mono
            (callSeat_clock (s' := { s with clock := _ }) hq.choice (from_.trans past) le_rfl)
          split at h
          · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
            exact hq.of_frame (.some laws hmut hs2)
          · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
            exact hq.of_frame (.some laws hmut hs2)
        · exact offer_reset_kept laws h
            (hq.of_frame (.some laws hmut (.same rfl rfl rfl)))
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact back_same
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨eff, clock, h⟩ := Library.bind_ok_inv h
      have ⟨later, past⟩ : s.clock.val ≤ eff.val ∧ now.val ≤ eff.val := by
        split at clock <;> obtain rfl := Library.ok_inj clock
        · exact ⟨le_rfl, Nat.le_of_lt ‹_›⟩
        · exact ⟨Nat.le_of_not_lt ‹_›, le_rfl⟩
      split at h
      · exact offer_after_tick_kept laws h later (from_.trans past) back_same
      · exact plan_branch h
    · exact plan_branch h

theorem clear_deferred_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (h : Tcp.clear_deferred mem s = ok s') (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  obtain ⟨t', hc, hcount, hslot⟩ :=
    TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s (fun _ => hcnt)
  rw [hc, ok.injEq] at h
  subst h
  suffices table : TableKept mem (callSeat scope s₁ s) s.rows t' from .cleared (hq.table.trans table) { hq.choice with }
    ((owedPlaces_congr rfl).trans hq.owed)
    (fun quiet => (hq.stays quiet).trans (.of_same rfl rfl rfl)) rfl
    fun was => (hq.plain was).kept table rfl rfl rfl
  obtain ⟨n, counted⟩ := hcnt
  have walked (u : Usize) : ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows u = ok o ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' u =
        ok (o.map (TcpLayerTopTimersDeferred.walkRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8))) := by
    obtain ⟨o, _, before, -⟩ := laws.rows.1 s.rows u
    refine ⟨o, before, ?_⟩
    by_cases inside : u.val < n.val
    · cases o with
      | some row =>
        obtain ⟨_, -, -, after⟩ := (hslot u _).mpr ⟨row, ⟨n, counted, inside, before⟩, rfl⟩
        exact after
      | none =>
        obtain ⟨o', _, after, -⟩ := laws.rows.1 t' u
        cases o' with
        | none => exact after
        | some row' =>
          obtain ⟨_, ⟨_, _, _, read⟩, -⟩ := (hslot u row').mp ⟨n, hcount.trans counted, inside, after⟩
          cases Library.ok_inj (before.symm.trans read)
    · rw [laws.rows.2.2.1 s.rows n u counted (Nat.le_of_not_lt inside)] at before
      obtain rfl := Library.ok_inj before
      exact laws.rows.2.2.1 t' n u (hcount.trans counted) (Nat.le_of_not_lt inside)
  refine ⟨hcount, placeTicks_congr hcount fun _ _ u _ => ?_, funext fun u => ?_, fun i row' read => ?_⟩
  · obtain ⟨o, before, after⟩ := walked u
    refine ⟨o, _, before, after, ?_⟩
    cases o with
    | none => rfl
    | some row =>
      simp only [Option.map_some, Option.some.injEq]
      unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
      split <;> (try split) <;> rfl
  · obtain ⟨o, before, after⟩ := walked u
    rw [TcpLayerSackInv.tablePlaces_of_read after, TcpLayerSackInv.tablePlaces_of_read before]
    cases o with
    | none => rfl
    | some row =>
      simp only [Option.map_some]
      unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
      split <;> (try split) <;> rfl
  · obtain ⟨o, before, after⟩ := walked i
    cases o with
    | none => cases Library.ok_inj (read.symm.trans after)
    | some row =>
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans after))
      refine ⟨row, before, ?_⟩
      unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
      split
      · split
        · next was =>
          exact ⟨fun _ =>
            ⟨fun none_ => bne_iff_ne.mp was (UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact none_)), rfl, rfl, id⟩,
            .same rfl, .same rfl⟩
        · exact ⟨.same rfl rfl, .same rfl, .same rfl⟩
      · exact ⟨.same rfl rfl, .same rfl, .same rfl⟩

theorem maybe_clear_deferred_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64}
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (h : Tcp.maybe_clear_deferred mem s now = ok s') (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at h
  split at h
  · exact clear_deferred_kept laws hcnt h hq
  · rw [← Library.ok_inj h]; exact hq

/-- A reset that the choice passes over is on the path of an earlier one, so it was not put off. -/
theorem HostKept.passed (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {behind : Usize} {prepared : Prepared}
    (passed : TcpEffect.PassesOver mem s behind) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ { s with owed_behind := behind, prepared } := by
  refine hq.trans ⟨.refl _, ⟨rfl, rfl, rfl, le_rfl⟩, rfl, fun _ => .of_same rfl rfl rfl, id, fun on =>
    ⟨on, fun stands => ?_⟩, fun plain =>
      plain.kept (.refl (seat := callSeat scope s s) _) rfl rfl rfl⟩
  have inside := passed.inside stands.chosen
  refine ⟨⟨stands.inside, inside⟩, fun owed ⟨nth, before, here, alone⟩ => ⟨nth, ?_, here, alone⟩⟩
  by_contra late
  obtain ⟨place, rfl⟩ : ∃ place : Usize, place.val = nth :=
    ⟨Usize.ofNatCore nth (before.trans (UScalar.hBounds _)), UScalar.ofNatCore_val_eq _⟩
  obtain ⟨_, at_, rfl⟩ := Option.map_eq_some_iff.mp ((owedNth_iff (owedLaw laws)).mp here)
  obtain ⟨found, run, means⟩ := TcpEffect.Tcp.follows_same_path_spec (stands.ring (owedLaw laws)) (before.trans_le inside) at_
  obtain rfl := Library.ok_inj (run.symm.trans (passed.follow place (Nat.le_of_not_lt late) before))
  obtain ⟨earlier, lt, other, there, same⟩ := means.mp rfl
  exact alone earlier lt _ ((owedNth_iff (owedLaw laws)).mpr (congrArg _ there)) same

/-- **`choose_len` keeps `HostKept`.** -/
theorem choose_len_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {o : Option Usize}
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (h : Tcp.choose_len mem s now = ok (o, s')) (from_ : scope.start ≤ Machines.callTime now) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  have stepped : HostKept mem scope s₁ (TcpLayerStepClock.stepped s now) :=
    hq.of_frame (by rw [TcpLayerStepClock.stepped_eq])
  refine (choose_len_keeps (fun above _ offer p => offer_kept laws offer (from_.trans ?_) p) (fun passed p => p.passed laws passed)
    (fun clear => ?_) (fun _ => hq) h).1
  · exact TcpLayerStepClock.clockAt_val now ▸ above
  split at clear
  · exact maybe_clear_deferred_kept laws (by rw [TcpLayerStepClock.stepped_eq]; exact hcnt) clear stepped
  · exact Library.ok_inj clear ▸ stepped

end TcpLayerNoHangs
