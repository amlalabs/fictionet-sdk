import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Lemmas.Queue.OwedKeeps
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Effect.SendStore.Lib.PlanRow
import TcpLayer.Effect.SendStore.Lib.TickIfNotDeferred

/-! # `prepare`'s walk keeps `Fixed`

`choose_len` and the walk under it (`offer`, `offer_after_tick`,
`offer_reset`, `clear_deferred`, the cold walk and the two rounds) write a
row only back where `row_mut` read it: the row ticked (`tick_if_not_deferred`),
planned (`plan_row`) or with its reset flushed, each with the send buffer
storage of the row read (`Effect/SendStore`), or the row cleared of its
deferral mark (`walkRow`); and the owed ring only through `owe_with_ts`. Each
keeps `Fixed`: `offer_reset_fixed`, `offer_after_tick_fixed`, `offer_fixed`,
`clear_deferred_fixed`, `choose_rows_cold_fixed`, `choose_len_loop0_fixed`,
`choose_len_loop1_fixed`, `choose_len_fixed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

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

/-- The row `plan_row` answers, planned again on `PLAN_AGAIN`, has the send
buffer storage of the row planned. -/
theorem plan_again_store {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row row1 row2 : conn.Conn B E} {key : Std.Array U8 32#usize} {built b1 b2 : output.Built}
    {eff : U64} {planned planned1 : U8}
    (plan : plan_row bR bM eR eM row key built eff = ok (planned, row1, b1))
    (again : (if planned = PLAN_AGAIN then do
        let (planned2, row3, b3) ← plan_row bR bM eR eM row1 key b1 eff
        ok (b3, row3, planned2)
      else ok (b1, row1, planned)) = ok (b2, row2, planned1)) :
    row2.send_buffer.storage = row.send_buffer.storage := by
  have h1 := TcpSendStore.«fictionet_layer_tcp.plan_row» plan
  split at again
  · obtain ⟨⟨_, row3, _⟩, p2, again⟩ := Library.bind_ok_inv again
    have h2 := TcpSendStore.«fictionet_layer_tcp.plan_row» p2
    try simp only [Aeneas.Std.uncurry_apply_pair] at again
    simp only [ok.injEq, Prod.mk.injEq] at again
    obtain ⟨-, rfl, -⟩ := again
    exact h2.trans h1
  · simp only [ok.injEq, Prod.mk.injEq] at again
    obtain ⟨-, rfl, -⟩ := again
    exact h1

theorem offer_reset_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {now : U64} {o : Option Usize}
    (h : Tcp.offer_reset mem s at' now = ok (o, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact hq
  · obtain ⟨⟨_, s0⟩, hsc, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hq := step_clock_fixed hsc hq
    obtain ⟨⟨o0, back⟩, hmut, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o0 with
    | none =>
      dsimp only at h
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
      exact hq.of_frame (count_none laws hmut) rfl (ticks_none laws hmut)
    | some row =>
      dsimp only at h
      split at h
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact hq.of_frame (count_some laws hmut _) rfl (ticks_some laws hmut rfl)
      · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
        have q1 := owe_with_ts_fixed laws h1
          (hq.of_frame (count_some laws hmut _) rfl (ticks_some laws hmut rfl))
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact q1.of_frame rfl rfl rfl

theorem offer_after_tick_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at' : Usize} {now eff : U64} {o : Option Usize}
    (h : Tcp.offer_after_tick mem s at' now eff = ok (o, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
  obtain ⟨⟨o0, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    dsimp only at h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact hq.of_frame (count_none laws hmut) rfl (ticks_none laws hmut)
  | some row =>
    dsimp only at h
    obtain ⟨⟨⟨reported, advised⟩, row1⟩, htick, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨t, b⟩, ht, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have htb : t = back (some row1) := by
      split at ht <;> exact (Prod.mk.inj (Library.ok_inj ht)).1.symm
    subst htb
    have hs1 := TcpSendStore.«fictionet_layer_tcp.tick_if_not_deferred» htick
    have hq : Fixed mem s₁ { s with rows := back (some row1) } :=
      hq.of_frame (count_some laws hmut _) rfl (ticks_some laws hmut hs1)
    obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨o1, back1⟩, hmut1, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain rfl := row_mut_written laws hmut hmut1
    dsimp only at h
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨planned, row3, b3⟩, plan, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨b4, row4, planned1⟩, again, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have hs4 := plan_again_store plan again
        split at h
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
          exact hq.of_frame (count_some laws hmut1 _) rfl (ticks_some laws hmut1 hs4)
        · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
          exact hq.of_frame (count_some laws hmut1 _) rfl (ticks_some laws hmut1 hs4)
      · exact offer_reset_fixed laws h
          (hq.of_frame (count_some laws hmut1 _) rfl (ticks_some laws hmut1 rfl))
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
      exact hq.of_frame (count_some laws hmut1 _) rfl (ticks_some laws hmut1 rfl)

theorem offer_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {now : U64} {o : Option Usize}
    (h : Tcp.offer mem s at' now = ok (o, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨⟨o0, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    dsimp only at h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact hq.of_frame (count_none laws hmut) rfl (ticks_none laws hmut)
  | some row =>
    dsimp only at h
    have back_same : Fixed mem s₁ { s with rows := back (some row) } :=
      hq.of_frame (count_some laws hmut _) rfl (ticks_some laws hmut rfl)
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
              { row with reset := r } s.key s.built eff1
            let (b3, row2, planned1) ←
              if planned = PLAN_AGAIN then do
                let (planned2, row3, b4) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row1 s.key b2 eff1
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
        Fixed mem s₁ s' := by
      intro o s' h
      split at h
      · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨⟨planned, row1, b2⟩, plan, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨⟨b3, row2, planned1⟩, again, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          have hs2 := plan_again_store plan again
          split at h
          · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
            exact hq.of_frame (count_some laws hmut _) rfl (ticks_some laws hmut hs2)
          · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
            exact hq.of_frame (count_some laws hmut _) rfl (ticks_some laws hmut hs2)
        · exact offer_reset_fixed laws h
            (hq.of_frame (count_some laws hmut _) rfl (ticks_some laws hmut rfl))
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact back_same
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨eff, _, h⟩ := Library.bind_ok_inv h
      split at h
      · exact offer_after_tick_fixed laws h back_same
      · exact plan_branch h
    · exact plan_branch h

theorem clear_deferred_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (h : Tcp.clear_deferred mem s = ok s') (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  obtain ⟨t', hc, hcount, hslot⟩ :=
    TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s (fun _ => hcnt)
  rw [hc, ok.injEq] at h
  subst h
  obtain ⟨n, hn⟩ := hcnt
  refine hq.of_frame hcount rfl ?_
  refine sumRows_congr mem s.rows t' (capTicks mem) n hn (hcount.trans hn) ?_
  intro u hu
  obtain ⟨o, _, hrow, -⟩ := laws.rows.1 s.rows u
  obtain ⟨o', _, hrow', -⟩ := laws.rows.1 t' u
  refine ⟨o, o', hrow, hrow', ?_⟩
  cases o' with
  | some r' =>
    obtain ⟨r, ⟨n2, hn2, _, hr⟩, hwalk⟩ :=
      (hslot u r').mp ⟨n, hcount.trans hn, hu, hrow'⟩
    rw [hrow, ok.injEq] at hr
    subst hr hwalk
    simp only [Option.map_some, Option.some.injEq]
    unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
    split <;> (try split) <;> rfl
  | none =>
    cases o with
    | none => rfl
    | some r =>
      obtain ⟨_, hn', _, hr'⟩ := (hslot u _).mpr ⟨r, ⟨n, hn, hu, hrow⟩, rfl⟩
      rw [hrow', ok.injEq] at hr'
      cases hr'

theorem maybe_clear_deferred_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64}
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (h : Tcp.maybe_clear_deferred mem s now = ok s') (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at h
  split at h
  · exact clear_deferred_fixed laws hcnt h hq
  · rw [← Library.ok_inj h]; exact hq

theorem choose_rows_cold_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {o : Option (Usize × Usize)}
    (h : Tcp.choose_rows_cold mem s now = ok (o, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  simp only [TcpEffect.Tcp.choose_rows_cold_eq] at h
  obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨a, _, h⟩ := Library.bind_ok_inv h
  exact (TcpLayerColdWalk.keeps mem (Fixed mem s₁) now count
    (fun _ _ _ _ hq h => offer_fixed laws h hq)
    (fun _ hq => hq.of_frame rfl rfl rfl) _ s s' a 0#usize o (le_refl _) hq h).1

theorem choose_len_loop0_fixed (laws : TcpStorageLaws mem) (now : U64) (count start : Usize)
    (k : Nat) (hstart : start.val < count.val) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' : Usize) o s',
      at'.val < count.val → TcpEffect.Tcp.chooseLenRem count start at' ≤ k →
      Fixed mem s₁ s → TcpEffect.Tcp.chooseLenWalk₀ mem now s count start at' = ok (o, s') →
      Fixed mem s₁ s' := by
  induction k with
  | zero =>
    intro s at' o s' hat hk _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hstart hat
    omega
  | succ k ih =>
    intro s at' o s' hat hk hq h
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hstart hat] at h
    obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have q1 := offer_fixed laws h1 hq
    split at h
    · obtain ⟨at1, ha1, h⟩ := Library.bind_ok_inv h
      obtain ⟨at2, ha2, h⟩ := Library.bind_ok_inv h
      have ha1v : at1.val = at'.val + 1 := by
        have := TcpLayerArrive.add_ok _ _ _ ha1; simpa using this
      obtain ⟨hat2, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hstart hat ha1v ha2
      split at h
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact q1.of_frame rfl rfl rfl
      · rename_i hne
        exact ih s1 at2 o s' hat2 (by have := hrem hne; omega) q1 h
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
      exact q1

theorem choose_len_loop1_fixed (laws : TcpStorageLaws mem) (now : U64) (count start : Usize)
    (k : Nat) (hstart : start.val < count.val) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' : Usize) o s',
      at'.val < count.val → TcpEffect.Tcp.chooseLenRem count start at' ≤ k →
      Fixed mem s₁ s → TcpEffect.Tcp.chooseLenWalk₁ mem now s count start at' = ok (o, s') →
      Fixed mem s₁ s' := by
  induction k with
  | zero =>
    intro s at' o s' hat hk _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hstart hat
    omega
  | succ k ih =>
    intro s at' o s' hat hk hq h
    rw [TcpEffect.Tcp.choose_len_loop1_eq _ _ _ _ _ _ hstart hat] at h
    obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have q1 := offer_fixed laws h1 hq
    split at h
    · obtain ⟨at1, ha1, h⟩ := Library.bind_ok_inv h
      obtain ⟨at2, ha2, h⟩ := Library.bind_ok_inv h
      have ha1v : at1.val = at'.val + 1 := by
        have := TcpLayerArrive.add_ok _ _ _ ha1; simpa using this
      obtain ⟨hat2, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hstart hat ha1v ha2
      split at h
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact q1.of_frame rfl rfl rfl
      · rename_i hne
        exact ih s1 at2 o s' hat2 (by have := hrem hne; omega) q1 h
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
      exact q1

/-- **`choose_len` keeps `Fixed`.** -/
theorem choose_len_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {o : Option Usize}
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (h : Tcp.choose_len mem s now = ok (o, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  simp only [TcpEffect.Tcp.choose_len_eq] at h
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
  split at h
  · obtain ⟨⟨eff, s0⟩, hsc, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have q0 := step_clock_fixed hsc hq
    have hcnt0 : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows =
        ok n := by
      rw [TcpLayerStepClock.step_clock_ite] at hsc
      split at hsc <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsc; exact hcnt)
    obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
    have q1 : Fixed mem s₁ s1 := by
      split at h1
      · exact maybe_clear_deferred_fixed laws hcnt0 h1 q0
      · rw [← Library.ok_inj h1]; exact q0
    split at h
    · simp only [lift, bind_ok] at h
      split at h
      · obtain ⟨⟨o2, s2⟩, h2, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have q2 := choose_rows_cold_fixed laws h2 q1
        cases o2 with
        | none =>
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          split at h
          · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact q2.of_frame rfl rfl rfl
          · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact q2.of_frame rfl rfl rfl
        | some p => obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact q2.of_frame rfl rfl rfl
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact q1.of_frame rfl rfl rfl
    · obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
      split at h
      · rename_i hpos
        obtain ⟨start, hstart, h⟩ := Library.bind_ok_inv h
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hstart
        exact choose_len_loop0_fixed laws _ count start count.val hslt s1 start o s' hslt
          (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) q1 h
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact q1.of_frame rfl rfl rfl
  · obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i hpos
      obtain ⟨start, hstart, h⟩ := Library.bind_ok_inv h
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hstart
      exact choose_len_loop1_fixed laws _ count start count.val hslt s start o s' hslt
        (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hq h
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact hq.of_frame rfl rfl rfl

end TcpLayerNoHangs
