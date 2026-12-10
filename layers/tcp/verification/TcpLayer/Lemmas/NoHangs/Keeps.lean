import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Lemmas.NoHangs.Restrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Effect.Tcp.HoldsRelease
import TcpLayer.Effect.Tcp.LayerWant
import TcpLayer.Effect.Tcp.LayerWrap
import TcpLayer.Effect.Tcp.TakesRefused
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.WriteResetFrame
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # Every call keeps TCP's arena counts

`keeps_fixed`: every call `MeetsRfc` makes of the TCP layer and of its host
API, from a related state, keeps the row count and the owed places of the
host (`Fixed`): the rows are written only through `row_mut`, whose
write-back keeps the count (`RowsLawful`), and the owed arena only through
`as_mut`, whose write-back keeps its length (`SliceLawful`).

The frame: `Fixed.of_frame`, a state with the row count and the owed arena
of a state with the counts of `s₁` has them too. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false
-- While `sorry` stands (work in progress): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem rowCount_congr {s s' : Tcp M Bf Rn Rw Ow}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) :
    rowCount mem s' = rowCount mem s := by
  by_cases h : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  · obtain ⟨n, hn⟩ := h
    rw [rowCount_of_eq mem (hc.trans hn), rowCount_of_eq mem hn]
  · have h' : ¬ ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        ok n := by rw [hc]; exact h
    unfold rowCount; rw [dif_neg h, dif_neg h']

theorem owedPlaces_congr {s s' : Tcp M Bf Rn Rw Ow} (ho : s'.owed = s.owed) :
    owedPlaces mem s' = owedPlaces mem s := by
  unfold owedPlaces; rw [ho]

/-- **The frame of `Fixed`**: the row count and the owed arena kept. -/
theorem Fixed.of_frame {s₁ s s' : Tcp M Bf Rn Rw Ow} (p : Fixed mem s₁ s)
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (ho : s'.owed = s.owed) : Fixed mem s₁ s' :=
  ⟨(rowCount_congr hc).trans p.1, (owedPlaces_congr ho).trans p.2⟩

/-- `take_owed` reads the owed arena and writes neither it nor the rows. -/
theorem take_owed_frame {s s' : Tcp M Bf Rn Rw Ow} {o : Owed}
    (h : Tcp.take_owed mem s = ok (o, s')) : s'.rows = s.rows ∧ s'.owed = s.owed := by
  rw [TcpEffect.Tcp.take_owed_eq] at h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩)

/-- `write_reset` writes neither the owed arena nor the rows. -/
theorem write_reset_keeps {s s' : Tcp M Bf Rn Rw Ow} {out out' : Slice U8}
    (h : Tcp.write_reset mem s out = ok (s', out')) : s'.rows = s.rows ∧ s'.owed = s.owed := by
  obtain ⟨o, s1, h1, e⟩ := TcpEffect.write_reset_frame h
  have f1 := take_owed_frame h1
  rcases e with rfl | rfl <;> exact f1

/-- `row_mut`'s write-back of a row where it read one, or of nothing where it read
nothing, keeps the count. -/
theorem count_back (laws : TcpStorageLaws mem) {t : Rw} {i : Usize}
    {o : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (o, back))
    (o' : Option (conn.Conn Bf Rn)) (same : o.isSome = o'.isSome) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back o') =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t := by
  cases o with
  | none =>
    cases o' with
    | none => rw [laws.rows.2.2.2 t i back hmut]
    | some _ => cases same
  | some c =>
    cases o' with
    | none => cases same
    | some c' => exact (laws.rows.2.1 t i c back hmut c').1

variable {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Every call keeps the arena counts.** -/
theorem keeps_fixed (s₁ : Tcp M Bf Rn Rw Ow) :
    Keeps (tcpTakes mem) (tcpHostApi mem)
      (fun s => ∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h) (Fixed mem s₁) where
  arrive := by
    intro s s' now b a r p e
    sorry
  refused := by
    intro s s' now why _ p e
    have e' := (TcpEffect.Tcp.takes_refused_eq mem s now why).symm.trans e
    rw [ok.injEq] at e'
    subst e'; exact p
  call := by
    intro s s' now q x r p e
    sorry
  pull := by
    intro s s' now pl ⟨l, h, rel⟩ p e
    obtain ⟨cs, _, hRows, _, _⟩ := rel.toRel.witness
    obtain ⟨n, hcnt, _⟩ := hRows.count_ok
    have spec := TcpLayerTopClosePull.takes_pull_spec mem s now
    change (tcpTakes mem).pull s now = _ at spec
    rw [spec] at e
    split at e
    · obtain ⟨p', t, b', e', out⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows
        (if s.clock.val < (TcpLayerStepClock.clockAt now).val then
          { s with clock := TcpLayerStepClock.clockAt now } else s) n
        (by split <;> exact hcnt)
      rw [e'] at e
      simp only [ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n := by
        rcases out with ⟨-, -, hsk, -⟩ | ⟨_, _, _, _, tr, -, -, hsk, -, -, -, -, hct, -⟩
        · exact hsk.trans (by split <;> exact hcnt)
        · exact hct.trans (hsk.1.trans (by split <;> exact hcnt))
      refine p.of_frame (hc.trans hcnt.symm) ?_
      split <;> rfl
    · rw [ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact p
  wrap := by
    intro s s' now rq out out' _ p e
    have e' := (TcpEffect.Tcp.layer_wrap_eq mem s now rq out).symm.trans e
    rw [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, -⟩ := e'
    exact p
  want := by
    intro s s' now rq _ p e
    have e' := (TcpEffect.Tcp.layer_want_eq mem s now rq).symm.trans e
    rw [ok.injEq] at e'
    subst e'; exact p
  prepare := by
    intro s s' now o r p e
    sorry
  emit := by
    intro s s' now out out' _ p e
    have e' := (TcpEffect.Tcp.layer_emit_eq mem s now out).symm.trans e
    rw [TcpEffect.Tcp.write_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
    have p1 : Fixed mem s₁ (TcpLayerStepClock.stepped s now) :=
      p.of_frame (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])
    generalize TcpLayerStepClock.stepped s now = s1 at e' p1
    generalize TcpLayerStepClock.effNow s now = now1 at e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    split at e'
    · rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'; exact p1
    · obtain ⟨⟨s2, _⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      simp only [Aeneas.Std.uncurry_apply_pair] at e'
      rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'
      obtain ⟨fr, fo⟩ := write_reset_keeps h2
      exact p1.of_frame (by rw [fr]) fo
    · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨⟨t, _⟩, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows := by
        cases o with
        | none =>
          try simp only [Aeneas.Std.uncurry_apply_pair] at ht
          rw [ok.injEq, Prod.mk.injEq] at ht
          rw [← ht.1]; exact count_back laws hmut none rfl
        | some c =>
          try simp only [Aeneas.Std.uncurry_apply_pair] at ht
          obtain ⟨⟨b, _⟩, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          try simp only [Aeneas.Std.uncurry_apply_pair] at ht
          split at ht
          · obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
            obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
            rw [ok.injEq, Prod.mk.injEq] at ht
            rw [← ht.1]; exact count_back laws hmut _ rfl
          · rw [ok.injEq, Prod.mk.injEq] at ht
            rw [← ht.1]; exact count_back laws hmut _ rfl
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      try simp only [Aeneas.Std.uncurry_apply_pair] at e'
      split at e' <;>
        (rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'; exact p1.of_frame hc rfl)
  unsent := by
    intro s s' now f _ p e
    have e' := (TcpEffect.Tcp.layer_unsent_eq mem s now f).symm.trans e
    rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
    have p1 : Fixed mem s₁ (TcpLayerStepClock.stepped s now) :=
      p.of_frame (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])
    generalize TcpLayerStepClock.stepped s now = s1 at e' p1
    generalize TcpLayerStepClock.effNow s now = now1 at e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    split at e'
    · rw [ok.injEq] at e'; subst e'; exact p1
    · obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      simp only [Aeneas.Std.uncurry_apply_pair] at e'
      rw [ok.injEq] at e'; subst e'
      obtain ⟨fr, fo⟩ := take_owed_frame h2
      exact p1.of_frame (by rw [fr]) fo
    · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨t, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows := by
        cases o with
        | none =>
          try simp only [Aeneas.Std.uncurry_apply_pair] at ht
          rw [ok.injEq] at ht
          rw [← ht]; exact count_back laws hmut none rfl
        | some c =>
          try simp only [Aeneas.Std.uncurry_apply_pair] at ht
          obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          rw [ok.injEq] at ht
          rw [← ht]; exact count_back laws hmut _ rfl
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      try simp only [Aeneas.Std.uncurry_apply_pair] at e'
      split at e' <;> (rw [ok.injEq] at e'; subst e'; exact p1.of_frame hc rfl)
  deferred := by
    intro s s' now _ p e
    have e' := (TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans e
    rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
    have p1 : Fixed mem s₁ (TcpLayerStepClock.stepped s now) :=
      p.of_frame (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])
    generalize TcpLayerStepClock.stepped s now = s1 at e' p1
    generalize TcpLayerStepClock.effNow s now = now1 at e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    split at e'
    · rw [ok.injEq] at e'; subst e'; exact p1
    · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      rw [ok.injEq] at e'; subst e'; exact p1.of_frame rfl rfl
    · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨⟨t, _⟩, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows := by
        cases o with
        | none =>
          try simp only [Aeneas.Std.uncurry_apply_pair] at ht
          rw [ok.injEq, Prod.mk.injEq] at ht
          rw [← ht.1]; exact count_back laws hmut none rfl
        | some c =>
          try simp only [Aeneas.Std.uncurry_apply_pair] at ht
          obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          rw [ok.injEq, Prod.mk.injEq] at ht
          rw [← ht.1]; exact count_back laws hmut _ rfl
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      try simp only [Aeneas.Std.uncurry_apply_pair] at e'
      split at e' <;> (rw [ok.injEq] at e'; subst e'; exact p1.of_frame hc rfl)
  unblocked := by
    intro s s' ⟨l, h, rel⟩ p e
    obtain ⟨cs, _, hRows, _, _⟩ := rel.toRel.witness
    obtain ⟨n, hcnt, _⟩ := hRows.count_ok
    have e' := (TcpEffect.Tcp.layer_unblocked_eq mem s).symm.trans e
    split at e'
    · obtain ⟨t', hc, hcount, -⟩ :=
        TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s (fun _ => ⟨n, hcnt⟩)
      rw [hc, ok.injEq] at e'
      subst e'
      exact p.of_frame hcount rfl
    · rw [ok.injEq] at e'; subst e'; exact p
  release := by
    intro s s' now k p e
    have e' := (TcpEffect.Tcp.holds_release_eq mem s now k).symm.trans e
    rw [ok.injEq] at e'
    subst e'; exact p

end TcpLayerNoHangs
