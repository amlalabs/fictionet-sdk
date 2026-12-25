import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Lemmas.NoHangs.Fixed.Frame
import TcpLayer.Lemmas.NoHangs.Fixed.Arrive
import TcpLayer.Lemmas.NoHangs.Fixed.Host
import TcpLayer.Lemmas.NoHangs.Fixed.Prepare
import TcpLayer.Lemmas.NoHangs.Fixed.Pull
import TcpLayer.Lemmas.NoHangs.Fixed.Choose
import TcpLayer.Effect.SendStore.Output.Sent
import TcpLayer.Effect.SendStore.Output.RefusedAfterSent
import TcpLayer.Effect.SendStore.Output.ArmDeferredFirst
import LayerRfc.Restrict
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
import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.SendStore.Icmp.LimitSegment
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.SendStore.Icmp.LimitSegment
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.WriteResetFrame
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # Every call keeps TCP's arena counts

`keeps_fixed`: every call `MeetsRfc` makes of the TCP layer and of its host
API, from a related state, keeps the row count, the owed places and the rows'
send buffer capacities of the host (`Fixed`): the rows are written only
through `row_mut`, whose write-back keeps the count (`RowsLawful`), each row
written with the send buffer storage of the row read (`Effect/SendStore`), or
with its send room written, which keeps the buffer's length
(`send_room_write_spec`); and the owed arena only through `as_mut`, whose
write-back keeps its length (`SliceLawful`).

The frame: `Fixed.of_frame`, a state with the row count, the owed arena and
the rows' capacities of a state with those of `s₁` has them too. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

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

variable {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `unsent_chosen` keeps the arena counts. -/
theorem unsent_chosen_fixed (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (p : Fixed mem s₁ s) (e' : Tcp.unsent_chosen mem s now = ok s') : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
  have p1 : Fixed mem s₁ (TcpLayerStepClock.stepped s now) :=
    p.of_frame (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])
      (by rw [TcpLayerStepClock.stepped_eq])
  generalize TcpLayerStepClock.stepped s now = s1 at e' p1
  generalize TcpLayerStepClock.effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e'
  · rw [ok.injEq] at e'; subst e'; exact p1
  · obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    rw [ok.injEq] at e'; subst e'
    obtain ⟨fr, fo⟩ := take_owed_frame h2
    exact p1.of_frame (by rw [fr]) fo (by rw [fr])
  · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨t, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows ∧
        placeTicks mem t =
          placeTicks mem s1.rows := by
      cases o with
      | none =>
        try dsimp only at ht
        rw [ok.injEq] at ht
        rw [← ht]; exact ⟨count_back laws hmut none rfl, ticks_none laws hmut⟩
      | some c =>
        try dsimp only at ht
        obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        obtain ⟨_, hsent, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        obtain ⟨_, href, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        rw [ok.injEq] at ht
        rw [← ht]
        exact ⟨count_back laws hmut _ rfl, ticks_some laws hmut (by store_facts; store_close)⟩
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e' <;> (rw [ok.injEq] at e'; subst e'; exact p1.of_frame hc.1 rfl hc.2)

/-- `too_large_chosen` keeps the arena counts: it lowers the chosen row's
segment size in place (`limit_segment` keeps the send buffer storage), then
steps the clock or runs `unsent_chosen`. -/
theorem too_large_chosen_fixed (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {limit : icmp.Limit}
    (p : Fixed mem s₁ s) (run : Tcp.too_large_chosen mem s now limit = ok s') : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.too_large_chosen_eq] at run
  cases prepared : s.prepared with
  | Nothing | Reset =>
    rw [prepared] at run
    exact unsent_chosen_fixed laws p run
  | Row row =>
    rw [prepared] at run
    obtain ⟨⟨entry, restore⟩, hmut, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    cases entry with
    | none =>
      try dsimp only at run
      refine unsent_chosen_fixed laws ?_ run
      exact p.of_frame (count_back laws hmut none rfl) rfl (ticks_none laws hmut)
    | some conn =>
      obtain ⟨limited, hlim, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      have written : ∀ q : Tcp M Bf Rn Rw Ow, q.rows = restore (some limited) → q.owed = s.owed →
          Fixed mem s₁ q := fun q rows owed =>
        p.of_frame (by rw [rows]; exact count_back laws hmut _ rfl) owed
          (by rw [rows]; exact ticks_some laws hmut (TcpSendStore.limit_segment_storage hlim))
      split at run
      · obtain ⟨⟨_, s2⟩, clock, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        rw [ok.injEq] at run; subst run
        exact step_clock_fixed clock (written _ rfl rfl)
      · try dsimp only at run
        refine unsent_chosen_fixed laws ?_ run
        exact written _ rfl rfl

/-- `deferred` keeps the arena counts, on every host. -/
theorem deferred_fixed (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64} (p : Fixed mem s₁ s)
    (e : (tcpTakes mem).LayerInst.deferred s now = ok s') : Fixed mem s₁ s' := by
  have e' := (TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans e
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
  have p1 : Fixed mem s₁ (TcpLayerStepClock.stepped s now) :=
    p.of_frame (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])
      (by rw [TcpLayerStepClock.stepped_eq])
  generalize TcpLayerStepClock.stepped s now = s1 at e' p1
  generalize TcpLayerStepClock.effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e'
  · rw [ok.injEq] at e'; subst e'; exact p1
  · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e'
    · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      rw [ok.injEq] at e'; subst e'; exact p1.of_frame rfl rfl rfl
    · -- At the clock's ceiling the head reply is dropped.
      obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      simp only [Aeneas.Std.uncurry_apply_pair] at e'
      rw [ok.injEq] at e'; subst e'
      obtain ⟨fr, fo⟩ := take_owed_frame h2
      exact p1.of_frame (by rw [fr]) fo (by rw [fr])
  · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨⟨t, _⟩, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows ∧
        placeTicks mem t =
          placeTicks mem s1.rows := by
      cases o with
      | none =>
        try dsimp only at ht
        rw [ok.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]; exact ⟨count_back laws hmut none rfl, ticks_none laws hmut⟩
      | some c =>
        try dsimp only at ht
        obtain ⟨_, harm, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        obtain ⟨_, wait, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        obtain rfl := (TcpEffect.start_wait_effect _ _ _ _ _ _).mp wait
        obtain ⟨_, put, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        rw [TcpEffect.put_off_eq] at put
        obtain rfl := TcpLayerScoreboard.ok_inj put
        rw [ok.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]
        exact ⟨count_back laws hmut _ rfl, ticks_some laws hmut (by store_facts; assumption)⟩
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e' <;> (rw [ok.injEq] at e'; subst e'; exact p1.of_frame hc.1 rfl hc.2)

/-- **Every call keeps the arena counts.** -/
theorem keeps_fixed (s₁ : Tcp M Bf Rn Rw Ow) :
    Keeps (tcpTakes mem) (tcpHostApi mem)
      (fun s => ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (Fixed mem s₁) where
  arrive := by
    intro s s' now b a ⟨_, _, rel⟩ p e
    exact arrive_fixed laws e p
  refused := by
    intro s s' now why _ p e
    have e' := (TcpEffect.Tcp.takes_refused_eq mem s now why).symm.trans e
    rw [ok.injEq] at e'
    subst e'; exact p
  call := by
    intro s s' now q x ⟨l, h, rel⟩ p e
    obtain ⟨cs, _, hRows, _, _⟩ := rel.toRel.witness
    refine in_place_call_fixed laws e p fun i row hrow => ?_
    obtain ⟨n, hcnt, _⟩ := hRows.count_ok
    by_cases hi : i.val < n.val
    · exact (hRows.slot_wf i row ⟨n, hcnt, hi, hrow⟩).send_ring
    · rw [laws.rows.2.2.1 s.rows n i hcnt (by omega), ok.injEq] at hrow
      cases hrow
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
      refine p.of_frame (hc.trans hcnt.symm) ?_ ?_
      · split <;> rfl
      · have ht := loopOut_ticks laws out
        refine ht.trans ?_
        split <;> rfl
    · rw [ok.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact p
  header := by
    intro _ _ rq
    cases rq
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
    intro s s' now o ⟨l, h, rel⟩ p e
    obtain ⟨cs, _, hRows, _, _⟩ := rel.toRel.witness
    obtain ⟨n, hcnt, _⟩ := hRows.count_ok
    exact prepare_fixed laws hcnt e p
  emit := by
    intro s s' now out out' _ p e
    have e' := (TcpEffect.Tcp.layer_emit_eq mem s now out).symm.trans e
    rw [TcpEffect.Tcp.write_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
    have p1 : Fixed mem s₁ (TcpLayerStepClock.stepped s now) :=
      p.of_frame (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])
        (by rw [TcpLayerStepClock.stepped_eq])
    generalize TcpLayerStepClock.stepped s now = s1 at e' p1
    generalize TcpLayerStepClock.effNow s now = now1 at e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    split at e'
    · rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'; exact p1
    · obtain ⟨⟨s2, _⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      simp only [Aeneas.Std.uncurry_apply_pair] at e'
      rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'
      obtain ⟨fr, fo⟩ := write_reset_keeps h2
      exact p1.of_frame (by rw [fr]) fo (by rw [fr])
    · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨⟨t, _⟩, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows ∧
          placeTicks mem t =
            placeTicks mem s1.rows := by
        cases o with
        | none =>
          try dsimp only at ht
          rw [ok.injEq, Prod.mk.injEq] at ht
          rw [← ht.1]; exact ⟨count_back laws hmut none rfl, ticks_none laws hmut⟩
        | some c =>
          try dsimp only at ht
          obtain ⟨⟨b, _⟩, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          simp only [Aeneas.Std.uncurry_apply_pair] at ht
          split at ht
          · obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
            obtain ⟨_, hsent, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
            rw [ok.injEq, Prod.mk.injEq] at ht
            rw [← ht.1]
            exact ⟨count_back laws hmut _ rfl,
              ticks_some laws hmut (by store_facts; store_close)⟩
          · rw [ok.injEq, Prod.mk.injEq] at ht
            rw [← ht.1]; exact ⟨count_back laws hmut _ rfl, ticks_some laws hmut rfl⟩
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      split at e' <;>
        (rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'
         exact p1.of_frame hc.1 rfl hc.2)
  unsent := by
    intro s s' now f _ p e
    have chosen : ∀ (s : Tcp M Bf Rn Rw Ow) (s' : Tcp M Bf Rn Rw Ow), Fixed mem s₁ s →
        Tcp.unsent_chosen mem s now = ok s' → Fixed mem s₁ s' := by
      intro s s' p e'
      rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
      have p1 : Fixed mem s₁ (TcpLayerStepClock.stepped s now) :=
        p.of_frame (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])
          (by rw [TcpLayerStepClock.stepped_eq])
      generalize TcpLayerStepClock.stepped s now = s1 at e' p1
      generalize TcpLayerStepClock.effNow s now = now1 at e'
      simp only [Aeneas.Std.uncurry_apply_pair] at e'
      split at e'
      · rw [ok.injEq] at e'; subst e'; exact p1
      · obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
        simp only [Aeneas.Std.uncurry_apply_pair] at e'
        rw [ok.injEq] at e'; subst e'
        obtain ⟨fr, fo⟩ := take_owed_frame h2
        exact p1.of_frame (by rw [fr]) fo (by rw [fr])
      · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
        obtain ⟨t, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
        have hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows ∧
            placeTicks mem t =
              placeTicks mem s1.rows := by
          cases o with
          | none =>
            try dsimp only at ht
            rw [ok.injEq] at ht
            rw [← ht]; exact ⟨count_back laws hmut none rfl, ticks_none laws hmut⟩
          | some c =>
            try dsimp only at ht
            obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
            obtain ⟨_, hsent, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
            obtain ⟨_, href, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
            rw [ok.injEq] at ht
            rw [← ht]
            exact ⟨count_back laws hmut _ rfl, ticks_some laws hmut (by store_facts; store_close)⟩
        obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
        obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
        split at e' <;> (rw [ok.injEq] at e'; subst e'; exact p1.of_frame hc.1 rfl hc.2)
    have e' := (TcpEffect.Tcp.layer_unsent_eq mem s now f).symm.trans e
    cases f with
    | TooLarge limit =>
      simp only at e'
      rw [TcpEffect.Tcp.too_large_chosen_eq] at e'
      split at e'
      · exact chosen s s' p e'
      · exact chosen s s' p e'
      · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
        cases o with
        | none =>
          exact chosen _ s'
            (p.of_frame (s' := { s with rows := back none }) (count_back laws hmut none rfl) rfl
              (ticks_none laws hmut)) e'
        | some c =>
          obtain ⟨c1, hlim, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
          have hstore := TcpSendStore.limit_segment_storage hlim
          have pb : Fixed mem s₁ { s with rows := back (some c1) } :=
            p.of_frame (s' := { s with rows := back (some c1) }) (count_back laws hmut _ rfl) rfl
              (ticks_some laws hmut hstore)
          split at e'
          · obtain ⟨⟨_, s2⟩, hclk, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
            simp only [Aeneas.Std.uncurry_apply_pair] at e'
            rw [ok.injEq] at e'
            subst e'
            rw [TcpLayerStepClock.step_clock_eq, ok.injEq, Prod.mk.injEq] at hclk
            obtain ⟨-, rfl⟩ := hclk
            have pn : Fixed mem s₁ { s with rows := back (some c1), prepared := .Nothing } :=
              pb.of_frame rfl rfl rfl
            exact pn.of_frame (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])
              (by rw [TcpLayerStepClock.stepped_eq])
          · exact chosen _ s' pb e'
    | Arguments | NoRoute =>
      dsimp only at e'
      split at e'
      · exact deferred_fixed laws p e'
      all_goals exact chosen s s' p e'
    | LocalNetwork => exact chosen s s' p e'
    | AddressUnreachable6 =>
      cases selected : s.prepared with
      | Nothing =>
        simp only [selected, bind_ok, Aeneas.Std.uncurry_apply_pair] at e'
        exact chosen _ s' (p.of_frame (s' := { s with prepared := .Nothing }) rfl rfl rfl) e'
      | Reset =>
        simp only [selected, bind_ok, Aeneas.Std.uncurry_apply_pair] at e'
        exact chosen _ s' (p.of_frame (s' := { s with prepared := .Reset }) rfl rfl rfl) e'
      | Row row =>
        simp only [selected] at e'
        obtain ⟨⟨rows, prepared, reports⟩, changed, finish⟩ := TcpLayerScoreboard.bind_ok_inv e'
        obtain ⟨⟨slot, back⟩, edited, changed⟩ := TcpLayerScoreboard.bind_ok_inv changed
        cases slot with
        | none =>
          simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at changed
          cases Library.ok_inj changed
          have preserved : Fixed mem s₁ { s with rows := back none, prepared := .Row row } :=
            p.of_frame (count_back laws edited none rfl) rfl (ticks_none laws edited)
          exact chosen _ s' preserved finish
        | some conn =>
          simp only [TcpEffect.conn_resolution_failed_v6_eq mem, bind_ok, Aeneas.Std.uncurry_apply_pair] at changed
          cases Library.ok_inj changed
          have preserved : Fixed mem s₁
              { s with rows := back (some (TcpEffect.failedResolutionRow conn)), prepared := .Row row,
                       reports_owed := s.reports_owed || (TcpEffect.failedResolutionRow conn).reports.pending } :=
            p.of_frame (count_back laws edited _ rfl) rfl
              (ticks_some laws edited (by
                unfold TcpEffect.failedResolutionRow
                cases conn.settings.reports <;> rfl))
          exact chosen _ s' preserved finish
  deferred := fun _ p e => deferred_fixed laws p e
  unblocked := by
    intro s s' ⟨l, h, rel⟩ p e
    obtain ⟨cs, _, hRows, _, _⟩ := rel.toRel.witness
    obtain ⟨n, hcnt, _⟩ := hRows.count_ok
    have e' := (TcpEffect.Tcp.layer_unblocked_eq mem s).symm.trans e
    split at e'
    · exact clear_deferred_fixed laws ⟨n, hcnt⟩ e' p
    · rw [ok.injEq] at e'; subst e'; exact p
  release := by
    intro s s' now k p e
    have e' := (TcpEffect.Tcp.holds_release_eq mem s now k).symm.trans e
    rw [ok.injEq] at e'
    subst e'; exact p

end TcpLayerNoHangs
