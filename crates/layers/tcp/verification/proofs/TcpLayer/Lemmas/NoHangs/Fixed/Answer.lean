import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Effect.RowKept.Output.Sent
import TcpLayer.Effect.RowKept.Output.RefusedAfterSent
import TcpLayer.Effect.RowKept.Icmp.LimitSegment
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.WriteResetFrame

/-! # A segment written, or refused, keeps the host

`emit` writes what `prepare` chose, and `unsent` drops it where the layer below will never take it: the
row chosen is written back where `row_mut` read it, or the chosen reset leaves the owed arena
(`take_owed`). Each keeps what a kept host and a reset taken keep. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope}

/-- A chosen reset behind the first leaves, and the first stays. -/
theorem FirstOwed.after_taken {s s' : Tcp M Bf Rn Rw Ow} {o reset first : Owed} (here : FirstOwed mem s first)
    (chosen : ChosenOwed mem s reset) (behind : 0 < (TcpEffect.chosenOwed s).val)
    (run : Tcp.take_owed mem s = ok (o, s')) : FirstOwed mem s' first := by
  obtain ⟨_, _, read, at_⟩ := here
  obtain ⟨lw, ring, reply⟩ := chosen
  obtain ⟨_, _, _, ran, taken⟩ := TcpEffect.Tcp.take_owed_spec ring reply.below reply.read
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  obtain rfl := Library.ok_inj ((lw.as_ref _).symm.trans read)
  have fewer := taken.fewer
  have below := reply.below
  have same := taken.others 0 (by omega)
  rw [ite_eq_left behind, owedAt, ringAt, ringAt, Nat.add_zero, Nat.add_zero,
    Nat.mod_eq_of_lt taken.start_lt, Nat.mod_eq_of_lt ring.start_lt] at same
  exact ⟨by dsimp only; omega, _, lw.as_ref _, same.trans at_⟩

/-- The chosen reset leaves: the others are owed on, in their order. -/
theorem take_owed_kept {s s' : Tcp M Bf Rn Rw Ow} {o reset : Owed} (chosen : ChosenOwed mem s reset)
    (h : Tcp.take_owed mem s = ok (o, s')) : HostKept mem scope s s' := by
  have stays := fun on (first : Owed) (here : FirstOwed mem s first) =>
    here.after_taken chosen (TcpEffect.chosenOwed_pos on) h
  obtain ⟨lw, ring, reply⟩ := chosen
  obtain ⟨owed, start, len, run, taken⟩ := TcpEffect.Tcp.take_owed_spec ring reply.below reply.read
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run.symm.trans h)
  have fewer := taken.fewer
  refine ⟨.refl _, ⟨rfl, rfl, rfl, le_rfl⟩, by rw [owedPlaces_of_eq mem (lw.as_ref _), owedPlaces_of_eq mem (lw.as_ref _), taken.size],
    id, fun on => ⟨on, stays on⟩, fun was => ⟨was.rows, fun owes ⟨_, read, k, lt, held⟩ => ?_⟩⟩
  obtain rfl := Library.ok_inj ((lw.as_ref _).symm.trans read)
  exact was.owed owes ⟨_, lw.as_ref _, _, by dsimp only at lt; split <;> omega,
    (taken.others k lt).symm.trans held⟩

/-- Taking a reset keeps the arena counts, on every host. -/
theorem take_owed_fixed (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow} {o : Owed}
    (p : Fixed mem s₁ s) (h : Tcp.take_owed mem s = ok (o, s')) : Fixed mem s₁ s' := by
  obtain ⟨_, _, _, lent, size, back⟩ := TcpEffect.Tcp.take_owed_places h
  obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape h
  exact p.of_owed rfl (owedPlaces_back laws lent size back) rfl rfl

/-! `K` holds after `emit` and `unsent` if it held before, when a kept host keeps it and so does the
reset taken. -/

variable {K : Tcp M Bf Rn Rw Ow → Prop} (frame : ∀ {a b}, HostKept mem scope a b → K a → K b) (sends : scope.sends)
include frame sends

/-- `unsent_chosen` keeps it. -/
theorem unsent_chosen_keeps (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (taken : s.prepared = .Reset → ∀ {clock o b},
      Tcp.take_owed mem { s with clock } = ok (o, b) → K { s with clock } → K b)
    (p : K s) (e' : Tcp.unsent_chosen mem s now = ok s') : K s' := by
  rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok,
    TcpLayerStepClock.stepped_eq] at e'
  have p1 : K { s with clock := TcpLayerStepClock.effNow s now } :=
    frame ((HostKept.refl s).of_frame (.refl _)) p
  have taken := fun reset {o b} => taken reset (clock := TcpLayerStepClock.effNow s now) (o := o) (b := b)
  have prepared : s.prepared = ({ s with clock := TcpLayerStepClock.effNow s now } : Tcp M Bf Rn Rw Ow).prepared := rfl
  generalize ({ s with clock := TcpLayerStepClock.effNow s now } : Tcp M Bf Rn Rw Ow) = s1 at e' p1 taken prepared
  generalize TcpLayerStepClock.effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e' <;> rename_i chosen
  · rw [ok.injEq] at e'; subst e'; exact p1
  · obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    rw [ok.injEq] at e'; subst e'
    exact frame ((HostKept.refl s2).of_frame (.refl _)) (taken (prepared.trans chosen) h2 p1)
  · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨t, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    have hc : TableKept mem (callSeat scope s1 s1) s1.rows t := by
      cases o with
      | none =>
        try dsimp only at ht
        rw [ok.injEq] at ht
        rw [← ht]; exact .none laws hmut
      | some c =>
        try dsimp only at ht
        obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        obtain ⟨_, hsent, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        obtain ⟨_, href, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        rw [ok.injEq] at ht
        rw [← ht]
        exact .some laws hmut (by kept_auto)
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e' <;> (rw [ok.injEq] at e'; subst e'; exact frame ((HostKept.refl s1).of_frame hc) p1)

/-- `too_large_chosen` keeps it: it lowers the chosen row's
segment size in place (`limit_segment` keeps the row), then
steps the clock or runs `unsent_chosen`. -/
theorem too_large_chosen_keeps (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {limit : icmp.Limit}
    (taken : s.prepared = .Reset → ∀ {clock o b},
      Tcp.take_owed mem { s with clock } = ok (o, b) → K { s with clock } → K b)
    (p : K s) (run : Tcp.too_large_chosen mem s now limit = ok s') : K s' := by
  rw [TcpEffect.Tcp.too_large_chosen_eq] at run
  cases prepared : s.prepared with
  | Nothing | Reset =>
    rw [prepared] at run
    exact unsent_chosen_keeps frame sends laws taken p run
  | Row row =>
    rw [prepared] at run
    obtain ⟨⟨entry, restore⟩, hmut, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    cases entry with
    | none =>
      refine unsent_chosen_keeps frame sends laws ?_ ?_ run
      · exact fun reset => nomatch reset
      · exact frame ((HostKept.refl s).of_frame (.none laws hmut)) p
    | some conn =>
      obtain ⟨limited, hlim, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      have table := TableKept.some (seat := callSeat scope s s) laws hmut (TcpRowKept.limit_segment_kept hlim)
      split at run
      · obtain ⟨⟨_, s2⟩, clock, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        rw [ok.injEq] at run; subst run
        exact frame (step_clock_kept clock ((HostKept.refl s).of_frame table)) p
      · refine unsent_chosen_keeps frame sends laws ?_ ?_ run
        · exact fun reset => nomatch reset
        · exact frame ((HostKept.refl s).of_frame table) p

/-- **The trait's `emit` keeps it.** -/
theorem emit_keeps (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {out out' : Slice U8}
    (taken : s.prepared = .Reset → ∀ {clock o b},
      Tcp.take_owed mem { s with clock } = ok (o, b) → K { s with clock } → K b)
    (p : K s) (e : (tcpTakes mem).LayerInst.emit s now out = ok (s', out')) : K s' := by
  have e' := (TcpEffect.Tcp.layer_emit_eq mem s now out).symm.trans e
  rw [TcpEffect.Tcp.write_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok,
    TcpLayerStepClock.stepped_eq] at e'
  have p1 : K { s with clock := TcpLayerStepClock.effNow s now } :=
    frame ((HostKept.refl s).of_frame (.refl _)) p
  have taken := fun reset {o b} => taken reset (clock := TcpLayerStepClock.effNow s now) (o := o) (b := b)
  have prepared : s.prepared = ({ s with clock := TcpLayerStepClock.effNow s now } : Tcp M Bf Rn Rw Ow).prepared := rfl
  generalize ({ s with clock := TcpLayerStepClock.effNow s now } : Tcp M Bf Rn Rw Ow) = s1 at e' p1 taken prepared
  generalize TcpLayerStepClock.effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e' <;> rename_i chosen
  · rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'; exact p1
  · obtain ⟨⟨s2, _⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'
    obtain ⟨_, _, take, wrote⟩ := TcpEffect.write_reset_frame h2
    refine frame ?_ (taken (prepared.trans chosen) take p1)
    rcases wrote with rfl | rfl <;> exact (HostKept.refl _).of_frame (.refl _)
  · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨⟨t, _⟩, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    have hc : TableKept mem (callSeat scope s1 s1) s1.rows t := by
      cases o with
      | none =>
        try dsimp only at ht
        rw [ok.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]; exact .none laws hmut
      | some c =>
        try dsimp only at ht
        obtain ⟨⟨b, _⟩, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
        simp only [Aeneas.Std.uncurry_apply_pair] at ht
        split at ht
        · obtain ⟨_, -, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          obtain ⟨_, hsent, ht⟩ := TcpLayerScoreboard.bind_ok_inv ht
          rw [ok.injEq, Prod.mk.injEq] at ht
          rw [← ht.1]
          exact .some laws hmut (by kept_auto)
        · rw [ok.injEq, Prod.mk.injEq] at ht
          rw [← ht.1]; exact .some laws hmut (.same rfl rfl rfl)
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e' <;>
      (rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'
       exact frame ((HostKept.refl s1).of_frame hc) p1)

/-- **The trait's `unsent` keeps it**, or puts the row's segment off where it has no
route, as `deferred` does. -/
theorem unsent_keeps (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (taken : s.prepared = .Reset → ∀ {clock o b},
      Tcp.take_owed mem { s with clock } = ok (o, b) → K { s with clock } → K b)
    (p : K s) (e : (tcpTakes mem).LayerInst.unsent s now why = ok s') :
    K s' ∨ (why = .Arguments ∨ why = .NoRoute) ∧ s.prepared ≠ .Reset ∧ Tcp.deferred_chosen mem s now = ok s' := by
  have e' := (TcpEffect.Tcp.layer_unsent_eq mem s now why).symm.trans e
  cases why with
  | TooLarge limit => exact .inl (too_large_chosen_keeps frame sends laws taken p e')
  | LocalNetwork => exact .inl (unsent_chosen_keeps frame sends laws taken p e')
  | Arguments | NoRoute =>
    dsimp only at e'
    split at e'
    · exact .inr ⟨by simp, by simp [*], e'⟩
    all_goals exact .inl (unsent_chosen_keeps frame sends laws taken p e')
  | AddressUnreachable6 =>
    left
    cases selected : s.prepared with
    | Nothing | Reset =>
      simp only [selected, bind_ok, Aeneas.Std.uncurry_apply_pair] at e'
      exact unsent_chosen_keeps frame sends laws (by simpa only [selected] using taken)
        (by simpa only [← selected] using p) e'
    | Row row =>
      simp only [selected] at e'
      obtain ⟨⟨rows, prepared, reports⟩, changed, finish⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨⟨slot, back⟩, edited, changed⟩ := TcpLayerScoreboard.bind_ok_inv changed
      cases slot with
      | none =>
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at changed
        cases Library.ok_inj changed
        exact unsent_chosen_keeps frame sends laws (by rintro ⟨⟩)
          (frame (by exact (HostKept.refl s).of_frame (.none laws edited)) p) finish
      | some conn =>
        simp only [TcpEffect.conn_resolution_failed_v6_eq mem, bind_ok, Aeneas.Std.uncurry_apply_pair] at changed
        cases Library.ok_inj changed
        have failed : TcpRowKept.RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst (callSeat scope s s)
          (TcpEffect.failedResolutionRow conn) conn := by
          unfold TcpEffect.failedResolutionRow
          cases conn.settings.reports <;> exact .same rfl rfl rfl
        exact unsent_chosen_keeps frame sends laws (by rintro ⟨⟩)
          (frame (by exact (HostKept.refl s).of_frame (.some laws edited failed)) p) finish

end TcpLayerNoHangs
