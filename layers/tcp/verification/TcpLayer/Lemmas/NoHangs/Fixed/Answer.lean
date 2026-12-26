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
row chosen is written back where `row_mut` read it, or the first reset leaves the owed arena
(`take_owed`), and then no reset is put off. Each keeps `HostKept`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The resets behind the first one are owed on. -/
private theorem owes_behind {s : Tcp M Bf Rn Rw Ow} {places : Slice Owed} {start len : Usize} {mask : U8} {at_ : U64}
    (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places)
    (inside : s.owed_start.val < places.length) (step : after s.owed_start (Slice.len places) = ok start)
    (fewer : s.owed_len - 1#usize = ok len) {reset : Owed}
    (owes : OwesReset mem { s with owed_start := start, owed_len := len, deferred_mask := mask, deferred_at := at_ } reset) :
    OwesReset mem s reset := by
  obtain ⟨_, read', k, lt, held⟩ := owes
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have less := TcpLayerArrive.sub_ok _ _ _ fewer
  refine ⟨places, read, k + 1, by scalar_tac, ?_⟩
  suffices same : (s.owed_start.val + (k + 1)) % places.length = (start.val + k) % places.length by rw [same]; exact held
  rw [TcpEffect.after_eq] at step
  obtain ⟨_, next, step⟩ := Library.bind_ok_inv step
  have next := TcpLayerArrive.add_ok _ _ _ next
  split at step
  · obtain rfl := Library.ok_inj step
    congr 1; scalar_tac
  · obtain rfl := Library.ok_inj step
    rw [show s.owed_start.val + (k + 1) = places.length + k by scalar_tac, Nat.add_mod_left]
    congr 1; scalar_tac

/-- The first reset leaves: none is put off after it. -/
theorem take_owed_kept {s₁ s s' : Tcp M Bf Rn Rw Ow} {o : Owed} (p : HostKept mem s₁ s)
    (h : Tcp.take_owed mem s = ok (o, s')) : HostKept mem s₁ s' := by
  have off : ((s.deferred_mask &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED) = 0#u8 := by
    rw [UScalar.eq_equiv_bv_eq]
    simp only [UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, BitVec.not_and_self]
    exact BitVec.and_zero
  rw [TcpEffect.Tcp.take_owed_eq] at h
  obtain ⟨places, read, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, first, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, step, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, fewer, h⟩ := Library.bind_ok_inv h
  have inside : s.owed_start.val < places.length := by
    unfold Slice.index_usize at first
    split at first
    · cases first
    · next found => exact (List.getElem?_eq_some_iff.mp found).1
  have owed (was) := fun reset owes => (p.plain was).owed reset (owes_behind read inside step fewer owes)
  simp only [lift, bind_ok] at h
  split at h
  · next none_ => obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact .cleared p.table p.owed none_ fun was => ⟨(p.plain was).rows, owed was⟩
  · next more =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact ⟨p.table, p.owed, fun _ => p.time fun none_ => more (by simp [none_]), fun on => (on off).elim,
      fun was => ⟨(p.plain was).rows, owed was⟩⟩

theorem write_reset_kept {s₁ s s' : Tcp M Bf Rn Rw Ow} {out out' : Slice U8} (p : HostKept mem s₁ s)
    (h : Tcp.write_reset mem s out = ok (s', out')) : HostKept mem s₁ s' := by
  obtain ⟨o, s1, h1, e⟩ := TcpEffect.write_reset_frame h
  have p := take_owed_kept p h1
  rcases e with rfl | rfl
  · exact p
  · exact p.of_frame (.refl _)

/-- `unsent_chosen` keeps the arena counts. -/
theorem unsent_chosen_kept (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (p : HostKept mem s₁ s) (e' : Tcp.unsent_chosen mem s now = ok s') : HostKept mem s₁ s' := by
  rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
  have p1 : HostKept mem s₁ (TcpLayerStepClock.stepped s now) :=
    p.of_frame (by rw [TcpLayerStepClock.stepped_eq])
  generalize TcpLayerStepClock.stepped s now = s1 at e' p1
  generalize TcpLayerStepClock.effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e'
  · rw [ok.injEq] at e'; subst e'; exact p1
  · obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    rw [ok.injEq] at e'; subst e'
    exact (take_owed_kept p1 h2).of_frame (.refl _)
  · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨t, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    have hc : TableKept mem s1.rows t := by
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
    split at e' <;> (rw [ok.injEq] at e'; subst e'; exact p1.of_frame hc)

/-- `too_large_chosen` keeps the arena counts: it lowers the chosen row's
segment size in place (`limit_segment` keeps the row), then
steps the clock or runs `unsent_chosen`. -/
theorem too_large_chosen_kept (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {limit : icmp.Limit}
    (p : HostKept mem s₁ s) (run : Tcp.too_large_chosen mem s now limit = ok s') : HostKept mem s₁ s' := by
  rw [TcpEffect.Tcp.too_large_chosen_eq] at run
  cases prepared : s.prepared with
  | Nothing | Reset =>
    rw [prepared] at run
    exact unsent_chosen_kept laws p run
  | Row row =>
    rw [prepared] at run
    obtain ⟨⟨entry, restore⟩, hmut, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    cases entry with
    | none =>
      try dsimp only at run
      refine unsent_chosen_kept laws ?_ run
      exact p.of_frame (.none laws hmut)
    | some conn =>
      obtain ⟨limited, hlim, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      have table := TableKept.some laws hmut (TcpRowKept.limit_segment_kept hlim)
      split at run
      · obtain ⟨⟨_, s2⟩, clock, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        rw [ok.injEq] at run; subst run
        exact step_clock_kept clock (p.of_frame table)
      · try dsimp only at run
        refine unsent_chosen_kept laws ?_ run
        exact p.of_frame table

/-- **The trait's `emit` keeps the host.** -/
theorem emit_kept (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64} {out out' : Slice U8}
    (p : HostKept mem s₁ s) (e : (tcpTakes mem).LayerInst.emit s now out = ok (s', out')) :
    HostKept mem s₁ s' := by
  have e' := (TcpEffect.Tcp.layer_emit_eq mem s now out).symm.trans e
  rw [TcpEffect.Tcp.write_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
  have p1 : HostKept mem s₁ (TcpLayerStepClock.stepped s now) :=
    p.of_frame (by rw [TcpLayerStepClock.stepped_eq])
  generalize TcpLayerStepClock.stepped s now = s1 at e' p1
  generalize TcpLayerStepClock.effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e'
  · rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'; exact p1
  · obtain ⟨⟨s2, _⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    rw [ok.injEq, Prod.mk.injEq] at e'; obtain ⟨rfl, -⟩ := e'
    exact (write_reset_kept p1 h2).of_frame (.refl _)
  · obtain ⟨⟨o, back⟩, hmut, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨⟨t, _⟩, ht, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    have hc : TableKept mem s1.rows t := by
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
       exact p1.of_frame hc)

/-- **The trait's `unsent` keeps the host**, or puts the row's segment off where it has no
route, as `deferred` does. -/
theorem unsent_kept (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (p : HostKept mem s₁ s)
    (e : (tcpTakes mem).LayerInst.unsent s now why = ok s') :
    HostKept mem s₁ s' ∨ (why = .Arguments ∨ why = .NoRoute) ∧ Tcp.deferred_chosen mem s now = ok s' := by
  have e' := (TcpEffect.Tcp.layer_unsent_eq mem s now why).symm.trans e
  cases why with
  | TooLarge limit => exact .inl (too_large_chosen_kept laws p e')
  | LocalNetwork => exact .inl (unsent_chosen_kept laws p e')
  | Arguments | NoRoute =>
    dsimp only at e'
    split at e'
    · exact .inr ⟨by simp, e'⟩
    all_goals exact .inl (unsent_chosen_kept laws p e')
  | AddressUnreachable6 =>
    left
    cases selected : s.prepared with
    | Nothing | Reset =>
      simp only [selected, bind_ok, Aeneas.Std.uncurry_apply_pair] at e'
      refine unsent_chosen_kept laws ?_ e'
      exact p.of_frame (.refl _)
    | Row row =>
      simp only [selected] at e'
      obtain ⟨⟨rows, prepared, reports⟩, changed, finish⟩ := TcpLayerScoreboard.bind_ok_inv e'
      obtain ⟨⟨slot, back⟩, edited, changed⟩ := TcpLayerScoreboard.bind_ok_inv changed
      cases slot with
      | none =>
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at changed
        cases Library.ok_inj changed
        exact unsent_chosen_kept laws (p.of_frame (.none laws edited)) finish
      | some conn =>
        simp only [TcpEffect.conn_resolution_failed_v6_eq mem, bind_ok, Aeneas.Std.uncurry_apply_pair] at changed
        cases Library.ok_inj changed
        have failed : TcpRowKept.RowKept (TcpEffect.failedResolutionRow conn) conn := by
          unfold TcpEffect.failedResolutionRow
          cases conn.settings.reports <;> exact .same rfl rfl rfl
        exact unsent_chosen_kept laws (p.of_frame (.some laws edited failed)) finish

end TcpLayerNoHangs
