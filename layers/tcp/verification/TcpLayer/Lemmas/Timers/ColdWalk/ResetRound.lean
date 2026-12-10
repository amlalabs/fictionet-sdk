import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Quiet.TickQuietTimers
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.OweWithTs

/-! # The cold walk's round that moved a row's abort reset

When an offer in `Tcp.choose_rows_cold_loop` moved a row's abort reset onto
the owed ring (`prepared = Reset`), the walk clears `prepared` and offers the
row once more. A row holds a reset only when it is CLOSED (`live_no_reset`),
so `offer_reset` leaves it owing nothing; it is not due at the walk's time
either: a CLOSED row read by the walk waits at FAR, and a row the offer
ticked into CLOSED waits past the time (`tick_quiet_timers`). The second
offer then answers `none` and writes the row back as it was.

* `offer_reset_moved`: what `offer_reset` leaves when it moved the reset.
* `offer_moved_reset`: the first offer of the round, from a `QuietRowWf` row.
* `offer_quiet`: the second offer of the round. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerStepClock (stepped effNow effNow_val)
open TcpLayerTopTimersQuiet (QuietRowWf tick_quiet_timers)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerColdWalk

section
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `offer_reset` answering a length moved the reset of the row at `at_`:
the row keeps its state, timers and `tw_at_far`, owes nothing when CLOSED,
and no other row changes. -/
theorem offer_reset_moved
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer_reset mem s at_ now = ok (some len, s1)) :
    ∃ row r', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) ∧
      row.reset ≠ conn.Reset.None ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some r') ∧
      r'.incarnation.state = row.incarnation.state ∧
      r'.incarnation.timers = row.incarnation.timers ∧
      r'.incarnation.tw_at_far = row.incarnation.tw_at_far ∧
      (row.incarnation.state = .Closed → r'.owes = false) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl ∧ s.owed_len.val < sl.length := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨places, hpl, h⟩ := bind_ok_inv h
  split at h
  · cases (Prod.mk.inj (ok_inj h)).1
  · rename_i hroom
    have hroom' : s.owed_len.val < places.length := by
      have h' : ¬ ((Slice.len places).val ≤ s.owed_len.val) := hroom
      rw [Slice.len_val] at h'
      omega
    rw [TcpLayerStepClock.step_clock_eq, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    rw [hst_rows] at h
    obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
    rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases o0 with
    | none => cases (Prod.mk.inj (ok_inj h)).1
    | some row =>
      cases hr : row.reset with
      | None =>
        simp only [hr] at h
        cases (Prod.mk.inj (ok_inj h)).1
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        simp only [hr] at h
        obtain ⟨⟨st', b⟩, hstb, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
        obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
        obtain ⟨owed, olen, adv, rfl⟩ := TcpEffect.owe_with_ts_frame mem hs2
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
        have hstate : st' = row.incarnation.state ∧ (row.incarnation.state = .Closed → b = true) := by
          cases hs : row.incarnation.state <;> simp only [hs] at hstb <;>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstb) <;> simp
        have hown : row.incarnation.state = .Closed → b1 = false := by
          intro hc
          have hb := hstate.2 hc
          subst hb
          simp only [↓reduceIte] at hb1
          exact (ok_inj hb1).symm
        let r' : conn.Conn Bf Rn :=
          { row with
            incarnation := { row.incarnation with state := st' }
            owes := b1
            reset := conn.Reset.None }
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 r'
        refine ⟨row, r', hrow0, (fun hn => by rw [hr] at hn; cases hn), ?_, hstate.1, rfl, rfl,
          hown, fun j hj => ?_, hc1, places, hpl, hroom'⟩
        · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some r')) at_ = _
          rw [hread1 at_]; simp
        · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some r')) j = _
          rw [hread1 j]; simp [hj]

/-- The planning tail of an offer answering a length with `prepared = Reset`
moved the reset of the row it read. -/
private theorem offerTail_moved
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t s2 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (asked : U64) (len : Usize)
    (x : conn.Conn Bf Rn) (bk : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t.rows at_ = ok (some x, bk))
    (ht : TcpLayerTopTimersProgress.offerTail mem t at_ asked x bk = ok (some len, s2))
    (hp : s2.prepared = Prepared.Reset) :
    ∃ x', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some x') ∧
      x.reset ≠ conn.Reset.None ∧
      x'.incarnation.state = x.incarnation.state ∧
      x'.incarnation.timers = x.incarnation.timers ∧
      x'.incarnation.tw_at_far = x.incarnation.tw_at_far ∧
      (x.incarnation.state = .Closed → x'.owes = false) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows ∧
      ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t.owed = ok sl ∧ t.owed_len.val < sl.length := by
  unfold TcpLayerTopTimersProgress.offerTail at ht
  split at ht
  · obtain ⟨⟨rr, b1⟩, hrr, ht⟩ := bind_ok_inv ht
    simp only [uncurry_apply_pair] at ht
    cases b1 with
    | true =>
      exfalso
      simp only [↓reduceIte] at ht
      obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht
      simp only [uncurry] at ht
      obtain ⟨⟨_, _, _⟩, _, ht⟩ := bind_ok_inv ht
      simp only [uncurry] at ht
      obtain ⟨⟨_, _, _⟩, _, ht⟩ := bind_ok_inv ht
      simp only [uncurry] at ht
      split at ht
      · cases (Prod.mk.inj (ok_inj ht)).1
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj ht)
        cases hp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ht
      have hrr' : rr = x.reset ∧ x.reset ≠ conn.Reset.None := by
        cases hx : x.reset with
        | None =>
          simp only [hx] at hrr
          cases (Prod.mk.inj (ok_inj hrr)).2
        | Owed _ _ _ _ _ _ _ =>
          simp only [hx] at hrr
          exact ⟨(Prod.mk.inj (ok_inj hrr)).1.symm, fun hn => by cases hn⟩
      obtain ⟨row, r', hrow', _, hr', hst, htm, htw, hcl, hoth, hcnt, hroom⟩ :=
        offer_reset_moved mem hRows _ s2 at_ asked len ht
      obtain ⟨hc0, hread0⟩ := hRows.2.1 t.rows at_ x bk hmut { x with reset := rr }
      have hread_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          (bk (some { x with reset := rr })) at_ = ok (some { x with reset := rr }) := by
        rw [hread0 at_]; simp
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        (bk (some { x with reset := rr })) at_ = ok (some row) at hrow'
      rw [hread_at] at hrow'
      obtain rfl := Option.some.inj (ok_inj hrow')
      refine ⟨r', hr', hrr'.2, hst, htm, htw, hcl, fun j hj => ?_, ?_, hroom⟩
      · rw [hoth j hj]
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          (bk (some { x with reset := rr })) j = _
        rw [hread0 j]; simp [hj]
      · rw [hcnt]; exact hc0
  · cases (Prod.mk.inj (ok_inj ht)).1

/-- The first offer of the round: an offer at `at_` reading a `QuietRowWf`
row `r` that answered a length with `prepared = Reset` left at `at_` a row
that owes nothing and is not due at the time the walk asks, with its ACK
timer past that time, and changed no other row. -/
theorem offer_moved_reset
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s2 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize) (r : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r))
    (hwf : QuietRowWf lwE s.clock r)
    (hfar : (effNow s now).val < seq.FAR.val)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s2))
    (hp : s2.prepared = Prepared.Reset) :
    ∃ r', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some r') ∧
      r'.owes = false ∧
      (TcpLayerTier1.offerWakeActive r' = true → effNow s now < r'.incarnation.timers.wake) ∧
      (r'.incarnation.timers.wake.val < seq.FAR.val →
        (effNow s now).val < r'.incarnation.timers.wake.val) ∧
      (r'.incarnation.timers.ack ≠ seq.FAR → (effNow s now).val < r'.incarnation.timers.ack.val) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl ∧ s.owed_len.val < sl.length := by
  have hfarv : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  -- A CLOSED row waits at FAR, its ACK timer too.
  have closedFar : r.incarnation.state = .Closed →
      r.incarnation.timers.wake = seq.FAR ∧ r.incarnation.timers.ack = seq.FAR := by
    intro hc
    have hw : r.incarnation.timers.wake = seq.FAR := hwf.burst.closed_wake hc
    have hweq := hwf.wake_eq
    rw [hw] at hweq
    have hle : r.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [hfarv]; scalar_tac
    exact ⟨hw, UScalar.eq_of_val_eq (by omega)⟩
  have closedOfReset : r.reset ≠ conn.Reset.None → r.incarnation.state = .Closed := fun hres => by
    by_contra hne; exact hres (hwf.live_no_reset hne)
  obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ r back0 hmut0 r
  have hoth0 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      (back0 (some r)) j = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
    fun j hj => by rw [hread0 j]; simp [hj]
  have hcnt0 := (hRows.2.1 s.rows at_ r back0 hmut0 r).1
  by_cases hdue : TcpLayerTier1.offerWakeActive r = true ∧ r.incarnation.timers.wake ≤ effNow s now
  · -- The offer ticked the row first.
    rw [TcpLayerTopTimersProgress.offer_of_active_wake mem now hmut0 hdue.2 hdue.1] at h
    obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 (back0 (some r)) at_
    rw [hread0 at_] at hrow1; simp only [↓reduceIte] at hrow1
    obtain rfl := ok_inj hrow1
    have h0 := h
    simp only [TcpEffect.Tcp.offer_after_tick_eq] at h0
    rw [hmut1, bind_ok] at h0; simp only [uncurry_apply_pair] at h0
    obtain ⟨⟨⟨reported, advised⟩, row1⟩, htk, -⟩ := bind_ok_inv h0
    rw [TcpLayerTopTimersProgress.offer_after_tick_tail mem _ at_ _ _ r row1 back1 reported advised
      hmut1 htk] at h
    obtain ⟨_, _, _, _, _, hcnt1, hoth1, hat1⟩ := TcpLayerTopTimersProgress.afterTick_facts mem hRows
      ({ s with rows := back0 (some r) } : Tcp M Bf Rn Rw Ow) at_ (effNow s now) r row1 back1
      reported advised hmut1
    obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1
      (TcpLayerTopTimersProgress.afterTick ({ s with rows := back0 (some r) } : Tcp M Bf Rn Rw Ow)
        back1 row1 reported advised (effNow s now)).rows at_
    rw [hat1] at hrow2; obtain rfl := ok_inj hrow2
    rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
    obtain ⟨x', hx', hres, hst, htm, _, hcl, hoth, hcnt, hroom⟩ :=
      offerTail_moved mem hRows _ s2 at_ _ len row1 back2 hmut2 h hp
    by_cases hnd : (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
    · have hto := (TcpLayerTopTimersBurstRows.tick_if_not_deferred_ticked _ _ _ _ _ r row1 _ hnd htk).1
      have hq := tick_quiet_timers _ _ _ _ lwE s.clock (effNow s now) r row1 hwf
        (by rw [effNow_val]; exact Nat.le_max_right _ _) hto
      obtain ⟨hack, htimers, _, _, hlnr, hweq⟩ := hq
      have hclosed : row1.incarnation.state = .Closed := by
        by_contra hne; exact hres (hlnr hne)
      obtain ⟨hret, hack', htw', hidle, hpers⟩ := htimers hfar
      have hpers' : (effNow s now).val < row1.incarnation.timers.persist.val :=
        hpers.resolve_right (fun ⟨_, hnr, _⟩ => hres hnr)
      have hwake : (effNow s now).val < row1.incarnation.timers.wake.val := by
        rw [hweq]; omega
      refine ⟨x', hx', hcl hclosed, fun _ => ?_, fun _ => ?_, fun hne => ?_, fun j hj => ?_, ?_, ?_⟩
      · show (effNow s now).val < x'.incarnation.timers.wake.val
        rw [htm]; exact hwake
      · rw [htm]; exact hwake
      · rw [htm] at hne ⊢; exact hack hne
      · rw [hoth j hj, hoth1 j hj, hoth0 j hj]
      · rw [hcnt, hcnt1, hcnt0]
      · exact hroom
    · exfalso
      obtain ⟨_, rfl⟩ := TcpLayerTopTimersBurstRows.tick_if_not_deferred_deferred _ _ _ _ _ r row1 _ hnd htk
      have hc := closedOfReset hres
      have hw := (closedFar hc).1
      rcases TcpLayerTier1.offerWakeActive_iff.mp hdue.1 with finite | ⟨state, _⟩
      · rw [hw] at finite; exact lt_irrefl _ finite
      · rcases state with st | st <;> rw [hc] at st <;> cases st
  · -- The offer went to its planning tail without a tick.
    have notDue : TcpLayerTier1.offerWakeActive r = true →
        effNow s now < r.incarnation.timers.wake := fun ha => by
      have hn : ¬ (r.incarnation.timers.wake.val ≤ (effNow s now).val) := fun hle => hdue ⟨ha, hle⟩
      show (effNow s now).val < r.incarnation.timers.wake.val
      omega
    rw [TcpLayerTopTimersProgress.offer_of_not_due mem now hmut0 notDue] at h
    obtain ⟨x', hx', hres, hst, htm, htw, hcl, hoth, hcnt, hroom⟩ :=
      offerTail_moved mem hRows s s2 at_ _ len r back0 hmut0 h hp
    have hc := closedOfReset hres
    obtain ⟨hw, hackf⟩ := closedFar hc
    have hactive : TcpLayerTier1.offerWakeActive x' = TcpLayerTier1.offerWakeActive r := by
      unfold TcpLayerTier1.offerWakeActive; rw [htm, htw, hst]
    refine ⟨x', hx', hcl hc, fun ha => ?_, fun hlt => ?_, fun hne => ?_, hoth, hcnt, hroom⟩
    · rw [hactive] at ha
      show (effNow s now).val < x'.incarnation.timers.wake.val
      rw [htm]; exact notDue ha
    · rw [htm, hw] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [htm, hackf] at hne; exact absurd rfl hne

/-- The second offer of the round: a row that owes nothing and is not due at
the time asked answers `none` and is written back as it was. -/
theorem offer_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (x : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some x))
    (howes : x.owes = false)
    (hnd : TcpLayerTier1.offerWakeActive x = true → effNow s now < x.incarnation.timers.wake) :
    ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some x, back) ∧
      Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, { s with rows := back (some x) }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨o0, back, hrow0, hmut⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  obtain ⟨hc, hread⟩ := hRows.2.1 s.rows at_ x back hmut x
  refine ⟨back, hmut, ?_, hc, fun j => ?_⟩
  · rw [TcpLayerTopTimersProgress.offer_of_not_due mem now hmut hnd]
    unfold TcpLayerTopTimersProgress.offerTail
    simp only [howes, Bool.false_eq_true, ↓reduceIte]
  · rw [hread j]
    split
    · rename_i hj; subst hj; exact hrow.symm
    · rfl

/-- An offer moves the host clock within `[s.clock, effNow s now]`, so the
time a later offer of the walk asks is the same. -/
theorem effNow_of_frame {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (f : OfferFrame (TcpLayerStepClock.clockAt now) s s') : effNow s' now = effNow s now := by
  have h1 := f.clock_ge
  have h2 := f.clock_le
  have hc := TcpLayerStepClock.clockAt_val now
  apply UScalar.eq_of_val_eq
  rw [effNow_val, effNow_val]
  omega

end
end TcpLayerColdWalk
