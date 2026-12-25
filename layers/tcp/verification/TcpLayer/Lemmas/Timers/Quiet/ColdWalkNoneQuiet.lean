import TcpLayer.Lemmas.Timers.Quiet.OfferNoneQuiet
import TcpLayer.Lemmas.Timers.Quiet.OfferNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.UnvisitedQuietWfStep
import TcpLayer.Lemmas.Timers.ColdWalk.ResetRound
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop

/-! # A cold walk that answered nothing leaves its rows quiet

`Tcp.choose_rows_cold_loop` runs while the head reply is held back. When it
answers `none`, every row it visited is quiet past the time it asked
(`ColdQuiet`): its wake and its ACK timer lie past that time, and it owes
nothing, or it is a CLOSED row still owing its abort reset because the owed
ring had no free place. Once the ring is full it stays full for the rest of
the walk (an offer answering `none` leaves the ring as it was, and a full
ring takes no reset), so the ring of the final host is full too. A round
that moved a row's reset (`ColdWalk.ResetRound`) leaves that row owing
nothing; it only happens while the ring has a free place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopTimersProgress (cycDist offer_none_facts offer_some_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

set_option autoImplicit false

namespace TcpLayerTopTimersQuiet

section ColdWalk
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The owed ring of `t` has no free place. -/
def FullRing (t : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t.owed = ok sl ∧ sl.length ≤ t.owed_len.val

/-- What a walk that answered nothing leaves a row of the host `t` owing: nothing, or, when it is
CLOSED, its abort reset while `t`'s ring is full. -/
def ColdOwes (t : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) : Prop :=
  row.owes = false ∨ (row.reset ≠ conn.Reset.None ∧ row.incarnation.state = .Closed ∧ FullRing mem t)

/-- The timers of a row quiet past the time `E`. -/
def ColdQuiet (E : Nat) (row : conn.Conn Bf Rn) : Prop :=
  (E < seq.FAR.val → E < row.incarnation.timers.wake.val) ∧
  (row.incarnation.timers.ack ≠ seq.FAR → E < row.incarnation.timers.ack.val)

private theorem fullRing_of_owed {s t : Tcp M Bf Rn Rw Ow} (ho : t.owed = s.owed)
    (hl : t.owed_len = s.owed_len) (h : FullRing mem s) : FullRing mem t := by
  obtain ⟨sl, hsl, hle⟩ := h
  exact ⟨sl, by rw [ho]; exact hsl, by rw [hl]; exact hle⟩

/-- The cold walk from `s` at `at_` with `seen` rows behind it, answering `none` in `s1`:
the ring stays full once full, the rows it already passed (outside the window of
`count - seen` rows from `at_`) are as in `s`, and every row in the window owes what `ColdOwes`
says; one that a tick is due for, or was not deferred in `s`, is `ColdQuiet` at the time the walk asks. -/
theorem cold_walk_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (now : U64) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (count at_ seen : Usize),
      count.val - seen.val ≤ fuel →
      (seen.val < count.val → at_.val < count.val) →
      (effNow s now).val < seq.FAR.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      UnvisitedQuietWf mem lwE s count at_ seen →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (none, s1) →
      (FullRing mem s → FullRing mem s1) ∧
      (∀ j, j.val < count.val → count.val - seen.val ≤ cycDist count.val at_.val j.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      (∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j = ok (some row) →
        ColdOwes mem s1 row ∧
        ((TcpEffect.TickRuns row (effNow s now) ∨
          ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r0) →
            (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
          ColdQuiet (effNow s now).val row)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 count at_ seen hfuel _ _ _ _ hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨id, fun _ _ _ => rfl, fun _ _ _ hd => by omega⟩
  | succ fuel ih =>
    intro s s1 count at_ seen hfuel hat hfar hcnt huv hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    by_cases hlt : seen.val < count.val
    swap
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨id, fun _ _ _ => rfl, fun _ _ _ hd => by omega⟩
    have hlt' : seen < count := hlt
    have hat' : at_.val < count.val := hat hlt
    simp only [hlt', ↓reduceIte] at hloop
    obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop
    simp only [uncurry_apply_pair] at hloop
    have hfr2 := TcpLayerColdWalk.offer_frame mem s at_ _ _ _ hoff
    have heff2 : effNow s2 now = effNow s now := TcpLayerColdWalk.effNow_of_frame hfr2
    have hat0 : cycDist count.val at_.val at_.val = 0 := by unfold cycDist; simp
    -- After the round the walk goes on from `t`, one row further.
    have cont : ∀ (t : Tcp M Bf Rn Rw Ow) (seen1 at1 : Usize),
        seen1.val = seen.val + 1 → at1.val = at_.val + 1 →
        s.clock.val ≤ t.clock.val → effNow t now = effNow s now →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok count →
        (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
        (if at1 = count then
            Tcp.choose_rows_cold_loop mem t (TcpLayerStepClock.clockAt now) count 0#usize seen1
          else Tcp.choose_rows_cold_loop mem t (TcpLayerStepClock.clockAt now) count at1 seen1) =
          ok (none, s1) →
        (FullRing mem t → FullRing mem s1) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows at_ ∧
        (∀ j, j.val < count.val → count.val - seen.val ≤ cycDist count.val at_.val j.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
        (∀ j row, j.val < count.val → j ≠ at_ →
          cycDist count.val at_.val j.val < count.val - seen.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j = ok (some row) →
          ColdOwes mem s1 row ∧
          ((TcpEffect.TickRuns row (effNow s now) ∨
            ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r0) →
              (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
            ColdQuiet (effNow s now).val row)) := by
      intro t seen1 at1 hseen1v hat1v hclk heff hcntT hothT hl
      let nextAt : Usize := if at1 = count then 0#usize else at1
      have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
        dsimp [nextAt]; split
        · rename_i heq
          have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
          simp [h1]
        · rename_i hne1
          have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
          simp [h1, hat1v]
      have hstep : ∀ j, j.val < count.val → j ≠ at_ →
          cycDist count.val nextAt.val j.val + 1 = cycDist count.val at_.val j.val :=
        fun j hj hne => (cycDist_step_q count.val at_.val nextAt.val j.val hat' hj
          (fun hv => hne (UScalar.eq_of_val_eq hv)) hnv).2
      have hat_far : cycDist count.val nextAt.val at_.val = count.val - 1 := by
        unfold cycDist; rw [hnv]; split <;> (split <;> omega)
      obtain ⟨hnext_lt, huvT⟩ := unvisitedQuietWf_step mem lwE hlt hat' hseen1v hat1v hclk hothT huv
      have hl' : Tcp.choose_rows_cold_loop mem t (TcpLayerStepClock.clockAt now) count nextAt seen1 =
          ok (none, s1) := by
        dsimp [nextAt]; split at hl <;> (rename_i he; simp only [he, ↓reduceIte]; exact hl)
      obtain ⟨hfull, hout, hin⟩ := ih t s1 count nextAt seen1 (by omega) (fun _ => hnext_lt)
        (by rw [heff]; exact hfar) hcntT huvT hl'
      refine ⟨hfull, hout at_ hat' (by omega), fun j hj hd => ?_, fun j row hj hne hd hr => ?_⟩
      · have hne : j ≠ at_ := fun he => by subst he; omega
        have := hstep j hj hne
        rw [hout j hj (by omega), hothT j hne]
      · have := hstep j hj hne
        obtain ⟨how, quiet⟩ := hin j row hj (by omega) hr
        rw [heff] at quiet
        exact ⟨how, fun hnd => quiet (hnd.imp_right fun f r0 h0 => f r0 (by rw [← hothT j hne]; exact h0))⟩
    cases o0 with
    | none =>
      obtain ⟨hclk_ge, _, howed_len, _, _, _, hcnt2, hother2, _⟩ := offer_none_facts mem hRows s s2 at_ now hoff
      have howed_eq : s2.owed = s.owed := offer_none_owed mem hRows s s2 at_ now hoff
      obtain ⟨seen1, hs1, hloop⟩ := bind_ok_inv hloop
      obtain ⟨at1, ha1, hloop⟩ := bind_ok_inv hloop
      obtain ⟨hfull, hsame, hout, hin⟩ := cont s2 seen1 at1 (add_ok _ _ _ hs1) (add_ok _ _ _ ha1)
        hclk_ge heff2 (hcnt2.trans hcnt) hother2 hloop
      have hfull_s : FullRing mem s → FullRing mem s1 :=
        fun h => hfull (fullRing_of_owed mem howed_eq howed_len h)
      refine ⟨hfull_s, hout, fun j row hj hd hr => ?_⟩
      by_cases hje : j = at_
      · subst hje
        have hr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some row) :=
          hsame ▸ hr
        obtain ⟨o00, b00, hr00, hm00⟩ := hRows.1 s.rows j
        cases o00 with
        | none =>
          exfalso
          have hoff' := hoff
          simp only [TcpEffect.Tcp.offer_eq] at hoff'
          rw [hm00, bind_ok] at hoff'; simp only [uncurry_apply_pair] at hoff'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hoff')
          have hb : b00 none = s.rows := hRows.2.2.2 s.rows j b00 hm00
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (b00 none) j = _ at hr2
          rw [hb, hr00] at hr2
          cases ok_inj hr2
        | some r0 =>
          have hwf0 := huv j r0 hj (by rw [hat0]; omega) hr00
          obtain ⟨row', hrow', how', quiet⟩ :=
            offer_none_quiet mem hRows lwE s s2 j now r0 hr00 hwf0 hoff
          rw [hrow'] at hr2
          obtain rfl := Option.some.inj (ok_inj hr2)
          refine ⟨how'.imp_right fun ⟨hres, hcl, full⟩ => ⟨hres, hcl, hfull_s full⟩, fun hnd => ?_⟩
          have hnd0 : TcpEffect.TickRuns r0 (effNow s now) := by
            rcases hnd with hf | hi
            · by_contra hne
              exact offer_none_preserves_deferred mem hRows s s2 j now r0 row' hr00 hrow' hne hoff hf
            · exact Or.inl (hi r0 hr00)
          have hE : (effNow s now).val = max s.clock.val (Machines.callTime now) := by
            rw [effNow_val, Nat.max_comm]
          rw [hE] at hfar ⊢
          exact ⟨(quiet hnd0).1, (quiet hnd0).2 hfar⟩
      · exact hin j row hj hje hd hr
    | some len =>
      have hpr := (offer_some_facts mem hRows s s2 at_ (TcpLayerStepClock.clockAt now) len hoff).2.2
      cases hp : s2.prepared with
      | Nothing =>
        exfalso
        rcases hpr with h | ⟨h, _⟩ <;> rw [hp] at h <;> cases h
      | Row ridx =>
        simp only [hp] at hloop
        cases (Prod.mk.inj (ok_inj hloop)).1
      | Reset =>
        -- The row's abort reset went onto the ring, the ring had a free place, and the second
        -- offer of the round answers nothing (`ColdWalk.ResetRound`).
        simp only [hp] at hloop
        obtain ⟨o00, b00, hr00, hm00⟩ := hRows.1 s.rows at_
        cases o00 with
        | none =>
          exfalso
          have hoff' := hoff
          simp only [TcpEffect.Tcp.offer_eq] at hoff'
          rw [hm00, bind_ok] at hoff'; simp only [uncurry_apply_pair] at hoff'
          cases (Prod.mk.inj (ok_inj hoff')).1
        | some r =>
          have hq := huv at_ r hat' (by rw [hat0]; omega) hr00
          obtain ⟨r', hr', how', hnd', hwk', hack', hoth', hcnt', sl0, hsl0, hroom⟩ :=
            TcpLayerColdWalk.offer_moved_reset mem hRows lwE s s2 at_ now len r hr00 hq hfar hoff hp
          have heff2' : effNow ({ s2 with prepared := Prepared.Nothing } : Tcp M Bf Rn Rw Ow) now =
              effNow s now :=
            TcpLayerColdWalk.effNow_of_frame hfr2.nothing
          obtain ⟨back3, _, hoff3, hc3, hread3⟩ := TcpLayerColdWalk.offer_quiet mem hRows
            ({ s2 with prepared := Prepared.Nothing } : Tcp M Bf Rn Rw Ow) at_ now r' hr' how'
            (fun ha => by rw [heff2']; exact hnd' ha)
          rw [hoff3, bind_ok] at hloop; simp only [uncurry_apply_pair] at hloop
          let s3 : Tcp M Bf Rn Rw Ow :=
            { ({ s2 with prepared := Prepared.Nothing } : Tcp M Bf Rn Rw Ow) with rows := back3 (some r') }
          obtain ⟨seen1, hs1, hloop⟩ := bind_ok_inv hloop
          obtain ⟨at1, ha1, hloop⟩ := bind_ok_inv hloop
          obtain ⟨_, hsame, hout, hin⟩ := cont s3 seen1 at1 (add_ok _ _ _ hs1) (add_ok _ _ _ ha1)
            hfr2.clock_ge heff2' (hc3.trans (hcnt'.trans hcnt))
            (fun j hj => (hread3 j).trans (hoth' j hj)) hloop
          refine ⟨fun ⟨sl, hsl, hle⟩ => ?_, hout, fun j row hj hd hr => ?_⟩
          · exfalso
            rw [hsl0] at hsl
            obtain rfl := ok_inj hsl
            omega
          · by_cases hje : j = at_
            · subst hje
              have hr3 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s3.rows j =
                  ok (some row) := hsame ▸ hr
              rw [show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s3.rows j = ok (some r')
                from (hread3 j).trans hr'] at hr3
              obtain rfl := Option.some.inj (ok_inj hr3)
              refine ⟨Or.inl how', fun _ => ⟨fun hlt => ?_, hack'⟩⟩
              by_cases hw : r'.incarnation.timers.wake.val < seq.FAR.val
              · exact hwk' hw
              · omega
            · exact hin j row hj hje hd hr

end ColdWalk
end TcpLayerTopTimersQuiet
