import TcpLayer.Effect.Tcp.ChosenOwed
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Inv.TopInv.OfFrame

/-! # What a `pull` that finds nothing changes

`pull_nothing_frame`: TCP's `pull` answering `Nothing` steps the clock to
`now` at most, clears the pending marks of rows that
hold no report, and keeps the owed ring, the deferral marks and every
row's `owes`, `reset` and connection (`Tcp::pull`, `Tcp::pull_report`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- **A `pull` that finds nothing** keeps all `Tcp::earliest` reads but the clock,
which moves to `now` at most. -/
theorem pull_nothing_frame
    (hR : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (h : (tcpTakes mem).pull s now = ok (.Nothing, s')) :
    s.clock.val ≤ s'.clock.val ∧ s'.clock.val ≤ max s.clock.val (callTime now) ∧
    s'.owed = s.owed ∧ s'.owed_len = s.owed_len ∧
    TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s ∧ s'.deferred_mask = s.deferred_mask ∧
    s'.deferred_at = s.deferred_at ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok count ∧
    ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some row) →
      ∃ row0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row0) ∧
        row.owes = row0.owes ∧ row.reset = row0.reset ∧ row.incarnation = row0.incarnation := by
  have spec := TcpLayerTopClosePull.takes_pull_spec mem s now
  change (tcpTakes mem).pull s now = _ at spec
  rw [spec] at h
  split at h
  · have hca := TcpLayerStepClock.clockAt_val now
    obtain ⟨st, hst, hclk, hclk', hrows, ho, hol, hchosen, hdm, hda⟩ : ∃ st : Tcp M Bf Rn Rw Ow,
        (if s.clock.val < (TcpLayerStepClock.clockAt now).val then
          { s with clock := TcpLayerStepClock.clockAt now } else s) = st ∧
        s.clock.val ≤ st.clock.val ∧ st.clock.val ≤ max s.clock.val (callTime now) ∧
        st.rows = s.rows ∧ st.owed = s.owed ∧ st.owed_len = s.owed_len ∧
        TcpEffect.chosenOwed st = TcpEffect.chosenOwed s ∧
        st.deferred_mask = s.deferred_mask ∧ st.deferred_at = s.deferred_at := by
      refine ⟨_, rfl, ?_⟩
      split
      · refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> simp only <;> omega
      · refine ⟨le_refl _, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩; omega
    rw [hst] at h
    obtain ⟨p', t, b', e', out⟩ := TcpLayerTopClosePull.pull_report_spec mem hR st count
      (by rw [hrows]; exact hcnt)
    rw [e'] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases out with ⟨-, -, hsk⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩
    · refine ⟨hclk, hclk', ho, hol, hchosen, hdm, hda, ?_, ?_⟩
      · exact hsk.1.trans (by rw [hrows]; exact hcnt)
      · intro j row hj hr
        obtain ⟨o, ho', _, hskim⟩ := (hsk.2 j).1 (Nat.zero_le _) hj
        rw [hrows] at ho'
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some row) at hr
        rw [hskim] at hr
        cases o with
        | none => simp [TcpLayerTopClosePull.skim] at hr
        | some row0 =>
          refine ⟨row0, ho', ?_⟩
          simp only [TcpLayerTopClosePull.skim] at hr
          split_ifs at hr <;>
            (simp only [ok.injEq, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl, rfl⟩)
    · cases hp
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨least, most⟩ := TcpLayerTopClosePull.quietClock_between s now
    refine ⟨least, most, rfl, rfl, rfl, rfl, rfl, hcnt, ?_⟩
    intro j row _ hr
    exact ⟨row, hr, rfl, rfl, rfl⟩

#print axioms pull_nothing_frame

end TcpLayerNoHangs
