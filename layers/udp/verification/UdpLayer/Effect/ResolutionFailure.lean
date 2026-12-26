import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_failed_v6_loop
import UdpLayer.Inv.Sim
import Library

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A failure notice marks only sockets waiting on the reported resolution. -/
def markResolutionFailed (hop : U128) (sock : Socket M P) : Socket M P :=
  { sock with wait_v6 := match sock.wait_v6 with
    | .Resolving waiting => if waiting = hop then .Failed else .Resolving waiting
    | .None => .None
    | .Failed => .Failed }

/-- A failed row after the callback either already owed a report or was
waiting on this exact resolution identifier. -/
theorem markResolutionFailed_eq_failed {hop : U128} {sock : Socket M P} :
    (markResolutionFailed hop sock).wait_v6 = .Failed ↔
      sock.wait_v6 = .Failed ∨ sock.wait_v6 = .Resolving hop := by
  cases wait : sock.wait_v6 with
  | None | Failed => simp [markResolutionFailed, wait]
  | Resolving waiting =>
    by_cases matched : waiting = hop <;> simp [markResolutionFailed, wait, matched]

private abbrev markLoop :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6_loop mem

private theorem markRowsLoop (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hop : U128) (count : Usize) :
    ∀ (remaining : Nat) (at_ : Usize) (before : R),
      count.val - at_.val = remaining →
      ∃ after, markLoop mem before hop count at_ = ok after ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after =
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before ∧
        ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
          if at_.val ≤ i.val ∧ i.val < count.val then
            (do
              let row ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i
              ok (row.map (markResolutionFailed hop)))
          else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i := by
  intro remaining
  induction remaining with
  | zero =>
    intro at_ before done
    have stop : ¬ at_ < count := by scalar_tac
    refine ⟨before, ?_, rfl, fun i => ?_⟩
    · unfold markLoop
      rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6_loop.eq_1,
        ite_eq_right stop]
    · rw [ite_eq_right (by omega)]
  | succ remaining ih =>
    intro at_ before left
    have inside : at_ < count := by scalar_tac
    obtain ⟨index, increment, indexValue⟩ := Library.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨row, back, access⟩ := rows.law.agree before at_
    have writeCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count
        (back (row.map (markResolutionFailed hop))) =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before := by
      cases row with
      | none => rw [Option.map_none, rows.none_back before at_ back access.row_mut]
      | some sock => exact (rows.law.write before at_ sock back access.row_mut _).count
    have writeRows : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row
        (back (row.map (markResolutionFailed hop))) i =
        if i = at_ then ok (row.map (markResolutionFailed hop))
        else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i := by
      intro i
      cases row with
      | none =>
        rw [Option.map_none, rows.none_back before at_ back access.row_mut]
        split
        · subst i; exact access.row
        · rfl
      | some sock => exact (rows.law.write before at_ sock back access.row_mut _).rows i
    obtain ⟨after, tail, tailCount, tailRows⟩ :=
      ih index (back (row.map (markResolutionFailed hop))) (by scalar_tac)
    refine ⟨after, ?_, tailCount.trans writeCount, ?_⟩
    · unfold markLoop at *
      rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6_loop.eq_1,
        ite_eq_left inside, access.row_mut, Std.bind_ok, Std.uncurry_apply_pair]
      cases row with
      | none => simpa only [Option.map_none, increment, Std.bind_ok] using tail
      | some sock =>
        cases wait : sock.wait_v6 with
        | None | Failed =>
          simp only [wait, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, increment]
          simpa only [Option.map_some, markResolutionFailed, wait] using tail
        | Resolving waiting =>
          by_cases same : waiting = hop
          · simp only [wait, Std.bind_ok, Std.uncurry_apply_pair, same, ↓reduceIte, increment]
            simpa only [Option.map_some, markResolutionFailed, wait, same, ↓reduceIte] using tail
          · simp only [wait, Std.bind_ok, Std.uncurry_apply_pair, same, Bool.false_eq_true, ↓reduceIte, increment]
            simpa only [Option.map_some, markResolutionFailed, wait, same, ↓reduceIte] using tail
    · intro i
      rw [tailRows, writeRows]
      by_cases same : i = at_
      · subst i
        have notYet : ¬ (index.val ≤ at_.val ∧ at_.val < count.val) := by scalar_tac
        have current : at_.val ≤ at_.val ∧ at_.val < count.val := ⟨le_rfl, inside⟩
        rw [ite_eq_right notYet, ite_eq_left rfl, ite_eq_left current, access.row, Std.bind_ok]
      · have distinct : i.val ≠ at_.val := fun equal => same (UScalar.eq_of_val_eq equal)
        have within : (index.val ≤ i.val ∧ i.val < count.val) ↔
            (at_.val ≤ i.val ∧ i.val < count.val) := by scalar_tac
        rw [ite_eq_right same]
        by_cases present : index.val ≤ i.val ∧ i.val < count.val
        · rw [ite_eq_left present, ite_eq_left (within.mp present)]
        · rw [ite_eq_right present, ite_eq_right (fun bound => present (within.mpr bound))]

/-- The native scan preserves the row count and rewrites just the wait field
of each socket whose resolution identifier matches the notice. -/
theorem failed_resolution_rows (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hop : U128) (count : Usize) (before : R) :
    ∃ after, markLoop mem before hop count 0#usize = ok after ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before ∧
      ∀ i, i.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
          (do
            let row ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i
            ok (row.map (markResolutionFailed hop))) := by
  obtain ⟨after, run, size, read⟩ := markRowsLoop mem rows hop count count.val 0#usize before (by simp)
  exact ⟨after, run, size, fun i inside => by simpa [inside] using read i⟩

/-- The failure callback first marks the matching waiters. It then refills the
report slot from the resulting rows. -/
theorem failed_resolution_effect (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : Udp X M P R AD) (now : U64) (hop : U128) (count : Usize)
    (size : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count) :
    ∃ after,
      (∀ i, i.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
          (do
            let row ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i
            ok (row.map (markResolutionFailed hop)))) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = ok count ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now hop =
        Udp.queue_failed_v6 mem { s with rows := after } := by
  obtain ⟨after, run, preserved, read⟩ := failed_resolution_rows mem rows hop count s.rows
  refine ⟨after, read, preserved.trans size, ?_⟩
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
  unfold markLoop at run
  rw [size, Std.bind_ok, run, Std.bind_ok]

/-- Every run of the failure callback refills the report slot, from rows it marked. -/
theorem failed_v6_run {s s' : Udp X M P R AD} {now : U64} {hop : U128}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now hop = ok s') :
    ∃ rows, Udp.queue_failed_v6 mem { s with rows } = ok s' := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨rows, _, run⟩ := Library.bind_ok_inv run
  exact ⟨rows, run⟩

end UdpLayerSim
