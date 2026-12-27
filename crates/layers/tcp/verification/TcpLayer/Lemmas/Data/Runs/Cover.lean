import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Assemble.AddAt

/-! # The run `add_at` answers covers the added range (`TcpLayerTopDataRunsCover`)

`assemble.add_at` answers the index of the run it inserted the range as, or merged the range
into; that run covers the range (`assemble_add_at_cover`). It answers no index for a nonempty
range only when the table is full, so a table with room always takes the range
(`runs_add_at_cover`). `hold_early` reads the index as `early_last`, the run of the first SACK
block (RFC 2018 section 4). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataRunsCover

open TcpLayerAcceptable (ok_of_spec)
open TcpLayerSackInv (SliceRunsOk RunsInv runsInv_to_sliceRunsOk)
open TcpLayerTopDataRunsMem (first_from_mem_spec merge_from_mem_spec insert_mem_spec)

/-- `assemble.add_at`: the run at the index it answers covers the range, and no index keeps
the count and, for a nonempty range, means a full table and no octet of the range already held. -/
theorem assemble_add_at_cover (s : Slice assemble.Run) (len : Usize) (start stop : U64)
    (lo hi : Nat) (hok : SliceRunsOk s.val len.val lo hi) (hlo : lo ≤ start.val) :
    ∃ at_ left s1, assemble.add_at s len start stop = ok ((at_, left), s1) ∧
      s1.val.length = s.val.length ∧
      (∀ idx, at_ = some idx → idx.val < left.val ∧ ∃ run, s1.val[idx.val]? = some run ∧
        run.start.val ≤ start.val ∧ stop.val ≤ run.«end».val) ∧
      (at_ = none → left = len ∧ (start.val < stop.val → s.val.length ≤ len.val ∧
        ∀ q, start.val ≤ q → q < stop.val →
          ¬ TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf s len) q)) := by
  by_cases hge : start ≥ stop
  · have : stop.val ≤ start.val := hge
    refine ⟨none, len, s, (TcpEffect.add_at_effect s len start stop ((none, len), s)).mpr (.empty hge),
      rfl, ?_, ?_⟩
    · intro _ h
      cases h
    · intro _
      exact ⟨rfl, fun hlt => by omega⟩
  obtain ⟨i, hi_eq, hi_le, hprev, hge_i⟩ := first_from_mem_spec s len start hok.le_len
  have inserted : ∀ j : Usize, j.val ≤ len.val →
      (∀ q, start.val ≤ q → q < stop.val →
        ¬ TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf s len) q) →
      ∃ at_ left s1, assemble.insert s len j start stop = ok ((at_, left), s1) ∧
        s1.val.length = s.val.length ∧
        (∀ idx, at_ = some idx → idx.val < left.val ∧ ∃ run, s1.val[idx.val]? = some run ∧
          run.start.val ≤ start.val ∧ stop.val ≤ run.«end».val) ∧
        (at_ = none → left = len ∧ (start.val < stop.val → s.val.length ≤ len.val ∧
          ∀ q, start.val ≤ q → q < stop.val →
            ¬ TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf s len) q)) := by
    intro j hj hnot
    obtain ⟨at_, left, s1, hins, hlen1, hnone, hsome⟩ := insert_mem_spec s len j start stop hok.le_len hj
    refine ⟨at_, left, s1, hins, hlen1, fun idx hidx => ?_,
      fun hn => ⟨(hnone hn).1, fun _ => ⟨(hnone hn).2.2, hnot⟩⟩⟩
    obtain ⟨hleft, -, -, hidx_eq, hj1, hrun⟩ := hsome idx hidx
    refine ⟨by rw [hidx_eq]; omega, { start, «end» := stop }, ?_, Nat.le_refl _, Nat.le_refl _⟩
    rw [hidx_eq, List.getElem?_eq_getElem hj1, hrun]
  by_cases hieq : i = len
  · obtain ⟨at_, left, s1, hins, hlen1, hsome, hnone⟩ := inserted len (Nat.le_refl _) (fun q hq1 _ hmem => by
      rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hok.le_len] at hmem
      obtain ⟨k, hk_lt, -, hke⟩ := hmem
      have hkl : k < s.val.length := Nat.lt_of_lt_of_le hk_lt hok.le_len
      have := hprev k (by rw [hieq]; exact hk_lt) hkl
      omega)
    have hins' : assemble.insert s len i start stop = ok ((at_, left), s1) := by simpa [hieq] using hins
    exact ⟨at_, left, s1,
      (TcpEffect.add_at_effect s len start stop ((at_, left), s1)).mpr (.append hge hi_eq hieq hins'),
      hlen1, hsome, hnone⟩
  · have hi_lt : i.val < len.val := by
      have : i.val ≠ len.val := fun h => hieq (UScalar.eq_of_val_eq h); omega
    have hil : i.val < s.val.length := Nat.lt_of_lt_of_le hi_lt hok.le_len
    obtain ⟨run_i, hrun_i, hrun_iv⟩ := ok_of_spec (Slice.index_usize_spec s i hil)
    have hrun_eq : s.val[i.val]'hil = run_i := by simpa using hrun_iv.symm
    by_cases hlt_s : stop < run_i.start
    · have hlt_sv : stop.val < run_i.start.val := hlt_s
      obtain ⟨at_, left, s1, hins, hlen1, hsome, hnone⟩ := inserted i hi_le (fun q hq1 hq2 hmem => by
        rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hok.le_len] at hmem
        obtain ⟨k, hk_lt, hks, hke⟩ := hmem
        have hkl : k < s.val.length := Nat.lt_of_lt_of_le hk_lt hok.le_len
        by_cases hki : k < i.val
        · have := hprev k hki hkl; omega
        · have hmono := TcpLayerTopDataRunsMem.sliceRunsOk_start_mono hok (by omega : i.val ≤ k) hk_lt
          rw [hrun_eq] at hmono; omega)
      exact ⟨at_, left, s1,
        (TcpEffect.add_at_effect s len start stop ((at_, left), s1)).mpr
          (.before hge hi_eq hieq hrun_i hlt_s hins),
        hlen1, hsome, hnone⟩
    · have finish : ∀ (s_in : Slice assemble.Run) (st_new : U64),
          s_in.val.length = s.val.length → SliceRunsOk s_in.val len.val lo hi →
          st_new.val ≤ start.val →
          (∀ h : i.val < s_in.val.length, (s_in.val[i.val]'h).start = st_new) →
          ∃ hi1 left rows1 r1 back1,
            assemble.merge_from s_in len i stop = ok ((hi1, left), rows1) ∧
            Slice.index_mut_usize rows1 i = ok (r1, back1) ∧
            (back1 { r1 with «end» := hi1 }).val.length = s.val.length ∧ i.val < left.val ∧
            ∃ run, (back1 { r1 with «end» := hi1 }).val[i.val]? = some run ∧
              run.start.val ≤ start.val ∧ stop.val ≤ run.«end».val := by
        intro s_in st_new hlen_in hok_in hst hstart
        obtain ⟨hi1, left, rows1, hm, hilt, -, hlen_r1, hstop_hi, -, hlow1, -⟩ :=
          merge_from_mem_spec s_in len i stop lo hi hok_in hi_lt
        have hil_r1 : i.val < rows1.val.length := by omega
        obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Slice.index_usize_spec rows1 i hil_r1)
        have hr1_start : r1.start = st_new := by
          have h1 : rows1.val[i.val]'hil_r1 = r1 := by simpa using hr1v.symm
          rw [← h1, hlow1 i.val (Nat.le_refl _) hil_r1 (by omega)]
          exact hstart _
        have hmut1 : Slice.index_mut_usize rows1 i = ok (r1, Slice.set rows1 i) := by
          unfold Slice.index_mut_usize; simp only [hr1, bind_tc_ok]
        refine ⟨hi1, left, rows1, r1, Slice.set rows1 i, hm, hmut1,
          by simp only [Slice.set_val_eq, List.length_set]; omega, hilt,
          { r1 with «end» := hi1 }, by simp [Slice.set_val_eq, hil_r1], ?_, hstop_hi⟩
        show r1.start.val ≤ start.val
        rw [hr1_start]
        exact hst
      by_cases hst_lt : start < run_i.start
      · have hst_ltv : start.val < run_i.start.val := hst_lt
        have hmut0 : Slice.index_mut_usize s i = ok (run_i, Slice.set s i) := by
          unfold Slice.index_mut_usize; simp only [hrun_i, bind_tc_ok]
        set s1 := Slice.set s i { run_i with start := start }
        have hlen_s1 : s1.val.length = s.val.length := by simp [s1, Slice.set_val_eq]
        have hok1 : SliceRunsOk s1.val len.val lo hi := by
          refine ⟨by rw [hlen_s1]; exact hok.le_len, ?_, ?_⟩
          · intro k hk
            by_cases hki : k = i.val
            · subst hki; simp only [s1, Slice.set_val_eq, List.getElem_set_self]
              have hb := hok.bounds i.val hi_lt; rw [hrun_eq] at hb
              exact ⟨hlo, by omega, hb.2.2⟩
            · simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
              exact hok.bounds k hk
          · intro k hk
            by_cases hki1 : k + 1 = i.val
            · simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k), hki1,
                List.getElem_set_self]
              exact hprev k (by omega) (by omega)
            · by_cases hki : k = i.val
              · subst hki
                simp only [s1, Slice.set_val_eq, List.getElem_set_self,
                  List.getElem_set_ne (by omega : i.val ≠ i.val + 1)]
                simpa [hrun_eq] using hok.apart i.val hk
              · simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k),
                  List.getElem_set_ne (by omega : i.val ≠ k + 1)]
                exact hok.apart k hk
        obtain ⟨hi1, left, rows1, r1, back1, hm, hmut1, hlen_out, hcov⟩ :=
          finish s1 start hlen_s1 hok1 (Nat.le_refl _) (fun _ => by simp [s1, Slice.set_val_eq])
        exact ⟨some i, left, back1 { r1 with «end» := hi1 },
          (TcpEffect.add_at_effect s len start stop _).mpr
            (.extendLeft hge hi_eq hieq hrun_i hlt_s hst_lt hmut0 hm hmut1),
          hlen_out, fun idx hidx => by cases hidx; exact hcov, fun h => by cases h⟩
      · have hst_gev : run_i.start.val ≤ start.val := by
          have : ¬ start.val < run_i.start.val := hst_lt; omega
        obtain ⟨hi1, left, rows1, r1, back1, hm, hmut1, hlen_out, hcov⟩ :=
          finish s run_i.start rfl hok hst_gev (fun _ => by rw [hrun_eq])
        exact ⟨some i, left, back1 { r1 with «end» := hi1 },
          (TcpEffect.add_at_effect s len start stop _).mpr
            (.merge hge hi_eq hieq hrun_i hlt_s hst_lt hm hmut1),
          hlen_out, fun idx hidx => by cases hidx; exact hcov, fun h => by cases h⟩

/-- `assemble.Runs.add_at`: the run at the index it answers covers the range, and no index
keeps the count and, for a nonempty range, means a full table and no octet of the range already
held. -/
theorem runs_add_at_cover {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) :
    ∃ at_ r', assemble.Runs.add_at eR eM r start stop = ok (at_, r') ∧
      (∀ idx, at_ = some idx → idx.val < r'.len.val ∧
        ∃ run, (lw.view r'.rows).val[idx.val]? = some run ∧
          run.start.val ≤ start.val ∧ stop.val ≤ run.«end».val) ∧
      (at_ = none → r'.len = r.len ∧
        (start.val < stop.val → (lw.view r.rows).val.length ≤ r.len.val ∧
          ∀ q, start.val ≤ q → q < stop.val →
            ¬ TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf (lw.view r.rows) r.len) q)) := by
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  obtain ⟨at_, left, s1, hadd, hlen1, hcov, hnone⟩ :=
    assemble_add_at_cover (lw.view r.rows) r.len start stop lo hi (runsInv_to_sliceRunsOk hinv)
      hlo
  have hv : lw.view (back s1) = s1 := hback s1 hlen1
  have run := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop hmut hadd
  dsimp only at run
  refine ⟨at_, _, run, fun idx hidx => ?_, fun hn => ?_⟩
  · dsimp only
    rw [hv]
    exact hcov idx hidx
  · dsimp only
    exact hnone hn

end TcpLayerTopDataRunsCover
