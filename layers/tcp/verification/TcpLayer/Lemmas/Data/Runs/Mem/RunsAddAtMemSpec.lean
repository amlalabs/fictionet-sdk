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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.MergeFrom
import TcpLayer.Effect.Assemble.AddAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-- A scan that starts below a backed FIN and stops without reaching it
leaves a run ending at that same FIN. -/
theorem assemble_runs_retains_fin_before_gap {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) {r remaining : assemble.Runs E}
    {next fin joined : U64} {lo hi : Nat} (inv : RunsInv lw r lo hi)
    (backed : ∃ run ∈ boardOf (lw.view r.rows) r.len, run.2 = fin.val)
    (before : next.val ≤ fin.val) (notFinished : joined ≠ fin)
    (run : assemble.Runs.reached eR eM r next = ok (joined, remaining)) :
    joined.val < fin.val ∧ ∃ held ∈ boardOf (lw.view remaining.rows) remaining.len,
      held.2 = fin.val := by
  obtain ⟨backing, member, endAt⟩ := backed
  have within := (inv.within backing member).2
  have inWindow : next.val ≤ hi := by omega
  obtain ⟨actual, rest, scanned, _, _, _, _, consumed, _, retained⟩ :=
    assemble_runs_reached_mem_spec lw r next lo hi inv inWindow
  rw [run] at scanned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj scanned)
  have boundary : ¬ inBoard (boardOf (lw.view r.rows) r.len) fin.val := by
    rw [← endAt]
    exact run_end_not_inBoard inv.apart member
  have noCross : joined.val ≤ fin.val := by
    by_contra past
    exact boundary (consumed fin.val before (by omega))
  have distinct : joined.val ≠ fin.val :=
    fun equal => notFinished (UScalar.eq_of_val_eq equal)
  have stopped : joined.val < fin.val := Nat.lt_of_le_of_ne noCross distinct
  have nonempty : backing.1 < backing.2 := by
    generalize board : boardOf (lw.view r.rows) r.len = table
    rw [board] at member
    have apart := inv.apart
    rw [board] at apart
    cases table with
    | nil => cases member
    | cons first rest => exact (apart_head_start apart member).2
  have lastByte : inBoard (boardOf (lw.view r.rows) r.len) (fin.val - 1) :=
    ⟨backing, member, by omega, by omega⟩
  obtain ⟨held, retainedRun, left, right⟩ :=
    (retained (fin.val - 1)).mpr ⟨lastByte, by omega⟩
  have noLater : held.2 ≤ fin.val := by
    by_contra past
    exact boundary ((retained fin.val).mp ⟨held, retainedRun, by omega, by omega⟩).1
  exact ⟨stopped, held, retainedRun, by omega⟩

#print axioms assemble_runs_retains_fin_before_gap

/-- The run scan cannot reach a stored FIN when it starts before the
backing run. The final cursor stays before that run and the FIN remains
backed by the returned run table. -/
theorem assemble_runs_stops_before_backed_fin {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) {r remaining : assemble.Runs E}
    {next fin joined : U64} {lo hi : Nat} {backing : Nat × Nat} (inv : RunsInv lw r lo hi)
    (member : backing ∈ boardOf (lw.view r.rows) r.len) (finish : backing.2 = fin.val)
    (before : next.val < backing.1)
    (scan : assemble.Runs.reached eR eM r next = ok (joined, remaining)) :
    joined.val < backing.1 ∧ joined.val < fin.val ∧
    ∃ held ∈ boardOf (lw.view remaining.rows) remaining.len, held.2 = fin.val := by
  have size : backing.1 < backing.2 := by
    generalize table : boardOf (lw.view r.rows) r.len = board at member
    have apart := inv.apart
    rw [table] at apart
    cases board with
    | nil => cases member
    | cons first rest => exact (apart_head_start apart member).2
  have bound := (inv.within backing member).2
  obtain ⟨actual, rest, reached, _, _, _, _, consumed, _, _⟩ :=
    assemble_runs_reached_mem_spec lw r next lo hi inv (by omega)
  rw [scan] at reached
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj reached)
  have outside : ¬ inBoard (boardOf (lw.view r.rows) r.len) (backing.1 - 1) :=
    run_start_preceded_by_gap inv.apart member (by omega)
  have stops : joined.val < backing.1 := by
    by_contra continues
    exact outside (consumed _ (by omega) (by omega))
  have distinct : joined ≠ fin := by
    intro same
    have value := congrArg UScalar.val same
    omega
  exact ⟨stops, assemble_runs_retains_fin_before_gap lw inv ⟨backing, member, finish⟩
    (by omega) distinct scan⟩

#print axioms assemble_runs_stops_before_backed_fin

theorem merge_from_mem_spec (rows : Slice assemble.Run) (len i : Usize) (stop : U64) (lo hi : Nat)
    (hok : SliceRunsOk rows.val len.val lo hi) (hi_lt : i.val < len.val) :
    ∃ hi_out left rows', assemble.merge_from rows len i stop = ok ((hi_out, left), rows') ∧
      i.val < left.val ∧ left.val ≤ len.val ∧ rows'.val.length = rows.val.length ∧
      stop.val ≤ hi_out.val ∧
      (rows.val[i.val]'(Nat.lt_of_lt_of_le hi_lt hok.le_len)).«end».val ≤ hi_out.val ∧
      (∀ k, k ≤ i.val → ∀ (hl' : k < rows'.val.length) (hl : k < rows.val.length),
        rows'.val[k]'hl' = rows.val[k]'hl) ∧
      (∀ p, (rows.val[i.val]'(Nat.lt_of_lt_of_le hi_lt hok.le_len)).start.val ≤ p → p < hi_out.val →
        p < stop.val ∨ inBoard (boardOf rows len) p) ∧
      (∀ k, i.val < k → k < len.val - (left.val - (i.val + 1)) →
        ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val ≤ hi_out.val) ∧
      (∀ k, i.val < k → k < left.val →
        ∀ (hl' : k < rows'.val.length) (hl : k + (len.val - left.val) < rows.val.length),
          rows'.val[k]'hl' = rows.val[k + (len.val - left.val)]'hl) := by
  have hcap : rows.val.length ≤ Usize.max := Slice.length_ineq rows
  have h1v : (1#usize).val = 1 := rfl
  have hil : i.val < rows.val.length := Nat.lt_of_lt_of_le hi_lt hok.le_len
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rows i hil)
  have hreq : rows.val[i.val]'hil = r := by simpa using hrv.symm
  obtain ⟨hi0, hhi0, hhi0v⟩ := TcpEffect.max64_exists stop r.«end»
  obtain ⟨j0, hj0, hj0v⟩ := ok_of_spec
    (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
  have hloop : ∀ (fuel : Nat) (hi_cur : U64) (gone j : Usize),
      j.val ≤ len.val → i.val + 1 + gone.val ≤ j.val → len.val - j.val ≤ fuel →
      stop.val ≤ hi_cur.val → r.«end».val ≤ hi_cur.val →
      (∀ p, r.start.val ≤ p → p < hi_cur.val → p < stop.val ∨ inBoard (boardOf rows len) p) →
      (∀ k, i.val < k → k < i.val + 1 + gone.val → ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val ≤ hi_cur.val) →
      (∀ k, i.val + 1 + gone.val ≤ k → k < j.val → ∀ (hl : k < rows.val.length), hi_cur.val < (rows.val[k]'hl).start.val) →
      ∃ hi' gone', TcpEffect.MergeFromLoopRun rows len j (hi_cur, gone) (hi', gone') ∧
        i.val + 1 + gone'.val ≤ len.val ∧
        hi_cur.val ≤ hi'.val ∧
        (∀ p, r.start.val ≤ p → p < hi'.val → p < stop.val ∨ inBoard (boardOf rows len) p) ∧
        (∀ k, i.val < k → k < i.val + 1 + gone'.val → ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val ≤ hi'.val) := by
    intro fuel
    induction fuel with
    | zero =>
      intro hi_cur gone j hj hgone hfuel _ _ hcov hless _
      have hge : ¬ (j < len) := fun hlt => by have : j.val < len.val := hlt; omega
      exact ⟨hi_cur, gone, .done hge, by omega, Nat.le_refl _, hcov, hless⟩
    | succ fuel ih =>
      intro hi_cur gone j hj hgone hfuel hstop hre hcov hless hmore
      by_cases hlt : j < len
      · have hltv : j.val < len.val := hlt
        have hjl : j.val < rows.val.length := Nat.lt_of_lt_of_le hltv hok.le_len
        obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec rows j hjl)
        have hrun_eq : rows.val[j.val]'hjl = run := by simpa using hrunv.symm
        obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec
          (UScalar.add_spec (x := j) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
        by_cases hle : run.start <= hi_cur
        · have hlev : run.start.val ≤ hi_cur.val := hle
          -- Note: since `rows` is strictly increasing and `hmore` says every `k` in `[i+1+gone, j)` has `start > hi_cur`,
          -- we must have `i + 1 + gone = j`!
          have hjeq : i.val + 1 + gone.val = j.val := by
            by_contra hne
            have hlt_k : i.val + 1 + gone.val < j.val := by omega
            have h1 := hmore (i.val + 1 + gone.val) (Nat.le_refl _) hlt_k (by have := hok.le_len; omega)
            have h2 := sliceRunsOk_start_mono hok (Nat.le_of_lt hlt_k) hltv
            rw [hrun_eq] at h2; omega
          let hi2 : U64 := if run.«end» > hi_cur then run.«end» else hi_cur
          have hhi2v : hi2.val = max hi_cur.val run.«end».val := by
            dsimp only [hi2]; by_cases h : run.«end» > hi_cur
            · have : hi_cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
            · have : ¬ hi_cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
          obtain ⟨gone2, hgone2, hgone2v⟩ := ok_of_spec
            (UScalar.add_spec (x := gone) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
          have hcov2 : ∀ p, r.start.val ≤ p → p < hi2.val → p < stop.val ∨ inBoard (boardOf rows len) p := by
            intro p hp1 hp2
            by_cases hpc : p < hi_cur.val
            · exact hcov p hp1 hpc
            · right; rw [inBoard_iff_slice_idx hok.le_len]
              exact ⟨j.val, hltv, by rw [hrun_eq]; omega, by rw [hrun_eq]; omega⟩
          have hless2 : ∀ k, i.val < k → k < i.val + 1 + gone2.val → ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val ≤ hi2.val := by
            intro k hk1 hk2 hl
            by_cases hkj : k < j.val
            · have := hless k hk1 (by omega) hl; omega
            · have hkeq : k = j.val := by omega
              subst hkeq; rw [hrun_eq]; omega
          obtain ⟨hi', gone', hlp, hg', hge', hcov', hless'⟩ :=
            ih hi2 gone2 j1 (by omega) (by omega) (by omega) (by omega) (by omega) hcov2 hless2 (fun _ h1 h2 _ => by omega)
          exact ⟨hi', gone', .step hlt (.absorb hrun hle hgone2) hj1 hlp, hg', by omega, hcov', hless'⟩
        · have hgtv : hi_cur.val < run.start.val := by have : ¬ run.start.val ≤ hi_cur.val := hle; omega
          have hmore2 : ∀ k, i.val + 1 + gone.val ≤ k → k < j1.val → ∀ (hl : k < rows.val.length), hi_cur.val < (rows.val[k]'hl).start.val := by
            intro k hk1 hk2 hl
            by_cases hkj : k < j.val
            · exact hmore k hk1 hkj hl
            · have hkeq : k = j.val := by omega
              subst hkeq; rw [hrun_eq]; exact hgtv
          obtain ⟨hi', gone', hlp, hg', hge', hcov', hless'⟩ :=
            ih hi_cur gone j1 (by omega) (by omega) (by omega) hstop hre hcov hless hmore2
          exact ⟨hi', gone', .step hlt (.keep hrun hle) hj1 hlp, hg', hge', hcov', hless'⟩
      · exact ⟨hi_cur, gone, .done hlt, by omega, Nat.le_refl _, hcov, hless⟩
  have h0v : (0#usize).val = 0 := rfl
  have hcov0 : ∀ p, r.start.val ≤ p → p < hi0.val → p < stop.val ∨ inBoard (boardOf rows len) p := by
    intro p hp1 hp2
    by_cases hps : p < stop.val
    · exact Or.inl hps
    · right; rw [inBoard_iff_slice_idx hok.le_len]
      exact ⟨i.val, hi_lt, by rw [hreq]; exact hp1, by rw [hreq]; omega⟩
  obtain ⟨hi1, gone, hlp, hgone_le, hge0, hcov1, hless1⟩ :=
    hloop (len.val - j0.val) hi0 0#usize j0 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega)
      hcov0 (fun _ h1 h2 _ => by omega) (fun _ h1 h2 _ => by omega)
  obtain ⟨left, rows1, hrem, hleftv, hlen1, hlow, hhigh⟩ :=
    remove_shift_spec rows len j0 gone hok.le_len (by omega)
  have hgone_eq : len.val - left.val = gone.val := by omega
  refine ⟨hi1, left, rows1,
    (TcpEffect.merge_from_effect rows len i stop ((hi1, left), rows1)).mpr
      (.mk hr hhi0 hj0 hlp hrem),
    by omega, by omega, hlen1, by omega, by rw [hreq]; omega,
    fun k hk hl' hl => hlow k (by omega) hl' hl,
    fun p hp1 hp2 => hcov1 p (by rw [← hreq]; exact hp1) hp2,
    fun k hk1 hk2 hl => hless1 k hk1 (by omega) hl,
    fun k hk1 hk2 hl' hl => by simpa [hgone_eq] using hhigh k (by omega) hk2 hl' (by omega)⟩

theorem runs_add_at_mem_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ at_ r', assemble.Runs.add_at eR eM r start stop = ok (at_, r') ∧
      RunsInv lw r' lo hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length ∧
      (at_ = none → boardOf (lw.view r'.rows) r'.len = boardOf (lw.view r.rows) r.len) ∧
      (∀ idx, at_ = some idx →
        ∀ p, inBoard (boardOf (lw.view r'.rows) r'.len) p ↔
          (inBoard (boardOf (lw.view r.rows) r.len) p ∨ (start.val ≤ p ∧ p < stop.val))) := by
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  set s := lw.view r.rows with hs_def
  have hok : SliceRunsOk s.val r.len.val lo hi := runsInv_to_sliceRunsOk hinv
  have hadd : ∃ at_ left s1, assemble.add_at s r.len start stop = ok ((at_, left), s1) ∧
      s1.val.length = s.val.length ∧
      (at_ = none → boardOf s1 left = boardOf s r.len) ∧
      (∀ idx, at_ = some idx →
        ∀ p, inBoard (boardOf s1 left) p ↔ (inBoard (boardOf s r.len) p ∨ (start.val ≤ p ∧ p < stop.val))) := by
    by_cases hge : start >= stop
    · exact ⟨none, r.len, s,
        (TcpEffect.add_at_effect s r.len start stop ((none, r.len), s)).mpr (.empty hge),
        rfl, fun _ => rfl, fun _ h => by cases h⟩
    · have hord : start.val < stop.val := by have : ¬ stop.val ≤ start.val := hge; omega
      obtain ⟨i, hi_eq, hi_le, hprev, hge_i⟩ := first_from_mem_spec s r.len start hok.le_len
      by_cases hieq : i = r.len
      · subst hieq
        obtain ⟨at_, left, s1, hins, hlen1, hnone, hsome⟩ := insert_mem_spec s r.len r.len start stop hok.le_len (Nat.le_refl _)
        exact ⟨at_, left, s1,
          (TcpEffect.add_at_effect s r.len start stop ((at_, left), s1)).mpr
            (.append hge hi_eq rfl hins),
          hlen1, fun hn => by obtain ⟨rfl, rfl, -⟩ := hnone hn; rfl,
          fun idx hidx => (hsome idx hidx).2.2.1⟩
      · have hi_lt : i.val < r.len.val := by
          have : i.val ≠ r.len.val := fun h => hieq (UScalar.eq_of_val_eq h); omega
        have hil : i.val < s.val.length := Nat.lt_of_lt_of_le hi_lt hok.le_len
        obtain ⟨run_i, hrun_i, hrun_iv⟩ := ok_of_spec (Slice.index_usize_spec s i hil)
        have hrun_eq : s.val[i.val]'hil = run_i := by simpa using hrun_iv.symm
        by_cases hlt_s : stop < run_i.start
        · obtain ⟨at_, left, s1, hins, hlen1, hnone, hsome⟩ := insert_mem_spec s r.len i start stop hok.le_len hi_le
          exact ⟨at_, left, s1,
            (TcpEffect.add_at_effect s r.len start stop ((at_, left), s1)).mpr
              (.before hge hi_eq hieq hrun_i hlt_s hins),
            hlen1, fun hn => by obtain ⟨rfl, rfl, -⟩ := hnone hn; rfl,
            fun idx hidx => (hsome idx hidx).2.2.1⟩
        · have hstop_ge : run_i.start.val ≤ stop.val := by have : ¬ stop.val < run_i.start.val := hlt_s; omega
          have hstart_le_end : start.val ≤ run_i.«end».val := by rw [← hrun_eq]; exact hge_i hi_lt hil
          -- Helper for both `start < run_i.start` and `start ≥ run_i.start` after `merge_from`:
          have hmerge_finish : ∀ (s_in : Slice assemble.Run) (st_new : U64)
              (hlen_in : s_in.val.length = s.val.length),
              SliceRunsOk s_in.val r.len.val lo hi →
              st_new.val = min start.val run_i.start.val →
              (∀ k, k < r.len.val → k ≠ i.val →
                ∀ (hl1 : k < s_in.val.length) (hl2 : k < s.val.length), s_in.val[k]'hl1 = s.val[k]'hl2) →
              (s_in.val[i.val]'(by rw [hlen_in]; exact hil)) = { start := st_new, «end» := run_i.«end» } →
              ∃ left hi1 rows1 r1 back1,
                assemble.merge_from s_in r.len i stop = ok ((hi1, left), rows1) ∧
                Slice.index_mut_usize rows1 i = ok (r1, back1) ∧
                (back1 { r1 with «end» := hi1 }).val.length = s.val.length ∧
                ∀ p, inBoard (boardOf (back1 { r1 with «end» := hi1 }) left) p ↔
                  (inBoard (boardOf s r.len) p ∨ (start.val ≤ p ∧ p < stop.val)) := by
            intro s_in st_new hlen_in hok_in hst_min hother_in hi_in
            have hs_len : r.len.val ≤ s.val.length := hok.le_len
            obtain ⟨hi1, left, rows1, hm, hilt_l, hle_l, hlen_r1, hstop_hi, hend_hi, hlow1, hcov1, hless1, hhigh1⟩ :=
              merge_from_mem_spec s_in r.len i stop lo hi hok_in hi_lt
            have hil_r1 : i.val < rows1.val.length := by omega
            obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Slice.index_usize_spec rows1 i hil_r1)
            have hr1_eq : r1 = { start := st_new, «end» := run_i.«end» } := by
              have h1 : rows1.val[i.val]'hil_r1 = r1 := by simpa using hr1v.symm
              rw [← h1, hlow1 i.val (Nat.le_refl _) hil_r1 (by omega), hi_in]
            have hmut_out : Slice.index_mut_usize rows1 i = ok (r1, Slice.set rows1 i) := by
              unfold Slice.index_mut_usize
              simp only [hr1, bind_tc_ok]
            set s_out := Slice.set rows1 i { r1 with «end» := hi1 }
            have hlen_out : s_out.val.length = s.val.length := by
              simp only [s_out, Slice.set_val_eq, List.length_set]; omega
            have hleft_le_out : left.val ≤ s_out.val.length := by omega
            refine ⟨left, hi1, rows1, r1, Slice.set rows1 i, hm, hmut_out, hlen_out, fun p => ?_⟩
            rw [inBoard_iff_slice_idx hleft_le_out, inBoard_iff_slice_idx hok.le_len]
            have hin_s_in : ∀ q, inBoard (boardOf s_in r.len) q →
                inBoard (boardOf s r.len) q ∨ (start.val ≤ q ∧ q < stop.val) := by
              intro q hq
              rw [inBoard_iff_slice_idx hok_in.le_len] at hq
              obtain ⟨k, hk, hq1, hq2⟩ := hq
              by_cases hki : k = i.val
              · subst hki
                rw [hi_in] at hq1 hq2
                dsimp only at hq1 hq2
                by_cases hq_st : run_i.start.val ≤ q
                · left; rw [inBoard_iff_slice_idx hok.le_len]
                  exact ⟨i.val, hi_lt, by rw [hrun_eq]; exact hq_st, by rw [hrun_eq]; exact hq2⟩
                · right; omega
              · left; rw [inBoard_iff_slice_idx hok.le_len]
                have heq := hother_in k hk hki (by omega) (by omega)
                exact ⟨k, hk, by simpa [heq] using hq1, by simpa [heq] using hq2⟩
            constructor
            · rintro ⟨k, hk, h1, h2⟩
              by_cases hki : k = i.val
              · subst hki
                simp only [s_out, Slice.set_val_eq, List.getElem_set_self, hr1_eq] at h1 h2
                rcases hcov1 p (by rw [hi_in]; exact h1) h2 with hps | hin
                · by_cases hps2 : start.val ≤ p
                  · exact Or.inr ⟨hps2, hps⟩
                  · left; exact ⟨i.val, hi_lt, by rw [hrun_eq]; omega, by rw [hrun_eq]; omega⟩
                · rcases hin_s_in p hin with h | h
                  · rw [inBoard_iff_slice_idx hok.le_len] at h; exact Or.inl h
                  · exact Or.inr h
              · by_cases hkl : k < i.val
                · left
                  have hget : s_out.val[k]'(by omega) = s.val[k]'(by omega) := by
                    simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
                    rw [hlow1 k (by omega) (by omega) (by omega), hother_in k (by omega) hki (by omega) (by omega)]
                  exact ⟨k, by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
                · left
                  have hget : s_out.val[k]'(by omega) = s.val[k + (r.len.val - left.val)]'(by omega) := by
                    simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
                    rw [hhigh1 k (by omega) hk (by omega) (by omega),
                        hother_in (k + (r.len.val - left.val)) (by omega) (by omega) (by omega) (by omega)]
                  exact ⟨k + (r.len.val - left.val), by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
            · rintro (⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩)
              · by_cases hkl : k < i.val
                · have hget : s_out.val[k]'(by omega) = s.val[k]'(by omega) := by
                    simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
                    rw [hlow1 k (by omega) (by omega) (by omega), hother_in k hk (by omega) (by omega) (by omega)]
                  exact ⟨k, by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
                · by_cases hkeq : k = i.val
                  · subst hkeq; rw [hrun_eq] at h1 h2
                    refine ⟨i.val, hilt_l, ?_, ?_⟩ <;> simp only [s_out, Slice.set_val_eq, List.getElem_set_self, hr1_eq]
                    · omega
                    · rw [hi_in] at hend_hi; dsimp only at hend_hi; omega
                  · by_cases hkabs : k < r.len.val - (left.val - (i.val + 1))
                    · have he := hless1 k (by omega) hkabs (by omega)
                      rw [hother_in k hk (by omega) (by omega) (by omega)] at he
                      have hst_ge : run_i.start.val ≤ (s.val[k]'(by omega)).start.val := by
                        have := sliceRunsOk_start_mono hok (by omega : i.val ≤ k) hk
                        rw [hrun_eq] at this; exact this
                      refine ⟨i.val, hilt_l, ?_, ?_⟩ <;> simp only [s_out, Slice.set_val_eq, List.getElem_set_self, hr1_eq]
                      · omega
                      · omega
                    · refine ⟨k - (r.len.val - left.val), by omega, ?_, ?_⟩
                      · have hget : s_out.val[k - (r.len.val - left.val)]'(by omega) = s.val[k]'(by omega) := by
                          simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k - (r.len.val - left.val))]
                          rw [hhigh1 (k - (r.len.val - left.val)) (by omega) (by omega) (by omega) (by omega)]
                          have hidx : k - (r.len.val - left.val) + (r.len.val - left.val) = k := by omega
                          have := hother_in k hk (by omega) (by omega) (by omega)
                          simpa [hidx] using this
                        simpa [hget] using h1
                      · have hget : s_out.val[k - (r.len.val - left.val)]'(by omega) = s.val[k]'(by omega) := by
                          simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k - (r.len.val - left.val))]
                          rw [hhigh1 (k - (r.len.val - left.val)) (by omega) (by omega) (by omega) (by omega)]
                          have hidx : k - (r.len.val - left.val) + (r.len.val - left.val) = k := by omega
                          have := hother_in k hk (by omega) (by omega) (by omega)
                          simpa [hidx] using this
                        simpa [hget] using h2
              · refine ⟨i.val, hilt_l, ?_, ?_⟩ <;> simp only [s_out, Slice.set_val_eq, List.getElem_set_self, hr1_eq]
                · omega
                · omega
          by_cases hst_lt : start < run_i.start
          · have hst_ltv : start.val < run_i.start.val := hst_lt
            have hmut1 : Slice.index_mut_usize s i = ok (run_i, Slice.set s i) := by
              unfold Slice.index_mut_usize
              simp only [hrun_i, bind_tc_ok]
            set s1 := Slice.set s i { run_i with start := start }
            have hlen_s1 : s1.val.length = s.val.length := by simp [s1, Slice.set_val_eq]
            have hok1 : SliceRunsOk s1.val r.len.val lo hi := by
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
                · simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k), hki1, List.getElem_set_self]
                  exact hprev k (by omega) (by omega)
                · by_cases hki : k = i.val
                  · subst hki
                    simp only [s1, Slice.set_val_eq, List.getElem_set_self, List.getElem_set_ne (by omega : i.val ≠ i.val + 1)]
                    simpa [hrun_eq] using hok.apart i.val hk
                  · simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k),
                      List.getElem_set_ne (by omega : i.val ≠ k + 1)]
                    exact hok.apart k hk
            obtain ⟨left, hi1, rows1, r1, back1, hm, hmut2, hlen_out, hmem_out⟩ :=
              hmerge_finish s1 start hlen_s1 hok1 (by omega)
                (fun k _ hne _ _ => by simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)])
                (by simp [s1, Slice.set_val_eq])
            exact ⟨some i, left, back1 { r1 with «end» := hi1 },
              (TcpEffect.add_at_effect s r.len start stop
                ((some i, left), back1 { r1 with «end» := hi1 })).mpr
                (.extendLeft hge hi_eq hieq hrun_i hlt_s hst_lt hmut1 hm hmut2),
              hlen_out, (fun h => by cases h), fun _ _ => hmem_out⟩
          · have hst_gev : run_i.start.val ≤ start.val := by have : ¬ start.val < run_i.start.val := hst_lt; omega
            obtain ⟨left, hi1, rows1, r1, back1, hm, hmut1, hlen_out, hmem_out⟩ :=
              hmerge_finish s run_i.start rfl hok (by omega)
                (fun _ _ _ _ _ => rfl)
                (by rw [hrun_eq])
            exact ⟨some i, left, back1 { r1 with «end» := hi1 },
              (TcpEffect.add_at_effect s r.len start stop
                ((some i, left), back1 { r1 with «end» := hi1 })).mpr
                (.merge hge hi_eq hieq hrun_i hlt_s hst_lt hm hmut1),
              hlen_out, (fun h => by cases h), fun _ _ => hmem_out⟩
  obtain ⟨at_, left, s1, hadd_eq, hlen1, hnone, hsome⟩ := hadd
  obtain ⟨_, hok'⟩ := TcpLayerSackInv.assemble_add_at_inv hok hlo hhi hadd_eq
  have hv : lw.view (back s1) = s1 := hback s1 hlen1
  have run := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop hmut hadd_eq
  dsimp only at run
  refine ⟨at_, _, run, ?_, by rw [hv]; exact hlen1,
    fun hn => by dsimp only; rw [hv]; exact hnone hn,
    fun idx hidx => by dsimp only; rw [hv]; exact hsome idx hidx⟩
  apply sliceRunsOk_to_runsInv
  rw [hv]; exact hok'

theorem ringByteAt_write_at_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lw r)
    (hfit : offset.val + data.length ≤ (lw.view r.storage).length - r.len.val) :
    ∃ r', ring.Ring.write_at bR bM r offset data = ok r' ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      ringBytes lw r' = ringBytes lw r ∧
      (∀ k, k < r.len.val → ringByteAt lw r' k = ringByteAt lw r k) ∧
      (∀ j, j < data.length →
        ringByteAt lw r' (r.len.val + offset.val + j) = UInt8.ofNat (data.val.getD j 0#u8).val) ∧
      (∀ k, k < (lw.view r.storage).length - r.len.val →
        (k < offset.val ∨ offset.val + data.length ≤ k) →
        ringByteAt lw r' (r.len.val + k) = ringByteAt lw r (r.len.val + k)) := by
  obtain ⟨r', hr', hwf', hcap', hst', hlen', hrb', hwr, hrem⟩ :=
    ring_write_at_spec lw r offset data hwf hfit
  refine ⟨r', hr', hwf', hcap', hst', hlen', hrb', ?_, ?_, ?_⟩
  · intro k hk
    have h1 := (ringByteAt_eq_of_ringBytes_getElem? lw r' hwf' (by rw [hlen']; exact hk)).1.symm
    have h2 := (ringByteAt_eq_of_ringBytes_getElem? lw r hwf hk).1
    have hget_eq := Option.some.inj (h1.trans (by rw [hrb']; exact h2))
    unfold ringByteAt
    have hpos1 : (lw.view r'.storage).length ≠ 0 := by have := hwf'.2.1; rw [hlen'] at this; omega
    have hpos2 : (lw.view r.storage).length ≠ 0 := by have := hwf.2.1; omega
    simp only [hpos1, hpos2, ↓reduceIte, hget_eq]
  · intro j hj
    have hpos : 0 < (lw.view r'.storage).length := by omega
    have hget := hwr j hj
    have hdj : data.val[j]? = some (data.val[j]'hj) := List.getElem?_eq_getElem hj
    rw [hdj] at hget
    have hidx : r'.start.val + (r.len.val + offset.val + j) = r.start.val + r.len.val + offset.val + j := by
      rw [hst']; omega
    have hget' : (lw.view r'.storage).val[(r'.start.val + (r.len.val + offset.val + j)) % (lw.view r'.storage).length]? =
        some (data.val[j]'hj) := by rw [hidx, hcap']; exact hget
    rw [ringByteAt_of_getElem? lw r' _ _ hpos hget', List.getD_eq_getElem _ _ hj]
  · intro k hk hdisj
    apply ringByteAt_eq_of_slot_eq lw r' r (r.len.val + k) hcap'
    have hidx : r'.start.val + (r.len.val + k) = r.start.val + r.len.val + k := by rw [hst']; omega
    have hidx2 : r.start.val + (r.len.val + k) = r.start.val + r.len.val + k := by omega
    rw [hidx, hidx2, hcap']
    exact hrem k hk hdisj

#print axioms runs_add_at_mem_spec
#print axioms ringByteAt_write_at_spec
#print axioms merge_from_mem_spec

end TcpLayerTopDataRunsMem
