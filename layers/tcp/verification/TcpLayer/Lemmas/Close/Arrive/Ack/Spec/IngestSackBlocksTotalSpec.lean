import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSpec

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## 2. Total `assemble.Runs.add` and `arrive.Conn.ingest_sack_blocks` -/

private theorem usize_max_ge_slice_len {α : Type} (s : Slice α) :
    s.length ≤ UScalar.max UScalarTy.Usize := by
  have hb := s.len.hBounds
  rw [UScalar.max_def]
  simp only [Slice.len_val, Slice.length] at hb ⊢
  omega

private theorem slice_index_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x := by
  obtain ⟨x, hx, _⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  exact ⟨x, hx⟩

private theorem slice_update_total {α : Type} (s : Slice α) (i : Usize) (v : α) (hi : i.val < s.length) :
    ∃ s', Slice.update s i v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', heq⟩ := ok_of_spec (Slice.update_spec s i v hi)
  exact ⟨s', hs', by rw [heq]; simp [Slice.length]⟩

private theorem slice_index_mut_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x back, Slice.index_mut_usize s i = ok (x, back) ∧ ∀ v, (back v).length = s.length := by
  obtain ⟨x, hx, _⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  refine ⟨x, Slice.set s i, ?_, fun _ => by simp [Slice.length]⟩
  unfold Slice.index_mut_usize
  simp only [hx, bind_tc_ok]

private theorem first_from_loop_total (rows : Slice assemble.Run) (len : Usize) (at_ : U64)
    (hlen : len.val ≤ rows.length) :
    ∀ k (i : Usize), len.val - i.val = k → i.val ≤ len.val →
      ∃ idx : Usize, assemble.first_from_loop rows len at_ i = ok idx ∧ idx.val ≤ len.val := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [assemble.first_from_loop]
    have hnot : ¬ (i < len) := by intro h; have : i.val < len.val := h; omega
    simp only [hnot, ↓reduceIte]; exact ⟨len, rfl, Nat.le_refl _⟩
  | succ k' ih =>
    intro i hk hi
    rw [assemble.first_from_loop]
    have hlt : i < len := by scalar_tac
    obtain ⟨r, hr⟩ := slice_index_total rows i (by omega)
    simp only [hlt, ↓reduceIte, hr, bind_ok]
    by_cases hge : r.end >= at_
    · simp only [hge, ↓reduceIte]; exact ⟨i, rfl, hi⟩
    · have hmax := usize_max_ge_slice_len rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
        (UScalar.add_spec (x := i) (y := 1#usize) (by have h1 : (1#usize).val = 1 := rfl; omega))
      obtain ⟨idx, hidx, hidx_le⟩ := ih i1 (by have h1 : (1#usize).val = 1 := rfl; omega)
        (by have h1 : (1#usize).val = 1 := rfl; omega)
      refine ⟨idx, ?_, hidx_le⟩
      simp only [hge, ↓reduceIte, hi1, bind_ok, hidx]

private theorem insert_loop_total (i : Usize) :
    ∀ k (rows : Slice assemble.Run) (j : Usize),
      j.val - i.val = k → i.val ≤ j.val → j.val < rows.length →
      ∃ rows', assemble.insert_loop rows i j = ok rows' ∧ rows'.length = rows.length := by
  intro k
  induction k with
  | zero =>
    intro rows j hk hij hjlt
    rw [assemble.insert_loop]
    have hnot : ¬ (j > i) := by intro h; have : i.val < j.val := h; omega
    simp only [hnot, ↓reduceIte]; exact ⟨rows, rfl, rfl⟩
  | succ k' ih =>
    intro rows j hk hij hjlt
    rw [assemble.insert_loop]
    have hgt : j > i := by scalar_tac
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec (x := j) (y := 1#usize) (by omega))
    obtain ⟨r, hr⟩ := slice_index_total rows i1 (by omega)
    obtain ⟨s, hs, hslen⟩ := slice_update_total rows j r hjlt
    obtain ⟨rows', hrec, hrlen⟩ := ih s i1 (by omega) (by omega) (by omega)
    refine ⟨rows', ?_, hrlen.trans hslen⟩
    simp only [hgt, ↓reduceIte, hi1, bind_ok, hr, hs, hrec]

private theorem remove_loop_total (len count : Usize) (hcount : 0 < count.val) :
    ∀ fuel (rows : Slice assemble.Run) (k : Usize),
      len.val - (k.val + count.val) ≤ fuel → len.val ≤ rows.length →
      k.val + count.val ≤ len.val →
      ∃ rows', assemble.remove_loop rows len count k = ok rows' ∧ rows'.length = rows.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
    have hnot : ¬ (i < len) := by intro h; have : i.val < len.val := h; omega
    refine ⟨rows, ?_, rfl⟩
    simp only [hi, bind_ok, hnot, ↓reduceIte]
  | succ fuel' ih =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      obtain ⟨r, hr⟩ := slice_index_total rows i (by omega)
      obtain ⟨s, hs, hslen⟩ := slice_update_total rows k r (by omega)
      have h1 : (1#usize).val = 1 := rfl
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := 1#usize) (by omega))
      obtain ⟨rows', hrec, hrlen⟩ := ih s k1 (by omega) (by omega) (by omega)
      refine ⟨rows', ?_, hrlen.trans hslen⟩
      simp only [hi, bind_ok, hlt, ↓reduceIte, hr, hs, hk1, hrec]
    · refine ⟨rows, ?_, rfl⟩
      simp only [hi, bind_ok, hlt, ↓reduceIte]

private theorem merge_from_loop_total (rows : Slice assemble.Run) (len : Usize)
    (hlen : len.val ≤ rows.length) :
    ∀ k (hi : U64) (gone j : Usize),
      len.val - j.val = k → j.val ≤ len.val → gone.val + (len.val - j.val) ≤ len.val →
      ∃ hi' gone', assemble.merge_from_loop rows len hi gone j = ok (hi', gone') ∧
        gone'.val ≤ len.val := by
  intro k
  induction k with
  | zero =>
    intro hi gone j hk hj hgl
    rw [assemble.merge_from_loop]
    have hnot : ¬ (j < len) := by intro h; have : j.val < len.val := h; omega
    simp only [hnot, ↓reduceIte]
    exact ⟨hi, gone, rfl, by omega⟩
  | succ k' ih =>
    intro hi gone j hk hj hgl
    rw [assemble.merge_from_loop]
    have hlt : j < len := by scalar_tac
    have hmax := usize_max_ge_slice_len rows
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨run, hrun⟩ := slice_index_total rows j (by omega)
    obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize) (by omega))
    by_cases hle : run.start <= hi
    · obtain ⟨gone2, hg2, hg2v⟩ := ok_of_spec (UScalar.add_spec (x := gone) (y := 1#usize) (by omega))
      set hi2 := if run.end > hi then run.end else hi
      have hhi2 : (if run.end > hi then ok run.end else ok hi) = ok hi2 := by
        dsimp only [hi2]; split <;> rfl
      obtain ⟨hi', gone', hrec, hgle⟩ := ih hi2 gone2 j1 (by omega) (by omega) (by omega)
      refine ⟨hi', gone', ?_, hgle⟩
      simp only [hlt, ↓reduceIte, hrun, bind_ok, hle, hhi2, hg2, uncurry_apply_pair, hj1, hrec]
    · obtain ⟨hi', gone', hrec, hgle⟩ := ih hi gone j1 (by omega) (by omega) (by omega)
      refine ⟨hi', gone', ?_, hgle⟩
      simp only [hlt, ↓reduceIte, hrun, bind_ok, hle, uncurry_apply_pair, hj1, hrec]

private theorem assemble_add_at_total (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ (o : Option Usize) (left : Usize) (rows' : Slice assemble.Run),
      assemble.add_at rows len start stop = ok ((o, left), rows') ∧
      (o = none → left = len) ∧
      (∀ idx, o = some idx → idx.val < left.val) := by
  unfold assemble.add_at assemble.first_from
  by_cases hge : start >= stop
  · exact ⟨none, len, rows, by simp [hge], fun _ => rfl, fun _ h => by cases h⟩
  · simp only [hge, ↓reduceIte]
    obtain ⟨i, hi, hile⟩ := first_from_loop_total rows len start hlen len.val 0#usize
      (by have h0 : (0#usize).val = 0 := rfl; omega) (Nat.zero_le _)
    simp only [hi, bind_ok]
    have hmax := usize_max_ge_slice_len rows
    have h1 : (1#usize).val = 1 := rfl
    have hinsert_ok : ∀ (idx : Usize), idx.val ≤ len.val →
        ∃ (o : Option Usize) (left : Usize) (rows' : Slice assemble.Run),
          assemble.insert rows len idx start stop = ok ((o, left), rows') ∧
          (o = none → left = len) ∧
          (∀ k, o = some k → k.val < left.val) := by
      intro idx hidx_le
      unfold assemble.insert
      by_cases hfull : len >= Slice.len rows
      · exact ⟨none, len, rows, by simp [hfull], fun _ => rfl, fun _ h => by cases h⟩
      · have hlt_len : len.val < rows.length := by
          have hnot : ¬ (len.val ≥ (Slice.len rows).val) := hfull
          have hllen : (Slice.len rows).val = rows.length := by simp [Slice.len, Slice.length]
          omega
        obtain ⟨rows1, hr1, hr1len⟩ := insert_loop_total idx (len.val - idx.val) rows len rfl hidx_le hlt_len
        obtain ⟨rows2, hr2, _⟩ := slice_update_total rows1 idx { start := start, «end» := stop } (by omega)
        obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := len) (y := 1#usize) (by omega))
        exact ⟨some idx, i2, rows2, by simp only [hfull, ↓reduceIte, hr1, bind_ok, hr2, hi2],
          (fun h => by cases h), fun k hk => by cases hk; omega⟩
    by_cases heq : i = len
    · simp only [heq, ↓reduceIte]; exact hinsert_ok len (Nat.le_refl _)
    · have hilt : i.val < len.val := by
        have : i.val ≠ len.val := fun hv => heq (UScalar.eq_of_val_eq hv); omega
      obtain ⟨r, hr⟩ := slice_index_total rows i (by omega)
      simp only [heq, ↓reduceIte, hr, bind_ok]
      by_cases hlt_s : stop < r.start
      · simp only [hlt_s, ↓reduceIte]; exact hinsert_ok i hile
      · simp only [hlt_s, ↓reduceIte]
        have hmerge_ok : ∀ (rs : Slice assemble.Run), rs.length = rows.length →
            ∃ hi' left rs', assemble.merge_from rs len i stop = ok ((hi', left), rs') ∧
              rs'.length = rows.length ∧ i.val < left.val := by
          intro rs hrslen
          unfold assemble.merge_from
          obtain ⟨ri, hri⟩ := slice_index_total rs i (by omega)
          have hmax64 : ∃ hv, seq.max64 stop ri.end = ok hv := by
            exact ⟨_, TcpEffect.max64_eq _ _⟩
          obtain ⟨hv, hhv⟩ := hmax64
          obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
          obtain ⟨hi', gone, hm, hgle⟩ := merge_from_loop_total rs len (by omega) (len.val - j.val)
            hv 0#usize j rfl (by omega) (by have h0 : (0#usize).val = 0 := rfl; omega)
          have hgle_i : j.val + gone.val ≤ len.val := by
            have hbound : ∀ k (hi0 : U64) (g0 j0 : Usize) (hi1 : U64) (g1 : Usize),
                len.val - j0.val = k → j0.val ≤ len.val →
                assemble.merge_from_loop rs len hi0 g0 j0 = ok (hi1, g1) →
                g1.val ≤ g0.val + (len.val - j0.val) := by
              intro k
              induction k with
              | zero =>
                intro hi0 g0 j0 hi1 g1 hk0 hj0 hml
                rw [assemble.merge_from_loop] at hml
                have hnot : ¬ (j0 < len) := by intro h; have : j0.val < len.val := h; omega
                simp only [hnot, ↓reduceIte] at hml
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hml)
                omega
              | succ k' ihb =>
                intro hi0 g0 j0 hi1 g1 hk0 hj0 hml
                rw [assemble.merge_from_loop] at hml
                have hlt0 : j0 < len := by scalar_tac
                simp only [hlt0, ↓reduceIte] at hml
                obtain ⟨run0, _, hml⟩ := TcpLayerArrive.bind_ok_inv hml
                obtain ⟨⟨hi2, g2⟩, hg2, hml⟩ := TcpLayerArrive.bind_ok_inv hml
                obtain ⟨j2, hj2, hml⟩ := TcpLayerArrive.bind_ok_inv hml
                have hj2v : j2.val = j0.val + 1 := TcpLayerArrive.add_ok j0 1#usize j2 hj2
                have hg2_le : g2.val ≤ g0.val + 1 := by
                  split at hg2
                  · obtain ⟨_, _, hg2⟩ := TcpLayerArrive.bind_ok_inv hg2
                    obtain ⟨g3, hg3, hg2⟩ := TcpLayerArrive.bind_ok_inv hg2
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hg2)
                    have := TcpLayerArrive.add_ok g0 1#usize g3 hg3; omega
                  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hg2); omega
                have hih := ihb hi2 g2 j2 hi1 g1 (by omega) (by omega) hml
                omega
            have h0 : (0#usize).val = 0 := rfl
            have := hbound (len.val - j.val) hv 0#usize j hi' gone rfl (by omega) hm
            omega
          unfold assemble.remove
          by_cases hg0 : gone = 0#usize
          · refine ⟨hi', len, rs, ?_, hrslen, hilt⟩
            simp only [hri, bind_ok, hhv, hj, hm, uncurry_apply_pair, hg0, ↓reduceIte]
          · have hg_pos : 0 < gone.val := by
              have : gone.val ≠ 0 := fun hv0 => hg0 (UScalar.eq_of_val_eq hv0); omega
            obtain ⟨rs1, hrs1, hrs1len⟩ := remove_loop_total len gone hg_pos len.val rs j
              (by omega) (by omega) (by omega)
            obtain ⟨left, hleft, hleftv⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := gone) (by omega))
            refine ⟨hi', left, rs1, ?_, hrs1len.trans hrslen, by omega⟩
            simp only [hri, bind_ok, hhv, hj, hm, uncurry_apply_pair, hg0, ↓reduceIte, hrs1, hleft]
        by_cases hlt_st : start < r.start
        · obtain ⟨r1, back1, hmut1, hblen1⟩ := slice_index_mut_total rows i (by omega)
          obtain ⟨hi', left, rs2, hm, hrs2len, hileft⟩ := hmerge_ok (back1 { r1 with start := start }) (hblen1 _)
          obtain ⟨r2, back2, hmut2, _⟩ := slice_index_mut_total rs2 i (by omega)
          exact ⟨some i, left, back2 { r2 with «end» := hi' }, by
            simp only [hlt_st, ↓reduceIte, hmut1, bind_ok, uncurry_apply_pair, hm, hmut2],
            (fun h => by cases h), fun k hk => by cases hk; exact hileft⟩
        · obtain ⟨hi', left, rs1, hm, hrs1len, hileft⟩ := hmerge_ok rows rfl
          obtain ⟨r1, back1, hmut1, _⟩ := slice_index_mut_total rs1 i (by omega)
          exact ⟨some i, left, back1 { r1 with «end» := hi' }, by
            simp only [hlt_st, ↓reduceIte, hm, bind_ok, uncurry_apply_pair, hmut1],
            (fun h => by cases h), fun k hk => by cases hk; exact hileft⟩

/-- Total spec for `assemble.Runs.add_at`: succeeds whenever `RunsInv` holds,
preserving `RunsInv`, backing capacity, `len` on `none`, and `idx < len` on `some`. -/
theorem runs_add_at_total (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (start stop : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ (o : Option Usize) (r' : assemble.Runs E),
      assemble.Runs.add_at eR eM r start stop = ok (o, r') ∧
      TcpLayerSackInv.RunsInv lwE r' lo hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length ∧
      (o = none → r'.len = r.len) ∧
      (∀ idx, o = some idx → idx.val < r'.len.val) := by
  obtain ⟨_, hmut, _⟩ := lwE.as_mut r.rows
  have hlen : r.len.val ≤ (lwE.view r.rows).length := hinv.1
  obtain ⟨at_, left, s1, hadd, hnone, hsome⟩ := assemble_add_at_total (lwE.view r.rows) r.len start stop hlen
  have run := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop hmut hadd
  dsimp only at run
  obtain ⟨inv, capacity⟩ :=
    TcpLayerSackInv.runs_add_at_inv lwE r _ at_ start stop lo hi hinv hlo hhi run
  exact ⟨at_, _, run, inv, capacity, hnone, hsome⟩

/-- Total spec for `assemble.Runs.add`: succeeds whenever `RunsInv` holds,
preserving `RunsInv` and backing capacity. -/
theorem runs_add_total (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (start stop : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ b r', assemble.Runs.add eR eM r start stop = ok (b, r') ∧
      TcpLayerSackInv.RunsInv lwE r' lo hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length := by
  obtain ⟨at_, result, run, inv, capacity, _, _⟩ :=
    runs_add_at_total eR eM lwE r start stop lo hi hinv hlo hhi
  refine ⟨core.option.Option.is_some at_, result, ?_, inv, capacity⟩
  unfold assemble.Runs.add
  simp only [run, bind_ok, uncurry_apply_pair]

private theorem first_hole_loop_total (rows : Slice assemble.Run) (len : Usize)
    (hlen : len.val ≤ rows.length) (max : U64) :
    ∀ fuel (cur : U64) (i : Usize), len.val - i.val ≤ fuel → i.val ≤ len.val →
      ∃ a b : U64, assemble.first_hole_loop rows len max cur i = ok (a, b) := by
  have h1u : (1#usize).val = 1 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro cur i hfuel _
    have hge : ¬ (i < len) := by change ¬ (i.val < len.val); omega
    rw [assemble.first_hole_loop]
    exact ⟨cur, max, by simp [hge]⟩
  | succ k ih =>
    intro cur i hfuel hile
    rw [assemble.first_hole_loop]
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      obtain ⟨run, hrun⟩ := slice_index_total rows i (by omega)
      have hmaxU := usize_max_ge_slice_len rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
      simp only [hlt, ↓reduceIte, hrun, bind_ok]
      by_cases h1 : run.«end» <= cur
      · obtain ⟨a, b, hrec⟩ := ih cur i1 (by omega) (by omega)
        exact ⟨a, b, by simp only [h1, ↓reduceIte, hi1, bind_ok, hrec]⟩
      · by_cases h2 : run.start > cur
        · obtain ⟨m, hm⟩ : ∃ m, seq.min64 run.start max = ok m := by
            exact ⟨_, TcpEffect.min64_eq _ _⟩
          exact ⟨cur, m, by simp only [h1, h2, ↓reduceIte, hm, bind_ok]⟩
        · by_cases h3 : run.«end» >= max
          · exact ⟨max, max, by simp [h1, h2, h3]⟩
          · obtain ⟨a, b, hrec⟩ := ih run.«end» i1 (by omega) (by omega)
            exact ⟨a, b, by simp only [h1, h2, h3, ↓reduceIte, hi1, bind_ok, hrec]⟩
    · exact ⟨cur, max, by simp [hlt]⟩

theorem runs_first_hole_total {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (fr max : U64)
    (hlen : r.len.val ≤ (lwE.view r.rows).length) :
    ∃ a b : U64, assemble.Runs.first_hole eR eM r fr max = ok (a, b) := by
  unfold assemble.Runs.first_hole assemble.first_hole
  rw [lwE.as_ref, bind_ok]
  by_cases hge : fr >= max
  · exact ⟨fr, fr, by simp [hge]⟩
  · simp only [hge, ↓reduceIte]
    have h0u : (0#usize).val = 0 := rfl
    exact first_hole_loop_total (lwE.view r.rows) r.len hlen max r.len.val fr 0#usize
      (by omega) (Nat.zero_le _)

/-- SACK ingestion always returns on a well-formed scoreboard. It reports
whether new data was learned and may reset the fast recovery round counter. -/
theorem ingest_sack_blocks_total_spec (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : U8) (inspect : Bool)
    (hinv : TcpLayerSackInv.SackBoardInv lwE c)
    (huna_lim : c.incarnation.send.una.val < seq.LIMIT.val) :
    ∃ (learned : Bool) (sk : assemble.Runs E) (segments : U64) (mask : U8),
      let c' := { c with
        sacked := sk, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := mask }
      arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect = ok (learned, c') ∧
      TcpLayerSackInv.SackBoardInv lwE c' ∧
      (lwE.view sk.rows).length = (lwE.view c.sacked.rows).length ∧
      (mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' := by
  let sending := c.incarnation.send
  let last := c.incarnation.send_cold.ep_last_seq
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hfour : (4#usize).val = 4 := rfl
  have husize_max : 4 ≤ UScalar.max UScalarTy.Usize := by
    rw [UScalar.max_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hloop_total (limit : Usize) (hlimit : limit.val ≤ 4) :
      ∀ k (j : Usize) (runs : assemble.Runs E) (covered learned : Bool),
        limit.val - j.val = k → j.val ≤ limit.val →
        TcpLayerSackInv.RunsInv lwE runs (sending.una.val + 1) sending.max.val →
        ∃ runs' covered' learned',
          arrive.Conn.ingest_sack_blocks_loop eR eM sending runs sack inspect limit
              last covered j learned = ok (sending, runs', covered', learned') ∧
          TcpLayerSackInv.RunsInv lwE runs' (sending.una.val + 1) sending.max.val ∧
          (lwE.view runs'.rows).length = (lwE.view runs.rows).length := by
    intro k
    induction k with
    | zero =>
      intro j runs covered learned hk hj hruns
      have hnot : ¬ (j < limit) := by change ¬ (j.val < limit.val); omega
      rw [arrive.Conn.ingest_sack_blocks_loop]
      exact ⟨runs, covered, learned, by simp only [hnot, ↓reduceIte], hruns, rfl⟩
    | succ k ih =>
      intro j runs covered learned hk hj hruns
      have hjval : j.val < limit.val := by omega
      have hlt : j < limit := hjval
      have hindex : j.val < sack.val.length := by have := sack.property; omega
      have hblock : Array.index_usize sack j = ok sack.val[j.val] := by
        unfold Array.index_usize
        simp [List.getElem?_eq_getElem hindex]
      obtain ⟨left, hleft, _⟩ := ok_of_spec
        (lift_seq_spec sending.una sack.val[j.val].left (by dsimp [sending]; omega))
      obtain ⟨right, hright, _⟩ := ok_of_spec
        (lift_seq_spec sending.una sack.val[j.val].right (by dsimp [sending]; omega))
      have hone : (1#usize).val = 1 := rfl
      obtain ⟨j', hnext, hnextv⟩ :=
        ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize) (by omega))
      rw [arrive.Conn.ingest_sack_blocks_loop]
      simp only [hlt, ↓reduceIte, hblock, bind_ok, hleft, hright]
      by_cases valid : ((left > sending.una) && (left < right)) && (right <= sending.max)
      · have bounds := valid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
        have hlo : sending.una.val + 1 ≤ left.val := bounds.1.1
        have hhi : right.val ≤ sending.max.val := bounds.2
        obtain ⟨added, next, hadd, hnextinv, hcap⟩ :=
          runs_add_total eR eM lwE runs left right _ _ hruns hlo hhi
        have hnew : ∃ isNew : Bool,
            (if inspect then if learned then ok (runs, false) else do
              let i1 ← seq.max64 left runs.dropped
              let (lo, hi) ← assemble.Runs.first_hole eR eM runs i1 right
              ok (runs, lo < hi)
            else ok (runs, false)) = ok (runs, isNew) := by
          cases inspect <;> cases learned <;> try exact ⟨false, rfl⟩
          have hmax : ∃ m, seq.max64 left runs.dropped = ok m := by
            exact ⟨_, TcpEffect.max64_eq _ _⟩
          obtain ⟨m, hm⟩ := hmax
          obtain ⟨lo, hi, hhole⟩ := runs_first_hole_total eR eM lwE runs m right hruns.1
          exact ⟨decide (lo < hi), by simp only [Bool.true_eq, ↓reduceIte, Bool.false_eq_true,
            hm, hhole, bind_ok, uncurry_apply_pair]⟩
        obtain ⟨isNew, hisNew⟩ := hnew
        obtain ⟨runs', covered', learned', hrec, hruns', hcap'⟩ :=
          ih j' next
            (covered || ((left <= last) && (last < right)))
            (learned || (added && isNew)) (by omega) (by omega) hnextinv
        refine ⟨runs', covered', learned', ?_, hruns', hcap'.trans hcap⟩
        simp only [valid, ↓reduceIte, hisNew, bind_ok, hadd, uncurry_apply_pair, hnext, hrec]
      · obtain ⟨runs', covered', learned', hrec, hruns', hcap⟩ :=
          ih j' runs covered learned (by omega) (by omega) hruns
        exact ⟨runs', covered', learned', by simp only [valid, Bool.false_eq_true,
          ↓reduceIte, bind_ok, uncurry_apply_pair, hnext, hrec], hruns', hcap⟩
  let count := UScalar.cast .Usize sack_len
  let limit := if count <= 4#usize then count else 4#usize
  have hlimit : limit.val ≤ 4 := by
    dsimp only [limit]
    split
    · exact ‹count ≤ 4#usize›
    · exact hfour.le
  have hlimitResult : (if count <= 4#usize then ok count else ok 4#usize) = ok limit := by
    dsimp only [limit]
    split <;> rfl
  obtain ⟨runs, covered, learned, hloop, hruns, hcap⟩ :=
    hloop_total limit hlimit limit.val 0#usize c.sacked false false (by simp) (Nat.zero_le _) hinv
  let boarded := { c with sacked := runs }
  let checked : Result (conn.Conn B E) :=
    match c.incarnation.congestion.recovery with
    | .Fast => arrive.Conn.ep_round_check iR iM eR eM boarded covered
    | .None | .Timeout => ok boarded
  have hround : ∃ segments : U64,
      checked = ok { boarded with incarnation.send_cold.ep_seg_sent := segments } := by
    unfold checked
    cases c.incarnation.congestion.recovery
    · exact ⟨c.incarnation.send_cold.ep_seg_sent, rfl⟩
    · exact ep_round_check_total iR iM eR eM boarded covered
    · exact ⟨c.incarnation.send_cold.ep_seg_sent, rfl⟩
  obtain ⟨segments, hround⟩ := hround
  obtain ⟨mask, hmask, hdeferred, hsound⟩ :=
    refresh_cold_mask_spec iR iM eR eM { boarded with incarnation.send_cold.ep_seg_sent := segments }
  refine ⟨learned, runs, segments, mask, ?_, hruns, hcap, hdeferred, hsound⟩
  have hboard (mode : congestion.Recovery) (same : c.incarnation.congestion.recovery = mode) :
      { boarded with incarnation.congestion.recovery := mode } = boarded := by
    rw [← same]
  have follows :
      arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect =
        Std.bind checked (fun next =>
          Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM next) (fun masked => ok (learned, masked))) := by
    unfold arrive.Conn.ingest_sack_blocks
    change (if UScalar.cast .Usize sack_len <= 4#usize
      then ok (UScalar.cast .Usize sack_len) else ok 4#usize) = ok limit at hlimitResult
    dsimp only [sending, last] at hloop
    simp only [lift, bind_ok]
    rw [hlimitResult, bind_ok, hloop, bind_ok]
    simp only [uncurry_apply_pair]
    dsimp only [checked]
    cases recovery : c.incarnation.congestion.recovery <;>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.true_eq,
        Bool.false_eq_true, ↓reduceIte]
    all_goals
      first
      | exact congrArg
          (fun next => Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM next)
            (fun masked => ok (learned, masked))) (hboard _ recovery)
      | exact congrArg
          (fun next => Std.bind (arrive.Conn.ep_round_check iR iM eR eM next covered)
            (fun checkedRow => Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM checkedRow)
              (fun masked => ok (learned, masked)))) (hboard _ recovery)
  rw [follows, hround, bind_ok, hmask, bind_ok]

/-- The native estimator's input after timestamp and Karn selection. -/
def ackRttSample (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (tv : U32) : Option fictionet_core.rtt.TcpSample :=
  match c.incarnation.agreed.stamps with
  | .On => match stamps with
    | none => none
    | some (_, echo) =>
      let delta := core.num.U32.wrapping_sub tv echo
      if delta.val < 2147483648 then
        some { sent_at := 0#u64,
               acknowledged_at := core.convert.num.FromU64U32.from delta,
               retransmitted := false, timestamp_disambiguated := true }
      else none
  | .Off => if c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val ∧
      c.incarnation.karn.sent_at.val ≤ c.now.val then
    some { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
           retransmitted := false, timestamp_disambiguated := false }
  else none

/-- An ACK's native RTT update, or the unchanged estimator when there is no sample. -/
def AckRttObservation (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (rtt' : fictionet_core.rtt.Tcp) (valid : (RttProofs.config c.incarnation.rtt_config).Valid) : Prop :=
  ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
    match ackRttSample c stamps ack tv with
    | none => rtt' = c.incarnation.rtt
    | some observed =>
      RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, valid⟩
        (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample observed)

theorem sample_from_ack_observation_spec (c : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool),
      arrive.Conn.sample_from_ack iR iM eR eM c stamps ack =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := kact } } ∧
      (RttProofs.tcp rtt').Bounded ∧
      (c.incarnation.agreed.stamps = conn.Stamps.On →
        kact = false ∧
        (stamps = none → rtt' = c.incarnation.rtt) ∧
        (∀ v echo, stamps = some (v, echo) →
          arrive.Conn.sample iR iM eR eM { c with incarnation.karn := { c.incarnation.karn with active := false } } echo =
            ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } })) ∧
      (c.incarnation.agreed.stamps = conn.Stamps.Off →
        (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val →
          kact = false ∧
          arrive.Conn.sample_karn iR iM eR eM c =
            ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } }) ∧
        (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) →
          kact = c.incarnation.karn.active ∧ rtt' = c.incarnation.rtt ∧
            m = c.incarnation.min_rtt_sample)) ∧
      AckRttObservation iR iM eR eM c stamps ack rtt' hvalid := by
  unfold arrive.Conn.sample_from_ack
  cases hst : c.incarnation.agreed.stamps with
  | On =>
    have heta :
        ({ c with
           incarnation.agreed := { c.incarnation.agreed with stamps := conn.Stamps.On },
           incarnation.karn := { c.incarnation.karn with active := false } } : conn.Conn B E) =
        { c with incarnation.karn := { c.incarnation.karn with active := false } } := by
      rw [← hst]
    cases hss : stamps with
    | none =>
      refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, false, ?_, hbound,
        fun _ => ⟨rfl, fun _ => rfl, fun _ _ h => by cases h⟩,
        (fun h => by cases h), fun _ _ => by simp only [ackRttSample, hst]⟩
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, heta]
    | some p =>
      rcases p with ⟨v, echo⟩
      obtain ⟨rtt', m, hs, hbound', exactSample⟩ :=
        sample_total_spec iR iM eR eM { c with incarnation.karn := { c.incarnation.karn with active := false } } echo hvalid hbound
      refine ⟨rtt', m, false, ?_, hbound', fun _ => ⟨rfl, (fun h => by cases h), fun v0 e0 h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact hs⟩,
        (fun h => by cases h), ?_⟩
      · simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, heta, hs]
      · intro tv htv
        have tx : conn.Conn.tx_tsval iR iM eR eM
            { c with incarnation.karn := { c.incarnation.karn with active := false } } = ok tv := htv
        obtain ⟨rejected, observed⟩ := exactSample tv tx
        by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
        · simpa only [ackRttSample, hst, accepted, ↓reduceIte] using observed accepted
        · simpa only [ackRttSample, hst, accepted, ↓reduceIte] using rejected (by omega)
  | Off =>
    have heta : { c with incarnation.agreed := { c.incarnation.agreed with stamps := conn.Stamps.Off } } = c := by rw [← hst]
    by_cases hka : c.incarnation.karn.active && decide (ack >= c.incarnation.karn.seq)
    · have hkap : c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hka; exact hka
      obtain ⟨rtt', m, hk, hbound', rejected, observed⟩ := sample_karn_total_spec iR iM eR eM c hvalid hbound
      refine ⟨rtt', m, false, ?_, hbound', (fun h => by cases h), fun _ =>
        ⟨fun _ => ⟨rfl, hk⟩, fun h => absurd hkap h⟩, ?_⟩
      · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hka, heta, hk]
      · intro tv htv
        by_cases chronology : c.incarnation.karn.sent_at.val ≤ c.now.val
        · simpa only [ackRttSample, hst, hkap.1, hkap.2, chronology, true_and, ↓reduceIte] using
            observed chronology
        · simpa only [ackRttSample, hst, hkap.1, hkap.2, chronology, true_and, ↓reduceIte] using
            rejected (by omega)
    · have hkan : ¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) := by
        rintro ⟨h1, h2⟩; apply hka
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩
      refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.karn.active, ?_, hbound,
        (fun h => by cases h), fun _ => ⟨fun h => absurd h hkan, fun _ => ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hka, heta]
      · intro tv htv
        have absent : ¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val ∧
            c.incarnation.karn.sent_at.val ≤ c.now.val) := fun selected => hkan ⟨selected.1, selected.2.1⟩
        simp only [ackRttSample, hst, absent, ↓reduceIte]

theorem sample_from_ack_total_spec (c : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool),
      arrive.Conn.sample_from_ack iR iM eR eM c stamps ack =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := kact } } ∧
      (RttProofs.tcp rtt').Bounded ∧
      (c.incarnation.agreed.stamps = conn.Stamps.On →
        kact = false ∧
        (stamps = none → rtt' = c.incarnation.rtt) ∧
        (∀ v echo, stamps = some (v, echo) →
          arrive.Conn.sample iR iM eR eM { c with incarnation.karn := { c.incarnation.karn with active := false } } echo =
            ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } })) ∧
      (c.incarnation.agreed.stamps = conn.Stamps.Off →
        (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val →
          kact = false ∧
          arrive.Conn.sample_karn iR iM eR eM c =
            ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } }) ∧
        (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) →
          kact = c.incarnation.karn.active ∧ rtt' = c.incarnation.rtt ∧
            m = c.incarnation.min_rtt_sample)) := by
  obtain ⟨rtt', m, active, run, bounded, stampsOn, stampsOff, _⟩ :=
    sample_from_ack_observation_spec iR iM eR eM c stamps ack hvalid hbound
  exact ⟨rtt', m, active, run, bounded, stampsOn, stampsOff⟩

#print axioms sample_from_ack_observation_spec

/-- `handle_ece` keeps `ece_owed` and never clears the timer hold; it sets the
hold only on a cut at one segment (RFC 3168 section 6.1.2). -/
theorem handle_ece_hold {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    d.ecn.ece_owed = x.ecn.ece_owed ∧
    (x.ecn.timer_hold = true → d.ecn.timer_hold = true) ∧
    (d.ecn.timer_hold = true → x.ecn.timer_hold = true ∨
      (¬ (x.send.una.val < x.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) ∧
        x.congestion.cwnd.val ≤ x.congestion.mss.val)) := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← TcpLayerArrive.ok_inj h]; exact ⟨rfl, id, fun h => Or.inl h⟩
  rename_i hnoguard
  have hnotg : ¬ (x.send.una.val < x.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) := by
    intro hg; apply hnoguard
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hg with hg | hg
    · exact Or.inl (Or.inr hg)
    · exact Or.inr hg
  obtain ⟨flight, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h
  · rename_i hle
    have hlev : x.congestion.cwnd.val ≤ x.congestion.mss.val := hle
    obtain ⟨rto, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨self1, hself1, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨⟨i1, cc1⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    have he : self1.ecn =
        ({ x.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd x.send, timer_hold := true } :
          conn.EcnState) := by
      split at hself1
      · unfold conn.Conn.set_retransmit at hself1
        obtain ⟨t, -, hself1⟩ := TcpLayerArrive.bind_ok_inv hself1
        rw [← TcpLayerArrive.ok_inj hself1]
      · rw [← TcpLayerArrive.ok_inj hself1]
    rw [hm]
    dsimp only
    rw [he]
    exact ⟨rfl, fun _ => rfl, fun _ => Or.inr ⟨hnotg, hlev⟩⟩
  · obtain ⟨⟨ci, ci1, ci2, ci3, cr, ci4, ci5, cr1, cb_out⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    rw [hm]
    exact ⟨rfl, id, fun h => Or.inl h⟩

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec
#print axioms TcpLayerTopCloseArriveAckSpec.sample_from_ack_total_spec
end TcpLayerTopCloseArriveAckSpec
