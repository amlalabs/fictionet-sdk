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
import TcpLayer.Effect.Assemble.Remove
import TcpLayer.Effect.Assemble.Insert
import TcpLayer.Effect.Assemble.FirstFrom
import TcpLayer.Effect.Assemble.MergeFrom
import TcpLayer.Effect.Assemble.AddAt
import TcpLayer.Effect.Assemble.RunsAdd
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Arrive.HoldEnd
import TcpLayer.Effect.Arrive.HoldForRto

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

private theorem assemble_remove_total (rows : Slice assemble.Run) (len i count : Usize)
    (hlen : len.val ≤ rows.length)
    (hbound : i.val + count.val ≤ len.val) :
    ∃ left rows', assemble.remove rows len i count = ok (left, rows') ∧
      left.val = len.val - count.val ∧ rows'.length = rows.length := by
  by_cases h0 : count = 0#usize
  · have hcv : count.val = 0 := by rw [h0]; rfl
    exact ⟨len, rows, (TcpEffect.remove_effect rows len i count (len, rows)).mpr (.zero h0),
      by omega, rfl⟩
  · have hcount : 0 < count.val := by
      have : count.val ≠ 0 := fun hv => h0 (UScalar.eq_of_val_eq hv); omega
    have hloop : ∀ fuel (rs : Slice assemble.Run) (k : Usize),
        len.val - (k.val + count.val) ≤ fuel → len.val ≤ rs.length →
        k.val + count.val ≤ len.val →
        ∃ rs', TcpEffect.RemoveShiftRun len count rs k rs' ∧ rs'.length = rs.length := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs k hfuel hrslen hk
        have hmax := usize_max_ge_slice_len rs
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
        have hnot : ¬ (idx < len) := fun h => by have : idx.val < len.val := h; omega
        exact ⟨rs, .done (.mk hidx hnot), rfl⟩
      | succ fuel' ih =>
        intro rs k hfuel hrslen hk
        have hmax := usize_max_ge_slice_len rs
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
        by_cases hlt : idx < len
        · have hltv : idx.val < len.val := hlt
          obtain ⟨r, hr⟩ := slice_index_total rs idx (by omega)
          obtain ⟨s, hs, hslen⟩ := slice_update_total rs k r (by omega)
          have h1 : (1#usize).val = 1 := rfl
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := 1#usize) (by omega))
          obtain ⟨rs', hrec, hrlen⟩ := ih s k1 (by omega) (by omega) (by omega)
          exact ⟨rs', .step (.mk hidx hlt hr hs hk1) hrec, hrlen.trans hslen⟩
        · exact ⟨rs, .done (.mk hidx hlt), rfl⟩
    obtain ⟨rows1, hlp, hlen1⟩ := hloop len.val rows i (by omega) hlen hbound
    obtain ⟨left, hleft, hleftv⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := count) (by omega))
    exact ⟨left, rows1,
      (TcpEffect.remove_effect rows len i count (left, rows1)).mpr (.shifted h0 hlp hleft),
      hleftv.1, hlen1⟩

private theorem assemble_insert_total (rows : Slice assemble.Run) (len idx : Usize)
    (start stop : U64) (hidx_le : idx.val ≤ len.val) :
    ∃ (o : Option Usize) (left : Usize) (rows' : Slice assemble.Run),
      assemble.insert rows len idx start stop = ok ((o, left), rows') ∧
      (o = none → left = len) ∧
      (∀ k, o = some k → k.val < left.val) := by
  have hmax := usize_max_ge_slice_len rows
  have h1 : (1#usize).val = 1 := rfl
  by_cases hfull : len >= Slice.len rows
  · exact ⟨none, len, rows,
      (TcpEffect.insert_effect rows len idx start stop ((none, len), rows)).mpr (.full hfull),
      fun _ => rfl, fun _ h => by cases h⟩
  · have hlt_len : len.val < rows.length := by
      have hnot : ¬ (len.val ≥ (Slice.len rows).val) := hfull
      have hllen : (Slice.len rows).val = rows.length := by simp [Slice.len, Slice.length]
      omega
    have hloop : ∀ k (rs : Slice assemble.Run) (j : Usize),
        j.val - idx.val = k → idx.val ≤ j.val → j.val < rs.length →
        ∃ rs', TcpEffect.InsertShiftRun idx rs j rs' ∧ rs'.length = rs.length := by
      intro k
      induction k with
      | zero =>
        intro rs j hk hij hjlt
        have hnot : ¬ (j > idx) := fun h => by have : idx.val < j.val := h; omega
        exact ⟨rs, .done (.mk hnot), rfl⟩
      | succ k' ih =>
        intro rs j hk hij hjlt
        have hgt : j > idx := by scalar_tac
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec (x := j) (y := 1#usize) (by omega))
        obtain ⟨r, hr⟩ := slice_index_total rs i1 (by omega)
        obtain ⟨s, hs, hslen⟩ := slice_update_total rs j r hjlt
        obtain ⟨rs', hrec, hrlen⟩ := ih s i1 (by omega) (by omega) (by omega)
        exact ⟨rs', .step (.mk hgt hi1 hr hs) hrec, hrlen.trans hslen⟩
    obtain ⟨rows1, hr1, hr1len⟩ := hloop (len.val - idx.val) rows len rfl hidx_le hlt_len
    obtain ⟨rows2, hr2, _⟩ := slice_update_total rows1 idx { start := start, «end» := stop } (by omega)
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := len) (y := 1#usize) (by omega))
    exact ⟨some idx, i2, rows2,
      (TcpEffect.insert_effect rows len idx start stop ((some idx, i2), rows2)).mpr
        (.placed hfull hr1 hr2 hi2),
      (fun h => by cases h), fun k hk => by cases hk; omega⟩

private theorem assemble_first_from_total (rows : Slice assemble.Run) (len : Usize) (at_ : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ idx : Usize, assemble.first_from rows len at_ = ok idx ∧ idx.val ≤ len.val := by
  have hmax := usize_max_ge_slice_len rows
  have h1 : (1#usize).val = 1 := rfl
  have hloop : ∀ k (i : Usize), len.val - i.val = k → i.val ≤ len.val →
      ∃ idx : Usize, Loop.LoopFirst len (TcpEffect.FirstFromSkip rows at_)
          (TcpEffect.FirstFromHit rows at_) len i idx ∧ idx.val ≤ len.val := by
    intro k
    induction k with
    | zero =>
      intro i hk hi
      exact ⟨len, .none (fun j _ hj2 => by omega), Nat.le_refl _⟩
    | succ k' ih =>
      intro i hk hi
      have hlt : i.val < len.val := by omega
      obtain ⟨r, hr⟩ := slice_index_total rows i (by omega)
      by_cases hge : r.end >= at_
      · exact ⟨i, .hit (Nat.le_refl _) hlt (fun j _ hj2 => by omega) (.mk hr hge), hi⟩
      · obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
        obtain ⟨idx, hidx, hidx_le⟩ := ih i1 (by omega) (by omega)
        refine ⟨idx, ?_, hidx_le⟩
        cases hidx with
        | hit _ h2 hb hh =>
          refine .hit (by omega) h2 (fun j hj1 hj2 => ?_) hh
          by_cases hj : j.val = i.val
          · rw [UScalar.eq_of_val_eq hj]; exact .mk hr hge
          · exact hb j (by omega) hj2
        | none hall =>
          refine .none (fun j hj1 hj2 => ?_)
          by_cases hj : j.val = i.val
          · rw [UScalar.eq_of_val_eq hj]; exact .mk hr hge
          · exact hall j (by omega) hj2
  have h0 : (0#usize).val = 0 := rfl
  obtain ⟨idx, hidx, hidx_le⟩ := hloop len.val 0#usize (by omega) (Nat.zero_le _)
  exact ⟨idx, (TcpEffect.first_from_effect rows len at_ idx).mpr hidx, hidx_le⟩

private theorem assemble_merge_from_total (rs : Slice assemble.Run) (len i : Usize) (stop : U64)
    (hi : i.val < len.val) (hrslen : len.val ≤ rs.length) :
    ∃ hi' left rs', assemble.merge_from rs len i stop = ok ((hi', left), rs') ∧
      rs'.length = rs.length ∧ i.val < left.val := by
  have hmax := usize_max_ge_slice_len rs
  have h1 : (1#usize).val = 1 := rfl
  obtain ⟨ri, hri⟩ := slice_index_total rs i (by omega)
  obtain ⟨hv, hhv, -⟩ := TcpEffect.max64_exists stop ri.end
  obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
  have hloop : ∀ k (hi0 : U64) (gone j0 : Usize),
      len.val - j0.val = k → j0.val ≤ len.val → i.val + 1 + gone.val ≤ j0.val →
      ∃ hi' gone', TcpEffect.MergeFromLoopRun rs len j0 (hi0, gone) (hi', gone') ∧
        i.val + 1 + gone'.val ≤ len.val := by
    intro k
    induction k with
    | zero =>
      intro hi0 gone j0 hk0 hj0 hgone
      have hge : ¬ (j0 < len) := fun h => by have : j0.val < len.val := h; omega
      exact ⟨hi0, gone, .done (.past hge), by omega⟩
    | succ k' ih =>
      intro hi0 gone j0 hk0 hj0 hgone
      have hlt : j0 < len := by
        show j0.val < len.val; omega
      obtain ⟨run, hrun⟩ := slice_index_total rs j0 (by omega)
      by_cases hgt : run.start > hi0
      · exact ⟨hi0, gone, .done (.gap hlt hrun hgt), by omega⟩
      · obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (UScalar.add_spec (x := j0) (y := 1#usize) (by omega))
        obtain ⟨gone2, hg2, hg2v⟩ := ok_of_spec (UScalar.add_spec (x := gone) (y := 1#usize) (by omega))
        obtain ⟨hi', gone', hrec, hgle⟩ :=
          ih (if run.end > hi0 then run.end else hi0) gone2 j1 (by omega) (by omega) (by omega)
        exact ⟨hi', gone', .step (.mk hlt hrun hgt hg2 hj1) hrec, hgle⟩
  have h0 : (0#usize).val = 0 := rfl
  obtain ⟨hi', gone, hm, hgle⟩ :=
    hloop (len.val - j.val) hv 0#usize j rfl (by omega) (by omega)
  obtain ⟨left, rs1, hrem, hleftv, hrs1len⟩ :=
    assemble_remove_total rs len j gone hrslen (by omega)
  exact ⟨hi', left, rs1,
    (TcpEffect.merge_from_effect rs len i stop ((hi', left), rs1)).mpr
      (.mk hri hhv hj hm hrem),
    hrs1len, by omega⟩

private theorem assemble_add_at_total (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ (o : Option Usize) (left : Usize) (rows' : Slice assemble.Run),
      assemble.add_at rows len start stop = ok ((o, left), rows') ∧
      (o = none → left = len) ∧
      (∀ idx, o = some idx → idx.val < left.val) := by
  by_cases hge : start >= stop
  · exact ⟨none, len, rows,
      (TcpEffect.add_at_effect rows len start stop ((none, len), rows)).mpr (.empty hge),
      fun _ => rfl, fun _ h => by cases h⟩
  · obtain ⟨i, hi, hile⟩ := assemble_first_from_total rows len start hlen
    by_cases heq : i = len
    · obtain ⟨o, left, rows', hins, hnone, hsome⟩ :=
        assemble_insert_total rows len len start stop (Nat.le_refl _)
      exact ⟨o, left, rows',
        (TcpEffect.add_at_effect rows len start stop ((o, left), rows')).mpr
          (.append hge hi heq (by simpa [heq] using hins)),
        hnone, hsome⟩
    · have hilt : i.val < len.val := by
        have : i.val ≠ len.val := fun hv => heq (UScalar.eq_of_val_eq hv); omega
      obtain ⟨r, hr⟩ := slice_index_total rows i (by omega)
      by_cases hlt_s : stop < r.start
      · obtain ⟨o, left, rows', hins, hnone, hsome⟩ :=
          assemble_insert_total rows len i start stop hile
        exact ⟨o, left, rows',
          (TcpEffect.add_at_effect rows len start stop ((o, left), rows')).mpr
            (.before hge hi heq hr hlt_s hins),
          hnone, hsome⟩
      · by_cases hlt_st : start < r.start
        · obtain ⟨r1, back1, hmut1, hblen1⟩ := slice_index_mut_total rows i (by omega)
          obtain ⟨hi', left, rs2, hm, hrs2len, hileft⟩ :=
            assemble_merge_from_total (back1 { r1 with start := start }) len i stop hilt
              (by rw [hblen1]; exact hlen)
          obtain ⟨r2, back2, hmut2, _⟩ :=
            slice_index_mut_total rs2 i (by rw [hrs2len, hblen1]; exact Nat.lt_of_lt_of_le hilt hlen)
          exact ⟨some i, left, back2 { r2 with «end» := hi' },
            (TcpEffect.add_at_effect rows len start stop
              ((some i, left), back2 { r2 with «end» := hi' })).mpr
              (.extendLeft hge hi heq hr hlt_s hlt_st hmut1 hm hmut2),
            (fun h => by cases h), fun k hk => by cases hk; exact hileft⟩
        · obtain ⟨hi', left, rs1, hm, hrs1len, hileft⟩ :=
            assemble_merge_from_total rows len i stop hilt hlen
          obtain ⟨r1, back1, hmut1, _⟩ := slice_index_mut_total rs1 i (by omega)
          exact ⟨some i, left, back1 { r1 with «end» := hi' },
            (TcpEffect.add_at_effect rows len start stop
              ((some i, left), back1 { r1 with «end» := hi' })).mpr
              (.merge hge hi heq hr hlt_s hlt_st hm hmut1),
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
  exact ⟨core.option.Option.is_some at_, result,
    (TcpEffect.runs_add_effect eR eM r start stop (core.option.Option.is_some at_, result)).mpr
      (.mk run),
    inv, capacity⟩

private theorem first_hole_loop_total (rows : Slice assemble.Run) (len : Usize)
    (hlen : len.val ≤ rows.length) (max : U64) :
    ∀ fuel (cur : U64) (i : Usize), len.val - i.val ≤ fuel → i.val ≤ len.val →
      ∃ ab : U64 × U64, TcpEffect.FirstHoleLoopRun rows len max (cur, i) ab := by
  have h1u : (1#usize).val = 1 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro cur i hfuel _
    have hge : ¬ (i < len) := by change ¬ (i.val < len.val); omega
    exact ⟨(cur, max), .done (.past hge)⟩
  | succ k ih =>
    intro cur i hfuel hile
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      obtain ⟨run, hrun⟩ := slice_index_total rows i (by omega)
      have hmaxU := usize_max_ge_slice_len rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
      by_cases h1 : run.«end» <= cur
      · obtain ⟨ab, hrec⟩ := ih cur i1 (by omega) (by omega)
        exact ⟨ab, .step (.skip hlt hrun h1 hi1) hrec⟩
      · by_cases h2 : run.start > cur
        · obtain ⟨m, hm⟩ : ∃ m, seq.min64 run.start max = ok m := ⟨_, TcpEffect.min64_eq _ _⟩
          exact ⟨(cur, m), .done (.gap hlt hrun h1 h2 hm)⟩
        · by_cases h3 : run.«end» >= max
          · exact ⟨(max, max), .done (.covered hlt hrun h1 h2 h3)⟩
          · obtain ⟨ab, hrec⟩ := ih run.«end» i1 (by omega) (by omega)
            exact ⟨ab, .step (.advance hlt hrun h1 h2 h3 hi1) hrec⟩
    · exact ⟨(cur, max), .done (.past hlt)⟩

theorem runs_first_hole_total {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (fr max : U64)
    (hlen : r.len.val ≤ (lwE.view r.rows).length) :
    ∃ a b : U64, assemble.Runs.first_hole eR eM r fr max = ok (a, b) := by
  by_cases hge : fr >= max
  · exact ⟨fr, fr, (TcpEffect.runs_first_hole_effect eR eM r fr max (fr, fr)).mpr
      (.mk (lwE.as_ref r.rows) ((TcpEffect.first_hole_effect (lwE.view r.rows) r.len fr max (fr, fr)).mpr
        (.empty hge)))⟩
  · have h0u : (0#usize).val = 0 := rfl
    obtain ⟨⟨a, b⟩, hloop⟩ := first_hole_loop_total (lwE.view r.rows) r.len hlen max r.len.val fr 0#usize
      (by omega) (Nat.zero_le _)
    exact ⟨a, b, (TcpEffect.runs_first_hole_effect eR eM r fr max (a, b)).mpr
      (.mk (lwE.as_ref r.rows) ((TcpEffect.first_hole_effect (lwE.view r.rows) r.len fr max (a, b)).mpr
        (.scan hge hloop)))⟩

/-- SACK ingestion always returns on a well-formed scoreboard. It reports
whether new data was learned and may reset the fast recovery round counter. -/
theorem ingest_sack_blocks_total_spec (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : U8) (inspect : Bool) (new_una : U64)
    (hinv : TcpLayerSackInv.SackBoardInv lwE c)
    (huna_lim : c.incarnation.send.una.val < seq.LIMIT.val) :
    ∃ (learned : Bool) (sk : assemble.Runs E) (segments : U64) (mask : U8),
      let c' := { c with
        sacked := sk, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := mask }
      arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect new_una = ok (learned, c') ∧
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
          arrive.Conn.ingest_sack_blocks_loop eR eM sending runs sack inspect new_una limit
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
        have hnew : ∃ learned2 : Bool,
            (if (inspect && decide (¬ learned = true)) && decide (left > new_una) then do
              let i1 ← seq.max64 left runs.dropped
              let (lo, hi) ← assemble.Runs.first_hole eR eM runs i1 right
              let b ← if lo < hi then ok true else ok learned
              ok (runs, b)
            else ok (runs, learned)) = ok (runs, learned2) := by
          by_cases hcond : ((inspect && decide (¬ learned = true)) && decide (left > new_una)) = true
          · simp only [hcond, ↓reduceIte]
            obtain ⟨m, hm⟩ : ∃ m, seq.max64 left runs.dropped = ok m := ⟨_, TcpEffect.max64_eq _ _⟩
            obtain ⟨lo, hi, hhole⟩ := runs_first_hole_total eR eM lwE runs m right hruns.1
            by_cases hlt2 : lo < hi
            · exact ⟨true, by simp only [hm, bind_ok, hhole, uncurry_apply_pair, hlt2, ↓reduceIte]⟩
            · exact ⟨learned, by simp only [hm, bind_ok, hhole, uncurry_apply_pair, hlt2, ↓reduceIte]⟩
          · have hcondF : ((inspect && decide (¬ learned = true)) && decide (left > new_una)) = false :=
              Bool.eq_false_iff.mpr hcond
            exact ⟨learned, by simp only [hcondF, Bool.false_eq_true, ↓reduceIte]⟩
        obtain ⟨learned2, hisNew⟩ := hnew
        obtain ⟨runs', covered', learned', hrec, hruns', hcap'⟩ :=
          ih j' next
            (covered || ((left <= last) && (last < right)))
            learned2 (by omega) (by omega) hnextinv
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
      arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect new_una =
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

/-- The native estimator's input after Karn and timestamp selection. -/
def ackRttSample (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (tv : U32) : Option fictionet_core.rtt.TcpSample :=
  if c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val then
    if c.incarnation.karn.sent_at.val ≤ c.now.val then
      some { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
             retransmitted := false, timestamp_disambiguated := false }
    else none
  else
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
    | .Off => none

/-- An ACK's native RTT update, or the unchanged estimator when there is no sample. -/
def AckRttObservation (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (rtt' : fictionet_core.rtt.Tcp) (valid : (RttProofs.config c.incarnation.rtt_config).Valid) : Prop :=
  ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
    match ackRttSample c stamps ack tv with
    | none => rtt' = c.incarnation.rtt
    | some observed =>
      RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, valid⟩
        (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample observed)

/-- HyStart++ counting the sample `e` on the rounded row: `hyAcked` with the sample taken
when there is one. -/
private theorem sampled_rounded (c : conn.Conn B E) (ack : U64) (pass : Bool) (e : U64)
    (t : fictionet_core.rtt.Tcp) (m : Option U64) (k : conn.KarnRtt) :
    TcpEffect.sampled { c with
        incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k,
        incarnation.congestion := (TcpEffect.rounded c ack pass).incarnation.congestion } pass e =
      { c with
        incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k,
        incarnation.congestion := TcpEffect.hyAcked c.incarnation.congestion ack c.incarnation.send.max pass
          (if e != congestion.NO_RTT then some e else none) } := by
  unfold TcpEffect.sampled TcpEffect.hyAcked TcpEffect.rounded
  cases pass <;> by_cases taken : (e != congestion.NO_RTT) = true <;>
    simp only [taken, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The rounded row with no sample taken is `hyAcked` with none. -/
private theorem rounded_none (c : conn.Conn B E) (ack : U64) (pass : Bool) :
    TcpEffect.rounded c ack pass =
      { c with
        incarnation.rtt := c.incarnation.rtt, incarnation.min_rtt_sample := c.incarnation.min_rtt_sample,
        incarnation.karn := { c.incarnation.karn with active := c.incarnation.karn.active },
        incarnation.congestion := TcpEffect.hyAcked c.incarnation.congestion ack c.incarnation.send.max pass none } := by
  unfold TcpEffect.rounded TcpEffect.hyAcked
  cases pass <;> rfl

theorem sample_from_ack_observation_spec (c : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hiss : c.incarnation.send.iss.val + 1 ≤ U64.max) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (kact pass : Bool) (r : Option U64),
      arrive.Conn.sample_from_ack iR iM eR eM c stamps ack =
        ok { c with
          incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
          incarnation.karn := { c.incarnation.karn with active := kact },
          incarnation.congestion := TcpEffect.hyAcked c.incarnation.congestion ack c.incarnation.send.max pass r } ∧
      (∀ i, c.incarnation.send.iss + 1#u64 = ok i → pass = decide (ack > i)) ∧
      (RttProofs.tcp rtt').Bounded ∧
      (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val →
        kact = false ∧
        ∃ e, arrive.Conn.sample_karn iR iM eR eM (TcpEffect.rounded c ack pass) =
          ok (e, { c with
            incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
            incarnation.karn := { c.incarnation.karn with active := false },
            incarnation.congestion := (TcpEffect.rounded c ack pass).incarnation.congestion })) ∧
      (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) →
        kact = c.incarnation.karn.active ∧
        (c.incarnation.agreed.stamps = conn.Stamps.On →
          (stamps = none → rtt' = c.incarnation.rtt) ∧
          (∀ v echo, stamps = some (v, echo) →
            ∃ e, arrive.Conn.sample iR iM eR eM (TcpEffect.rounded c ack pass) echo =
              ok (e, { c with
                incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
                incarnation.karn := c.incarnation.karn,
                incarnation.congestion := (TcpEffect.rounded c ack pass).incarnation.congestion }))) ∧
        (c.incarnation.agreed.stamps = conn.Stamps.Off →
          rtt' = c.incarnation.rtt ∧ m = c.incarnation.min_rtt_sample)) ∧
      AckRttObservation iR iM eR eM c stamps ack rtt' hvalid := by
  obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.add_spec (x := c.incarnation.send.iss) (y := 1#u64)
    (by simpa using hiss))
  have passOf : ∀ i', c.incarnation.send.iss + 1#u64 = ok i' → decide (ack > i) = decide (ack > i') := by
    intro i' hi'; rw [hi] at hi'; obtain rfl := TcpLayerArrive.ok_inj hi'; rfl
  set pass := decide (ack > i) with hpass
  have roundedTx : ∀ tv, conn.Conn.tx_tsval iR iM eR eM (TcpEffect.rounded c ack pass) = ok tv →
      conn.Conn.tx_tsval iR iM eR eM c = ok tv := fun _ h => h
  by_cases hka : c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val
  · obtain ⟨rtt', m, e, hk, hbound', rejected, observed⟩ :=
      sample_karn_total_spec iR iM eR eM (TcpEffect.rounded c ack pass) hvalid hbound
    have run := ((TcpEffect.sample_from_ack_effect iR iM eR eM c _ stamps ack).mpr
      (.timed hi hka.1 hka.2 hk)).trans
      (congrArg ok (sampled_rounded c ack pass e rtt' m { c.incarnation.karn with active := false }))
    refine ⟨rtt', m, false, pass, _, run, passOf, hbound', (fun _ => ⟨rfl, e, hk⟩), (fun h => absurd hka h), ?_⟩
    intro tv _
    by_cases chronology : c.incarnation.karn.sent_at.val ≤ c.now.val
    · simpa only [ackRttSample, TcpEffect.rounded, hka.1, hka.2, chronology, and_self, ↓reduceIte] using
        (observed chronology).1
    · simpa only [ackRttSample, TcpEffect.rounded, hka.1, hka.2, chronology, and_self, ↓reduceIte] using
        (rejected (by show c.now.val < c.incarnation.karn.sent_at.val; omega)).1
  · have skip : c.incarnation.karn.active = false ∨ ack < c.incarnation.karn.seq := by
      cases ha : c.incarnation.karn.active
      · exact Or.inl rfl
      · right
        have : ¬ c.incarnation.karn.seq.val ≤ ack.val := fun le => hka ⟨ha, le⟩
        show ack.val < c.incarnation.karn.seq.val
        omega
    cases hst : c.incarnation.agreed.stamps with
    | On =>
      cases hss : stamps with
      | none =>
        have run := ((TcpEffect.sample_from_ack_effect iR iM eR eM c _ none ack).mpr
          (.unechoed hi skip hst rfl)).trans (congrArg ok (rounded_none c ack pass))
        refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.karn.active, pass, none,
          run, passOf, hbound,
          (fun h => absurd h hka), fun _ => ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ _ h => by cases h⟩,
            fun h => by cases h⟩,
          fun _ _ => by simp only [ackRttSample, hka, hst, ↓reduceIte]⟩
      | some p =>
        rcases p with ⟨v, echo⟩
        obtain ⟨rtt', m, e, hs, hbound', exactSample⟩ :=
          sample_total_spec iR iM eR eM (TcpEffect.rounded c ack pass) echo hvalid hbound
        have run := ((TcpEffect.sample_from_ack_effect iR iM eR eM c _ (some (v, echo)) ack).mpr
          (.echoed hi skip hst rfl hs)).trans
          (congrArg ok (sampled_rounded c ack pass e rtt' m c.incarnation.karn))
        refine ⟨rtt', m, c.incarnation.karn.active, pass, _, run, passOf,
          hbound', (fun h => absurd h hka), fun _ => ⟨rfl, fun _ => ⟨(fun h => by cases h),
            fun v0 e0 h => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨e, hs⟩⟩,
            fun h => by cases h⟩, ?_⟩
        intro tv htv
        have tx : conn.Conn.tx_tsval iR iM eR eM (TcpEffect.rounded c ack pass) = ok tv := htv
        obtain ⟨rejected, observed⟩ := exactSample tv tx
        by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
        · simpa only [ackRttSample, TcpEffect.rounded, hka, hst, accepted, ↓reduceIte] using
            (observed accepted).1
        · simpa only [ackRttSample, TcpEffect.rounded, hka, hst, accepted, ↓reduceIte] using
            (rejected (by omega)).1
    | Off =>
      have run := ((TcpEffect.sample_from_ack_effect iR iM eR eM c _ stamps ack).mpr
        (.untimed hi skip hst)).trans (congrArg ok (rounded_none c ack pass))
      refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.karn.active, pass, none,
        run, passOf, hbound,
        (fun h => absurd h hka), fun _ => ⟨rfl, (fun h => by cases h), fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
      intro tv _
      simp only [ackRttSample, hka, hst, ↓reduceIte]

theorem sample_from_ack_total_spec (c : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hiss : c.incarnation.send.iss.val + 1 ≤ U64.max) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (kact pass : Bool) (r : Option U64),
      arrive.Conn.sample_from_ack iR iM eR eM c stamps ack =
        ok { c with
          incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
          incarnation.karn := { c.incarnation.karn with active := kact },
          incarnation.congestion := TcpEffect.hyAcked c.incarnation.congestion ack c.incarnation.send.max pass r } ∧
      (∀ i, c.incarnation.send.iss + 1#u64 = ok i → pass = decide (ack > i)) ∧
      (RttProofs.tcp rtt').Bounded ∧
      (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val →
        kact = false ∧
        ∃ e, arrive.Conn.sample_karn iR iM eR eM (TcpEffect.rounded c ack pass) =
          ok (e, { c with
            incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
            incarnation.karn := { c.incarnation.karn with active := false },
            incarnation.congestion := (TcpEffect.rounded c ack pass).incarnation.congestion })) ∧
      (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) →
        kact = c.incarnation.karn.active ∧
        (c.incarnation.agreed.stamps = conn.Stamps.On →
          (stamps = none → rtt' = c.incarnation.rtt) ∧
          (∀ v echo, stamps = some (v, echo) →
            ∃ e, arrive.Conn.sample iR iM eR eM (TcpEffect.rounded c ack pass) echo =
              ok (e, { c with
                incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
                incarnation.karn := c.incarnation.karn,
                incarnation.congestion := (TcpEffect.rounded c ack pass).incarnation.congestion }))) ∧
        (c.incarnation.agreed.stamps = conn.Stamps.Off →
          rtt' = c.incarnation.rtt ∧ m = c.incarnation.min_rtt_sample)) := by
  obtain ⟨rtt', m, active, pass, r, run, passOf, bounded, covered, uncovered, _⟩ :=
    sample_from_ack_observation_spec iR iM eR eM c stamps ack hvalid hbound hiss
  exact ⟨rtt', m, active, pass, r, run, passOf, bounded, covered, uncovered⟩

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
    simp only [TcpEffect.hold_for_rto_eq, bind_ok, uncurry_apply_pair] at h
    obtain ⟨self1, hself1, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨⟨i1, cc1⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    have he : self1.ecn =
        ({ x.ecn with
            cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd x.send, timer_hold := true,
            hold_end := TcpEffect.holdEndFrom x.ecn (TcpEffect.rtoFromNow x) } :
          conn.EcnState) := by
      split at hself1
      · rewrite [conn.Conn.set_retransmit_eq] at hself1
        cases TcpLayerArrive.ok_inj hself1; rfl
      · cases TcpLayerArrive.ok_inj hself1; rfl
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
