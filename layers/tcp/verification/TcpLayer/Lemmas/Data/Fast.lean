import TcpLayer.Lemmas.Data.Tick
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec
/-! # Per-function `*_spec` lemmas for SACK ingest, scoreboard queries, `sack_recovery`, `unsent`, and `be32`

Total, invariant-independent per-function specifications for:
* `assemble.Runs.add`, `arrive.Conn.ingest_sack`
* `arrive.Conn.time_wait_again` (when `state ≠ .TimeWait`)
* `conn.Conn.unsent`, `be32`
* `assemble.Runs.lost_edge`, `assemble.Runs.pipe`, `assemble.Runs.first_hole`
* `congestion.sack_window`, `arrive.Conn.sack_recovery`

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas and `TcpLayerSackInv`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataFast

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (RunsInv SackBoardInv SliceRunsOk runsInv_to_sliceRunsOk)

/-! ## `assemble.Runs.add` and `arrive.Conn.ingest_sack` -/

theorem runs_add_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ added r', assemble.Runs.add eR eM r start stop = ok (added, r') ∧
      RunsInv lw r' lo hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length :=
  TcpLayerTopCloseArriveAckSpec.runs_add_total eR eM lw r start stop lo hi hinv hlo hhi

/-- A failed insertion of a nonempty range advances the drop boundary to
the greater of its previous value and the attempted end. -/
theorem runs_add_drop {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (start stop : U64) (added : Bool)
    (run : assemble.Runs.add eR eM r start stop = ok (added, r')) :
    r'.dropped = if !added && decide (start < stop)
      then if r.dropped < stop then stop else r.dropped else r.dropped := by
  unfold assemble.Runs.add at run
  obtain ⟨⟨at_, next⟩, atRun, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨reported, rfl⟩ := Prod.mk.inj (ok_inj run)
  have raw := atRun
  unfold assemble.Runs.add_at at raw
  obtain ⟨back, read, _⟩ := lw.as_mut r.rows
  rw [read, bind_ok] at raw
  obtain ⟨⟨⟨index, len⟩, updated⟩, inserted, _⟩ := bind_ok_inv raw
  have actual := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop read inserted
  rw [atRun] at actual
  obtain ⟨rfl, rows⟩ := Prod.mk.inj (ok_inj actual)
  rw [← reported, rows]
  cases at_ <;> rfl

theorem arrive_ingest_sack_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspect : Bool)
    (hinv : SackBoardInv lwE c)
    (huna_lt : c.incarnation.send.una.val < 2 ^ 62) :
    ∃ (learned : Bool) (c' : conn.Conn B E),
      arrive.Conn.ingest_sack_blocks bR bM eR eM c sack sack_len inspect = ok (learned, c') ∧
      c' = { c with
              sacked := c'.sacked,
              incarnation.send_cold.ep_seg_sent := c'.incarnation.send_cold.ep_seg_sent,
              incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      SackBoardInv lwE c' ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨learned, sacked, segments, mask, run, inv, size, deferred, _⟩ :=
    TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec bR bM eR eM lwE c
      sack sack_len inspect hinv (by rw [limit]; exact huna_lt)
  exact ⟨learned, _, run, rfl, inv, size, deferred⟩

/-! ## `arrive.Conn.time_wait_again` (when `state ≠ .TimeWait`), `conn.Conn.unsent`, `be32` -/

theorem arrive_time_wait_again_ne_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize)
    (hne : c.incarnation.state ≠ .TimeWait) :
    arrive.Conn.time_wait_again bR bM eR eM c flags sequence text = ok c := by
  unfold arrive.Conn.time_wait_again
  cases hst : c.incarnation.state with
  | TimeWait => exact absurd hst hne
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [bind_ok, uncurry_apply_pair, arrive_has_spec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [← hst]

theorem conn_unsent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM c = ok u ∧
      u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) := by
  unfold conn.Conn.unsent
  obtain ⟨sent, hsent, hsentv⟩ := ok_of_spec (sub0_spec c.incarnation.send.next c.incarnation.send.una)
  obtain ⟨u, hu, huv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) sent)
  simp only [hsent, lift, hu, bind_ok]
  refine ⟨u, rfl, ?_⟩
  rw [huv, cast_usize_u64, hsentv]

theorem be32_spec (bytes : Slice U8) (at_ : Usize) (hfit : at_.val + 4 ≤ bytes.length) :
    ∃ w : U32, be32 bytes at_ = ok w := by
  unfold be32
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hlen_le : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds
    rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  obtain ⟨b0, hb0, -⟩ := ok_of_spec (Slice.index_usize_spec bytes at_ (by omega))
  obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by rw [usize_max_eq]; omega))
  obtain ⟨b1, hb1, -⟩ := ok_of_spec (Slice.index_usize_spec bytes a1 (by omega))
  obtain ⟨a2, ha2, ha2v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 2#usize) (by rw [usize_max_eq]; omega))
  obtain ⟨b2, hb2, -⟩ := ok_of_spec (Slice.index_usize_spec bytes a2 (by omega))
  obtain ⟨a3, ha3, ha3v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 3#usize) (by rw [usize_max_eq]; omega))
  obtain ⟨b3, hb3, -⟩ := ok_of_spec (Slice.index_usize_spec bytes a3 (by omega))
  simp only [hb0, ha1, hb1, ha2, hb2, ha3, hb3, bind_ok]
  exact ⟨_, rfl⟩

/-! ## Scoreboard totality (`lost_edge`, `pipe`, `first_hole`) and `arrive.Conn.sack_recovery` -/

theorem assemble_lost_edge_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (mss : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hmss : mss.val ≤ 65535)
    (hspan : hi - lo ≤ 2 ^ 31) :
    ∃ edge : U64, assemble.Runs.lost_edge eR eM r mss = ok edge ∧ edge.val ≤ hi := by
  unfold assemble.Runs.lost_edge assemble.lost_edge
  rw [lw.as_ref r.rows, bind_ok]
  set rows := lw.view r.rows
  have hok : SliceRunsOk rows.val r.len.val lo hi := runsInv_to_sliceRunsOk hinv
  have hrl : rows.val.length = rows.length := rfl
  have h1s : (1#usize).val = 1 := rfl
  have h1u : (1#u64).val = 1 := rfl
  have h2u : (2#u64).val = 2 := rfl
  have h3u : (3#u64).val = 3 := rfl
  have h0u : (0#u64).val = 0 := rfl
  have h0s : (0#usize).val = 0 := rfl
  have hloop : ∀ (fuel : Nat) (i : Usize) (ab ar : U64),
      i.val ≤ r.len.val → i.val ≤ fuel →
      ar.val ≤ 2 →
      (∀ j (hj : j < r.len.val), j = i.val →
        ab.val + (rows.val[j]'(Nat.lt_of_lt_of_le hj hok.le_len)).start.val ≤ hi) →
      (i.val = r.len.val → ab.val = 0) →
      ∃ e : U64, assemble.lost_edge_loop rows mss r.dropped ab ar i = ok e ∧ e.val ≤ hi := by
    intro fuel
    induction fuel with
    | zero =>
      intro i ab ar hi_le hfuel _ _ _
      unfold assemble.lost_edge_loop
      have h0 : ¬ (i > 0#usize) := fun h => by have : 0 < i.val := h; omega
      simp only [h0, ↓reduceIte]
      exact ⟨0#u64, rfl, Nat.zero_le _⟩
    | succ fuel ih =>
      intro i ab ar hi_le hfuel har hab hab0
      unfold assemble.lost_edge_loop
      by_cases hgt : i > 0#usize
      · have hgtv : 0 < i.val := hgt
        simp only [hgt, ↓reduceIte]
        obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := 1#usize) (by omega))
        obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec rows i1 (by have := hok.le_len; omega))
        have hrb := hok.bounds i1.val (by omega)
        rw [← hrunv] at hrb
        -- the octets counted so far lie above this run (the runs are apart)
        have habEnd : ab.val + run.«end».val ≤ hi := by
          by_cases hil : i.val < r.len.val
          · have hap := hok.apart i1.val (by omega)
            rw [← hrunv] at hap
            have hnext := hab (i1.val + 1) (by omega) (by omega)
            omega
          · have := hab0 (by omega)
            omega
        obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (UScalar.sub_spec (x := run.«end») (y := run.start) (by omega))
        obtain ⟨ab1, hab1, hab1v⟩ := ok_of_spec
          (UScalar.add_spec (x := ab) (y := d) (by rw [u64_scalar_max_val]; omega))
        have count : ∃ ar1 : U64,
            (if r.dropped ≤ run.start then ar + 1#u64 else ok ar) = ok ar1 := by
          by_cases eligible : r.dropped ≤ run.start
          · obtain ⟨next, added, _⟩ := ok_of_spec
              (UScalar.add_spec (x := ar) (y := 1#u64) (by rw [u64_scalar_max_val]; omega))
            exact ⟨next, by simpa only [eligible, ↓reduceIte] using added⟩
          · exact ⟨ar, by simp only [eligible, ↓reduceIte]⟩
        obtain ⟨ar1, har1⟩ := count
        rw [hi1, bind_ok, hrun, bind_ok, hd, bind_ok, hab1, bind_ok, har1, bind_ok]
        by_cases hge3 : ar1 >= 3#u64
        · simp only [hge3, ↓reduceIte]
          exact ⟨run.start, rfl, by omega⟩
        · simp only [hge3, ↓reduceIte]
          obtain ⟨m2, hm2, -⟩ := ok_of_spec
            (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [h2u, u64_scalar_max_val]; omega))
          rw [hm2, bind_ok]
          by_cases hgt2 : (mss > 0#u64) && (ab1 > m2)
          · simp only [hgt2, ↓reduceIte]
            exact ⟨run.start, rfl, by omega⟩
          · simp only [hgt2, ↓reduceIte]
            have har1_le : ar1.val ≤ 2 := by have : ¬ 3 ≤ ar1.val := hge3; omega
            refine ih i1 ab1 ar1 (by omega) (by omega) har1_le (fun j hj hji => ?_)
              (fun _ => by omega)
            subst hji
            rw [← hrunv]
            omega
      · simp only [hgt, ↓reduceIte]
        exact ⟨0#u64, rfl, Nat.zero_le _⟩
  exact hloop r.len.val r.len 0#u64 0#u64 (Nat.le_refl _) (Nat.le_refl _) (by omega)
    (fun _ _ hji => by omega) (fun _ => h0u)

theorem assemble_hole_pipe_spec (from_ to_ edge rxt : U64)
    (hle : from_.val ≤ to_.val) (hspan : to_.val - from_.val ≤ 2 ^ 31) :
    ∃ p : U64, assemble.hole_pipe from_ to_ edge rxt = ok p ∧
      p.val ≤ 2 * (to_.val - from_.val) := by
  unfold assemble.hole_pipe
  obtain ⟨m1, hm1, hm1v⟩ := max64_spec from_ edge
  obtain ⟨live, hlive, hlivev⟩ := ok_of_spec (sub0_spec to_ m1)
  obtain ⟨m2, hm2, hm2v⟩ := min64_spec to_ rxt
  obtain ⟨ag, hag, hagv⟩ := ok_of_spec (sub0_spec m2 from_)
  obtain ⟨p, hp, hpv⟩ := ok_of_spec
    (UScalar.add_spec (x := live) (y := ag) (by rw [u64_scalar_max_val]; omega))
  rw [hm1, bind_ok, hlive, bind_ok, hm2, bind_ok, hag, bind_ok, hp]
  exact ⟨p, rfl, by omega⟩

theorem assemble_pipe_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (una max_ edge rxt : U64)
    (hinv : RunsInv lw r una.val max_.val)
    (hle : una.val ≤ max_.val)
    (hspan : max_.val - una.val ≤ 2 ^ 31) :
    ∃ p : U64, assemble.Runs.pipe eR eM r una max_ edge rxt = ok p ∧
      p.val ≤ 2 * (max_.val - una.val) := by
  unfold assemble.Runs.pipe assemble.pipe
  rw [lw.as_ref r.rows, bind_ok]
  set rows := lw.view r.rows
  have storageBound : rows.length ≤ Usize.max := Slice.length_ineq rows
  have hok : SliceRunsOk rows.val r.len.val una.val max_.val := runsInv_to_sliceRunsOk hinv
  have hrl : rows.val.length = rows.length := rfl
  have h1s : (1#usize).val = 1 := rfl
  have h0s : (0#usize).val = 0 := rfl
  have h0u : (0#u64).val = 0 := rfl
  have hloop : ∀ (fuel : Nat) (i : Usize) (pipe from_ : U64),
      i.val ≤ r.len.val → r.len.val - i.val ≤ fuel →
      una.val ≤ from_.val → from_.val ≤ max_.val →
      (∀ (hi : i.val < r.len.val), from_.val ≤ (rows.val[i.val]'(Nat.lt_of_lt_of_le hi hok.le_len)).start.val) →
      pipe.val ≤ 2 * (from_.val - una.val) →
      ∃ p f : U64, assemble.pipe_loop rows r.len edge rxt pipe from_ i = ok (p, f) ∧
        una.val ≤ f.val ∧ f.val ≤ max_.val ∧ p.val ≤ 2 * (f.val - una.val) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i pipe from_ hi_le hfuel huf hfm _ hple
      unfold assemble.pipe_loop
      have hge : ¬ (i < r.len) := fun hlt => by have : i.val < r.len.val := hlt; omega
      simp only [hge, ↓reduceIte]
      exact ⟨pipe, from_, rfl, huf, hfm, hple⟩
    | succ fuel ih =>
      intro i pipe from_ hi_le hfuel huf hfm hnext hple
      unfold assemble.pipe_loop
      by_cases hlt : i < r.len
      · have hltv : i.val < r.len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec rows i (by have := hok.le_len; omega))
        have hrb := hok.bounds i.val hltv
        rw [← hrunv] at hrb
        have hfr_le : from_.val ≤ run.start.val := by
          have := hnext hltv; rwa [← hrunv] at this
        obtain ⟨hp1, hhp1, hhp1v⟩ := assemble_hole_pipe_spec from_ run.start edge rxt hfr_le (by omega)
        obtain ⟨pipe1, hpipe1, hpipe1v⟩ := ok_of_spec
          (UScalar.add_spec (x := pipe) (y := hp1) (by rw [u64_scalar_max_val]; omega))
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
          (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
        rw [hrun, bind_ok, hhp1, bind_ok, hpipe1, bind_ok, hi1, bind_ok]
        apply ih i1 pipe1 run.«end» (by omega) (by omega) (by omega) hrb.2.2 _ (by omega)
        intro hi1_lt
        have hap := hok.apart i.val (by omega)
        rw [← hrunv] at hap
        have hidx : i1.val = i.val + 1 := by omega
        have heq_el : rows.val[i1.val]'(Nat.lt_of_lt_of_le hi1_lt hok.le_len) =
            rows.val[i.val + 1]'(Nat.lt_of_lt_of_le (by omega) hok.le_len) := by
          congr 1
        rw [heq_el]; omega
      · simp only [hlt, ↓reduceIte]
        exact ⟨pipe, from_, rfl, huf, hfm, hple⟩
  obtain ⟨p0, f0, hlp, hf_ge, hf_le, hp0_le⟩ :=
    hloop r.len.val 0#usize 0#u64 una (by omega) (by omega) (Nat.le_refl _) hle
      (fun h0 => (hok.bounds 0 h0).1) (by omega)
  obtain ⟨tail, htail, htailv⟩ := assemble_hole_pipe_spec f0 max_ edge rxt hf_le (by omega)
  obtain ⟨p, hp, hpv⟩ := ok_of_spec
    (UScalar.add_spec (x := p0) (y := tail) (by rw [u64_scalar_max_val]; omega))
  simp only [hlp, htail, hp, bind_ok, uncurry_apply_pair]
  exact ⟨p, rfl, by omega⟩

theorem assemble_first_hole_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (from_ max_ : U64)
    (hlen : r.len.val ≤ (lw.view r.rows).length) :
    ∃ a b : U64, assemble.Runs.first_hole eR eM r from_ max_ = ok (a, b) := by
  unfold assemble.Runs.first_hole assemble.first_hole
  rw [lw.as_ref r.rows, bind_ok]
  set rows := lw.view r.rows
  have storageBound : rows.length ≤ Usize.max := Slice.length_ineq rows
  by_cases hge : from_ >= max_
  · simp only [hge, ↓reduceIte]; exact ⟨from_, from_, rfl⟩
  · simp only [hge, ↓reduceIte]
    have h1s : (1#usize).val = 1 := rfl
    have h0s : (0#usize).val = 0 := rfl
    have hloop : ∀ (fuel : Nat) (i : Usize) (cur : U64),
        i.val ≤ r.len.val → r.len.val - i.val ≤ fuel →
        ∃ a b : U64, assemble.first_hole_loop rows r.len max_ cur i = ok (a, b) := by
      intro fuel
      induction fuel with
      | zero =>
        intro i cur hi_le hfuel
        unfold assemble.first_hole_loop
        have hge' : ¬ (i < r.len) := fun hlt => by have : i.val < r.len.val := hlt; omega
        simp only [hge', ↓reduceIte]; exact ⟨cur, max_, rfl⟩
      | succ fuel ih =>
        intro i cur hi_le hfuel
        unfold assemble.first_hole_loop
        by_cases hlt : i < r.len
        · have hltv : i.val < r.len.val := hlt
          simp only [hlt, ↓reduceIte]
          obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by omega))
          rw [hrun, bind_ok]
          by_cases h1 : run.«end» <= cur
          · simp only [h1, ↓reduceIte]
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
              (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
            rw [hi1, bind_ok]
            exact ih i1 cur (by omega) (by omega)
          · simp only [h1, ↓reduceIte]
            by_cases h2 : run.start > cur
            · simp only [h2, ↓reduceIte]
              obtain ⟨m, hm, -⟩ := min64_spec run.start max_
              rw [hm, bind_ok]; exact ⟨cur, m, rfl⟩
            · simp only [h2, ↓reduceIte]
              by_cases h3 : run.«end» >= max_
              · simp only [h3, ↓reduceIte]; exact ⟨max_, max_, rfl⟩
              · simp only [h3, ↓reduceIte]
                obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
                  (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
                rw [hi1, bind_ok]
                exact ih i1 run.«end» (by omega) (by omega)
        · simp only [hlt, ↓reduceIte]; exact ⟨cur, max_, rfl⟩
    exact hloop r.len.val 0#usize from_ (by omega) (by omega)

theorem congestion_sack_window_spec (c : congestion.Congestion) (flight pipe : U64) :
    ∃ c', congestion.sack_window c flight pipe = ok c' ∧
      c' = { c with cwnd := c'.cwnd } ∧
      (0 < c.cwnd.val → 0 < c.ssthresh.val → 0 < c'.cwnd.val) := by
  unfold congestion.sack_window
  obtain ⟨diff, hdiff, hdiffv⟩ := ok_of_spec (sub0_spec flight pipe)
  set s1 := core.num.U64.saturating_add c.ssthresh diff
  have hs1v : s1.val = min (UScalar.max .U64) (c.ssthresh.val + diff.val) :=
    core.num.U64.saturating_add_val_eq c.ssthresh diff
  have hmax : UScalar.max .U64 = 2 ^ 64 - 1 := u64_scalar_max_val
  obtain ⟨cw, hcw, hcwv⟩ := min64_spec c.cwnd s1
  rw [hdiff, bind_ok]
  simp only [lift, bind_ok]
  rw [hcw, bind_ok]
  exact ⟨{ c with cwnd := cw }, rfl, rfl, fun hc hs => by
    rw [hcwv, hs1v, hmax]; exact Nat.lt_min.mpr ⟨hc, by omega⟩⟩

theorem arrive_sack_recovery_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hinv : SackBoardInv lwE c)
    (hle : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hspan : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 2 ^ 31)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c', arrive.Conn.sack_recovery bR bM eR eM c = ok c' ∧
      c' = { c with
              incarnation.resend := c'.incarnation.resend,
              incarnation.congestion := c'.incarnation.congestion,
              incarnation.send_cold := c'.incarnation.send_cold } ∧
      c'.incarnation.congestion = { c.incarnation.congestion with cwnd := c'.incarnation.congestion.cwnd } ∧
      (0 < c.incarnation.congestion.cwnd.val → 0 < c.incarnation.congestion.ssthresh.val → 0 < c'.incarnation.congestion.cwnd.val) := by
  unfold arrive.Conn.sack_recovery
  obtain ⟨edge, hedge, -⟩ := assemble_lost_edge_spec lwE c.sacked c.incarnation.congestion.mss
    c.incarnation.send.una.val c.incarnation.send.max.val (TcpLayerSackInv.runsInv_mono hinv (Nat.le_succ _) (Nat.le_refl _)) hmss hspan
  obtain ⟨pipe, hpipe, hpipe_le⟩ := assemble_pipe_spec lwE c.sacked c.incarnation.send.una c.incarnation.send.max
    edge c.incarnation.send_cold.rxt (TcpLayerSackInv.runsInv_mono hinv (Nat.le_succ _) (Nat.le_refl _)) hle hspan
  obtain ⟨fl, hfl, hflv⟩ := congestion_flight_spec c.incarnation.send.una c.incarnation.send.max
  obtain ⟨cg, hcg, hcgeq, hcg_pos⟩ := congestion_sack_window_spec c.incarnation.congestion fl pipe
  rw [hedge, bind_ok, hpipe, bind_ok, hfl, bind_ok, hcg, bind_ok]
  cases hr : c.incarnation.resend with
  | First =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact ⟨_, rfl, rfl, hcgeq, hcg_pos⟩
  | No | Lost =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap_ep : c.incarnation.send_cold.ep_seg_sent >= c.incarnation.send_cold.ep_seg_budget
    · simp only [hcap_ep, ↓reduceIte]
      exact ⟨_, rfl, rfl, hcgeq, hcg_pos⟩
    · simp only [hcap_ep, ↓reduceIte]
      obtain ⟨pm, hpm, hpmv⟩ := ok_of_spec
        (UScalar.add_spec (x := pipe) (y := c.incarnation.congestion.mss) (by rw [u64_scalar_max_val]; omega))
      rw [hpm, bind_ok]
      by_cases hlt : c.incarnation.congestion.ssthresh < pm
      · simp only [hlt, ↓reduceIte]
        exact ⟨_, rfl, rfl, hcgeq, hcg_pos⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨m1, hm1, -⟩ := max64_spec c.incarnation.send.una c.incarnation.send_cold.rxt
        obtain ⟨h0, h1, hfh⟩ := assemble_first_hole_spec lwE c.sacked m1 edge hinv.len_le
        simp only [hm1, hfh, bind_ok, uncurry_apply_pair]
        by_cases hge : h0 >= h1
        · simp only [hge, ↓reduceIte]
          exact ⟨_, rfl, rfl, hcgeq, hcg_pos⟩
        · simp only [hge, ↓reduceIte]
          have hpipe_le_sst : pipe.val ≤ c.incarnation.congestion.ssthresh.val := by
            have : ¬ c.incarnation.congestion.ssthresh.val < pm.val := hlt; omega
          obtain ⟨rm, hrm, -⟩ := ok_of_spec
            (UScalar.sub_spec (x := c.incarnation.congestion.ssthresh) (y := pipe) hpipe_le_sst)
          rw [hrm, bind_ok]
          exact ⟨_, rfl, rfl, hcgeq, hcg_pos⟩

#print axioms runs_add_spec
#print axioms runs_add_drop
#print axioms arrive_ingest_sack_spec
#print axioms arrive_time_wait_again_ne_spec
#print axioms conn_unsent_spec
#print axioms be32_spec
#print axioms assemble_lost_edge_spec
#print axioms assemble_hole_pipe_spec
#print axioms assemble_pipe_spec
#print axioms assemble_first_hole_spec
#print axioms congestion_sack_window_spec
#print axioms arrive_sack_recovery_spec

end TcpLayerTopDataFast
