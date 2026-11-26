import TcpLayerTopCloseArriveCcSpec
import TcpLayerSackRecovery

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `advance_una_inner`, `duplicate`, and `arrive_ack_with`

Total, named-projection Aeneas `*_spec` lemmas for the synchronized non-`TimeWait`
ACK-processing pipeline:
1. `ring_consume_spec` (totality, `RingWf`, and `ringByteAt` shift)
2. `runs_prune_below_total`, `runs_lost_edge_total`, `runs_pipe_total`, `runs_first_hole_total`
3. `sack_recovery_total_spec`, `recovery_acked_total_spec`, `recovery_ack_total_spec`
4. `advance_una_cubic_total_spec`, `advance_una_cold_total_spec`, `advance_una_inner_total_spec`
5. `duplicate_total_spec`
6. `arrive_ack_with_sync_total_spec` (full `arrive.Conn.arrive_ack_with` on
   `Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section Helpers

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem usize_max_ge_slice_len {α : Type} (s : Slice α) :
    s.length ≤ UScalar.max UScalarTy.Usize := by
  have hb := s.len.hBounds
  rw [UScalar.max_def]
  simp only [Slice.len_val, Slice.length] at hb ⊢
  omega

private theorem slice_index_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  exact ⟨x, hx, hxv⟩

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

private theorem seq_min64_total (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val :=
  seq_min64_spec a b

private theorem seq_max64_total (a b : U64) : ∃ v, seq.max64 a b = ok v ∧ v.val = max a.val b.val :=
  seq_max64_spec a b

private theorem rto_ms_total {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ rto : U64, conn.Conn.rto_ms iR iM eR eM c = ok rto :=
  conn_rto_ms_spec iR iM eR eM c

private theorem set_retransmit_total {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∃ tm : conn.Timers, conn.Conn.set_retransmit iR iM eR eM c at_ = ok { c with timers := tm } ∧
      tm.retransmit = at_ ∧ tm.ack = c.timers.ack ∧ tm.time_wait = c.timers.time_wait ∧
      tm.persist = c.timers.persist ∧ tm.idle = c.timers.idle ∧
      tm.wake.val = min at_.val
        (min c.timers.ack.val (min c.timers.time_wait.val (min c.timers.persist.val c.timers.idle.val))) := by
  unfold conn.Conn.set_retransmit
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopCloseArriveAckSpec.timers_settle_spec { c.timers with retransmit := at_ }
  refine ⟨{ c.timers with retransmit := at_, wake := w }, by simp only [hw, bind_ok],
    rfl, rfl, rfl, rfl, rfl, hwv⟩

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
    exact ⟨rows, by simp only [hi, bind_ok, hnot, ↓reduceIte], rfl⟩
  | succ fuel' ih =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      obtain ⟨r, hr, _⟩ := slice_index_total rows i (by omega)
      obtain ⟨s, hs, hslen⟩ := slice_update_total rows k r (by omega)
      have h1 : (1#usize).val = 1 := rfl
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := 1#usize) (by omega))
      obtain ⟨rows', hrec, hrlen⟩ := ih s k1 (by omega) (by omega) (by omega)
      exact ⟨rows', by simp only [hi, bind_ok, hlt, ↓reduceIte, hr, hs, hk1, hrec], hrlen.trans hslen⟩
    · exact ⟨rows, by simp only [hi, bind_ok, hlt, ↓reduceIte], rfl⟩

/-! ## 1. `ring.Ring.consume` totality, `RingWf`, and `ringByteAt` shift -/

theorem ring_consume_spec {B : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (count : Usize)
    (hwf : RingWf lwB r) :
    let taken : Nat := min count.val r.len.val
    ∃ r' : ring.Ring B, ring.Ring.consume iR iM r count = ok r' ∧
      r'.storage = r.storage ∧
      r'.len.val = r.len.val - taken ∧
      RingWf lwB r' ∧
      ∀ k, k < r'.len.val → ringByteAt lwB r' k = ringByteAt lwB r (k + taken) := by
  intro taken
  unfold ring.Ring.consume
  rw [lwB.as_ref r.storage, bind_ok]
  set cap := Slice.len (lwB.view r.storage)
  have hcap_val : cap.val = (lwB.view r.storage).length := by simp [cap, Slice.len, Slice.length]
  obtain ⟨hcap_half, hlen_le, hst_lt, hcap0⟩ := hwf
  set takenU : Usize := if count < r.len then count else r.len
  have htaken_eq : (if count < r.len then ok count else ok r.len) = ok takenU := by
    dsimp only [takenU]; split <;> rfl
  have htaken_val : takenU.val = min count.val r.len.val := by
    dsimp only [takenU]
    by_cases h : count < r.len
    · have hv : count.val < r.len.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (count.val < r.len.val) := h; simp only [h, ↓reduceIte]; omega
  obtain ⟨newLen, hnewLen, hnewLenV⟩ := ok_of_spec (UScalar.sub_spec (x := r.len) (y := takenU) (by omega))
  by_cases hcap_pos : cap > 0#usize
  · have hcp : 0 < (lwB.view r.storage).length := by
      have : (0#usize).val < cap.val := hcap_pos; have h0 : (0#usize).val = 0 := rfl; omega
    have hst_lt' : r.start.val < (lwB.view r.storage).length := hst_lt hcp
    have humax : Usize.max = UScalar.max UScalarTy.Usize := by
      simp [Usize.max_def, UScalar.max_def, Usize.numBits, UScalarTy.numBits]
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := r.start) (y := takenU) (by omega))
    have hwrap : ∃ newStart : Usize, ring.wrap i1 cap = ok newStart ∧
        newStart.val = (r.start.val + takenU.val) % (lwB.view r.storage).length ∧
        newStart.val < (lwB.view r.storage).length := by
      unfold ring.wrap
      by_cases hlt : i1 < cap
      · have hltv : i1.val < cap.val := hlt
        refine ⟨i1, by simp [hlt], ?_, by omega⟩
        rw [Nat.mod_eq_of_lt (by omega)]; exact hi1v
      · have hgev : cap.val ≤ i1.val := by have : ¬ (i1.val < cap.val) := hlt; omega
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := i1) (y := cap) hgev)
        refine ⟨d, by simp [hlt, hd], ?_, by omega⟩
        have hmod : (r.start.val + takenU.val) % (lwB.view r.storage).length =
            (r.start.val + takenU.val - (lwB.view r.storage).length) % (lwB.view r.storage).length := by
          have : r.start.val + takenU.val = (r.start.val + takenU.val - (lwB.view r.storage).length) + (lwB.view r.storage).length := by omega
          conv_lhs => rw [this]
          exact Nat.add_mod_right _ _
        rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨newStart, hwr, hwrv, hwr_lt⟩ := hwrap
    refine ⟨{ r with start := newStart, len := newLen }, ?_, rfl, by dsimp only [taken]; omega,
      ⟨hcap_half, by dsimp only; omega, fun _ => hwr_lt, fun h0 => by dsimp only at h0; omega⟩, ?_⟩
    · simp only [htaken_eq, bind_ok, hnewLen, hcap_pos, ↓reduceIte, hi1, hwr]
    · intro k _
      unfold ringByteAt
      have hne0 : (lwB.view r.storage).length ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, hwrv]
      have hidx : ((r.start.val + takenU.val) % (lwB.view r.storage).length + k) % (lwB.view r.storage).length =
          (r.start.val + (k + min count.val r.len.val)) % (lwB.view r.storage).length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, htaken_val]
        congr 1; omega
      rw [hidx]
  · have hcz : (lwB.view r.storage).length = 0 := by
      have : ¬ ((0#usize).val < cap.val) := hcap_pos; have h0 : (0#usize).val = 0 := rfl; omega
    obtain ⟨hs0, hl0⟩ := hcap0 hcz
    refine ⟨{ r with len := newLen }, ?_, rfl, by dsimp only [taken]; omega,
      ⟨hcap_half, by dsimp only; omega, fun h => by dsimp only at h; omega, fun _ => ⟨hs0, by dsimp only; omega⟩⟩,
      fun k hk => by dsimp only at hk; omega⟩
    simp only [htaken_eq, bind_ok, hnewLen, hcap_pos, ↓reduceIte]

/-! ## 2. SACK scoreboard total specs (`prune_below`, `lost_edge`, `pipe`, `first_hole`) -/

theorem runs_prune_below_total {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (ack : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hle : lo ≤ ack.val) (_hhi : ack.val ≤ hi) :
    ∃ r', assemble.Runs.prune_below eR eM r ack = ok r' ∧
      TcpLayerSackInv.RunsInv lwE r' ack.val hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length := by
  obtain ⟨back, hmut, _⟩ := lwE.as_mut r.rows
  have hlen : r.len.val ≤ (lwE.view r.rows).length := hinv.1
  have hmax := usize_max_ge_slice_len (lwE.view r.rows)
  have h1 : (1#usize).val = 1 := rfl
  have h0 : (0#usize).val = 0 := rfl
  have hloop : ∀ k (d : Usize), r.len.val - d.val = k → d.val ≤ r.len.val →
      ∃ drop : Usize, assemble.prune_below_loop (lwE.view r.rows) r.len ack d = ok drop ∧
        drop.val ≤ r.len.val := by
    intro k
    induction k with
    | zero =>
      intro d hk hd
      rw [assemble.prune_below_loop]
      have hnot : ¬ (d < r.len) := by intro h; have : d.val < r.len.val := h; omega
      exact ⟨d, by simp [hnot], hd⟩
    | succ k' ih =>
      intro d hk hd
      rw [assemble.prune_below_loop]
      have hlt : d < r.len := by scalar_tac
      obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view r.rows) d (by omega)
      by_cases hle' : run.end <= ack
      · obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (UScalar.add_spec (x := d) (y := 1#usize) (by omega))
        obtain ⟨drop, hdrop, hdrople⟩ := ih d1 (by omega) (by omega)
        exact ⟨drop, by simp only [hlt, ↓reduceIte, hrun, bind_ok, hle', hd1, hdrop], hdrople⟩
      · exact ⟨d, by simp only [hlt, ↓reduceIte, hrun, bind_ok, hle', ↓reduceIte], hd⟩
  obtain ⟨drop, hdrop, hdrople⟩ := hloop r.len.val 0#usize (by omega) (Nat.zero_le _)
  have hrem : ∃ left s1, assemble.remove (lwE.view r.rows) r.len 0#usize drop = ok (left, s1) ∧
      left.val ≤ s1.length ∧ s1.length = (lwE.view r.rows).length := by
    unfold assemble.remove
    by_cases hd0 : drop = 0#usize
    · exact ⟨r.len, lwE.view r.rows, by simp [hd0], hlen, rfl⟩
    · have hdpos : 0 < drop.val := by
        have : drop.val ≠ 0 := fun hv => hd0 (UScalar.eq_of_val_eq hv); omega
      obtain ⟨s1, hs1, hs1len⟩ := remove_loop_total r.len drop hdpos r.len.val (lwE.view r.rows) 0#usize
        (by omega) hlen (by omega)
      obtain ⟨left, hleft, hleftv⟩ := ok_of_spec (UScalar.sub_spec (x := r.len) (y := drop) hdrople)
      exact ⟨left, s1, by simp only [hd0, ↓reduceIte, hs1, bind_ok, hleft], by omega, hs1len⟩
  obtain ⟨left, s1, hrem, hleft_le, hs1len⟩ := hrem
  have hpb : ∃ s2, assemble.prune_below (lwE.view r.rows) r.len ack = ok (left, s2) := by
    unfold assemble.prune_below
    rw [hdrop, bind_ok, hrem, bind_ok]
    simp only [uncurry_apply_pair]
    by_cases hpos : left > 0#usize
    · have hposv : 0 < left.val := hpos
      obtain ⟨r0, hr0, _⟩ := slice_index_total s1 0#usize (by omega)
      simp only [hpos, ↓reduceIte, hr0, bind_ok]
      by_cases hst : r0.start < ack
      · obtain ⟨r1, back1, hmut1, _⟩ := slice_index_mut_total s1 0#usize (by omega)
        exact ⟨back1 { r1 with start := ack }, by simp only [hst, ↓reduceIte, hmut1, bind_ok, bind_tc_ok, uncurry_apply_pair]⟩
      · exact ⟨s1, by simp [hst]⟩
    · exact ⟨s1, by simp [hpos]⟩
  obtain ⟨s2, hs2⟩ := hpb
  have hok : assemble.Runs.prune_below eR eM r ack = ok { rows := back s2, len := left } := by
    unfold assemble.Runs.prune_below
    simp only [hmut, bind_ok, uncurry_apply_pair, hs2]
  obtain ⟨hinv', hcap'⟩ := TcpLayerSackInv.runs_prune_below_inv lwE r { rows := back s2, len := left }
    ack lo hi hinv hok
  rw [Nat.max_eq_right hle] at hinv'
  exact ⟨{ rows := back s2, len := left }, hok, hinv', hcap'⟩

private theorem lost_edge_loop_total (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (hhi : hi ≤ seq.LIMIT.val) (mss : U64) (hmss : mss.val ≤ 65535) :
    ∀ fuel (above_bytes above_runs : U64) (i : Usize),
      i.val ≤ fuel → i.val ≤ len.val →
      above_bytes.val ≤ 2 * mss.val → above_runs.val ≤ 2 →
      ∃ edge : U64, assemble.lost_edge_loop rows mss above_bytes above_runs i = ok edge ∧
        edge.val ≤ hi := by
  have h0u : (0#usize).val = 0 := rfl
  have h1u : (1#usize).val = 1 := rfl
  have h1_64 : (1#u64).val = 1 := rfl
  have h2_64 : (2#u64).val = 2 := rfl
  have h3_64 : (3#u64).val = 3 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro above_bytes above_runs i hfuel _ _ _
    have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by omega)
    rw [assemble.lost_edge_loop]; subst hi0
    exact ⟨0#u64, by simp, Nat.zero_le _⟩
  | succ k ih =>
    intro above_bytes above_runs i hfuel hile hab har
    rw [assemble.lost_edge_loop]
    by_cases hpos : i > 0#usize
    · have hpv : 0 < i.val := hpos
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := 1#usize) (by omega))
      have hi1_lt : i1.val < len.val := by omega
      have hlen_le : len.val ≤ rows.length := hok.le_len
      obtain ⟨run, hrun, hrun_eq⟩ := slice_index_total rows i1 (by omega)
      have hb := hok.bounds i1.val hi1_lt
      have hrun_lo : lo ≤ run.start.val := by simpa [hrun_eq] using hb.1
      have hrun_lt : run.start.val < run.«end».val := by simpa [hrun_eq] using hb.2.1
      have hrun_hi : run.«end».val ≤ hi := by simpa [hrun_eq] using hb.2.2
      have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := run.«end») (y := run.start) (by omega))
      obtain ⟨ab1, hab1, hab1v⟩ := ok_of_spec
        (UScalar.add_spec (x := above_bytes) (y := i2) (by rw [u64_max_eq]; omega))
      obtain ⟨ar1, har1, har1v⟩ := ok_of_spec
        (UScalar.add_spec (x := above_runs) (y := 1#u64) (by rw [u64_max_eq]; omega))
      simp only [hpos, ↓reduceIte, hi1, bind_ok, hrun, hi2, hab1, har1]
      by_cases h3 : ar1 >= 3#u64
      · exact ⟨run.start, by simp [h3], by omega⟩
      · have har1_le : ar1.val ≤ 2 := by
          have : ¬ (3 ≤ ar1.val) := h3; omega
        obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
          (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [u64_max_eq, h2_64]; omega))
        simp only [h3, ↓reduceIte, hi3, bind_ok]
        by_cases hgt : ab1 > i3
        · exact ⟨run.start, by simp [hgt], by omega⟩
        · have hab1_le : ab1.val ≤ 2 * mss.val := by
            have : ¬ (i3.val < ab1.val) := hgt; rw [hi3v, h2_64] at this; omega
          obtain ⟨edge, hedge, hed_le⟩ := ih ab1 ar1 i1 (by omega) (by omega) hab1_le har1_le
          exact ⟨edge, by simp only [hgt, ↓reduceIte, hedge], hed_le⟩
    · exact ⟨0#u64, by simp [hpos], Nat.zero_le _⟩

theorem runs_lost_edge_total {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hhi : hi ≤ seq.LIMIT.val)
    (mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ edge : U64, assemble.Runs.lost_edge eR eM r mss = ok edge ∧ edge.val ≤ hi := by
  unfold assemble.Runs.lost_edge assemble.lost_edge
  rw [lwE.as_ref, bind_ok]
  exact lost_edge_loop_total (lwE.view r.rows) r.len lo hi
    (TcpLayerSackInv.runsInv_to_sliceRunsOk hinv) hhi mss hmss r.len.val 0#u64 0#u64 r.len
    (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _) (by decide)

private theorem hole_pipe_total (fr to_ edge rxt : U64)
    (hle : fr.val ≤ to_.val) (hdiff : to_.val - fr.val ≤ seq.LIMIT.val) :
    ∃ h : U64, assemble.hole_pipe fr to_ edge rxt = ok h ∧ h.val ≤ 2 * (to_.val - fr.val) := by
  unfold assemble.hole_pipe
  obtain ⟨m1, hm1, hm1v⟩ := seq_max64_total fr edge
  obtain ⟨live, hlive, hlivev⟩ := seq_sub0_spec to_ m1
  obtain ⟨m2, hm2, hm2v⟩ := seq_min64_total to_ rxt
  obtain ⟨again, hagain, hagainv⟩ := seq_sub0_spec m2 fr
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  obtain ⟨sum, hsum, hsumv⟩ := ok_of_spec
    (UScalar.add_spec (x := live) (y := again) (by rw [u64_max_eq]; omega))
  exact ⟨sum, by simp only [hm1, bind_ok, hlive, hm2, hagain, hsum], by omega⟩

private theorem pipe_loop_total (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (_hlo_hi : lo ≤ hi) (hhi : hi ≤ seq.LIMIT.val) (edge rxt : U64) :
    ∀ fuel (pipe fr : U64) (i : Usize),
      len.val - i.val ≤ fuel → i.val ≤ len.val →
      lo ≤ fr.val → fr.val ≤ hi →
      (∀ h : i.val < len.val, fr.val ≤ (rows.val[i.val]'(Nat.lt_of_lt_of_le h hok.le_len)).start.val) →
      pipe.val ≤ 2 * (fr.val - lo) →
      ∃ p fr' : U64, assemble.pipe_loop rows len edge rxt pipe fr i = ok (p, fr') ∧
        lo ≤ fr'.val ∧ fr'.val ≤ hi ∧ p.val ≤ 2 * (fr'.val - lo) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pipe fr i hfuel hile hfr_lo hfr_hi _ hpipe
    have hge : ¬ (i < len) := by change ¬ (i.val < len.val); omega
    rw [assemble.pipe_loop]
    exact ⟨pipe, fr, by simp [hge], hfr_lo, hfr_hi, hpipe⟩
  | succ k ih =>
    intro pipe fr i hfuel hile hfr_lo hfr_hi hfr_next hpipe
    rw [assemble.pipe_loop]
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      have hlen_le : len.val ≤ rows.length := hok.le_len
      obtain ⟨run, hrun, hrun_eq⟩ := slice_index_total rows i (by omega)
      have hb := hok.bounds i.val hltv
      have hrun_lt : run.start.val < run.«end».val := by simpa [hrun_eq] using hb.2.1
      have hrun_hi : run.«end».val ≤ hi := by simpa [hrun_eq] using hb.2.2
      have hfr_le : fr.val ≤ run.start.val := by simpa [hrun_eq] using hfr_next hltv
      have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      obtain ⟨hp, hhp, hhpv⟩ := hole_pipe_total fr run.start edge rxt hfr_le (by omega)
      obtain ⟨pipe1, hpipe1, hpipe1v⟩ := ok_of_spec
        (UScalar.add_spec (x := pipe) (y := hp) (by rw [u64_max_eq]; omega))
      have hmaxU := usize_max_ge_slice_len rows
      have h1u : (1#usize).val = 1 := rfl
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
      have hnext' : ∀ h : i2.val < len.val,
          run.«end».val ≤ (rows.val[i2.val]'(Nat.lt_of_lt_of_le h hok.le_len)).start.val := by
        intro h
        have hlen_val : len.val ≤ rows.val.length := hok.le_len
        have hap := hok.apart i.val (by omega)
        have hidx : i.val + 1 = i2.val := by omega
        have hrun_end : run.«end».val = (rows.val[i.val]'(by omega)).«end».val := by simp [hrun_eq]
        have hnxt_eq : (rows.val[i.val + 1]'(by omega)).start.val =
            (rows.val[i2.val]'(Nat.lt_of_lt_of_le h hok.le_len)).start.val := by
          congr 1; simp [hidx]
        omega
      obtain ⟨p, fr', hrec, h1, h2, h3⟩ := ih pipe1 run.«end» i2 (by omega) (by omega)
        (by omega) hrun_hi hnext' (by omega)
      exact ⟨p, fr', by simp only [hlt, ↓reduceIte, hrun, bind_ok, hhp, hpipe1, hi2, hrec], h1, h2, h3⟩
    · exact ⟨pipe, fr, by simp [hlt], hfr_lo, hfr_hi, hpipe⟩

theorem runs_pipe_total {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (una max edge rxt : U64)
    (hinv : TcpLayerSackInv.RunsInv lwE r una.val max.val)
    (hle : una.val ≤ max.val) (hmax : max.val ≤ seq.LIMIT.val) :
    ∃ pipe : U64, assemble.Runs.pipe eR eM r una max edge rxt = ok pipe ∧
      pipe.val ≤ 2 * (max.val - una.val) := by
  unfold assemble.Runs.pipe assemble.pipe
  rw [lwE.as_ref, bind_ok]
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  have h0_64 : (0#u64).val = 0 := rfl
  have h0u : (0#usize).val = 0 := rfl
  obtain ⟨p, fr', hloop, hfr_lo, hfr_hi, hp_le⟩ :=
    pipe_loop_total (lwE.view r.rows) r.len una.val max.val hok hle hmax edge rxt
      r.len.val 0#u64 una 0#usize (by omega) (Nat.zero_le _) (Nat.le_refl _) hle
      (fun h => (hok.bounds 0 h).1) (by omega)
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  obtain ⟨hp, hhp, hhpv⟩ := hole_pipe_total fr' max edge rxt hfr_hi (by omega)
  obtain ⟨tot, htot, htotv⟩ := ok_of_spec
    (UScalar.add_spec (x := p) (y := hp) (by rw [u64_max_eq]; omega))
  exact ⟨tot, by simp only [hloop, bind_ok, uncurry_apply_pair, hhp, htot], by omega⟩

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
      obtain ⟨run, hrun, _⟩ := slice_index_total rows i (by omega)
      have hmaxU := usize_max_ge_slice_len rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
      simp only [hlt, ↓reduceIte, hrun, bind_ok]
      by_cases h1 : run.«end» <= cur
      · obtain ⟨a, b, hrec⟩ := ih cur i1 (by omega) (by omega)
        exact ⟨a, b, by simp only [h1, ↓reduceIte, hi1, bind_ok, hrec]⟩
      · by_cases h2 : run.start > cur
        · obtain ⟨m, hm, _⟩ := seq_min64_total run.start max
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

private theorem smoothed_rtt_total (t : fictionet_core.rtt.Tcp) :
    ∃ o : Option U64, fictionet_core.rtt.Tcp.smoothed_rtt t = ok o := by
  unfold fictionet_core.rtt.Tcp.smoothed_rtt
  cases h : t.estimate with
  | none => exact ⟨none, rfl⟩
  | some est =>
    have hnz : fictionet_core.rtt.SCALE.val ≠ 0 := by unfold fictionet_core.rtt.SCALE; decide
    obtain ⟨q, hq, _⟩ := ok_of_spec (UScalar.div_ceil.spec est.smoothed.upper fictionet_core.rtt.SCALE hnz)
    exact ⟨some (UScalar.cast .U64 q), by simp only [core.num.U128.div_ceil, hq, bind_ok, lift]⟩

private theorem begin_data_total (t : fictionet_core.rtt.Tcp)
    (hbound : (RttProofs.tcp t).Bounded) :
    ∃ t' : fictionet_core.rtt.Tcp, fictionet_core.rtt.Tcp.begin_data t = ok t' ∧
      (RttProofs.tcp t').Bounded := by
  obtain ⟨t', ht', heq⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec t)
  refine ⟨t', ht', ?_⟩
  rw [heq]
  exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp t) hbound

private theorem timeWaitSaved_none_total :
    ∃ tws : conn.TimeWaitSaved, conn.TimeWaitSaved.NONE = ok tws ∧ tws.active = false := by
  have hc : ∃ c, congestion.Congestion.new conn.DEFAULT_MSS_V4 = ok c := by
    unfold congestion.Congestion.new congestion.initial_window congestion.LARGEST_WINDOW conn.DEFAULT_MSS_V4
    have h1 : (65535#u64 <<< 14#i32 : Result U64) = ok 1073725440#u64 := rfl
    have h2 : (4#u64 * 536#u64 : Result U64) = ok 2144#u64 := rfl
    have h3 : (536#u64 > 2190#u64) = false := by decide
    have h4 : (536#u64 > 1095#u64) = false := by decide
    exact ⟨_, by simp only [h3, h4, h2, h1, Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl⟩
  have ht : ∃ t, fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT = ok t := by
    unfold fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT
    exact ⟨_, by simp only [lift, bind_ok]; rfl⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨t, ht⟩ := ht
  unfold conn.TimeWaitSaved.NONE
  rw [hc, bind_ok, ht, bind_ok]
  exact ⟨_, rfl, rfl⟩

end Helpers

/-! ## 2. SACK recovery (`sack_recovery`, `recovery_acked`, `recovery_ack`) -/

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sack_window_total_spec (c : congestion.Congestion) (flight pipe : U64) :
    ∃ cw' : U64, congestion.sack_window c flight pipe = ok { c with cwnd := cw' } ∧
      cw'.val ≤ c.cwnd.val := by
  unfold congestion.sack_window
  obtain ⟨i, hi, _⟩ := seq_sub0_spec flight pipe
  obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total c.cwnd (core.num.U64.saturating_add c.ssthresh i)
  exact ⟨i2, by simp only [hi, bind_ok, lift, hi2], by rw [hi2v]; omega⟩

theorem sack_recovery_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (huna_max : c.send.una.val ≤ c.send.max.val) (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' rm' : U64),
      arrive.Conn.sack_recovery iR iM eR eM c = ok
        { c with
          resend := rs,
          congestion := { c.congestion with cwnd := cw' },
          send_cold := { c.send_cold with room := rm', sack_resent := 0#u64 } } ∧
      cw'.val ≤ c.congestion.cwnd.val ∧
      (c.resend = conn.Resend.First → rs = conn.Resend.First) := by
  unfold arrive.Conn.sack_recovery
  obtain ⟨edge, hedge, _⟩ := runs_lost_edge_total eR eM lwE c.sacked c.send.una.val c.send.max.val
    hsacked hmax_lim c.congestion.mss hwf.1
  obtain ⟨pipe, hpipe, hpipe_le⟩ := runs_pipe_total eR eM lwE c.sacked c.send.una c.send.max edge
    c.send_cold.rxt hsacked huna_max hmax_lim
  obtain ⟨fl, hfl, _⟩ := seq_sub0_spec c.send.max c.send.una
  have hflight : congestion.flight c.send.una c.send.max = ok fl := by
    unfold congestion.flight; exact hfl
  obtain ⟨cw', hcw', hcwle⟩ := sack_window_total_spec c.congestion fl pipe
  simp only [hedge, bind_ok, hpipe, hflight, hcw']
  cases hrs : c.resend with
  | First =>
    exact ⟨conn.Resend.First, cw', c.send_cold.room, by simp only [bind_ok, uncurry_apply_pair, ↓reduceIte],
      hcwle, fun _ => rfl⟩
  | No | Lost =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    by_cases hbud : c.send_cold.ep_seg_sent >= c.send_cold.ep_seg_budget
    · exact ⟨conn.Resend.No, cw', c.send_cold.room, by simp [hbud], hcwle, fun h => by cases h⟩
    · have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      have hm := hwf.1
      obtain ⟨pm, hpm, hpmv⟩ := ok_of_spec
        (UScalar.add_spec (x := pipe) (y := c.congestion.mss) (by rw [u64_max_eq]; omega))
      simp only [hbud, ↓reduceIte, hpm, bind_ok]
      by_cases hlt : c.congestion.ssthresh < pm
      · exact ⟨conn.Resend.No, cw', c.send_cold.room, by simp [hlt], hcwle, fun h => by cases h⟩
      · obtain ⟨i1, hi1, _⟩ := seq_max64_total c.send.una c.send_cold.rxt
        obtain ⟨a, b, hfh⟩ := runs_first_hole_total eR eM lwE c.sacked i1 edge hsacked.len_le
        simp only [hlt, ↓reduceIte, hi1, bind_ok, hfh, uncurry_apply_pair]
        by_cases hge : a >= b
        · exact ⟨conn.Resend.No, cw', c.send_cold.room, by simp [hge], hcwle, fun h => by cases h⟩
        · have hge_pm : pm.val ≤ c.congestion.ssthresh.val := by
            have : ¬ (c.congestion.ssthresh.val < pm.val) := hlt; omega
          obtain ⟨i4, hi4, _⟩ := ok_of_spec (UScalar.sub_spec (x := c.congestion.ssthresh) (y := pipe) (by omega))
          exact ⟨conn.Resend.Lost, cw', i4, by simp only [hge, ↓reduceIte, hi4, bind_ok], hcwle,
            fun h => by cases h⟩

theorem recovery_acked_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (huna_max : c.send.una.val ≤ c.send.max.val) (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' : U64) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_acked iR iM eR eM c = ok
        { c with
          resend := rs,
          congestion := { c.congestion with cwnd := cw' },
          karn := { c.karn with active := ka },
          send_cold := sc } ∧
      sc.urgent = c.send_cold.urgent ∧ sc.urgent_active = c.send_cold.urgent_active ∧
      sc.rxt = c.send_cold.rxt ∧ sc.path_mss = c.send_cold.path_mss ∧
      sc.ts_bytes_at = c.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.send_cold.ts_bytes ∧
      sc.ts_offset = c.send_cold.ts_offset ∧
      (ka = true → c.karn.active = true) := by
  unfold arrive.Conn.recovery_acked
  cases hrec : c.congestion.recovery with
  | None | Timeout =>
    refine ⟨conn.Resend.No, c.congestion.cwnd, c.karn.active, c.send_cold, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← hrec]
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases hrep : c.congestion.repair with
    | Sack =>
      have hc_eq : ({ c with congestion := { c.congestion with recovery := .Fast, repair := .Sack } } : conn.Conn B E) = c := by
        rw [← hrec, ← hrep]
      obtain ⟨rs, cw', rm', hsr, _, _⟩ := sack_recovery_total_spec iR iM eR eM lwE c hsacked huna_max hmax_lim hwf
      refine ⟨rs, cw', c.karn.active, { c.send_cold with room := rm', sack_resent := 0#u64 }, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      rw [hc_eq, hsr]
      congr 1; simp only [hrec, hrep]
    | Partial =>
      have hc_eq : ({ c.congestion with recovery := .Fast, repair := .Partial } : congestion.Congestion) =
          { c.congestion with cwnd := c.congestion.cwnd } := by rw [← hrec, ← hrep]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hc_eq]
      by_cases hcond : (c.send.una >= c.send_cold.rxt) && (c.send_cold.ep_seg_sent < c.send_cold.ep_seg_budget)
      · exact ⟨conn.Resend.First, c.congestion.cwnd, false, { c.send_cold with ep_partial := .Seen },
          by simp only [hcond, ↓reduceIte]; congr 1; simp only [hrec, hrep],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun h => by cases h)⟩
      · exact ⟨conn.Resend.No, c.congestion.cwnd, false, { c.send_cold with ep_partial := .Seen },
          by simp only [hcond, Bool.false_eq_true, ↓reduceIte]; congr 1; simp only [hrec, hrep],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun h => by cases h)⟩

theorem recovery_ack_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (acked ack : U64)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (huna_max : c.send.una.val ≤ c.send.max.val) (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_ack iR iM eR eM c acked ack = ok
        { c with
          cold_mask := cm, resend := rs, congestion := cg,
          karn := { c.karn with active := ka }, send_cold := sc } ∧
      CongestionWf cg c.cc.cubic ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      sc.urgent = c.send_cold.urgent ∧ sc.urgent_active = c.send_cold.urgent_active ∧
      sc.rxt = c.send_cold.rxt ∧ sc.path_mss = c.send_cold.path_mss ∧
      sc.ts_bytes_at = c.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.send_cold.ts_bytes ∧
      sc.ts_offset = c.send_cold.ts_offset := by
  unfold arrive.Conn.recovery_ack
  set ep_s : U64 := if ack >= c.send_cold.ep_round_end then 0#u64 else c.send_cold.ep_seg_sent
  have hep : (if ack >= c.send_cold.ep_round_end then ok 0#u64 else ok c.send_cold.ep_seg_sent) = ok ep_s := by
    dsimp only [ep_s]; split <;> rfl
  obtain ⟨cg1, hcg1, hm1, hrec1, _⟩ := TcpLayerTopCloseArriveCcSpec.recovery_ack_total_spec c.congestion acked ack
  let c1 : conn.Conn B E := { c with congestion := cg1, send_cold := { c.send_cold with ep_seg_sent := ep_s } }
  have hwf1 : CongestionWf c1.congestion c1.cc.cubic := ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩
  obtain ⟨rs, cw', ka, sc1, hra, hu, hua, hrxt, hpm, htba, htb, hto, _⟩ :=
    recovery_acked_total_spec iR iM eR eM lwE c1 hsacked huna_max hmax_lim hwf1
  let self1 : conn.Conn B E := { c1 with
    resend := rs, congestion := { cg1 with cwnd := cw' },
    karn := { c.karn with active := ka }, send_cold := sc1 }
  rw [hep, bind_ok, hcg1, bind_ok, hra, bind_ok]
  by_cases hgt : ack > c.congestion.recover
  · obtain ⟨i1, hi1, _⟩ := seq_max64_total sc1.loss_flight 1#u64
    obtain ⟨i2, hi2, _⟩ := seq_max64_total (core.num.U64.saturating_add ack i1) c.send.max
    let c2 : conn.Conn B E := { self1 with
      congestion := { self1.congestion with round_end := c.send.max },
      send_cold := { sc1 with
        prev_loss_start := ack, prev_loss_end := i2,
        sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64, ep_round_end := 0#u64 } }
    obtain ⟨cm, hcm, hdef, _⟩ := refresh_cold_mask_spec iR iM eR eM c2
    refine ⟨cm, rs, { cg1 with cwnd := cw', round_end := c.send.max }, ka, c2.send_cold, ?_,
      ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩,
      hdef, hu, hua, hrxt, hpm, htba, htb, hto⟩
    simp only [hgt, ↓reduceIte, hi1, bind_ok, lift, hi2, self1, c1]
    exact hcm
  · refine ⟨c.cold_mask, rs, { cg1 with cwnd := cw' }, ka, sc1, ?_,
      ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩,
      rfl, hu, hua, hrxt, hpm, htba, htb, hto⟩
    simp only [hgt, ↓reduceIte, self1, c1]

/-! ## 3. `advance_una_cubic`, `advance_una_cold`, `advance_una_inner` -/

theorem advance_una_cubic_total_spec (c : conn.Conn B E) (ack acked next : U64)
    (hwf : CongestionWf c.congestion c.cc.cubic) :
    ∃ (cg : congestion.Congestion) (cb : congestion.Cubic),
      arrive.Conn.advance_una_cubic iR iM eR eM c ack acked next =
        ok { c with congestion := cg, cc := { c.cc with cubic := cb } } ∧
      CongestionWf cg cb := by
  unfold arrive.Conn.advance_una_cubic
  obtain ⟨o, ho⟩ := smoothed_rtt_total c.rtt
  rw [ho, bind_ok]
  have hfinish : ∀ rtt_ms : U64,
      ∃ (cg : congestion.Congestion) (cb : congestion.Cubic),
        (do
          let flight ← congestion.flight ack next
          let i ← conn.Conn.unsent iR iM eR eM c
          let (c1, cb) ← congestion.cubic_new_ack c.congestion c.cc.cubic acked ack rtt_ms c.now
            ((i = 0#u64) && (flight < c.congestion.cwnd))
          ok { c with congestion := c1, cc := { c.cc with cubic := cb } }) =
        ok { c with congestion := cg, cc := { c.cc with cubic := cb } } ∧
        CongestionWf cg cb := by
    intro rtt_ms
    obtain ⟨fl, hfl, _⟩ := seq_sub0_spec next ack
    have hflight : congestion.flight ack next = ok fl := by unfold congestion.flight; exact hfl
    obtain ⟨uns, huns, _⟩ := conn_unsent_spec iR iM eR eM c
    obtain ⟨cg, cb, hcub, hm, hrec, _⟩ :=
      cubic_new_ack_total_spec c.congestion c.cc.cubic acked ack rtt_ms c.now
        ((uns = 0#u64) && (fl < c.congestion.cwnd)) hwf.1
    exact ⟨cg, cb, by simp only [hflight, bind_ok, huns, hcub, uncurry_apply_pair],
      ⟨by rw [hm]; exact hwf.1, by rw [hrec]; exact hwf.2.1, by rw [hrec]; exact hwf.2.2⟩⟩
  cases o with
  | none =>
    obtain ⟨rtt_ms, hrtt⟩ := rto_ms_total iR iM eR eM c
    obtain ⟨cg, cb, hok, hwf'⟩ := hfinish rtt_ms
    exact ⟨cg, cb, by simp only [hrtt, bind_ok]; exact hok, hwf'⟩
  | some r =>
    obtain ⟨cg, cb, hok, hwf'⟩ := hfinish r
    exact ⟨cg, cb, by simp only [bind_ok]; exact hok, hwf'⟩

private theorem active_karn_after_sample {c : conn.Conn B E} {ack : U64} {active : Bool}
    (on : c.agreed.stamps = .On → active = false)
    (off : c.agreed.stamps = .Off →
      (c.karn.active = true ∧ c.karn.seq.val ≤ ack.val → active = false) ∧
      (¬ (c.karn.active = true ∧ c.karn.seq.val ≤ ack.val) → active = c.karn.active))
    (kept : active = true) :
    c.karn.active = true ∧ ack.val < c.karn.seq.val ∧ c.agreed.stamps = .Off := by
  cases stamps : c.agreed.stamps with
  | On => simp [on stamps] at kept
  | Off =>
    have rules := off stamps
    by_cases covered : c.karn.active = true ∧ c.karn.seq.val ≤ ack.val
    · simp [rules.1 covered] at kept
    · have wasActive := (rules.2 covered).symm.trans kept
      exact ⟨wasActive, Nat.lt_of_not_ge (fun le => covered ⟨wasActive, le⟩), by simp [stamps]⟩

theorem advance_una_cold_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (una ack acked : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (huna_eq : c.send.una = ack)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked una.val c.send.max.val)
    (huna_le_ack : una.val ≤ ack.val) (hack_le_max : ack.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (rtt' : fictionet_core.rtt.Tcp)
      (ka : Bool) (reop : conn.ReopenState) (sc : conn.SendCold) (sk : assemble.Runs E)
      (cb : congestion.Cubic),
      arrive.Conn.advance_una_cold iR iM eR eM c una ack acked stamps ece_block =
        ok { c with
          cold_mask := cm, resend := rs, congestion := cg, rtt := rtt',
          retrans := { c.retrans with r1_advised := false },
          karn := { c.karn with active := ka },
          reopen := reop, send_cold := sc, sacked := sk,
          cc := { c.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (RttProofs.tcp rtt').Bounded ∧
      TcpLayerSackInv.RunsInv lwE sk ack.val c.send.max.val ∧
      (lwE.view sk.rows).length = (lwE.view c.sacked.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      reop.from_tw = false ∧
      reop.tw_at_far = c.reopen.tw_at_far ∧
      reop.saved.active = (if c.reopen.from_tw then false else c.reopen.saved.active) ∧
      sc.urgent = c.send_cold.urgent ∧
      sc.urgent_active = (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false else c.send_cold.urgent_active) ∧
      sc.rxt = c.send_cold.rxt ∧ sc.path_mss = c.send_cold.path_mss ∧
      sc.ts_bytes_at = c.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.send_cold.ts_bytes ∧
      sc.ts_offset = c.send_cold.ts_offset ∧
      ColdMaskSound { c with
          cold_mask := cm, resend := rs, congestion := cg, rtt := rtt',
          retrans := { c.retrans with r1_advised := false },
          karn := { c.karn with active := ka },
          reopen := reop, send_cold := sc, sacked := sk,
          cc := { c.cc with cubic := cb } } ∧
      (ka = true → c.karn.active = true ∧ ack.val < c.karn.seq.val ∧ c.agreed.stamps = .Off) ∧
      AckRttObservation iR iM eR eM c stamps ack rtt' hvalid := by
  unfold arrive.Conn.advance_una_cold
  set uact : Bool := if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false else c.send_cold.urgent_active
  have huact : (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then ok false else ok c.send_cold.urgent_active) =
      ok uact := by dsimp only [uact]; split <;> rfl
  have hsk : ∃ sk : assemble.Runs E,
      (if c.sacked.len > 0#usize then assemble.Runs.prune_below eR eM c.sacked ack else ok c.sacked) = ok sk ∧
      TcpLayerSackInv.RunsInv lwE sk ack.val c.send.max.val ∧
      (lwE.view sk.rows).length = (lwE.view c.sacked.rows).length := by
    by_cases hpos : c.sacked.len > 0#usize
    · obtain ⟨sk, hpr, hinv', hcap'⟩ :=
        runs_prune_below_total lwE c.sacked ack una.val c.send.max.val hsacked huna_le_ack hack_le_max
      exact ⟨sk, by simp [hpos, hpr], hinv', hcap'⟩
    · have h0 : c.sacked.len.val = 0 := by
        have : ¬ (0 < c.sacked.len.val) := hpos; omega
      have hinv0 : TcpLayerSackInv.RunsInv lwE c.sacked ack.val c.send.max.val :=
        ⟨hsacked.len_le, hsacked.apart, fun x hx => by
          simp [TcpLayerSackInv.boardOf, h0] at hx⟩
      exact ⟨c.sacked, by simp [hpos], hinv0, rfl⟩
  obtain ⟨sk, hsk_ok, hsk_inv, hsk_cap⟩ := hsk
  have hreop : ∃ (tws : conn.TimeWaitSaved) (ftw : Bool),
      (if c.reopen.from_tw then do let tws1 ← conn.TimeWaitSaved.NONE; ok (tws1, false)
       else ok (c.reopen.saved, c.reopen.from_tw)) = ok (tws, ftw) ∧
      ftw = false ∧ tws.active = (if c.reopen.from_tw then false else c.reopen.saved.active) := by
    cases hftw : c.reopen.from_tw with
    | false => exact ⟨c.reopen.saved, false, by simp [hftw], rfl, rfl⟩
    | true =>
      obtain ⟨tws, htws, hact⟩ := timeWaitSaved_none_total
      exact ⟨tws, false, by simp [hftw, htws, bind_ok], rfl, hact⟩
  obtain ⟨tws, ftw, hreop_ok, hftw_f, htws_act⟩ := hreop
  let c0 : conn.Conn B E := { c with
    retrans := { c.retrans with r1_advised := false },
    reopen := { c.reopen with saved := tws, from_tw := ftw },
    send_cold := { c.send_cold with urgent_active := uact },
    sacked := sk }
  obtain ⟨rtt', ka1, hsamp, hbound', on, off, observed⟩ :=
    sample_from_ack_observation_spec iR iM eR eM c0 stamps ack hvalid hbound
  have sampleKeeps : ka1 = true → c.karn.active = true ∧ ack.val < c.karn.seq.val ∧ c.agreed.stamps = .Off :=
    active_karn_after_sample (c := c0) (ack := ack) (fun h => (on h).1)
      (fun h => ⟨fun covered => ((off h).1 covered).1, fun later => ((off h).2 later).1⟩)
  let self1 : conn.Conn B E := { c0 with rtt := rtt', karn := { c.karn with active := ka1 } }
  have hs1_sk : TcpLayerSackInv.RunsInv lwE self1.sacked self1.send.una.val self1.send.max.val := by
    simpa [self1, c0, huna_eq] using hsk_inv
  have hs1_um : self1.send.una.val ≤ self1.send.max.val := by simpa [self1, c0, huna_eq] using hack_le_max
  have hs1_ml : self1.send.max.val ≤ seq.LIMIT.val := hmax_lim
  set was_fast : Bool := match c.congestion.recovery with | .Fast => true | _ => false
  have hrec_m : (match self1.congestion.recovery with
      | .None => ok (congestion.Recovery.None, false)
      | .Fast => ok (congestion.Recovery.Fast, true)
      | .Timeout => ok (congestion.Recovery.Timeout, false)) = ok (c.congestion.recovery, was_fast) := by
    dsimp only [self1, c0, was_fast]; cases c.congestion.recovery <;> rfl
  set ep_s : U64 := if was_fast && (ack >= c.send_cold.ep_round_end) then 0#u64 else c.send_cold.ep_seg_sent
  have hep_m : (if was_fast && (ack >= self1.send_cold.ep_round_end) then ok 0#u64 else ok self1.send_cold.ep_seg_sent) =
      ok ep_s := by dsimp only [self1, c0, ep_s]; split <;> rfl
  have hmid : ∃ (rs2 : conn.Resend) (cg2 : congestion.Congestion) (ka2 : Bool)
      (sc2 : conn.SendCold) (cb2 : congestion.Cubic),
      (if ece_block then
        if was_fast then
          if ack > self1.congestion.recover then do
            let capped ← seq.min64 self1.congestion.cwnd self1.congestion.ssthresh
            ok { self1 with
              resend := conn.Resend.No,
              congestion := { self1.congestion with
                cwnd := capped, ssthresh := capped, duplicate_acks := 0#u64,
                recovery := congestion.Recovery.None, round_end := self1.send.max },
              send_cold := { self1.send_cold with ep_seg_sent := ep_s },
              cc := { self1.cc with cubic := { self1.cc.cubic with epoch_active := false } } }
          else
            arrive.Conn.recovery_acked iR iM eR eM
              { self1 with
                congestion := { self1.congestion with duplicate_acks := 0#u64, recovery := c.congestion.recovery },
                send_cold := { self1.send_cold with ep_seg_sent := ep_s } }
        else
          ok { self1 with
            congestion := { self1.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
            send_cold := { self1.send_cold with ep_seg_sent := ep_s } }
       else do
        let self3 ← match self1.cc.algorithm with
          | congestion.Algorithm.Reno => do
              let cg ← congestion.new_ack { self1.congestion with recovery := c.congestion.recovery }
                acked una ack self1.send.max
              ok { self1 with congestion := cg, send_cold := { self1.send_cold with ep_seg_sent := ep_s } }
          | congestion.Algorithm.Cubic =>
              arrive.Conn.advance_una_cubic iR iM eR eM
                { self1 with
                  congestion := { self1.congestion with recovery := c.congestion.recovery },
                  send_cold := { self1.send_cold with ep_seg_sent := ep_s } }
                ack acked self1.send.max
        if was_fast then arrive.Conn.recovery_acked iR iM eR eM self3 else ok self3) =
      ok { self1 with
        resend := rs2, congestion := cg2, karn := { self1.karn with active := ka2 },
        send_cold := sc2, cc := { self1.cc with cubic := cb2 } } ∧
      CongestionWf cg2 cb2 ∧
      sc2.urgent = c.send_cold.urgent ∧ sc2.urgent_active = uact ∧
      sc2.rxt = c.send_cold.rxt ∧ sc2.path_mss = c.send_cold.path_mss ∧
      sc2.ts_bytes_at = c.send_cold.ts_bytes_at ∧ sc2.ts_bytes = c.send_cold.ts_bytes ∧
      sc2.ts_offset = c.send_cold.ts_offset ∧
      (ka2 = true → ka1 = true) := by
    cases hece : ece_block with
    | true =>
      simp only [↓reduceIte]
      cases hwf_b : was_fast with
      | false =>
        exact ⟨self1.resend, { self1.congestion with duplicate_acks := 0#u64, recovery := .None },
          ka1, { self1.send_cold with ep_seg_sent := ep_s }, c.cc.cubic,
          by simp only [Bool.false_eq_true, ↓reduceIte]; rfl, hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      | true =>
        simp only [↓reduceIte]
        by_cases hgt : ack > self1.congestion.recover
        · obtain ⟨cap, hcap, _⟩ := seq_min64_total self1.congestion.cwnd self1.congestion.ssthresh
          refine ⟨conn.Resend.No, { self1.congestion with
              cwnd := cap, ssthresh := cap, duplicate_acks := 0#u64,
              recovery := .None, round_end := self1.send.max },
            ka1, { self1.send_cold with ep_seg_sent := ep_s }, { c.cc.cubic with epoch_active := false },
            ?_, hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
          simp only [hgt, ↓reduceIte, hcap, bind_ok]; rfl
        · let c_in : conn.Conn B E := { self1 with
            congestion := { self1.congestion with duplicate_acks := 0#u64, recovery := c.congestion.recovery },
            send_cold := { self1.send_cold with ep_seg_sent := ep_s } }
          obtain ⟨rs2, cw2, ka2, sc2, hra, h1, h2, h3, h4, h5, h6, h7, hactive⟩ :=
            recovery_acked_total_spec iR iM eR eM lwE c_in hs1_sk hs1_um hs1_ml hwf
          refine ⟨rs2, { c_in.congestion with cwnd := cw2 }, ka2, sc2, c.cc.cubic, ?_,
            hwf, h1, h2, h3, h4, h5, h6, h7, hactive⟩
          simp only [hgt, ↓reduceIte]
          change arrive.Conn.recovery_acked iR iM eR eM c_in = _
          rw [hra]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hself3 : ∃ (cg3 : congestion.Congestion) (cb3 : congestion.Cubic),
          (match self1.cc.algorithm with
           | congestion.Algorithm.Reno => do
               let cg ← congestion.new_ack { self1.congestion with recovery := c.congestion.recovery }
                 acked una ack self1.send.max
               ok { self1 with congestion := cg, send_cold := { self1.send_cold with ep_seg_sent := ep_s } }
           | congestion.Algorithm.Cubic =>
               arrive.Conn.advance_una_cubic iR iM eR eM
                 { self1 with
                   congestion := { self1.congestion with recovery := c.congestion.recovery },
                   send_cold := { self1.send_cold with ep_seg_sent := ep_s } }
                 ack acked self1.send.max) =
          ok { self1 with
            congestion := cg3,
            send_cold := { self1.send_cold with ep_seg_sent := ep_s },
            cc := { self1.cc with cubic := cb3 } } ∧ CongestionWf cg3 cb3 := by
        cases halg : c.cc.algorithm with
        | Reno =>
          obtain ⟨cg3, hcg3, hm3, hrec3, _⟩ :=
            new_ack_total_spec { self1.congestion with recovery := c.congestion.recovery } acked una ack self1.send.max
          refine ⟨cg3, c.cc.cubic, ?_,
            ⟨by rw [hm3]; exact hwf.1, by rw [hrec3]; exact hwf.2.1, by rw [hrec3]; exact hwf.2.2⟩⟩
          simp only [hcg3, bind_ok]; rfl
        | Cubic =>
          let c_in : conn.Conn B E := { self1 with
            congestion := { self1.congestion with recovery := c.congestion.recovery },
            send_cold := { self1.send_cold with ep_seg_sent := ep_s } }
          obtain ⟨cg3, cb3, hcub, hwf3⟩ := advance_una_cubic_total_spec iR iM eR eM c_in ack acked self1.send.max hwf
          refine ⟨cg3, cb3, ?_, hwf3⟩
          change arrive.Conn.advance_una_cubic iR iM eR eM c_in ack acked self1.send.max = _
          rw [hcub]
      obtain ⟨cg3, cb3, hs3_ok, hwf3⟩ := hself3
      rw [hs3_ok, bind_ok]
      cases hwf_b : was_fast with
      | false =>
        exact ⟨self1.resend, cg3, ka1, { self1.send_cold with ep_seg_sent := ep_s }, cb3,
          by simp only [Bool.false_eq_true, ↓reduceIte]; rfl, hwf3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      | true =>
        let s3 : conn.Conn B E := { self1 with
          congestion := cg3, send_cold := { self1.send_cold with ep_seg_sent := ep_s },
          cc := { self1.cc with cubic := cb3 } }
        obtain ⟨rs2, cw2, ka2, sc2, hra, h1, h2, h3, h4, h5, h6, h7, hactive⟩ :=
          recovery_acked_total_spec iR iM eR eM lwE s3 hs1_sk hs1_um hs1_ml hwf3
        refine ⟨rs2, { cg3 with cwnd := cw2 }, ka2, sc2, cb3, ?_,
          hwf3, h1, h2, h3, h4, h5, h6, h7, hactive⟩
        simp only [↓reduceIte]
        change arrive.Conn.recovery_acked iR iM eR eM s3 = _
        rw [hra]
  obtain ⟨rs2, cg2, ka2, sc2, cb2, hmid_ok, hwf2, hu2, hua2, hrxt2, hpm2, htba2, htb2, hto2, recoveryKeeps⟩ := hmid
  let self2 : conn.Conn B E := { self1 with
    resend := rs2, congestion := cg2, karn := { self1.karn with active := ka2 },
    send_cold := sc2, cc := { self1.cc with cubic := cb2 } }
  have htail : ∃ (cg3 : congestion.Congestion) (i1 i2 i3 i4 i5 i6 : U64),
      (if was_fast && (ack > self1.congestion.recover) then do
        let i7 ← seq.max64 self2.send_cold.loss_flight 1#u64
        let end_est ← lift (core.num.U64.saturating_add ack i7)
        let i8 ← seq.max64 end_est self2.send.max
        ok (self2.send, { self2.congestion with round_end := self2.send.max },
          ack, i8, 0#u64, 0#u64, 0#u64, 0#u64)
       else do
        let i7 ← if ((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) && (ack >= self2.send_cold.prev_loss_end)
                 then ok 0#u64 else ok self2.send_cold.prev_loss_end
        ok (self2.send, self2.congestion, self2.send_cold.prev_loss_start, i7,
          self2.send_cold.sack_resent, self2.send_cold.ep_seg_budget,
          self2.send_cold.ep_seg_sent, self2.send_cold.ep_round_end)) =
      ok (self2.send, cg3, i1, i2, i3, i4, i5, i6) ∧ CongestionWf cg3 cb2 := by
    by_cases hcond : was_fast && (ack > self1.congestion.recover)
    · obtain ⟨i7, hi7, _⟩ := seq_max64_total self2.send_cold.loss_flight 1#u64
      obtain ⟨i8, hi8, _⟩ := seq_max64_total (core.num.U64.saturating_add ack i7) self2.send.max
      exact ⟨{ cg2 with round_end := self2.send.max }, ack, i8, 0#u64, 0#u64, 0#u64, 0#u64,
        by simp only [hcond, ↓reduceIte, hi7, bind_ok, lift, hi8]; rfl, hwf2⟩
    · set ple := if ((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
          (ack >= self2.send_cold.prev_loss_end) then 0#u64 else self2.send_cold.prev_loss_end
      have hple : (if ((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
          (ack >= self2.send_cold.prev_loss_end) then ok 0#u64 else ok self2.send_cold.prev_loss_end) = ok ple := by
        dsimp only [ple]; split <;> rfl
      exact ⟨cg2, self2.send_cold.prev_loss_start, ple, self2.send_cold.sack_resent,
        self2.send_cold.ep_seg_budget, self2.send_cold.ep_seg_sent, self2.send_cold.ep_round_end,
        by simp only [hcond, ↓reduceIte, hple, bind_ok]; rfl, hwf2⟩
  obtain ⟨cg3, i1, i2, i3, i4, i5, i6, htail_ok, hwf3⟩ := htail
  let sc3 : conn.SendCold := { sc2 with
    prev_loss_start := i1, prev_loss_end := i2, sack_resent := i3,
    ep_seg_budget := i4, ep_seg_sent := i5, ep_round_end := i6 }
  let c_pre : conn.Conn B E := { self2 with send := self2.send, congestion := cg3, send_cold := sc3 }
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c_pre
  refine ⟨cm, rs2, cg3, rtt', ka2, { c.reopen with saved := tws, from_tw := ftw }, sc3, sk, cb2,
    ?_, hwf3, hbound', hsk_inv, hsk_cap, hdef, hftw_f, rfl, htws_act,
    hu2, hua2, hrxt2, hpm2, htba2, htb2, hto2, hsound, (fun h => sampleKeeps (recoveryKeeps h)), observed⟩
  simp only [huact, bind_ok, hsk_ok, hreop_ok, uncurry_apply_pair]
  change Std.bind (arrive.Conn.sample_from_ack iR iM eR eM c0 stamps ack) _ = _
  rw [hsamp, bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.congestion.recovery, was_fast))).trans ?_
  · dsimp only [was_fast]; cases c.congestion.recovery <;> rfl
  simp only [bind_ok, uncurry_apply_pair]
  rw [hep_m, bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self2)).trans ?_
  · exact hmid_ok
  rw [bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (self2.send, cg3, i1, i2, i3, i4, i5, i6))).trans ?_
  · exact htail_ok
  simp only [bind_ok, uncurry_apply_pair]
  change conn.Conn.refresh_cold_mask iR iM eR eM c_pre = _
  exact hcm

private theorem coldMaskSound_of_fields {c c' : conn.Conn B E}
    (hc : ColdMaskSound c)
    (h1 : c'.tos = c.tos) (h2 : c'.hop_limit = c.hop_limit) (h3 : c'.ecn = c.ecn)
    (h4 : c'.agreed = c.agreed) (h5 : c'.send_cold.urgent_active = c.send_cold.urgent_active)
    (h6 : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (h7 : (match c'.congestion.recovery with | .Fast => true | _ => false) = true →
          (match c.congestion.recovery with | .Fast => true | _ => false) = true)
    (hTimeout : c'.congestion.recovery = .Timeout → c.congestion.recovery = .Timeout)
    (h8 : c'.state = c.state) (h9 : c'.send.window = c.send.window)
    (h10 : c'.recv.early.len = c.recv.early.len) (h11 : c'.cc.algorithm = c.cc.algorithm)
    (h12 : c'.sacked.len = c.sacked.len) (h13 : c'.reopen.from_tw = c.reopen.from_tw)
    (h14 : c'.retrans.r1_advised = true → c.retrans.r1_advised = true)
    (h15 : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled)
    (h16 : c'.cold_mask = c.cold_mask) :
    ColdMaskSound c' := by
  constructor
  · intro htx
    rw [h16]; apply hc.1
    unfold coldTx at htx ⊢
    rw [h1, h2, h3, h4, h5, h6, h8, h9, h10, h11] at htx
    cases hrec' : c'.congestion.recovery with
    | Fast =>
      have hrf : (match c.congestion.recovery with | .Fast => true | _ => false) = true := h7 (by simp [hrec'])
      cases hrc : c.congestion.recovery <;> simp_all
    | Timeout =>
      simp [hrec', hTimeout hrec']
    | None =>
      simp only [hrec', Bool.or_false] at htx
      cases hrec : c.congestion.recovery <;> simp_all
  · intro hrx
    rw [h16]; apply hc.2
    unfold coldRx at hrx ⊢
    rw [h5, h6, h12, h13, h3, h4, h11, h15] at hrx
    by_cases hr1 : c'.retrans.r1_advised = true
    · have := h14 hr1; simp [this]
    · simp only [Bool.eq_false_iff.mpr hr1, Bool.or_false] at hrx
      cases hrec' : c'.congestion.recovery with
      | Fast =>
        have hrf : (match c.congestion.recovery with | .Fast => true | _ => false) = true := h7 (by simp [hrec'])
        cases hrc : c.congestion.recovery <;> simp_all
      | None | Timeout =>
        simp only [hrec', Bool.or_false] at hrx
        cases hrec : c.congestion.recovery <;> cases c.retrans.r1_advised <;> simp_all

private theorem coldRx_false_of_mask_zero {c : conn.Conn B E}
    (hcms : ColdMaskSound c) (h0 : (c.cold_mask &&& conn.COLD_RX) = 0#u8) :
    coldRx c = false := by
  by_contra h
  have ht : coldRx c = true := by cases hx : coldRx c <;> simp_all
  have hne := hcms.2 ht
  have hv : (c.cold_mask.val &&& conn.COLD_RX.val) = (c.cold_mask &&& conn.COLD_RX).val :=
    (BitVec.toNat_and c.cold_mask.bv conn.COLD_RX.bv).symm
  rw [hv, h0] at hne
  exact hne rfl

/-- The retransmission clocks after `advance_una_inner` moved SND.UNA to `ack`: SND.UNA's
time kept or set to now, the probe time kept or cleared, the outstanding time kept or set to
now, and the retransmission timer off, at least now plus the RTO after the ACK's sample, or,
on a full ACK without ECN-Echo while the RFC 3168 section 6.1.2 hold is on, kept as it was.
On a partial ACK (data still outstanding), SND.UNA's time is now, the R1 advice is cleared,
and with idle on the outstanding time is now. The urgent flag is cleared once the ACK
reaches SND.UP (`advance_una_cold`; with the cold mask clear the flag is already off). -/
def AdvanceUnaTimers (c c' : conn.Conn B E) (ack : U64) (ece_block : Bool) : Prop :=
  (c'.retrans.una_since = c.retrans.una_since ∨ c'.retrans.una_since = c.now) ∧
  (c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
  (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
  (c'.timers.retransmit = seq.FAR ∨
    (core.num.U64.saturating_add c.now (connRtoU64 c')).val ≤ c'.timers.retransmit.val ∨
    (ack = c.send.max ∧ ece_block = false ∧ c.ecn.timer_hold = true ∧
      c'.timers.retransmit = c.timers.retransmit)) ∧
  (ack.val < c.send.max.val → c'.retrans.una_since = c.now ∧ c'.retrans.r1_advised = false ∧
    (c.idle = .On → c'.outstanding_since = c.now)) ∧
  c'.send_cold.urgent_active =
    (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
     else c.send_cold.urgent_active)

private theorem advance_una_inner_total_with_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send.buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (huna_lt : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    let finAt := match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val
    let ackedNat := min ack.val finAt - max c.send.una.val (c.send.iss.val + 1)
    ∃ (c' : conn.Conn B E),
      (arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' ∧
      c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧ c'.changed = true ∧
      c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.keep_alive_owed = c.keep_alive_owed ∧
      c'.ts_recent = c.ts_recent ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧
      c'.has_rx_ack_window = c.has_rx_ack_window ∧ c'.last_rx_ack_window = c.last_rx_ack_window ∧
      c'.now = c.now ∧ c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.ends = c.ends ∧
      c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧ c'.agreed = c.agreed ∧
      c'.timers.ack = c.timers.ack ∧ c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧ c'.timers.idle = c.timers.idle ∧
      (c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c.timers) ∧
      c'.send.iss = c.send.iss ∧ c'.send.una = ack ∧
      c'.send.next = (if c.send.next < ack then ack else c.send.next) ∧
      c'.send.max = c.send.max ∧ c'.send.window = c.send.window ∧
      c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
      c'.send.max_window = c.send.max_window ∧ c'.send.fin = c.send.fin ∧
      RingWf lwB c'.send.buffer ∧
      (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      c'.send.buffer.len.val = c.send.buffer.len.val - ackedNat ∧
      (∀ k, k < c'.send.buffer.len.val →
        ringByteAt lwB c'.send.buffer k = ringByteAt lwB c.send.buffer (ackedNat + k)) ∧
      c'.recv = c.recv ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
      c'.opened = c.opened ∧ c'.isn = c.isn ∧
      c'.probes_unanswered = c.probes_unanswered ∧ c'.probe_answered = c.probe_answered ∧
      c'.bound = c.bound ∧ c'.reset = c.reset ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
      c'.keep_alive_at = c.keep_alive_at ∧ c'.user_timeout_at = c.user_timeout_at ∧
      c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
      c'.retrans.r1_ms = c.retrans.r1_ms ∧ c'.retrans.r2_ms = c.retrans.r2_ms ∧
      c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
      c'.retrans.probe_seen = c.retrans.probe_seen ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.reports = c.reports ∧
      c'.challenge = c.challenge ∧ c'.ecn = c.ecn ∧ c'.recv_cold = c.recv_cold ∧
      c'.cc.algorithm = c.cc.algorithm ∧ c'.offer_timestamps = c.offer_timestamps ∧
      c'.reopen.from_tw = false ∧ c'.reopen.tw_at_far = c.reopen.tw_at_far ∧
      c'.reopen.saved.active = (if c.reopen.from_tw then false else c.reopen.saved.active) ∧
      TcpLayerSackInv.RunsInv lwE c'.sacked ack.val c.send.max.val ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.rxt = c.send_cold.rxt ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
      c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
      c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
      c'.send_cold.ts_offset = c.send_cold.ts_offset) ∧
      (ack.val < c.send.max.val → c'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ c'.now.val + max 1000 c'.rtt.rto.val) ∧
      (ack = c.send.max → (c.cold_mask &&& conn.COLD_RX) ≠ 0#u8 →
        c.ecn.timer_hold = true →
        if ece_block then
          (c'.timers.retransmit = c.timers.retransmit ∧ c.timers.retransmit ≠ seq.FAR ∧
            (core.num.U64.saturating_add c'.now (connRtoU64 c')).val ≤ c'.timers.retransmit.val) ∨
          c'.timers.retransmit = core.num.U64.saturating_add c'.now (connRtoU64 c')
        else c'.timers.retransmit = c.timers.retransmit) ∧
      c'.karn.seq = c.karn.seq ∧ c'.karn.sent_at = c.karn.sent_at ∧
      (c'.karn.active = true → c.karn.active = true ∧ ack.val < c.karn.seq.val ∧ c.agreed.stamps = .Off) ∧
      (c.send.iss.val < c.send.una.val → AckRttObservation iR iM eR eM c stamps ack c'.rtt hvalid) ∧
      AdvanceUnaTimers c c' ack ece_block := by
  intro finAt ackedNat
  unfold arrive.Conn.advance_una_inner
  set fin_at : U64 := match c.send.fin with | .None => seq.FAR | .Queued => seq.FAR | .Sent at' => at'
  have hfin_v : fin_at.val = finAt := by dsimp only [fin_at, finAt]; cases c.send.fin <;> rfl
  have hfin_m : (match c.send.fin with
      | .None => ok (conn.Fin.None, seq.FAR)
      | .Queued => ok (conn.Fin.Queued, seq.FAR)
      | .Sent at' => ok (c.send.fin, at')) = ok (c.send.fin, fin_at) := by
    dsimp only [fin_at]; cases c.send.fin <;> rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have h1_64 : (1#u64).val = 1 := rfl
  obtain ⟨iss1, hiss1, hiss1v⟩ := ok_of_spec
    (UScalar.add_spec (x := c.send.iss) (y := 1#u64) (by rw [u64_max_eq]; omega))
  obtain ⟨ts, hts, htsv⟩ := seq_max64_total c.send.una iss1
  obtain ⟨te, hte, htev⟩ := seq_min64_total ack fin_at
  obtain ⟨acked, hacked, hackedv⟩ := seq_sub0_spec te ts
  have hacked_eq : acked.val = ackedNat := by dsimp only [ackedNat]; omega
  have hbuf_le_cap : c.send.buffer.len.val ≤ (lwB.view c.send.buffer.storage).length := hsend_buf.2.1
  have hbuf : ∃ r : ring.Ring B,
      (if UScalar.cast .Usize acked >= c.send.buffer.len then ring.Ring.clear iR iM c.send.buffer
       else ring.Ring.consume iR iM c.send.buffer (UScalar.cast .Usize acked)) = ok r ∧
      RingWf lwB r ∧ (lwB.view r.storage).length = (lwB.view c.send.buffer.storage).length ∧
      r.len.val = c.send.buffer.len.val - ackedNat ∧
      (∀ k, k < r.len.val → ringByteAt lwB r k = ringByteAt lwB c.send.buffer (ackedNat + k)) := by
    have hcast_eq : (UScalar.cast .Usize acked).val = acked.val % 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalar.cast_val_eq]
    by_cases hge : UScalar.cast .Usize acked >= c.send.buffer.len
    · have hgev : c.send.buffer.len.val ≤ (UScalar.cast .Usize acked).val := hge
      have hle_mod : (UScalar.cast .Usize acked).val ≤ acked.val := by rw [hcast_eq]; exact Nat.mod_le _ _
      unfold ring.Ring.clear
      refine ⟨{ c.send.buffer with start := 0#usize, len := 0#usize }, by simp [hge],
        ⟨hsend_buf.1, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩,
        rfl, by change 0 = _; omega, fun k hk => by change k < 0 at hk; omega⟩
    · have hlt : (UScalar.cast .Usize acked).val < c.send.buffer.len.val := by
        have : ¬ (c.send.buffer.len.val ≤ (UScalar.cast .Usize acked).val) := hge; omega
      have hcast_id : (UScalar.cast .Usize acked).val = acked.val := by
        rw [hcast_eq]
        exact Nat.mod_eq_of_lt (by rw [hacked_eq]; exact hacked_usize)
      obtain ⟨r, hcons, hstor_r, hlen_r, hwf_r, hbyte_r⟩ :=
        ring_consume_spec lwB c.send.buffer (UScalar.cast .Usize acked) hsend_buf
      exact ⟨r, by simp only [hge, ↓reduceIte, hcons], hwf_r, by rw [hstor_r], by omega,
        fun k hk => by
          have hb := hbyte_r k hk
          have heq_idx : k + min (UScalar.cast .Usize acked).val c.send.buffer.len.val = ackedNat + k := by omega
          rw [← heq_idx]; exact hb⟩
  obtain ⟨r, hbuf_ok, hwf_r, hcap_r, hlen_r, hbyte_r⟩ := hbuf
  set nxt' : U64 := if c.send.next < ack then ack else c.send.next
  have hnxt_m : (if c.send.next < ack then ok ack else ok c.send.next) = ok nxt' := by
    dsimp only [nxt']; split <;> rfl
  have hrtt : ∃ t : fictionet_core.rtt.Tcp,
      (if c.send.una = c.send.iss then if ack > c.send.iss then fictionet_core.rtt.Tcp.begin_data c.rtt else ok c.rtt
       else ok c.rtt) = ok t ∧ (RttProofs.tcp t).Bounded ∧
      (c.send.iss.val < c.send.una.val → t = c.rtt) := by
    by_cases h1 : c.send.una = c.send.iss
    · by_cases h2 : ack > c.send.iss
      · obtain ⟨t, ht, hbt⟩ := begin_data_total c.rtt hbound
        exact ⟨t, by simp [h1, h2, ht], hbt, fun h => by rw [h1] at h; omega⟩
      · exact ⟨c.rtt, by simp [h1, h2], hbound, fun _ => rfl⟩
    · exact ⟨c.rtt, by simp [h1], hbound, fun _ => rfl⟩
  obtain ⟨t0, hrtt_ok, hbound_t0, dataRtt0⟩ := hrtt
  -- SND.UNA leaves ISS or ISS + 1 (`left_handshake_edge`): RTT measurement of data
  -- begins, and `COLD_IW` says whether SND.UNA = ISS + 1; no other bit changes.
  have hedge : ∃ (t : fictionet_core.rtt.Tcp) (cm0 : U8),
      (if c.send.una ≤ iss1 then
          arrive.Conn.left_handshake_edge iR iM eR eM
            { c with send := { c.send with una := ack, next := nxt', buffer := r, fin := c.send.fin } }
            c.send.una ack
        else ok { c with send := { c.send with una := ack, next := nxt', buffer := r, fin := c.send.fin } }) =
        ok { c with send := { c.send with una := ack, next := nxt', buffer := r, fin := c.send.fin }, rtt := t, cold_mask := cm0 } ∧
      (RttProofs.tcp t).Bounded ∧
      (cm0 &&& conn.COLD_RX) = (c.cold_mask &&& conn.COLD_RX) ∧
      (cm0.val &&& conn.COLD_TX.val) = (c.cold_mask.val &&& conn.COLD_TX.val) ∧
      (cm0.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c.send.iss.val < c.send.una.val → t = c.rtt) := by
    have hbit : ∀ (x : U8) (k : Nat), x.val &&& k = 0 → 247 &&& k = k →
        (((c.cold_mask &&& ~~~conn.COLD_IW) ||| x).val &&& k) = (c.cold_mask.val &&& k) := by
      intro x k hx hk
      have hn : (~~~conn.COLD_IW : U8).val = 247 := by unfold conn.COLD_IW; decide
      rw [UScalar.val_or, UScalar.val_and, hn, Nat.and_or_distrib_right, hx, Nat.or_zero, Nat.and_assoc, hk]
    by_cases hle : c.send.una ≤ iss1
    · simp only [hle, ↓reduceIte]
      unfold arrive.Conn.left_handshake_edge
      dsimp only
      rw [hrtt_ok, bind_ok, hiss1, bind_ok]
      simp only [lift, bind_ok]
      have hcb : ∀ b : Bool, (UScalar.cast_fromBool .U8 b).val ≤ 1 := by intro b; cases b <;> decide
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 (decide (ack = iss1))) 3#i32
          (UScalar.size .U8) (by decide) (by decide) rfl)
      rw [hi4, bind_ok]
      have hsz : UScalar.size .U8 = 256 := by scalar_tac
      have hto : (3#i32).toNat = 3 := by decide
      have hi4c : i4.val = 0 ∨ i4.val = 8 := by
        rw [hi4v, hsz, hto, Nat.shiftLeft_eq]
        rcases (by have := hcb (decide (ack = iss1)); omega :
          (UScalar.cast_fromBool .U8 (decide (ack = iss1))).val = 0 ∨
          (UScalar.cast_fromBool .U8 (decide (ack = iss1))).val = 1) with h0 | h0 <;> rw [h0] <;> decide
      refine ⟨t0, _, rfl, hbound_t0, ?_, ?_, ?_, dataRtt0⟩
      · apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, UScalar.val_and]
        exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> unfold conn.COLD_RX <;> decide)
          (by unfold conn.COLD_RX; decide)
      · exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> unfold conn.COLD_TX <;> decide)
          (by unfold conn.COLD_TX; decide)
      · exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> unfold conn.COLD_DEFERRED <;> decide)
          (by unfold conn.COLD_DEFERRED; decide)
    · simp only [hle, ↓reduceIte]
      exact ⟨c.rtt, c.cold_mask, rfl, hbound, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨t, cm0, hedge_ok, hbound_t, hcm0_rx, hcm0_tx, hcm0_def, dataRtt⟩ := hedge
  have hcms1 : ColdMaskSound { c with cold_mask := cm0 } := by
    have hrxv : (cm0.val &&& conn.COLD_RX.val) = (c.cold_mask.val &&& conn.COLD_RX.val) := by
      have := congrArg UScalar.val hcm0_rx
      rwa [UScalar.val_and, UScalar.val_and] at this
    exact ⟨fun h => by dsimp only; rw [hcm0_tx]; exact hcms.1 h,
      fun h => by dsimp only; rw [hrxv]; exact hcms.2 h⟩
  let c1 : conn.Conn B E := { c with
    send := { c.send with una := ack, next := nxt', buffer := r, fin := c.send.fin }, rtt := t, cold_mask := cm0 }
  have hs1 : ∃ (self1 : conn.Conn B E),
      ((((c.cold_mask &&& conn.COLD_RX) != 0#u8) || ece_block) = true →
        arrive.Conn.advance_una_cold iR iM eR eM c1 c.send.una ack acked stamps ece_block = ok self1) ∧
      ((((c.cold_mask &&& conn.COLD_RX) != 0#u8) || ece_block) = false →
        ∃ (rtt' : fictionet_core.rtt.Tcp) (ka : Bool) (cg : congestion.Congestion),
          arrive.Conn.sample_from_ack iR iM eR eM c1 stamps ack =
            ok { c1 with rtt := rtt', karn := { c1.karn with active := ka } } ∧
          c.congestion.recovery ≠ congestion.Recovery.Fast ∧
          congestion.open_ack { c.congestion with recovery := c.congestion.recovery } acked c.send.una c.send.max = ok cg ∧
          self1 = { c1 with rtt := rtt', karn := { c1.karn with active := ka }, congestion := cg }) ∧
      self1.state = c.state ∧ self1.owes = c.owes ∧ self1.ack_owed = c.ack_owed ∧
      self1.nagle = c.nagle ∧ self1.idle = c.idle ∧ self1.keep_alive_owed = c.keep_alive_owed ∧
      self1.ts_recent = c.ts_recent ∧
      (self1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound self1 ∧
      self1.has_rx_ack_window = c.has_rx_ack_window ∧ self1.last_rx_ack_window = c.last_rx_ack_window ∧
      self1.now = c.now ∧ self1.last_ack_sent = c.last_ack_sent ∧ self1.last_send = c.last_send ∧
      self1.ack_delay_ms = c.ack_delay_ms ∧ self1.ends = c.ends ∧
      self1.tx_base_sum = c.tx_base_sum ∧ self1.tx_max_len = c.tx_max_len ∧ self1.agreed = c.agreed ∧
      self1.timers = c.timers ∧ self1.send = c1.send ∧ self1.recv = c.recv ∧
      CongestionWf self1.congestion self1.cc.cubic ∧
      (RttProofs.tcp self1.rtt).Bounded ∧ self1.rtt_config = c.rtt_config ∧
      self1.opened = c.opened ∧ self1.isn = c.isn ∧
      self1.probes_unanswered = c.probes_unanswered ∧ self1.probe_answered = c.probe_answered ∧
      self1.bound = c.bound ∧ self1.reset = c.reset ∧
      self1.keep_alive_ms = c.keep_alive_ms ∧ self1.user_timeout_ms = c.user_timeout_ms ∧
      self1.last_heard = c.last_heard ∧ self1.keep_alive_from = c.keep_alive_from ∧
      self1.keep_alive_at = c.keep_alive_at ∧ self1.user_timeout_at = c.user_timeout_at ∧
      self1.soft_error = c.soft_error ∧ self1.generation = c.generation ∧
      self1.retrans.r1_ms = c.retrans.r1_ms ∧ self1.retrans.r2_ms = c.retrans.r2_ms ∧
      self1.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
      self1.retrans.probe_seen = c.retrans.probe_seen ∧
      self1.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      self1.tos = c.tos ∧ self1.hop_limit = c.hop_limit ∧ self1.reports = c.reports ∧
      self1.challenge = c.challenge ∧ self1.ecn = c.ecn ∧ self1.recv_cold = c.recv_cold ∧
      self1.cc.algorithm = c.cc.algorithm ∧ self1.offer_timestamps = c.offer_timestamps ∧
      self1.reopen.from_tw = false ∧ self1.reopen.tw_at_far = c.reopen.tw_at_far ∧
      self1.reopen.saved.active = (if c.reopen.from_tw then false else c.reopen.saved.active) ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked ack.val c.send.max.val ∧
      (lwE.view self1.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      self1.send_cold.urgent = c.send_cold.urgent ∧ self1.send_cold.rxt = c.send_cold.rxt ∧
      self1.send_cold.path_mss = c.send_cold.path_mss ∧
      self1.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
      self1.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
      self1.send_cold.ts_offset = c.send_cold.ts_offset ∧
      self1.karn.seq = c.karn.seq ∧ self1.karn.sent_at = c.karn.sent_at ∧
      (self1.karn.active = true → c.karn.active = true ∧ ack.val < c.karn.seq.val ∧ c.agreed.stamps = .Off) ∧
      AckRttObservation iR iM eR eM c1 stamps ack self1.rtt hvalid ∧
      self1.retrans.una_since = c.retrans.una_since ∧
      self1.retrans.probe_since = c.retrans.probe_since ∧
      self1.outstanding_since = c.outstanding_since ∧
      self1.send_cold.urgent_active =
        (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
         else c.send_cold.urgent_active) := by
    by_cases hcold : ((c.cold_mask &&& conn.COLD_RX) != 0#u8) || ece_block
    · obtain ⟨cm, rs, cg, rtt', ka, reop, sc, sk, cb, hrun, hwf', hbd', hsk', hcap', hdef',
        hftw, htwf, hact, hu, hua, hrxt, hpm, htba, htb, hto, hsound, keepsActive, observed⟩ :=
        advance_una_cold_total_spec iR iM eR eM lwE c1 c.send.una ack acked stamps ece_block
          rfl hsacked (by omega) hack_le hmax_lim hwf hvalid hbound_t
      refine ⟨{ c1 with
          cold_mask := cm, resend := rs, congestion := cg, rtt := rtt',
          retrans := { c1.retrans with r1_advised := false },
          karn := { c1.karn with active := ka },
          reopen := reop, send_cold := sc, sacked := sk,
          cc := { c1.cc with cubic := cb } },
        (fun _ => hrun), (fun hf => by rw [hcold] at hf; cases hf),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdef'.trans hcm0_def, hsound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, hwf', hbd', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hftw, htwf, hact, hsk', hcap', hu, hrxt, hpm, htba, htb, hto, rfl, rfl, keepsActive, observed,
        rfl, rfl, rfl, hua⟩
    · have hrx0 : (c.cold_mask &&& conn.COLD_RX) = 0#u8 := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hcold
        exact hcold.1
      have hcrx : coldRx c = false := coldRx_false_of_mask_zero hcms hrx0
      unfold coldRx at hcrx
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hcrx
      have hua0 : c.send_cold.urgent_active = false := by
        cases hua : c.send_cold.urgent_active
        · rfl
        · have h0 := coldRx_false_of_mask_zero hcms hrx0
          simp [coldRx, hua] at h0
      have hsk0 : c.sacked.len.val = 0 := by omega
      have hftw0 : c.reopen.from_tw = false := hcrx.1.1.1.1.1.2
      have hnot_fast : (match c.congestion.recovery with | .Fast => true | _ => false) = false :=
        hcrx.1.1.1.1.1.1.1.2
      have hsk_inv : TcpLayerSackInv.RunsInv lwE c.sacked ack.val c.send.max.val :=
        ⟨hsacked.len_le, hsacked.apart, fun x hx => by simp [TcpLayerSackInv.boardOf, hsk0] at hx⟩
      obtain ⟨rtt', ka, hsamp, hbd', on, off, observed⟩ :=
        sample_from_ack_observation_spec iR iM eR eM c1 stamps ack hvalid hbound_t
      have keepsActive : ka = true → c.karn.active = true ∧ ack.val < c.karn.seq.val ∧ c.agreed.stamps = .Off :=
        active_karn_after_sample (c := c1) (ack := ack) (fun h => (on h).1)
          (fun h => ⟨fun covered => ((off h).1 covered).1, fun later => ((off h).2 later).1⟩)
      let s2 : conn.Conn B E := { c1 with rtt := rtt', karn := { c.karn with active := ka } }
      cases hrec : c.congestion.recovery with
      | Fast => simp [hrec] at hnot_fast
      | None | Timeout =>
        obtain ⟨cg, hcg, hm_eq, hrec_eq, hrec_none⟩ :=
          open_ack_total_spec { c.congestion with recovery := c.congestion.recovery } acked c.send.una c.send.max
        have hwf' : CongestionWf cg c.cc.cubic :=
          ⟨by rw [hm_eq]; exact hwf.1, by rw [hrec_eq]; exact hwf.2.1, by rw [hrec_eq]; exact hwf.2.2⟩
        have hsound : ColdMaskSound { s2 with congestion := cg } :=
          coldMaskSound_of_fields hcms1 rfl rfl rfl rfl rfl rfl (by simp [hrec_none]) (by simp [hrec_none]) rfl rfl rfl rfl rfl rfl id rfl rfl
        refine ⟨{ s2 with congestion := cg },
          (fun ht => absurd ht hcold),
          (fun _ => ⟨rtt', ka, cg, hsamp, (by intro h; cases h), (by rw [← hrec]; exact hcg), rfl⟩),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcm0_def, hsound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, hwf', hbd', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hftw0, rfl, (by dsimp only [s2, c1]; simp [hftw0]), hsk_inv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, keepsActive, observed,
          rfl, rfl, rfl, by dsimp only [s2, c1]; simp [hua0]⟩
  obtain ⟨self1, hs1_t, hs1_f,
    h_st, h_ow, h_ao, h_na, h_id, h_kao, h_tsr, h_def, h_cms1,
    h_hrx, h_lrx, h_now, h_las, h_ls, h_ad, h_en, h_tbs, h_tml, h_ag,
    h_tm, h_snd, h_rcv, h_wf1, h_bd1, h_rcfg, h_op, h_isn, h_pu, h_pa,
    h_bnd, h_rst, h_kam, h_utm, h_lh, h_kaf, h_kaa, h_uta, h_se, h_gen,
    h_r1m, h_r2m, h_r2sm, h_ps, h_nao, h_tos, h_hl, h_rep, h_ch, h_ecn, h_rcold,
    h_alg, h_ots, h_ftw, h_twf, h_sact, h_sk1, h_skcap1,
    h_scu, h_scr, h_scpm, h_sctba, h_sctb, h_scto, karnSeq, karnTime, karnActive, observed,
    s1_us, s1_ps, s1_os, s1_ua⟩ := hs1
  have hs1_max : self1.send.max = c.send.max := by rw [h_snd]
  have htail : ∃ c' : conn.Conn B E,
      (if ack >= self1.send.max then do
        let i4 ← lift (self1.cold_mask &&& conn.COLD_RX)
        if i4 = 0#u8 then do
          let self2 ← conn.Conn.set_retransmit iR iM eR eM
            { self1 with retrans := { self1.retrans with probe_since := seq.FAR } } seq.FAR
          ok { self2 with changed := true }
        else if self1.ecn.timer_hold then
          if ece_block then do
            let i5 ← conn.Conn.rto_ms iR iM eR eM { self1 with retrans := { self1.retrans with probe_since := seq.FAR } }
            let at_ ← lift (core.num.U64.saturating_add self1.now i5)
            if (self1.timers.retransmit = seq.FAR) || (at_ > self1.timers.retransmit) then do
              let self2 ← conn.Conn.set_retransmit iR iM eR eM
                { self1 with retrans := { self1.retrans with probe_since := seq.FAR } } at_
              ok { self2 with changed := true }
            else ok { self1 with changed := true, retrans := { self1.retrans with probe_since := seq.FAR } }
          else ok { self1 with changed := true, retrans := { self1.retrans with probe_since := seq.FAR } }
        else do
          let self2 ← conn.Conn.set_retransmit iR iM eR eM
            { self1 with retrans := { self1.retrans with probe_since := seq.FAR } } seq.FAR
          ok { self2 with changed := true }
       else do
        let i4 ← conn.Conn.rto_ms iR iM eR eM
          { self1 with retrans := { self1.retrans with una_since := self1.now, r1_advised := false } }
        let at_ ← lift (core.num.U64.saturating_add self1.now i4)
        let i5 ← lift (self1.cold_mask &&& conn.COLD_RX)
        let self2 ← if i5 = 0#u8 then
            conn.Conn.set_retransmit iR iM eR eM
              { self1 with retrans := { self1.retrans with una_since := self1.now, r1_advised := false } } at_
          else if self1.ecn.timer_hold then
            if self1.timers.retransmit = seq.FAR then
              conn.Conn.set_retransmit iR iM eR eM
                { self1 with retrans := { self1.retrans with una_since := self1.now, r1_advised := false } } at_
            else if at_ > self1.timers.retransmit then
              conn.Conn.set_retransmit iR iM eR eM
                { self1 with retrans := { self1.retrans with una_since := self1.now, r1_advised := false } } at_
            else ok { self1 with retrans := { self1.retrans with una_since := self1.now, r1_advised := false } }
          else
            conn.Conn.set_retransmit iR iM eR eM
              { self1 with retrans := { self1.retrans with una_since := self1.now, r1_advised := false } } at_
        let b ← alive.Conn.idle_on iR iM eR eM self2
        if b then ok { self2 with changed := true, outstanding_since := self2.now }
        else ok { self2 with changed := true }) = ok c' ∧
      ∃ (tm : conn.Timers) (ret : conn.RetransLimits) (os : U64),
        c' = { self1 with changed := true, timers := tm, retrans := ret, outstanding_since := os } ∧
        tm.ack = self1.timers.ack ∧ tm.time_wait = self1.timers.time_wait ∧
        tm.persist = self1.timers.persist ∧ tm.idle = self1.timers.idle ∧
        (tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
         tm = self1.timers) ∧
        ret.r1_ms = self1.retrans.r1_ms ∧ ret.r2_ms = self1.retrans.r2_ms ∧
        ret.r2_syn_ms = self1.retrans.r2_syn_ms ∧ ret.probe_seen = self1.retrans.probe_seen ∧
        ret.negative_advice_owed = self1.retrans.negative_advice_owed ∧
        (ret.r1_advised = true → self1.retrans.r1_advised = true) ∧
        (ack.val < self1.send.max.val → tm.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ self1.now.val + max 1000 self1.rtt.rto.val) ∧
        (ack = self1.send.max → (self1.cold_mask &&& conn.COLD_RX) ≠ 0#u8 →
          self1.ecn.timer_hold = true →
          if ece_block then
            (tm.retransmit = self1.timers.retransmit ∧ self1.timers.retransmit ≠ seq.FAR ∧
              (core.num.U64.saturating_add self1.now (connRtoU64 self1)).val ≤ tm.retransmit.val) ∨
            tm.retransmit = core.num.U64.saturating_add self1.now (connRtoU64 self1)
          else tm.retransmit = self1.timers.retransmit) ∧
        (ret.una_since = self1.retrans.una_since ∨ ret.una_since = self1.now) ∧
        (ret.probe_since = self1.retrans.probe_since ∨ ret.probe_since = seq.FAR) ∧
        (os = self1.outstanding_since ∨ os = self1.now) ∧
        (tm.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add self1.now (connRtoU64 self1)).val ≤ tm.retransmit.val ∨
          (ack = self1.send.max ∧ ece_block = false ∧ self1.ecn.timer_hold = true ∧
            tm.retransmit = self1.timers.retransmit)) ∧
        (ack.val < self1.send.max.val → ret.una_since = self1.now ∧ ret.r1_advised = false ∧
          (self1.idle = .On → os = self1.now)) := by
    by_cases hge : ack >= self1.send.max
    · have noPartial : ¬ ack.val < self1.send.max.val := by
        have ge : self1.send.max.val ≤ ack.val := hge
        omega
      have fullEq : ack = self1.send.max := by
        have ge : self1.send.max.val ≤ ack.val := hge
        have le : ack.val ≤ self1.send.max.val := by rw [hs1_max]; exact hack_le
        exact UScalar.eq_of_val_eq (by omega)
      simp only [hge, ↓reduceIte, lift, bind_ok]
      let base := { self1 with retrans := { self1.retrans with probe_since := seq.FAR } }
      by_cases hrx : (self1.cold_mask &&& conn.COLD_RX) = 0#u8
      · obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base seq.FAR
        exact ⟨{ base with changed := true, timers := tm },
          by simp only [hrx, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base seq.FAR) _ = _; rw [hsr, bind_ok],
          tm, base.retrans, self1.outstanding_since,
          rfl, ha, htw, hp, hi, Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ rx _ => (rx hrx).elim,
            Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl hre, fun p => (noPartial p).elim⟩⟩
      · simp only [hrx, ↓reduceIte]
        cases hth : self1.ecn.timer_hold with
        | false =>
          obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base seq.FAR
          exact ⟨{ base with changed := true, timers := tm },
            by simp only [Bool.false_eq_true, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base seq.FAR) _ = _; rw [hsr, bind_ok],
            tm, base.retrans,
            self1.outstanding_since, rfl, ha, htw, hp, hi,
            Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ hold => by simp only [hth, Bool.false_eq_true] at hold,
              Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl hre, fun p => (noPartial p).elim⟩⟩
        | true =>
          simp only [↓reduceIte]
          cases hece : ece_block with
          | false =>
            exact ⟨{ base with changed := true }, by simp only [Bool.false_eq_true, ↓reduceIte]; rfl,
              self1.timers, base.retrans, self1.outstanding_since,
              rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ _ => rfl,
                Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inr ⟨fullEq, by trivial, by trivial, by trivial⟩), fun p => (noPartial p).elim⟩⟩
          | true =>
            obtain ⟨rto, hrto⟩ := rto_ms_total iR iM eR eM base
            set at_ := core.num.U64.saturating_add self1.now rto
            have rtoEq : rto = connRtoU64 self1 := by
              have values := hrto.symm.trans (TcpLayerTopCloseSpec.rto_ms_spec iR iM eR eM base)
              simpa only [Result.ok.injEq, connRtoU64, base] using values
            dsimp only [base] at hrto
            simp only [↓reduceIte, hrto, bind_ok, lift]
            by_cases hc2 : (self1.timers.retransmit = seq.FAR) || (at_ > self1.timers.retransmit)
            · obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base at_
              dsimp only [at_] at hc2
              exact ⟨{ base with changed := true, timers := tm },
                by simp only [hc2, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base at_) _ = _; rw [hsr, bind_ok],
                tm, base.retrans, self1.outstanding_since,
                rfl, ha, htw, hp, hi, Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ _ => Or.inr (by rw [hre]; change at_ = core.num.U64.saturating_add self1.now (connRtoU64 self1); rw [← rtoEq]),
                  Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl (Nat.le_of_eq (congrArg UScalar.val
                    (by rw [hre, ← rtoEq])))), fun p => (noPartial p).elim⟩⟩
            · have keptFinite : self1.timers.retransmit ≠ seq.FAR := by
                intro equal
                simp [equal] at hc2
              have deadlineLe : (core.num.U64.saturating_add self1.now (connRtoU64 self1)).val ≤
                  self1.timers.retransmit.val := by
                have noLater : ¬ at_ > self1.timers.retransmit := by
                  intro later
                  simp [later] at hc2
                have bound : at_.val ≤ self1.timers.retransmit.val := by
                  change ¬ self1.timers.retransmit.val < at_.val at noLater
                  omega
                simpa only [at_, rtoEq] using bound
              dsimp only [at_] at hc2
              exact ⟨{ base with changed := true }, by simp only [hc2, Bool.false_eq_true, ↓reduceIte]; rfl,
                self1.timers, base.retrans, self1.outstanding_since,
                rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ _ => Or.inl ⟨rfl, keptFinite, deadlineLe⟩,
                  Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl deadlineLe), fun p => (noPartial p).elim⟩⟩
    · simp only [hge, ↓reduceIte]
      let base := { self1 with retrans := { self1.retrans with una_since := self1.now, r1_advised := false } }
      obtain ⟨rto, hrto⟩ := rto_ms_total iR iM eR eM base
      set at_ := core.num.U64.saturating_add self1.now rto
      have rtoLe : rto.val ≤ self1.rtt.rto.val := by
        have same : rto = connRtoU64 base := by
          have values := hrto.symm.trans (TcpLayerTopCloseSpec.rto_ms_spec iR iM eR eM base)
          simpa only [Result.ok.injEq] using values
        rw [same]
        unfold connRtoU64
        split
        · rename_i large
          have bound : (UScalar.cast .U128 seq.FAR).val < self1.rtt.rto.val := large
          have castFar : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by rfl
          rw [castFar] at bound
          omega
        · rw [UScalar.cast_val_eq]
          exact Nat.mod_le _ _
      have armed : at_ ≠ seq.FAR ∨
          seq.FAR.val ≤ self1.now.val + max 1000 self1.rtt.rto.val := by
        by_cases finite : at_ ≠ seq.FAR
        · exact Or.inl finite
        · have far : at_ = seq.FAR := Classical.not_not.mp finite
          have bound := Nat.min_le_right (UScalar.max .U64) (self1.now.val + rto.val)
          rw [← core.num.U64.saturating_add_val_eq] at bound
          change at_.val ≤ self1.now.val + rto.val at bound
          rw [far] at bound
          have rtoBound := Nat.le_max_right 1000 self1.rtt.rto.val
          exact Or.inr (by omega)
      have hs2 : ∃ (tm : conn.Timers),
          (if (self1.cold_mask &&& conn.COLD_RX) = 0#u8 then conn.Conn.set_retransmit iR iM eR eM base at_
           else if self1.ecn.timer_hold then
             if self1.timers.retransmit = seq.FAR then conn.Conn.set_retransmit iR iM eR eM base at_
             else if at_ > self1.timers.retransmit then conn.Conn.set_retransmit iR iM eR eM base at_
             else ok base
           else conn.Conn.set_retransmit iR iM eR eM base at_) = ok { base with timers := tm } ∧
          tm.ack = self1.timers.ack ∧ tm.time_wait = self1.timers.time_wait ∧
          tm.persist = self1.timers.persist ∧ tm.idle = self1.timers.idle ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = self1.timers) ∧
          (tm.retransmit ≠ seq.FAR ∨
            seq.FAR.val ≤ self1.now.val + max 1000 self1.rtt.rto.val) ∧
          at_.val ≤ tm.retransmit.val := by
        obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base at_
        have atLe : at_.val ≤ tm.retransmit.val := Nat.le_of_eq (congrArg UScalar.val hre.symm)
        have hw' : tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) := by
          rw [hre, ha, htw, hp, hi]; exact hw
        have timerArmed : tm.retransmit ≠ seq.FAR ∨
            seq.FAR.val ≤ self1.now.val + max 1000 self1.rtt.rto.val := by
          simpa only [hre] using armed
        by_cases hrx : (self1.cold_mask &&& conn.COLD_RX) = 0#u8
        · exact ⟨tm, by simp [hrx, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed, atLe⟩
        · cases hth : self1.ecn.timer_hold with
          | false => exact ⟨tm, by simp [hrx, hth, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed, atLe⟩
          | true =>
            by_cases hf : self1.timers.retransmit = seq.FAR
            · exact ⟨tm, by simp [hrx, hth, hf, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed, atLe⟩
            · by_cases hgt : at_ > self1.timers.retransmit
              · exact ⟨tm, by simp [hrx, hth, hf, hgt, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed, atLe⟩
              · exact ⟨self1.timers, by simp only [hrx, hth, hf, hgt, Bool.false_eq_true, ↓reduceIte]; rfl,
                  rfl, rfl, rfl, rfl, Or.inr rfl, Or.inl hf,
                  by have notLater : ¬ self1.timers.retransmit.val < at_.val := hgt
                     omega⟩
      obtain ⟨tm, hs2_ok, ha, htw, hp, hi, hw, timerArmed, atLe⟩ := hs2
      have sameRto : rto = connRtoU64 self1 := by
        have values := hrto.symm.trans (TcpLayerTopCloseSpec.rto_ms_spec iR iM eR eM base)
        simpa only [Result.ok.injEq, connRtoU64, base] using values
      have deadlineLe : (core.num.U64.saturating_add self1.now (connRtoU64 self1)).val ≤
          tm.retransmit.val := by
        rw [← sameRto]; exact atLe
      have hidle : ∃ b : Bool, alive.Conn.idle_on iR iM eR eM { base with timers := tm } = ok b := by
        unfold alive.Conn.idle_on
        cases self1.idle <;> exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hidle
      dsimp only [base] at hrto hs2_ok hb
      cases b with
      | false =>
        refine ⟨{ base with changed := true, timers := tm }, ?_,
          tm, base.retrans, self1.outstanding_since,
          rfl, ha, htw, hp, hi, hw, rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), ⟨fun _ => timerArmed, fun full _ _ => (hge (by rw [full])).elim,
            Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl deadlineLe),
            fun _ => ⟨rfl, rfl, fun hon => by unfold alive.Conn.idle_on at hb; simp [hon] at hb⟩⟩⟩
        rw [hrto, bind_ok]
        simp only [lift, bind_ok]
        rw [hs2_ok, bind_ok, hb, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      | true =>
        refine ⟨{ base with changed := true, timers := tm, outstanding_since := self1.now }, ?_,
          tm, base.retrans, self1.now,
          rfl, ha, htw, hp, hi, hw, rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), ⟨fun _ => timerArmed, fun full _ _ => (hge (by rw [full])).elim,
            Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inr (Or.inl deadlineLe),
            fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩⟩
        rw [hrto, bind_ok]
        simp only [lift, bind_ok]
        rw [hs2_ok, bind_ok, hb, bind_ok]
        simp only [↓reduceIte]
        rfl
  obtain ⟨c', htail_ok, tm, ret, os, hc'_eq, ha, htw, hp, hi, hw_or,
    hr1, hr2, hr2s, hps, hnao, hr1a, timerArmed, timerTail, t_us, t_ps, t_os, t_rt, t_part⟩ := htail
  have hcms' : ColdMaskSound c' := by
    rw [hc'_eq]
    exact coldMaskSound_of_fields h_cms1 rfl rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl hr1a rfl rfl
  have hrun_all : arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' := by
    unfold arrive.Conn.advance_una_inner
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.send.fin, fin_at))).trans ?_
    · dsimp only [fin_at]; cases c.send.fin <;> rfl
    simp only [bind_ok, uncurry_apply_pair, hiss1, hts, hte, hacked, lift, hbuf_ok, hnxt_m, hedge_ok,
      hcm0_rx]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self1)).trans ?_
    · cases hcold : ((c.cold_mask &&& conn.COLD_RX) != 0#u8) || ece_block with
      | true =>
        simp only [↓reduceIte]
        exact hs1_t hcold
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rtt', ka, cg, hsamp, hnf, hcg, hself1_eq⟩ := hs1_f hcold
        rw [hsamp, bind_ok]
        refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.congestion.recovery, false))).trans ?_
        · cases hrc : c.congestion.recovery with
          | Fast => exact absurd hrc hnf
          | None | Timeout => rfl
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        change Std.bind (congestion.open_ack { c.congestion with recovery := c.congestion.recovery } acked c.send.una c.send.max) _ = _
        rw [hcg, bind_ok, hself1_eq]
    rw [bind_ok]
    simp only [lift, bind_ok] at htail_ok
    exact htail_ok
  refine ⟨c', ⟨hrun_all,
    by rw [hc'_eq]; exact h_st, by rw [hc'_eq]; exact h_ow, by rw [hc'_eq]; exact h_ao,
    by rw [hc'_eq], by rw [hc'_eq]; exact h_na, by rw [hc'_eq]; exact h_id,
    by rw [hc'_eq]; exact h_kao, by rw [hc'_eq]; exact h_tsr,
    by rw [hc'_eq]; exact h_def, hcms',
    by rw [hc'_eq]; exact h_hrx, by rw [hc'_eq]; exact h_lrx,
    by rw [hc'_eq]; exact h_now, by rw [hc'_eq]; exact h_las, by rw [hc'_eq]; exact h_ls,
    by rw [hc'_eq]; exact h_ad, by rw [hc'_eq]; exact h_en,
    by rw [hc'_eq]; exact h_tbs, by rw [hc'_eq]; exact h_tml, by rw [hc'_eq]; exact h_ag,
    by rw [hc'_eq, ha, h_tm], by rw [hc'_eq, htw, h_tm],
    by rw [hc'_eq, hp, h_tm], by rw [hc'_eq, hi, h_tm],
    by rw [hc'_eq]; exact hw_or.elim Or.inl (fun h => Or.inr (h.trans h_tm)),
    by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd],
    by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd],
    by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd], by rw [hc'_eq, h_snd],
    by rw [hc'_eq, h_snd]; exact hwf_r, by rw [hc'_eq, h_snd]; exact hcap_r,
    by rw [hc'_eq, h_snd]; exact hlen_r, by rw [hc'_eq, h_snd]; exact hbyte_r,
    by rw [hc'_eq]; exact h_rcv,
    by rw [hc'_eq]; exact h_wf1, by rw [hc'_eq]; exact h_bd1, by rw [hc'_eq]; exact h_rcfg,
    by rw [hc'_eq]; exact h_op, by rw [hc'_eq]; exact h_isn,
    by rw [hc'_eq]; exact h_pu, by rw [hc'_eq]; exact h_pa,
    by rw [hc'_eq]; exact h_bnd, by rw [hc'_eq]; exact h_rst,
    by rw [hc'_eq]; exact h_kam, by rw [hc'_eq]; exact h_utm,
    by rw [hc'_eq]; exact h_lh, by rw [hc'_eq]; exact h_kaf,
    by rw [hc'_eq]; exact h_kaa, by rw [hc'_eq]; exact h_uta,
    by rw [hc'_eq]; exact h_se, by rw [hc'_eq]; exact h_gen,
    by rw [hc'_eq, hr1, h_r1m], by rw [hc'_eq, hr2, h_r2m], by rw [hc'_eq, hr2s, h_r2sm],
    by rw [hc'_eq, hps, h_ps], by rw [hc'_eq, hnao, h_nao],
    by rw [hc'_eq]; exact h_tos, by rw [hc'_eq]; exact h_hl, by rw [hc'_eq]; exact h_rep,
    by rw [hc'_eq]; exact h_ch, by rw [hc'_eq]; exact h_ecn, by rw [hc'_eq]; exact h_rcold,
    by rw [hc'_eq]; exact h_alg, by rw [hc'_eq]; exact h_ots,
    by rw [hc'_eq]; exact h_ftw, by rw [hc'_eq]; exact h_twf, by rw [hc'_eq]; exact h_sact,
    by rw [hc'_eq]; exact h_sk1, by rw [hc'_eq]; exact h_skcap1,
    by rw [hc'_eq]; exact h_scu, by rw [hc'_eq]; exact h_scr, by rw [hc'_eq]; exact h_scpm,
    by rw [hc'_eq]; exact h_sctba, by rw [hc'_eq]; exact h_sctb, by rw [hc'_eq]; exact h_scto⟩, ?_⟩
  constructor
  · intro partialAck
    have armed := timerArmed (by rw [hs1_max]; exact partialAck)
    rw [hc'_eq]
    exact armed
  · refine ⟨?_, ?_⟩
    · intro full cold hold
      have coldSelf : (self1.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
        intro zero
        have hrx := h_cms1.2 (by simp only [coldRx, h_ecn, hold, Bool.or_true, Bool.true_or])
        exact hrx (congrArg UScalar.val zero)
      have tail := timerTail (by rw [hs1_max]; exact full) coldSelf (by rw [h_ecn]; exact hold)
      rw [hc'_eq]
      simpa only [h_tm, connRtoU64] using tail
    · rw [hc'_eq]
      refine ⟨karnSeq, karnTime, karnActive, ?_, ?_⟩
      · intro data
        dsimp only [c1] at observed
        rw [dataRtt data] at observed
        exact observed
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← s1_us, ← h_now]; exact t_us
        · rw [← s1_ps]; exact t_ps
        · rw [← s1_os, ← h_now]; exact t_os
        · rcases t_rt with h | h | ⟨full, ece, hold, kept⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (by rw [← h_now]; exact h))
          · exact Or.inr (Or.inr ⟨full.trans hs1_max, ece, by rw [← h_ecn]; exact hold,
              by rw [kept, h_tm]⟩)
        · intro partialAck
          obtain ⟨u, r, o⟩ := t_part (by rw [hs1_max]; exact partialAck)
          exact ⟨u.trans h_now, r, fun hon => (o (h_id.trans hon)).trans h_now⟩
        · exact s1_ua

theorem advance_una_inner_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send.buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (huna_lt : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    let finAt := match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val
    let ackedNat := min ack.val finAt - max c.send.una.val (c.send.iss.val + 1)
    ∃ (c' : conn.Conn B E),
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' ∧
      c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧ c'.changed = true ∧
      c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.keep_alive_owed = c.keep_alive_owed ∧
      c'.ts_recent = c.ts_recent ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧
      c'.has_rx_ack_window = c.has_rx_ack_window ∧ c'.last_rx_ack_window = c.last_rx_ack_window ∧
      c'.now = c.now ∧ c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.ends = c.ends ∧
      c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧ c'.agreed = c.agreed ∧
      c'.timers.ack = c.timers.ack ∧ c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧ c'.timers.idle = c.timers.idle ∧
      (c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c.timers) ∧
      c'.send.iss = c.send.iss ∧ c'.send.una = ack ∧
      c'.send.next = (if c.send.next < ack then ack else c.send.next) ∧
      c'.send.max = c.send.max ∧ c'.send.window = c.send.window ∧
      c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
      c'.send.max_window = c.send.max_window ∧ c'.send.fin = c.send.fin ∧
      RingWf lwB c'.send.buffer ∧
      (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      c'.send.buffer.len.val = c.send.buffer.len.val - ackedNat ∧
      (∀ k, k < c'.send.buffer.len.val →
        ringByteAt lwB c'.send.buffer k = ringByteAt lwB c.send.buffer (ackedNat + k)) ∧
      c'.recv = c.recv ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
      c'.opened = c.opened ∧ c'.isn = c.isn ∧
      c'.probes_unanswered = c.probes_unanswered ∧ c'.probe_answered = c.probe_answered ∧
      c'.bound = c.bound ∧ c'.reset = c.reset ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
      c'.keep_alive_at = c.keep_alive_at ∧ c'.user_timeout_at = c.user_timeout_at ∧
      c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
      c'.retrans.r1_ms = c.retrans.r1_ms ∧ c'.retrans.r2_ms = c.retrans.r2_ms ∧
      c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
      c'.retrans.probe_seen = c.retrans.probe_seen ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.reports = c.reports ∧
      c'.challenge = c.challenge ∧ c'.ecn = c.ecn ∧ c'.recv_cold = c.recv_cold ∧
      c'.cc.algorithm = c.cc.algorithm ∧ c'.offer_timestamps = c.offer_timestamps ∧
      c'.reopen.from_tw = false ∧ c'.reopen.tw_at_far = c.reopen.tw_at_far ∧
      c'.reopen.saved.active = (if c.reopen.from_tw then false else c.reopen.saved.active) ∧
      TcpLayerSackInv.RunsInv lwE c'.sacked ack.val c.send.max.val ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.rxt = c.send_cold.rxt ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
      c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
      c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
      c'.send_cold.ts_offset = c.send_cold.ts_offset := by
  obtain ⟨row, facts, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts⟩

/-- A partial ACK retains a finite retransmission timer or allocates its actual post-sample RTO. -/
theorem advance_una_inner_retransmit_armed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send.buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (huna_lt : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack.val < c.send.max.val → row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) := by
  obtain ⟨row, facts, armed, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, armed⟩

/-- Full advancing ACKs expose exact retention or their actual post-update timer allocation. -/
theorem advance_una_inner_full_ack_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send.buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (huna_lt : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack = c.send.max → c.ecn.timer_hold = true →
        if ece_block then
          (row.timers.retransmit = c.timers.retransmit ∧ c.timers.retransmit ≠ seq.FAR) ∨
          row.timers.retransmit = core.num.U64.saturating_add row.now (connRtoU64 row)
        else row.timers.retransmit = c.timers.retransmit) := by
  obtain ⟨row, facts, _, tail, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  refine ⟨row, facts.1, ?_⟩
  intro full hold
  have cold : (c.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
    intro zero
    have hrx := hcms.2 (by simp only [coldRx, hold, Bool.or_true, Bool.true_or])
    exact hrx (congrArg UScalar.val zero)
  have result := tail full cold hold
  cases ece_block
  · exact result
  · exact result.imp_left (fun ⟨same, finite, _⟩ => ⟨same, finite⟩)

/-- A full advancing ECE ACK with the hold active retains a timer at
least as late as its actual post-sample timeout allocation. -/
theorem advance_una_inner_full_ack_ece_deadline (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send.buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (huna_lt : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps true = ok row ∧
      (ack = c.send.max → c.ecn.timer_hold = true →
        (core.num.U64.saturating_add row.now (connRtoU64 row)).val ≤ row.timers.retransmit.val) := by
  obtain ⟨row, facts, _, tail, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps true
    hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  refine ⟨row, facts.1, ?_⟩
  intro full hold
  have cold : (c.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
    intro zero
    have rx := hcms.2 (by simp only [coldRx, hold, Bool.or_true, Bool.true_or])
    exact rx (congrArg UScalar.val zero)
  have result := tail full cold hold
  simp only [↓reduceIte] at result
  rcases result with ⟨_, _, bound⟩ | allocated
  · exact bound
  · rw [allocated]


/-- An advancing ACK can keep only a previously active Karn marker beyond its edge. -/
theorem advance_una_inner_retransmit_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send.buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (huna_lt : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack.val < c.send.max.val → row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) ∧
      row.karn.seq = c.karn.seq ∧ row.karn.sent_at = c.karn.sent_at ∧
      (row.karn.active = true → c.karn.active = true ∧ ack.val < c.karn.seq.val ∧ c.agreed.stamps = .Off) ∧
      (c.send.iss.val < c.send.una.val → AckRttObservation iR iM eR eM c stamps ack row.rtt hvalid) := by
  obtain ⟨row, facts, armed, _, k1, k2, k3, k4, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, armed, k1, k2, k3, k4⟩

/-- The retransmission clocks an advancing ACK leaves (`AdvanceUnaTimers`). -/
theorem advance_una_inner_timer_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send.buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val)
    (huna_lt : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      AdvanceUnaTimers c row ack ece_block := by
  obtain ⟨row, facts, _, _, _, _, _, _, timers⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, timers⟩

/-! ## 4. `duplicate_total_spec` -/

/-- `true` exactly for CUBIC: the flag `lossThresholdFor` takes. -/
def isCubic : congestion.Algorithm → Bool
  | .Reno => false
  | .Cubic => true

/-- cwnd on entering fast recovery: ssthresh plus three segments, saturating
(`duplicate_ack`), and for CUBIC also capped at `LARGEST_WINDOW`
(`cubic_duplicate_ack`). -/
def dupCwnd : congestion.Algorithm → Nat → Nat → Nat
  | .Reno, ss, mss => min (2 ^ 64 - 1) (ss + 3 * mss)
  | .Cubic, ss, mss => min (min (2 ^ 64 - 1) (ss + 3 * mss)) 1073725440

theorem dupCwnd_le (a : congestion.Algorithm) (ss mss : Nat) : dupCwnd a ss mss ≤ ss + 3 * mss := by
  cases a <;> simp only [dupCwnd] <;> omega

/-- The exact guard under which `duplicate` enters fast retransmit
(`Resend::First`): the ACK carries the same window as the last one
(`has_rx_ack_window` and `last_rx_ack_window == window`), and the congestion
state passes `DupFirstGuard` at SND.UNA (not in fast recovery, the third
duplicate, SND.UNA covers more than `recover`). -/
def DuplicateFirstGuard (c : conn.Conn B E) (window : U16) : Prop :=
  c.has_rx_ack_window = true ∧ c.last_rx_ack_window = window ∧
    DupFirstGuard c.congestion c.send.una

/-- The repeated-loss cap guard in `duplicate` (with `was_fast` false): SND.UNA
inside the previous loss episode `[prev_loss_start, prev_loss_end)`. -/
def PrevLossCap (c : conn.Conn B E) : Bool :=
  ((c.send_cold.prev_loss_end != 0#u64) && (c.send.una >= c.send_cold.prev_loss_start)) &&
    (c.send.una < c.send_cold.prev_loss_end)

/-- The repeated-loss cap decreases the previous congestion values, apart
from their segment floors, and retains the algorithm's cap. -/
def PreviousLossCapOutcome (c : conn.Conn B E) (cg : congestion.Congestion) : Prop :=
  cg.cwnd.val ≤ max (c.congestion.cwnd.val - 1) cg.mss.val ∧
  cg.ssthresh.val ≤ max (c.congestion.ssthresh.val - 1) (2 * cg.mss.val) ∧
  cg.cwnd.val ≤ (if isCubic c.cc.algorithm then cg.ssthresh.val
    else max (c.congestion.cwnd.val / 2) cg.mss.val)

theorem duplicate_total_cap_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (window : U16) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (huna_lo : seq.CYCLE.val ≤ c.send.una.val)
    (huna_lt_max : c.send.una.val < c.send.max.val) (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool)
      (ecn' : conn.EcnState) (sc : conn.SendCold) (cb : congestion.Cubic),
      arrive.Conn.duplicate iR iM eR eM c window ece_block =
        ok { c with
          cold_mask := cm, resend := rs, congestion := cg,
          karn := { c.karn with active := ka },
          ecn := ecn', send_cold := sc,
          cc := { c.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          cold_mask := cm, resend := rs, congestion := cg,
          karn := { c.karn with active := ka },
          ecn := ecn', send_cold := sc,
          cc := { c.cc with cubic := cb } } ∧
      ecn'.enabled = c.ecn.enabled ∧ ecn'.ece_owed = c.ecn.ece_owed ∧
      ecn'.timer_hold = c.ecn.timer_hold ∧
      sc.urgent = c.send_cold.urgent ∧ sc.urgent_active = c.send_cold.urgent_active ∧
      sc.path_mss = c.send_cold.path_mss ∧
      sc.ts_bytes_at = c.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.send_cold.ts_bytes ∧
      sc.ts_offset = c.send_cold.ts_offset ∧
      (DuplicateFirstGuard c window →
        rs = conn.Resend.First ∧ ka = false ∧
        sc.rxt = c.send.una ∧ sc.loss_flight.val = c.send.max.val - c.send.una.val ∧
        cg.recovery = congestion.Recovery.Fast ∧ cg.recover.val = c.send.max.val - 1 ∧
        cg.mss = c.congestion.mss ∧
        cg.ssthresh.val ≤ lossThresholdFor (isCubic c.cc.algorithm)
          (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
        (cg.cwnd.val ≤ c.congestion.cwnd.val ∨ cg.cwnd.val ≤ cg.ssthresh.val + 3 * c.congestion.mss.val) ∧
        (ece_block = false → PrevLossCap c = false →
          cg.ssthresh.val = lossThresholdFor (isCubic c.cc.algorithm)
            (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
          (c.congestion.repair = congestion.Repair.Partial →
            cg.cwnd.val = dupCwnd c.cc.algorithm cg.ssthresh.val c.congestion.mss.val))) ∧
      (¬ DuplicateFirstGuard c window → ka = c.karn.active) ∧
      (DuplicateFirstGuard c window → PrevLossCap c = true → PreviousLossCapOutcome c cg) ∧
      (c.agreed.ecn = .Off → ecn' = c.ecn) := by
  unfold arrive.Conn.duplicate
  by_cases hskip : (¬ c.has_rx_ack_window) || (c.last_rx_ack_window != window)
  · refine ⟨c.cold_mask, c.resend, c.congestion, c.karn.active, c.ecn, c.send_cold, c.cc.cubic,
      by simp only [hskip, ↓reduceIte], hwf, rfl, hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun hg => absurd hskip (by rw [hg.1, hg.2.1]; simp), fun _ => rfl,
      (fun hg => absurd hskip (by rw [hg.1, hg.2.1]; simp)), fun _ => rfl⟩
  · have hsk : c.has_rx_ack_window = true ∧ c.last_rx_ack_window = window := by
      revert hskip
      cases c.has_rx_ack_window <;> by_cases hw : c.last_rx_ack_window = window <;> simp [hw]
    simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fl, hfl, hflv⟩ := seq_sub0_spec c.send.max c.send.una
    have hflight : congestion.flight c.send.una c.send.max = ok fl := by unfold congestion.flight; exact hfl
    set was_fast : Bool := match c.congestion.recovery with | .Fast => true | _ => false
    have hdup : ∃ (cg1 : congestion.Congestion) (cb1 : congestion.Cubic) (res1 : conn.Resend),
        (match c.cc.algorithm with
         | congestion.Algorithm.Reno => do
             let (c2, r1) ← congestion.duplicate_ack { c.congestion with recovery := c.congestion.recovery }
               fl c.send.una c.send.max
             ok (c2, c.cc.cubic, congestion.Algorithm.Reno, r1)
         | congestion.Algorithm.Cubic => do
             let (c2, cb, r1) ← congestion.cubic_duplicate_ack { c.congestion with recovery := c.congestion.recovery }
               c.cc.cubic fl c.send.una c.send.max
             ok (c2, cb, congestion.Algorithm.Cubic, r1)) =
        ok (cg1, cb1, c.cc.algorithm, res1) ∧
        CongestionWf cg1 cb1 ∧
        ((match cg1.recovery with | .Fast => true | _ => false) = true →
          res1 = conn.Resend.First ∨ was_fast = true) ∧
        (cg1.recovery = .Timeout → c.congestion.recovery = .Timeout) ∧
        (res1 = conn.Resend.First ↔ DupFirstGuard c.congestion c.send.una) ∧
        (res1 = conn.Resend.First →
          cg1.recovery = .Fast ∧ cg1.recover.val = c.send.max.val - 1 ∧
          cg1.mss = c.congestion.mss ∧ cg1.repair = c.congestion.repair ∧
          cg1.ssthresh.val = lossThresholdFor (isCubic c.cc.algorithm) fl.val c.congestion.mss.val ∧
          cg1.cwnd.val = dupCwnd c.cc.algorithm cg1.ssthresh.val c.congestion.mss.val) := by
      have e : ({ c.congestion with recovery := c.congestion.recovery } : congestion.Congestion).mss =
          c.congestion.mss := rfl
      have hrec_wf : ∀ r : U64,
          (r = c.congestion.recover ∨ r.val = c.send.max.val - 1) →
          seq.CYCLE.val ≤ r.val ∧ r.val < seq.LIMIT.val := by
        intro r hr
        rcases hr with rfl | hr
        · exact ⟨hwf.2.1, hwf.2.2⟩
        · omega
      cases halg : c.cc.algorithm with
      | Reno =>
        obtain ⟨cg1, res1, hd, hm1, hrec1, hrep1, hfast_raw, htimeout, hiff, hfirst⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec
            { c.congestion with recovery := c.congestion.recovery } fl c.send.una c.send.max hwf.1
        have hfast_imp : (match cg1.recovery with | .Fast => true | _ => false) = true →
            res1 = conn.Resend.First ∨ was_fast = true := by
          intro hrf
          have hrf' : cg1.recovery = congestion.Recovery.Fast := by
            cases h : cg1.recovery <;> simp [h] at hrf; rfl
          rcases hfast_raw hrf' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by dsimp only [was_fast]; rw [h2])
        exact ⟨cg1, c.cc.cubic, res1, by simp only [hd, bind_ok, uncurry_apply_pair],
          ⟨by rw [hm1]; exact hwf.1, (hrec_wf _ hrec1).1, (hrec_wf _ hrec1).2⟩, hfast_imp, htimeout, hiff,
          fun h => by
            obtain ⟨a1, _, a3, a4, a5⟩ := hfirst h
            rw [e] at a4 a5
            refine ⟨a1, a3, hm1, hrep1, ?_, a5⟩
            rw [a4]; simp only [isCubic, lossThresholdFor, lossThreshold, Bool.false_eq_true, ↓reduceIte]⟩
      | Cubic =>
        obtain ⟨cg1, cb1, res1, hd, hm1, hrec1, hrep1, hfast_raw, htimeout, hiff, hfirst⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec
            { c.congestion with recovery := c.congestion.recovery } c.cc.cubic fl c.send.una c.send.max hwf.1
        have hfast_imp : (match cg1.recovery with | .Fast => true | _ => false) = true →
            res1 = conn.Resend.First ∨ was_fast = true := by
          intro hrf
          have hrf' : cg1.recovery = congestion.Recovery.Fast := by
            cases h : cg1.recovery <;> simp [h] at hrf; rfl
          rcases hfast_raw hrf' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by dsimp only [was_fast]; rw [h2])
        exact ⟨cg1, cb1, res1, by simp only [hd, bind_ok, uncurry_apply_pair],
          ⟨by rw [hm1]; exact hwf.1, (hrec_wf _ hrec1).1, (hrec_wf _ hrec1).2⟩, hfast_imp, htimeout, hiff,
          fun h => by
            obtain ⟨a1, _, a3, a4, a5⟩ := hfirst h
            rw [e] at a4 a5
            refine ⟨a1, a3, hm1, hrep1, ?_, a5⟩
            rw [a4]; simp only [isCubic, lossThresholdFor, ↓reduceIte, Nat.mul_comm fl.val 7]⟩
    obtain ⟨cg1, cb1, res1, hdup_ok, hwf1, hfast_imp, htimeout, hiff1, hfirst1⟩ := hdup
    have hcg2 : ∃ cg2 : congestion.Congestion,
        (if ece_block then do
          let i ← seq.min64 cg1.cwnd c.congestion.cwnd
          let i1 ← seq.min64 cg1.ssthresh c.congestion.ssthresh
          ok { cg1 with cwnd := i, ssthresh := i1 }
         else ok cg1) = ok cg2 ∧
        cg2.mss = cg1.mss ∧ cg2.recover = cg1.recover ∧ cg2.recovery = cg1.recovery ∧ cg2.repair = cg1.repair ∧
        cg2.ssthresh.val ≤ cg1.ssthresh.val ∧
        (ece_block = true → cg2.cwnd.val ≤ c.congestion.cwnd.val) ∧
        (ece_block = false → cg2 = cg1) := by
      cases ece_block with
      | false => exact ⟨cg1, rfl, rfl, rfl, rfl, rfl, le_refl _, (fun h => by cases h), fun _ => rfl⟩
      | true =>
        obtain ⟨i, hi, hiv⟩ := seq_min64_total cg1.cwnd c.congestion.cwnd
        obtain ⟨i1, hi1, hi1v⟩ := seq_min64_total cg1.ssthresh c.congestion.ssthresh
        exact ⟨{ cg1 with cwnd := i, ssthresh := i1 }, by simp only [↓reduceIte, hi, bind_ok, hi1], rfl, rfl, rfl, rfl,
          by show i1.val ≤ cg1.ssthresh.val; rw [hi1v]; omega,
          fun _ => by show i.val ≤ c.congestion.cwnd.val; rw [hiv]; omega, fun h => by cases h⟩
    obtain ⟨cg2, hcg2_ok, hm2, hrec2, hrcy2, hrep2, hss2, hece2, hnece2⟩ := hcg2
    have hwf2 : CongestionWf cg2 cb1 :=
      ⟨by rw [hm2]; exact hwf1.1, by rw [hrec2]; exact hwf1.2.1, by rw [hrec2]; exact hwf1.2.2⟩
    have hs1 : ∃ (cm1 : U8) (rs1 : conn.Resend) (cg3 : congestion.Congestion) (ka1 : Bool)
        (ecn1 : conn.EcnState) (sc1 : conn.SendCold),
        Std.bind (match res1 with | .No => ok false | .First => ok true | .Lost => ok false)
        (fun b => if b then do
          let self2 ← if was_fast then
              ok { c with
                congestion := cg2,
                send_cold := { c.send_cold with loss_flight := fl, sack_resent := 0#u64 },
                cc := { c.cc with cubic := cb1 } }
            else
              arrive.Conn.init_recovery_budget iR iM eR eM
                { c with
                  congestion := cg2,
                  send_cold := { c.send_cold with loss_flight := fl, sack_resent := 0#u64 },
                  cc := { c.cc with cubic := cb1 } } fl c.send.una c.send.max
          let c3 ← if (((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
              (c.send.una >= self2.send_cold.prev_loss_start)) &&
              (c.send.una < self2.send_cold.prev_loss_end) then do
              let i ← seq.sub0 c.congestion.ssthresh 1#u64
              let i1 ← 2#u64 * self2.congestion.mss
              let ssthresh_cap ← seq.max64 i i1
              let ssthresh ← seq.min64 self2.congestion.ssthresh ssthresh_cap
              let cwnd_cap ← match c.cc.algorithm with
                | congestion.Algorithm.Reno => do
                    let i2 ← c.congestion.cwnd / 2#u64
                    seq.max64 i2 self2.congestion.mss
                | congestion.Algorithm.Cubic =>
                    if c.congestion.cwnd > self2.congestion.mss then c.congestion.cwnd - 1#u64
                    else ok c.congestion.cwnd
              let i2 ← seq.min64 ssthresh cwnd_cap
              ok { self2.congestion with cwnd := i2, ssthresh }
            else ok self2.congestion
          let (e, b1) ← match self2.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
          let (s, es) ← if b1 then ok (self2.send, { self2.ecn with cwr_owed := true, reduced_until := self2.send.max })
            else ok (self2.send, self2.ecn)
          conn.Conn.refresh_cold_mask iR iM eR eM
            { self2 with
              resend := conn.Resend.First,
              agreed := { self2.agreed with ecn := e },
              send := s, congestion := c3, karn := { self2.karn with active := false },
              ecn := es, send_cold := { self2.send_cold with rxt := c.send.una } }
         else ok { c with congestion := cg2, cc := { c.cc with cubic := cb1 } }) =
        ok { c with
          cold_mask := cm1, resend := rs1, congestion := cg3,
          karn := { c.karn with active := ka1 }, ecn := ecn1, send_cold := sc1,
          cc := { c.cc with cubic := cb1 } } ∧
        CongestionWf cg3 cb1 ∧
        (cm1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { c with
          cold_mask := cm1, resend := rs1, congestion := cg3,
          karn := { c.karn with active := ka1 }, ecn := ecn1, send_cold := sc1,
          cc := { c.cc with cubic := cb1 } } ∧
        ecn1.enabled = c.ecn.enabled ∧ ecn1.ece_owed = c.ecn.ece_owed ∧ ecn1.timer_hold = c.ecn.timer_hold ∧
        (c.agreed.ecn = .Off → ecn1 = c.ecn) ∧
        sc1.urgent = c.send_cold.urgent ∧ sc1.urgent_active = c.send_cold.urgent_active ∧
        sc1.path_mss = c.send_cold.path_mss ∧
        sc1.ts_bytes_at = c.send_cold.ts_bytes_at ∧ sc1.ts_bytes = c.send_cold.ts_bytes ∧
        sc1.ts_offset = c.send_cold.ts_offset ∧
        (res1 = conn.Resend.First →
          rs1 = conn.Resend.First ∧ ka1 = false ∧ sc1.rxt = c.send.una ∧ sc1.loss_flight = fl ∧
          cg3.recovery = cg2.recovery ∧ cg3.recover = cg2.recover ∧ cg3.mss = cg2.mss ∧
          cg3.repair = cg2.repair ∧ cg3.ssthresh.val ≤ cg2.ssthresh.val ∧
          (cg3 = cg2 ∨ cg3.cwnd.val ≤ cg3.ssthresh.val) ∧
          (PrevLossCap c = false → cg3 = cg2) ∧
          (was_fast = false → PrevLossCap c = true → PreviousLossCapOutcome c cg3)) ∧
        (res1 ≠ conn.Resend.First → ka1 = c.karn.active ∧ cg3 = cg2) := by
      cases hres1 : res1 with
      | No | Lost =>
        have hfast_was : (match cg2.recovery with | .Fast => true | _ => false) = true →
            (match c.congestion.recovery with | .Fast => true | _ => false) = true := by
          intro h
          rw [hrcy2] at h
          rcases hfast_imp h with h1 | h2
          · rw [hres1] at h1; cases h1
          · exact h2
        have hsound : ColdMaskSound { c with
            cold_mask := c.cold_mask, resend := c.resend,
            congestion := cg2, karn := { c.karn with active := c.karn.active }, ecn := c.ecn,
            send_cold := c.send_cold, cc := { c.cc with cubic := cb1 } } :=
          coldMaskSound_of_fields hcms rfl rfl rfl rfl rfl rfl hfast_was (fun h => htimeout (hrcy2 ▸ h)) rfl rfl rfl rfl rfl rfl id rfl rfl
        refine ⟨c.cold_mask, c.resend, cg2, c.karn.active, c.ecn, c.send_cold, ?_,
          hwf2, rfl, hsound, rfl, rfl, rfl, (fun _ => rfl), rfl, rfl, rfl, rfl, rfl, rfl,
          (fun h => by cases h), fun _ => ⟨rfl, rfl⟩⟩
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      | First =>
        simp only [bind_ok, ↓reduceIte]
        let base2 : conn.Conn B E := { c with
          congestion := cg2,
          send_cold := { c.send_cold with loss_flight := fl, sack_resent := 0#u64 },
          cc := { c.cc with cubic := cb1 } }
        have hs2 : ∃ sc2 : conn.SendCold,
            (if was_fast then ok base2
             else arrive.Conn.init_recovery_budget iR iM eR eM base2 fl c.send.una c.send.max) =
            ok { base2 with send_cold := sc2 } ∧
            sc2.urgent = c.send_cold.urgent ∧ sc2.urgent_active = c.send_cold.urgent_active ∧
            sc2.path_mss = c.send_cold.path_mss ∧
            sc2.ts_bytes_at = c.send_cold.ts_bytes_at ∧ sc2.ts_bytes = c.send_cold.ts_bytes ∧
            sc2.ts_offset = c.send_cold.ts_offset ∧
            sc2.loss_flight = fl ∧ sc2.prev_loss_end = c.send_cold.prev_loss_end ∧
            sc2.prev_loss_start = c.send_cold.prev_loss_start := by
          cases was_fast with
          | true => exact ⟨base2.send_cold, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | false =>
            obtain ⟨bud, hbud⟩ := init_recovery_budget_total_spec iR iM eR eM base2 fl c.send.una c.send.max
            exact ⟨{ base2.send_cold with ep_seg_budget := bud, ep_seg_sent := 0#u64, ep_round_end := c.send.una, ep_partial := .NotYet },
              by simp only [Bool.false_eq_true, ↓reduceIte, hbud], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨sc2, hs2_ok, hu2, hua2, hpm2, htba2, htb2, hto2, hlfB, hplE2, hplS2⟩ := hs2
        let self2 : conn.Conn B E := { base2 with send_cold := sc2 }
        have hc3 : ∃ cg3 : congestion.Congestion,
            (if (((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
                (c.send.una >= self2.send_cold.prev_loss_start)) &&
                (c.send.una < self2.send_cold.prev_loss_end) then do
                let i ← seq.sub0 c.congestion.ssthresh 1#u64
                let i1 ← 2#u64 * self2.congestion.mss
                let ssthresh_cap ← seq.max64 i i1
                let ssthresh ← seq.min64 self2.congestion.ssthresh ssthresh_cap
                let cwnd_cap ← match c.cc.algorithm with
                  | congestion.Algorithm.Reno => do
                      let i2 ← c.congestion.cwnd / 2#u64
                      seq.max64 i2 self2.congestion.mss
                  | congestion.Algorithm.Cubic =>
                      if c.congestion.cwnd > self2.congestion.mss then c.congestion.cwnd - 1#u64
                      else ok c.congestion.cwnd
                let i2 ← seq.min64 ssthresh cwnd_cap
                ok { self2.congestion with cwnd := i2, ssthresh }
             else ok self2.congestion) = ok cg3 ∧ CongestionWf cg3 cb1 ∧
            cg3.recovery = cg2.recovery ∧ cg3.recover = cg2.recover ∧ cg3.mss = cg2.mss ∧
            cg3.repair = cg2.repair ∧ cg3.ssthresh.val ≤ cg2.ssthresh.val ∧
            (cg3 = cg2 ∨ cg3.cwnd.val ≤ cg3.ssthresh.val) ∧
            (PrevLossCap c = false → cg3 = cg2) ∧
            (was_fast = false → PrevLossCap c = true → PreviousLossCapOutcome c cg3) := by
          by_cases hcond : ((((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
              (c.send.una >= self2.send_cold.prev_loss_start)) &&
              (c.send.una < self2.send_cold.prev_loss_end))
          · obtain ⟨i, hi, hiv⟩ := seq_sub0_spec c.congestion.ssthresh 1#u64
            have h2v : (2#u64).val = 2 := rfl
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
              (UScalar.mul_spec (x := 2#u64) (y := cg2.mss) (by rw [u64_max_eq, h2v]; have := hwf2.1; omega))
            obtain ⟨sc, hsc, hscv⟩ := seq_max64_total i i1
            obtain ⟨sst, hsst, hsstv⟩ := seq_min64_total cg2.ssthresh sc
            have hcap : ∃ cw_cap : U64,
                (match c.cc.algorithm with
                 | .Reno => do let i2 ← c.congestion.cwnd / 2#u64; seq.max64 i2 cg2.mss
                 | .Cubic => if c.congestion.cwnd > cg2.mss then c.congestion.cwnd - 1#u64 else ok c.congestion.cwnd) =
                ok cw_cap ∧
                cw_cap.val ≤ max (c.congestion.cwnd.val - 1) cg2.mss.val ∧
                (c.cc.algorithm = .Reno → cw_cap.val = max (c.congestion.cwnd.val / 2) cg2.mss.val) := by
              cases halg : c.cc.algorithm with
              | Reno =>
                obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := c.congestion.cwnd) (y := 2#u64) (by decide)
                obtain ⟨m, hm, hmv⟩ := seq_max64_total q cg2.mss
                refine ⟨m, by simp only [hq, bind_ok, hm], ?_, fun _ => ?_⟩
                · rw [hmv, hqv]; change max (c.congestion.cwnd.val / 2) cg2.mss.val ≤ _; omega
                · rw [hmv, hqv]; rfl
              | Cubic =>
                by_cases hgt : c.congestion.cwnd > cg2.mss
                · have hgv : cg2.mss.val < c.congestion.cwnd.val := hgt
                  have h1v : (1#u64).val = 1 := rfl
                  obtain ⟨s, hs, hsv⟩ := ok_of_spec (UScalar.sub_spec (x := c.congestion.cwnd) (y := 1#u64) (by rw [h1v]; omega))
                  exact ⟨s, by simp [hgt, hs], (by rw [hsv.1]; omega), fun h => by cases h⟩
                · exact ⟨c.congestion.cwnd, by simp [hgt], (by change ¬ cg2.mss.val < c.congestion.cwnd.val at hgt; omega), fun h => by cases h⟩
            obtain ⟨cw_cap, hcap, hcaplt, hcapR⟩ := hcap
            obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total sst cw_cap
            have hcapc : PrevLossCap c = true := by
              have hc := hcond
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
              obtain ⟨⟨⟨_, hA⟩, hB⟩, hC⟩ := hc
              simp only [self2, base2, hplE2, hplS2] at hA hB hC
              simp only [PrevLossCap, hA, hB, hC, Bool.and_self]
            refine ⟨{ cg2 with cwnd := i2, ssthresh := sst },
              by simp only [hcond, ↓reduceIte, hi, bind_ok, hi1, hsc, hsst, hcap, hi2, self2, base2], hwf2,
              rfl, rfl, rfl, rfl, by show sst.val ≤ cg2.ssthresh.val; rw [hsstv]; omega,
              Or.inr (by show i2.val ≤ sst.val; rw [hi2v]; omega),
              fun h => absurd (hcapc.symm.trans h) (by decide), ?_⟩
            intro _ _
            dsimp only [PreviousLossCapOutcome]
            refine ⟨?_, ?_, ?_⟩
            · rw [hi2v]
              exact (Nat.min_le_right sst.val cw_cap.val).trans hcaplt
            · rw [hsstv, hscv, hiv, hi1v]
              exact Nat.min_le_right _ _
            · rw [hi2v]
              cases halg : c.cc.algorithm with
              | Reno => simp only [isCubic, Bool.false_eq_true, ↓reduceIte]; rw [hcapR halg]; exact Nat.min_le_right _ _
              | Cubic => simp only [isCubic, ↓reduceIte]; exact Nat.min_le_left _ _
          · exact ⟨cg2, by simp only [hcond, Bool.false_eq_true, ↓reduceIte, self2, base2], hwf2,
              rfl, rfl, rfl, rfl, le_refl _, Or.inl rfl, fun _ => rfl, by
                intro hwfast hcap
                apply False.elim
                apply hcond
                simpa [self2, base2, hplE2, hplS2, hwfast, PrevLossCap] using hcap⟩
        obtain ⟨cg3, hc3_ok, hwf3, hrcy3, hrcv3, hm3, hrep3, hss3, hcw3, hcap3, hcapBounds⟩ := hc3
        set ecn1 : conn.EcnState := match c.agreed.ecn with
          | .Off => c.ecn | .On => { c.ecn with cwr_owed := true, reduced_until := c.send.max }
        have hecn1 : (do
            let (e, b1) ← match c.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
            let (s, es) ← if b1 then ok (c.send, { c.ecn with cwr_owed := true, reduced_until := c.send.max })
              else ok (c.send, c.ecn)
            ok (e, s, es)) = ok (c.agreed.ecn, c.send, ecn1) := by
          dsimp only [ecn1]; cases c.agreed.ecn <;> simp [bind_ok]
        let c_pre : conn.Conn B E := { c with
          resend := conn.Resend.First, congestion := cg3,
          karn := { c.karn with active := false }, ecn := ecn1,
          send_cold := { sc2 with rxt := c.send.una },
          cc := { c.cc with cubic := cb1 } }
        obtain ⟨cm1, hcm1, hdef1, hsound1⟩ := refresh_cold_mask_spec iR iM eR eM c_pre
        refine ⟨cm1, conn.Resend.First, cg3, false, ecn1, { sc2 with rxt := c.send.una }, ?_,
          hwf3, hdef1, hsound1,
          by dsimp only [ecn1]; cases c.agreed.ecn <;> rfl,
          by dsimp only [ecn1]; cases c.agreed.ecn <;> rfl,
          by dsimp only [ecn1]; cases c.agreed.ecn <;> rfl,
          (fun off => by simp only [ecn1, off]),
          hu2, hua2, hpm2, htba2, htb2, hto2,
          fun _ => ⟨rfl, rfl, rfl, hlfB, hrcy3, hrcv3, hm3, hrep3, hss3, hcw3, hcap3, hcapBounds⟩, fun h => absurd rfl h⟩
        rw [hs2_ok, bind_ok, hc3_ok, bind_ok]
        cases hec : c.agreed.ecn with
        | Off =>
          have heta : ({ self2 with
              resend := conn.Resend.First,
              agreed := { self2.agreed with ecn := conn.Ecn.Off },
              send := self2.send, congestion := cg3, karn := { self2.karn with active := false },
              ecn := self2.ecn, send_cold := { self2.send_cold with rxt := c.send.una } } : conn.Conn B E) = c_pre := by
            simp only [c_pre, self2, base2, ecn1, hec]; rw [← hec]
          simp only [self2, base2, hec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          change conn.Conn.refresh_cold_mask iR iM eR eM _ = _
          rw [show _ = c_pre from heta, hcm1]
        | On =>
          have heta : ({ self2 with
              resend := conn.Resend.First,
              agreed := { self2.agreed with ecn := conn.Ecn.On },
              send := self2.send, congestion := cg3, karn := { self2.karn with active := false },
              ecn := { self2.ecn with cwr_owed := true, reduced_until := self2.send.max },
              send_cold := { self2.send_cold with rxt := c.send.una } } : conn.Conn B E) = c_pre := by
            simp only [c_pre, self2, base2, ecn1, hec]; rw [← hec]
          simp only [self2, base2, hec, bind_ok, uncurry_apply_pair, ↓reduceIte]
          change conn.Conn.refresh_cold_mask iR iM eR eM _ = _
          rw [show _ = c_pre from heta, hcm1]
    obtain ⟨cm1, rs1, cg3, ka1, ecn1, sc1, hs1_ok, hwf3, hdef1, hsound1,
      he1, he2, he3, heOff, hu1, hua1, hpm1, htba1, htb1, hto1, hs1F, hs1N⟩ := hs1
    let self1 : conn.Conn B E := { c with
      cold_mask := cm1, resend := rs1, congestion := cg3,
      karn := { c.karn with active := ka1 }, ecn := ecn1, send_cold := sc1,
      cc := { c.cc with cubic := cb1 } }
    have hfin : ∃ (rs2 : conn.Resend) (cw2 : U64) (sc2 : conn.SendCold),
        (do
          let (r1, b1) ← match self1.congestion.recovery with
            | .None => ok (congestion.Recovery.None, false)
            | .Fast => ok (congestion.Recovery.Fast, true)
            | .Timeout => ok (congestion.Recovery.Timeout, false)
          let (r2, b2) ← match self1.congestion.repair with
            | .Partial => ok (congestion.Repair.Partial, false)
            | .Sack => ok (congestion.Repair.Sack, true)
          if b1 && b2 then do
            let self2 ← arrive.Conn.sack_recovery iR iM eR eM
              { self1 with congestion := { self1.congestion with recovery := r1, repair := r2 } }
            if was_fast && (self2.congestion.cwnd < c.congestion.cwnd) then
              ok { self2 with congestion := { self2.congestion with cwnd := c.congestion.cwnd } }
            else ok self2
          else ok { self1 with congestion := { self1.congestion with recovery := r1, repair := r2 } }) =
        ok { self1 with resend := rs2, congestion := { cg3 with cwnd := cw2 }, send_cold := sc2 } ∧
        sc2.urgent = sc1.urgent ∧ sc2.urgent_active = sc1.urgent_active ∧
        sc2.prev_loss_end = sc1.prev_loss_end ∧
        sc2.path_mss = sc1.path_mss ∧
        sc2.ts_bytes_at = sc1.ts_bytes_at ∧ sc2.ts_bytes = sc1.ts_bytes ∧
        sc2.ts_offset = sc1.ts_offset ∧
        sc2.rxt = sc1.rxt ∧ sc2.loss_flight = sc1.loss_flight ∧
        (was_fast = false → cw2.val ≤ cg3.cwnd.val) ∧
        (cg3.repair = congestion.Repair.Partial → cw2 = cg3.cwnd) ∧
        (rs1 = conn.Resend.First → rs2 = conn.Resend.First) := by
      cases hrc : cg3.recovery with
      | None | Timeout =>
        cases hrp : cg3.repair with
        | Partial | Sack =>
          refine ⟨rs1, cg3.cwnd, sc1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            fun _ => le_refl _, fun _ => rfl, id⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | Fast =>
        cases hrp : cg3.repair with
        | Partial =>
          refine ⟨rs1, cg3.cwnd, sc1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            fun _ => le_refl _, fun _ => rfl, id⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        | Sack =>
          have heta : ({ self1 with congestion := { self1.congestion with recovery := .Fast, repair := .Sack } } : conn.Conn B E) =
              self1 := by simp only [self1, ← hrc, ← hrp]
          obtain ⟨rs2, cw', rm', hsr, hcwle, hrsF⟩ :=
            sack_recovery_total_spec iR iM eR eM lwE self1 hsacked (by dsimp only [self1]; omega) hmax_lim hwf3
          set cw2 := if was_fast && (cw' < c.congestion.cwnd) then c.congestion.cwnd else cw'
          refine ⟨rs2, cw2, { sc1 with room := rm', sack_resent := 0#u64 }, ?_,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            fun hwf0 => by simp only [cw2, hwf0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hcwle,
            (fun h => by cases h), hrsF⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.and_self, ↓reduceIte]
          rw [show _ = self1 from heta, hsr, bind_ok]
          by_cases hcw : was_fast && (cw' < c.congestion.cwnd) <;>
            simp only [cw2, hcw, Bool.false_eq_true, ↓reduceIte] <;>
            (congr 1; simp only [self1, hrc, hrp])
    obtain ⟨rs2, cw2, sc2, hfin_ok, hu2, hua2, hple2, hpm2, htba2, htb2, hto2,
      hrxt2, hlf2, hcwF, hrepF, hrsF⟩ := hfin
    have hNG : ¬ DuplicateFirstGuard c window → ka1 = c.karn.active := by
      intro hng
      by_cases hres : res1 = conn.Resend.First
      · exact absurd (show DuplicateFirstGuard c window from ⟨hsk.1, hsk.2, hiff1.mp hres⟩) hng
      · exact (hs1N hres).1
    have hG : DuplicateFirstGuard c window →
        rs2 = conn.Resend.First ∧ ka1 = false ∧
        sc2.rxt = c.send.una ∧ sc2.loss_flight.val = c.send.max.val - c.send.una.val ∧
        cg3.recovery = congestion.Recovery.Fast ∧ cg3.recover.val = c.send.max.val - 1 ∧
        cg3.mss = c.congestion.mss ∧
        cg3.ssthresh.val ≤ lossThresholdFor (isCubic c.cc.algorithm)
          (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
        (cw2.val ≤ c.congestion.cwnd.val ∨ cw2.val ≤ cg3.ssthresh.val + 3 * c.congestion.mss.val) ∧
        (ece_block = false → PrevLossCap c = false →
          cg3.ssthresh.val = lossThresholdFor (isCubic c.cc.algorithm)
            (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
          (c.congestion.repair = congestion.Repair.Partial →
            cw2.val = dupCwnd c.cc.algorithm cg3.ssthresh.val c.congestion.mss.val)) := by
      intro hg
      have hres : res1 = conn.Resend.First := hiff1.mpr hg.2.2
      obtain ⟨hr1, hk1, hrxt1, hlf1, hrcy3', hrcv3', hm3', hrep3', hss3', hcw3', hcap3', _⟩ := hs1F hres
      obtain ⟨hrc1, hrv1, hmm1, hrp1, hss1, hcw1⟩ := hfirst1 hres
      rw [hflv] at hss1
      have hwfa : was_fast = false := by
        have hnf := hg.2.2.1
        dsimp only [was_fast]
        cases hrc : c.congestion.recovery with
        | Fast => exact absurd hrc hnf
        | None | Timeout => rfl
      have hcwle := hcwF hwfa
      refine ⟨hrsF hr1, hk1, hrxt2.trans hrxt1, by rw [hlf2, hlf1, hflv],
        by rw [hrcy3', hrcy2, hrc1], by rw [hrcv3', hrec2, hrv1], hm3'.trans (hm2.trans hmm1),
        by rw [← hss1]; omega, ?_, ?_⟩
      · rcases hcw3' with heq | hle
        · have hcweq : cg3.cwnd.val = cg2.cwnd.val := by rw [heq]
          have hsseq : cg3.ssthresh.val = cg2.ssthresh.val := by rw [heq]
          cases hec : ece_block with
          | true => exact Or.inl (by have := hece2 hec; omega)
          | false =>
            have h21 := hnece2 hec
            have hcw21 : cg2.cwnd.val = cg1.cwnd.val := by rw [h21]
            have hss21 : cg2.ssthresh.val = cg1.ssthresh.val := by rw [h21]
            have := dupCwnd_le c.cc.algorithm cg1.ssthresh.val c.congestion.mss.val
            right; rw [hcw1] at hcw21; omega
        · right; omega
      · intro hec hcap
        have h32 := hcap3' hcap
        have h21 := hnece2 hec
        refine ⟨by rw [h32, h21, hss1], fun hrp => ?_⟩
        have hrep3p : cg3.repair = congestion.Repair.Partial := by rw [hrep3', hrep2, hrp1, hrp]
        rw [hrepF hrep3p, h32, h21]
        exact hcw1
    have hsound2 : ColdMaskSound { c with
        cold_mask := cm1, resend := rs2,
        congestion := { cg3 with cwnd := cw2 }, karn := { c.karn with active := ka1 },
        ecn := ecn1, send_cold := sc2, cc := { c.cc with cubic := cb1 } } :=
      coldMaskSound_of_fields hsound1 rfl rfl rfl rfl hua2 hple2
        id id rfl rfl rfl rfl rfl rfl id rfl rfl
    refine ⟨cm1, rs2, { cg3 with cwnd := cw2 }, ka1, ecn1, sc2, cb1, ?run,
      hwf3, hdef1, hsound2, he1, he2, he3,
      hu2.trans hu1, hua2.trans hua1, hpm2.trans hpm1, htba2.trans htba1, htb2.trans htb1, hto2.trans hto1,
      hG, hNG, ?caps, heOff⟩
    case caps =>
      intro hg hcap
      have hres : res1 = conn.Resend.First := hiff1.mpr hg.2.2
      have hwfa : was_fast = false := by
        have hnf := hg.2.2.1
        dsimp only [was_fast]
        cases hrc : c.congestion.recovery with
        | Fast => exact absurd hrc hnf
        | None | Timeout => rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, caps⟩ := hs1F hres
      obtain ⟨hcw, hss, hbound⟩ := caps hwfa hcap
      have hcwle := hcwF hwfa
      dsimp only [PreviousLossCapOutcome] at hcw hss hbound ⊢
      exact ⟨hcwle.trans hcw, hss, hcwle.trans hbound⟩
    case run =>
      rw [hflight, bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.congestion.recovery, was_fast))).trans ?_
      · dsimp only [was_fast]; cases c.congestion.recovery <;> rfl
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (cg1, cb1, c.cc.algorithm, res1))).trans ?_
      · exact hdup_ok
      simp only [bind_ok, uncurry_apply_pair, hcg2_ok]
      cases res1 <;> (
        simp only [bind_ok] at hs1_ok ⊢
        refine (congrArg (fun x => Std.bind x _) hs1_ok).trans ?_
        rw [bind_ok]
        exact hfin_ok)

theorem duplicate_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (window : U16) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (huna_lo : seq.CYCLE.val ≤ c.send.una.val)
    (huna_lt_max : c.send.una.val < c.send.max.val) (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool)
      (ecn' : conn.EcnState) (sc : conn.SendCold) (cb : congestion.Cubic),
      arrive.Conn.duplicate iR iM eR eM c window ece_block =
        ok { c with
          cold_mask := cm, resend := rs, congestion := cg,
          karn := { c.karn with active := ka },
          ecn := ecn', send_cold := sc,
          cc := { c.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          cold_mask := cm, resend := rs, congestion := cg,
          karn := { c.karn with active := ka },
          ecn := ecn', send_cold := sc,
          cc := { c.cc with cubic := cb } } ∧
      ecn'.enabled = c.ecn.enabled ∧ ecn'.ece_owed = c.ecn.ece_owed ∧
      ecn'.timer_hold = c.ecn.timer_hold ∧
      sc.urgent = c.send_cold.urgent ∧ sc.urgent_active = c.send_cold.urgent_active ∧
      sc.path_mss = c.send_cold.path_mss ∧
      sc.ts_bytes_at = c.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.send_cold.ts_bytes ∧
      sc.ts_offset = c.send_cold.ts_offset ∧
      (DuplicateFirstGuard c window →
        rs = conn.Resend.First ∧ ka = false ∧
        sc.rxt = c.send.una ∧ sc.loss_flight.val = c.send.max.val - c.send.una.val ∧
        cg.recovery = congestion.Recovery.Fast ∧ cg.recover.val = c.send.max.val - 1 ∧
        cg.mss = c.congestion.mss ∧
        cg.ssthresh.val ≤ lossThresholdFor (isCubic c.cc.algorithm)
          (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
        (cg.cwnd.val ≤ c.congestion.cwnd.val ∨ cg.cwnd.val ≤ cg.ssthresh.val + 3 * c.congestion.mss.val) ∧
        (ece_block = false → PrevLossCap c = false →
          cg.ssthresh.val = lossThresholdFor (isCubic c.cc.algorithm)
            (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
          (c.congestion.repair = congestion.Repair.Partial →
            cg.cwnd.val = dupCwnd c.cc.algorithm cg.ssthresh.val c.congestion.mss.val))) ∧
      (¬ DuplicateFirstGuard c window → ka = c.karn.active) := by
  obtain ⟨cm, rs, cg, ka, ecn, sc, cb, run, wf, deferred, sound, enabled, ece, hold,
    urgent, urgentActive, path, tsAt, ts, offset, fresh, unchanged, _⟩ :=
    duplicate_total_cap_spec iR iM eR eM lwE c window ece_block hcms hsacked
      huna_lo huna_lt_max hmax_lim hwf
  exact ⟨cm, rs, cg, ka, ecn, sc, cb, run, wf, deferred, sound, enabled, ece, hold,
    urgent, urgentActive, path, tsAt, ts, offset, fresh, unchanged⟩

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.ring_consume_spec
#print axioms TcpLayerTopCloseArriveUnaSpec.runs_prune_below_total
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_armed
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_karn
#print axioms TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec
#print axioms TcpLayerTopCloseArriveUnaSpec.duplicate_total_spec

end TcpLayerTopCloseArriveUnaSpec

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_full_ack_ece_deadline
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_full_ack_timer
