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
    ∃ tm : conn.Timers, conn.Conn.set_retransmit iR iM eR eM c at_ = ok { c with incarnation.timers := tm } ∧
      tm.retransmit = at_ ∧ tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
      tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
      tm.wake.val = min at_.val
        (min c.incarnation.timers.ack.val (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val))) := by
  unfold conn.Conn.set_retransmit
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopCloseArriveAckSpec.timers_settle_spec { c.incarnation.timers with retransmit := at_ }
  refine ⟨{ c.incarnation.timers with retransmit := at_, wake := w }, by simp only [hw, bind_ok],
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
  have hok : assemble.Runs.prune_below eR eM r ack = ok { r with rows := back s2, len := left } := by
    unfold assemble.Runs.prune_below
    simp only [hmut, bind_ok, uncurry_apply_pair, hs2]
  obtain ⟨hinv', hcap'⟩ := TcpLayerSackInv.runs_prune_below_inv lwE r { r with rows := back s2, len := left }
    ack lo hi hinv hok
  rw [Nat.max_eq_right hle] at hinv'
  exact ⟨{ r with rows := back s2, len := left }, hok, hinv', hcap'⟩

private theorem lost_edge_loop_total (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (hhi : hi ≤ seq.LIMIT.val) (mss dropped : U64) (hmss : mss.val ≤ 65535) :
    ∀ fuel (above_bytes above_runs : U64) (i : Usize),
      i.val ≤ fuel → i.val ≤ len.val →
      (∀ j (hj : j < len.val), j = i.val →
        above_bytes.val + (rows.val[j]'(Nat.lt_of_lt_of_le hj hok.le_len)).start.val ≤ hi) →
      (i.val = len.val → above_bytes.val = 0) → above_runs.val ≤ 2 →
      ∃ edge : U64, assemble.lost_edge_loop rows mss dropped above_bytes above_runs i = ok edge ∧
        edge.val ≤ hi := by
  have h0u : (0#usize).val = 0 := rfl
  have h1u : (1#usize).val = 1 := rfl
  have h1_64 : (1#u64).val = 1 := rfl
  have h2_64 : (2#u64).val = 2 := rfl
  have h3_64 : (3#u64).val = 3 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro above_bytes above_runs i hfuel _ _ _ _
    have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by omega)
    rw [assemble.lost_edge_loop]; subst hi0
    exact ⟨0#u64, by simp, Nat.zero_le _⟩
  | succ k ih =>
    intro above_bytes above_runs i hfuel hile hab hab0 har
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
      -- the octets counted so far lie above this run (the runs are apart)
      have habEnd : above_bytes.val + run.«end».val ≤ hi := by
        by_cases hil : i.val < len.val
        · have hap := hok.apart i1.val (by omega)
          rw [← hrun_eq] at hap
          have hnext := hab (i1.val + 1) (by omega) (by omega)
          omega
        · have := hab0 (by omega)
          omega
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := run.«end») (y := run.start) (by omega))
      obtain ⟨ab1, hab1, hab1v⟩ := ok_of_spec
        (UScalar.add_spec (x := above_bytes) (y := i2) (by rw [u64_max_eq]; omega))
      have runCount : ∃ ar1, (if dropped ≤ run.start then above_runs + 1#u64 else ok above_runs) = ok ar1 := by
        by_cases kept : dropped ≤ run.start
        · obtain ⟨ar1, added, _⟩ := ok_of_spec
            (UScalar.add_spec (x := above_runs) (y := 1#u64) (by rw [u64_max_eq]; omega))
          exact ⟨ar1, by simpa only [kept, ↓reduceIte] using added⟩
        · exact ⟨above_runs, by simp only [kept, ↓reduceIte]⟩
      obtain ⟨ar1, har1⟩ := runCount
      simp only [hpos, ↓reduceIte, hi1, bind_ok, hrun, hi2, hab1, har1]
      by_cases h3 : ar1 >= 3#u64
      · exact ⟨run.start, by simp [h3], by omega⟩
      · have har1_le : ar1.val ≤ 2 := by
          have : ¬ (3 ≤ ar1.val) := h3; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec
          (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [u64_max_eq, h2_64]; omega))
        simp only [h3, ↓reduceIte, hi3, bind_ok]
        by_cases hgt : (mss > 0#u64) && (ab1 > i3)
        · exact ⟨run.start, by simp only [hgt, ↓reduceIte], by omega⟩
        · obtain ⟨edge, hedge, hed_le⟩ := ih ab1 ar1 i1 (by omega) (by omega)
            (fun j hj hji => by
              subst hji
              rw [← hrun_eq]
              omega)
            (fun _ => by omega) har1_le
          exact ⟨edge, by simp only [hgt, Bool.false_eq_true, ↓reduceIte, hedge], hed_le⟩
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
    (TcpLayerSackInv.runsInv_to_sliceRunsOk hinv) hhi mss r.dropped hmss r.len.val 0#u64 0#u64 r.len
    (Nat.le_refl _) (Nat.le_refl _) (fun _ _ hji => by omega) (fun _ => rfl) (by decide)

/-- Entering SACK recovery leaves the row alone when the native loss test stops. -/
theorem enter_sack_recovery_no_change {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (ece ended : Bool) (edge : U64)
    (edgeRun : assemble.Runs.lost_edge eR eM row.sacked row.incarnation.congestion.mss = ok edge)
    (stops : row.incarnation.congestion.recovery ≠ .None ∨
      row.incarnation.send.una.val - 1 < row.incarnation.congestion.recover.val ∨
      row.incarnation.send.max.val ≤ row.incarnation.send.una.val ∨
      edge.val ≤ row.incarnation.send.una.val) :
    arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok row := by
  unfold arrive.Conn.enter_sack_recovery
  cases recovery : row.incarnation.congestion.recovery with
  | Fast | Timeout =>
    simp only [recovery, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | None =>
    simp only [recovery, bind_ok, uncurry_apply_pair, ↓reduceIte]
    obtain ⟨previous, previousRun, previousValue⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.una 1#u64
    rw [previousRun, bind_ok]
    by_cases reached : previous < row.incarnation.congestion.recover
    · simp only [reached, ↓reduceIte]
    · simp only [reached, ↓reduceIte]
      by_cases empty : row.incarnation.send.max ≤ row.incarnation.send.una
      · simp only [empty, ↓reduceIte]
      · simp only [empty, ↓reduceIte, edgeRun, bind_ok]
        have beforeEdge : edge ≤ row.incarnation.send.una := by
          rcases stops with other | before | noneLeft | atEdge
          · exact (other recovery).elim
          · exact (reached (by change previous.val < _; simpa [previousValue] using before)).elim
          · exact (empty noneLeft).elim
          · exact atEdge
        simp only [beforeEdge, ↓reduceIte]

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

private theorem begin_data_total (t : fictionet_core.rtt.Tcp)
    (hbound : (RttProofs.tcp t).Bounded) :
    ∃ t' : fictionet_core.rtt.Tcp, fictionet_core.rtt.Tcp.begin_data t = ok t' ∧
      (RttProofs.tcp t').Bounded := by
  obtain ⟨t', ht', heq⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec t)
  refine ⟨t', ht', ?_⟩
  rw [heq]
  exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp t) hbound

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
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' rm' : U64),
      arrive.Conn.sack_recovery iR iM eR eM c = ok
        { c with
          incarnation.resend := rs,
          incarnation.congestion := { c.incarnation.congestion with cwnd := cw' },
          incarnation.send_cold := { c.incarnation.send_cold with room := rm', sack_resent := 0#u64 } } ∧
      cw'.val ≤ c.incarnation.congestion.cwnd.val ∧
      (c.incarnation.resend = conn.Resend.First → rs = conn.Resend.First) := by
  unfold arrive.Conn.sack_recovery
  obtain ⟨edge, hedge, _⟩ := runs_lost_edge_total eR eM lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val
    hsacked hmax_lim c.incarnation.congestion.mss hwf.1
  obtain ⟨pipe, hpipe, hpipe_le⟩ := runs_pipe_total eR eM lwE c.sacked c.incarnation.send.una c.incarnation.send.max edge
    c.incarnation.send_cold.rxt hsacked huna_max hmax_lim
  obtain ⟨fl, hfl, _⟩ := seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
  have hflight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl := by
    unfold congestion.flight; exact hfl
  obtain ⟨cw', hcw', hcwle⟩ := sack_window_total_spec c.incarnation.congestion fl pipe
  simp only [hedge, bind_ok, hpipe, hflight, hcw']
  cases hrs : c.incarnation.resend with
  | First =>
    exact ⟨conn.Resend.First, cw', c.incarnation.send_cold.room, by simp only [bind_ok, uncurry_apply_pair, ↓reduceIte],
      hcwle, fun _ => rfl⟩
  | No | Lost =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    by_cases hbud : c.incarnation.send_cold.ep_seg_sent >= c.incarnation.send_cold.ep_seg_budget
    · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room, by simp [hbud], hcwle, fun h => by cases h⟩
    · have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      have hm := hwf.1
      obtain ⟨pm, hpm, hpmv⟩ := ok_of_spec
        (UScalar.add_spec (x := pipe) (y := c.incarnation.congestion.mss) (by rw [u64_max_eq]; omega))
      simp only [hbud, ↓reduceIte, hpm, bind_ok]
      by_cases hlt : c.incarnation.congestion.ssthresh < pm
      · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room, by simp [hlt], hcwle, fun h => by cases h⟩
      · obtain ⟨i1, hi1, _⟩ := seq_max64_total c.incarnation.send.una c.incarnation.send_cold.rxt
        obtain ⟨a, b, hfh⟩ := runs_first_hole_total eR eM lwE c.sacked i1 edge hsacked.len_le
        simp only [hlt, ↓reduceIte, hi1, bind_ok, hfh, uncurry_apply_pair]
        by_cases hge : a >= b
        · exact ⟨conn.Resend.No, cw', c.incarnation.send_cold.room, by simp [hge], hcwle, fun h => by cases h⟩
        · have hge_pm : pm.val ≤ c.incarnation.congestion.ssthresh.val := by
            have : ¬ (c.incarnation.congestion.ssthresh.val < pm.val) := hlt; omega
          obtain ⟨i4, hi4, _⟩ := ok_of_spec (UScalar.sub_spec (x := c.incarnation.congestion.ssthresh) (y := pipe) (by omega))
          exact ⟨conn.Resend.Lost, cw', i4, by simp only [hge, ↓reduceIte, hi4, bind_ok], hcwle,
            fun h => by cases h⟩

private theorem recovery_acked_total_keep (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' : U64) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_acked iR iM eR eM c = ok
        { c with
          incarnation.resend := rs,
          incarnation.congestion := { c.incarnation.congestion with cwnd := cw' },
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.send_cold := sc } ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      ka = c.incarnation.karn.active := by
  unfold arrive.Conn.recovery_acked
  cases hrec : c.incarnation.congestion.recovery with
  | None | Timeout =>
    refine ⟨conn.Resend.No, c.incarnation.congestion.cwnd, c.incarnation.karn.active, c.incarnation.send_cold, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← hrec]
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases hrep : c.incarnation.congestion.repair with
    | Sack =>
      have hc_eq : ({ c with incarnation.congestion := { c.incarnation.congestion with recovery := .Fast, repair := .Sack } } : conn.Conn B E) = c := by
        rw [← hrec, ← hrep]
      obtain ⟨rs, cw', rm', hsr, _, _⟩ := sack_recovery_total_spec iR iM eR eM lwE c hsacked huna_max hmax_lim hwf
      refine ⟨rs, cw', c.incarnation.karn.active, { c.incarnation.send_cold with room := rm', sack_resent := 0#u64 }, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      rw [hc_eq, hsr]
      congr 1; simp only [hrec, hrep]
    | Partial =>
      have hc_eq : ({ c.incarnation.congestion with recovery := .Fast, repair := .Partial } : congestion.Congestion) =
          { c.incarnation.congestion with cwnd := c.incarnation.congestion.cwnd } := by rw [← hrec, ← hrep]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hc_eq]
      by_cases reached : c.incarnation.send.una >= c.incarnation.send_cold.rxt
      · exact ⟨conn.Resend.First, c.incarnation.congestion.cwnd, c.incarnation.karn.active,
          { c.incarnation.send_cold with ep_partial := .Seen },
          by simp only [reached, ↓reduceIte]; congr 1; simp only [hrec, hrep],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨conn.Resend.No, c.incarnation.congestion.cwnd, c.incarnation.karn.active,
          { c.incarnation.send_cold with ep_partial := .Seen },
          by simp only [reached, ↓reduceIte]; congr 1; simp only [hrec, hrep],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recovery_acked_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (rs : conn.Resend) (cw' : U64) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_acked iR iM eR eM c = ok
        { c with
          incarnation.resend := rs,
          incarnation.congestion := { c.incarnation.congestion with cwnd := cw' },
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.send_cold := sc } ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (ka = true → c.incarnation.karn.active = true) := by
  obtain ⟨rs, cw', ka, sc, run, h1, h2, h3, h4, h5, h6, h7, kept⟩ :=
    recovery_acked_total_keep iR iM eR eM lwE c hsacked huna_max hmax_lim hwf
  exact ⟨rs, cw', ka, sc, run, h1, h2, h3, h4, h5, h6, h7, fun h => kept.symm.trans h⟩

private theorem finish_fast_recovery_total (c : conn.Conn B E) (ack : U64) :
    ∃ windowEnd : U64,
      arrive.Conn.finish_fast_recovery iR iM eR eM c ack =
        ok { c with
          incarnation.congestion.round_end := c.incarnation.send.max,
          incarnation.send_cold.prev_loss_start := ack,
          incarnation.send_cold.prev_loss_end := windowEnd,
          incarnation.send_cold.sack_resent := 0#u64,
          incarnation.send_cold.ep_seg_budget := 0#u64,
          incarnation.send_cold.ep_seg_sent := 0#u64 } := by
  unfold arrive.Conn.finish_fast_recovery
  split
  · obtain ⟨flight, runFlight, _⟩ := seq_max64_total c.incarnation.send_cold.loss_flight 1#u64
    obtain ⟨windowEnd, runEnd, _⟩ :=
      seq_max64_total (core.num.U64.saturating_add ack flight) c.incarnation.send.max
    exact ⟨windowEnd, by simp only [runFlight, bind_ok, lift, runEnd]⟩
  · exact ⟨0#u64, rfl⟩

theorem recovery_ack_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (acked ack : U64)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool) (sc : conn.SendCold),
      arrive.Conn.recovery_ack iR iM eR eM c acked ack = ok
        { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka }, incarnation.send_cold := sc } ∧
      CongestionWf cg c.incarnation.cc.cubic ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset := by
  unfold arrive.Conn.recovery_ack
  obtain ⟨ep_s, hep⟩ := ep_round_ack_total iR iM eR eM c ack
  obtain ⟨cg1, hcg1, hm1, hrec1, _⟩ := TcpLayerTopCloseArriveCcSpec.recovery_ack_total_spec c.incarnation.congestion acked ack
  let c1 : conn.Conn B E := { c with incarnation.congestion := cg1, incarnation.send_cold := { c.incarnation.send_cold with ep_seg_sent := ep_s } }
  have hwf1 : CongestionWf c1.incarnation.congestion c1.incarnation.cc.cubic := ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩
  obtain ⟨rs, cw', ka, sc1, hra, hu, hua, hrxt, hpm, htba, htb, hto, _⟩ :=
    recovery_acked_total_spec iR iM eR eM lwE c1 hsacked huna_max hmax_lim hwf1
  let self1 : conn.Conn B E := { c1 with
    incarnation.resend := rs, incarnation.congestion := { cg1 with cwnd := cw' },
    incarnation.karn := { c.incarnation.karn with active := ka }, incarnation.send_cold := sc1 }
  rw [hep, bind_ok, hcg1, bind_ok, hra, bind_ok]
  by_cases hgt : ack > c.incarnation.congestion.recover
  · obtain ⟨windowEnd, finished⟩ := finish_fast_recovery_total iR iM eR eM self1 ack
    let c2 : conn.Conn B E := { self1 with
      incarnation.congestion.round_end := c.incarnation.send.max,
      incarnation.send_cold.prev_loss_start := ack,
      incarnation.send_cold.prev_loss_end := windowEnd,
      incarnation.send_cold.sack_resent := 0#u64,
      incarnation.send_cold.ep_seg_budget := 0#u64,
      incarnation.send_cold.ep_seg_sent := 0#u64 }
    obtain ⟨cm, hcm, hdef, _⟩ := refresh_cold_mask_spec iR iM eR eM c2
    refine ⟨cm, rs, { cg1 with cwnd := cw', round_end := c.incarnation.send.max }, ka,
      c2.incarnation.send_cold, ?_,
      ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩,
      hdef, hu, hua, hrxt, hpm, htba, htb, hto⟩
    simp only [hgt, ↓reduceIte]
    change Std.bind (arrive.Conn.finish_fast_recovery iR iM eR eM self1 ack) _ = _
    rw [finished, bind_ok]
    exact hcm
  · refine ⟨c.incarnation.cold_mask, rs, { cg1 with cwnd := cw' }, ka, sc1, ?_,
      ⟨by rw [hm1]; exact hwf.1, by rw [hrec1]; exact hwf.2.1, by rw [hrec1]; exact hwf.2.2⟩,
      rfl, hu, hua, hrxt, hpm, htba, htb, hto⟩
    simp only [hgt, ↓reduceIte, self1, c1]

/-! ## 3. `advance_una_cubic`, `advance_una_cold`, `advance_una_inner` -/

theorem advance_una_cubic_total_spec (c : conn.Conn B E) (ack acked next : U64)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cg : congestion.Congestion) (cb : congestion.Cubic),
      arrive.Conn.advance_una_cubic iR iM eR eM c ack acked next =
        ok { c with incarnation.congestion := cg, incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧ cg.repair = c.congestion.repair ∧ cg.recover = c.congestion.recover ∧
      cg.mss = c.congestion.mss := by
  unfold arrive.Conn.advance_una_cubic
  obtain ⟨o, ho⟩ := smoothed_rtt_total c.incarnation.rtt
  rw [ho, bind_ok]
  have hfinish : ∀ rtt_ms : U64,
      ∃ (cg : congestion.Congestion) (cb : congestion.Cubic),
        (do
          let flight ← congestion.flight ack next
          let i ← conn.Conn.unsent iR iM eR eM c
          let (c1, cb) ← congestion.cubic_new_ack c.incarnation.congestion c.incarnation.cc.cubic acked ack rtt_ms c.now
            ((i = 0#u64) && (flight < c.incarnation.congestion.cwnd))
          ok { c with incarnation.congestion := c1, incarnation.cc := { c.incarnation.cc with cubic := cb } }) =
        ok { c with incarnation.congestion := cg, incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
        CongestionWf cg cb ∧ cg.repair = c.congestion.repair ∧ cg.recover = c.congestion.recover ∧
        cg.mss = c.congestion.mss := by
    intro rtt_ms
    obtain ⟨fl, hfl, _⟩ := seq_sub0_spec next ack
    have hflight : congestion.flight ack next = ok fl := by unfold congestion.flight; exact hfl
    obtain ⟨uns, huns, _⟩ := conn_unsent_spec iR iM eR eM c
    obtain ⟨cg, cb, hcub, hm, hrec, repair, _⟩ :=
      cubic_new_ack_total_spec c.incarnation.congestion c.incarnation.cc.cubic acked ack rtt_ms c.now
        ((uns = 0#u64) && (fl < c.incarnation.congestion.cwnd)) hwf.1
    exact ⟨cg, cb, by simp only [hflight, bind_ok, huns, hcub, uncurry_apply_pair],
      ⟨by rw [hm]; exact hwf.1, by rw [hrec]; exact hwf.2.1, by rw [hrec]; exact hwf.2.2⟩, repair, hrec, hm⟩
  cases o with
  | none =>
    obtain ⟨rtt_ms, hrtt⟩ := rto_ms_total iR iM eR eM c
    obtain ⟨cg, cb, hok, hwf', repair, recover, mss⟩ := hfinish rtt_ms
    exact ⟨cg, cb, by simp only [hrtt, bind_ok]; exact hok, hwf', repair, recover, mss⟩
  | some r =>
    obtain ⟨cg, cb, hok, hwf', repair, recover, mss⟩ := hfinish r
    exact ⟨cg, cb, by simp only [bind_ok]; exact hok, hwf', repair, recover, mss⟩

private theorem active_karn_after_sample {c : conn.Conn B E} {ack : U64} {active : Bool}
    (on : c.incarnation.agreed.stamps = .On → active = false)
    (off : c.incarnation.agreed.stamps = .Off →
      (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val → active = false) ∧
      (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) → active = c.incarnation.karn.active))
    (kept : active = true) :
    c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off := by
  cases stamps : c.incarnation.agreed.stamps with
  | On => simp [on stamps] at kept
  | Off =>
    have rules := off stamps
    by_cases covered : c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val
    · simp [rules.1 covered] at kept
    · have wasActive := (rules.2 covered).symm.trans kept
      exact ⟨wasActive, Nat.lt_of_not_ge (fun le => covered ⟨wasActive, le⟩), by simp [stamps]⟩

/-- The Karn marker after `sample_from_ack`, both ways: it stays active exactly when it
was active, this ACK does not cover it and Timestamps are off. -/
private theorem active_karn_after_sample_iff {c : conn.Conn B E} {ack : U64} {active : Bool}
    (on : c.incarnation.agreed.stamps = .On → active = false)
    (off : c.incarnation.agreed.stamps = .Off →
      (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val → active = false) ∧
      (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) → active = c.incarnation.karn.active)) :
    active = true ↔
      c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off := by
  refine ⟨active_karn_after_sample on off, ?_⟩
  rintro ⟨wasActive, beyond, stamps⟩
  have notCovered : ¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) :=
    fun covered => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le beyond covered.2)
  exact ((off stamps).2 notCovered).trans wasActive

private theorem advance_una_cold_total_keep (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (una ack acked : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (huna_eq : c.incarnation.send.una = ack)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked una.val c.incarnation.send.max.val)
    (huna_le_ack : una.val ≤ ack.val) (hack_le_max : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (rtt' : fictionet_core.rtt.Tcp)
      (ka : Bool) (reop : conn.ReopenState) (sc : conn.SendCold) (sk : assemble.Runs E)
      (cb : congestion.Cubic),
      arrive.Conn.advance_una_cold iR iM eR eM c una ack acked stamps ece_block =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (RttProofs.tcp rtt').Bounded ∧
      TcpLayerSackInv.RunsInv lwE sk ack.val c.incarnation.send.max.val ∧
      (lwE.view sk.rows).length = (lwE.view c.sacked.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      reop.from_tw = false ∧
      c.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      reop.saved.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧
      sc.urgent_active = (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false else c.incarnation.send_cold.urgent_active) ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      (ka = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off) ∧
      AckRttObservation iR iM eR eM c stamps ack rtt' hvalid ∧
      cg.repair = c.congestion.repair ∧ cg.recover = c.congestion.recover ∧
      cg.mss = c.congestion.mss ∧
      assemble.Runs.prune_below eR eM c.sacked ack = ok sk := by
  unfold arrive.Conn.advance_una_cold
  let limited := (c.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8
  let mask := if limited then c.incarnation.cold_mask &&& ~~~conn.COLD_LIMITED
    else c.incarnation.cold_mask
  let cold := if limited then
    { c.incarnation.send_cold with limited_sent := 0#u64, limited_credit := 0#u8 }
    else c.incarnation.send_cold
  let cleared := { c with incarnation.cold_mask := mask, incarnation.send_cold := cold }
  have clearedRun : conn.Conn.clear_limited_transmit iR iM eR eM c = ok cleared := by
    unfold conn.Conn.clear_limited_transmit
    simp only [lift, bind_ok]
    split <;> rename_i h <;>
      simp only [cleared, mask, cold, limited, h, Bool.false_eq_true, ↓reduceIte]
  have coldFrame :
      cold.urgent = c.incarnation.send_cold.urgent ∧
      cold.urgent_active = c.incarnation.send_cold.urgent_active ∧
      cold.rxt = c.incarnation.send_cold.rxt ∧
      cold.path_mss = c.incarnation.send_cold.path_mss ∧
      cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      cold.ep_seg_sent = c.incarnation.send_cold.ep_seg_sent := by
    unfold cold
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have clearedDeferred :
      (mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    unfold mask
    split
    · rw [UScalar.val_and, Nat.and_assoc]
      have separate : (~~~conn.COLD_LIMITED : U8).val &&& conn.COLD_DEFERRED.val =
          conn.COLD_DEFERRED.val := by unfold conn.COLD_LIMITED conn.COLD_DEFERRED; decide
      rw [separate]
    · rfl
  rw [clearedRun, bind_ok]
  set uact : Bool := if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false else c.incarnation.send_cold.urgent_active
  have huact : (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then ok false else ok c.incarnation.send_cold.urgent_active) =
      ok uact := by dsimp only [uact]; split <;> rfl
  obtain ⟨sk, hsk_ok, hsk_inv, hsk_cap⟩ :=
    runs_prune_below_total lwE c.sacked ack una.val c.incarnation.send.max.val hsacked huna_le_ack hack_le_max
  have hreop : ∃ (tws : Option conn.Incarnation) (ftw : Bool),
      (if c.reopen.from_tw then ok (none, false)
       else ok (c.reopen.saved, c.reopen.from_tw)) = ok (tws, ftw) ∧
      ftw = false ∧ tws.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) := by
    cases hftw : c.reopen.from_tw with
    | false => exact ⟨c.reopen.saved, false, by simp [hftw], rfl, rfl⟩
    | true => exact ⟨none, false, by simp [hftw], rfl, rfl⟩
  obtain ⟨tws, ftw, hreop_ok, hftw_f, htws_act⟩ := hreop
  let c0 : conn.Conn B E := { cleared with
    incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
    reopen := { c.reopen with saved := tws, from_tw := ftw },
    incarnation.send_cold := { cold with urgent_active := uact },
    sacked := sk }
  obtain ⟨rtt', ka1, hsamp, hbound', on, off, observed⟩ :=
    sample_from_ack_observation_spec iR iM eR eM c0 stamps ack hvalid hbound
  have sampleKeeps : ka1 = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off :=
    active_karn_after_sample_iff (c := c0) (ack := ack) (fun h => (on h).1)
      (fun h => ⟨fun covered => ((off h).1 covered).1, fun later => ((off h).2 later).1⟩)
  let self1 : conn.Conn B E := { c0 with incarnation.rtt := rtt', incarnation.karn := { c.incarnation.karn with active := ka1 } }
  have hs1_sk : TcpLayerSackInv.RunsInv lwE self1.sacked self1.incarnation.send.una.val self1.incarnation.send.max.val := by
    simpa [self1, c0, cleared, huna_eq] using hsk_inv
  have hs1_um : self1.incarnation.send.una.val ≤ self1.incarnation.send.max.val := by simpa [self1, c0, cleared, huna_eq] using hack_le_max
  have hs1_ml : self1.incarnation.send.max.val ≤ seq.LIMIT.val := hmax_lim
  set was_fast : Bool := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
  have hrec_m : (match self1.incarnation.congestion.recovery with
      | .None => ok (congestion.Recovery.None, false)
      | .Fast => ok (congestion.Recovery.Fast, true)
      | .Timeout => ok (congestion.Recovery.Timeout, false)) = ok (c.incarnation.congestion.recovery, was_fast) := by
    dsimp only [self1, c0, was_fast]; cases c.incarnation.congestion.recovery <;> rfl
  have hep : ∃ ep_s : U64,
      (if was_fast then arrive.Conn.ep_round_ack iR iM eR eM self1 ack else ok self1) =
        ok { self1 with incarnation.send_cold.ep_seg_sent := ep_s } := by
    cases was_fast with
    | false => exact ⟨self1.incarnation.send_cold.ep_seg_sent, rfl⟩
    | true => exact ep_round_ack_total iR iM eR eM self1 ack
  obtain ⟨ep_s, hep_m⟩ := hep
  have hmid : ∃ (rs2 : conn.Resend) (cg2 : congestion.Congestion) (ka2 : Bool)
      (sc2 : conn.SendCold) (cb2 : congestion.Cubic),
      (if ece_block then
        if was_fast then
          if ack > self1.incarnation.congestion.recover then do
            let capped ← seq.min64 self1.incarnation.congestion.cwnd self1.incarnation.congestion.ssthresh
            ok { self1 with
              incarnation.resend := conn.Resend.No,
              incarnation.congestion := { self1.incarnation.congestion with
                cwnd := capped, ssthresh := capped, duplicate_acks := 0#u64,
                recovery := congestion.Recovery.None, round_end := self1.incarnation.send.max },
              incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s },
              incarnation.cc := { self1.incarnation.cc with cubic := { self1.incarnation.cc.cubic with epoch_active := false } } }
          else do
            let advanced ← congestion.recovery_ack
              { self1.incarnation.congestion with duplicate_acks := 0#u64 } acked ack
            let window ← seq.min64 self1.incarnation.congestion.cwnd advanced.cwnd
            arrive.Conn.recovery_acked iR iM eR eM
              { self1 with
                incarnation.congestion := { self1.incarnation.congestion with cwnd := window, duplicate_acks := 0#u64 },
                incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
        else
          ok { self1 with
            incarnation.congestion := { self1.incarnation.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
            incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
       else do
        let self3 ← match self1.settings.algorithm with
          | congestion.Algorithm.Reno => do
              let cg ← congestion.new_ack { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
                acked una ack self1.incarnation.send.max
              ok { self1 with incarnation.congestion := cg, incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
          | congestion.Algorithm.Cubic =>
              arrive.Conn.advance_una_cubic iR iM eR eM
                { self1 with
                  incarnation.congestion := { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery },
                  incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
                ack acked self1.incarnation.send.max
        if was_fast then arrive.Conn.recovery_acked iR iM eR eM self3 else ok self3) =
      ok { self1 with
        incarnation.resend := rs2, incarnation.congestion := cg2, incarnation.karn := { self1.incarnation.karn with active := ka2 },
        incarnation.send_cold := sc2, incarnation.cc := { self1.incarnation.cc with cubic := cb2 } } ∧
      CongestionWf cg2 cb2 ∧
      sc2.urgent = cold.urgent ∧ sc2.urgent_active = uact ∧
      sc2.rxt = cold.rxt ∧ sc2.path_mss = cold.path_mss ∧
      sc2.ts_bytes_at = cold.ts_bytes_at ∧ sc2.ts_bytes = cold.ts_bytes ∧
      sc2.ts_offset = cold.ts_offset ∧
      ka2 = ka1 ∧ cg2.repair = c.congestion.repair ∧ cg2.recover = c.congestion.recover ∧
      cg2.mss = c.congestion.mss := by
    cases hece : ece_block with
    | true =>
      simp only [↓reduceIte]
      cases hwf_b : was_fast with
      | false =>
        exact ⟨self1.incarnation.resend, { self1.incarnation.congestion with duplicate_acks := 0#u64, recovery := .None },
          ka1, { self1.incarnation.send_cold with ep_seg_sent := ep_s }, c.incarnation.cc.cubic,
          by simp only [Bool.false_eq_true, ↓reduceIte]; rfl, hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte]
        by_cases hgt : ack > self1.incarnation.congestion.recover
        · obtain ⟨cap, hcap, _⟩ := seq_min64_total self1.incarnation.congestion.cwnd self1.incarnation.congestion.ssthresh
          refine ⟨conn.Resend.No, { self1.incarnation.congestion with
              cwnd := cap, ssthresh := cap, duplicate_acks := 0#u64,
              recovery := .None, round_end := self1.incarnation.send.max },
            ka1, { self1.incarnation.send_cold with ep_seg_sent := ep_s }, { c.incarnation.cc.cubic with epoch_active := false },
            ?_, hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [hgt, ↓reduceIte, hcap, bind_ok]; rfl
        · obtain ⟨advanced, advancedRun, _, _, _⟩ :=
            TcpLayerTopCloseArriveCcSpec.recovery_ack_total_spec
              { self1.incarnation.congestion with duplicate_acks := 0#u64 } acked ack
          obtain ⟨window, windowRun, _⟩ :=
            seq_min64_total self1.incarnation.congestion.cwnd advanced.cwnd
          let c_in : conn.Conn B E := { self1 with
            incarnation.congestion := { self1.incarnation.congestion with cwnd := window, duplicate_acks := 0#u64 },
            incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
          obtain ⟨rs2, cw2, ka2, sc2, hra, h1, h2, h3, h4, h5, h6, h7, hactive⟩ :=
            recovery_acked_total_keep iR iM eR eM lwE c_in hs1_sk hs1_um hs1_ml hwf
          refine ⟨rs2, { c_in.incarnation.congestion with cwnd := cw2 }, ka2, sc2, c.incarnation.cc.cubic, ?_,
            hwf, h1, h2, h3, h4, h5, h6, h7, hactive, rfl, rfl, rfl⟩
          simp only [hgt, ↓reduceIte, advancedRun, bind_ok, windowRun]
          change arrive.Conn.recovery_acked iR iM eR eM c_in = _
          rw [hra]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hself3 : ∃ (cg3 : congestion.Congestion) (cb3 : congestion.Cubic),
          (match self1.settings.algorithm with
           | congestion.Algorithm.Reno => do
               let cg ← congestion.new_ack { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
                 acked una ack self1.incarnation.send.max
               ok { self1 with incarnation.congestion := cg, incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
           | congestion.Algorithm.Cubic =>
               arrive.Conn.advance_una_cubic iR iM eR eM
                 { self1 with
                   incarnation.congestion := { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery },
                   incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
                 ack acked self1.incarnation.send.max) =
          ok { self1 with
            incarnation.congestion := cg3,
            incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s },
            incarnation.cc := { self1.incarnation.cc with cubic := cb3 } } ∧ CongestionWf cg3 cb3 ∧
            cg3.repair = c.congestion.repair ∧ cg3.recover = c.congestion.recover ∧
            cg3.mss = c.congestion.mss := by
        cases halg : c.settings.algorithm with
        | Reno =>
          obtain ⟨cg3, hcg3, hm3, hrec3, repair, _⟩ :=
            new_ack_total_spec { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery } acked una ack self1.incarnation.send.max
          refine ⟨cg3, c.incarnation.cc.cubic, ?_,
            ⟨by rw [hm3]; exact hwf.1, by rw [hrec3]; exact hwf.2.1, by rw [hrec3]; exact hwf.2.2⟩, repair, hrec3, hm3⟩
          simp only [hcg3, bind_ok]; rfl
        | Cubic =>
          let c_in : conn.Conn B E := { self1 with
            incarnation.congestion := { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery },
            incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
          obtain ⟨cg3, cb3, hcub, hwf3, repair, recover, mss⟩ := advance_una_cubic_total_spec iR iM eR eM c_in ack acked self1.incarnation.send.max hwf
          refine ⟨cg3, cb3, ?_, hwf3, repair, recover, mss⟩
          change arrive.Conn.advance_una_cubic iR iM eR eM c_in ack acked self1.incarnation.send.max = _
          rw [hcub]
      obtain ⟨cg3, cb3, hs3_ok, hwf3, repair, recover, mss3⟩ := hself3
      rw [hs3_ok, bind_ok]
      cases hwf_b : was_fast with
      | false =>
        exact ⟨self1.incarnation.resend, cg3, ka1, { self1.incarnation.send_cold with ep_seg_sent := ep_s }, cb3,
          by simp only [Bool.false_eq_true, ↓reduceIte]; rfl, hwf3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, repair, recover, mss3⟩
      | true =>
        let s3 : conn.Conn B E := { self1 with
          incarnation.congestion := cg3, incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s },
          incarnation.cc := { self1.incarnation.cc with cubic := cb3 } }
        obtain ⟨rs2, cw2, ka2, sc2, hra, h1, h2, h3, h4, h5, h6, h7, hactive⟩ :=
          recovery_acked_total_keep iR iM eR eM lwE s3 hs1_sk hs1_um hs1_ml hwf3
        refine ⟨rs2, { cg3 with cwnd := cw2 }, ka2, sc2, cb3, ?_,
          hwf3, h1, h2, h3, h4, h5, h6, h7, hactive, repair, recover, mss3⟩
        simp only [↓reduceIte]
        change arrive.Conn.recovery_acked iR iM eR eM s3 = _
        rw [hra]
  obtain ⟨rs2, cg2, ka2, sc2, cb2, hmid_ok, hwf2, hu2, hua2, hrxt2, hpm2, htba2, htb2, hto2, recoveryKeeps, repairMid, recoverMid, mssMid⟩ := hmid
  let self2 : conn.Conn B E := { self1 with
    incarnation.resend := rs2, incarnation.congestion := cg2, incarnation.karn := { self1.incarnation.karn with active := ka2 },
    incarnation.send_cold := sc2, incarnation.cc := { self1.incarnation.cc with cubic := cb2 } }
  have htail : ∃ (cg3 : congestion.Congestion) (sc3 : conn.SendCold),
      (if was_fast && (ack > self1.incarnation.congestion.recover) then
        arrive.Conn.finish_fast_recovery iR iM eR eM self2 ack
       else do
        let window ← if ((¬ was_fast) && (self2.incarnation.send_cold.prev_loss_end != 0#u64)) &&
            ((ack >= self2.incarnation.send_cold.prev_loss_end) || (ack >= self2.incarnation.send.max))
          then ok 0#u64 else ok self2.incarnation.send_cold.prev_loss_end
        ok { self2 with incarnation.send_cold.prev_loss_end := window }) =
      ok { self2 with incarnation.congestion := cg3, incarnation.send_cold := sc3 } ∧
      CongestionWf cg3 cb2 ∧
      sc3.urgent = sc2.urgent ∧ sc3.urgent_active = sc2.urgent_active ∧
      sc3.rxt = sc2.rxt ∧ sc3.path_mss = sc2.path_mss ∧
      sc3.ts_bytes_at = sc2.ts_bytes_at ∧ sc3.ts_bytes = sc2.ts_bytes ∧
      sc3.ts_offset = sc2.ts_offset ∧ cg3.repair = cg2.repair ∧ cg3.recover = cg2.recover ∧
      cg3.mss = cg2.mss := by
    split
    · obtain ⟨window, run⟩ := finish_fast_recovery_total iR iM eR eM self2 ack
      exact ⟨{ cg2 with round_end := self2.incarnation.send.max },
        { sc2 with
          prev_loss_start := ack, prev_loss_end := window, sack_resent := 0#u64,
          ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 },
        run, hwf2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · refine ⟨cg2, { sc2 with prev_loss_end := 0#u64 }, ?_, hwf2,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        change Std.bind (ok (0#u64)) (fun window =>
          ok { self2 with incarnation.send_cold.prev_loss_end := window }) = _
        rw [bind_ok]
      · refine ⟨cg2, sc2, ?_, hwf2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        change Std.bind (ok self2.incarnation.send_cold.prev_loss_end) (fun window =>
          ok { self2 with incarnation.send_cold.prev_loss_end := window }) = _
        rw [bind_ok]
  obtain ⟨cg3, sc3, htail_ok, hwf3, hu3, hua3, hrxt3, hpm3, htba3, htb3, hto3, repairTail, recoverTail, mssTail⟩ := htail
  let c_pre : conn.Conn B E := { self2 with
    incarnation.congestion := cg3, incarnation.send_cold := sc3 }
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c_pre
  have observation : AckRttObservation iR iM eR eM c stamps ack rtt' hvalid := by
    intro tv run
    have replay : conn.Conn.tx_tsval iR iM eR eM c0 = ok tv := by
      unfold conn.Conn.tx_tsval at run ⊢
      dsimp only [c0, cleared]
      rw [coldFrame.2.2.2.2.2.2.1]
      exact run
    simpa only [ackRttSample, c0, cleared] using observed tv replay
  refine ⟨cm, rs2, cg3, rtt', ka2, { c.reopen with saved := tws, from_tw := ftw }, sc3, sk, cb2,
    ?_, hwf3, hbound', hsk_inv, hsk_cap, hdef.trans clearedDeferred, hftw_f, rfl, htws_act,
    hu3.trans (hu2.trans coldFrame.1), hua3.trans hua2,
    hrxt3.trans (hrxt2.trans coldFrame.2.2.1), hpm3.trans (hpm2.trans coldFrame.2.2.2.1),
    htba3.trans (htba2.trans coldFrame.2.2.2.2.1), htb3.trans (htb2.trans coldFrame.2.2.2.2.2.1),
    hto3.trans (hto2.trans coldFrame.2.2.2.2.2.2.1), hsound, (by rw [recoveryKeeps]; exact sampleKeeps),
    observation, repairTail.trans repairMid, recoverTail.trans recoverMid, mssTail.trans mssMid, hsk_ok⟩
  have urgentRun :
      (if cold.urgent_active && (ack >= cold.urgent) then ok false else ok cold.urgent_active) =
        ok uact := by simpa only [coldFrame.1, coldFrame.2.1] using huact
  dsimp only [cleared]
  simp only [urgentRun, bind_ok, hsk_ok, hreop_ok, uncurry_apply_pair]
  change Std.bind (arrive.Conn.sample_from_ack iR iM eR eM c0 stamps ack) _ = _
  rw [hsamp, bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.congestion.recovery, was_fast))).trans ?_
  · dsimp only [was_fast]; cases c.incarnation.congestion.recovery <;> rfl
  simp only [bind_ok, uncurry_apply_pair]
  rw [hep_m, bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self2)).trans ?_
  · exact hmid_ok
  rw [bind_ok]
  rw [htail_ok, bind_ok]
  change conn.Conn.refresh_cold_mask iR iM eR eM c_pre = _
  exact hcm

theorem advance_una_cold_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (una ack acked : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (huna_eq : c.incarnation.send.una = ack)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked una.val c.incarnation.send.max.val)
    (huna_le_ack : una.val ≤ ack.val) (hack_le_max : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (rtt' : fictionet_core.rtt.Tcp)
      (ka : Bool) (reop : conn.ReopenState) (sc : conn.SendCold) (sk : assemble.Runs E)
      (cb : congestion.Cubic),
      arrive.Conn.advance_una_cold iR iM eR eM c una ack acked stamps ece_block =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (RttProofs.tcp rtt').Bounded ∧
      TcpLayerSackInv.RunsInv lwE sk ack.val c.incarnation.send.max.val ∧
      (lwE.view sk.rows).length = (lwE.view c.sacked.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      reop.from_tw = false ∧
      c.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      reop.saved.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧
      sc.urgent_active = (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false else c.incarnation.send_cold.urgent_active) ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      (ka = true → c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off) ∧
      AckRttObservation iR iM eR eM c stamps ack rtt' hvalid ∧
      assemble.Runs.prune_below eR eM c.sacked ack = ok sk := by
  obtain ⟨cm, rs, cg, rtt', ka, reop, sc, sk, cb, run, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, kept, observed, -, -, -, pruned⟩ :=
    advance_una_cold_total_keep iR iM eR eM lwE c una ack acked stamps ece_block huna_eq hsacked
      huna_le_ack hack_le_max hmax_lim hwf hvalid hbound
  exact ⟨cm, rs, cg, rtt', ka, reop, sc, sk, cb, run, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, kept.mp, observed, pruned⟩

private theorem coldMaskSound_of_fields {c c' : conn.Conn B E}
    (hc : ColdMaskSound c)
    (h1 : c'.tos = c.tos) (h2 : c'.hop_limit = c.hop_limit) (h3 : c'.ecn = c.ecn)
    (h4 : c'.agreed = c.agreed) (h5 : c'.send_cold.urgent_active = c.send_cold.urgent_active)
    (h6 : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (h7 : (match c'.congestion.recovery with | .Fast => true | _ => false) = true →
          (match c.congestion.recovery with | .Fast => true | _ => false) = true)
    (hTimeout : c'.congestion.recovery = .Timeout → c.congestion.recovery = .Timeout)
    (h8 : c'.state = c.state) (h9 : c'.send.window = c.send.window)
    (h10 : c'.early.len = c.early.len) (h11 : c'.settings.algorithm = c.settings.algorithm)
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
    (hcms : ColdMaskSound c) (h0 : (c.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8) :
    coldRx c = false := by
  by_contra h
  have ht : coldRx c = true := by cases hx : coldRx c <;> simp_all
  have hne := hcms.2 ht
  have hv : (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) = (c.incarnation.cold_mask &&& conn.COLD_RX).val :=
    (BitVec.toNat_and c.incarnation.cold_mask.bv conn.COLD_RX.bv).symm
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
  (c'.incarnation.retrans.una_since = c.incarnation.retrans.una_since ∨ c'.incarnation.retrans.una_since = c.now) ∧
  (c'.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∨ c'.incarnation.retrans.probe_since = seq.FAR) ∧
  (c'.incarnation.outstanding_since = c.incarnation.outstanding_since ∨ c'.incarnation.outstanding_since = c.now) ∧
  (c'.incarnation.timers.retransmit = seq.FAR ∨
    (core.num.U64.saturating_add c.now (connRtoU64 c')).val ≤ c'.incarnation.timers.retransmit.val ∨
    (ack = c.incarnation.send.max ∧ ece_block = false ∧ c.incarnation.ecn.timer_hold = true ∧
      c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) ∧
  (ack.val < c.incarnation.send.max.val → c'.incarnation.retrans.una_since = c.now ∧ c'.incarnation.retrans.r1_advised = false ∧
    (c.incarnation.idle = .On → c'.incarnation.outstanding_since = c.now)) ∧
  c'.incarnation.send_cold.urgent_active =
    (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false
     else c.incarnation.send_cold.urgent_active)

private theorem advance_una_inner_total_with_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    let finAt := match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val
    let ackedNat := min ack.val finAt - max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1)
    ∃ (c' : conn.Conn B E),
      (c'.congestion.recover = c.congestion.recover ∧ c'.congestion.mss = c.congestion.mss ∧
        (ack.val < c.send.max.val →
          c'.retrans.una_since = c.now ∧ c'.retrans.retransmissions = 0#u8)) ∧
      (arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' ∧
      c'.incarnation.state = c.incarnation.state ∧ c'.owes = c.owes ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.changed = true ∧
      c'.nagle = c.nagle ∧ c'.incarnation.idle = c.incarnation.idle ∧ c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
      c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧
      c'.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window ∧ c'.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window ∧
      c'.now = c.now ∧ c'.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧ c'.incarnation.last_send = c.incarnation.last_send ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.incarnation.ends = c.incarnation.ends ∧
      c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧ c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧ c'.incarnation.agreed = c.incarnation.agreed ∧
      c'.incarnation.timers.ack = c.incarnation.timers.ack ∧ c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c'.incarnation.timers.persist = c.incarnation.timers.persist ∧ c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
      (c'.incarnation.timers.wake.val = min c'.incarnation.timers.retransmit.val
        (min c'.incarnation.timers.ack.val (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
       c'.incarnation.timers = c.incarnation.timers) ∧
      c'.incarnation.send.iss = c.incarnation.send.iss ∧ c'.incarnation.send.una = ack ∧
      c'.incarnation.send.next = (if c.incarnation.send.next < ack then ack else c.incarnation.send.next) ∧
      c'.incarnation.send.max = c.incarnation.send.max ∧ c'.incarnation.send.window = c.incarnation.send.window ∧
      c'.incarnation.send.wl1 = c.incarnation.send.wl1 ∧ c'.incarnation.send.wl2 = c.incarnation.send.wl2 ∧
      c'.incarnation.send.max_window = c.incarnation.send.max_window ∧ c'.incarnation.send.fin = c.incarnation.send.fin ∧
      RingWf lwB c'.send_buffer ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      c'.send_buffer.len.val = c.send_buffer.len.val - ackedNat ∧
      (∀ k, k < c'.send_buffer.len.val →
        ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer (ackedNat + k)) ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config ∧
      c'.incarnation.opened = c.incarnation.opened ∧ c'.incarnation.isn = c.incarnation.isn ∧
      c'.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧ c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
      c'.bound = c.bound ∧ c'.reset = c.reset ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.incarnation.last_heard = c.incarnation.last_heard ∧ c'.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
      c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧ c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      c'.incarnation.soft_error = c.incarnation.soft_error ∧ c'.generation = c.generation ∧
      c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
      c'.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms ∧
      c'.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
      c'.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.reports = c.reports ∧
      c'.incarnation.challenge = c.incarnation.challenge ∧ c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.recv_cold = c.incarnation.recv_cold ∧
      c'.settings.algorithm = c.settings.algorithm ∧ c'.offer_timestamps = c.offer_timestamps ∧
      c'.reopen.from_tw = false ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      c'.reopen.saved.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) ∧
      TcpLayerSackInv.RunsInv lwE c'.sacked ack.val c.incarnation.send.max.val ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent ∧
      c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧ c'.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      c'.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      c'.congestion.repair = c.congestion.repair) ∧
      (ack.val < c.incarnation.send.max.val → c'.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ c'.now.val + max 1000 c'.incarnation.rtt.rto.val ∨
        (c.incarnation.ecn.timer_hold = true ∧
          c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) ∧
      (ack = c.incarnation.send.max → (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 →
        c.incarnation.ecn.timer_hold = true →
        (c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
          (core.num.U64.saturating_add c'.now (connRtoU64 c')).val ≤ c'.incarnation.timers.retransmit.val) ∨
        c'.incarnation.timers.retransmit = core.num.U64.saturating_add c'.now (connRtoU64 c')) ∧
      c'.incarnation.karn.seq = c.incarnation.karn.seq ∧ c'.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
      (c'.incarnation.karn.active = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off) ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val → AckRttObservation iR iM eR eM c stamps ack c'.incarnation.rtt hvalid) ∧
      AdvanceUnaTimers c c' ack ece_block ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x stamps ack c'.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = false →
        c'.incarnation.timers.retransmit = seq.FAR) ∧
      (assemble.Runs.prune_below eR eM c.sacked ack = ok c'.sacked ∨
        (c'.sacked = c.sacked ∧ c.sacked.len.val = 0)) := by
  intro finAt ackedNat
  unfold arrive.Conn.advance_una_inner
  set fin_at : U64 := match c.incarnation.send.fin with | .None => seq.FAR | .Queued => seq.FAR | .Sent at' => at'
  have hfin_v : fin_at.val = finAt := by dsimp only [fin_at, finAt]; cases c.incarnation.send.fin <;> rfl
  have hfin_m : (match c.incarnation.send.fin with
      | .None => ok (conn.Fin.None, seq.FAR)
      | .Queued => ok (conn.Fin.Queued, seq.FAR)
      | .Sent at' => ok (c.incarnation.send.fin, at')) = ok (c.incarnation.send.fin, fin_at) := by
    dsimp only [fin_at]; cases c.incarnation.send.fin <;> rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have h1_64 : (1#u64).val = 1 := rfl
  obtain ⟨iss1, hiss1, hiss1v⟩ := ok_of_spec
    (UScalar.add_spec (x := c.incarnation.send.iss) (y := 1#u64) (by rw [u64_max_eq]; omega))
  obtain ⟨ts, hts, htsv⟩ := seq_max64_total c.incarnation.send.una iss1
  obtain ⟨te, hte, htev⟩ := seq_min64_total ack fin_at
  obtain ⟨acked, hacked, hackedv⟩ := seq_sub0_spec te ts
  have hacked_eq : acked.val = ackedNat := by dsimp only [ackedNat]; omega
  have hbuf_le_cap : c.send_buffer.len.val ≤ (lwB.view c.send_buffer.storage).length := hsend_buf.2.1
  have hbuf : ∃ r : ring.Ring B,
      (if UScalar.cast .Usize acked >= c.send_buffer.len then ring.Ring.clear iR iM c.send_buffer
       else ring.Ring.consume iR iM c.send_buffer (UScalar.cast .Usize acked)) = ok r ∧
      RingWf lwB r ∧ (lwB.view r.storage).length = (lwB.view c.send_buffer.storage).length ∧
      r.len.val = c.send_buffer.len.val - ackedNat ∧
      (∀ k, k < r.len.val → ringByteAt lwB r k = ringByteAt lwB c.send_buffer (ackedNat + k)) := by
    have hcast_eq : (UScalar.cast .Usize acked).val = acked.val % 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalar.cast_val_eq]
    by_cases hge : UScalar.cast .Usize acked >= c.send_buffer.len
    · have hgev : c.send_buffer.len.val ≤ (UScalar.cast .Usize acked).val := hge
      have hle_mod : (UScalar.cast .Usize acked).val ≤ acked.val := by rw [hcast_eq]; exact Nat.mod_le _ _
      unfold ring.Ring.clear
      refine ⟨{ c.send_buffer with start := 0#usize, len := 0#usize }, by simp [hge],
        ⟨hsend_buf.1, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩,
        rfl, by change 0 = _; omega, fun k hk => by change k < 0 at hk; omega⟩
    · have hlt : (UScalar.cast .Usize acked).val < c.send_buffer.len.val := by
        have : ¬ (c.send_buffer.len.val ≤ (UScalar.cast .Usize acked).val) := hge; omega
      have hcast_id : (UScalar.cast .Usize acked).val = acked.val := by
        rw [hcast_eq]
        exact Nat.mod_eq_of_lt (by rw [hacked_eq]; exact hacked_usize)
      obtain ⟨r, hcons, hstor_r, hlen_r, hwf_r, hbyte_r⟩ :=
        ring_consume_spec lwB c.send_buffer (UScalar.cast .Usize acked) hsend_buf
      exact ⟨r, by simp only [hge, ↓reduceIte, hcons], hwf_r, by rw [hstor_r], by omega,
        fun k hk => by
          have hb := hbyte_r k hk
          have heq_idx : k + min (UScalar.cast .Usize acked).val c.send_buffer.len.val = ackedNat + k := by omega
          rw [← heq_idx]; exact hb⟩
  obtain ⟨r, hbuf_ok, hwf_r, hcap_r, hlen_r, hbyte_r⟩ := hbuf
  set nxt' : U64 := if c.incarnation.send.next < ack then ack else c.incarnation.send.next
  have hnxt_m : (if c.incarnation.send.next < ack then ok ack else ok c.incarnation.send.next) = ok nxt' := by
    dsimp only [nxt']; split <;> rfl
  have hrtt : ∃ t : fictionet_core.rtt.Tcp,
      (if c.incarnation.send.una = c.incarnation.send.iss then if ack > c.incarnation.send.iss then fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt else ok c.incarnation.rtt
       else ok c.incarnation.rtt) = ok t ∧ (RttProofs.tcp t).Bounded ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val → t = c.incarnation.rtt) ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok t) := by
    by_cases h1 : c.incarnation.send.una = c.incarnation.send.iss
    · by_cases h2 : ack > c.incarnation.send.iss
      · obtain ⟨t, ht, hbt⟩ := begin_data_total c.incarnation.rtt hbound
        exact ⟨t, by simp [h1, h2, ht], hbt, fun h => by rw [h1] at h; omega, fun _ => ht⟩
      · exact absurd (show ack > c.incarnation.send.iss from by
          change c.incarnation.send.iss.val < ack.val; rw [← h1]; exact huna_lt) h2
    · exact ⟨c.incarnation.rtt, by simp [h1], hbound, fun _ => rfl, fun h => absurd h h1⟩
  obtain ⟨t0, hrtt_ok, hbound_t0, dataRtt0, synRtt0⟩ := hrtt
  -- SND.UNA leaves ISS or ISS + 1 (`left_handshake_edge`): RTT measurement of data
  -- begins, and `COLD_IW` says whether SND.UNA = ISS + 1; no other bit changes.
  have hedge : ∃ (t : fictionet_core.rtt.Tcp) (cm0 : U8),
      (if c.incarnation.send.una ≤ iss1 then
          arrive.Conn.left_handshake_edge iR iM eR eM
            { c with incarnation.send := { c.incarnation.send with una := ack, next := nxt', fin := c.incarnation.send.fin }, send_buffer := r }
            c.incarnation.send.una ack
        else ok { c with incarnation.send := { c.incarnation.send with una := ack, next := nxt', fin := c.incarnation.send.fin }, send_buffer := r }) =
        ok { c with incarnation.send := { c.incarnation.send with una := ack, next := nxt', fin := c.incarnation.send.fin }, send_buffer := r, incarnation.rtt := t, incarnation.cold_mask := cm0 } ∧
      (RttProofs.tcp t).Bounded ∧
      (cm0 &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) =
        (c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) ∧
      (cm0 &&& conn.COLD_RX) = (c.incarnation.cold_mask &&& conn.COLD_RX) ∧
      (cm0.val &&& conn.COLD_TX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ∧
      (cm0.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val → t = c.incarnation.rtt) ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok t) := by
    have hbit : ∀ (x : U8) (k : Nat), x.val &&& k = 0 → 247 &&& k = k →
        (((c.incarnation.cold_mask &&& ~~~conn.COLD_IW) ||| x).val &&& k) = (c.incarnation.cold_mask.val &&& k) := by
      intro x k hx hk
      have hn : (~~~conn.COLD_IW : U8).val = 247 := by unfold conn.COLD_IW; decide
      rw [UScalar.val_or, UScalar.val_and, hn, Nat.and_or_distrib_right, hx, Nat.or_zero, Nat.and_assoc, hk]
    by_cases hle : c.incarnation.send.una ≤ iss1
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
      refine ⟨t0, _, rfl, hbound_t0, ?_, ?_, ?_, ?_, dataRtt0, synRtt0⟩
      · apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, UScalar.val_and]
        have maskValue : (conn.COLD_RX ||| conn.COLD_LIMITED).val = 18 := by
          rw [UScalar.val_or]
          unfold conn.COLD_RX conn.COLD_LIMITED
          decide
        rw [maskValue]
        exact hbit i4 18 (by rcases hi4c with h | h <;> rw [h] <;> decide) (by decide)
      · apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, UScalar.val_and]
        exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> unfold conn.COLD_RX <;> decide)
          (by unfold conn.COLD_RX; decide)
      · exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> unfold conn.COLD_TX <;> decide)
          (by unfold conn.COLD_TX; decide)
      · exact hbit _ _ (by rcases hi4c with h | h <;> rw [h] <;> unfold conn.COLD_DEFERRED <;> decide)
          (by unfold conn.COLD_DEFERRED; decide)
    · simp only [hle, ↓reduceIte]
      refine ⟨c.incarnation.rtt, c.incarnation.cold_mask, rfl, hbound, rfl, rfl, rfl, rfl, fun _ => rfl,
        fun h => absurd (show c.incarnation.send.una ≤ iss1 from by
          change c.incarnation.send.una.val ≤ iss1.val; rw [h]; omega) hle⟩
  obtain ⟨t, cm0, hedge_ok, hbound_t, hcm0_guard, hcm0_rx, hcm0_tx, hcm0_def, dataRtt, synRtt⟩ := hedge
  have hcms1 : ColdMaskSound { c with incarnation.cold_mask := cm0 } := by
    have hrxv : (cm0.val &&& conn.COLD_RX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) := by
      have := congrArg UScalar.val hcm0_rx
      rwa [UScalar.val_and, UScalar.val_and] at this
    exact ⟨fun h => by dsimp only; rw [hcm0_tx]; exact hcms.1 h,
      fun h => by dsimp only; rw [hrxv]; exact hcms.2 h⟩
  let c1 : conn.Conn B E := { c with
    incarnation.send := { c.incarnation.send with una := ack, next := nxt', fin := c.incarnation.send.fin }, send_buffer := r, incarnation.rtt := t, incarnation.cold_mask := cm0 }
  have hs1 : ∃ (self1 : conn.Conn B E),
      ((((c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) || ece_block) = true →
        arrive.Conn.advance_una_cold iR iM eR eM c1 c.incarnation.send.una ack acked stamps ece_block = ok self1) ∧
      ((((c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) || ece_block) = false →
        ∃ (rtt' : fictionet_core.rtt.Tcp) (ka : Bool) (cg : congestion.Congestion),
          arrive.Conn.sample_from_ack iR iM eR eM c1 stamps ack =
            ok { c1 with incarnation.rtt := rtt', incarnation.karn := { c1.incarnation.karn with active := ka } } ∧
          c.incarnation.congestion.recovery ≠ congestion.Recovery.Fast ∧
          congestion.open_ack { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } acked c.incarnation.send.una c.incarnation.send.max = ok cg ∧
          self1 = { c1 with incarnation.rtt := rtt', incarnation.karn := { c1.incarnation.karn with active := ka }, incarnation.congestion := cg }) ∧
      self1.incarnation.state = c.incarnation.state ∧ self1.owes = c.owes ∧ self1.incarnation.ack_owed = c.incarnation.ack_owed ∧
      self1.nagle = c.nagle ∧ self1.incarnation.idle = c.incarnation.idle ∧ self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
      self1.incarnation.ts_recent = c.incarnation.ts_recent ∧
      (self1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound self1 ∧
      self1.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window ∧ self1.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window ∧
      self1.now = c.now ∧ self1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧ self1.incarnation.last_send = c.incarnation.last_send ∧
      self1.ack_delay_ms = c.ack_delay_ms ∧ self1.incarnation.ends = c.incarnation.ends ∧
      self1.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧ self1.incarnation.tx_max_len = c.incarnation.tx_max_len ∧ self1.incarnation.agreed = c.incarnation.agreed ∧
      self1.incarnation.timers = c.incarnation.timers ∧ self1.incarnation.send = c1.incarnation.send ∧ self1.incarnation.recv = c.incarnation.recv ∧
      CongestionWf self1.incarnation.congestion self1.incarnation.cc.cubic ∧
      (RttProofs.tcp self1.incarnation.rtt).Bounded ∧ self1.incarnation.rtt_config = c.incarnation.rtt_config ∧
      self1.incarnation.opened = c.incarnation.opened ∧ self1.incarnation.isn = c.incarnation.isn ∧
      self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧ self1.incarnation.probe_answered = c.incarnation.probe_answered ∧
      self1.bound = c.bound ∧ self1.reset = c.reset ∧
      self1.keep_alive_ms = c.keep_alive_ms ∧ self1.user_timeout_ms = c.user_timeout_ms ∧
      self1.incarnation.last_heard = c.incarnation.last_heard ∧ self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
      self1.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧ self1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      self1.incarnation.soft_error = c.incarnation.soft_error ∧ self1.generation = c.generation ∧
      self1.settings = c.settings ∧ self1.settings.r2_ms = c.settings.r2_ms ∧
      self1.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms ∧
      self1.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
      self1.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed ∧
      self1.tos = c.tos ∧ self1.hop_limit = c.hop_limit ∧ self1.reports = c.reports ∧
      self1.incarnation.challenge = c.incarnation.challenge ∧ self1.incarnation.ecn = c.incarnation.ecn ∧ self1.incarnation.recv_cold = c.incarnation.recv_cold ∧
      self1.settings.algorithm = c.settings.algorithm ∧ self1.offer_timestamps = c.offer_timestamps ∧
      self1.reopen.from_tw = false ∧ self1.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      self1.reopen.saved.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked ack.val c.incarnation.send.max.val ∧
      (lwE.view self1.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      self1.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent ∧ self1.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
      self1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      self1.incarnation.karn.seq = c.incarnation.karn.seq ∧ self1.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
      (self1.incarnation.karn.active = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off) ∧
      AckRttObservation iR iM eR eM c1 stamps ack self1.incarnation.rtt hvalid ∧
      self1.incarnation.retrans.una_since = c.incarnation.retrans.una_since ∧
      self1.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∧
      self1.incarnation.outstanding_since = c.incarnation.outstanding_since ∧
      self1.incarnation.send_cold.urgent_active =
        (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false
         else c.incarnation.send_cold.urgent_active) ∧
      self1.send_buffer = r ∧ self1.congestion.repair = c.congestion.repair ∧
      self1.congestion.recover = c.congestion.recover ∧ self1.congestion.mss = c.congestion.mss ∧
      (assemble.Runs.prune_below eR eM c.sacked ack = ok self1.sacked ∨
        (self1.sacked = c.sacked ∧ c.sacked.len.val = 0)) := by
    by_cases hcold : ((c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) || ece_block
    · obtain ⟨cm, rs, cg, rtt', ka, reop, sc, sk, cb, hrun, hwf', hbd', hsk', hcap', hdef',
        hftw, htwf, hact, hu, hua, hrxt, hpm, htba, htb, hto, hsound, keepsActive, observed, repair, recover, mss,
        pruned⟩ :=
        advance_una_cold_total_keep iR iM eR eM lwE c1 c.incarnation.send.una ack acked stamps ece_block
          rfl hsacked (by omega) hack_le hmax_lim hwf hvalid hbound_t
      refine ⟨{ c1 with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.retrans := { c1.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c1.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c1.incarnation.cc with cubic := cb } },
        (fun _ => hrun), (fun hf => by rw [hcold] at hf; cases hf),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdef'.trans hcm0_def, hsound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, hwf', hbd', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hftw, htwf, hact, hsk', hcap', hu, hrxt, hpm, htba, htb, hto, rfl, rfl, keepsActive, observed,
        rfl, rfl, rfl, hua, rfl, repair, recover, mss, Or.inl pruned⟩
    · have hrx0 : (c.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hcold
        have hm := congrArg UScalar.val hcold.1
        rw [UScalar.val_and, UScalar.val_or, Nat.and_or_distrib_left] at hm
        have hz := Nat.or_eq_zero_iff.mp hm
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and]
        exact hz.1
      have hcrx : coldRx c = false := coldRx_false_of_mask_zero hcms hrx0
      unfold coldRx at hcrx
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hcrx
      have hua0 : c.incarnation.send_cold.urgent_active = false := by
        cases hua : c.incarnation.send_cold.urgent_active
        · rfl
        · have h0 := coldRx_false_of_mask_zero hcms hrx0
          simp [coldRx, hua] at h0
      have hsk0 : c.sacked.len.val = 0 := by omega
      have hftw0 : c.reopen.from_tw = false := hcrx.1.1.1.1.1.2
      have hnot_fast : (match c.incarnation.congestion.recovery with | .Fast => true | _ => false) = false :=
        hcrx.1.1.1.1.1.1.1.2
      have hsk_inv : TcpLayerSackInv.RunsInv lwE c.sacked ack.val c.incarnation.send.max.val :=
        ⟨hsacked.len_le, hsacked.apart, fun x hx => by simp [TcpLayerSackInv.boardOf, hsk0] at hx⟩
      obtain ⟨rtt', ka, hsamp, hbd', on, off, observed⟩ :=
        sample_from_ack_observation_spec iR iM eR eM c1 stamps ack hvalid hbound_t
      have keepsActive : ka = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off :=
        active_karn_after_sample_iff (c := c1) (ack := ack) (fun h => (on h).1)
          (fun h => ⟨fun covered => ((off h).1 covered).1, fun later => ((off h).2 later).1⟩)
      let s2 : conn.Conn B E := { c1 with incarnation.rtt := rtt', incarnation.karn := { c.incarnation.karn with active := ka } }
      cases hrec : c.incarnation.congestion.recovery with
      | Fast => simp [hrec] at hnot_fast
      | None | Timeout =>
        obtain ⟨cg, hcg, hm_eq, hrec_eq, repair, _hssthresh, _hdups, hrec_none⟩ :=
          open_ack_total_spec { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } acked c.incarnation.send.una c.incarnation.send.max
        have hwf' : CongestionWf cg c.incarnation.cc.cubic :=
          ⟨by rw [hm_eq]; exact hwf.1, by rw [hrec_eq]; exact hwf.2.1, by rw [hrec_eq]; exact hwf.2.2⟩
        have hsound : ColdMaskSound { s2 with incarnation.congestion := cg } :=
          coldMaskSound_of_fields hcms1 rfl rfl rfl rfl rfl rfl
            (by
              change (match cg.recovery with | .Fast => true | _ => false) = true → _
              rw [hrec_none]
              intro h
              cases h)
            (by
              change cg.recovery = .Timeout → _
              rw [hrec_none]
              intro h
              cases h)
            rfl rfl rfl rfl rfl rfl id rfl rfl
        refine ⟨{ s2 with incarnation.congestion := cg },
          (fun ht => absurd ht hcold),
          (fun _ => ⟨rtt', ka, cg, hsamp, (by intro h; cases h), (by rw [← hrec]; exact hcg), rfl⟩),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcm0_def, hsound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, hwf', hbd', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hftw0, rfl, (by dsimp only [s2, c1]; simp [hftw0]), hsk_inv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, keepsActive, observed,
          rfl, rfl, rfl, (by dsimp only [s2, c1]; simp [hua0]), rfl, repair, hrec_eq, hm_eq,
          Or.inr ⟨rfl, hsk0⟩⟩
  obtain ⟨self1, hs1_t, hs1_f,
    h_st, h_ow, h_ao, h_na, h_id, h_kao, h_tsr, h_def, h_cms1,
    h_hrx, h_lrx, h_now, h_las, h_ls, h_ad, h_en, h_tbs, h_tml, h_ag,
    h_tm, h_snd, h_rcv, h_wf1, h_bd1, h_rcfg, h_op, h_isn, h_pu, h_pa,
    h_bnd, h_rst, h_kam, h_utm, h_lh, h_kaf, h_kaa, h_uta, h_se, h_gen,
    h_settings, h_r2m, h_r2sm, h_ps, h_nao, h_tos, h_hl, h_rep, h_ch, h_ecn, h_rcold,
    h_alg, h_ots, h_ftw, h_twf, h_sact, h_sk1, h_skcap1,
    h_scu, h_scr, h_scpm, h_sctba, h_sctb, h_scto, karnSeq, karnTime, karnActive, observed,
    s1_us, s1_ps, s1_os, s1_ua, h_buffer, repair, recover, mss1, sackRun⟩ := hs1
  have hs1_max : self1.incarnation.send.max = c.incarnation.send.max := by rw [h_snd]
  let fullAck := { self1 with
    incarnation.retrans := { self1.incarnation.retrans with probe_since := seq.FAR },
    incarnation.send_cold := { self1.incarnation.send_cold with largest_flight_segment := 0#u64 } }
  let partialAck := { self1 with
    incarnation.retrans := { self1.incarnation.retrans with
      una_since := self1.now, retransmissions := 0#u8, r1_advised := false } }
  let tailCold :=
    if ack >= self1.incarnation.send.max then fullAck.incarnation.send_cold
    else self1.incarnation.send_cold
  have tailColdFields :
      tailCold.urgent = self1.incarnation.send_cold.urgent ∧
      tailCold.urgent_active = self1.incarnation.send_cold.urgent_active ∧
      tailCold.prev_loss_end = self1.incarnation.send_cold.prev_loss_end ∧
      tailCold.rxt = self1.incarnation.send_cold.rxt ∧
      tailCold.path_mss = self1.incarnation.send_cold.path_mss ∧
      tailCold.ts_bytes_at = self1.incarnation.send_cold.ts_bytes_at ∧
      tailCold.ts_bytes = self1.incarnation.send_cold.ts_bytes ∧
      tailCold.ts_offset = self1.incarnation.send_cold.ts_offset := by
    unfold tailCold
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨coldUrgent, coldActive, coldLoss, coldRxt, coldMss, coldBytesAt, coldBytes,
    coldOffset⟩ := tailColdFields
  have htail : ∃ c' : conn.Conn B E,
      (if ack >= self1.incarnation.send.max then do
        let i4 ← lift (self1.incarnation.cold_mask &&& conn.COLD_RX)
        if i4 = 0#u8 then do
          let self2 ← conn.Conn.set_retransmit iR iM eR eM
            fullAck seq.FAR
          ok { self2 with changed := true }
        else if self1.incarnation.ecn.timer_hold then
          let rto ← conn.Conn.rto_ms iR iM eR eM fullAck
          let at_ ← lift (core.num.U64.saturating_add self1.now rto)
          if ((self1.incarnation.timers.retransmit = seq.FAR) && (¬ self1.incarnation.ecn.timer_hold)) ||
            (at_ > self1.incarnation.timers.retransmit) then do
            let self2 ← conn.Conn.set_retransmit iR iM eR eM fullAck at_
            ok { self2 with changed := true }
          else ok { fullAck with changed := true }
        else do
          let self2 ← conn.Conn.set_retransmit iR iM eR eM
            fullAck seq.FAR
          ok { self2 with changed := true }
       else do
        let i4 ← conn.Conn.rto_ms iR iM eR eM
          partialAck
        let at_ ← lift (core.num.U64.saturating_add self1.now i4)
        let i5 ← lift (self1.incarnation.cold_mask &&& conn.COLD_RX)
        let self2 ← if i5 = 0#u8 then
            conn.Conn.set_retransmit iR iM eR eM
              partialAck at_
          else if self1.incarnation.ecn.timer_hold then
            if (self1.incarnation.timers.retransmit = seq.FAR) && (¬ self1.incarnation.ecn.timer_hold) then
              conn.Conn.set_retransmit iR iM eR eM
                partialAck at_
            else if at_ > self1.incarnation.timers.retransmit then
              conn.Conn.set_retransmit iR iM eR eM
                partialAck at_
            else ok partialAck
          else
            conn.Conn.set_retransmit iR iM eR eM
              partialAck at_
        let b ← alive.Conn.idle_on iR iM eR eM self2
        if b then ok { self2 with changed := true, incarnation.outstanding_since := self2.now }
        else ok { self2 with changed := true }) = ok c' ∧
      ∃ (tm : conn.Timers) (ret : conn.RetransLimits) (os : U64),
        c' = { self1 with
          changed := true, incarnation.timers := tm, incarnation.retrans := ret,
          incarnation.outstanding_since := os, incarnation.send_cold := tailCold } ∧
        tm.ack = self1.incarnation.timers.ack ∧ tm.time_wait = self1.incarnation.timers.time_wait ∧
        tm.persist = self1.incarnation.timers.persist ∧ tm.idle = self1.incarnation.timers.idle ∧
        (tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
         tm = self1.incarnation.timers) ∧
        ret.r2_syn_ms = self1.incarnation.retrans.r2_syn_ms ∧ ret.probe_seen = self1.incarnation.retrans.probe_seen ∧
        ret.negative_advice_owed = self1.incarnation.retrans.negative_advice_owed ∧
        (ret.r1_advised = true → self1.incarnation.retrans.r1_advised = true) ∧
        (ack.val < self1.incarnation.send.max.val → tm.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ self1.now.val + max 1000 self1.incarnation.rtt.rto.val ∨
            (self1.incarnation.ecn.timer_hold = true ∧
              tm.retransmit = self1.incarnation.timers.retransmit)) ∧
        (ack = self1.incarnation.send.max → (self1.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 →
          self1.incarnation.ecn.timer_hold = true →
            (tm.retransmit = self1.incarnation.timers.retransmit ∧
              (core.num.U64.saturating_add self1.now (connRtoU64 self1)).val ≤ tm.retransmit.val) ∨
            tm.retransmit = core.num.U64.saturating_add self1.now (connRtoU64 self1)) ∧
        (ret.una_since = self1.incarnation.retrans.una_since ∨ ret.una_since = self1.now) ∧
        (ret.probe_since = self1.incarnation.retrans.probe_since ∨ ret.probe_since = seq.FAR) ∧
        (os = self1.incarnation.outstanding_since ∨ os = self1.now) ∧
        (tm.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add self1.now (connRtoU64 self1)).val ≤ tm.retransmit.val ∨
          (ack = self1.incarnation.send.max ∧ ece_block = false ∧ self1.incarnation.ecn.timer_hold = true ∧
            tm.retransmit = self1.incarnation.timers.retransmit)) ∧
        (ack.val < self1.incarnation.send.max.val → ret.una_since = self1.now ∧
          ret.retransmissions = 0#u8 ∧ ret.r1_advised = false ∧
          (self1.incarnation.idle = .On → os = self1.now)) ∧
        (ack = self1.incarnation.send.max → self1.incarnation.ecn.timer_hold = false →
          tm.retransmit = seq.FAR) := by
    by_cases hge : ack >= self1.incarnation.send.max
    · have noPartial : ¬ ack.val < self1.incarnation.send.max.val := by
        have ge : self1.incarnation.send.max.val ≤ ack.val := hge
        omega
      simp only [hge, ↓reduceIte, lift, bind_ok]
      let base := fullAck
      by_cases hrx : (self1.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8
      · obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base seq.FAR
        exact ⟨{ base with changed := true, incarnation.timers := tm },
          by simp only [hrx, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base seq.FAR) _ = _; rw [hsr, bind_ok],
          tm, base.incarnation.retrans, self1.incarnation.outstanding_since,
          (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi, Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ rx _ => (rx hrx).elim,
            Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl hre, fun p => (noPartial p).elim, fun _ _ => hre⟩⟩
      · simp only [hrx, ↓reduceIte]
        cases hth : self1.incarnation.ecn.timer_hold with
        | false =>
          obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base seq.FAR
          exact ⟨{ base with changed := true, incarnation.timers := tm },
            by simp only [Bool.false_eq_true, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base seq.FAR) _ = _; rw [hsr, bind_ok],
            tm, base.incarnation.retrans,
            self1.incarnation.outstanding_since, (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi,
            Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ hold => by simp only [hth, Bool.false_eq_true] at hold,
              Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl hre, fun p => (noPartial p).elim, fun _ _ => hre⟩⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨rto, hrto⟩ := rto_ms_total iR iM eR eM base
          set at_ := core.num.U64.saturating_add self1.now rto
          have rtoEq : rto = connRtoU64 self1 := by
            have values := hrto.symm.trans (TcpLayerTopCloseSpec.rto_ms_spec iR iM eR eM base)
            simpa only [Result.ok.injEq, connRtoU64, base] using values
          dsimp only [base] at hrto
          simp only [↓reduceIte, hrto, bind_ok, lift]
          have noRearm : (decide (¬ True) : Bool) = false := by decide
          by_cases hc2 : at_ > self1.incarnation.timers.retransmit
          · obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base at_
            dsimp only [at_] at hc2
            exact ⟨{ base with changed := true, incarnation.timers := tm },
              by simp only [noRearm, Bool.and_false, Bool.false_or, decide_eq_true_eq, hc2, ↓reduceIte]; change Std.bind (conn.Conn.set_retransmit iR iM eR eM base at_) _ = _; rw [hsr, bind_ok],
              tm, base.incarnation.retrans, self1.incarnation.outstanding_since,
              (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi, Or.inl (by rw [hre, ha, htw, hp, hi]; exact hw), rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ _ => Or.inr (by rw [hre]; change at_ = core.num.U64.saturating_add self1.now (connRtoU64 self1); rw [← rtoEq]),
                Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl (Nat.le_of_eq (congrArg UScalar.val
                  (by rw [hre, ← rtoEq])))), fun p => (noPartial p).elim,
                fun _ free => absurd free (by decide)⟩⟩
          · have deadlineLe : (core.num.U64.saturating_add self1.now (connRtoU64 self1)).val ≤
                self1.incarnation.timers.retransmit.val := by
              have bound : at_.val ≤ self1.incarnation.timers.retransmit.val :=
                Nat.le_of_not_gt hc2
              simpa only [at_, rtoEq] using bound
            dsimp only [at_] at hc2
            exact ⟨{ base with changed := true }, by simp only [noRearm, Bool.and_false, Bool.false_or, decide_eq_true_eq, hc2, ↓reduceIte]; rfl,
              self1.incarnation.timers, base.incarnation.retrans, self1.incarnation.outstanding_since,
              (by simp only [tailCold, hge, ↓reduceIte]; rfl), rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, id, ⟨fun partialAck => (noPartial partialAck).elim, fun _ _ _ => Or.inl ⟨rfl, deadlineLe⟩,
                Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl deadlineLe), fun p => (noPartial p).elim,
                fun _ free => absurd free (by decide)⟩⟩
    · simp only [hge, ↓reduceIte]
      let base := partialAck
      obtain ⟨rto, hrto⟩ := rto_ms_total iR iM eR eM base
      set at_ := core.num.U64.saturating_add self1.now rto
      have rtoLe : rto.val ≤ self1.incarnation.rtt.rto.val := by
        have same : rto = connRtoU64 base := by
          have values := hrto.symm.trans (TcpLayerTopCloseSpec.rto_ms_spec iR iM eR eM base)
          simpa only [Result.ok.injEq] using values
        rw [same]
        unfold connRtoU64
        split
        · rename_i large
          have bound : (UScalar.cast .U128 seq.FAR).val < self1.incarnation.rtt.rto.val := large
          have castFar : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by rfl
          rw [castFar] at bound
          omega
        · rw [UScalar.cast_val_eq]
          exact Nat.mod_le _ _
      have armed : at_ ≠ seq.FAR ∨
          seq.FAR.val ≤ self1.now.val + max 1000 self1.incarnation.rtt.rto.val := by
        by_cases finite : at_ ≠ seq.FAR
        · exact Or.inl finite
        · have far : at_ = seq.FAR := Classical.not_not.mp finite
          have bound := Nat.min_le_right (UScalar.max .U64) (self1.now.val + rto.val)
          rw [← core.num.U64.saturating_add_val_eq] at bound
          change at_.val ≤ self1.now.val + rto.val at bound
          rw [far] at bound
          have rtoBound := Nat.le_max_right 1000 self1.incarnation.rtt.rto.val
          exact Or.inr (by omega)
      have hs2 : ∃ (tm : conn.Timers),
          (if (self1.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 then conn.Conn.set_retransmit iR iM eR eM base at_
           else if self1.incarnation.ecn.timer_hold then
             if (self1.incarnation.timers.retransmit = seq.FAR) && (¬ self1.incarnation.ecn.timer_hold) then conn.Conn.set_retransmit iR iM eR eM base at_
             else if at_ > self1.incarnation.timers.retransmit then conn.Conn.set_retransmit iR iM eR eM base at_
             else ok base
           else conn.Conn.set_retransmit iR iM eR eM base at_) = ok { base with incarnation.timers := tm } ∧
          tm.ack = self1.incarnation.timers.ack ∧ tm.time_wait = self1.incarnation.timers.time_wait ∧
          tm.persist = self1.incarnation.timers.persist ∧ tm.idle = self1.incarnation.timers.idle ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = self1.incarnation.timers) ∧
          (tm.retransmit ≠ seq.FAR ∨
            seq.FAR.val ≤ self1.now.val + max 1000 self1.incarnation.rtt.rto.val ∨
            (self1.incarnation.ecn.timer_hold = true ∧
              tm.retransmit = self1.incarnation.timers.retransmit)) ∧
          at_.val ≤ tm.retransmit.val := by
        obtain ⟨tm, hsr, hre, ha, htw, hp, hi, hw⟩ := set_retransmit_total iR iM eR eM base at_
        have atLe : at_.val ≤ tm.retransmit.val := Nat.le_of_eq (congrArg UScalar.val hre.symm)
        have hw' : tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) := by
          rw [hre, ha, htw, hp, hi]; exact hw
        have timerArmed : tm.retransmit ≠ seq.FAR ∨
            seq.FAR.val ≤ self1.now.val + max 1000 self1.incarnation.rtt.rto.val := by
          rw [hre]
          exact armed
        by_cases hrx : (self1.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8
        · exact ⟨tm, by simp [hrx, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed.imp id Or.inl, atLe⟩
        · cases hth : self1.incarnation.ecn.timer_hold with
          | false => exact ⟨tm, by simp [hrx, hth, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed.imp id Or.inl, atLe⟩
          | true =>
            by_cases hgt : at_ > self1.incarnation.timers.retransmit
            · exact ⟨tm, by simp [hrx, hth, hgt, hsr], ha, htw, hp, hi, Or.inl hw', timerArmed.imp id Or.inl, atLe⟩
            · exact ⟨self1.incarnation.timers, by simp [hrx, hth, hgt]; rfl,
                rfl, rfl, rfl, rfl, Or.inr rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), Nat.le_of_not_gt hgt⟩
      obtain ⟨tm, hs2_ok, ha, htw, hp, hi, hw, timerArmed, atLe⟩ := hs2
      have sameRto : rto = connRtoU64 self1 := by
        have values := hrto.symm.trans (TcpLayerTopCloseSpec.rto_ms_spec iR iM eR eM base)
        simpa only [Result.ok.injEq, connRtoU64, base] using values
      have deadlineLe : (core.num.U64.saturating_add self1.now (connRtoU64 self1)).val ≤
          tm.retransmit.val := by
        rw [← sameRto]; exact atLe
      have hidle : ∃ b : Bool, alive.Conn.idle_on iR iM eR eM { base with incarnation.timers := tm } = ok b := by
        unfold alive.Conn.idle_on
        cases self1.incarnation.idle <;> exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hidle
      dsimp only [base] at hrto hs2_ok hb
      cases b with
      | false =>
        refine ⟨{ base with changed := true, incarnation.timers := tm }, ?_,
          tm, base.incarnation.retrans, self1.incarnation.outstanding_since,
          (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi, hw, rfl, rfl, rfl, (fun h => by cases h), ⟨fun _ => timerArmed, fun full _ _ => (hge (by rw [full])).elim,
            Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl deadlineLe),
            fun _ => ⟨rfl, rfl, rfl, fun hon => by unfold alive.Conn.idle_on at hb; simp [partialAck, hon] at hb⟩,
            fun full _ => (hge (by rw [full])).elim⟩⟩
        rw [hrto, bind_ok]
        simp only [lift, bind_ok]
        rw [hs2_ok, bind_ok, hb, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      | true =>
        refine ⟨{ base with changed := true, incarnation.timers := tm, incarnation.outstanding_since := self1.now }, ?_,
          tm, base.incarnation.retrans, self1.now,
          (by simp only [tailCold, hge, ↓reduceIte]; rfl), ha, htw, hp, hi, hw, rfl, rfl, rfl, (fun h => by cases h), ⟨fun _ => timerArmed, fun full _ _ => (hge (by rw [full])).elim,
            Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inr (Or.inl deadlineLe),
            fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun full _ => (hge (by rw [full])).elim⟩⟩
        rw [hrto, bind_ok]
        simp only [lift, bind_ok]
        rw [hs2_ok, bind_ok, hb, bind_ok]
        simp only [↓reduceIte]
        rfl
  obtain ⟨c', htail_ok, tm, ret, os, hc'_eq, ha, htw, hp, hi, hw_or,
    hr2s, hps, hnao, hr1a, timerArmed, timerTail, t_us, t_ps, t_os, t_rt, t_part, t_far⟩ := htail
  have hcms' : ColdMaskSound c' := by
    rw [hc'_eq]
    exact coldMaskSound_of_fields h_cms1 rfl rfl rfl rfl coldActive coldLoss id id rfl rfl rfl rfl rfl rfl hr1a rfl rfl
  have hrun_all : arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' := by
    unfold arrive.Conn.advance_una_inner
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.send.fin, fin_at))).trans ?_
    · dsimp only [fin_at]; cases c.incarnation.send.fin <;> rfl
    simp only [bind_ok, uncurry_apply_pair, hiss1, hts, hte, hacked, lift, hbuf_ok, hnxt_m, hedge_ok,
      hcm0_guard]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self1)).trans ?_
    · cases hcold : ((c.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) != 0#u8) || ece_block with
      | true =>
        simp only [↓reduceIte]
        exact hs1_t hcold
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rtt', ka, cg, hsamp, hnf, hcg, hself1_eq⟩ := hs1_f hcold
        rw [hsamp, bind_ok]
        refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.congestion.recovery, false))).trans ?_
        · cases hrc : c.incarnation.congestion.recovery with
          | Fast => exact absurd hrc hnf
          | None | Timeout => rfl
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        change Std.bind (congestion.open_ack { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } acked c.incarnation.send.una c.incarnation.send.max) _ = _
        rw [hcg, bind_ok, hself1_eq]
    rw [bind_ok]
    simp only [lift, bind_ok] at htail_ok
    simpa only [fullAck, partialAck, lift, bind_ok] using htail_ok
  have partialStall (partialAck : ack.val < c.send.max.val) :
      c'.retrans.una_since = c.now ∧ c'.retrans.retransmissions = 0#u8 := by
    obtain ⟨time, count, _, _⟩ := t_part (by rw [hs1_max]; exact partialAck)
    rw [hc'_eq]
    exact ⟨time.trans h_now, count⟩
  refine ⟨c', ⟨by rw [hc'_eq]; exact recover, by rw [hc'_eq]; exact mss1, partialStall⟩, ⟨hrun_all,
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
    by rw [hc'_eq]; simpa only [h_buffer] using hwf_r, by rw [hc'_eq]; simpa only [h_buffer] using hcap_r,
    by rw [hc'_eq]; simpa only [h_buffer] using hlen_r, by rw [hc'_eq]; simpa only [h_buffer] using hbyte_r,
    by rw [hc'_eq]; exact h_rcv,
    by rw [hc'_eq]; exact h_wf1, by rw [hc'_eq]; exact h_bd1, by rw [hc'_eq]; exact h_rcfg,
    by rw [hc'_eq]; exact h_op, by rw [hc'_eq]; exact h_isn,
    by rw [hc'_eq]; exact h_pu, by rw [hc'_eq]; exact h_pa,
    by rw [hc'_eq]; exact h_bnd, by rw [hc'_eq]; exact h_rst,
    by rw [hc'_eq]; exact h_kam, by rw [hc'_eq]; exact h_utm,
    by rw [hc'_eq]; exact h_lh, by rw [hc'_eq]; exact h_kaf,
    by rw [hc'_eq]; exact h_kaa, by rw [hc'_eq]; exact h_uta,
    by rw [hc'_eq]; exact h_se, by rw [hc'_eq]; exact h_gen,
    by rw [hc'_eq]; exact h_settings, by rw [hc'_eq]; exact h_r2m, by rw [hc'_eq, hr2s, h_r2sm],
    by rw [hc'_eq, hps, h_ps], by rw [hc'_eq, hnao, h_nao],
    by rw [hc'_eq]; exact h_tos, by rw [hc'_eq]; exact h_hl, by rw [hc'_eq]; exact h_rep,
    by rw [hc'_eq]; exact h_ch, by rw [hc'_eq]; exact h_ecn, by rw [hc'_eq]; exact h_rcold,
    by rw [hc'_eq]; exact h_alg, by rw [hc'_eq]; exact h_ots,
    by rw [hc'_eq]; exact h_ftw, by rw [hc'_eq]; exact h_twf, by rw [hc'_eq]; exact h_sact,
    by rw [hc'_eq]; exact h_sk1, by rw [hc'_eq]; exact h_skcap1,
    by rw [hc'_eq]; exact coldUrgent.trans h_scu, by rw [hc'_eq]; exact coldRxt.trans h_scr, by rw [hc'_eq]; exact coldMss.trans h_scpm,
    by rw [hc'_eq]; exact coldBytesAt.trans h_sctba, by rw [hc'_eq]; exact coldBytes.trans h_sctb, by rw [hc'_eq]; exact coldOffset.trans h_scto,
    by rw [hc'_eq]; exact repair⟩, ?_⟩
  constructor
  · intro partialAck
    have armed := timerArmed (by rw [hs1_max]; exact partialAck)
    rw [hc'_eq]
    rw [← h_ecn, ← h_tm]
    exact armed
  · refine ⟨?_, ?_⟩
    · intro full cold hold
      have coldSelf : (self1.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
        intro zero
        have hrx := h_cms1.2 (by simp only [coldRx, h_ecn, hold, Bool.or_true, Bool.true_or])
        exact hrx (congrArg UScalar.val zero)
      have tail := timerTail (by rw [hs1_max]; exact full) coldSelf (by rw [h_ecn]; exact hold)
      rw [hc'_eq]
      simpa only [h_tm, connRtoU64] using tail
    · rw [hc'_eq]
      refine ⟨karnSeq, karnTime, karnActive, ?_, ?_, ?_, ?_, ?_⟩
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
          obtain ⟨u, _, r, o⟩ := t_part (by rw [hs1_max]; exact partialAck)
          exact ⟨u.trans h_now, r, fun hon => (o (h_id.trans hon)).trans h_now⟩
        · exact coldActive.trans s1_ua
      · intro synEdge
        exact ⟨c1, hvalid, rfl, synRtt synEdge, observed, rfl, rfl, rfl, rfl⟩
      · intro full free
        exact t_far (by rw [hs1_max]; exact full) (by rw [h_ecn]; exact free)
      · exact sackRun

/-- Advancing SND.UNA keeps the recovery point and resets the stall clock
and retransmission count when data remains outstanding. A full ACK without the
RFC 3168 hold stops the retransmission timer (arrive.rs `advance_una_inner`:
`set_retransmit(FAR)`). The SACK scoreboard is pruned below the new SND.UNA
(`advance_una_cold`: `prune_below(ack)`), or, on the hot path, kept and empty. -/
theorem advance_una_inner_keeps_recovery_point (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      row.congestion.recover = c.congestion.recover ∧
      (ack.val < c.send.max.val →
        row.retrans.una_since = c.now ∧ row.retrans.retransmissions = 0#u8) ∧
      row.congestion.mss = c.congestion.mss ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = false →
        row.incarnation.timers.retransmit = seq.FAR) ∧
      (assemble.Runs.prune_below eR eM c.sacked ack = ok row.sacked ∨
        (row.sacked = c.sacked ∧ c.sacked.len.val = 0)) := by
  obtain ⟨row, ⟨recover, mss, stall⟩, facts, _, _, _, _, _, _, _, _, stopped, pruned⟩ :=
    advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, recover, stall, mss, stopped, pruned⟩

theorem advance_una_inner_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    let finAt := match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val
    let ackedNat := min ack.val finAt - max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1)
    ∃ (c' : conn.Conn B E),
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok c' ∧
      c'.incarnation.state = c.incarnation.state ∧ c'.owes = c.owes ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.changed = true ∧
      c'.nagle = c.nagle ∧ c'.incarnation.idle = c.incarnation.idle ∧ c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
      c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧
      c'.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window ∧ c'.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window ∧
      c'.now = c.now ∧ c'.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧ c'.incarnation.last_send = c.incarnation.last_send ∧
      c'.ack_delay_ms = c.ack_delay_ms ∧ c'.incarnation.ends = c.incarnation.ends ∧
      c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧ c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧ c'.incarnation.agreed = c.incarnation.agreed ∧
      c'.incarnation.timers.ack = c.incarnation.timers.ack ∧ c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c'.incarnation.timers.persist = c.incarnation.timers.persist ∧ c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
      (c'.incarnation.timers.wake.val = min c'.incarnation.timers.retransmit.val
        (min c'.incarnation.timers.ack.val (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
       c'.incarnation.timers = c.incarnation.timers) ∧
      c'.incarnation.send.iss = c.incarnation.send.iss ∧ c'.incarnation.send.una = ack ∧
      c'.incarnation.send.next = (if c.incarnation.send.next < ack then ack else c.incarnation.send.next) ∧
      c'.incarnation.send.max = c.incarnation.send.max ∧ c'.incarnation.send.window = c.incarnation.send.window ∧
      c'.incarnation.send.wl1 = c.incarnation.send.wl1 ∧ c'.incarnation.send.wl2 = c.incarnation.send.wl2 ∧
      c'.incarnation.send.max_window = c.incarnation.send.max_window ∧ c'.incarnation.send.fin = c.incarnation.send.fin ∧
      RingWf lwB c'.send_buffer ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      c'.send_buffer.len.val = c.send_buffer.len.val - ackedNat ∧
      (∀ k, k < c'.send_buffer.len.val →
        ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer (ackedNat + k)) ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config ∧
      c'.incarnation.opened = c.incarnation.opened ∧ c'.incarnation.isn = c.incarnation.isn ∧
      c'.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧ c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
      c'.bound = c.bound ∧ c'.reset = c.reset ∧
      c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
      c'.incarnation.last_heard = c.incarnation.last_heard ∧ c'.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
      c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧ c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      c'.incarnation.soft_error = c.incarnation.soft_error ∧ c'.generation = c.generation ∧
      c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
      c'.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms ∧
      c'.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
      c'.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed ∧
      c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.reports = c.reports ∧
      c'.incarnation.challenge = c.incarnation.challenge ∧ c'.incarnation.ecn = c.incarnation.ecn ∧ c'.incarnation.recv_cold = c.incarnation.recv_cold ∧
      c'.settings.algorithm = c.settings.algorithm ∧ c'.offer_timestamps = c.offer_timestamps ∧
      c'.reopen.from_tw = false ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      c'.reopen.saved.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) ∧
      TcpLayerSackInv.RunsInv lwE c'.sacked ack.val c.incarnation.send.max.val ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent ∧
      c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧ c'.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      c'.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      c'.congestion.repair = c.congestion.repair := by
  obtain ⟨row, -, facts, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts⟩

/-- A partial ACK retains a finite retransmission timer or allocates its actual post-sample RTO. -/
theorem advance_una_inner_retransmit_armed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack.val < c.incarnation.send.max.val → row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.incarnation.rtt.rto.val ∨
        (row.incarnation.ecn.timer_hold = true ∧ c.incarnation.ecn.timer_hold = true ∧
          row.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) := by
  obtain ⟨row, -, facts, armed, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  have run := facts.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sameEcn, _⟩ := facts
  have held : row.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold :=
    congrArg conn.EcnState.timer_hold sameEcn
  exact ⟨row, run, fun partialAck => (armed partialAck).imp_right fun rest =>
    rest.imp_right fun ⟨state, timer⟩ => ⟨held.trans state, state, timer⟩⟩

/-- Full advancing ACKs expose exact retention or their actual post-update timer allocation. -/
theorem advance_una_inner_full_ack_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = true →
        (row.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
          (core.num.U64.saturating_add row.now (connRtoU64 row)).val ≤ row.incarnation.timers.retransmit.val) ∨
        row.incarnation.timers.retransmit = core.num.U64.saturating_add row.now (connRtoU64 row)) := by
  obtain ⟨row, -, facts, _, tail, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  refine ⟨row, facts.1, ?_⟩
  intro full hold
  have cold : (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
    intro zero
    have hrx := hcms.2 (by simp only [coldRx, hold, Bool.or_true, Bool.true_or])
    exact hrx (congrArg UScalar.val zero)
  exact tail full cold hold

/-- A full advancing ECE ACK with the hold active retains a timer at
least as late as its actual post-sample timeout allocation. -/
theorem advance_una_inner_full_ack_ece_deadline (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps true = ok row ∧
      (ack = c.incarnation.send.max → c.incarnation.ecn.timer_hold = true →
        (core.num.U64.saturating_add row.now (connRtoU64 row)).val ≤ row.incarnation.timers.retransmit.val) := by
  obtain ⟨row, run, timer⟩ := advance_una_inner_full_ack_timer iR iM eR eM lwB lwE c ack stamps true
    hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  refine ⟨row, run, ?_⟩
  intro full hold
  have result := timer full hold
  rcases result with ⟨_, bound⟩ | allocated
  · exact bound
  · rw [allocated]


/-- An advancing ACK can keep only a previously active Karn marker beyond its edge. -/
theorem advance_una_inner_retransmit_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (ack.val < c.incarnation.send.max.val → row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.incarnation.rtt.rto.val ∨
        (row.incarnation.ecn.timer_hold = true ∧ c.incarnation.ecn.timer_hold = true ∧
          row.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) ∧
      row.incarnation.karn.seq = c.incarnation.karn.seq ∧ row.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
      (row.incarnation.karn.active = true → c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off) ∧
      (c.incarnation.send.iss.val < c.incarnation.send.una.val →
        AckRttObservation iR iM eR eM c stamps ack row.incarnation.rtt hvalid) ∧
      (row.ecn.timer_hold = true → row.timers.retransmit = seq.FAR →
        (c.ecn.timer_hold = true ∧ c.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) := by
  obtain ⟨row, -, facts, armed, full, k1, k2, k3, k4, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  have run := facts.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sameEcn, _⟩ := facts
  have held : row.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold :=
    congrArg conn.EcnState.timer_hold sameEcn
  refine ⟨row, run, (fun partialAck => (armed partialAck).imp_right fun rest =>
    rest.imp_right fun ⟨state, timer⟩ => ⟨held.trans state, state, timer⟩), k1, k2, k3.mp, k4, ?_⟩
  intro hold far
  have before := held.symm.trans hold
  by_cases whole : ack = c.send.max
  · have cold : (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
      intro zero
      have hrx := hcms.2 (by simp only [coldRx, before, Bool.or_true, Bool.true_or])
      exact hrx (congrArg UScalar.val zero)
    rcases full whole cold before with ⟨kept, _⟩ | allocated
    · exact Or.inl ⟨before, kept.symm.trans far⟩
    · right
      have sat := congrArg UScalar.val (allocated.symm.trans far)
      rw [core.num.U64.saturating_add_val_eq,
        TcpLayerTopCloseArriveSpec.connRtoU64_val_far] at sat
      have bound := Nat.min_le_right (UScalar.max .U64)
        (row.now.val + min row.rtt.rto.val seq.FAR.val)
      rw [sat] at bound
      omega
  · have partialAck : ack.val < c.send.max.val := by
      have different : ack.val ≠ c.send.max.val := fun equal => whole (UScalar.eq_of_val_eq equal)
      exact Nat.lt_of_le_of_ne (show ack.val ≤ c.send.max.val from hack_le) different
    rcases (armed partialAck).resolve_left (fun finite => finite far) with allocated | ⟨oldHold, kept⟩
    · exact Or.inr allocated
    · exact Or.inl ⟨oldHold, kept.symm.trans far⟩

/-- An advancing ACK keeps an active Karn marker it does not cover, with Timestamps off
(RFC 6298 section 3: the timed segment is not yet acknowledged, so no sample is taken). -/
theorem advance_una_inner_karn_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (c.incarnation.agreed.stamps = .Off → c.incarnation.karn.active = true →
        ack.val < c.incarnation.karn.seq.val → row.incarnation.karn.active = true) := by
  obtain ⟨row, -, facts, _, _, _, _, active, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, fun off wasActive beyond => active.mpr ⟨wasActive, beyond, off⟩⟩

/-- The ACK that acknowledges our SYN (SND.UNA = ISS before it, RFC 6298 sections 2.1 to 2.5
and 5.7): `left_handshake_edge` first ends the handshake's RTT state (`begin_data`: the RTO
is 3 s when the SYN timed out, else as it was), then the ACK's RTT sample, if any, is
observed on that row `x` (`AckRttObservation`, which leaves the RTO of `x` when there is
no sample). -/
theorem advance_una_inner_syn_observation (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      (c.incarnation.send.una = c.incarnation.send.iss →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x stamps ack row.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) := by
  obtain ⟨row, -, facts, _, _, _, _, _, _, _, syn, -⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
      hcms hsend_buf hsacked _hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound hacked_usize
  exact ⟨row, facts.1, syn⟩

/-- The RTO after `begin_data` stays in a range `[1000, 60000]` ms the RTO was in (RFC 6298
section 5.7: 3 s once data begins after a timed-out SYN). -/
theorem begin_data_rto_range {t t' : fictionet_core.rtt.Tcp}
    (run : fictionet_core.rtt.Tcp.begin_data t = ok t')
    (floor : 1000 ≤ t.rto.val) (cap : t.rto.val ≤ 60000) :
    1000 ≤ t'.rto.val ∧ t'.rto.val ≤ 60000 := by
  unfold fictionet_core.rtt.Tcp.begin_data at run
  split at run
  · obtain rfl := TcpLayerArrive.ok_inj run.symm
    exact ⟨show 1000 ≤ (3000#u128 : U128).val by decide,
      show (3000#u128 : U128).val ≤ 60000 by decide⟩
  · obtain rfl := TcpLayerArrive.ok_inj run.symm
    exact ⟨floor, cap⟩

/-- The retransmission clocks an advancing ACK leaves (`AdvanceUnaTimers`). -/
theorem advance_una_inner_timer_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (_hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_lt : c.incarnation.send.una.val < ack.val) (hack_le : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hacked_usize :
      min ack.val (match c.incarnation.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ row : conn.Conn B E,
      arrive.Conn.advance_una_inner iR iM eR eM c ack stamps ece_block = ok row ∧
      AdvanceUnaTimers c row ack ece_block := by
  obtain ⟨row, -, facts, _, _, _, _, _, _, timers, _⟩ := advance_una_inner_total_with_timer iR iM eR eM lwB lwE c ack stamps ece_block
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
  c.incarnation.has_rx_ack_window = true ∧ c.incarnation.last_rx_ack_window = window ∧
    DupFirstGuard c.incarnation.congestion c.incarnation.send.una

/-- The repeated-loss cap guard in `duplicate` (with `was_fast` false): SND.UNA
inside the previous loss episode `[prev_loss_start, prev_loss_end)`. -/
def PrevLossCap (c : conn.Conn B E) : Bool :=
  ((c.incarnation.send_cold.prev_loss_end != 0#u64) && (c.incarnation.send.una >= c.incarnation.send_cold.prev_loss_start)) &&
    (c.incarnation.send.una < c.incarnation.send_cold.prev_loss_end)

/-- The repeated-loss cap decreases the previous congestion values, apart
from their segment floors, and retains the algorithm's cap. -/
def PreviousLossCapOutcome (c : conn.Conn B E) (cg : congestion.Congestion) : Prop :=
  cg.cwnd.val ≤ max (c.incarnation.congestion.cwnd.val - 1) cg.mss.val ∧
  cg.ssthresh.val ≤ max (c.incarnation.congestion.ssthresh.val - 1) (2 * cg.mss.val) ∧
  cg.cwnd.val ≤ (if isCubic c.settings.algorithm then cg.ssthresh.val
    else max (c.incarnation.congestion.cwnd.val / 2) cg.mss.val)

private theorem cap_successive_loss_total (row : conn.Conn B E) (previous : congestion.Congestion)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ (window threshold : U64),
      arrive.Conn.cap_successive_loss iR iM eR eM row row.incarnation.send.una
        previous.cwnd previous.ssthresh = ok { row with
          incarnation.congestion.cwnd := window, incarnation.congestion.ssthresh := threshold } ∧
      (PrevLossCap row = false →
        window = row.incarnation.congestion.cwnd ∧ threshold = row.incarnation.congestion.ssthresh) ∧
      threshold.val ≤ row.incarnation.congestion.ssthresh.val ∧
      (PrevLossCap row = true →
        threshold.val = min row.incarnation.congestion.ssthresh.val
          (max (previous.ssthresh.val - 1) (2 * row.incarnation.congestion.mss.val)) ∧
        window.val = min threshold.val (match row.settings.algorithm with
          | .Reno => max (previous.cwnd.val / 2) row.incarnation.congestion.mss.val
          | .Cubic => if previous.cwnd > row.incarnation.congestion.mss
            then previous.cwnd.val - 1 else previous.cwnd.val)) := by
  let cur := row.incarnation.congestion
  by_cases outside : (((row.incarnation.send_cold.prev_loss_end = 0#u64) ||
      (row.incarnation.send.una < row.incarnation.send_cold.prev_loss_start)) ||
      (row.incarnation.send.una >= row.incarnation.send_cold.prev_loss_end)) = true
  · have off : PrevLossCap row = false := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at outside
      rcases outside with (empty | before) | after
      · simp [PrevLossCap, empty]
      · have notInside : ¬ row.incarnation.send_cold.prev_loss_start ≤ row.incarnation.send.una :=
          not_le.mpr before
        simp [PrevLossCap, notInside]
      · have notInside : ¬ row.incarnation.send.una < row.incarnation.send_cold.prev_loss_end :=
          not_lt.mpr after
        simp [PrevLossCap, notInside]
    refine ⟨cur.cwnd, cur.ssthresh, ?_, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, ?_⟩
    · simp only [arrive.Conn.cap_successive_loss, outside, ↓reduceIte]
      rfl
    · simp [off]
  · have on : PrevLossCap row = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at outside
      have ⟨⟨live, afterStart⟩, beforeEnd⟩ := outside
      have start := le_of_not_gt afterStart
      have finish := lt_of_not_ge beforeEnd
      simp [PrevLossCap, live, start, finish]
    obtain ⟨less, lessRun, lessValue⟩ := seq_sub0_spec previous.ssthresh 1#u64
    have hmss : cur.mss.val ≤ 65535 := mssBound
    obtain ⟨floor, floorRun, floorValue⟩ := ok_of_spec
      (UScalar.mul_spec (x := 2#u64) (y := cur.mss) (by
        rw [u64_max_eq]; change 2 * cur.mss.val ≤ _; omega))
    obtain ⟨limit, limitRun, limitValue⟩ := seq_max64_total less floor
    obtain ⟨th, thRun, thValue⟩ := seq_min64_total cur.ssthresh limit
    have tv : th.val = min cur.ssthresh.val (max (previous.ssthresh.val - 1) (2 * cur.mss.val)) := by
      rw [thValue, limitValue, lessValue, floorValue]; rfl
    have bound : th.val ≤ cur.ssthresh.val := by rw [thValue]; exact Nat.min_le_left _ _
    have choose : ∃ cap : U64,
        (match row.settings.algorithm with
          | .Reno => do
              let half ← previous.cwnd / 2#u64
              let upper ← seq.max64 half cur.mss
              ok (congestion.Algorithm.Reno, upper)
          | .Cubic => do
              let upper ← if previous.cwnd > cur.mss then previous.cwnd - 1#u64 else ok previous.cwnd
              ok (congestion.Algorithm.Cubic, upper)) = ok (row.settings.algorithm, cap) ∧
        cap.val = (match row.settings.algorithm with
          | .Reno => max (previous.cwnd.val / 2) cur.mss.val
          | .Cubic => if previous.cwnd > cur.mss then previous.cwnd.val - 1 else previous.cwnd.val) := by
      cases algorithm : row.settings.algorithm with
      | Reno =>
        obtain ⟨half, halfRun, halfValue⟩ := UScalar.div_spec (x := previous.cwnd) (y := 2#u64) (by decide)
        obtain ⟨cap, capRun, capValue⟩ := seq_max64_total half cur.mss
        refine ⟨cap, by simp only [halfRun, capRun, bind_ok], ?_⟩
        rw [capValue, halfValue]; rfl
      | Cubic =>
        by_cases above : previous.cwnd > cur.mss
        · have positive : cur.mss.val < previous.cwnd.val := above
          obtain ⟨cap, capRun, capValue, _⟩ := ok_of_spec
            (UScalar.sub_spec (x := previous.cwnd) (y := 1#u64) (by change 1 ≤ _; omega))
          exact ⟨cap, by simp only [above, ↓reduceIte, capRun, bind_ok],
            by simpa only [above, ↓reduceIte, show (1#u64).val = 1 from rfl] using capValue⟩
        · exact ⟨previous.cwnd, by simp only [above, ↓reduceIte, bind_ok], by simp only [above, ↓reduceIte]⟩
    obtain ⟨cap, capRun, capValue⟩ := choose
    obtain ⟨wnd, wndRun, wndValue⟩ := seq_min64_total th cap
    refine ⟨wnd, th, ?_, by simp [on], bound, fun _ => ⟨tv, wndValue.trans (congrArg (min th.val) capValue)⟩⟩
    unfold arrive.Conn.cap_successive_loss
    have inactive : ¬ (((row.incarnation.send_cold.prev_loss_end = 0#u64) ||
        (row.incarnation.send.una < row.incarnation.send_cold.prev_loss_start)) ||
        (row.incarnation.send.una >= row.incarnation.send_cold.prev_loss_end)) = true := outside
    dsimp only [cur] at capRun floorRun thRun
    simp only [inactive, Bool.false_eq_true, ↓reduceIte, lessRun, bind_ok, floorRun, limitRun, thRun]
    refine (congrArg (fun x => Std.bind x _) capRun).trans ?_
    simp only [bind_ok, uncurry_apply_pair, wndRun]

/-- The additional SACK pass can enter recovery once the scoreboard marks the first segment lost. -/
theorem enter_sack_recovery_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (ece ended : Bool) (maskSound : ColdMaskSound row)
    (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.incarnation.send.una.val)
    (ceiling : row.incarnation.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic) :
    ∃ (next : conn.Conn B E) (edge : U64),
      assemble.Runs.lost_edge eR eM row.sacked row.incarnation.congestion.mss = ok edge ∧
      arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next ∧
      next = { row with
        incarnation.congestion := next.incarnation.congestion,
        incarnation.cc := next.incarnation.cc, incarnation.send_cold := next.incarnation.send_cold,
        incarnation.cold_mask := next.incarnation.cold_mask, incarnation.resend := next.incarnation.resend,
        incarnation.ecn := next.incarnation.ecn, recovery_exit := next.recovery_exit } ∧
      next.ecn.enabled = row.ecn.enabled ∧ next.ecn.ece_owed = row.ecn.ece_owed ∧
      next.ecn.timer_hold = row.ecn.timer_hold ∧
      CongestionWf next.incarnation.congestion next.incarnation.cc.cubic ∧ ColdMaskSound next ∧
      (next.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      next.congestion.repair = row.congestion.repair ∧
      (let before := row.incarnation
       let after := next.incarnation
       let stops := before.congestion.recovery ≠ .None ∨ before.send.una.val - 1 < before.congestion.recover.val ∨
         before.send.max.val ≤ before.send.una.val ∨ edge.val ≤ before.send.una.val
       (stops → next = row) ∧ (¬ stops →
         after.congestion.recovery = .Fast ∧ after.resend = .First ∧
         after.congestion.recover.val = before.send.max.val - 1 ∧
         after.send_cold.loss_flight.val = before.send.max.val - before.send.una.val ∧
         after.congestion.mss = before.congestion.mss ∧ after.send_cold.sack_resent = 0#u64 ∧
         after.send_cold.ep_seg_sent = 0#u64 ∧
         after.congestion.ssthresh.val ≤ lossThresholdFor (isCubic row.settings.algorithm)
           (before.send.max.val - before.send.una.val - before.send_cold.limited_sent.val)
           before.congestion.mss.val ∧
         (1 < after.send_cold.ep_seg_budget.val →
           0 < before.send_cold.largest_flight_segment.val ∧
           after.send_cold.ep_seg_budget.val ≤ max ((((before.send.max.val - before.send.una.val) -
             (recoverySynLen row before.send.una before.send.max +
               recoveryFinLen row before.send.una before.send.max) +
             before.send_cold.largest_flight_segment.val - 1) /
               before.send_cold.largest_flight_segment.val) / 2) 1) ∧
         after.send_cold.urgent = before.send_cold.urgent ∧
         after.send_cold.urgent_active = before.send_cold.urgent_active ∧
         after.send_cold.path_mss = before.send_cold.path_mss ∧
         after.send_cold.ts_bytes_at = before.send_cold.ts_bytes_at ∧
         after.send_cold.ts_bytes = before.send_cold.ts_bytes ∧
         after.send_cold.ts_offset = before.send_cold.ts_offset ∧
         after.ecn = TcpLayerArrive.sackEntryEcn before.agreed.ecn before.ecn before.send.max)) := by
  let old := row.incarnation
  obtain ⟨edge, edgeRun, _⟩ := runs_lost_edge_total eR eM lwE row.sacked old.send.una.val old.send.max.val
    board ceiling old.congestion.mss congestionOk.1
  let stops := old.congestion.recovery ≠ .None ∨ old.send.una.val - 1 < old.congestion.recover.val ∨
    old.send.max.val ≤ old.send.una.val ∨ edge.val ≤ old.send.una.val
  by_cases stopped : stops
  · exact ⟨row, edge, edgeRun, enter_sack_recovery_no_change iR iM eR eM row ece ended edge edgeRun stopped,
      rfl, rfl, rfl, rfl, congestionOk, maskSound, rfl, rfl, fun _ => rfl,
      fun entered => (entered stopped).elim⟩
  have tests : old.congestion.recovery = .None ∧
      old.congestion.recover.val ≤ old.send.una.val - 1 ∧
      old.send.una.val < old.send.max.val ∧ old.send.una.val < edge.val := by
    simpa only [stops, not_or, not_ne_iff, not_lt, not_le] using stopped
  obtain ⟨previous, previousRun, previousValue⟩ := seq_sub0_spec old.send.una 1#u64
  have afterLast : ¬ previous < old.congestion.recover := by
    change ¬ previous.val < _
    exact not_lt.mpr (by simpa [previousValue] using tests.2.1)
  obtain ⟨flight, flightRun, flightValue⟩ := seq_sub0_spec old.send.max old.send.una
  obtain ⟨dataFlight, dataRun, dataValue⟩ := seq_sub0_spec flight old.send_cold.limited_sent
  obtain ⟨recover, recoverRun, recoverValue⟩ := seq_sub0_spec old.send.max 1#u64
  have properFlight : congestion.flight old.send.una old.send.max = ok flight := flightRun
  have start : ∃ (cg : congestion.Congestion) (cc : conn.Cc),
      (match row.settings.algorithm with
        | .Reno => do
            let threshold ← congestion.loss_threshold dataFlight old.congestion.mss
            ok ({ old.congestion with recovery := .None, ssthresh := threshold }, old.cc)
        | .Cubic => do
            let (cg, cb) ← congestion.cubic_on_loss { old.congestion with recovery := .None }
              old.cc.cubic dataFlight
            ok (cg, ({ cubic := cb } : conn.Cc))) = ok (cg, cc) ∧
      cg.mss = old.congestion.mss ∧ cg.repair = old.congestion.repair ∧ cg.ssthresh.val =
        lossThresholdFor (isCubic row.settings.algorithm) dataFlight.val old.congestion.mss.val := by
    cases algorithm : row.settings.algorithm with
    | Reno =>
      obtain ⟨threshold, run, value⟩ := loss_threshold_total_spec dataFlight old.congestion.mss congestionOk.1
      exact ⟨{ old.congestion with recovery := .None, ssthresh := threshold }, old.cc,
        by simp only [run, bind_ok], rfl, rfl, by simpa [isCubic, lossThresholdFor, lossThreshold] using value⟩
    | Cubic =>
      obtain ⟨cg, cb, run, mss, _, _, repair, _, _, threshold, _⟩ := cubic_on_loss_total_spec
        { old.congestion with recovery := .None } old.cc.cubic dataFlight congestionOk.1
      exact ⟨cg, { cubic := cb }, by simp only [run, bind_ok, uncurry_apply_pair], mss, repair,
        by simpa [isCubic, lossThresholdFor, Nat.mul_comm 7] using threshold⟩
  obtain ⟨cg, cc, startRun, mss, repair, threshold⟩ := start
  have lowered : ∃ th0 : U64,
      (if ece then do
        let th0 ← seq.min64 cg.ssthresh old.congestion.ssthresh
        ok { cg with ssthresh := th0 }
       else ok cg) = ok { cg with ssthresh := th0 } ∧ th0.val ≤ cg.ssthresh.val := by
    cases ece
    · exact ⟨cg.ssthresh, rfl, Nat.le_refl _⟩
    · obtain ⟨t, tr, tv⟩ := seq_min64_total cg.ssthresh old.congestion.ssthresh
      exact ⟨t, by simp only [↓reduceIte, tr, bind_ok], by rw [tv]; exact Nat.min_le_left _ _⟩
  obtain ⟨th0, lowerRun, lowerBound⟩ := lowered
  let exitRec : Option conn.RecoveryExit :=
    if ended then some ⟨row.incarnation.congestion.cwnd, row.incarnation.congestion.ssthresh,
      row.incarnation.congestion.mss⟩ else row.recovery_exit
  have exitRun : (if ended then ok (some (⟨row.incarnation.congestion.cwnd,
      row.incarnation.congestion.ssthresh, row.incarnation.congestion.mss⟩ : conn.RecoveryExit))
      else ok row.recovery_exit) = ok exitRec := by
    simp only [exitRec]
    cases ended <;> rfl
  let entered := { row with
    incarnation.congestion := { cg with ssthresh := th0, cwnd := th0 }, incarnation.cc := cc,
    recovery_exit := exitRec }
  obtain ⟨window, th, cappedRun, _, cappedBound, _⟩ := cap_successive_loss_total iR iM eR eM entered
    old.congestion (by change cg.mss.val ≤ 65535; rw [mss]; exact congestionOk.1)
  let capped := { entered with incarnation.congestion.cwnd := window, incarnation.congestion.ssthresh := th }
  have clamped : ∃ window' : U64,
      (if ece then do
        let window' ← seq.min64 window old.congestion.cwnd
        ok { capped with incarnation.congestion.cwnd := window' }
       else ok capped) = ok { capped with incarnation.congestion.cwnd := window' } := by
    cases ece
    · exact ⟨window, rfl⟩
    · obtain ⟨w, wr, _⟩ := seq_min64_total window old.congestion.cwnd
      exact ⟨w, by simp only [↓reduceIte, wr, bind_ok]⟩
  obtain ⟨window', clampRun⟩ := clamped
  let adjusted := { capped with incarnation.congestion.cwnd := window' }
  let limited := (old.cold_mask &&& conn.COLD_LIMITED) != 0#u8
  let clearedMask := if limited then old.cold_mask &&& ~~~conn.COLD_LIMITED else old.cold_mask
  let clearedCold := if limited then { old.send_cold with limited_sent := 0#u64, limited_credit := 0#u8 }
    else old.send_cold
  let cleared := { adjusted with incarnation.cold_mask := clearedMask, incarnation.send_cold := clearedCold }
  have clearRun : conn.Conn.clear_limited_transmit iR iM eR eM adjusted = ok cleared := by
    unfold conn.Conn.clear_limited_transmit
    simp only [lift, bind_ok]
    change (if limited then _ else _) = _
    split <;> rename_i branch <;>
      simp only [cleared, clearedMask, clearedCold, branch, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have clearDeferred : clearedMask.val &&& conn.COLD_DEFERRED.val = old.cold_mask.val &&& conn.COLD_DEFERRED.val := by
    unfold clearedMask
    split
    · rw [UScalar.val_and, Nat.and_assoc]
      have separate : (~~~conn.COLD_LIMITED : U8).val &&& conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.val := by
        unfold conn.COLD_LIMITED conn.COLD_DEFERRED
        decide
      rw [separate]
    · rfl
  let recovering := { cleared with
    incarnation.congestion.recovery := .Fast,
    incarnation.congestion.recover := recover, incarnation.send_cold.loss_flight := flight,
    incarnation.send_cold.sack_resent := 0#u64 }
  obtain ⟨budget, budgetRun, budgetBound⟩ :=
    init_recovery_budget_value_spec iR iM eR eM recovering flight old.send.una old.send.max
  let budgeted := { recovering with
    incarnation.send_cold.ep_seg_budget := budget,
    incarnation.send_cold.ep_seg_sent := 0#u64, incarnation.send_cold.ep_partial := .NotYet }
  let accounted := { budgeted with
    incarnation.resend := .First,
    incarnation.ecn := TcpLayerArrive.sackEntryEcn budgeted.incarnation.agreed.ecn
      budgeted.incarnation.ecn old.send.max }
  obtain ⟨newMask, maskRun, deferred, sound⟩ := refresh_cold_mask_spec iR iM eR eM accounted
  let next := { accounted with incarnation.cold_mask := newMask }
  have ecnFields : next.ecn.enabled = row.ecn.enabled ∧ next.ecn.ece_owed = row.ecn.ece_owed ∧
      next.ecn.timer_hold = row.ecn.timer_hold := by
    change (TcpLayerArrive.sackEntryEcn old.agreed.ecn old.ecn old.send.max).enabled = old.ecn.enabled ∧
      (TcpLayerArrive.sackEntryEcn old.agreed.ecn old.ecn old.send.max).ece_owed = old.ecn.ece_owed ∧
      (TcpLayerArrive.sackEntryEcn old.agreed.ecn old.ecn old.send.max).timer_hold = old.ecn.timer_hold
    unfold TcpLayerArrive.sackEntryEcn
    split <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨next, edge, edgeRun, ?_, rfl, ecnFields.1, ecnFields.2.1, ecnFields.2.2,
    ?_, sound, deferred.trans clearDeferred, repair, ?_⟩
  · have nonempty : ¬ old.send.max ≤ old.send.una := not_le.mpr tests.2.2.1
    have lost : ¬ edge ≤ old.send.una := not_le.mpr tests.2.2.2
    unfold arrive.Conn.enter_sack_recovery
    simp only [show row.incarnation.congestion.recovery = .None from tests.1,
      bind_ok, uncurry_apply_pair, ↓reduceIte]
    rw [previousRun, bind_ok]
    dsimp only [old] at afterLast nonempty edgeRun lost properFlight dataRun startRun recoverRun budgetRun
    simp only [afterLast, Bool.false_eq_true, ↓reduceIte, nonempty, edgeRun, lost, exitRun, properFlight,
      bind_ok, dataRun]
    refine (congrArg (fun x => Std.bind x _) startRun).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) lowerRun).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _) cappedRun).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _) clampRun).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _) clearRun).trans ?_
    rw [bind_ok, recoverRun, bind_ok]
    refine (congrArg (fun x => Std.bind x _) budgetRun).trans ?_
    rw [bind_ok]
    exact (TcpLayerArrive.sack_entry_refresh iR iM eR eM budgeted old.send.max).trans maskRun
  · refine ⟨by change cg.mss.val ≤ 65535; rw [mss]; exact congestionOk.1, ?_, ?_⟩
    · change seq.CYCLE.val ≤ recover.val
      rw [recoverValue]
      change seq.CYCLE.val ≤ old.send.max.val - 1
      have strict := tests.2.2.1
      change seq.CYCLE.val ≤ old.send.una.val at floor
      omega
    · change recover.val < seq.LIMIT.val
      rw [recoverValue]
      change old.send.max.val - 1 < seq.LIMIT.val
      have strict := tests.2.2.1
      change old.send.max.val ≤ seq.LIMIT.val at ceiling
      omega
  · refine ⟨fun impossible => (stopped impossible).elim, fun _ => ?_⟩
    refine ⟨rfl, rfl, ?_, flightValue, mss, rfl, rfl, ?_, ?_, ?_⟩
    · change recover.val = old.send.max.val - 1
      rw [recoverValue]; rfl
    · change th.val ≤ _
      rw [← flightValue, ← dataValue, ← threshold]
      exact cappedBound.trans lowerBound
    · intro big
      obtain ⟨pos, bound⟩ := budgetBound big
      have keepL : recovering.incarnation.send_cold.largest_flight_segment =
          old.send_cold.largest_flight_segment := by
        change clearedCold.largest_flight_segment = old.send_cold.largest_flight_segment
        unfold clearedCold
        split <;> rfl
      rw [keepL] at pos
      rw [keepL, flightValue,
        recoverySynLen_congr (d := recovering) (c := row) rfl,
        recoveryFinLen_congr (d := recovering) (c := row) rfl] at bound
      exact ⟨pos, bound⟩
    · have h6 : clearedCold.urgent = old.send_cold.urgent ∧
          clearedCold.urgent_active = old.send_cold.urgent_active ∧
          clearedCold.path_mss = old.send_cold.path_mss ∧
          clearedCold.ts_bytes_at = old.send_cold.ts_bytes_at ∧
          clearedCold.ts_bytes = old.send_cold.ts_bytes ∧
          clearedCold.ts_offset = old.send_cold.ts_offset := by
        unfold clearedCold
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2, rfl⟩

/-- A successful native SACK check changes the row exactly when the recovery
point permits a new episode and the first outstanding octet is lost. -/
theorem enter_sack_recovery_outcome (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (uncovered : TcpProtoSpec.SackRecovery.sacked
      (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len) row.send.una.val = false)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next) :
    (next ≠ row ↔ row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧ row.send.una.val < row.send.max.val ∧
      TcpLayerScoreboard.isLostKept
        (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
        row.sacked.dropped.val row.congestion.mss.val row.send.una.val = true) ∧
    (next ≠ row → next.congestion.recovery = .Fast ∧ next.resend = .First) := by
  obtain ⟨out, edge, edgeRun, outRun, _, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at edgeRun
  have lost := (TcpLayerScoreboard.lost_edge_kept (lwE.view row.sacked.rows)
    row.sacked.len row.congestion.mss row.sacked.dropped edge edgeRun board.apart) row.send.una.val uncovered
  let stopsHere := row.congestion.recovery ≠ .None ∨
    row.send.una.val - 1 < row.congestion.recover.val ∨
    row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val
  have guard : ¬ stopsHere ↔ row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧ row.send.una.val < row.send.max.val ∧
      TcpLayerScoreboard.isLostKept
        (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
        row.sacked.dropped.val row.congestion.mss.val row.send.una.val = true := by
    simp only [stopsHere, not_or, not_ne_iff, not_lt, not_le, lost]
  refine ⟨?_, fun changed => ?_⟩
  · constructor
    · exact fun changed => guard.mp fun stop => changed (stops stop)
    · intro allowed eq
      have go := guard.mpr allowed
      have fast := (enters go).1
      rw [eq, allowed.1] at fast
      cases fast
  · have go : ¬ stopsHere := fun stop => changed (stops stop)
    exact ⟨(enters go).1, (enters go).2.1⟩

/-- A native entry into SACK recovery has loss evidence on the retained
scoreboard even when the first outstanding octet itself is SACKed. -/
theorem enter_sack_recovery_retained_loss (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next)
    (changed : next ≠ row) :
    row.congestion.recovery = .None ∧ row.congestion.recover.val ≤ row.send.una.val - 1 ∧
      row.send.una.val < row.send.max.val ∧ next.congestion.recovery = .Fast ∧
      next.resend = .First ∧ TcpProtoSpec.SackRecovery.isLost
        (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len)
        row.congestion.mss.val row.send.una.val = true ∧
      next.send = row.send ∧ next.congestion.recover.val + 1 = row.send.max.val ∧
      next.ecn = TcpLayerArrive.sackEntryEcn row.agreed.ecn row.ecn row.send.max := by
  obtain ⟨out, edge, edgeRun, outRun, shape, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  have allowed : ¬ (row.congestion.recovery ≠ .None ∨
      row.send.una.val - 1 < row.congestion.recover.val ∨
      row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val) :=
    fun blocked => changed (stops blocked)
  have conditions : row.congestion.recovery = .None ∧
      row.congestion.recover.val ≤ row.send.una.val - 1 ∧
      row.send.una.val < row.send.max.val ∧ row.send.una.val < edge.val := by
    simpa only [not_or, not_ne_iff, not_lt, not_le] using allowed
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at edgeRun
  have boundary : next.congestion.recover.val + 1 = row.send.max.val := by
    have recovery := (enters allowed).2.2.1
    change next.congestion.recover.val = row.send.max.val - 1 at recovery
    have positive := conditions.2.2.1
    omega
  exact ⟨conditions.1, conditions.2.1, conditions.2.2.1, (enters allowed).1,
    (enters allowed).2.1, TcpLayerScoreboard.lost_edge_implies_loss (lwE.view row.sacked.rows)
      row.sacked.len row.congestion.mss row.sacked.dropped edge edgeRun board.apart conditions.2.2.2,
    by rw [shape], boundary, (enters allowed).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **The episode budget of a SACK recovery entry** (RFC 6675 section 5 entering loss
recovery, RFC 5681 section 4.3 "half the number of outstanding segments"): when the native
SACK check enters recovery, a budget above one segment is at most half the row's data flight
(SND.MAX - SND.UNA without the SYN and FIN octets) in `largest_flight_segment` units, rounded
up, and `largest_flight_segment` is positive. Read from `enter_sack_recovery_total`. -/
theorem enter_sack_recovery_budget (lwE : PoolProofs.Lawful eR eM)
    {row next : conn.Conn B E} {ece ended : Bool}
    (mask : ColdMaskSound row) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (floor : seq.CYCLE.val ≤ row.send.una.val) (ceiling : row.send.max.val ≤ seq.LIMIT.val)
    (congestionOk : CongestionWf row.congestion row.cc.cubic)
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next)
    (changed : next ≠ row) :
    1 < next.send_cold.ep_seg_budget.val →
      0 < row.send_cold.largest_flight_segment.val ∧
      next.send_cold.ep_seg_budget.val ≤ max ((((row.send.max.val - row.send.una.val) -
        (recoverySynLen row row.send.una row.send.max +
          recoveryFinLen row row.send.una row.send.max) +
        row.send_cold.largest_flight_segment.val - 1) /
          row.send_cold.largest_flight_segment.val) / 2) 1 := by
  obtain ⟨out, edge, _, outRun, _, _, _, _, _, _, _, _, stops, enters⟩ :=
    enter_sack_recovery_total iR iM eR eM lwE row ece ended mask board floor ceiling congestionOk
  rw [run] at outRun
  have eq := TcpLayerArrive.ok_inj outRun
  subst out
  have allowed : ¬ (row.congestion.recovery ≠ .None ∨
      row.send.una.val - 1 < row.congestion.recover.val ∨
      row.send.max.val ≤ row.send.una.val ∨ edge.val ≤ row.send.una.val) :=
    fun blocked => changed (stops blocked)
  exact (enters allowed).2.2.2.2.2.2.2.2.1

private theorem limited_credit_total (mask credit : U8) (grant : Bool)
    (room : grant = true → credit < 2#u8) :
    ∃ mask' credit' : U8,
      (if grant then do
        let credit' ← credit + 1#u8
        let mask' ← lift (mask ||| conn.COLD_LIMITED)
        ok (mask', credit')
      else ok (mask, credit)) = ok (mask', credit') ∧
      (mask'.val &&& conn.COLD_TX.val) = (mask.val &&& conn.COLD_TX.val) ∧
      (mask'.val &&& conn.COLD_RX.val) = (mask.val &&& conn.COLD_RX.val) ∧
      (mask'.val &&& conn.COLD_DEFERRED.val) = (mask.val &&& conn.COLD_DEFERRED.val) := by
  cases grant
  · exact ⟨mask, credit, rfl, rfl, rfl, rfl⟩
  · have bound : credit.val < 2 := room rfl
    obtain ⟨next, added, _⟩ := ok_of_spec
      (UScalar.add_spec (x := credit) (y := 1#u8) (by
        have maxByte : UScalar.max .U8 = 255 := by
          rw [UScalar.max_def]
          simp [UScalarTy.numBits]
        rw [maxByte]
        change credit.val + 1 ≤ 255
        omega))
    have bit (k : Nat) (separate : (conn.COLD_LIMITED.val &&& k) = 0) :
        ((mask ||| conn.COLD_LIMITED).val &&& k) = (mask.val &&& k) := by
      rw [UScalar.val_or, Nat.and_or_distrib_right, separate, Nat.or_zero]
    refine ⟨mask ||| conn.COLD_LIMITED, next, by simp only [↓reduceIte, added, bind_ok, lift],
      bit _ ?_, bit _ ?_, bit _ ?_⟩
    · unfold conn.COLD_LIMITED conn.COLD_TX
      decide
    · unfold conn.COLD_LIMITED conn.COLD_RX
      decide
    · unfold conn.COLD_LIMITED conn.COLD_DEFERRED
      decide

/-- `clear_limited_transmit` changes only the mask's Limited Transmit bit and
the Limited Transmit counters. -/
private theorem clear_limited_transmit_total (x : conn.Conn B E) :
    ∃ (mask : U8) (cold : conn.SendCold),
      conn.Conn.clear_limited_transmit iR iM eR eM x =
        ok { x with incarnation.cold_mask := mask, incarnation.send_cold := cold } ∧
      (mask.val &&& conn.COLD_TX.val) = (x.incarnation.cold_mask.val &&& conn.COLD_TX.val) ∧
      (mask.val &&& conn.COLD_RX.val) = (x.incarnation.cold_mask.val &&& conn.COLD_RX.val) ∧
      (mask.val &&& conn.COLD_DEFERRED.val) =
        (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      cold = { x.incarnation.send_cold with
        limited_sent := cold.limited_sent, limited_credit := cold.limited_credit } := by
  unfold conn.Conn.clear_limited_transmit
  simp only [lift, bind_ok]
  split
  · let mask := x.incarnation.cold_mask &&& ~~~conn.COLD_LIMITED
    have bit (k : Nat) (separate : ((~~~conn.COLD_LIMITED : U8).val &&& k) = k) :
        (mask.val &&& k) = (x.incarnation.cold_mask.val &&& k) := by
      rw [show mask.val = x.incarnation.cold_mask.val &&& (~~~conn.COLD_LIMITED : U8).val by
        exact UScalar.val_and _ _, Nat.and_assoc, separate]
    refine ⟨mask, { x.incarnation.send_cold with limited_sent := 0#u64, limited_credit := 0#u8 },
      rfl, bit _ ?_, bit _ ?_, bit _ ?_, rfl⟩
    · unfold conn.COLD_LIMITED conn.COLD_TX
      decide
    · unfold conn.COLD_LIMITED conn.COLD_RX
      decide
    · unfold conn.COLD_LIMITED conn.COLD_DEFERRED
      decide
  · exact ⟨x.incarnation.cold_mask, x.incarnation.send_cold, rfl, rfl, rfl, rfl, rfl⟩

theorem duplicate_total_cap_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (window : U16) (ece_block newSack : Bool)
    (hcms : ColdMaskSound c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (huna_lo : seq.CYCLE.val ≤ c.incarnation.send.una.val)
    (huna_lt_max : c.incarnation.send.una.val < c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool)
      (ecn' : conn.EcnState) (sc : conn.SendCold) (cb : congestion.Cubic),
      arrive.Conn.duplicate iR iM eR eM c window ece_block newSack =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      ecn'.timer_hold = c.incarnation.ecn.timer_hold ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (DuplicateFirstGuard c window →
        rs = conn.Resend.First ∧ ka = false ∧
        sc.rxt = c.incarnation.send.una ∧ sc.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg.recovery = congestion.Recovery.Fast ∧ cg.recover.val = c.incarnation.send.max.val - 1 ∧
        cg.mss = c.incarnation.congestion.mss ∧
        cg.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cg.cwnd.val ≤ cg.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cg.cwnd.val = dupCwnd c.settings.algorithm cg.ssthresh.val c.incarnation.congestion.mss.val))) ∧
      (¬ DuplicateFirstGuard c window → ka = c.incarnation.karn.active) ∧
      (DuplicateFirstGuard c window → PrevLossCap c = true → PreviousLossCapOutcome c cg) ∧
      cg.repair = c.congestion.repair ∧
      (¬ DuplicateFirstGuard c window →
        cg.recover = c.congestion.recover ∧ cg.recovery = c.congestion.recovery) ∧
      cg.mss = c.congestion.mss := by
  let fast := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
  have recoveryCase :
      (match c.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (c.incarnation.congestion.recovery, fast) := by
    unfold fast
    cases c.incarnation.congestion.recovery <;> rfl
  have roundRun : ∃ segments : U64,
      (if fast then arrive.Conn.ep_round_check iR iM eR eM c false else ok c) =
        ok { c with incarnation.send_cold.ep_seg_sent := segments } := by
    cases isFast : fast
    · exact ⟨c.incarnation.send_cold.ep_seg_sent, rfl⟩
    · exact ep_round_check_total iR iM eR eM c false
  obtain ⟨segments, hround⟩ := roundRun
  let rounded := { c with incarnation.send_cold.ep_seg_sent := segments }
  have roundedSound : ColdMaskSound rounded :=
    coldMaskSound_of_fields hcms rfl rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl id rfl rfl
  by_cases hskip : (¬ c.incarnation.has_rx_ack_window) || (c.incarnation.last_rx_ack_window != window)
  · have notFirst : ¬ DuplicateFirstGuard c window := by
      intro guard
      simp [guard.1, guard.2.1] at hskip
    have hskipRounded : ((¬ rounded.incarnation.has_rx_ack_window) ||
        (rounded.incarnation.last_rx_ack_window != window)) = true := hskip
    have route : ∀ row,
        (do
          let (repair, sack) ← match rounded.incarnation.congestion.repair with
            | .Partial => ok (congestion.Repair.Partial, false)
            | .Sack => ok (congestion.Repair.Sack, true)
          let ready := { rounded with incarnation.congestion.repair := repair }
          if fast && sack then arrive.Conn.sack_recovery iR iM eR eM ready else ok ready) = ok row →
        arrive.Conn.duplicate iR iM eR eM c window ece_block newSack = ok row := by
      intro row continued
      unfold arrive.Conn.duplicate
      refine (congrArg (fun x => Std.bind x _) recoveryCase).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) hround).trans ?_
      rw [bind_ok]
      change (if ((¬ rounded.incarnation.has_rx_ack_window) ||
          (rounded.incarnation.last_rx_ack_window != window)) = true then _ else _) = _
      simp only [hskipRounded, ↓reduceIte]
      exact continued
    cases hrepair : c.incarnation.congestion.repair with
    | Partial =>
      exact ⟨rounded.incarnation.cold_mask, rounded.incarnation.resend, rounded.incarnation.congestion,
        rounded.incarnation.karn.active, rounded.incarnation.ecn, rounded.incarnation.send_cold,
        rounded.incarnation.cc.cubic, route _ (by simp [rounded, hrepair, bind_ok]; rw [← hrepair]), hwf, rfl, roundedSound,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => (notFirst h).elim, fun _ => rfl, fun h => (notFirst h).elim, hrepair, fun _ => ⟨rfl, rfl⟩, rfl⟩
    | Sack =>
      cases isFast : fast
      · exact ⟨rounded.incarnation.cold_mask, rounded.incarnation.resend, rounded.incarnation.congestion,
          rounded.incarnation.karn.active, rounded.incarnation.ecn, rounded.incarnation.send_cold,
          rounded.incarnation.cc.cubic, route _ (by simp [rounded, hrepair, isFast, bind_ok]; rw [← hrepair]), hwf, rfl, roundedSound,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun h => (notFirst h).elim, fun _ => rfl, fun h => (notFirst h).elim, hrepair, fun _ => ⟨rfl, rfl⟩, rfl⟩
      · obtain ⟨resend, cwnd, room, responded, _, _⟩ :=
          sack_recovery_total_spec iR iM eR eM lwE rounded hsacked (Nat.le_of_lt huna_lt_max) hmax_lim hwf
        let final : conn.Conn B E := { rounded with
          incarnation.resend := resend
          incarnation.congestion.cwnd := cwnd
          incarnation.send_cold.room := room
          incarnation.send_cold.sack_resent := 0#u64 }
        have sound : ColdMaskSound final :=
          coldMaskSound_of_fields roundedSound rfl rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl id rfl rfl
        exact ⟨final.incarnation.cold_mask, resend, final.incarnation.congestion,
          final.incarnation.karn.active, final.incarnation.ecn, final.incarnation.send_cold,
          final.incarnation.cc.cubic, route _ (by
            have repairEq : rounded.incarnation.congestion.repair = .Sack := hrepair
            simp only [repairEq, bind_ok, uncurry_apply_pair, isFast, Bool.and_self, ↓reduceIte]
            have ready : { rounded with incarnation.congestion.repair := .Sack } = rounded := by
              rw [← repairEq]
            rw [ready]
            exact responded),
          hwf, rfl, sound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun h => (notFirst h).elim, fun _ => rfl, fun h => (notFirst h).elim, hrepair, fun _ => ⟨rfl, rfl⟩, rfl⟩
  · have hsk : c.incarnation.has_rx_ack_window = true ∧ c.incarnation.last_rx_ack_window = window := by
      revert hskip
      cases c.incarnation.has_rx_ack_window <;> by_cases hw : c.incarnation.last_rx_ack_window = window <;> simp [hw]
    obtain ⟨fl, hfl, hflv⟩ := seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
    have hflight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl := by unfold congestion.flight; exact hfl
    set was_fast : Bool := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
    obtain ⟨limitedFlight, limitedRun, limitedValue⟩ :=
      seq_sub0_spec fl c.incarnation.send_cold.limited_sent
    let lossFlight :=
      if (!was_fast) && (c.incarnation.congestion.duplicate_acks = 2#u64) then limitedFlight else fl
    have lossInput :
        (if (!was_fast) && (c.incarnation.congestion.duplicate_acks = 2#u64) then do
          let bytes ← seq.sub0 fl c.incarnation.send_cold.limited_sent
          ok (rounded.incarnation.send_cold, bytes)
        else ok (rounded.incarnation.send_cold, fl)) = ok (rounded.incarnation.send_cold, lossFlight) := by
      unfold lossFlight
      split <;> simp [limitedRun, bind_ok]
    have firstLossValue (guard : DuplicateFirstGuard c window) :
        lossFlight.val =
          c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val := by
      have nonFast : was_fast = false := by
        dsimp only [was_fast]
        cases recovery : c.incarnation.congestion.recovery
        · rfl
        · exact (guard.2.2.1 recovery).elim
        · rfl
      have third : c.incarnation.congestion.duplicate_acks = 2#u64 :=
        UScalar.eq_of_val_eq guard.2.2.2.1
      simp only [lossFlight, nonFast, Bool.not_false, Bool.true_and, third,
        decide_true, ↓reduceIte, limitedValue, hflv]
    have hdup : ∃ (cg1 : congestion.Congestion) (cb1 : congestion.Cubic) (res1 : conn.Resend),
        (match c.settings.algorithm with
         | congestion.Algorithm.Reno => do
             let (c2, r1) ← congestion.duplicate_ack { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
               lossFlight c.incarnation.send.una c.incarnation.send.max
             ok (c2, c.incarnation.cc, r1)
         | congestion.Algorithm.Cubic => do
             let (c2, cb, r1) ← congestion.cubic_duplicate_ack { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
               c.incarnation.cc.cubic lossFlight c.incarnation.send.una c.incarnation.send.max
             ok (c2, ({ cubic := cb } : conn.Cc), r1)) =
        ok (cg1, ({ cubic := cb1 } : conn.Cc), res1) ∧
        CongestionWf cg1 cb1 ∧
        ((match cg1.recovery with | .Fast => true | _ => false) = true →
          res1 = conn.Resend.First ∨ was_fast = true) ∧
        (cg1.recovery = .Timeout → c.incarnation.congestion.recovery = .Timeout) ∧
        (res1 = conn.Resend.First ↔ DupFirstGuard c.incarnation.congestion c.incarnation.send.una) ∧
        cg1.mss = c.incarnation.congestion.mss ∧ cg1.repair = c.congestion.repair ∧
        (res1 = conn.Resend.First →
          cg1.recovery = .Fast ∧ cg1.recover.val = c.incarnation.send.max.val - 1 ∧
          cg1.mss = c.incarnation.congestion.mss ∧ cg1.repair = c.incarnation.congestion.repair ∧
          cg1.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm) lossFlight.val c.incarnation.congestion.mss.val ∧
          cg1.cwnd.val = dupCwnd c.settings.algorithm cg1.ssthresh.val c.incarnation.congestion.mss.val) ∧
        (res1 ≠ conn.Resend.First →
          cg1.recover = c.congestion.recover ∧ cg1.recovery = c.congestion.recovery) := by
      have e : ({ c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } : congestion.Congestion).mss =
          c.incarnation.congestion.mss := rfl
      have hrec_wf : ∀ r : U64,
          (r = c.incarnation.congestion.recover ∨ r.val = c.incarnation.send.max.val - 1) →
          seq.CYCLE.val ≤ r.val ∧ r.val < seq.LIMIT.val := by
        intro r hr
        rcases hr with rfl | hr
        · exact ⟨hwf.2.1, hwf.2.2⟩
        · omega
      cases halg : c.settings.algorithm with
      | Reno =>
        obtain ⟨cg1, res1, hd, hm1, hrec1, hrep1, hfast_raw, htimeout, hiff, hfirst, recoveryKept⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec
            { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } lossFlight c.incarnation.send.una c.incarnation.send.max hwf.1
        have hfast_imp : (match cg1.recovery with | .Fast => true | _ => false) = true →
            res1 = conn.Resend.First ∨ was_fast = true := by
          intro hrf
          have hrf' : cg1.recovery = congestion.Recovery.Fast := by
            cases h : cg1.recovery <;> simp [h] at hrf; rfl
          rcases hfast_raw hrf' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by dsimp only [was_fast]; rw [h2])
        exact ⟨cg1, c.incarnation.cc.cubic, res1, by simp only [hd, bind_ok, uncurry_apply_pair],
          ⟨by rw [hm1]; exact hwf.1, (hrec_wf _ hrec1).1, (hrec_wf _ hrec1).2⟩, hfast_imp, htimeout, hiff, hm1, hrep1,
          (fun h => by
            obtain ⟨a1, _, a3, a4, a5⟩ := hfirst h
            rw [e] at a4 a5
            refine ⟨a1, a3, hm1, hrep1, ?_, a5⟩
            rw [a4]; simp only [isCubic, lossThresholdFor, lossThreshold, Bool.false_eq_true, ↓reduceIte]), recoveryKept⟩
      | Cubic =>
        obtain ⟨cg1, cb1, res1, hd, hm1, hrec1, hrep1, hfast_raw, htimeout, hiff, hfirst, recoveryKept⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec
            { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } c.incarnation.cc.cubic lossFlight c.incarnation.send.una c.incarnation.send.max hwf.1
        have hfast_imp : (match cg1.recovery with | .Fast => true | _ => false) = true →
            res1 = conn.Resend.First ∨ was_fast = true := by
          intro hrf
          have hrf' : cg1.recovery = congestion.Recovery.Fast := by
            cases h : cg1.recovery <;> simp [h] at hrf; rfl
          rcases hfast_raw hrf' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by dsimp only [was_fast]; rw [h2])
        exact ⟨cg1, cb1, res1, by simp only [hd, bind_ok, uncurry_apply_pair],
          ⟨by rw [hm1]; exact hwf.1, (hrec_wf _ hrec1).1, (hrec_wf _ hrec1).2⟩, hfast_imp, htimeout, hiff, hm1, hrep1,
          (fun h => by
            obtain ⟨a1, _, a3, a4, a5⟩ := hfirst h
            rw [e] at a4 a5
            refine ⟨a1, a3, hm1, hrep1, ?_, a5⟩
            rw [a4]; simp only [isCubic, lossThresholdFor, ↓reduceIte, Nat.mul_comm lossFlight.val 7]), recoveryKept⟩
    obtain ⟨cg1, cb1, res1, hdup_ok, hwf1, hfast_imp, htimeout, hiff1, mssFirst, repairFirst, hfirst1, recoveryFirst⟩ := hdup
    have hcg2 : ∃ cg2 : congestion.Congestion,
        (if ece_block then do
          let i ← seq.min64 cg1.cwnd c.incarnation.congestion.cwnd
          let i1 ← seq.min64 cg1.ssthresh c.incarnation.congestion.ssthresh
          ok { cg1 with cwnd := i, ssthresh := i1 }
         else ok cg1) = ok cg2 ∧
        cg2.mss = cg1.mss ∧ cg2.recover = cg1.recover ∧ cg2.recovery = cg1.recovery ∧ cg2.repair = cg1.repair ∧
        cg2.ssthresh.val ≤ cg1.ssthresh.val ∧
        (ece_block = true → cg2.cwnd.val ≤ c.incarnation.congestion.cwnd.val) ∧
        (ece_block = false → cg2 = cg1) := by
      cases ece_block with
      | false => exact ⟨cg1, rfl, rfl, rfl, rfl, rfl, le_refl _, (fun h => by cases h), fun _ => rfl⟩
      | true =>
        obtain ⟨i, hi, hiv⟩ := seq_min64_total cg1.cwnd c.incarnation.congestion.cwnd
        obtain ⟨i1, hi1, hi1v⟩ := seq_min64_total cg1.ssthresh c.incarnation.congestion.ssthresh
        exact ⟨{ cg1 with cwnd := i, ssthresh := i1 }, by simp only [↓reduceIte, hi, bind_ok, hi1], rfl, rfl, rfl, rfl,
          by show i1.val ≤ cg1.ssthresh.val; rw [hi1v]; omega,
          fun _ => by show i.val ≤ c.incarnation.congestion.cwnd.val; rw [hiv]; omega, fun h => by cases h⟩
    obtain ⟨cg2, hcg2_ok, hm2, hrec2, hrcy2, hrep2, hss2, hece2, hnece2⟩ := hcg2
    have hwf2 : CongestionWf cg2 cb1 :=
      ⟨by rw [hm2]; exact hwf1.1, by rw [hrec2]; exact hwf1.2.1, by rw [hrec2]; exact hwf1.2.2⟩
    let counted := { rounded with
      incarnation.congestion := cg2, incarnation.cc := { cubic := cb1 } }
    have limitedSend : ∃ (mask : U8) (cold : conn.SendCold),
        (if cg2.duplicate_acks >= 3#u64 then
          conn.Conn.end_limited_credit iR iM eR eM counted
        else do
          let (sack, sackOff) ← match counted.incarnation.agreed.sack with
            | .Off => ok (conn.Sack.Off, true)
            | .On => ok (conn.Sack.On, false)
          let agreed := { counted with incarnation.agreed.sack := sack }
          let bytes ← conn.Conn.unsent iR iM eR eM agreed
          let (mask, credit) ←
            if (((((!was_fast) && (!ece_block)) && (cg2.duplicate_acks > 0#u64)) &&
                (sackOff || newSack)) && (counted.incarnation.send_cold.limited_credit < 2#u8)) &&
                (bytes > 0#u64) then do
              let credit ← counted.incarnation.send_cold.limited_credit + 1#u8
              let mask ← lift (counted.incarnation.cold_mask ||| conn.COLD_LIMITED)
              ok (mask, credit)
            else ok (counted.incarnation.cold_mask, counted.incarnation.send_cold.limited_credit)
          ok { agreed with incarnation.cold_mask := mask, incarnation.send_cold.limited_credit := credit })
        = ok { counted with incarnation.cold_mask := mask, incarnation.send_cold := cold } ∧
        (mask.val &&& conn.COLD_TX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ∧
        (mask.val &&& conn.COLD_RX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) ∧
        (mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        cold.urgent = c.incarnation.send_cold.urgent ∧
        cold.urgent_active = c.incarnation.send_cold.urgent_active ∧
        cold.rxt = c.incarnation.send_cold.rxt ∧ cold.path_mss = c.incarnation.send_cold.path_mss ∧
        cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
        cold.prev_loss_start = c.incarnation.send_cold.prev_loss_start ∧
        cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
        cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧ cold.ts_offset = c.incarnation.send_cold.ts_offset := by
      by_cases clear : cg2.duplicate_acks >= 3#u64
      · simp only [clear, ↓reduceIte]
        unfold conn.Conn.end_limited_credit
        exact ⟨c.incarnation.cold_mask, { counted.incarnation.send_cold with limited_credit := 0#u8 }, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · let sackOff := match counted.incarnation.agreed.sack with | .Off => true | .On => false
        have sackInput :
            (match counted.incarnation.agreed.sack with
             | .Off => ok (conn.Sack.Off, true)
             | .On => ok (conn.Sack.On, false)) =
              ok (counted.incarnation.agreed.sack, sackOff) := by
          unfold sackOff
          cases counted.incarnation.agreed.sack <;> rfl
        have sameSack :
            { counted with incarnation.agreed.sack := counted.incarnation.agreed.sack } = counted := rfl
        obtain ⟨bytes, unsentRun, _⟩ :=
          TcpLayerTopCloseArriveSyncSpec.conn_unsent_spec iR iM eR eM counted
        let credit := counted.incarnation.send_cold.limited_credit
        let grant := (((((!was_fast) && (!ece_block)) && (cg2.duplicate_acks > 0#u64)) &&
          (sackOff || newSack)) && (credit < 2#u8)) && (bytes > 0#u64)
        have gap : grant = true → credit < 2#u8 := by
          intro enabled
          simp only [grant, Bool.and_eq_true, decide_eq_true_eq] at enabled
          exact enabled.1.2
        obtain ⟨mask, credit', creditRun, tx, rx, deferred⟩ :=
          limited_credit_total c.incarnation.cold_mask credit grant gap
        refine ⟨mask, { counted.incarnation.send_cold with limited_credit := credit' }, ?_,
          tx, rx, deferred, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [clear, ↓reduceIte, sackInput, bind_ok, uncurry_apply_pair, sameSack, unsentRun]
        rw [show (if grant then do
          let updated ← credit + 1#u8
          let mask' ← lift (c.incarnation.cold_mask ||| conn.COLD_LIMITED)
          ok (mask', updated)
          else ok (c.incarnation.cold_mask, credit)) = ok (mask, credit') from creditRun, bind_ok]
        rfl
    obtain ⟨limitMask, limitCold, limitRun, limitTx, limitRx, limitDeferred,
      limitUrgent, limitActive, limitRxt, limitMss, limitLossEnd, limitLossStart,
      limitBytesAt, limitBytes, limitOffset⟩ := limitedSend
    let limited := { counted with
      incarnation.cold_mask := limitMask, incarnation.send_cold := limitCold }
    let loaded := { limited with
      incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64 }
    have maskedSound : ColdMaskSound { c with incarnation.cold_mask := limitMask } := by
      constructor
      · intro tx
        change (limitMask.val &&& conn.COLD_TX.val) ≠ 0
        rw [limitTx]
        exact hcms.1 tx
      · intro rx
        change (limitMask.val &&& conn.COLD_RX.val) ≠ 0
        rw [limitRx]
        exact hcms.2 rx
    have hs1 : ∃ (cm1 : U8) (rs1 : conn.Resend) (cg3 : congestion.Congestion) (ka1 : Bool)
        (ecn1 : conn.EcnState) (sc1 : conn.SendCold),
        Std.bind (match res1 with | .No => ok false | .First => ok true | .Lost => ok false)
        (fun b => if b then do
          let self3 ← conn.Conn.clear_limited_transmit iR iM eR eM limited
          let self2 ← if was_fast then ok { self3 with
              incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64 }
            else arrive.Conn.init_recovery_budget iR iM eR eM ({ self3 with incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64 }) fl c.incarnation.send.una c.incarnation.send.max
          let self2 ← if was_fast then ok self2
            else
              arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
                c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh
          let self2 ← if ece_block then do
              let i ← 3#u64 * self2.incarnation.congestion.mss
              let i1 ← lift (core.num.U64.saturating_add self2.incarnation.congestion.ssthresh i)
              let i2 ← seq.min64 self2.incarnation.congestion.cwnd i1
              ok { self2 with incarnation.congestion.cwnd := i2 }
            else ok self2
          let (e, b1) ← match self2.incarnation.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
          let (s, es) ← if b1 then ok (self2.incarnation.send, { self2.incarnation.ecn with cwr_owed := true, reduced_until := self2.incarnation.send.max })
            else ok (self2.incarnation.send, self2.incarnation.ecn)
          conn.Conn.refresh_cold_mask iR iM eR eM
            { self2 with
              incarnation.resend := conn.Resend.First,
              incarnation.agreed := { self2.incarnation.agreed with ecn := e },
              incarnation.send := s, incarnation.karn := { self2.incarnation.karn with active := false },
              incarnation.ecn := es, incarnation.send_cold := { self2.incarnation.send_cold with rxt := c.incarnation.send.una } }
         else ok limited) =
        ok { c with
          incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
          incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } } ∧
        CongestionWf cg3 cb1 ∧
        (cm1.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { c with
          incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
          incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } } ∧
        ecn1.enabled = c.incarnation.ecn.enabled ∧ ecn1.ece_owed = c.incarnation.ecn.ece_owed ∧ ecn1.timer_hold = c.incarnation.ecn.timer_hold ∧
        sc1.urgent = c.incarnation.send_cold.urgent ∧ sc1.urgent_active = c.incarnation.send_cold.urgent_active ∧
        sc1.path_mss = c.incarnation.send_cold.path_mss ∧
        sc1.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc1.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
        sc1.ts_offset = c.incarnation.send_cold.ts_offset ∧
        (res1 = conn.Resend.First →
          rs1 = conn.Resend.First ∧ ka1 = false ∧ sc1.rxt = c.incarnation.send.una ∧ sc1.loss_flight = fl ∧
          cg3.recovery = cg2.recovery ∧ cg3.recover = cg2.recover ∧ cg3.mss = cg2.mss ∧
          cg3.repair = cg2.repair ∧ cg3.ssthresh.val ≤ cg2.ssthresh.val ∧
          (ece_block = false → (cg3 = cg2 ∨ cg3.cwnd.val ≤ cg3.ssthresh.val)) ∧
          (ece_block = true → cg3.cwnd.val ≤ cg3.ssthresh.val + 3 * cg2.mss.val) ∧
          (ece_block = false → PrevLossCap c = false → cg3 = cg2) ∧
          (was_fast = false → PrevLossCap c = true → PreviousLossCapOutcome c cg3)) ∧
        (res1 ≠ conn.Resend.First → ka1 = c.incarnation.karn.active ∧ cg3 = cg2) := by
      cases hres1 : res1 with
      | No | Lost =>
        have hfast_was : (match cg2.recovery with | .Fast => true | _ => false) = true →
            (match c.incarnation.congestion.recovery with | .Fast => true | _ => false) = true := by
          intro h
          rw [hrcy2] at h
          rcases hfast_imp h with h1 | h2
          · rw [hres1] at h1; cases h1
          · exact h2
        have hsound : ColdMaskSound limited :=
          coldMaskSound_of_fields maskedSound rfl rfl rfl rfl limitActive limitLossEnd
            hfast_was (fun h => htimeout (hrcy2 ▸ h)) rfl rfl rfl rfl rfl rfl id rfl rfl
        refine ⟨limitMask, c.incarnation.resend, cg2, c.incarnation.karn.active, c.incarnation.ecn, limitCold, ?_,
          hwf2, limitDeferred, hsound, rfl, rfl, rfl, limitUrgent, limitActive, limitMss, limitBytesAt, limitBytes, limitOffset,
          (fun h => by cases h), fun _ => ⟨rfl, rfl⟩⟩
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, limited, counted, rounded]
      | First =>
        simp only [bind_ok, ↓reduceIte]
        obtain ⟨clearMask, clearCold, clearRun, -, -, clearDeferred, clearFrame⟩ :=
          clear_limited_transmit_total iR iM eR eM limited
        -- Fast retransmit clears Limited Transmit first; the facts read below
        -- are of the cleared row.
        have limitDeferred := clearDeferred.trans limitDeferred
        have limitUrgent : clearCold.urgent = c.incarnation.send_cold.urgent :=
          (congrArg conn.SendCold.urgent clearFrame).trans limitUrgent
        have limitActive : clearCold.urgent_active = c.incarnation.send_cold.urgent_active :=
          (congrArg conn.SendCold.urgent_active clearFrame).trans limitActive
        have limitMss : clearCold.path_mss = c.incarnation.send_cold.path_mss :=
          (congrArg conn.SendCold.path_mss clearFrame).trans limitMss
        have limitBytesAt : clearCold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at :=
          (congrArg conn.SendCold.ts_bytes_at clearFrame).trans limitBytesAt
        have limitBytes : clearCold.ts_bytes = c.incarnation.send_cold.ts_bytes :=
          (congrArg conn.SendCold.ts_bytes clearFrame).trans limitBytes
        have limitOffset : clearCold.ts_offset = c.incarnation.send_cold.ts_offset :=
          (congrArg conn.SendCold.ts_offset clearFrame).trans limitOffset
        have limitLossEnd : clearCold.prev_loss_end = c.incarnation.send_cold.prev_loss_end :=
          (congrArg conn.SendCold.prev_loss_end clearFrame).trans limitLossEnd
        have limitLossStart : clearCold.prev_loss_start = c.incarnation.send_cold.prev_loss_start :=
          (congrArg conn.SendCold.prev_loss_start clearFrame).trans limitLossStart
        clear clearFrame
        let limited := { counted with
          incarnation.cold_mask := clearMask, incarnation.send_cold := clearCold }
        let loaded := { limited with
          incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64 }
        let base2 := loaded
        have hs2 : ∃ sc2 : conn.SendCold,
            (if was_fast then ok base2
             else arrive.Conn.init_recovery_budget iR iM eR eM base2 fl c.incarnation.send.una c.incarnation.send.max) =
            ok { base2 with incarnation.send_cold := sc2 } ∧
            sc2.urgent = c.incarnation.send_cold.urgent ∧ sc2.urgent_active = c.incarnation.send_cold.urgent_active ∧
            sc2.path_mss = c.incarnation.send_cold.path_mss ∧
            sc2.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc2.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
            sc2.ts_offset = c.incarnation.send_cold.ts_offset ∧
            sc2.loss_flight = fl ∧ sc2.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
            sc2.prev_loss_start = c.incarnation.send_cold.prev_loss_start := by
          cases was_fast with
          | true => exact ⟨base2.incarnation.send_cold, rfl, limitUrgent, limitActive, limitMss, limitBytesAt, limitBytes, limitOffset, rfl, limitLossEnd, limitLossStart⟩
          | false =>
            obtain ⟨bud, hbud⟩ := init_recovery_budget_total_spec iR iM eR eM base2 fl c.incarnation.send.una c.incarnation.send.max
            exact ⟨{ base2.incarnation.send_cold with ep_seg_budget := bud, ep_seg_sent := 0#u64, ep_partial := .NotYet },
              by simp only [Bool.false_eq_true, ↓reduceIte, hbud],
              limitUrgent, limitActive, limitMss, limitBytesAt, limitBytes, limitOffset, rfl, limitLossEnd, limitLossStart⟩
        obtain ⟨sc2, hs2_ok, hu2, hua2, hpm2, htba2, htb2, hto2, hlfB, hplE2, hplS2⟩ := hs2
        let self2 : conn.Conn B E := { base2 with incarnation.send_cold := sc2 }
        have hc3 : ∃ cg3 : congestion.Congestion,
            (if was_fast then ok self2
             else arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
               c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh) =
              ok { self2 with incarnation.congestion := cg3 } ∧ CongestionWf cg3 cb1 ∧
            cg3.recovery = cg2.recovery ∧ cg3.recover = cg2.recover ∧ cg3.mss = cg2.mss ∧
            cg3.repair = cg2.repair ∧ cg3.ssthresh.val ≤ cg2.ssthresh.val ∧
            (cg3 = cg2 ∨ cg3.cwnd.val ≤ cg3.ssthresh.val) ∧
            (PrevLossCap c = false → cg3 = cg2) ∧
            (was_fast = false → PrevLossCap c = true → PreviousLossCapOutcome c cg3) := by
          by_cases hcond : ((((¬ was_fast) && (self2.incarnation.send_cold.prev_loss_end != 0#u64)) &&
              (c.incarnation.send.una >= self2.incarnation.send_cold.prev_loss_start)) &&
              (c.incarnation.send.una < self2.incarnation.send_cold.prev_loss_end))
          · obtain ⟨i, hi, hiv⟩ := seq_sub0_spec c.incarnation.congestion.ssthresh 1#u64
            have h2v : (2#u64).val = 2 := rfl
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
              (UScalar.mul_spec (x := 2#u64) (y := cg2.mss) (by rw [u64_max_eq, h2v]; have := hwf2.1; omega))
            obtain ⟨sc, hsc, hscv⟩ := seq_max64_total i i1
            obtain ⟨sst, hsst, hsstv⟩ := seq_min64_total cg2.ssthresh sc
            have hcap : ∃ cw_cap : U64,
                (match c.settings.algorithm with
                 | .Reno => do let i2 ← c.incarnation.congestion.cwnd / 2#u64; seq.max64 i2 cg2.mss
                 | .Cubic => if c.incarnation.congestion.cwnd > cg2.mss then c.incarnation.congestion.cwnd - 1#u64 else ok c.incarnation.congestion.cwnd) =
                ok cw_cap ∧
                cw_cap.val ≤ max (c.incarnation.congestion.cwnd.val - 1) cg2.mss.val ∧
                (c.settings.algorithm = .Reno → cw_cap.val = max (c.incarnation.congestion.cwnd.val / 2) cg2.mss.val) := by
              cases halg : c.settings.algorithm with
              | Reno =>
                obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
                obtain ⟨m, hm, hmv⟩ := seq_max64_total q cg2.mss
                refine ⟨m, by simp only [hq, bind_ok, hm], ?_, fun _ => ?_⟩
                · rw [hmv, hqv]; change max (c.incarnation.congestion.cwnd.val / 2) cg2.mss.val ≤ _; omega
                · rw [hmv, hqv]; rfl
              | Cubic =>
                by_cases hgt : c.incarnation.congestion.cwnd > cg2.mss
                · have hgv : cg2.mss.val < c.incarnation.congestion.cwnd.val := hgt
                  have h1v : (1#u64).val = 1 := rfl
                  obtain ⟨s, hs, hsv⟩ := ok_of_spec (UScalar.sub_spec (x := c.incarnation.congestion.cwnd) (y := 1#u64) (by rw [h1v]; omega))
                  exact ⟨s, by simp [hgt, hs], (by rw [hsv.1]; omega), fun h => by cases h⟩
                · exact ⟨c.incarnation.congestion.cwnd, by simp [hgt], (by change ¬ cg2.mss.val < c.incarnation.congestion.cwnd.val at hgt; omega), fun h => by cases h⟩
            obtain ⟨cw_cap, hcap, hcaplt, hcapR⟩ := hcap
            obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total sst cw_cap
            have hcapc : PrevLossCap c = true := by
              have hc := hcond
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
              obtain ⟨⟨⟨_, hA⟩, hB⟩, hC⟩ := hc
              simp only [self2, base2, hplE2, hplS2] at hA hB hC
              simp only [PrevLossCap, hA, hB, hC, Bool.and_self]
            have exactGuard : was_fast = false ∧
                self2.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
                self2.incarnation.send_cold.prev_loss_start ≤ c.incarnation.send.una ∧
                c.incarnation.send.una < self2.incarnation.send_cold.prev_loss_end := by
              have flags := hcond
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at flags
              exact ⟨by cases hf : was_fast <;> simp_all, flags.1.1.2, flags.1.2, flags.2⟩
            obtain ⟨notFast, liveLoss, afterStart, beforeEnd⟩ := exactGuard
            have outside : ¬ (((self2.incarnation.send_cold.prev_loss_end = 0#u64) ||
                (c.incarnation.send.una < self2.incarnation.send_cold.prev_loss_start)) ||
                (c.incarnation.send.una >= self2.incarnation.send_cold.prev_loss_end)) = true := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
              exact ⟨⟨liveLoss, not_lt.mpr afterStart⟩, not_le.mpr beforeEnd⟩
            have capRun : (if was_fast then ok self2
                else arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
                  c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh) =
                ok { self2 with incarnation.congestion := { cg2 with cwnd := i2, ssthresh := sst } } := by
              simp only [notFast, Bool.false_eq_true, ↓reduceIte, arrive.Conn.cap_successive_loss, outside]
              rw [hi, bind_ok, hi1, bind_ok, hsc, bind_ok]
              cases algorithm : c.settings.algorithm with
              | Reno =>
                obtain ⟨half, divided, _⟩ := UScalar.div_spec
                  (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
                obtain ⟨ceiling, bounded, _⟩ := seq_max64_total half cg2.mss
                have chosen : ceiling = cw_cap := by
                  rw [algorithm] at hcap
                  simp only [divided, bind_ok, bounded] at hcap
                  rw [Result.ok.injEq] at hcap
                  exact hcap
                simp only [algorithm, self2, base2, loaded, limited, counted, rounded,
                  divided, bind_ok, bounded, uncurry_apply_pair, hsst, chosen, hi2]
                rw [← algorithm]
              | Cubic =>
                rw [algorithm] at hcap
                simp only [algorithm, self2, base2, loaded, limited, counted, rounded,
                  hcap, bind_ok, uncurry_apply_pair, hsst, hi2]
                rw [← algorithm]
            refine ⟨{ cg2 with cwnd := i2, ssthresh := sst },
              capRun, hwf2,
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
              cases halg : c.settings.algorithm with
              | Reno => simp only [isCubic, Bool.false_eq_true, ↓reduceIte]; rw [hcapR halg]; exact Nat.min_le_right _ _
              | Cubic => simp only [isCubic, ↓reduceIte]; exact Nat.min_le_left _ _
          · have capRun : (if was_fast then ok self2
                else arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
                  c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh) = ok self2 := by
              cases fast : was_fast
              · have outside : (((self2.incarnation.send_cold.prev_loss_end = 0#u64) ||
                    (c.incarnation.send.una < self2.incarnation.send_cold.prev_loss_start)) ||
                    (c.incarnation.send.una >= self2.incarnation.send_cold.prev_loss_end)) = true := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq]
                  by_contra notOutside
                  push Not at notOutside
                  apply hcond
                  simp only [fast, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and,
                    bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true]
                  exact notOutside
                simp only [Bool.false_eq_true, ↓reduceIte, arrive.Conn.cap_successive_loss, outside]
              · rfl
            exact ⟨cg2, capRun, hwf2,
              rfl, rfl, rfl, rfl, le_refl _, Or.inl rfl, fun _ => rfl, by
                intro hwfast hcap
                apply False.elim
                apply hcond
                simpa [self2, base2, hplE2, hplS2, hwfast, PrevLossCap] using hcap⟩
        obtain ⟨cg3, hc3_ok, hwf3, hrcy3, hrcv3, hm3, hrep3, hss3, hcw3, hcap3, hcapBounds⟩ := hc3
        let self3 : conn.Conn B E := { self2 with incarnation.congestion := cg3 }
        have hc4 : ∃ cg4 : congestion.Congestion,
            (if ece_block then do
              let i ← 3#u64 * self3.incarnation.congestion.mss
              let i1 ← lift (core.num.U64.saturating_add self3.incarnation.congestion.ssthresh i)
              let i2 ← seq.min64 self3.incarnation.congestion.cwnd i1
              ok { self3 with incarnation.congestion.cwnd := i2 }
             else ok self3) = ok { self3 with incarnation.congestion := cg4 } ∧
            cg4 = { cg3 with cwnd := cg4.cwnd } ∧ cg4.cwnd.val ≤ cg3.cwnd.val ∧
            (ece_block = false → cg4 = cg3) ∧
            (ece_block = true → cg4.cwnd.val ≤ cg3.ssthresh.val + 3 * cg3.mss.val) := by
          cases ece_block with
          | false => exact ⟨cg3, rfl, rfl, le_refl _, fun _ => rfl, fun h => by cases h⟩
          | true =>
            have h3v : (3#u64).val = 3 := rfl
            obtain ⟨i, hi, hiv⟩ := ok_of_spec
              (UScalar.mul_spec (x := 3#u64) (y := cg3.mss) (by rw [u64_max_eq, h3v]; have := hwf3.1; omega))
            obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total cg3.cwnd (core.num.U64.saturating_add cg3.ssthresh i)
            have hsat := core.num.U64.saturating_add_val_eq cg3.ssthresh i
            refine ⟨{ cg3 with cwnd := i2 }, ?_, rfl, by show i2.val ≤ cg3.cwnd.val; rw [hi2v]; omega,
              (fun h => by cases h), fun _ => ?_⟩
            · simp only [↓reduceIte, self3, hi, bind_ok, lift, hi2]
            · show i2.val ≤ cg3.ssthresh.val + 3 * cg3.mss.val
              have hi3 : i.val = 3 * cg3.mss.val := by rw [hiv, h3v]
              rw [hi2v, hsat]
              omega
        obtain ⟨cg4, hc4_ok, hcg4, hcw4, hnece4, hece4⟩ := hc4
        have hrcy4 : cg4.recovery = cg3.recovery := by rw [hcg4]
        have hrcv4 : cg4.recover = cg3.recover := by rw [hcg4]
        have hm4 : cg4.mss = cg3.mss := by rw [hcg4]
        have hrep4 : cg4.repair = cg3.repair := by rw [hcg4]
        have hss4 : cg4.ssthresh = cg3.ssthresh := by rw [hcg4]
        have hwf4 : CongestionWf cg4 cb1 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hm4]; exact hwf3.1
          · rw [hrcv4]; exact hwf3.2.1
          · rw [hrcv4]; exact hwf3.2.2
        set ecn1 : conn.EcnState := match c.incarnation.agreed.ecn with
          | .Off => c.incarnation.ecn | .On => { c.incarnation.ecn with cwr_owed := true, reduced_until := c.incarnation.send.max }
        have hecn1 : (do
            let (e, b1) ← match c.incarnation.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
            let (s, es) ← if b1 then ok (c.incarnation.send, { c.incarnation.ecn with cwr_owed := true, reduced_until := c.incarnation.send.max })
              else ok (c.incarnation.send, c.incarnation.ecn)
            ok (e, s, es)) = ok (c.incarnation.agreed.ecn, c.incarnation.send, ecn1) := by
          dsimp only [ecn1]; cases c.incarnation.agreed.ecn <;> simp [bind_ok]
        let c_pre : conn.Conn B E := { limited with
          incarnation.resend := conn.Resend.First, incarnation.congestion := cg4,
          incarnation.karn := { c.incarnation.karn with active := false }, incarnation.ecn := ecn1,
          incarnation.send_cold := { sc2 with rxt := c.incarnation.send.una },
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } }
        obtain ⟨cm1, hcm1, hdef1, hsound1⟩ := refresh_cold_mask_spec iR iM eR eM c_pre
        refine ⟨cm1, conn.Resend.First, cg4, false, ecn1, { sc2 with rxt := c.incarnation.send.una }, ?_,
          hwf4, hdef1.trans limitDeferred, hsound1,
          by dsimp only [ecn1]; cases c.incarnation.agreed.ecn <;> rfl,
          by dsimp only [ecn1]; cases c.incarnation.agreed.ecn <;> rfl,
          by dsimp only [ecn1]; cases c.incarnation.agreed.ecn <;> rfl,
          hu2, hua2, hpm2, htba2, htb2, hto2,
          fun _ => ⟨rfl, rfl, rfl, hlfB, hrcy4.trans hrcy3, hrcv4.trans hrcv3,
            hm4.trans hm3, hrep4.trans hrep3, by rw [hss4]; exact hss3,
            fun hec => by rw [hnece4 hec]; exact hcw3,
            fun hec => by have := hece4 hec; rw [hss4, ← hm3]; exact this,
            fun hec hcap => by rw [hnece4 hec]; exact hcap3 hcap,
            fun hwf hcap => by
              have outcome := hcapBounds hwf hcap
              dsimp only [PreviousLossCapOutcome] at outcome ⊢
              rw [hm4, hss4]
              exact ⟨hcw4.trans outcome.1, outcome.2.1, hcw4.trans outcome.2.2⟩⟩,
          fun h => absurd rfl h⟩
        rw [clearRun, bind_ok]
        change Std.bind (if was_fast then ok base2
          else arrive.Conn.init_recovery_budget iR iM eR eM base2 fl c.incarnation.send.una
            c.incarnation.send.max) _ = _
        rw [hs2_ok, bind_ok, hc3_ok, bind_ok, hc4_ok, bind_ok]
        cases hec : c.incarnation.agreed.ecn with
        | Off =>
          have heta : ({ self2 with
              incarnation.resend := conn.Resend.First,
              incarnation.agreed := { self2.incarnation.agreed with ecn := conn.Ecn.Off },
              incarnation.send := self2.incarnation.send, incarnation.congestion := cg4, incarnation.karn := { self2.incarnation.karn with active := false },
              incarnation.ecn := self2.incarnation.ecn, incarnation.send_cold := { self2.incarnation.send_cold with rxt := c.incarnation.send.una } } : conn.Conn B E) = c_pre := by
            simp only [c_pre, self2, base2, ecn1, hec]; rw [← hec]
          simp only [self2, base2, hec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          change conn.Conn.refresh_cold_mask iR iM eR eM _ = _
          rw [show _ = c_pre from heta, hcm1]
        | On =>
          have heta : ({ self2 with
              incarnation.resend := conn.Resend.First,
              incarnation.agreed := { self2.incarnation.agreed with ecn := conn.Ecn.On },
              incarnation.send := self2.incarnation.send, incarnation.congestion := cg4, incarnation.karn := { self2.incarnation.karn with active := false },
              incarnation.ecn := { self2.incarnation.ecn with cwr_owed := true, reduced_until := self2.incarnation.send.max },
              incarnation.send_cold := { self2.incarnation.send_cold with rxt := c.incarnation.send.una } } : conn.Conn B E) = c_pre := by
            simp only [c_pre, self2, base2, ecn1, hec]; rw [← hec]
          simp only [self2, base2, hec, bind_ok, uncurry_apply_pair, ↓reduceIte]
          change conn.Conn.refresh_cold_mask iR iM eR eM _ = _
          rw [show _ = c_pre from heta, hcm1]
    obtain ⟨cm1, rs1, cg3, ka1, ecn1, sc1, hs1_ok, hwf3, hdef1, hsound1,
      he1, he2, he3, hu1, hua1, hpm1, htba1, htb1, hto1, hs1F, hs1N⟩ := hs1
    have repairThird : cg3.repair = cg2.repair := by
      by_cases first : res1 = .First
      · obtain ⟨_, _, _, _, _, _, _, repair, _⟩ := hs1F first
        exact repair
      · rw [(hs1N first).2]
    have mssThird : cg3.mss = cg2.mss := by
      by_cases first : res1 = .First
      · obtain ⟨_, _, _, _, _, _, mss, _⟩ := hs1F first
        exact mss
      · rw [(hs1N first).2]
    let self1 : conn.Conn B E := { c with
      incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
      incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
      incarnation.cc := { c.incarnation.cc with cubic := cb1 } }
    have hfin : ∃ (rs2 : conn.Resend) (cw2 : U64) (sc2 : conn.SendCold),
        (do
          let (r1, b1) ← match self1.incarnation.congestion.recovery with
            | .None => ok (congestion.Recovery.None, false)
            | .Fast => ok (congestion.Recovery.Fast, true)
            | .Timeout => ok (congestion.Recovery.Timeout, false)
          let (r2, b2) ← match self1.incarnation.congestion.repair with
            | .Partial => ok (congestion.Repair.Partial, false)
            | .Sack => ok (congestion.Repair.Sack, true)
          if b1 && b2 then
            arrive.Conn.sack_recovery iR iM eR eM
              { self1 with incarnation.congestion := { self1.incarnation.congestion with recovery := r1, repair := r2 } }
          else ok { self1 with incarnation.congestion := { self1.incarnation.congestion with recovery := r1, repair := r2 } }) =
        ok { self1 with incarnation.resend := rs2, incarnation.congestion := { cg3 with cwnd := cw2 }, incarnation.send_cold := sc2 } ∧
        sc2.urgent = sc1.urgent ∧ sc2.urgent_active = sc1.urgent_active ∧
        sc2.prev_loss_end = sc1.prev_loss_end ∧
        sc2.path_mss = sc1.path_mss ∧
        sc2.ts_bytes_at = sc1.ts_bytes_at ∧ sc2.ts_bytes = sc1.ts_bytes ∧
        sc2.ts_offset = sc1.ts_offset ∧
        sc2.rxt = sc1.rxt ∧ sc2.loss_flight = sc1.loss_flight ∧
        cw2.val ≤ cg3.cwnd.val ∧
        (cg3.repair = congestion.Repair.Partial → cw2 = cg3.cwnd) ∧
        (rs1 = conn.Resend.First → rs2 = conn.Resend.First) := by
      cases hrc : cg3.recovery with
      | None | Timeout =>
        cases hrp : cg3.repair with
        | Partial | Sack =>
          refine ⟨rs1, cg3.cwnd, sc1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            le_refl _, fun _ => rfl, id⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | Fast =>
        cases hrp : cg3.repair with
        | Partial =>
          refine ⟨rs1, cg3.cwnd, sc1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            le_refl _, fun _ => rfl, id⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        | Sack =>
          have heta : ({ self1 with incarnation.congestion := { self1.incarnation.congestion with recovery := .Fast, repair := .Sack } } : conn.Conn B E) =
              self1 := by simp only [self1, ← hrc, ← hrp]
          obtain ⟨rs2, cw', rm', hsr, hcwle, hrsF⟩ :=
            sack_recovery_total_spec iR iM eR eM lwE self1 hsacked (by dsimp only [self1]; omega) hmax_lim hwf3
          refine ⟨rs2, cw', { sc1 with room := rm', sack_resent := 0#u64 }, ?_,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcwle, (fun h => by cases h), hrsF⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.and_self, ↓reduceIte]
          rw [show _ = self1 from heta, hsr]
          congr 1
          simp only [self1, hrc, hrp]
    obtain ⟨rs2, cw2, sc2, hfin_ok, hu2, hua2, hple2, hpm2, htba2, htb2, hto2,
      hrxt2, hlf2, hcwF, hrepF, hrsF⟩ := hfin
    have noFirst (guard : ¬ DuplicateFirstGuard c window) : res1 ≠ conn.Resend.First :=
      fun first => guard ⟨hsk.1, hsk.2, hiff1.mp first⟩
    have hNG (guard : ¬ DuplicateFirstGuard c window) : ka1 = c.incarnation.karn.active :=
      (hs1N (noFirst guard)).1
    have recoveryKept (guard : ¬ DuplicateFirstGuard c window) :
        cg3.recover = c.congestion.recover ∧ cg3.recovery = c.congestion.recovery := by
      rw [(hs1N (noFirst guard)).2, hrec2, hrcy2]
      exact recoveryFirst (noFirst guard)
    have hG : DuplicateFirstGuard c window →
        rs2 = conn.Resend.First ∧ ka1 = false ∧
        sc2.rxt = c.incarnation.send.una ∧ sc2.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg3.recovery = congestion.Recovery.Fast ∧ cg3.recover.val = c.incarnation.send.max.val - 1 ∧
        cg3.mss = c.incarnation.congestion.mss ∧
        cg3.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cw2.val ≤ cg3.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg3.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cw2.val = dupCwnd c.settings.algorithm cg3.ssthresh.val c.incarnation.congestion.mss.val)) := by
      intro hg
      have hres : res1 = conn.Resend.First := hiff1.mpr hg.2.2
      obtain ⟨hr1, hk1, hrxt1, hlf1, hrcy3', hrcv3', hm3', hrep3', hss3', hcw3, hcw3', hcap3', _⟩ := hs1F hres
      obtain ⟨hrc1, hrv1, hmm1, hrp1, hss1, hcw1⟩ := hfirst1 hres
      rw [firstLossValue hg] at hss1
      have hcwle := hcwF
      refine ⟨hrsF hr1, hk1, hrxt2.trans hrxt1, by rw [hlf2, hlf1, hflv],
        by rw [hrcy3', hrcy2, hrc1], by rw [hrcv3', hrec2, hrv1], hm3'.trans (hm2.trans hmm1),
        by rw [← hss1]; omega, ?_, ?_⟩
      · cases hec : ece_block with
        | true =>
          have hle := hcw3' hec
          rw [hm2, hmm1] at hle
          omega
        | false =>
          rcases hcw3 hec with heq | hle
          · have hcweq : cg3.cwnd.val = cg2.cwnd.val := by rw [heq]
            have hsseq : cg3.ssthresh.val = cg2.ssthresh.val := by rw [heq]
            have h21 := hnece2 hec
            have hcw21 : cg2.cwnd.val = cg1.cwnd.val := by rw [h21]
            have hss21 : cg2.ssthresh.val = cg1.ssthresh.val := by rw [h21]
            have := dupCwnd_le c.settings.algorithm cg1.ssthresh.val c.incarnation.congestion.mss.val
            rw [hcw1] at hcw21; omega
          · omega
      · intro hec hcap
        have h32 := hcap3' hec hcap
        have h21 := hnece2 hec
        refine ⟨by rw [h32, h21, hss1], fun hrp => ?_⟩
        have hrep3p : cg3.repair = congestion.Repair.Partial := by rw [hrep3', hrep2, hrp1, hrp]
        rw [hrepF hrep3p, h32, h21]
        exact hcw1
    have hsound2 : ColdMaskSound { c with
        incarnation.cold_mask := cm1, incarnation.resend := rs2,
        incarnation.congestion := { cg3 with cwnd := cw2 }, incarnation.karn := { c.incarnation.karn with active := ka1 },
        incarnation.ecn := ecn1, incarnation.send_cold := sc2, incarnation.cc := { c.incarnation.cc with cubic := cb1 } } :=
      coldMaskSound_of_fields hsound1 rfl rfl rfl rfl hua2 hple2
        id id rfl rfl rfl rfl rfl rfl id rfl rfl
    refine ⟨cm1, rs2, { cg3 with cwnd := cw2 }, ka1, ecn1, sc2, cb1, ?run,
      hwf3, hdef1, hsound2, he1, he2, he3,
      hu2.trans hu1, hua2.trans hua1, hpm2.trans hpm1, htba2.trans htba1, htb2.trans htb1, hto2.trans hto1,
      hG, hNG, ?caps, repairThird.trans (hrep2.trans repairFirst), recoveryKept,
      mssThird.trans (hm2.trans mssFirst)⟩
    case caps =>
      intro hg hcap
      have hres : res1 = conn.Resend.First := hiff1.mpr hg.2.2
      have hwfa : was_fast = false := by
        have hnf := hg.2.2.1
        dsimp only [was_fast]
        cases hrc : c.incarnation.congestion.recovery with
        | Fast => exact absurd hrc hnf
        | None | Timeout => rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, caps⟩ := hs1F hres
      obtain ⟨hcw, hss, hbound⟩ := caps hwfa hcap
      have hcwle := hcwF
      dsimp only [PreviousLossCapOutcome] at hcw hss hbound ⊢
      exact ⟨hcwle.trans hcw, hss, hcwle.trans hbound⟩
    case run =>
      unfold arrive.Conn.duplicate
      refine (congrArg (fun x => Std.bind x _) recoveryCase).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) hround).trans ?_
      rw [bind_ok]
      have sameWindow : ¬ ((¬ rounded.incarnation.has_rx_ack_window) ||
          (rounded.incarnation.last_rx_ack_window != window)) = true := hskip
      change (if ((¬ rounded.incarnation.has_rx_ack_window) ||
          (rounded.incarnation.last_rx_ack_window != window)) = true then _ else _) = _
      rw [ite_eq_right sameWindow]
      refine (congrArg (fun x => Std.bind x _) hflight).trans ?_
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.congestion.recovery, was_fast))).trans ?_
      · dsimp only [was_fast]; cases c.incarnation.congestion.recovery <;> rfl
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) lossInput).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) (?_ :
        _ = ok (cg1, ({ cubic := cb1 } : conn.Cc), res1))).trans ?_
      · exact hdup_ok
      simp only [bind_ok, uncurry_apply_pair, hcg2_ok]
      refine (congrArg (fun x => Std.bind x _) limitRun).trans ?_
      rw [bind_ok]
      cases res1 <;> (
        simp only [bind_ok] at hs1_ok ⊢
        refine (congrArg (fun x => Std.bind x _) hs1_ok).trans ?_
        rw [bind_ok]
        exact hfin_ok)

theorem duplicate_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (window : U16) (ece_block newSack : Bool)
    (hcms : ColdMaskSound c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.incarnation.send.una.val c.incarnation.send.max.val)
    (huna_lo : seq.CYCLE.val ≤ c.incarnation.send.una.val)
    (huna_lt_max : c.incarnation.send.una.val < c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool)
      (ecn' : conn.EcnState) (sc : conn.SendCold) (cb : congestion.Cubic),
      arrive.Conn.duplicate iR iM eR eM c window ece_block newSack =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      ecn'.timer_hold = c.incarnation.ecn.timer_hold ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (DuplicateFirstGuard c window →
        rs = conn.Resend.First ∧ ka = false ∧
        sc.rxt = c.incarnation.send.una ∧ sc.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg.recovery = congestion.Recovery.Fast ∧ cg.recover.val = c.incarnation.send.max.val - 1 ∧
        cg.mss = c.incarnation.congestion.mss ∧
        cg.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cg.cwnd.val ≤ cg.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cg.cwnd.val = dupCwnd c.settings.algorithm cg.ssthresh.val c.incarnation.congestion.mss.val))) ∧
      (¬ DuplicateFirstGuard c window → ka = c.incarnation.karn.active) := by
  obtain ⟨cm, rs, cg, ka, ecn, sc, cb, run, wf, deferred, sound, enabled, ece, hold,
    urgent, urgentActive, path, tsAt, ts, offset, fresh, unchanged, _, _⟩ :=
    duplicate_total_cap_spec iR iM eR eM lwE c window ece_block newSack hcms hsacked
      huna_lo huna_lt_max hmax_lim hwf
  exact ⟨cm, rs, cg, ka, ecn, sc, cb, run, wf, deferred, sound, enabled, ece, hold,
    urgent, urgentActive, path, tsAt, ts, offset, fresh, unchanged⟩

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.ring_consume_spec
#print axioms TcpLayerTopCloseArriveUnaSpec.runs_prune_below_total
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec
#print axioms TcpLayerTopCloseArriveUnaSpec.enter_sack_recovery_budget
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_armed
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_karn
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_karn_kept
#print axioms TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec
#print axioms TcpLayerTopCloseArriveUnaSpec.duplicate_total_spec

end TcpLayerTopCloseArriveUnaSpec

#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_full_ack_ece_deadline
#print axioms TcpLayerTopCloseArriveUnaSpec.advance_una_inner_full_ack_timer
