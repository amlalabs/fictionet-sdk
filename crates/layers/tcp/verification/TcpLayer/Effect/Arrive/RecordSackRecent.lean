import FictionetLayerTcp.Groups.arrive_Conn_record_sack_recent_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `Conn::record_sack_recent`, the one place proofs read it

`Conn::record_sack_recent self start end` records `start` at slot `0` of
`incarnation.recv_cold.sack_recent` and copies up to three earlier entries that
do not lie in `[start, end)`, setting `incarnation.recv_cold.sack_recent_len` to
the count written (`1` to `4`). All other fields of `self` stay unchanged.

`record_sack_recent_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.record_sack_recent` or names `arrive.Conn.record_sack_recent_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Initial `sack_recent` buffer before copying prior entries: `[start, 0, 0, 0]`. -/
def recordSackRecentInit (start : U64) : Array U64 4#usize :=
  (Array.repeat 4#usize 0#u64).set 0#usize start

/-- One slot step of `record_sack_recent`: when `i < len`, `i < 4`, and
`out < 4`, copies `a[i]` into `next[out]` and advances `out` unless `a[i]` lies
in `[start, end)`. -/
def recordSackRecentStep (a : Array U64 4#usize) (start «end» : U64) (len : Usize)
    (i : Usize) (acc : Array U64 4#usize × Usize) : Array U64 4#usize × Usize :=
  let (next, out) := acc
  if h : i.val < len.val ∧ i.val < 4 ∧ out.val < 4 then
    let old := a.val[i.val]'(by
      have hlen : a.val.length = (4#usize).val := a.property
      have h4 : (4#usize).val = 4 := rfl
      omega)
    if start ≤ old ∧ old < «end» then (next, out)
    else (next.set out old, core.num.Usize.saturating_add out 1#usize)
  else (next, out)

/-- Updated `(sack_recent, sack_recent_len)` produced by `record_sack_recent`. -/
def recordSackRecentPair (a : Array U64 4#usize) (len : Usize) (start «end» : U64) :
    Array U64 4#usize × Usize :=
  let step := recordSackRecentStep a start «end» len
  step 3#usize (step 2#usize (step 1#usize (step 0#usize (recordSackRecentInit start, 1#usize))))

/-- Connection produced by `arrive.Conn.record_sack_recent`. -/
def recordedSackRecent (self : conn.Conn B E) (start «end» : U64) : conn.Conn B E :=
  let (next, out) := recordSackRecentPair
    self.incarnation.recv_cold.sack_recent self.incarnation.recv_cold.sack_recent_len
    start «end»
  { self with
    incarnation :=
      { self.incarnation with
        recv_cold :=
          { self.incarnation.recv_cold with
            sack_recent := next,
            sack_recent_len := out } } }

private theorem four_le_usize_max : 4 ≤ Usize.max := by
  rw [Usize.max_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]

private theorem array_update_eq {α : Type _} {N : Usize} (a : Array α N) (i : Usize) (x : α)
    (hi : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.update, List.getElem?_eq_getElem hl]
  try rfl

private theorem out_add_one_eq (out : Usize) (hout : out.val < (4#usize).val) :
    out + 1#usize = ok (core.num.Usize.saturating_add out 1#usize) := by
  obtain ⟨out2, hout2, hout2v⟩ := Loop.loopIndex_next out 4#usize hout
  have h1 : (1#usize).val = 1 := rfl
  have h4 : (4#usize).val = 4 := rfl
  have hmax : 4 ≤ Usize.max := four_le_usize_max
  have hsat : core.num.Usize.saturating_add out 1#usize = out2 := by
    apply UScalar.eq_of_val_eq
    rw [Library.usize_sat_add_val]
    omega
  rwa [hsat]

private theorem usize_add_one_eq (a b : Usize) (hab : a.val + 1 = b.val) :
    a + 1#usize = ok b := by
  rw [Library.add_iff]
  have h1 : (1#usize).val = 1 := rfl
  omega

private abbrev sackRecentLoop (a : Array U64 4#usize) (start «end» : U64) (len : Usize)
    (acc : Array U64 4#usize × Usize) (i : Usize) : Result (Array U64 4#usize × Usize) :=
  let (next, out) := acc
  arrive.Conn.record_sack_recent_loop a start «end» next out i len

private theorem record_sack_recent_loop_done
    (a : Array U64 4#usize) (start «end» : U64) (len : Usize)
    (acc : Array U64 4#usize × Usize) (i : Usize) (r : Array U64 4#usize × Usize)
    (past : ¬ i.val < (4#usize).val) :
    sackRecentLoop a start «end» len acc i = ok r ↔ r = acc := by
  rcases acc with ⟨next, out⟩
  have hge : ¬ (i < 4#usize) := past
  have hfalse : (((i < len) && (i < 4#usize)) && (out < 4#usize)) = false := by
    simp [hge]
  change arrive.Conn.record_sack_recent_loop a start «end» next out i len = ok r ↔ r = (next, out)
  rw [arrive.Conn.record_sack_recent_loop]
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩

private theorem record_sack_recent_loop_step
    (a : Array U64 4#usize) (start «end» : U64) (len : Usize)
    (acc : Array U64 4#usize × Usize) (i i1 : Usize) (r : Array U64 4#usize × Usize)
    (below : i.val < (4#usize).val) (inc : i + 1#usize = ok i1) :
    sackRecentLoop a start «end» len acc i = ok r ↔
      ∃ acc', acc' = recordSackRecentStep a start «end» len i acc ∧
        sackRecentLoop a start «end» len acc' i1 = ok r := by
  have h4 : (4#usize).val = 4 := rfl
  have h1 : (1#usize).val = 1 := rfl
  have hi4 : i.val < 4 := by omega
  have hi1v : i1.val = i.val + 1 := by
    have hadd := Library.add_val inc
    omega
  rcases acc with ⟨next, out⟩
  have hrhs : (∃ acc', acc' = recordSackRecentStep a start «end» len i (next, out) ∧
      sackRecentLoop a start «end» len acc' i1 = ok r) ↔
      sackRecentLoop a start «end» len (recordSackRecentStep a start «end» len i (next, out)) i1 =
        ok r :=
    ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
  rw [hrhs]
  by_cases hrun : i.val < len.val ∧ out.val < 4
  · obtain ⟨hilen, hout4⟩ := hrun
    have hout4' : out.val < (4#usize).val := by omega
    have hcond : (((i < len) && (i < 4#usize)) && (out < 4#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hilen, below⟩, hout4'⟩
    obtain ⟨old, hidx⟩ := Loop.loopIndex_ok a i below
    obtain ⟨_, hold⟩ := Loop.loopIndex_get hidx
    have hact : i.val < len.val ∧ i.val < 4 ∧ out.val < 4 := ⟨hilen, hi4, hout4⟩
    unfold sackRecentLoop recordSackRecentStep
    conv_lhs =>
      dsimp only
      rw [arrive.Conn.record_sack_recent_loop]
      simp only [hcond, ↓reduceIte, hidx, bind_ok]
    conv_rhs =>
      dsimp only
      rw [dite_eq_left hact]
    by_cases hin : start ≤ old ∧ old < «end»
    · have hband : ((start <= old) && (old < «end»)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hin
      have hin' : start ≤ a.val[i.val]'(by rw [a.property]; exact below) ∧
          a.val[i.val]'(by rw [a.property]; exact below) < «end» := by
        rwa [← hold]
      conv_lhs =>
        simp only [hband, ↓reduceIte, bind_ok, uncurry_apply_pair, inc]
      conv_rhs =>
        rw [ite_eq_left hin']
        dsimp only
    · have hband : ((start <= old) && (old < «end»)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hs : start ≤ old
        · right; exact decide_eq_false (fun hlt => hin ⟨hs, hlt⟩)
        · left; exact decide_eq_false hs
      have hnot : ¬ (start ≤ a.val[i.val]'(by rw [a.property]; exact below) ∧
          a.val[i.val]'(by rw [a.property]; exact below) < «end») := by
        rwa [← hold]
      have hupd := array_update_eq next out old hout4'
      have hout_add := out_add_one_eq out hout4'
      conv_lhs =>
        simp only [hband, Bool.false_eq_true, ↓reduceIte, hupd, bind_ok, hout_add,
          uncurry_apply_pair, inc]
      conv_rhs =>
        rw [ite_eq_right hnot]
        dsimp only
      rw [hold]
  · have hcond : (((i < len) && (i < 4#usize)) && (out < 4#usize)) = false := by
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]
      by_cases hilen : i.val < len.val
      · right; exact decide_eq_false (fun h => hrun ⟨hilen, by have h' : out.val < (4#usize).val := h; omega⟩)
      · left; left; exact decide_eq_false hilen
    have hnact : ¬ (i.val < len.val ∧ i.val < 4 ∧ out.val < 4) :=
      fun ⟨h1', _, h3'⟩ => hrun ⟨h1', h3'⟩
    have hcond1 : (((i1 < len) && (i1 < 4#usize)) && (out < 4#usize)) = false := by
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]
      by_cases hilen1 : i1.val < len.val
      · right; exact decide_eq_false (fun h => hrun ⟨by omega, by have h' : out.val < (4#usize).val := h; omega⟩)
      · left; left; exact decide_eq_false hilen1
    unfold sackRecentLoop recordSackRecentStep
    simp only [hnact, ↓reduceDIte]
    conv_lhs =>
      rw [arrive.Conn.record_sack_recent_loop]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    conv_rhs =>
      rw [arrive.Conn.record_sack_recent_loop]
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte]

private theorem record_sack_recent_loop_iff
    (a : Array U64 4#usize) (start «end» : U64) (len : Usize)
    (i : Usize) (acc r : Array U64 4#usize × Usize) :
    sackRecentLoop a start «end» len acc i = ok r ↔
      Loop.LoopFold 4#usize
        (fun j x x' => x' = recordSackRecentStep a start «end» len j x) i acc r :=
  Loop.loopFold_iff (sackRecentLoop a start «end» len) 4#usize
    (fun j x x' => x' = recordSackRecentStep a start «end» len j x)
    (record_sack_recent_loop_done a start «end» len)
    (record_sack_recent_loop_step a start «end» len)
    i acc r

private theorem record_sack_recent_loop_eq
    (a : Array U64 4#usize) (start «end» : U64) (len : Usize) :
    arrive.Conn.record_sack_recent_loop a start «end» (recordSackRecentInit start) 1#usize
        0#usize len =
      ok (recordSackRecentPair a len start «end») := by
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have h4v : (4#usize).val = 4 := rfl
  change sackRecentLoop a start «end» len (recordSackRecentInit start, 1#usize) 0#usize =
    ok (recordSackRecentPair a len start «end»)
  rw [record_sack_recent_loop_iff]
  refine .step (by omega) rfl (usize_add_one_eq 0#usize 1#usize (by omega))
    (.step (by omega) rfl (usize_add_one_eq 1#usize 2#usize (by omega))
      (.step (by omega) rfl (usize_add_one_eq 2#usize 3#usize (by omega))
        (.step (by omega) rfl (usize_add_one_eq 3#usize 4#usize (by omega))
          (.done (by omega)))))

/-- The effect lemma of `Conn::record_sack_recent`, the only proof that unfolds
`arrive.Conn.record_sack_recent` or names `arrive.Conn.record_sack_recent_loop`. -/
theorem record_sack_recent_eq (self : conn.Conn B E) (start «end» : U64) :
    arrive.Conn.record_sack_recent iR iM eR eM self start «end» =
      ok (recordedSackRecent self start «end») := by
  have h04 : (0#usize).val < (4#usize).val := by
    have h0v : (0#usize).val = 0 := rfl
    have h4v : (4#usize).val = 4 := rfl
    omega
  have hinit : Array.update (Array.repeat 4#usize 0#u64) 0#usize start =
      ok (recordSackRecentInit start) :=
    array_update_eq (Array.repeat 4#usize 0#u64) 0#usize start h04
  rcases hpair : recordSackRecentPair self.incarnation.recv_cold.sack_recent
      self.incarnation.recv_cold.sack_recent_len start «end» with ⟨next, out⟩
  unfold arrive.Conn.record_sack_recent recordedSackRecent
  dsimp only
  rw [hinit, bind_ok, record_sack_recent_loop_eq, hpair, bind_ok]
  simp only [uncurry_apply_pair]

private theorem recordSackRecentInit_head (start : U64) :
    (recordSackRecentInit start).val[0]'(by
      rw [(recordSackRecentInit start).property]
      have h4 : (4#usize).val = 4 := rfl
      omega) = start := by
  unfold recordSackRecentInit
  have h0 : (0#usize).val = 0 := rfl
  simp only [Array.set_val_eq, h0, List.getElem_set_self]

private theorem recordSackRecentStep_inv
    (a : Array U64 4#usize) (start «end» : U64) (len i : Usize)
    (next next' : Array U64 4#usize) (out out' : Usize)
    (hlo : 1 ≤ out.val) (hhi : out.val ≤ 4)
    (hhead : next.val[0]'(by rw [next.property]; have h4 : (4#usize).val = 4 := rfl; omega) = start)
    (hstep : recordSackRecentStep a start «end» len i (next, out) = (next', out')) :
    (1 ≤ out'.val ∧ out'.val ≤ 4) ∧
      next'.val[0]'(by rw [next'.property]; have h4 : (4#usize).val = 4 := rfl; omega) = start := by
  unfold recordSackRecentStep at hstep
  dsimp only at hstep
  split at hstep
  · rename_i hact
    obtain ⟨_, _, hout4⟩ := hact
    split at hstep
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
      exact ⟨⟨hlo, hhi⟩, hhead⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
      refine ⟨?_, ?_⟩
      · rw [Library.usize_sat_add_val]
        have h1 : (1#usize).val = 1 := rfl
        have hmax : 4 ≤ Usize.max := four_le_usize_max
        omega
      · simp only [Array.set_val_eq, List.getElem_set_ne (by omega : out.val ≠ 0)]
        exact hhead
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
    exact ⟨⟨hlo, hhi⟩, hhead⟩

private theorem recordSackRecentPair_inv (a : Array U64 4#usize) (len : Usize)
    (start «end» : U64) (next : Array U64 4#usize) (out : Usize)
    (hpair : recordSackRecentPair a len start «end» = (next, out)) :
    (1 ≤ out.val ∧ out.val ≤ 4) ∧
      next.val[0]'(by rw [next.property]; have h4 : (4#usize).val = 4 := rfl; omega) = start := by
  unfold recordSackRecentPair at hpair
  dsimp only at hpair
  rcases h0 : recordSackRecentStep a start «end» len 0#usize (recordSackRecentInit start, 1#usize)
    with ⟨n0, o0⟩
  rcases h1 : recordSackRecentStep a start «end» len 1#usize (n0, o0) with ⟨n1, o1⟩
  rcases h2 : recordSackRecentStep a start «end» len 2#usize (n1, o1) with ⟨n2, o2⟩
  rcases h3 : recordSackRecentStep a start «end» len 3#usize (n2, o2) with ⟨n3, o3⟩
  rw [h0, h1, h2, h3] at hpair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have h1v : (1#usize).val = 1 := rfl
  obtain ⟨⟨b0_lo, b0_hi⟩, hh0⟩ := recordSackRecentStep_inv a start «end» len 0#usize
    (recordSackRecentInit start) n0 1#usize o0 (by omega) (by omega)
    (recordSackRecentInit_head start) h0
  obtain ⟨⟨b1_lo, b1_hi⟩, hh1⟩ := recordSackRecentStep_inv a start «end» len 1#usize
    n0 n1 o0 o1 b0_lo b0_hi hh0 h1
  obtain ⟨⟨b2_lo, b2_hi⟩, hh2⟩ := recordSackRecentStep_inv a start «end» len 2#usize
    n1 n2 o1 o2 b1_lo b1_hi hh1 h2
  exact recordSackRecentStep_inv a start «end» len 3#usize n2 n3 o2 o3 b2_lo b2_hi hh2 h3

/-- The output length `sack_recent_len` written by `recordSackRecentPair` is
always between `1` and `4`. -/
theorem recordSackRecentPair_len_bounds (a : Array U64 4#usize) (len : Usize)
    (start «end» : U64) (next : Array U64 4#usize) (out : Usize)
    (hpair : recordSackRecentPair a len start «end» = (next, out)) :
    1 ≤ out.val ∧ out.val ≤ 4 := by
  obtain ⟨hbounds, _⟩ := recordSackRecentPair_inv a len start «end» next out hpair
  exact hbounds

/-- The first slot of `sack_recent` written by `recordSackRecentPair` is always `start`. -/
theorem recordSackRecentPair_head (a : Array U64 4#usize) (len : Usize)
    (start «end» : U64) (next : Array U64 4#usize) (out : Usize)
    (hpair : recordSackRecentPair a len start «end» = (next, out)) :
    next.val[0]'(by rw [next.property]; have h4 : (4#usize).val = 4 := rfl; omega) = start := by
  obtain ⟨_, hhead⟩ := recordSackRecentPair_inv a len start «end» next out hpair
  exact hhead

/-- `recordedSackRecent` changes only `incarnation.recv_cold.sack_recent` and
`incarnation.recv_cold.sack_recent_len`. -/
theorem recordedSackRecent_frame (self : conn.Conn B E) (start «end» : U64) :
    recordedSackRecent self start «end» =
      { self with
        incarnation :=
          { self.incarnation with
            recv_cold :=
              { self.incarnation.recv_cold with
                sack_recent :=
                  (recordedSackRecent self start «end»).incarnation.recv_cold.sack_recent,
                sack_recent_len :=
                  (recordedSackRecent self start «end»).incarnation.recv_cold.sack_recent_len } } } := by
  unfold recordedSackRecent
  rcases hpair : recordSackRecentPair self.incarnation.recv_cold.sack_recent
    self.incarnation.recv_cold.sack_recent_len start «end» with ⟨next, out⟩
  simp only

/-- `sack_recent_len` after `record_sack_recent` is always between `1` and `4`. -/
theorem recordedSackRecent_len_bounds (self : conn.Conn B E) (start «end» : U64) :
    1 ≤ (recordedSackRecent self start «end»).incarnation.recv_cold.sack_recent_len.val ∧
      (recordedSackRecent self start «end»).incarnation.recv_cold.sack_recent_len.val ≤ 4 := by
  unfold recordedSackRecent
  rcases hpair : recordSackRecentPair self.incarnation.recv_cold.sack_recent
    self.incarnation.recv_cold.sack_recent_len start «end» with ⟨next, out⟩
  simp only
  exact recordSackRecentPair_len_bounds self.incarnation.recv_cold.sack_recent
    self.incarnation.recv_cold.sack_recent_len start «end» next out hpair

/-- The first slot of `sack_recent` after `record_sack_recent` is always `start`. -/
theorem recordedSackRecent_head (self : conn.Conn B E) (start «end» : U64) :
    (recordedSackRecent self start «end»).incarnation.recv_cold.sack_recent.val[0]'(by
      rw [(recordedSackRecent self start «end»).incarnation.recv_cold.sack_recent.property]
      have h4 : (4#usize).val = 4 := rfl
      omega) = start := by
  unfold recordedSackRecent
  rcases hpair : recordSackRecentPair self.incarnation.recv_cold.sack_recent
    self.incarnation.recv_cold.sack_recent_len start «end» with ⟨next, out⟩
  simp only
  exact recordSackRecentPair_head self.incarnation.recv_cold.sack_recent
    self.incarnation.recv_cold.sack_recent_len start «end» next out hpair

end TcpEffect
