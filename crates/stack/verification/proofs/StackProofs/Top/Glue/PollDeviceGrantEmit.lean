import IpLayer.Top.HostWrap
import UdpLayer.Top.Returns
import LinkLayer.Top.Written
import StackProofs.Top.Glue.PollDeviceGrantLengths
import FictionetStack.Groups.tx_LowerStep_frame_len

/-! # Prefix localization and exact writeback for native TX emitters

Every native `tx.Stack.emit_*` function (`emit_link`, `emit_ip`, `emit_lower`,
`emit_tcp_ip`, `emit_tcp_eth`, `emit_udp_ip`, `emit_udp_eth`) is prefix-local on
the requested frame length: given any granted slice `buf` with `reqLen ≤ buf.len`,
each emitter produces the exact same next stack and transport state as when run on
the exact used prefix `buf[..reqLen]`, writes the exact `reqLen`-byte wire frame
into `buf[..reqLen]`, and leaves the trailing bytes `buf[reqLen..]` untouched. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_link (HEADER)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-! ## Section 1: Exact used-extent prefix and native writeback algebra -/

private theorem usize_le_slice_length {buf : Slice U8} {len : Usize} (h : len ≤ buf.len) :
    len.val ≤ buf.length := by
  have hVal : len.val ≤ buf.len.val := h
  simpa only [Slice.len_val] using hVal

private theorem usize_val_le_max (u : Usize) : u.val ≤ Usize.max := by scalar_tac

/-- Exact `len`-byte prefix of a granted slice `buf` with `len ≤ buf.len`. -/
def grantUsedPrefix (buf : Slice U8) (len : Usize) (enough : len ≤ buf.len) : Slice U8 :=
  Slice.from (buf.val.take len.val) (by
    rw [List.length_take_of_le (usize_le_slice_length enough)]
    exact usize_val_le_max len)

/-- Native writeback of an emitted prefix into the original granted slice `buf`:
replaces the leading `emitted.length` octets with `emitted` and leaves any
excess tail untouched. -/
def grantWriteback (buf emitted : Slice U8) : Slice U8 :=
  buf.setSlice! 0 emitted.val

theorem grantUsedPrefix_val (buf : Slice U8) (len : Usize) (enough : len ≤ buf.len) :
    (grantUsedPrefix buf len enough).val = buf.val.take len.val := by
  simp only [grantUsedPrefix, Slice.from_val]

theorem grantUsedPrefix_length (buf : Slice U8) (len : Usize) (enough : len ≤ buf.len) :
    (grantUsedPrefix buf len enough).length = len.val := by
  change (grantUsedPrefix buf len enough).val.length = len.val
  rw [grantUsedPrefix_val]
  exact List.length_take_of_le (usize_le_slice_length enough)

theorem grantUsedPrefix_len (buf : Slice U8) (len : Usize) (enough : len ≤ buf.len) :
    (grantUsedPrefix buf len enough).len = len :=
  UScalar.eq_of_val_eq (grantUsedPrefix_length buf len enough)

theorem grantUsedPrefix_eq_self (buf : Slice U8) (len : Usize) (exact : buf.len = len) :
    grantUsedPrefix buf len (le_of_eq exact.symm) = buf := by
  apply Slice.ext
  have hLen : len.val = buf.val.length := by
    have h := congrArg UScalar.val exact.symm
    simpa only [Slice.len_val] using h
  rw [grantUsedPrefix_val, hLen, List.take_length]

theorem grantWriteback_length (buf emitted : Slice U8) :
    (grantWriteback buf emitted).length = buf.length :=
  Slice.setSlice!_length buf 0 emitted.val

theorem grantWriteback_len (buf emitted : Slice U8) :
    (grantWriteback buf emitted).len = buf.len :=
  UScalar.eq_of_val_eq (grantWriteback_length buf emitted)

theorem grantWriteback_val {buf emitted : Slice U8} (fit : emitted.length ≤ buf.length) :
    (grantWriteback buf emitted).val = emitted.val ++ buf.val.drop emitted.length := by
  have hMin : min emitted.val.length (buf.val.length - 0) = emitted.val.length := by
    change emitted.val.length ≤ buf.val.length at fit
    omega
  simp only [grantWriteback, Slice.setSlice!_val, List.setSlice!, hMin,
    List.take_zero, List.nil_append, Nat.zero_add, List.take_length]

theorem grantWriteback_take {buf emitted : Slice U8} (fit : emitted.length ≤ buf.length) :
    (grantWriteback buf emitted).val.take emitted.length = emitted.val := by
  rw [grantWriteback_val fit]
  exact List.take_left' rfl

theorem grantWriteback_drop {buf emitted : Slice U8} (fit : emitted.length ≤ buf.length) :
    (grantWriteback buf emitted).val.drop emitted.length = buf.val.drop emitted.length := by
  rw [grantWriteback_val fit]
  exact List.drop_left' rfl

theorem grantWriteback_usedPrefix (buf : Slice U8) (len : Usize) (enough : len ≤ buf.len) :
    grantWriteback buf (grantUsedPrefix buf len enough) = buf := by
  apply Slice.ext
  have hLen : len.val ≤ buf.length := usize_le_slice_length enough
  have hPre : (grantUsedPrefix buf len enough).length = len.val :=
    grantUsedPrefix_length buf len enough
  rw [grantWriteback_val (by rw [hPre]; exact hLen), hPre, grantUsedPrefix_val]
  exact List.take_append_drop len.val buf.val

theorem grantWriteback_eq_self {buf emitted : Slice U8} (same : emitted.length = buf.length) :
    grantWriteback buf emitted = emitted := by
  apply Slice.ext
  rw [grantWriteback_val (le_of_eq same)]
  have hDrop : buf.val.drop emitted.length = [] := List.drop_eq_nil_of_le (le_of_eq same.symm)
  rw [hDrop, List.append_nil]

private theorem list_slice_take_prefix {α : Type _} (l : List α) {a b n : Nat} (hb : b ≤ n) :
    (l.take n).slice a b = l.slice a b := by
  rw [List.slice, List.slice, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem list_setSlice_eq_append {α : Type _} (l v : List α) {a : Nat}
    (hFit : a + v.length ≤ l.length) :
    l.setSlice! a v = l.take a ++ v ++ l.drop (a + v.length) := by
  have hMin : min v.length (l.length - a) = v.length := by omega
  simp only [List.setSlice!, hMin, List.take_length, List.append_assoc]

private theorem list_setSlice_prefix_comm {α : Type _} (buf pre v : List α) {a n : Nat}
    (hPreLen : pre.length = n) (hFit : n ≤ buf.length) (hSub : a + v.length ≤ n) :
    (buf.setSlice! 0 pre).setSlice! a v = buf.setSlice! 0 (pre.setSlice! a v) := by
  have hCur : buf.setSlice! 0 pre = pre ++ buf.drop n := by
    rw [list_setSlice_eq_append buf pre (by omega)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add, hPreLen]
  have hCurLen : (buf.setSlice! 0 pre).length = buf.length := List.length_setSlice! buf 0 pre
  have hOutLen : (pre.setSlice! a v).length = n := by rw [List.length_setSlice!, hPreLen]
  have hLhs : (buf.setSlice! 0 pre).setSlice! a v =
      (pre ++ buf.drop n).take a ++ v ++ (pre ++ buf.drop n).drop (a + v.length) := by
    rw [list_setSlice_eq_append (buf.setSlice! 0 pre) v (by omega), hCur]
  have hRhs : buf.setSlice! 0 (pre.setSlice! a v) =
      (pre.take a ++ v ++ pre.drop (a + v.length)) ++ buf.drop n := by
    rw [list_setSlice_eq_append buf (pre.setSlice! a v) (by omega), hOutLen,
      list_setSlice_eq_append pre v (by omega)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
  rw [hLhs, hRhs, List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]

private theorem index_mut_range_grantWriteback
    {buf pre : Slice U8} {a b len : Usize}
    (hPreLen : pre.length = len.val) (hFit : len ≤ buf.len)
    (hab : a ≤ b) (hbl : b ≤ len) :
    ∃ sub backCur backPre,
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) (grantWriteback buf pre)
        { start := a, «end» := b } = ok (sub, backCur) ∧
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) pre
        { start := a, «end» := b } = ok (sub, backPre) ∧
      sub.length = b.val - a.val ∧
      ∀ v : Slice U8, v.length = sub.length →
        (backPre v).length = len.val ∧ backCur v = grantWriteback buf (backPre v) := by
  have hFitVal : len.val ≤ buf.length := usize_le_slice_length hFit
  have hAB : a.val ≤ b.val := hab
  have hBL : b.val ≤ len.val := hbl
  have hPreFit : pre.length ≤ buf.length := by omega
  have hCurLen : (grantWriteback buf pre).length = buf.length := grantWriteback_length buf pre
  have hBoundsCur : a.val ≤ b.val ∧ b.val ≤ (grantWriteback buf pre).length := ⟨hAB, by omega⟩
  have hBoundsPre : a.val ≤ b.val ∧ b.val ≤ pre.length := ⟨hAB, by omega⟩
  have hSliceEq : (grantWriteback buf pre).val.slice a.val b.val = pre.val.slice a.val b.val := by
    have hTake := grantWriteback_take hPreFit
    rw [← list_slice_take_prefix (grantWriteback buf pre).val (n := pre.length) (by omega), hTake]
  have hSubLen : (pre.val.slice a.val b.val).length = b.val - a.val := by
    rw [List.slice_length]
    change min (pre.length - a.val) (b.val - a.val) = b.val - a.val
    omega
  refine ⟨Slice.from (pre.val.slice a.val b.val) (by
      rw [hSubLen]; exact Nat.le_trans (Nat.sub_le _ _) (usize_val_le_max b)),
    fun v => (grantWriteback buf pre).setSlice! a.val v.val,
    fun v => pre.setSlice! a.val v.val, ?_, ?_, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    rw [ite_eq_left ⟨hab, hBoundsCur.2⟩]
    congr 1; apply Prod.ext
    · apply Slice.ext; simpa only [Slice.from_val] using hSliceEq
    · rfl
  · rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    rw [ite_eq_left ⟨hab, hBoundsPre.2⟩]
    rfl
  · change (Slice.from (pre.val.slice a.val b.val) _).val.length = b.val - a.val
    simpa only [Slice.from_val] using hSubLen
  · intro v hv
    refine ⟨(Slice.setSlice!_length pre a.val v.val).trans hPreLen, ?_⟩
    apply Slice.ext
    have hSub : a.val + v.val.length ≤ len.val := by
      have hSub' : (Slice.from (pre.val.slice a.val b.val)
          (by rw [hSubLen]; exact Nat.le_trans (Nat.sub_le _ _) (usize_val_le_max b))).length = b.val - a.val := by
        change (Slice.from (pre.val.slice a.val b.val) _).val.length = b.val - a.val
        simpa only [Slice.from_val] using hSubLen
      change v.val.length = _ at hv
      omega
    simpa only [grantWriteback, Slice.setSlice!_val] using
      list_setSlice_prefix_comm buf.val pre.val v.val hPreLen hFitVal hSub

private theorem index_mut_range_to_grantWriteback
    {buf pre : Slice U8} {b len : Usize}
    (hPreLen : pre.length = len.val) (hFit : len ≤ buf.len) (hbl : b ≤ len) :
    ∃ sub backCur backPre,
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) (grantWriteback buf pre)
        { «end» := b } = ok (sub, backCur) ∧
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) pre
        { «end» := b } = ok (sub, backPre) ∧
      sub.length = b.val ∧
      ∀ v : Slice U8, v.length = sub.length →
        (backPre v).length = len.val ∧ backCur v = grantWriteback buf (backPre v) := by
  have hFitVal : len.val ≤ buf.length := usize_le_slice_length hFit
  have hBL : b.val ≤ len.val := hbl
  have hPreFit : pre.length ≤ buf.length := by omega
  have hCurLen : (grantWriteback buf pre).length = buf.length := grantWriteback_length buf pre
  have hBoundsCur : b.val ≤ (grantWriteback buf pre).length := by omega
  have hBoundsPre : b.val ≤ pre.length := by omega
  have hSliceEq : (grantWriteback buf pre).val.slice 0 b.val = pre.val.slice 0 b.val := by
    have hTake := grantWriteback_take hPreFit
    rw [← list_slice_take_prefix (grantWriteback buf pre).val (n := pre.length) (by omega), hTake]
  have hSubLen : (pre.val.slice 0 b.val).length = b.val := by
    rw [List.slice_length]
    change min (pre.length - 0) (b.val - 0) = b.val
    omega
  refine ⟨Slice.from (pre.val.slice 0 b.val) (by rw [hSubLen]; exact usize_val_le_max b),
    fun v => (grantWriteback buf pre).setSlice! 0 v.val,
    fun v => pre.setSlice! 0 v.val, ?_, ?_, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    have hC : b.val ≤ (grantWriteback buf pre).val.length := hBoundsCur
    rw [ite_eq_left hC]
    congr 1; apply Prod.ext
    · apply Slice.ext; simpa only [Slice.from_val] using hSliceEq
    · rfl
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    have hP : b.val ≤ pre.val.length := hBoundsPre
    rw [ite_eq_left hP]
    rfl
  · change (Slice.from (pre.val.slice 0 b.val) _).val.length = b.val
    simpa only [Slice.from_val] using hSubLen
  · intro v hv
    refine ⟨(Slice.setSlice!_length pre 0 v.val).trans hPreLen, ?_⟩
    apply Slice.ext
    have hSub : 0 + v.val.length ≤ len.val := by
      have hSub' : (Slice.from (pre.val.slice 0 b.val)
          (by rw [hSubLen]; exact usize_val_le_max b)).length = b.val := by
        change (Slice.from (pre.val.slice 0 b.val) _).val.length = b.val
        simpa only [Slice.from_val] using hSubLen
      change v.val.length = _ at hv
      omega
    simpa only [grantWriteback, Slice.setSlice!_val] using
      list_setSlice_prefix_comm buf.val pre.val v.val hPreLen hFitVal hSub

/-! ## Section 2: Exact prefix localization for all 6 native emitters -/

section PrefixLocal

variable {im : IpMemory} {TM UM B G C O U P Rows Addr : Type}

/-- `tx.Stack.emit_link` on any `buf` with `plan.frame_len ≤ buf.len` agrees with
running on `grantUsedPrefix buf plan.frame_len enough` and writes back via
`grantWriteback`. -/
theorem emit_link_prefix_local {s s' : stackOn! lm im} {plan : tx.LinkPlan} {buf bytes : Slice U8}
    (enough : plan.frame_len ≤ buf.len)
    (returned : tx.Stack.emit_link lm.mem im.mem s plan buf = ok (s', bytes)) :
    ∃ emitted : Slice U8,
      emitted.len = plan.frame_len ∧
      tx.Stack.emit_link lm.mem im.mem s plan (grantUsedPrefix buf plan.frame_len enough) = ok (s', emitted) ∧
      bytes = grantWriteback buf emitted := by
  let pre := grantUsedPrefix buf plan.frame_len enough
  have hPreLen : pre.length = plan.frame_len.val := grantUsedPrefix_length buf plan.frame_len enough
  have hPreLenU : pre.len = plan.frame_len := grantUsedPrefix_len buf plan.frame_len enough
  have hBufEq : buf = grantWriteback buf pre := (grantWriteback_usedPrefix buf plan.frame_len enough).symm
  change ∃ emitted, emitted.len = plan.frame_len ∧
    tx.Stack.emit_link lm.mem im.mem s plan pre = ok (s', emitted) ∧ bytes = grantWriteback buf emitted
  unfold tx.Stack.emit_link at returned ⊢
  by_cases hPlan : plan.len ≤ plan.frame_len
  · simp only [hPlan, enough, hPreLenU, le_refl, decide_true, Bool.and_self, ↓reduceIte] at returned ⊢
    obtain ⟨_, _, backPre, hCur, hPre, _, hBack⟩ :=
      index_mut_range_to_grantWriteback hPreLen enough hPlan
    rw [hBufEq, hCur, Std.bind_ok, uncurry_apply_pair] at returned
    rw [hPre, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨⟨_, s1⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨_, hProg, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨_, hPad, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨_, hSync, returned⟩ := Library.bind_ok_inv returned
    cases Library.ok_inj returned
    obtain ⟨hPre1Len, hCur1Eq⟩ := hBack s1 (LinkLayerTop.Written.emit hEmit).length
    by_cases hLt : plan.len < plan.frame_len
    · simp only [hLt, ↓reduceIte] at hPad
      obtain ⟨_, _, backPre2, hCur2, hPre2, _, hBack2⟩ :=
        index_mut_range_grantWriteback hPre1Len enough hPlan le_rfl
      rw [hCur1Eq, hCur2, Std.bind_ok, uncurry_apply_pair] at hPad
      obtain ⟨s3, hFill, hPad⟩ := Library.bind_ok_inv hPad
      cases Library.ok_inj hPad
      obtain ⟨hPre2Len, hCur2Eq⟩ := hBack2 s3 (slice_fill_zero_length hFill)
      refine ⟨backPre2 s3, UScalar.eq_of_val_eq hPre2Len, ?_, hCur2Eq⟩
      rw [hEmit, Std.bind_ok, uncurry_apply_pair, hProg, Std.bind_ok]
      simp only [hLt, ↓reduceIte]
      rw [hPre2, Std.bind_ok, uncurry_apply_pair, hFill, Std.bind_ok, Std.bind_ok, hSync, Std.bind_ok]
    · simp only [hLt, ↓reduceIte] at hPad
      cases Library.ok_inj hPad
      refine ⟨backPre s1, UScalar.eq_of_val_eq hPre1Len, ?_, hCur1Eq⟩
      rw [hEmit, Std.bind_ok, uncurry_apply_pair, hProg, Std.bind_ok]
      simp only [hLt, ↓reduceIte]
      rw [Std.bind_ok, hSync, Std.bind_ok]
  · simp only [hPlan, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at returned ⊢
    cases Library.ok_inj returned
    exact ⟨pre, hPreLenU, rfl, hBufEq⟩

/-- `tx.Stack.emit_ip` on any `buf` with `plan.frame_len ≤ buf.len` agrees with
running on `grantUsedPrefix buf plan.frame_len enough` and writes back via
`grantWriteback`. -/
theorem emit_ip_prefix_local {s s' : stackOn! lm im} {plan : tx.IpOnlyPlan} {buf bytes : Slice U8}
    (enough : plan.frame_len ≤ buf.len)
    (returned : tx.Stack.emit_ip lm.mem im.mem s plan buf = ok (s', bytes)) :
    ∃ emitted : Slice U8,
      emitted.len = plan.frame_len ∧
      tx.Stack.emit_ip lm.mem im.mem s plan (grantUsedPrefix buf plan.frame_len enough) = ok (s', emitted) ∧
      bytes = grantWriteback buf emitted := by
  let pre := grantUsedPrefix buf plan.frame_len enough
  have hPreLen : pre.length = plan.frame_len.val := grantUsedPrefix_length buf plan.frame_len enough
  have hPreLenU : pre.len = plan.frame_len := grantUsedPrefix_len buf plan.frame_len enough
  have hBufEq : buf = grantWriteback buf pre := (grantWriteback_usedPrefix buf plan.frame_len enough).symm
  change ∃ emitted, emitted.len = plan.frame_len ∧
    tx.Stack.emit_ip lm.mem im.mem s plan pre = ok (s', emitted) ∧ bytes = grantWriteback buf emitted
  unfold tx.Stack.emit_ip at returned ⊢
  by_cases hPlan : plan.link_len ≤ plan.total ∧ plan.total ≤ plan.frame_len
  · obtain ⟨hLink, hTot⟩ := hPlan
    simp only [hLink, hTot, enough, hPreLenU, le_refl, decide_true, Bool.and_self, ↓reduceIte] at returned ⊢
    obtain ⟨_, _, _, hCur, hPre, _, hBack⟩ :=
      index_mut_range_grantWriteback hPreLen enough hLink hTot
    rw [hBufEq, hCur, Std.bind_ok, uncurry_apply_pair] at returned
    obtain ⟨⟨_, s1⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨hPre1Len, hCur1Eq⟩ := hBack s1 (IpLayerTop.emit_length hEmit)
    obtain ⟨_, _, backPre2, hCur2, hPre2, _, hBack2⟩ :=
      index_mut_range_to_grantWriteback hPre1Len enough hTot
    rw [hCur1Eq, hCur2, Std.bind_ok, uncurry_apply_pair] at returned
    obtain ⟨⟨_, s3⟩, hWrap, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨hPre2Len, hCur2Eq⟩ := hBack2 s3 (LinkLayerTop.Written.wrap hWrap).length
    obtain ⟨_, hPad, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨_, hSync, returned⟩ := Library.bind_ok_inv returned
    cases Library.ok_inj returned
    by_cases hLt : plan.total < plan.frame_len
    · simp only [hLt, ↓reduceIte] at hPad
      obtain ⟨_, _, backPre3, hCur3, hPre3, _, hBack3⟩ :=
        index_mut_range_grantWriteback hPre2Len enough hTot le_rfl
      rw [hCur2Eq, hCur3, Std.bind_ok, uncurry_apply_pair] at hPad
      obtain ⟨s5, hFill, hPad⟩ := Library.bind_ok_inv hPad
      cases Library.ok_inj hPad
      obtain ⟨hPre3Len, hCur3Eq⟩ := hBack3 s5 (slice_fill_zero_length hFill)
      refine ⟨backPre3 s5, UScalar.eq_of_val_eq hPre3Len, ?_, hCur3Eq⟩
      rw [hPre, Std.bind_ok, uncurry_apply_pair, hEmit, Std.bind_ok, uncurry_apply_pair,
        hPre2, Std.bind_ok, uncurry_apply_pair, hWrap, Std.bind_ok, uncurry_apply_pair]
      simp only [hLt, ↓reduceIte]
      rw [hPre3, Std.bind_ok, uncurry_apply_pair, hFill, Std.bind_ok, Std.bind_ok, hSync, Std.bind_ok]
    · simp only [hLt, ↓reduceIte] at hPad
      cases Library.ok_inj hPad
      refine ⟨backPre2 s3, UScalar.eq_of_val_eq hPre2Len, ?_, hCur2Eq⟩
      rw [hPre, Std.bind_ok, uncurry_apply_pair, hEmit, Std.bind_ok, uncurry_apply_pair,
        hPre2, Std.bind_ok, uncurry_apply_pair, hWrap, Std.bind_ok, uncurry_apply_pair]
      simp only [hLt, ↓reduceIte]
      rw [Std.bind_ok, hSync, Std.bind_ok]
  · have hCond : ((decide (plan.link_len ≤ plan.total) && decide (plan.total ≤ plan.frame_len)) = false) := by
      by_cases h1 : plan.link_len ≤ plan.total
      · have h2 : ¬ plan.total ≤ plan.frame_len := fun h2 => hPlan ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    simp only [hCond, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at returned ⊢
    cases Library.ok_inj returned
    exact ⟨pre, hPreLenU, rfl, hBufEq⟩

/-- `tx.Stack.emit_lower` on any `buf` with `len ≤ buf.len` (where
`tx.LowerStep.frame_len step = ok len`) is prefix-local on `buf[..len]`. -/
theorem emit_lower_prefix_local {s s' : stackOn! lm im} {step : tx.LowerStep} {len : Usize}
    {buf bytes : Slice U8}
    (hLen : tx.LowerStep.frame_len step = ok len) (enough : len ≤ buf.len)
    (returned : tx.Stack.emit_lower lm.mem im.mem s step buf = ok (s', bytes)) :
    ∃ emitted : Slice U8,
      emitted.len = len ∧
      tx.Stack.emit_lower lm.mem im.mem s step (grantUsedPrefix buf len enough) = ok (s', emitted) ∧
      bytes = grantWriteback buf emitted := by
  cases step with
  | Link plan =>
    cases Library.ok_inj hLen
    exact emit_link_prefix_local enough returned
  | Ip plan =>
    cases Library.ok_inj hLen
    exact emit_ip_prefix_local enough returned

/-- `tx.Stack.emit_tcp_ip` on any `buf` with `plan.total ≤ buf.len` is
prefix-local on `buf[..plan.total]`. -/
theorem emit_tcp_ip_prefix_local
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {s s' : stackOn! lm im} {host host' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf bytes : Slice U8}
    (enough : plan.total ≤ buf.len)
    (returned : tx.Stack.emit_tcp_ip lm.mem im.mem tcp s host plan buf = ok (s', host', bytes)) :
    ∃ emitted : Slice U8,
      emitted.len = plan.total ∧
      tx.Stack.emit_tcp_ip lm.mem im.mem tcp s host plan (grantUsedPrefix buf plan.total enough) =
        ok (s', host', emitted) ∧
      bytes = grantWriteback buf emitted := by
  let pre := grantUsedPrefix buf plan.total enough
  have hPreLen : pre.length = plan.total.val := grantUsedPrefix_length buf plan.total enough
  have hPreLenU : pre.len = plan.total := grantUsedPrefix_len buf plan.total enough
  have hBufEq : buf = grantWriteback buf pre := (grantWriteback_usedPrefix buf plan.total enough).symm
  change ∃ emitted, emitted.len = plan.total ∧
    tx.Stack.emit_tcp_ip lm.mem im.mem tcp s host plan pre = ok (s', host', emitted) ∧
    bytes = grantWriteback buf emitted
  unfold tx.Stack.emit_tcp_ip at returned ⊢
  simp only [enough, hPreLenU, le_refl, ↓reduceIte] at returned ⊢
  obtain ⟨packet, _, backPre, hCur, hPre, _, hBack⟩ :=
    index_mut_range_to_grantWriteback hPreLen enough le_rfl
  rw [hBufEq, hCur, Std.bind_ok, uncurry_apply_pair] at returned
  rw [hPre, Std.bind_ok, uncurry_apply_pair]
  by_cases hHdr : plan.hdr_len ≤ packet.len
  · simp only [hHdr, ↓reduceIte] at returned ⊢
    obtain ⟨⟨_, backPkt⟩, hSub, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨_, s1⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    have hPkt1Len : (backPkt s1).length = packet.length := (Counted.len_index_mut_range hSub).2.2 s1
    obtain ⟨hPre1Len, hCur1Eq⟩ := hBack (backPkt s1) hPkt1Len
    obtain ⟨_, _, backPre2, hCur2, hPre2, _, hBack2⟩ :=
      index_mut_range_to_grantWriteback hPre1Len enough le_rfl
    rw [hCur1Eq, hCur2, Std.bind_ok, uncurry_apply_pair] at returned
    obtain ⟨⟨_, s3⟩, hWrap, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    cases Library.ok_inj returned
    obtain ⟨hPre2Len, hCur2Eq⟩ := hBack2 s3 (IpLayerTop.wrap_length (IpLayerTop.wrap_of_bare hWrap))
    refine ⟨backPre2 s3, UScalar.eq_of_val_eq hPre2Len, ?_, hCur2Eq⟩
    rw [hSub, Std.bind_ok, uncurry_apply_pair, hEmit, Std.bind_ok, uncurry_apply_pair,
      hPre2, Std.bind_ok, uncurry_apply_pair, hWrap, Std.bind_ok, uncurry_apply_pair]
  · simp only [hHdr, ↓reduceIte] at returned ⊢
    cases Library.ok_inj returned
    obtain ⟨hPre1Len, hCur1Eq⟩ := hBack packet rfl
    exact ⟨backPre packet, UScalar.eq_of_val_eq hPre1Len, rfl, hCur1Eq⟩

/-- `tx.Stack.emit_tcp_eth` on any `buf` with `plan.frame_len ≤ buf.len` is
prefix-local on `buf[..plan.frame_len]`. -/
theorem emit_tcp_eth_prefix_local
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {s s' : stackOn! lm im} {host host' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf bytes : Slice U8}
    (enough : plan.frame_len ≤ buf.len)
    (returned : tx.Stack.emit_tcp_eth lm.mem im.mem tcp s host plan buf = ok (s', host', bytes)) :
    ∃ emitted : Slice U8,
      emitted.len = plan.frame_len ∧
      tx.Stack.emit_tcp_eth lm.mem im.mem tcp s host plan (grantUsedPrefix buf plan.frame_len enough) =
        ok (s', host', emitted) ∧
      bytes = grantWriteback buf emitted := by
  let pre := grantUsedPrefix buf plan.frame_len enough
  have hPreLen : pre.length = plan.frame_len.val := grantUsedPrefix_length buf plan.frame_len enough
  have hPreLenU : pre.len = plan.frame_len := grantUsedPrefix_len buf plan.frame_len enough
  have hBufEq : buf = grantWriteback buf pre := (grantWriteback_usedPrefix buf plan.frame_len enough).symm
  change ∃ emitted, emitted.len = plan.frame_len ∧
    tx.Stack.emit_tcp_eth lm.mem im.mem tcp s host plan pre = ok (s', host', emitted) ∧
    bytes = grantWriteback buf emitted
  unfold tx.Stack.emit_tcp_eth at returned ⊢
  by_cases hPlan : HEADER ≤ plan.hdr_len ∧ plan.hdr_len ≤ plan.total ∧ plan.total ≤ plan.frame_len
  · obtain ⟨hL, hH, hF⟩ := hPlan
    simp only [hL, hH, hF, enough, hPreLenU, le_refl, decide_true, Bool.and_self, ↓reduceIte] at returned ⊢
    obtain ⟨out1, _, backPre, hCur, hPre, _, hBack⟩ :=
      index_mut_range_to_grantWriteback hPreLen enough le_rfl
    rw [hBufEq, hCur, Std.bind_ok, uncurry_apply_pair] at returned
    rw [hPre, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨⟨_, back1⟩, h1, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨_, s1⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨_, _⟩, h2, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨_, s3⟩, hWrap, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨_, out3⟩, hLink, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    have hOut2Len : (back1 s1).length = out1.length := (Counted.len_index_mut_range h1).2.2 s1
    have hOut3Len : out3.length = out1.length := by
      cases hHop : plan.link_request.next_hop with
      | V4 _ =>
        simp only [hHop] at hLink
        obtain ⟨⟨_, _⟩, h3, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨_, _, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨s6, _, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨⟨_, _⟩, h4, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨_, _, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨s9, _, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨⟨_, _⟩, h5, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨_, _, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨s12, _, hLink⟩ := Library.bind_ok_inv hLink
        cases (Library.ok_pair_inj hLink).2
        exact ((Counted.len_index_mut_range h5).2.2 s12).trans
          (((Counted.len_index_mut_range h4).2.2 s9).trans
            (((Counted.len_index_mut_range h3).2.2 s6).trans
              (((Counted.len_index_mut_range h2).2.2 s3).trans hOut2Len)))
      | V6 _ =>
        simp only [hHop] at hLink
        obtain ⟨⟨_, _⟩, h3, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨⟨_, s5⟩, _, hLink⟩ := Library.bind_ok_inv hLink
        obtain ⟨_, _, hLink⟩ := Library.bind_ok_inv hLink
        cases (Library.ok_pair_inj hLink).2
        exact ((Counted.len_index_mut_range_to h3).2.2 s5).trans
          (((Counted.len_index_mut_range h2).2.2 s3).trans hOut2Len)
    rw [h1, Std.bind_ok, uncurry_apply_pair, hEmit, Std.bind_ok, uncurry_apply_pair,
      h2, Std.bind_ok, uncurry_apply_pair, hWrap, Std.bind_ok, uncurry_apply_pair,
      hLink, Std.bind_ok, uncurry_apply_pair]
    by_cases hPad : plan.total < out3.len
    · simp only [hPad, ↓reduceIte] at returned ⊢
      obtain ⟨⟨_, b3⟩, h3, returned⟩ := Library.bind_ok_inv returned
      simp only [uncurry_apply_pair] at returned
      obtain ⟨s5, hFill, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      have hOut4Len : (b3 s5).length = out1.length :=
        ((Counted.len_index_mut_range_from h3).2 s5).trans hOut3Len
      obtain ⟨hPreFinLen, hCurFinEq⟩ := hBack (b3 s5) hOut4Len
      refine ⟨backPre (b3 s5), UScalar.eq_of_val_eq hPreFinLen, ?_, hCurFinEq⟩
      rw [h3, Std.bind_ok, uncurry_apply_pair, hFill, Std.bind_ok]
    · simp only [hPad, ↓reduceIte] at returned ⊢
      cases Library.ok_inj returned
      obtain ⟨hPreFinLen, hCurFinEq⟩ := hBack out3 hOut3Len
      exact ⟨backPre out3, UScalar.eq_of_val_eq hPreFinLen, rfl, hCurFinEq⟩
  · have hCond :
        (((decide (HEADER ≤ plan.hdr_len) && decide (plan.hdr_len ≤ plan.total)) &&
          decide (plan.total ≤ plan.frame_len)) = false) := by
      by_cases h1 : HEADER ≤ plan.hdr_len
      · by_cases h2 : plan.hdr_len ≤ plan.total
        · have h3 : ¬ plan.total ≤ plan.frame_len := fun h3 => hPlan ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    simp only [hCond, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at returned ⊢
    cases Library.ok_inj returned
    exact ⟨pre, hPreLenU, rfl, hBufEq⟩

/-- `tx.Stack.emit_udp_ip` on any `buf` with `plan.total ≤ buf.len` is
prefix-local on `buf[..plan.total]`. -/
theorem emit_udp_ip_prefix_local
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {s s' : stackOn! lm im} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buf bytes : Slice U8}
    (enough : plan.total ≤ buf.len)
    (returned : tx.Stack.emit_udp_ip lm.mem im.mem udp s host plan buf = ok (s', host', bytes)) :
    ∃ emitted : Slice U8,
      emitted.len = plan.total ∧
      tx.Stack.emit_udp_ip lm.mem im.mem udp s host plan (grantUsedPrefix buf plan.total enough) =
        ok (s', host', emitted) ∧
      bytes = grantWriteback buf emitted := by
  let pre := grantUsedPrefix buf plan.total enough
  have hPreLen : pre.length = plan.total.val := grantUsedPrefix_length buf plan.total enough
  have hPreLenU : pre.len = plan.total := grantUsedPrefix_len buf plan.total enough
  have hBufEq : buf = grantWriteback buf pre := (grantWriteback_usedPrefix buf plan.total enough).symm
  change ∃ emitted, emitted.len = plan.total ∧
    tx.Stack.emit_udp_ip lm.mem im.mem udp s host plan pre = ok (s', host', emitted) ∧
    bytes = grantWriteback buf emitted
  unfold tx.Stack.emit_udp_ip at returned ⊢
  by_cases hHdr : plan.hdr_len ≤ plan.total
  · simp only [hHdr, enough, hPreLenU, le_refl, decide_true, Bool.and_self, ↓reduceIte] at returned ⊢
    obtain ⟨_, _, _, hCur, hPre, _, hBack⟩ :=
      index_mut_range_grantWriteback hPreLen enough hHdr le_rfl
    rw [hBufEq, hCur, Std.bind_ok, uncurry_apply_pair] at returned
    obtain ⟨⟨_, s1⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨hPre1Len, hCur1Eq⟩ := hBack s1 (UdpLayerTop.udp_emit_length hEmit)
    obtain ⟨_, _, backPre2, hCur2, hPre2, _, hBack2⟩ :=
      index_mut_range_to_grantWriteback hPre1Len enough le_rfl
    rw [hCur1Eq, hCur2, Std.bind_ok, uncurry_apply_pair] at returned
    obtain ⟨⟨_, s3⟩, hWrap, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    cases Library.ok_inj returned
    obtain ⟨hPre2Len, hCur2Eq⟩ := hBack2 s3 (IpLayerTop.wrap_length hWrap)
    refine ⟨backPre2 s3, UScalar.eq_of_val_eq hPre2Len, ?_, hCur2Eq⟩
    rw [hPre, Std.bind_ok, uncurry_apply_pair, hEmit, Std.bind_ok, uncurry_apply_pair,
      hPre2, Std.bind_ok, uncurry_apply_pair, hWrap, Std.bind_ok, uncurry_apply_pair]
  · simp only [hHdr, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at returned ⊢
    cases Library.ok_inj returned
    exact ⟨pre, hPreLenU, rfl, hBufEq⟩

/-- `tx.Stack.emit_udp_eth` on any `buf` with `plan.frame_len ≤ buf.len` is
prefix-local on `buf[..plan.frame_len]`. -/
theorem emit_udp_eth_prefix_local
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {s s' : stackOn! lm im} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf bytes : Slice U8}
    (enough : plan.frame_len ≤ buf.len)
    (returned : tx.Stack.emit_udp_eth lm.mem im.mem udp s host plan buf = ok (s', host', bytes)) :
    ∃ emitted : Slice U8,
      emitted.len = plan.frame_len ∧
      tx.Stack.emit_udp_eth lm.mem im.mem udp s host plan (grantUsedPrefix buf plan.frame_len enough) =
        ok (s', host', emitted) ∧
      bytes = grantWriteback buf emitted := by
  let pre := grantUsedPrefix buf plan.frame_len enough
  have hPreLen : pre.length = plan.frame_len.val := grantUsedPrefix_length buf plan.frame_len enough
  have hPreLenU : pre.len = plan.frame_len := grantUsedPrefix_len buf plan.frame_len enough
  have hBufEq : buf = grantWriteback buf pre := (grantWriteback_usedPrefix buf plan.frame_len enough).symm
  change ∃ emitted, emitted.len = plan.frame_len ∧
    tx.Stack.emit_udp_eth lm.mem im.mem udp s host plan pre = ok (s', host', emitted) ∧
    bytes = grantWriteback buf emitted
  unfold tx.Stack.emit_udp_eth at returned ⊢
  by_cases hPlan : HEADER ≤ plan.hdr_len ∧ plan.hdr_len ≤ plan.total ∧ plan.total ≤ plan.frame_len
  · obtain ⟨hL, hH, hF⟩ := hPlan
    simp only [hL, hH, hF, enough, hPreLenU, le_refl, decide_true, Bool.and_self, ↓reduceIte] at returned ⊢
    obtain ⟨_, _, _, hCur, hPre, _, hBack⟩ :=
      index_mut_range_grantWriteback hPreLen enough hH hF
    rw [hBufEq, hCur, Std.bind_ok, uncurry_apply_pair] at returned
    obtain ⟨⟨_, s1⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨hPre1Len, hCur1Eq⟩ := hBack s1 (UdpLayerTop.udp_emit_length hEmit)
    obtain ⟨_, _, _, hCur2, hPre2, _, hBack2⟩ :=
      index_mut_range_grantWriteback hPre1Len enough (le_trans hL hH) hF
    rw [hCur1Eq, hCur2, Std.bind_ok, uncurry_apply_pair] at returned
    obtain ⟨⟨_, s3⟩, hWrap, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨hPre2Len, hCur2Eq⟩ := hBack2 s3 (IpLayerTop.wrap_length hWrap)
    obtain ⟨_, backCur3, backPre3, hCur3, hPre3, _, hBack3⟩ :=
      index_mut_range_to_grantWriteback hPre2Len enough hF
    rw [hCur2Eq, hCur3, Std.bind_ok, uncurry_apply_pair] at returned
    obtain ⟨⟨_, s5⟩, hLink, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨hPre3Len, hCur3Eq⟩ := hBack3 s5 (LinkLayerTop.Written.wrap_resolved hLink).length
    obtain ⟨⟨out3, b⟩, hHop, hAfterHop⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at hAfterHop
    have hHopEq : out3 = backCur3 s5 ∧
        (b = match plan.link_request.next_hop with | addresses.Address.V4 _ => false | addresses.Address.V6 _ => true) := by
      cases hHop' : plan.link_request.next_hop <;> simp only [hHop'] at hHop ⊢ <;>
        exact ⟨(Library.ok_pair_inj hHop).1.symm, (Library.ok_pair_inj hHop).2.symm⟩
    obtain ⟨rfl, rfl⟩ := hHopEq
    obtain ⟨_, hSync, hAfterSync⟩ := Library.bind_ok_inv hAfterHop
    by_cases hPad : plan.total < plan.frame_len
    · simp only [hPad, ↓reduceIte] at hAfterSync
      obtain ⟨_, _, backPre4, hCur4, hPre4, _, hBack4⟩ :=
        index_mut_range_grantWriteback hPre3Len enough hF le_rfl
      rw [hCur3Eq, hCur4, Std.bind_ok, uncurry_apply_pair] at hAfterSync
      obtain ⟨s7, hFill, hAfterSync⟩ := Library.bind_ok_inv hAfterSync
      cases Library.ok_inj hAfterSync
      obtain ⟨hPre4Len, hCur4Eq⟩ := hBack4 s7 (slice_fill_zero_length hFill)
      refine ⟨backPre4 s7, UScalar.eq_of_val_eq hPre4Len, ?_, hCur4Eq⟩
      rw [hPre, Std.bind_ok, uncurry_apply_pair, hEmit, Std.bind_ok, uncurry_apply_pair,
        hPre2, Std.bind_ok, uncurry_apply_pair, hWrap, Std.bind_ok, uncurry_apply_pair,
        hPre3, Std.bind_ok, uncurry_apply_pair, hLink, Std.bind_ok, uncurry_apply_pair]
      cases hHop' : plan.link_request.next_hop <;>
        simp only [hHop', Std.bind_ok, uncurry_apply_pair] at hSync ⊢ <;>
        rw [hSync, Std.bind_ok] <;>
        simp only [hPad, ↓reduceIte] <;>
        rw [hPre4, Std.bind_ok, uncurry_apply_pair, hFill, Std.bind_ok]
    · simp only [hPad, ↓reduceIte] at hAfterSync
      cases Library.ok_inj hAfterSync
      refine ⟨backPre3 s5, UScalar.eq_of_val_eq hPre3Len, ?_, hCur3Eq⟩
      rw [hPre, Std.bind_ok, uncurry_apply_pair, hEmit, Std.bind_ok, uncurry_apply_pair,
        hPre2, Std.bind_ok, uncurry_apply_pair, hWrap, Std.bind_ok, uncurry_apply_pair,
        hPre3, Std.bind_ok, uncurry_apply_pair, hLink, Std.bind_ok, uncurry_apply_pair]
      cases hHop' : plan.link_request.next_hop <;>
        simp only [hHop', Std.bind_ok, uncurry_apply_pair] at hSync ⊢ <;>
        rw [hSync, Std.bind_ok] <;>
        simp only [hPad, ↓reduceIte]
  · have hCond :
        (((decide (HEADER ≤ plan.hdr_len) && decide (plan.hdr_len ≤ plan.total)) &&
          decide (plan.total ≤ plan.frame_len)) = false) := by
      by_cases h1 : HEADER ≤ plan.hdr_len
      · by_cases h2 : plan.hdr_len ≤ plan.total
        · have h3 : ¬ plan.total ≤ plan.frame_len := fun h3 => hPlan ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    simp only [hCond, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at returned ⊢
    cases Library.ok_inj returned
    exact ⟨pre, hPreLenU, rfl, hBufEq⟩

end PrefixLocal

#print axioms grantUsedPrefix_len
#print axioms grantUsedPrefix_eq_self
#print axioms grantWriteback_len
#print axioms grantWriteback_take
#print axioms grantWriteback_drop
#print axioms grantWriteback_usedPrefix
#print axioms grantWriteback_eq_self
#print axioms emit_link_prefix_local
#print axioms emit_ip_prefix_local
#print axioms emit_lower_prefix_local
#print axioms emit_tcp_ip_prefix_local
#print axioms emit_tcp_eth_prefix_local
#print axioms emit_udp_ip_prefix_local
#print axioms emit_udp_eth_prefix_local

end StackGlue.Poll
