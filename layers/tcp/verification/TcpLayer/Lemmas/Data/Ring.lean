import TcpLayer.Inv.TopInv
import TcpLayer.Lemmas.Arrive
import TcpLayer.Lemmas.User
import TcpLayer.Lemmas.Dispatch
import TcpLayer.Lemmas.Segment.Out
/-! # Per-function `*_spec` lemmas for `ring.Ring` (Phase 2 Data)

Total, invariant-independent per-function specifications for `ring.wrap` and
`ring.Ring.{room, clear, consume, extend, read_at, write, write_at, copy_into_free}`
over lawful buffer storage (`PoolProofs.Lawful`), expressing exact byte contents
via `ringSlice` / `ringBytes` with named projections only.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRing

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

/-! ## Scalar bound helpers shared across Phase 2 modules -/

theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
  rw [Usize.max_def]
  simp only [UScalar.max]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h]

theorem u64_max_eq : UScalar.max .U64 = U64.max := by
  simp only [U64.max_def, UScalar.max, UScalarTy.numBits, U64.numBits]

theorem usize_max_le_u64_max : Usize.max ≤ U64.max := by
  rw [Usize.max_def, U64.max_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, U64.numBits, h]

/-! ## Logical byte view of a ring buffer -/

/-- The `count` bytes starting at modular offset `start` inside storage `s`. -/
def ringSlice (s : List U8) (start count : Nat) : List U8 :=
  if s.length = 0 then []
  else (List.range count).map (fun i => s.getD ((start + i) % s.length) 0#u8)

/-- The logically held bytes of ring `r` on lawful storage `lw`. -/
def ringBytes {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) : List U8 :=
  ringSlice (lw.view r.storage).val r.start.val r.len.val

theorem ringSlice_zero (s : List U8) (start : Nat) :
    ringSlice s start 0 = [] := by
  unfold ringSlice; split <;> simp

theorem ringSlice_length (s : List U8) (start count : Nat) (hpos : 0 < s.length) :
    (ringSlice s start count).length = count := by
  have hne : s.length ≠ 0 := by omega
  simp [ringSlice, hne]

theorem ringSlice_getElem? {s : List U8} {start count i : Nat}
    (hpos : 0 < s.length) (hi : i < count) :
    (ringSlice s start count)[i]? = s[(start + i) % s.length]? := by
  have hne : s.length ≠ 0 := by omega
  have hmod : (start + i) % s.length < s.length := Nat.mod_lt _ hpos
  simp only [ringSlice, hne, ↓reduceIte, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  rw [List.getD_eq_getElem _ _ hmod, List.getElem?_eq_getElem hmod]

theorem ringSlice_mod (s : List U8) (start count : Nat) :
    ringSlice s (start % s.length) count = ringSlice s start count := by
  by_cases h0 : s.length = 0
  · simp [ringSlice, h0]
  · unfold ringSlice
    simp only [h0, ↓reduceIte]
    apply List.map_congr_left
    intro i _
    have : (start % s.length + i) % s.length = (start + i) % s.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this]

theorem ringSlice_take (s : List U8) (start count k : Nat) :
    (ringSlice s start count).take k = ringSlice s start (min k count) := by
  by_cases h0 : s.length = 0
  · simp [ringSlice, h0]
  · have hpos : 0 < s.length := Nat.pos_of_ne_zero h0
    apply List.ext_getElem?
    intro i
    by_cases hi : i < min k count
    · rw [List.getElem?_take_of_lt (by omega), ringSlice_getElem? hpos (by omega),
          ringSlice_getElem? hpos hi]
    · have h1 : ((ringSlice s start count).take k).length ≤ i := by
        rw [List.length_take, ringSlice_length s start count hpos]; omega
      have h2 : (ringSlice s start (min k count)).length ≤ i := by
        rw [ringSlice_length s start (min k count) hpos]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem ringSlice_drop (s : List U8) (start count k : Nat) :
    (ringSlice s start count).drop k = ringSlice s (start + k) (count - k) := by
  by_cases h0 : s.length = 0
  · simp [ringSlice, h0]
  · have hpos : 0 < s.length := Nat.pos_of_ne_zero h0
    apply List.ext_getElem?
    intro i
    by_cases hi : i < count - k
    · rw [List.getElem?_drop, ringSlice_getElem? hpos (by omega), ringSlice_getElem? hpos hi]
      simp [Nat.add_assoc]
    · have h1 : ((ringSlice s start count).drop k).length ≤ i := by
        rw [List.length_drop, ringSlice_length s start count hpos]; omega
      have h2 : (ringSlice s (start + k) (count - k)).length ≤ i := by
        rw [ringSlice_length s (start + k) (count - k) hpos]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem ringSlice_add (s : List U8) (start m n : Nat) :
    ringSlice s start (m + n) = ringSlice s start m ++ ringSlice s (start + m) n := by
  by_cases h0 : s.length = 0
  · simp [ringSlice, h0]
  · have hpos : 0 < s.length := Nat.pos_of_ne_zero h0
    apply List.ext_getElem?
    intro i
    by_cases him : i < m
    · rw [ringSlice_getElem? hpos (by omega),
          List.getElem?_append_left (by rw [ringSlice_length s start m hpos]; exact him),
          ringSlice_getElem? hpos him]
    · by_cases hi : i < m + n
      · rw [ringSlice_getElem? hpos hi,
            List.getElem?_append_right (by rw [ringSlice_length s start m hpos]; omega),
            ringSlice_length s start m hpos,
            ringSlice_getElem? hpos (by omega)]
        congr 1; congr 1; omega
      · have h1 : (ringSlice s start (m + n)).length ≤ i := by
          rw [ringSlice_length s start (m + n) hpos]; omega
        have h2 : (ringSlice s start m ++ ringSlice s (start + m) n).length ≤ i := by
          rw [List.length_append, ringSlice_length s start m hpos, ringSlice_length s (start + m) n hpos]
          omega
        rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem ringSlice_eq_of_eq_on {s₁ s₂ : List U8} {start count : Nat}
    (hlen : s₁.length = s₂.length)
    (heq : ∀ i, i < count → s₁[(start + i) % s₁.length]? = s₂[(start + i) % s₂.length]?) :
    ringSlice s₁ start count = ringSlice s₂ start count := by
  by_cases h0 : s₁.length = 0
  · have h0' : s₂.length = 0 := by omega
    simp [ringSlice, h0, h0']
  · have hp1 : 0 < s₁.length := Nat.pos_of_ne_zero h0
    have hp2 : 0 < s₂.length := by omega
    apply List.ext_getElem?
    intro i
    by_cases hi : i < count
    · rw [ringSlice_getElem? hp1 hi, ringSlice_getElem? hp2 hi]
      exact heq i hi
    · rw [List.getElem?_eq_none (by rw [ringSlice_length s₁ start count hp1]; omega),
          List.getElem?_eq_none (by rw [ringSlice_length s₂ start count hp2]; omega)]

/-! ## `List.setSlice!` element-wise helpers -/

theorem setSlice_length {α : Type} (s t : List α) (a : Nat) :
    (s.setSlice! a t).length = s.length := by
  unfold List.setSlice!
  by_cases h : a ≤ s.length
  · simp [List.length_take, List.length_drop]; omega
  · simp [List.length_take, List.length_drop]; omega

theorem setSlice_getElem? {α : Type} (s t : List α) (a j : Nat)
    (hfit : a + t.length ≤ s.length) :
    (s.setSlice! a t)[j]? =
      if a ≤ j ∧ j < a + t.length then t[j - a]? else s[j]? := by
  rw [CodecMeaning.setSlice_eq s t a hfit]
  simp only [List.append_assoc]
  have h1len : (s.take a).length = a := by simp [List.length_take]; omega
  by_cases hj1 : j < a
  · have hnot : ¬ (a ≤ j ∧ j < a + t.length) := by omega
    simp only [hnot, ↓reduceIte]
    rw [List.getElem?_append_left (by rw [h1len]; exact hj1), List.getElem?_take_of_lt hj1]
  · by_cases hj2 : j < a + t.length
    · have hyes : a ≤ j ∧ j < a + t.length := ⟨by omega, hj2⟩
      simp only [hyes, and_self, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [h1len]; omega), h1len,
          List.getElem?_append_left (by omega)]
    · have hnot : ¬ (a ≤ j ∧ j < a + t.length) := by omega
      simp only [hnot, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [h1len]; omega), h1len,
          List.getElem?_append_right (by omega), List.getElem?_drop]
      congr 1; omega

private theorem list_slice_getElem? {α : Type} (l : List α) (a b j : Nat) (h : j < b - a) :
    (l.slice a b)[j]? = l[a + j]? := by
  simp only [List.slice, List.getElem?_take_of_lt h, List.getElem?_drop]

/-! ## `ring.wrap`, `ring.Ring.room`, `clear`, `consume`, `extend` -/

theorem ring_wrap_spec (at_ cap : Usize) (_hpos : 0 < cap.val) (hlt : at_.val < 2 * cap.val) :
    ∃ w : Usize, ring.wrap at_ cap = ok w ∧ w.val = at_.val % cap.val ∧ w.val < cap.val := by
  unfold ring.wrap
  by_cases h : at_ < cap
  · have hv : at_.val < cap.val := h
    refine ⟨at_, by simp [h], (Nat.mod_eq_of_lt hv).symm, hv⟩
  · have hv : cap.val ≤ at_.val := by have : ¬ at_.val < cap.val := h; omega
    obtain ⟨w, hw, hwv, -⟩ := ok_of_spec (UScalar.sub_spec (x := at_) (y := cap) hv)
    refine ⟨w, by simp [h, hw], ?_, by omega⟩
    have hmod : at_.val % cap.val = at_.val - cap.val := by
      have := Nat.mod_eq_sub_mod hv
      rw [this, Nat.mod_eq_of_lt (by omega)]
    omega

theorem ring_room_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (hwf : RingWf lw r) :
    ∃ rm : Usize, ring.Ring.room bR bM r = ok rm ∧
      rm.val = (lw.view r.storage).length - r.len.val := by
  unfold ring.Ring.room
  rw [lw.as_ref, bind_ok]
  obtain ⟨rm, hrm, hrmv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len (lw.view r.storage)) (y := r.len)
      (by rw [Slice.len_val]; exact hwf.2.1))
  exact ⟨rm, hrm, by rw [hrmv, Slice.len_val]⟩

theorem ring_clear_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (hwf : RingWf lw r) :
    ∃ r', ring.Ring.clear bR bM r = ok r' ∧
      r'.storage = r.storage ∧ r'.start = 0#usize ∧ r'.len = 0#usize ∧
      RingWf lw r' ∧ ringBytes lw r' = [] := by
  refine ⟨{ r with start := 0#usize, len := 0#usize }, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact ⟨hwf.1, Nat.zero_le _, fun hp => by simpa using hp, fun _ => ⟨rfl, rfl⟩⟩
  · simp [ringBytes, ringSlice_zero]

theorem ring_consume_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (count : Usize) (hwf : RingWf lw r) :
    ∃ r', ring.Ring.consume bR bM r count = ok r' ∧
      r'.storage = r.storage ∧ RingWf lw r' ∧
      r'.len.val = r.len.val - min count.val r.len.val ∧
      (0 < (lw.view r.storage).length →
        r'.start.val = (r.start.val + min count.val r.len.val) % (lw.view r.storage).length) ∧
      ringBytes lw r' = (ringBytes lw r).drop (min count.val r.len.val) := by
  unfold ring.Ring.consume
  rw [lw.as_ref, bind_ok]
  dsimp only
  set cap := Slice.len (lw.view r.storage) with hcap_def
  have hcapv : cap.val = (lw.view r.storage).length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  let taken : Usize := if count < r.len then count else r.len
  have htak_eq : (if count < r.len then ok count else ok r.len) = ok taken := by
    by_cases h : count < r.len <;> simp [taken, h]
  have htakv : taken.val = min count.val r.len.val := by
    by_cases h : count < r.len
    · have : count.val < r.len.val := h; simp only [taken, h, ↓reduceIte]; omega
    · have : ¬ count.val < r.len.val := h; simp only [taken, h, ↓reduceIte]; omega
  rw [htak_eq, bind_ok]
  obtain ⟨rem, hrem, hremv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := r.len) (y := taken) (by omega))
  rw [hrem, bind_ok]
  by_cases hpos : cap > 0#usize
  · have hposv : 0 < (lw.view r.storage).length := by
      have h0 : (0#usize).val = 0 := rfl
      have : (0#usize).val < cap.val := hpos; omega
    have hst_lt : r.start.val < (lw.view r.storage).length := hwf_pos hposv
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := taken) (by rw [usize_max_eq]; omega))
    obtain ⟨st', hst', hst'v, hst'lt⟩ := ring_wrap_spec i1 cap (by omega) (by omega)
    simp only [hpos, ↓reduceIte]
    rw [hi1, bind_ok, hst', bind_ok]
    refine ⟨{ r with start := st', len := rem }, rfl, rfl, ?_, by dsimp only; omega,
      fun _ => by dsimp only; rw [hst'v, hi1v, hcapv, htakv], ?_⟩
    · refine ⟨hwf_cap, by dsimp only; omega, fun _ => by dsimp only; omega, fun hz => by dsimp only at hz; omega⟩
    · simp only [ringBytes, ringSlice_drop, hremv, hst'v, hi1v, hcapv, htakv]
      have hlen_eq : (lw.view r.storage).val.length = (lw.view r.storage).length := rfl
      rw [← hlen_eq, ringSlice_mod]
  · have hcap0 : (lw.view r.storage).length = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      have : ¬ (0#usize).val < cap.val := hpos; omega
    have ⟨hst0, hlen0⟩ := hwf_zero hcap0
    simp only [hpos, ↓reduceIte]
    refine ⟨{ r with len := rem }, rfl, rfl, ?_, by dsimp only; omega, fun hp => by omega, ?_⟩
    · refine ⟨hwf_cap, by dsimp only; omega, fun hp => by dsimp only at hp; omega, fun _ => ⟨hst0, by dsimp only; omega⟩⟩
    · simp [ringBytes, ringSlice, show (lw.view r.storage).val.length = 0 from hcap0]

theorem ring_extend_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (count : Usize) (hwf : RingWf lw r) :
    ∃ r', ring.Ring.extend bR bM r count = ok r' ∧
      r'.storage = r.storage ∧ r'.start = r.start ∧ RingWf lw r' ∧
      r'.len.val = r.len.val + min count.val ((lw.view r.storage).length - r.len.val) := by
  unfold ring.Ring.extend
  rw [lw.as_ref, bind_ok]
  try dsimp only
  set cap := Slice.len (lw.view r.storage) with hcap_def
  have hcapv : cap.val = (lw.view r.storage).length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  obtain ⟨rm, hrm, hrmv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := cap) (y := r.len) (by omega))
  rw [hrm, bind_ok]
  let c1 : Usize := if count < rm then count else rm
  have hc1_eq : (if count < rm then ok count else ok rm) = ok c1 := by
    by_cases h : count < rm <;> simp [c1, h]
  have hc1v : c1.val = min count.val ((lw.view r.storage).length - r.len.val) := by
    by_cases h : count < rm
    · have : count.val < rm.val := h; simp only [c1, h, ↓reduceIte]; omega
    · have : ¬ count.val < rm.val := h; simp only [c1, h, ↓reduceIte]; omega
  rw [hc1_eq, bind_ok]
  obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec
    (UScalar.add_spec (x := r.len) (y := c1) (by rw [usize_max_eq]; omega))
  rw [hl1, bind_ok]
  refine ⟨{ r with len := l1 }, rfl, rfl, rfl, ?_, by dsimp only; omega⟩
  exact ⟨hwf_cap, by dsimp only; omega, hwf_pos, fun hz => by dsimp only at hz; exact ⟨(hwf_zero hz).1, by dsimp only; omega⟩⟩

/-- A bounded span of a lawful send ring always yields the native pair
of reader slices, including the span that wraps at the end of storage. -/
theorem ring_run_at_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (offset count : Usize)
    (wf : RingWf lw r) (span : offset.val + count.val ≤ r.len.val) :
    ∃ first second, ring.Ring.run_at bR bM r offset count = ok (first, second) ∧
      first.length + second.length = count.val := by
  have total : ∃ first second, ring.Ring.run_at bR bM r offset count = ok (first, second) := by
    unfold ring.Ring.run_at
    rw [lw.as_ref, bind_ok]
    by_cases empty : count = 0#usize
    · simp only [empty, ↓reduceIte, lift, bind_ok]
      exact ⟨_, _, rfl⟩
    · simp only [empty, ↓reduceIte]
      set storage := lw.view r.storage with storageEq
      set capacity := Slice.len storage
      have cap : capacity.val = storage.length := Slice.len_val _
      obtain ⟨capSmall, lenFits, startFits, _⟩ := wf
      rw [← storageEq] at capSmall lenFits startFits
      have nonempty : 0 < count.val := by
        by_contra zero
        have zeroValue : (0#usize).val = 0 := rfl
        exact empty (UScalar.eq_of_val_eq (by omega))
      have capPos : 0 < capacity.val := by omega
      have start : r.start.val < capacity.val := by
        rw [cap]
        exact startFits (by omega)
      obtain ⟨at0, addOffset, at0Value⟩ := ok_of_spec (UScalar.add_spec (x := r.start)
        (y := offset) (by rw [usize_max_eq]; omega))
      obtain ⟨at1, wrapped, _, at1Bound⟩ := ring_wrap_spec at0 capacity capPos (by omega)
      obtain ⟨finish, addCount, finishValue⟩ := ok_of_spec (UScalar.add_spec (x := at1)
        (y := count) (by rw [usize_max_eq]; omega))
      rw [addOffset, bind_ok, wrapped, bind_ok, addCount, bind_ok]
      by_cases fits : finish ≤ capacity
      · have bound : finish.val ≤ storage.length := by rw [← cap]; exact fits
        obtain ⟨first, read, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
            { start := at1, «end» := finish } storage (by change at1.val ≤ finish.val; omega) bound)
        simp only [fits, ↓reduceIte, Slice.index_SliceIndexRangeUsizeSliceInst, read, lift, bind_ok]
        exact ⟨first, _, rfl⟩
      · have bound : capacity.val ≤ finish.val := by
          exact Nat.le_of_lt (Nat.lt_of_not_ge fits)
        obtain ⟨rest, subtract, restValue, _⟩ := ok_of_spec
          (UScalar.sub_spec (x := finish) (y := capacity) bound)
        obtain ⟨first, readFirst, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            { start := at1 } storage (by change at1.val ≤ storage.length; omega))
        obtain ⟨second, readSecond, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
            { «end» := rest } storage (by change rest.val ≤ storage.length; omega))
        simp only [fits, ↓reduceIte, Slice.index_SliceIndexRangeFromUsizeSliceInst, readFirst, bind_ok,
          subtract, Slice.index_SliceIndexRangeToUsizeSliceInst, readSecond]
        exact ⟨first, second, rfl⟩
  obtain ⟨first, second, run⟩ := total
  obtain ⟨_, _, length, _⟩ := TcpLayerSegmentOut.run_at_facts bR bM r offset count first second run
  exact ⟨first, second, run, length⟩

#print axioms ring_run_at_spec

/-- The native writer copies the whole bounded payload and computes its
checksum in the same pass, even when the send ring wraps. -/
theorem copy_text_total {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (row : conn.Conn B E)
    (sum : fictionet_codec.checksum.Internet) (offset : Usize) (out : Slice U8)
    (wf : RingWf lw row.send_buffer) (span : offset.val + out.length ≤ row.send_buffer.len.val)
    (bounded : out.length + 8 ≤ Usize.max) :
    ∃ sum' out', output.Conn.copy_text bR bM eR eM row sum offset out = ok (sum', out') ∧
      out'.length = out.length ∧ sum' = out'.val.foldl CodecMeaning.ibyte sum := by
  have total : ∃ sum' out', output.Conn.copy_text bR bM eR eM row sum offset out = ok (sum', out') := by
    obtain ⟨first, second, run, spanLength⟩ :=
      ring_run_at_spec lw row.send_buffer offset (Slice.len out) wf (by rwa [Slice.len_val])
    rw [Slice.len_val] at spanLength
    unfold output.Conn.copy_text
    dsimp only
    rw [run, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨lead, putPrefix⟩, prefixRead, _, prefixLength, putPrefixValue⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := Slice.len first } out
        (by rw [Slice.len_val]; omega))
    have prefixSize : first.val.length = lead.val.length := by
      change first.length = lead.length
      simpa only [Slice.len_val] using prefixLength.symm
    obtain ⟨⟨_, sum1, filledPrefix⟩, prefixCopy, _, _, _⟩ :=
      ok_of_spec (CodecMeaning.copy_spec sum first lead prefixSize (by
        change first.length + 8 ≤ Usize.max
        omega))
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, prefixRead, bind_ok, uncurry_apply_pair,
      prefixCopy]
    have checkedEmpty : core.slice.Slice.is_empty second = ok (decide (second.length = 0)) := rfl
    rw [checkedEmpty, bind_ok]
    by_cases noSecond : second.length = 0
    · simp only [noSecond, decide_true, ↓reduceIte]
      exact ⟨_, _, rfl⟩
    · simp only [noSecond, decide_false, Bool.false_eq_true, ↓reduceIte]
      have sameLength : (putPrefix filledPrefix).length = out.length := by
        change (putPrefix filledPrefix).val.length = out.val.length
        rw [putPrefixValue, setSlice_length]
      obtain ⟨⟨suffix, putSuffix⟩, suffixRead, _, suffixLength, _⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := Slice.len first }
          (putPrefix filledPrefix) (by rw [sameLength, Slice.len_val]; omega))
      have suffixSize : second.val.length = suffix.val.length := by
        change second.length = suffix.length
        simp only [sameLength, Slice.len_val] at suffixLength
        omega
      obtain ⟨⟨_, sum2, filledSuffix⟩, suffixCopy, _, _, _⟩ :=
        ok_of_spec (CodecMeaning.copy_spec sum1 second suffix suffixSize (by
          change second.length + 8 ≤ Usize.max
          omega))
      simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, suffixRead, bind_ok,
        uncurry_apply_pair, suffixCopy]
      exact ⟨sum2, putSuffix filledSuffix, rfl⟩
  obtain ⟨sum', out', run⟩ := total
  obtain ⟨_, _, _, length, computed⟩ :=
    TcpLayerSegmentOut.copy_text_facts bR bM eR eM row sum offset out sum' out' bounded run
  exact ⟨sum', out', run, length, computed⟩

#print axioms copy_text_total

/-! ## `ring.Ring.read_at` -/

theorem ring_read_at_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (offset : Usize) (out : Slice U8)
    (hwf : RingWf lw r)
    (hfit : offset.val + out.length ≤ (lw.view r.storage).length) :
    ∃ out', ring.Ring.read_at bR bM r offset out = ok out' ∧
      out'.length = out.length ∧
      out'.val = ringSlice (lw.view r.storage).val (r.start.val + offset.val) out.length := by
  unfold ring.Ring.read_at
  rw [lw.as_ref, bind_ok]
  try dsimp only
  set st := lw.view r.storage with hst_def
  set cap := Slice.len st with hcap_def
  set cnt := Slice.len out with hcnt_def
  have hcapv : cap.val = st.length := Slice.len_val _
  have hcntv : cnt.val = out.length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos hwf_zero
  by_cases hcnt0 : cnt = 0#usize
  · have hout0 : out.length = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      have := congrArg UScalar.val hcnt0; omega
    simp only [hcnt0, ↓reduceIte]
    refine ⟨out, rfl, rfl, ?_⟩
    rw [hout0, ringSlice_zero]
    exact List.eq_nil_of_length_eq_zero hout0
  · simp only [hcnt0, ↓reduceIte]
    have hout_pos : 0 < out.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hcnt0; apply UScalar.eq_of_val_eq; omega
    have hcap_pos : 0 < st.length := by omega
    have hst_lt : r.start.val < st.length := hwf_pos hcap_pos
    obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := offset) (by rw [usize_max_eq]; omega))
    obtain ⟨at_, hat_, hatv, hatlt⟩ := ring_wrap_spec i0 cap (by omega) (by omega)
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := at_) (by omega))
    let first : Usize := if cnt < i1 then cnt else i1
    have hfirst_eq : (if cnt < i1 then ok cnt else ok i1) = ok first := by
      by_cases h : cnt < i1 <;> simp [first, h]
    have hfirstv : first.val = min out.length (st.length - at_.val) := by
      by_cases h : cnt < i1
      · have : cnt.val < i1.val := h; simp only [first, h, ↓reduceIte]; omega
      · have : ¬ cnt.val < i1.val := h; simp only [first, h, ↓reduceIte]; omega
    obtain ⟨⟨s1, back1⟩, hs1, hs1v, hs1l, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
        { «end» := first } out (by dsimp only; omega))
    dsimp only at hs1v hs1l hback1
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := first) (by rw [usize_max_eq]; omega))
    have hat_lt_st : at_.val < st.length := by omega
    have hi2_le : i2.val ≤ st.length :=
      calc i2.val = at_.val + first.val := hi2v
        _ ≤ at_.val + (st.length - at_.val) := Nat.add_le_add_left (by rw [hfirstv]; exact Nat.min_le_right _ _) _
        _ = st.length := Nat.add_sub_of_le (Nat.le_of_lt hat_lt_st)
    obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := i2 } st (by change at_.val ≤ i2.val; rw [hi2v]; exact Nat.le_add_right _ _) (by exact hi2_le))
    dsimp only at hs2v hs2l
    obtain ⟨s3, hs3, hs3v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s1 s2 (by omega))
    simp only [hi0, hat_, hi1, hfirst_eq, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1,
      hi2, Slice.index_SliceIndexRangeUsizeSliceInst, hs2, hs3, bind_ok, uncurry_apply_pair]
    have hback1_len : (back1 s3).length = out.length := by
      show (back1 s3).val.length = out.val.length
      rw [hback1, setSlice_length]
    have hback1_get : ∀ j, j < out.length →
        (back1 s3).val[j]? =
          if j < first.val then st.val[at_.val + j]? else out.val[j]? := by
      intro j hj
      rw [hback1, setSlice_getElem? out.val s3.val 0 j
        (by rw [hs3v]; show 0 + s2.length ≤ out.length; omega)]
      have hlen3 : s3.val.length = first.val := by rw [hs3v]; show s2.length = first.val; omega
      simp only [Nat.zero_le, true_and, Nat.zero_add, hlen3, Nat.sub_zero]
      split
      · rename_i hlt
        rw [hs3v, hs2v, list_slice_getElem? _ _ _ _ (by omega)]
      · rfl
    by_cases hlt_fc : first < cnt
    · simp only [hlt_fc, ↓reduceIte]
      have hlt_fcv : first.val < out.length := by
        have : first.val < cnt.val := hlt_fc; omega
      have hfirst_eq_rem : first.val = st.length - at_.val := by omega
      obtain ⟨⟨s4, back2⟩, hs4, hs4v, hs4l, hback2⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
          { start := first } (back1 s3) (by dsimp only; rw [hback1_len]; omega))
      dsimp only at hs4v hs4l hback2
      obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := cnt) (y := first) (by omega))
      obtain ⟨s5, hs5, hs5v, hs5l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := i3 } st (by dsimp only; omega))
      dsimp only at hs5v hs5l
      obtain ⟨s6, hs6, hs6v⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s4 s5 (by
          rw [hs4l, hs5l, hback1_len, hi3v, hcntv]))
      simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs4, hi3,
        Slice.index_SliceIndexRangeToUsizeSliceInst, hs5, hs6, bind_ok, uncurry_apply_pair]
      have hout'_len : (back2 s6).length = out.length := by
        show (back2 s6).val.length = out.val.length
        rw [hback2, setSlice_length]; exact hback1_len
      refine ⟨back2 s6, rfl, hout'_len, ?_⟩
      apply List.ext_getElem?
      intro j
      by_cases hj : j < out.length
      · rw [ringSlice_getElem? hcap_pos hj]
        rw [hback2, setSlice_getElem? (back1 s3).val s6.val first.val j
          (by rw [hs6v]; show first.val + s5.length ≤ (back1 s3).length; rw [hback1_len]; omega)]
        have hlen6 : s6.val.length = out.length - first.val := by
          rw [hs6v]; show s5.length = out.length - first.val; omega
        rw [hlen6]
        by_cases hjf : j < first.val
        · have hnot : ¬ (first.val ≤ j ∧ j < first.val + (out.length - first.val)) := by omega
          simp only [hnot, ↓reduceIte]
          rw [hback1_get j hj]
          simp only [hjf, ↓reduceIte]
          congr 1
          have hmod : (r.start.val + offset.val + j) % st.length = at_.val + j := by
            have h1 : (r.start.val + offset.val + j) % st.length =
                ((r.start.val + offset.val) % st.length + j) % st.length :=
              (Nat.mod_add_mod _ _ _).symm
            rw [h1, ← hi0v, ← hcapv, ← hatv, hcapv, Nat.mod_eq_of_lt (by clear hatv; omega)]
          exact hmod.symm
        · have hyes : first.val ≤ j ∧ j < first.val + (out.length - first.val) := ⟨by omega, by omega⟩
          simp only [hyes, and_self, ↓reduceIte]
          rw [hs6v, hs5v, list_slice_getElem? _ _ _ _ (by omega), Nat.zero_add]
          congr 1
          have hmod : (r.start.val + offset.val + j) % st.length = j - first.val := by
            have h1 : (r.start.val + offset.val + j) % st.length =
                ((r.start.val + offset.val) % st.length + j) % st.length :=
              (Nat.mod_add_mod _ _ _).symm
            rw [h1, ← hi0v, ← hcapv, ← hatv, hcapv]
            have hsum : at_.val + j = st.length + (j - first.val) := by clear hatv; omega
            rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by clear hatv; omega)]
          exact hmod.symm
      · rw [List.getElem?_eq_none (by show (back2 s6).length ≤ j; rw [hout'_len]; omega),
            List.getElem?_eq_none (by rw [ringSlice_length st.val _ out.length hcap_pos]; omega)]
    · simp only [hlt_fc, ↓reduceIte]
      have hfirst_eq_out : first.val = out.length := by
        have : ¬ first.val < cnt.val := hlt_fc; omega
      refine ⟨back1 s3, rfl, hback1_len, ?_⟩
      apply List.ext_getElem?
      intro j
      by_cases hj : j < out.length
      · rw [ringSlice_getElem? hcap_pos hj, hback1_get j hj]
        have hjf : j < first.val := by omega
        simp only [hjf, ↓reduceIte]
        congr 1
        have hmod : (r.start.val + offset.val + j) % st.length = at_.val + j := by
          have h1 : (r.start.val + offset.val + j) % st.length =
              ((r.start.val + offset.val) % st.length + j) % st.length :=
            (Nat.mod_add_mod _ _ _).symm
          rw [h1, ← hi0v, ← hcapv, ← hatv, hcapv, Nat.mod_eq_of_lt (by clear hatv; omega)]
        exact hmod.symm
      · rw [List.getElem?_eq_none (by show (back1 s3).length ≤ j; rw [hback1_len]; omega),
            List.getElem?_eq_none (by rw [ringSlice_length st.val _ out.length hcap_pos]; omega)]

theorem ring_read_at_zero_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (out : Slice U8)
    (hwf : RingWf lw r) (hle : out.length ≤ r.len.val) :
    ∃ out', ring.Ring.read_at bR bM r 0#usize out = ok out' ∧
      out'.length = out.length ∧
      out'.val = (ringBytes lw r).take out.length := by
  have hfit : (0#usize).val + out.length ≤ (lw.view r.storage).length := by
    have h0 : (0#usize).val = 0 := rfl
    have := hwf.2.1; omega
  obtain ⟨out', hr, hlen, hval⟩ := ring_read_at_spec lw r 0#usize out hwf hfit
  refine ⟨out', hr, hlen, ?_⟩
  rw [hval, ringBytes, ringSlice_take, Nat.min_eq_left hle]
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, Nat.add_zero]

/-! ## Shared modular storage-update reasoning for `write`, `write_at`, `copy_into_free` -/

private theorem ring_mod_other {stLen at_ first cnt base : Nat}
    (_hpos : 0 < stLen)
    (hat : at_ = base % stLen) (hat_lt : at_ < stLen)
    (hcnt : cnt ≤ stLen)
    (hfirst : first = min cnt (stLen - at_)) :
    ∀ m, m < stLen - cnt →
      let p := (base + cnt + m) % stLen
      ¬ (at_ ≤ p ∧ p < at_ + first) ∧ ¬ p < cnt - first := by
  intro m hm p
  have hmod_at : ∀ x, (base + x) % stLen = (at_ + x) % stLen := by
    intro x; rw [hat, Nat.mod_add_mod]
  have hp_eq : p = (at_ + cnt + m) % stLen := by
    show (base + cnt + m) % stLen = _
    rw [Nat.add_assoc base cnt m, hmod_at, Nat.add_assoc]
  by_cases hwrap : at_ + cnt ≤ stLen
  · have hfeq : first = cnt := by omega
    have h0 : cnt - first = 0 := by omega
    refine ⟨?_, by omega⟩
    by_cases h2 : at_ + cnt + m < stLen
    · rw [hp_eq, Nat.mod_eq_of_lt h2]; omega
    · have hsub : at_ + cnt + m = stLen + (at_ + cnt + m - stLen) := by omega
      rw [hp_eq, hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  · have hfeq : first = stLen - at_ := by omega
    have hsub : at_ + cnt + m = stLen + (cnt - first + m) := by omega
    rw [hp_eq, hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem ring_write_post {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (data : Slice U8)
    (t : B) (cnt lnew : Usize) (at_ first : Nat)
    (hwf : RingWf lw r)
    (hpos : 0 < (lw.view r.storage).length)
    (hcnt_le : cnt.val ≤ (lw.view r.storage).length - r.len.val)
    (_hcnt_d : cnt.val ≤ data.length)
    (hlnew : lnew.val = r.len.val + cnt.val)
    (hat : at_ = (r.start.val + r.len.val) % (lw.view r.storage).length)
    (hat_lt : at_ < (lw.view r.storage).length)
    (hfirst : first = min cnt.val ((lw.view r.storage).length - at_))
    (ht_len : (lw.view t).length = (lw.view r.storage).length)
    (ht_get : ∀ p, p < (lw.view r.storage).length →
      (lw.view t).val[p]? =
        if at_ ≤ p ∧ p < at_ + first then data.val[p - at_]?
        else if p < cnt.val - first then data.val[first + p]?
        else (lw.view r.storage).val[p]?) :
    RingWf lw { r with storage := t, len := lnew } ∧
    ringBytes lw { r with storage := t, len := lnew } = ringBytes lw r ++ data.val.take cnt.val ∧
    (∀ k, cnt.val ≤ k → k < (lw.view r.storage).length - r.len.val →
      (lw.view t).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]? =
        (lw.view r.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]?) := by
  set st := lw.view r.storage with hst_def
  obtain ⟨hwf_cap, hwf_len, hwf_pos, _⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos
  have hst_lt : r.start.val < st.length := hwf_pos hpos
  have hmod_at : ∀ m, (r.start.val + r.len.val + m) % st.length = (at_ + m) % st.length := by
    intro m; rw [hat, Nat.mod_add_mod]
  have hmod_other := ring_mod_other hpos hat hat_lt (by omega) hfirst
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega, fun _ => by dsimp only; omega, fun hz => by dsimp only at hz; omega⟩, ?_, ?_⟩
  · simp only [ringBytes, hlnew, ringSlice_add]
    congr 1
    · apply ringSlice_eq_of_eq_on ht_len
      intro i hi
      have hrew : (r.start.val + i) % st.length =
          (r.start.val + r.len.val + cnt.val + (st.length - r.len.val - cnt.val + i)) % st.length := by
        have : r.start.val + r.len.val + cnt.val + (st.length - r.len.val - cnt.val + i) =
            st.length + (r.start.val + i) := by omega
        rw [this, Nat.add_mod_left]
      rw [show (lw.view t).val.length = st.length from ht_len,
          show st.val.length = st.length from rfl]
      have hp_lt : (r.start.val + i) % st.length < st.length := Nat.mod_lt _ hpos
      rw [ht_get _ hp_lt]
      have hno := hmod_other (st.length - r.len.val - cnt.val + i) (by omega)
      rw [← hrew] at hno
      simp only [hno.1, hno.2, ↓reduceIte]
    · apply List.ext_getElem?
      intro j
      by_cases hj : j < cnt.val
      · rw [ringSlice_getElem? (by show 0 < (lw.view t).length; omega) hj,
            List.getElem?_take_of_lt hj,
            show (lw.view t).val.length = st.length from ht_len]
        have hp_lt : (r.start.val + r.len.val + j) % st.length < st.length := Nat.mod_lt _ hpos
        rw [ht_get _ hp_lt, hmod_at j]
        by_cases hjf : j < first
        · rw [Nat.mod_eq_of_lt (by omega)]
          have hyes : at_ ≤ at_ + j ∧ at_ + j < at_ + first := ⟨by omega, by omega⟩
          simp only [hyes, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        · have hfeq : first = st.length - at_ := by omega
          have hsum : at_ + j = st.length + (j - first) := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hnot1 : ¬ (at_ ≤ j - first ∧ j - first < at_ + first) := by omega
          have hyes2 : j - first < cnt.val - first := by omega
          simp only [hnot1, ↓reduceIte, hyes2]
          congr 1; omega
      · rw [List.getElem?_eq_none (by rw [ringSlice_length _ _ cnt.val (by show 0 < (lw.view t).length; omega)]; omega),
            List.getElem?_eq_none (by rw [List.length_take]; omega)]
  · intro k hk1 hk2
    have hp_lt : (r.start.val + r.len.val + k) % st.length < st.length := Nat.mod_lt _ hpos
    rw [ht_get _ hp_lt]
    have hno := hmod_other (k - cnt.val) (by omega)
    have heq_k : r.start.val + r.len.val + cnt.val + (k - cnt.val) = r.start.val + r.len.val + k := by omega
    rw [heq_k] at hno
    simp only [hno.1, hno.2, ↓reduceIte]

private theorem ring_write_at_post {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (offset : Nat) (data : Slice U8)
    (t : B) (at_ first : Nat)
    (hwf : RingWf lw r)
    (hpos : 0 < (lw.view r.storage).length)
    (hfit : offset + data.length ≤ (lw.view r.storage).length - r.len.val)
    (hat : at_ = (r.start.val + r.len.val + offset) % (lw.view r.storage).length)
    (hat_lt : at_ < (lw.view r.storage).length)
    (hfirst : first = min data.length ((lw.view r.storage).length - at_))
    (ht_len : (lw.view t).length = (lw.view r.storage).length)
    (ht_get : ∀ p, p < (lw.view r.storage).length →
      (lw.view t).val[p]? =
        if at_ ≤ p ∧ p < at_ + first then data.val[p - at_]?
        else if p < data.length - first then data.val[first + p]?
        else (lw.view r.storage).val[p]?) :
    RingWf lw { r with storage := t } ∧
    ringBytes lw { r with storage := t } = ringBytes lw r ∧
    (∀ j, j < data.length →
      (lw.view t).val[(r.start.val + r.len.val + offset + j) % (lw.view r.storage).length]? =
        data.val[j]?) ∧
    (∀ k, k < (lw.view r.storage).length - r.len.val →
      (k < offset ∨ offset + data.length ≤ k) →
      (lw.view t).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]? =
        (lw.view r.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]?) := by
  set st := lw.view r.storage with hst_def
  obtain ⟨hwf_cap, hwf_len, hwf_pos, _⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos
  have hst_lt : r.start.val < st.length := hwf_pos hpos
  have hmod_at : ∀ m, (r.start.val + r.len.val + offset + m) % st.length = (at_ + m) % st.length := by
    intro m; rw [hat, Nat.mod_add_mod]
  have hmod_other := ring_mod_other hpos hat hat_lt (by omega) hfirst
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega, fun _ => by dsimp only; omega, fun hz => by dsimp only at hz; omega⟩, ?_, ?_, ?_⟩
  · apply ringSlice_eq_of_eq_on ht_len
    intro i hi
    dsimp only at hi
    rw [show (lw.view t).val.length = st.length from ht_len,
        show st.val.length = st.length from rfl]
    have hp_lt : (r.start.val + i) % st.length < st.length := Nat.mod_lt _ hpos
    rw [ht_get _ hp_lt]
    have hrew : (r.start.val + i) % st.length =
        (r.start.val + r.len.val + offset + data.length +
          (st.length - r.len.val - offset - data.length + i)) % st.length := by
      have : r.start.val + r.len.val + offset + data.length +
          (st.length - r.len.val - offset - data.length + i) = st.length + (r.start.val + i) := by omega
      rw [this, Nat.add_mod_left]
    have hno := hmod_other (st.length - r.len.val - offset - data.length + i) (by omega)
    rw [← hrew] at hno
    simp only [hno.1, hno.2, ↓reduceIte]
  · intro j hj
    have hp_lt : (r.start.val + r.len.val + offset + j) % st.length < st.length := Nat.mod_lt _ hpos
    rw [ht_get _ hp_lt, hmod_at j]
    by_cases hjf : j < first
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hyes : at_ ≤ at_ + j ∧ at_ + j < at_ + first := ⟨by omega, by omega⟩
      simp only [hyes, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · have hfeq : first = st.length - at_ := by omega
      have hsum : at_ + j = st.length + (j - first) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hnot1 : ¬ (at_ ≤ j - first ∧ j - first < at_ + first) := by omega
      have hyes2 : j - first < data.length - first := by omega
      simp only [hnot1, ↓reduceIte, hyes2]
      congr 1; omega
  · intro k hk hdisj
    have hp_lt : (r.start.val + r.len.val + k) % st.length < st.length := Nat.mod_lt _ hpos
    rw [ht_get _ hp_lt]
    rcases hdisj with hklt | hkge
    · have hrew : (r.start.val + r.len.val + k) % st.length =
          (r.start.val + r.len.val + offset + data.length +
            (st.length - offset - data.length + k)) % st.length := by
        have : r.start.val + r.len.val + offset + data.length +
            (st.length - offset - data.length + k) = st.length + (r.start.val + r.len.val + k) := by omega
        rw [this, Nat.add_mod_left]
      have hno := hmod_other (st.length - offset - data.length + k) (by omega)
      rw [← hrew] at hno
      simp only [hno.1, hno.2, ↓reduceIte]
    · have hrew : r.start.val + r.len.val + offset + data.length +
          (k - offset - data.length) = r.start.val + r.len.val + k := by omega
      have hno := hmod_other (k - offset - data.length) (by omega)
      rw [hrew] at hno
      simp only [hno.1, hno.2, ↓reduceIte]

/-! ## `ring.Ring.write` -/

theorem ring_write_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (data : Slice U8) (hwf : RingWf lw r) :
    ∃ taken r', ring.Ring.write bR bM r data = ok (taken, r') ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      taken.val = min data.length ((lw.view r.storage).length - r.len.val) ∧
      r'.start = r.start ∧
      r'.len.val = r.len.val + taken.val ∧
      ringBytes lw r' = ringBytes lw r ++ data.val.take taken.val ∧
      (∀ k, taken.val ≤ k → k < (lw.view r.storage).length - r.len.val →
        (lw.view r'.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]? =
          (lw.view r.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]?) := by
  unfold ring.Ring.write
  rw [lw.as_ref, bind_ok]
  try dsimp only
  set st := lw.view r.storage with hst_def
  set cap := Slice.len st with hcap_def
  have hcapv : cap.val = st.length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos hwf_zero
  by_cases hcap0 : cap = 0#usize
  · have hst0 : st.length = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      have := congrArg UScalar.val hcap0; omega
    simp only [hcap0, ↓reduceIte]
    refine ⟨0#usize, r, rfl, ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, rfl, by simp [hst0], rfl,
      by simp, by simp [ringBytes, ringSlice, show st.val.length = 0 from hst0],
      fun _ _ hk => by omega⟩
  · simp only [hcap0, ↓reduceIte]
    have hcap_pos : 0 < st.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hcap0; apply UScalar.eq_of_val_eq; omega
    have hst_lt : r.start.val < st.length := hwf_pos hcap_pos
    obtain ⟨rm, hrm, hrmv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := r.len) (by omega))
    let cnt : Usize := if Slice.len data < rm then Slice.len data else rm
    have hcnt_eq : (if Slice.len data < rm then ok (Slice.len data) else ok rm) = ok cnt := by
      by_cases h : Slice.len data < rm <;> simp [cnt, h]
    have hcntv : cnt.val = min data.length (st.length - r.len.val) := by
      by_cases h : Slice.len data < rm
      · have hdl := Slice.len_val data
        have : (Slice.len data).val < rm.val := h
        simp only [cnt, h, ↓reduceIte]; omega
      · have hdl := Slice.len_val data
        have : ¬ (Slice.len data).val < rm.val := h
        simp only [cnt, h, ↓reduceIte]; omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := r.len) (by rw [usize_max_eq]; omega))
    obtain ⟨at_, hat_, hatv, hatlt⟩ := ring_wrap_spec i1 cap (by omega) (by omega)
    obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := at_) (by omega))
    let first : Usize := if cnt < i2 then cnt else i2
    have hfirst_eq : (if cnt < i2 then ok cnt else ok i2) = ok first := by
      by_cases h : cnt < i2 <;> simp [first, h]
    have hfirstv : first.val = min cnt.val (st.length - at_.val) := by
      by_cases h : cnt < i2
      · have : cnt.val < i2.val := h; simp only [first, h, ↓reduceIte]; omega
      · have : ¬ cnt.val < i2.val := h; simp only [first, h, ↓reduceIte]; omega
    obtain ⟨back0, hmut0, hback0⟩ := lw.as_mut r.storage
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := first) (by rw [usize_max_eq]; omega))
    have hat_lt_st : at_.val < st.length := by omega
    have hi3_le : i3.val ≤ st.length :=
      calc i3.val = at_.val + first.val := hi3v
        _ ≤ at_.val + (st.length - at_.val) := Nat.add_le_add_left (by rw [hfirstv]; exact Nat.min_le_right _ _) _
        _ = st.length := Nat.add_sub_of_le (Nat.le_of_lt hat_lt_st)
    obtain ⟨⟨s2, back_s2⟩, hs2, hs2v, hs2l, hback_s2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := at_, «end» := i3 } st (by change at_.val ≤ i3.val; rw [hi3v]; exact Nat.le_add_right _ _) (by exact hi3_le))
    dsimp only at hs2v hs2l hback_s2
    obtain ⟨s3, hs3, hs3v, hs3l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := first } data (by dsimp only; omega))
    dsimp only at hs3v hs3l
    obtain ⟨s4, hs4, hs4v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3 (by omega))
    obtain ⟨lnew, hlnew, hlnewv⟩ := ok_of_spec
      (UScalar.add_spec (x := r.len) (y := cnt) (by rw [usize_max_eq]; omega))
    simp only [hrm, hcnt_eq, hi1, hat_, hi2, hfirst_eq, hmut0, ← hst_def, hi3,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs2,
      Slice.index_SliceIndexRangeToUsizeSliceInst, hs3, hs4, bind_ok, uncurry_apply_pair]
    set s5 := back_s2 s4 with hs5_def
    have hs5_len : s5.length = st.length := by
      rw [hs5_def, hback_s2, Slice.setSlice!_length]
    have hs5_get : ∀ p, p < st.length →
        s5.val[p]? =
          if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]? else st.val[p]? := by
      intro p hp
      rw [hs5_def, hback_s2, Slice.setSlice!_val, setSlice_getElem? st.val s4.val at_.val p
        (by rw [hs4v]; show at_.val + s3.length ≤ st.length; clear hatv; omega)]
      have hlen4 : s4.val.length = first.val := by rw [hs4v]; exact hs3l
      rw [hlen4]
      split
      · rename_i hcond
        rw [hs4v, hs3v, list_slice_getElem? _ _ _ _ (by omega), Nat.zero_add]
      · rfl
    have hat_eq : at_.val = (r.start.val + r.len.val) % st.length := by rw [hatv, hi1v, hcapv]
    by_cases hlt_fc : first < cnt
    · simp only [hlt_fc, ↓reduceIte]
      have hlt_fcv : first.val < cnt.val := hlt_fc
      have hfirst_eq_rem : first.val = st.length - at_.val := by
        rcases Nat.le_total cnt.val (st.length - at_.val) with hle | hle
        · rw [hfirstv, Nat.min_eq_left hle] at hlt_fcv; exact absurd hlt_fcv (Nat.lt_irrefl _)
        · rw [hfirstv, Nat.min_eq_right hle]
      have ht1_view : lw.view (back0 s5) = s5 := hback0 s5 hs5_len
      obtain ⟨back1, hmut1, hback1⟩ := lw.as_mut (back0 s5)
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := cnt) (y := first) (by omega))
      obtain ⟨⟨s7, back_s7⟩, hs7, hs7v, hs7l, hback_s7⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          { «end» := i4 } s5 (by dsimp only; rw [hs5_len]; clear hatv; omega))
      dsimp only at hs7v hs7l hback_s7
      obtain ⟨s8, hs8, hs8v, hs8l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := first, «end» := cnt } data (by change first.val ≤ cnt.val; exact Nat.le_of_lt hlt_fcv) (by dsimp only; omega))
      dsimp only at hs8v hs8l
      obtain ⟨s9, hs9, hs9v⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 (by omega))
      simp only [hmut1, ht1_view, hi4, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs7,
        Slice.index_SliceIndexRangeUsizeSliceInst, hs8, hs9, hlnew, bind_ok, uncurry_apply_pair]
      set s10 := back_s7 s9 with hs10_def
      have hs10_len : s10.length = st.length := by
        show (back_s7 s9).val.length = st.val.length; rw [hback_s7, setSlice_length]; exact hs5_len
      have hvt : lw.view (back1 s10) = s10 :=
        hback1 s10 (by rw [ht1_view, hs5_len]; exact hs10_len)
      have ht_len : (lw.view (back1 s10)).length = st.length := by rw [hvt]; exact hs10_len
      have ht_get : ∀ p, p < st.length →
          (lw.view (back1 s10)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < cnt.val - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs10_def, hback_s7, setSlice_getElem? s5.val s9.val 0 p
          (by rw [hs9v]; show 0 + s8.length ≤ s5.length; rw [hs5_len]; omega)]
        have hlen9 : s9.val.length = cnt.val - first.val := by rw [hs9v]; exact hs8l
        simp only [Nat.zero_le, true_and, Nat.zero_add, hlen9, Nat.sub_zero]
        by_cases hp1 : at_.val ≤ p ∧ p < at_.val + first.val
        · have hnot2 : ¬ p < cnt.val - first.val := by clear hatv; omega
          simp only [hp1, and_self, ↓reduceIte, hnot2]
          rw [hs5_get p hp]
          simp only [hp1, and_self, ↓reduceIte]
        · simp only [hp1, ↓reduceIte]
          by_cases hp2 : p < cnt.val - first.val
          · simp only [hp2, ↓reduceIte]
            rw [hs9v, hs8v, list_slice_getElem? _ _ _ _ (by omega)]
          · simp only [hp2, ↓reduceIte]
            rw [hs5_get p hp]
            simp only [hp1, ↓reduceIte]
      obtain ⟨hwf', hrb', hrem'⟩ := ring_write_post lw r data (back1 s10) cnt lnew at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos (by rw [← hst_def, hcntv]; exact Nat.min_le_right _ _)
        (by rw [hcntv]; exact Nat.min_le_left _ _) hlnewv hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨cnt, { r with storage := back1 s10, len := lnew }, rfl,
        hwf', ht_len, hcntv, rfl, hlnewv, hrb', hrem'⟩
    · simp only [hlt_fc, ↓reduceIte, hlnew, bind_ok]
      have hfeq : first.val = cnt.val := by have : ¬ first.val < cnt.val := hlt_fc; omega
      have hvt : lw.view (back0 s5) = s5 := hback0 s5 hs5_len
      have ht_len : (lw.view (back0 s5)).length = st.length := by rw [hvt]; exact hs5_len
      have ht_get : ∀ p, p < st.length →
          (lw.view (back0 s5)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < cnt.val - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs5_get p hp]
        have h0 : cnt.val - first.val = 0 := by omega
        simp [h0]
      obtain ⟨hwf', hrb', hrem'⟩ := ring_write_post lw r data (back0 s5) cnt lnew at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos (by rw [← hst_def, hcntv]; exact Nat.min_le_right _ _)
        (by rw [hcntv]; exact Nat.min_le_left _ _) hlnewv hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨cnt, { r with storage := back0 s5, len := lnew }, rfl,
        hwf', ht_len, hcntv, rfl, hlnewv, hrb', hrem'⟩

/-! ## `ring.Ring.write_at` -/

theorem ring_write_at_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lw r)
    (hfit : offset.val + data.length ≤ (lw.view r.storage).length - r.len.val) :
    ∃ r', ring.Ring.write_at bR bM r offset data = ok r' ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      ringBytes lw r' = ringBytes lw r ∧
      (∀ j, j < data.length →
        (lw.view r'.storage).val[(r.start.val + r.len.val + offset.val + j) % (lw.view r.storage).length]? =
          data.val[j]?) ∧
      (∀ k, k < (lw.view r.storage).length - r.len.val →
        (k < offset.val ∨ offset.val + data.length ≤ k) →
        (lw.view r'.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]? =
          (lw.view r.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]?) := by
  unfold ring.Ring.write_at
  rw [lw.as_ref, bind_ok]
  try dsimp only
  set st := lw.view r.storage with hst_def
  set cap := Slice.len st with hcap_def
  set cnt := Slice.len data with hcnt_def
  have hcapv : cap.val = st.length := Slice.len_val _
  have hcntv : cnt.val = data.length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos hwf_zero
  by_cases hcnt0 : cnt = 0#usize
  · have hd0 : data.length = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      have := congrArg UScalar.val hcnt0; omega
    simp only [hcnt0, ↓reduceIte]
    exact ⟨r, rfl, ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, rfl, rfl, rfl, rfl,
      fun _ hj => by omega, fun _ _ _ => rfl⟩
  · simp only [hcnt0, ↓reduceIte]
    have hd_pos : 0 < data.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hcnt0; apply UScalar.eq_of_val_eq; omega
    have hcap_pos : 0 < st.length := by omega
    have hst_lt : r.start.val < st.length := hwf_pos hcap_pos
    obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := r.len) (by rw [usize_max_eq]; omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
      (UScalar.add_spec (x := i0) (y := offset) (by rw [usize_max_eq]; omega))
    obtain ⟨at_, hat_, hatv, hatlt⟩ := ring_wrap_spec i1 cap (by omega) (by omega)
    obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := at_) (by omega))
    let first : Usize := if cnt < i2 then cnt else i2
    have hfirst_eq : (if cnt < i2 then ok cnt else ok i2) = ok first := by
      by_cases h : cnt < i2 <;> simp [first, h]
    have hfirstv : first.val = min data.length (st.length - at_.val) := by
      by_cases h : cnt < i2
      · have : cnt.val < i2.val := h; simp only [first, h, ↓reduceIte]; omega
      · have : ¬ cnt.val < i2.val := h; simp only [first, h, ↓reduceIte]; omega
    obtain ⟨back0, hmut0, hback0⟩ := lw.as_mut r.storage
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := first) (by rw [usize_max_eq]; omega))
    have hat_lt_st : at_.val < st.length := by omega
    have hi3_le : i3.val ≤ st.length :=
      calc i3.val = at_.val + first.val := hi3v
        _ ≤ at_.val + (st.length - at_.val) := Nat.add_le_add_left (by rw [hfirstv]; exact Nat.min_le_right _ _) _
        _ = st.length := Nat.add_sub_of_le (Nat.le_of_lt hat_lt_st)
    obtain ⟨⟨s2, back_s2⟩, hs2, hs2v, hs2l, hback_s2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := at_, «end» := i3 } st (by change at_.val ≤ i3.val; rw [hi3v]; exact Nat.le_add_right _ _) (by exact hi3_le))
    dsimp only at hs2v hs2l hback_s2
    obtain ⟨s3, hs3, hs3v, hs3l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := first } data (by dsimp only; omega))
    dsimp only at hs3v hs3l
    obtain ⟨s4, hs4, hs4v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3 (by omega))
    simp only [hi0, hi1, hat_, hi2, hfirst_eq, hmut0, ← hst_def, hi3,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs2,
      Slice.index_SliceIndexRangeToUsizeSliceInst, hs3, hs4, bind_ok, uncurry_apply_pair]
    set s5 := back_s2 s4 with hs5_def
    have hs5_len : s5.length = st.length := by
      rw [hs5_def, hback_s2, Slice.setSlice!_length]
    have hs5_get : ∀ p, p < st.length →
        s5.val[p]? =
          if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]? else st.val[p]? := by
      intro p hp
      rw [hs5_def, hback_s2, Slice.setSlice!_val, setSlice_getElem? st.val s4.val at_.val p
        (by rw [hs4v]; show at_.val + s3.length ≤ st.length; clear hatv; omega)]
      have hlen4 : s4.val.length = first.val := by rw [hs4v]; exact hs3l
      rw [hlen4]
      split
      · rename_i hcond
        rw [hs4v, hs3v, list_slice_getElem? _ _ _ _ (by omega), Nat.zero_add]
      · rfl
    have hat_eq : at_.val = (r.start.val + r.len.val + offset.val) % st.length := by
      rw [hatv, hi1v, hi0v, hcapv]
    by_cases hlt_fc : first < cnt
    · simp only [hlt_fc, ↓reduceIte]
      have hlt_fcv : first.val < data.length := by have : first.val < cnt.val := hlt_fc; omega
      have hfirst_eq_rem : first.val = st.length - at_.val := by
        rcases Nat.le_total data.length (st.length - at_.val) with hle | hle
        · rw [hfirstv, Nat.min_eq_left hle] at hlt_fcv; exact absurd hlt_fcv (Nat.lt_irrefl _)
        · rw [hfirstv, Nat.min_eq_right hle]
      have ht1_view : lw.view (back0 s5) = s5 := hback0 s5 hs5_len
      obtain ⟨back1, hmut1, hback1⟩ := lw.as_mut (back0 s5)
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := cnt) (y := first) (by omega))
      obtain ⟨⟨s7, back_s7⟩, hs7, hs7v, hs7l, hback_s7⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          { «end» := i4 } s5 (by dsimp only; rw [hs5_len]; clear hatv; omega))
      dsimp only at hs7v hs7l hback_s7
      obtain ⟨s8, hs8, hs8v, hs8l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
          { start := first } data (by dsimp only; omega))
      dsimp only at hs8v hs8l
      obtain ⟨s9, hs9, hs9v⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 (by omega))
      simp only [hmut1, ht1_view, hi4, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs7,
        Slice.index_SliceIndexRangeFromUsizeSliceInst, hs8, hs9, bind_ok, uncurry_apply_pair]
      set s10 := back_s7 s9 with hs10_def
      have hs10_len : s10.length = st.length := by
        show (back_s7 s9).val.length = st.val.length; rw [hback_s7, setSlice_length]; exact hs5_len
      have hvt : lw.view (back1 s10) = s10 := hback1 s10 (by rw [ht1_view, hs5_len]; exact hs10_len)
      have ht_len : (lw.view (back1 s10)).length = st.length := by rw [hvt]; exact hs10_len
      have ht_get : ∀ p, p < st.length →
          (lw.view (back1 s10)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < data.length - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs10_def, hback_s7, setSlice_getElem? s5.val s9.val 0 p
          (by rw [hs9v]; show 0 + s8.length ≤ s5.length; rw [hs5_len]; omega)]
        have hlen9 : s9.val.length = data.length - first.val := by rw [hs9v]; exact hs8l
        simp only [Nat.zero_le, true_and, Nat.zero_add, hlen9, Nat.sub_zero]
        by_cases hp1 : at_.val ≤ p ∧ p < at_.val + first.val
        · have hnot2 : ¬ p < data.length - first.val := by clear hatv; omega
          simp only [hp1, and_self, ↓reduceIte, hnot2]
          rw [hs5_get p hp]
          simp only [hp1, and_self, ↓reduceIte]
        · simp only [hp1, ↓reduceIte]
          by_cases hp2 : p < data.length - first.val
          · simp only [hp2, ↓reduceIte]
            rw [hs9v, hs8v, List.getElem?_drop]
          · simp only [hp2, ↓reduceIte]
            rw [hs5_get p hp]
            simp only [hp1, ↓reduceIte]
      obtain ⟨hwf', hrb', hwr', hrem'⟩ := ring_write_at_post lw r offset.val data (back1 s10) at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos hfit hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨{ r with storage := back1 s10 }, rfl, hwf', ht_len, rfl, rfl, hrb', hwr', hrem'⟩
    · simp only [hlt_fc, ↓reduceIte]
      have hfeq : first.val = data.length := by have : ¬ first.val < cnt.val := hlt_fc; omega
      have hvt : lw.view (back0 s5) = s5 := hback0 s5 hs5_len
      have ht_len : (lw.view (back0 s5)).length = st.length := by rw [hvt]; exact hs5_len
      have ht_get : ∀ p, p < st.length →
          (lw.view (back0 s5)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < data.length - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs5_get p hp]
        have h0 : data.length - first.val = 0 := by omega
        simp [h0]
      obtain ⟨hwf', hrb', hwr', hrem'⟩ := ring_write_at_post lw r offset.val data (back0 s5) at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos hfit hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨{ r with storage := back0 s5 }, rfl, hwf', ht_len, rfl, rfl, hrb', hwr', hrem'⟩

/-! ## `ring.Ring.copy_into_free` -/

theorem ring_copy_into_free_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B)
    (sum : fictionet_codec.checksum.Internet) (data : Slice U8)
    (hwf : RingWf lw r)
    (hfit : data.length ≤ (lw.view r.storage).length - r.len.val)
    (hsz : data.length + 8 ≤ Usize.max) :
    ∃ r' sum', ring.Ring.copy_into_free bR bM r sum data = ok (r', sum') ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      sum' = data.val.foldl CodecMeaning.ibyte sum ∧
      ringBytes lw r' = ringBytes lw r ∧
      (∀ j, j < data.length →
        (lw.view r'.storage).val[(r.start.val + r.len.val + j) % (lw.view r.storage).length]? =
          data.val[j]?) := by
  unfold ring.Ring.copy_into_free
  rw [lw.as_ref, bind_ok]
  try dsimp only
  set st := lw.view r.storage with hst_def
  set cap := Slice.len st with hcap_def
  set cnt := Slice.len data with hcnt_def
  have hcapv : cap.val = st.length := Slice.len_val _
  have hcntv : cnt.val = data.length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos hwf_zero
  by_cases hskip : ((cap = 0#usize) || (cnt = 0#usize)) = true
  · simp only [hskip, ↓reduceIte]
    have hd0 : data.length = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
      rcases hskip with h1 | h2
      · have := congrArg UScalar.val h1; omega
      · have := congrArg UScalar.val h2; omega
    have hdnil : data.val = [] := List.eq_nil_of_length_eq_zero hd0
    exact ⟨r, sum, rfl, ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, rfl, rfl, rfl,
      by simp [hdnil], rfl, fun _ hj => by omega⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
    have hcap_pos : 0 < st.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hskip.1; apply UScalar.eq_of_val_eq; omega
    have hd_pos : 0 < data.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hskip.2; apply UScalar.eq_of_val_eq; omega
    have hst_lt : r.start.val < st.length := hwf_pos hcap_pos
    obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := r.len) (by rw [usize_max_eq]; omega))
    obtain ⟨at_, hat_, hatv, hatlt⟩ := ring_wrap_spec i0 cap (by omega) (by omega)
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := at_) (by omega))
    let first : Usize := if cnt < i1 then cnt else i1
    have hfirst_eq : (if cnt < i1 then ok cnt else ok i1) = ok first := by
      by_cases h : cnt < i1 <;> simp [first, h]
    have hfirstv : first.val = min data.length (st.length - at_.val) := by
      by_cases h : cnt < i1
      · have : cnt.val < i1.val := h; simp only [first, h, ↓reduceIte]; omega
      · have : ¬ cnt.val < i1.val := h; simp only [first, h, ↓reduceIte]; omega
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := first } data (by dsimp only; omega))
    dsimp only at hs1v hs1l
    obtain ⟨back0, hmut0, hback0⟩ := lw.as_mut r.storage
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := first) (by rw [usize_max_eq]; omega))
    have hat_lt_st : at_.val < st.length := by omega
    have hi2_le : i2.val ≤ st.length :=
      calc i2.val = at_.val + first.val := hi2v
        _ ≤ at_.val + (st.length - at_.val) := Nat.add_le_add_left (by rw [hfirstv]; exact Nat.min_le_right _ _) _
        _ = st.length := Nat.add_sub_of_le (Nat.le_of_lt hat_lt_st)
    obtain ⟨⟨s3, back_s3⟩, hs3, hs3v, hs3l, hback_s3⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := at_, «end» := i2 } st (by change at_.val ≤ i2.val; rw [hi2v]; exact Nat.le_add_right _ _) (by exact hi2_le))
    dsimp only at hs3v hs3l hback_s3
    obtain ⟨⟨_, sum1, s4⟩, hc1, -, hsum1, hs4v⟩ := ok_of_spec
      (CodecMeaning.copy_spec sum s1 s3
        (by show s1.length = s3.length; omega)
        (by show s1.length + 8 ≤ Usize.max; omega))
    simp only at hsum1 hs4v
    simp only [hi0, hat_, hi1, hfirst_eq, Slice.index_SliceIndexRangeToUsizeSliceInst, hs1,
      hmut0, ← hst_def, hi2, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs3, hc1,
      bind_ok, uncurry_apply_pair]
    set s6 := back_s3 s4 with hs6_def
    have hs6_len : s6.length = st.length := by
      rw [hs6_def, hback_s3, Slice.setSlice!_length]
    have hs6_get : ∀ p, p < st.length →
        s6.val[p]? =
          if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]? else st.val[p]? := by
      intro p hp
      rw [hs6_def, hback_s3, Slice.setSlice!_val, setSlice_getElem? st.val s4.val at_.val p
        (by rw [hs4v]; show at_.val + s1.length ≤ st.length; clear hatv; omega)]
      have hlen4 : s4.val.length = first.val := by rw [hs4v]; exact hs1l
      rw [hlen4]
      split
      · rename_i hcond
        rw [hs4v, hs1v, list_slice_getElem? _ _ _ _ (by omega), Nat.zero_add]
      · rfl
    have hat_eq : at_.val = (r.start.val + r.len.val + 0) % st.length := by
      rw [Nat.add_zero, hatv, hi0v, hcapv]
    have hfit0 : 0 + data.length ≤ st.length - r.len.val := by omega
    by_cases hlt_fc : first < cnt
    · simp only [hlt_fc, ↓reduceIte]
      have hlt_fcv : first.val < data.length := by have : first.val < cnt.val := hlt_fc; omega
      have hfirst_eq_rem : first.val = st.length - at_.val := by
        rcases Nat.le_total data.length (st.length - at_.val) with hle | hle
        · rw [hfirstv, Nat.min_eq_left hle] at hlt_fcv; exact absurd hlt_fcv (Nat.lt_irrefl _)
        · rw [hfirstv, Nat.min_eq_right hle]
      obtain ⟨s5, hs5, hs5v, hs5l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := first, «end» := cnt } data (by change first.val ≤ cnt.val; exact Nat.le_of_lt hlt_fc) (by dsimp only; omega))
      dsimp only at hs5v hs5l
      have ht1_view : lw.view (back0 s6) = s6 := hback0 s6 hs6_len
      obtain ⟨back1, hmut1, hback1⟩ := lw.as_mut (back0 s6)
      obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := cnt) (y := first) (by omega))
      obtain ⟨⟨s8, back_s8⟩, hs8, hs8v, hs8l, hback_s8⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          { «end» := i3 } s6 (by dsimp only; rw [hs6_len]; clear hatv; omega))
      dsimp only at hs8v hs8l hback_s8
      obtain ⟨⟨_, sum2, s9⟩, hc2, -, hsum2, hs9v⟩ := ok_of_spec
        (CodecMeaning.copy_spec sum1 s5 s8
          (by show s5.length = s8.length; omega)
          (by show s5.length + 8 ≤ Usize.max; omega))
      simp only at hsum2 hs9v
      simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hs5, hmut1, ht1_view, hi3,
        Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs8, hc2, bind_ok, uncurry_apply_pair]
      set s10 := back_s8 s9 with hs10_def
      have hs10_len : s10.length = st.length := by
        show (back_s8 s9).val.length = st.val.length; rw [hback_s8, setSlice_length]; exact hs6_len
      have hvt : lw.view (back1 s10) = s10 := hback1 s10 (by rw [ht1_view, hs6_len]; exact hs10_len)
      have ht_len : (lw.view (back1 s10)).length = st.length := by rw [hvt]; exact hs10_len
      have hsum_eq : sum2 = data.val.foldl CodecMeaning.ibyte sum := by
        rw [hsum2, hsum1, ← List.foldl_append, hs1v, hs5v]
        have h1 : data.val.slice 0 first.val = data.val.take first.val := by simp [List.slice]
        have h2 : data.val.slice first.val cnt.val = data.val.drop first.val := by
          simp [List.slice, hcntv, show data.length = data.val.length from rfl]
        rw [h1, h2, List.take_append_drop]
      have ht_get : ∀ p, p < st.length →
          (lw.view (back1 s10)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < data.length - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs10_def, hback_s8, setSlice_getElem? s6.val s9.val 0 p
          (by rw [hs9v]; show 0 + s5.length ≤ s6.length; rw [hs6_len]; omega)]
        have hlen9 : s9.val.length = data.length - first.val := by
          rw [hs9v]; show s5.length = data.length - first.val; omega
        simp only [Nat.zero_le, true_and, Nat.zero_add, hlen9, Nat.sub_zero]
        by_cases hp1 : at_.val ≤ p ∧ p < at_.val + first.val
        · have hnot2 : ¬ p < data.length - first.val := by clear hatv; omega
          simp only [hp1, and_self, ↓reduceIte, hnot2]
          rw [hs6_get p hp]
          simp only [hp1, and_self, ↓reduceIte]
        · simp only [hp1, ↓reduceIte]
          by_cases hp2 : p < data.length - first.val
          · simp only [hp2, ↓reduceIte]
            rw [hs9v, hs5v, list_slice_getElem? _ _ _ _ (by omega)]
          · simp only [hp2, ↓reduceIte]
            rw [hs6_get p hp]
            simp only [hp1, ↓reduceIte]
      obtain ⟨hwf', hrb', hwr', -⟩ := ring_write_at_post lw r 0 data (back1 s10) at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos hfit0 hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨{ r with storage := back1 s10 }, sum2, rfl, hwf', ht_len, rfl, rfl, hsum_eq, hrb',
        fun j hj => by simpa [Nat.add_zero] using hwr' j hj⟩
    · simp only [hlt_fc, ↓reduceIte]
      have hfeq : first.val = data.length := by have : ¬ first.val < cnt.val := hlt_fc; omega
      have hvt : lw.view (back0 s6) = s6 := hback0 s6 hs6_len
      have ht_len : (lw.view (back0 s6)).length = st.length := by rw [hvt]; exact hs6_len
      have hsum_eq : sum1 = data.val.foldl CodecMeaning.ibyte sum := by
        rw [hsum1, hs1v]
        have h1 : data.val.slice 0 first.val = data.val.take first.val := by simp [List.slice]
        rw [h1, List.take_of_length_le (Nat.le_of_eq hfeq.symm)]
      have ht_get : ∀ p, p < st.length →
          (lw.view (back0 s6)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < data.length - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs6_get p hp]
        have h0 : data.length - first.val = 0 := by omega
        simp [h0]
      obtain ⟨hwf', hrb', hwr', -⟩ := ring_write_at_post lw r 0 data (back0 s6) at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos hfit0 hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨{ r with storage := back0 s6 }, sum1, rfl, hwf', ht_len, rfl, rfl, hsum_eq, hrb',
        fun j hj => by simpa [Nat.add_zero] using hwr' j hj⟩

#print axioms ring_wrap_spec
#print axioms ring_room_spec
#print axioms ring_clear_spec
#print axioms ring_consume_spec
#print axioms ring_extend_spec
#print axioms ring_read_at_spec
#print axioms ring_read_at_zero_spec
#print axioms ring_write_spec
#print axioms ring_write_at_spec
#print axioms ring_copy_into_free_spec

end TcpLayerTopDataRing
