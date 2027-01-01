import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Ring.Wrap
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Ring.Consume
import TcpLayer.Effect.Ring.Extend

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRing

open TcpLayerAcceptable (ok_of_spec)

/-! # Per-function `*_spec` lemmas for `ring.Ring` (Phase 2 Data)

Total, invariant-independent per-function specifications for `ring.wrap` and
`ring.Ring.{room, clear, consume, extend, write, write_at, copy_into_free}`
over lawful buffer storage (`PoolProofs.Lawful`), expressing exact byte contents
via `ringSlice` / `ringBytes` with named projections only.
-/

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

theorem list_slice_getElem? {α : Type} (l : List α) (a b j : Nat) (h : j < b - a) :
    (l.slice a b)[j]? = l[a + j]? := by
  simp only [List.slice, List.getElem?_take_of_lt h, List.getElem?_drop]

/-- A ring that keeps its storage keeps its size. -/
theorem _root_.TcpLayerTopInv.RingWf.size_kept {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {r r' : ring.Ring B} (wf' : RingWf lw r') (wf : RingWf lw r)
    (same : r'.storage = r.storage) : r'.size.val = r.size.val := by
  rw [← wf'.stored, ← wf.stored, same]

/-- A well-formed ring holds as many octets as its length says. -/
theorem ringBytes_length {B : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B)
    (wf : RingWf lw r) : (ringBytes lw r).length = r.len.val := by
  by_cases empty : r.size.val = 0
  · rw [ringBytes, (wf.sized.2.2.2 empty).2, ringSlice_zero, List.length_nil]
  · exact ringSlice_length _ _ _ ((Nat.pos_of_ne_zero empty).trans_eq wf.stored.symm)

/-! ## `ring.wrap`, `ring.Ring.room`, `clear`, `consume`, `extend` -/

theorem ring_room_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (r : ring.Ring B) (hwf : RingSized r) :
    ∃ rm : Usize, ring.Ring.room bR bM r = ok rm ∧
      rm.val = r.size.val - r.len.val := by
  rw [TcpEffect.room_eq]
  obtain ⟨rm, hrm, hrmv, -⟩ := ok_of_spec (UScalar.sub_spec (x := r.size) (y := r.len) hwf.2.1)
  exact ⟨rm, hrm, hrmv⟩

theorem ring_clear_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (hwf : RingWf lw r) :
    ∃ r', ring.Ring.clear bR bM r = ok r' ∧
      r'.storage = r.storage ∧ r'.start = 0#usize ∧ r'.len = 0#usize ∧
      RingWf lw r' ∧ ringBytes lw r' = [] := by
  refine ⟨{ r with start := 0#usize, len := 0#usize }, TcpEffect.ring_clear_eq bR bM r, rfl, rfl, rfl, ?_, ?_⟩
  · exact ⟨⟨hwf.sized.1, Nat.zero_le _, fun hp => by simpa using hp, fun _ => ⟨rfl, rfl⟩⟩, hwf.stored⟩
  · simp [ringBytes, ringSlice_zero]

theorem ring_consume_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (count : Usize) (hwf : RingWf lw r) :
    ∃ r', ring.Ring.consume bR bM r count = ok r' ∧
      r'.storage = r.storage ∧ RingWf lw r' ∧
      r'.len.val = r.len.val - min count.val r.len.val ∧
      (0 < r.size.val →
        r'.start.val = (r.start.val + min count.val r.len.val) % r.size.val) ∧
      ringBytes lw r' = (ringBytes lw r).drop (min count.val r.len.val) := by
  obtain ⟨⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, stored⟩ := hwf
  set taken : Usize := TcpEffect.upTo count r.len with htaken
  have htakv : taken.val = min count.val r.len.val := TcpEffect.upTo_val count r.len
  obtain ⟨rem, hrem, hremv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := r.len) (y := taken) (by omega))
  by_cases hpos : r.size > 0#usize
  · have hposv : 0 < r.size.val := by
      have h0 : (0#usize).val = 0 := rfl
      have : (0#usize).val < r.size.val := hpos; omega
    have hst_lt : r.start.val < r.size.val := hwf_pos hposv
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := taken) (by rw [usize_max_eq]; omega))
    obtain ⟨st', hst', hst'v, hst'lt⟩ := TcpEffect.wrap_mod i1 r.size (by omega) (by omega)
    refine ⟨{ r with start := st', len := rem },
      (TcpEffect.consume_effect bR bM r count _).mpr
        (.around hrem hpos hi1 hst'), rfl, ?_, by dsimp only; omega,
      fun _ => by dsimp only; rw [hst'v, hi1v, htakv], ?_⟩
    · exact ⟨⟨hwf_cap, by dsimp only; omega, fun _ => by dsimp only; omega, fun hz => by dsimp only at hz; omega⟩, stored⟩
    · simp only [ringBytes, ringSlice_drop, hremv, hst'v, hi1v, htakv]
      have hlen_eq : (lw.view r.storage).val.length = r.size.val := stored
      rw [← hlen_eq, ringSlice_mod]
  · have hcap0 : r.size.val = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      have : ¬ (0#usize).val < r.size.val := hpos; omega
    have ⟨hst0, hlen0⟩ := hwf_zero hcap0
    refine ⟨{ r with len := rem },
      (TcpEffect.consume_effect bR bM r count _).mpr (.bare hrem hpos),
      rfl, ?_, by dsimp only; omega, fun hp => by omega, ?_⟩
    · exact ⟨⟨hwf_cap, by dsimp only; omega, fun hp => by dsimp only at hp; omega, fun _ => ⟨hst0, by dsimp only; omega⟩⟩, stored⟩
    · simp [ringBytes, ringSlice, show (lw.view r.storage).val.length = 0 from stored.trans hcap0]

theorem ring_extend_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (count : Usize) (hwf : RingWf lw r) :
    ∃ r', ring.Ring.extend bR bM r count = ok r' ∧
      r'.storage = r.storage ∧ r'.start = r.start ∧ RingWf lw r' ∧
      r'.len.val = r.len.val + min count.val (r.size.val - r.len.val) := by
  obtain ⟨⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, stored⟩ := hwf
  obtain ⟨rm, hrm, hrmv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := r.size) (y := r.len) (by omega))
  set c1 : Usize := TcpEffect.upTo count rm with hc1
  have hc1v : c1.val = min count.val (r.size.val - r.len.val) := by
    rw [hc1, TcpEffect.upTo_val]; omega
  obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec
    (UScalar.add_spec (x := r.len) (y := c1) (by rw [usize_max_eq]; omega))
  refine ⟨{ r with len := l1 },
    (by rw [TcpEffect.extend_eq, hrm, bind_ok, hl1, bind_ok]),
    rfl, rfl, ?_, by dsimp only; omega⟩
  exact ⟨⟨hwf_cap, by dsimp only; omega, hwf_pos, fun hz => by dsimp only at hz; exact ⟨(hwf_zero hz).1, by dsimp only; omega⟩⟩, stored⟩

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

theorem ring_write_post {B : Type}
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
  obtain ⟨⟨hwf_cap, hwf_len, hwf_pos, _⟩, stored⟩ := hwf
  rw [← hst_def] at stored
  rw [← stored] at hwf_cap hwf_len hwf_pos
  have hst_lt : r.start.val < st.length := hwf_pos hpos
  have hmod_at : ∀ m, (r.start.val + r.len.val + m) % st.length = (at_ + m) % st.length := by
    intro m; rw [hat, Nat.mod_add_mod]
  have hmod_other := ring_mod_other hpos hat hat_lt (by omega) hfirst
  refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega, fun _ => by dsimp only; omega, fun hz => by dsimp only at hz; omega⟩, ht_len.trans stored⟩, ?_, ?_⟩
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

theorem ring_write_at_post {B : Type}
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
  obtain ⟨⟨hwf_cap, hwf_len, hwf_pos, _⟩, stored⟩ := hwf
  rw [← hst_def] at stored
  rw [← stored] at hwf_cap hwf_len hwf_pos
  have hst_lt : r.start.val < st.length := hwf_pos hpos
  have hmod_at : ∀ m, (r.start.val + r.len.val + offset + m) % st.length = (at_ + m) % st.length := by
    intro m; rw [hat, Nat.mod_add_mod]
  have hmod_other := ring_mod_other hpos hat hat_lt (by omega) hfirst
  refine ⟨⟨⟨by dsimp only; omega, by dsimp only; omega, fun _ => by dsimp only; omega, fun hz => by dsimp only at hz; omega⟩, ht_len.trans stored⟩, ?_, ?_, ?_⟩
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

#print axioms ring_room_spec
#print axioms ring_clear_spec
#print axioms ring_consume_spec
#print axioms ring_extend_spec
end TcpLayerTopDataRing
