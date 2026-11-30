import TcpLayerTopCloseArriveAckSyncSpec
import TcpLayerTopDataRunsMem

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `note_urgent`, `Ring.write`/`write_at`/`extend`, `write_uncovered`, `hold_early`, `join_early_held`, `text_taken`, `take_text`, and `arrive_text`

Covers `arrive.Conn.arrive_text` in `Established`, `FinWait1`, and `FinWait2`
(used by `ArriveOpenFin` when `FIN = true` segments carry payload or `URG`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec TcpLayerTopCloseArriveAckSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

/-- Taking the first peer FIN clears held runs and preserves bytes already
placed in the receive ring. -/
theorem arrive_fin_open_receive_frame {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c final : conn.Conn B E}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (fresh : c.recv.fin = false) (bounded : c.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin bR bM eR eM c = ok final) :
    final.recv_buffer = c.recv_buffer ∧ final.early.len = 0#usize ∧
      final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs := by
  obtain ⟨actual, called, _, completed⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM c bounded
  rw [run] at called
  obtain rfl := TcpLayerArrive.ok_inj called
  obtain ⟨_, _, _, _, _, established, wait1, wait2, -⟩ := completed fresh
  rcases state with est | closing | waiting
  · obtain ⟨off, on⟩ := established est
    cases idle : c.idle
    · rw [off idle]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, row, -⟩ := on idle
      rw [row]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨unsent, sent⟩ := wait1 closing
    cases fin : c.send.fin with
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl fin)
      cases idle : c.idle
      · rw [off idle]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, row, -⟩ := on idle
        rw [row]
        exact ⟨rfl, rfl, rfl, rfl⟩
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr fin)
      cases idle : c.idle
      · rw [off idle]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, row, -⟩ := on idle
        rw [row]
        exact ⟨rfl, rfl, rfl, rfl⟩
    | Sent position =>
      obtain ⟨acked, pending⟩ := sent position fin
      by_cases done : c.send.una.val > position.val
      · obtain ⟨_, row, -⟩ := acked done
        rw [row]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨off, on⟩ := pending done
        cases idle : c.idle
        · rw [off idle]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, _, row, -⟩ := on idle
          rw [row]
          exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, row, -⟩ := wait2 waiting
    rw [row]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem arrive_fin_open_receive_storage {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c final : conn.Conn B E}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (fresh : c.recv.fin = false) (bounded : c.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin bR bM eR eM c = ok final) :
    final.recv_buffer = c.recv_buffer ∧ final.early.len = 0#usize := by
  have frame := arrive_fin_open_receive_frame state fresh bounded run
  exact ⟨frame.1, frame.2.1⟩

/-- When the native scan reaches the stored FIN inside the window, the join
takes that FIN after assembling the contiguous held run. -/
theorem arrive_join_held_fin_at_reached {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (ringWf : RingWf lwB c.recv_buffer) (runs : TcpLayerSackInv.RunsInv lwE c.early lo hi)
    (nextLe : c.recv.next.val ≤ hi)
    (room : hi - c.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    {held : assemble.Runs E}
    (reached : assemble.Runs.reached eR eM c.early c.recv.next = ok (c.recv_cold.early_fin, held))
    (inside : c.recv_cold.early_fin < c.recv.edge)
    (bounded : c.recv.edge.val ≤ seq.LIMIT.val) (fresh : c.recv.fin = false) :
    ∃ beforeFin final, arrive.Conn.join_early_held bR bM eR eM c = ok final ∧
      arrive.Conn.arrive_fin bR bM eR eM beforeFin = ok final ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.recv_buffer.len.val =
        c.recv_buffer.len.val + (c.recv_cold.early_fin.val - c.recv.next.val) ∧
      beforeFin.recv.edge = c.recv.edge ∧ beforeFin.recv.fin = false ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧ final.recv.fin = true ∧
      final.recv.edge = c.recv.edge ∧ final.ack_owed = true ∧
      RingWf lwB beforeFin.recv_buffer ∧
      beforeFin.recv_buffer.storage = c.recv_buffer.storage ∧
      beforeFin.recv_buffer.start = c.recv_buffer.start ∧
      (∀ q, c.recv.next.val ≤ q → q < beforeFin.recv.next.val →
        inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q) ∧
      beforeFin.recv.irs = c.recv.irs ∧ beforeFin.congestion = c.congestion ∧
      beforeFin = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := beforeFin.cold_mask
        incarnation.recv := { c.recv with next := beforeFin.recv.next },
        recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
      (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length := by
  obtain ⟨beforeFin, joined, same, wf, storage, start, _, rowsLen, _, _, len, _, scan⟩ :=
    TcpLayerTopDataArriveText.arrive_join_early_held_spec lwB lwE c lo hi ringWf runs nextLe room
  have nextFin : beforeFin.recv.next = c.recv_cold.early_fin :=
    (Prod.mk.inj (TcpLayerArrive.ok_inj (scan.symm.trans reached))).1
  rw [nextFin] at len
  have edge' : beforeFin.recv.edge = c.recv.edge := by rw [same]
  have fresh' : beforeFin.recv.fin = false := by rw [same]; exact fresh
  have nativeState : beforeFin.state = c.state := by rw [same]
  have nativeSend : beforeFin.send = c.send := by rw [same]
  have nativeNow : beforeFin.now = c.now := by rw [same]
  have inside' : beforeFin.recv.next < c.recv.edge := by rw [nextFin]; exact inside
  have bound : beforeFin.recv.next.val < seq.LIMIT.val := by
    have h : beforeFin.recv.next.val < c.recv.edge.val := inside'
    omega
  obtain ⟨final, finRun, _, _⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM beforeFin bound
  have guard : beforeFin.recv.next = c.recv_cold.early_fin ∧ beforeFin.recv.next < c.recv.edge :=
    ⟨nextFin, inside'⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true guard), finRun] at joined
  have afterNext := (TcpLayerArrive.arrive_fin_next bR bM eR eM beforeFin final finRun).1
  rw [fresh', nextFin] at afterNext
  change final.recv.next.val = c.recv_cold.early_fin.val + 1 at afterNext
  obtain ⟨done, edgeFinal⟩ := TcpLayerArrive.arrive_fin_fin_edge bR bM eR eM beforeFin final finRun
  obtain ⟨reachedNext, reachedEarly, scanned, -, -, -, -, covers, -, -⟩ :=
    TcpLayerTopDataRunsMem.assemble_runs_reached_mem_spec lwE c.early c.recv.next lo hi runs nextLe
  have reachedFin : reachedNext = c.recv_cold.early_fin :=
    (Prod.mk.inj (TcpLayerArrive.ok_inj (scanned.symm.trans reached))).1
  rw [reachedFin, ← nextFin] at covers
  exact ⟨beforeFin, final, joined, finRun, nextFin, len, edge', fresh', nativeState, nativeSend,
    nativeNow, afterNext, done, edgeFinal.trans edge',
    TcpLayerArrive.arrive_fin_ack_owed bR bM eR eM beforeFin final finRun, wf, storage, start, covers,
    by rw [same], by rw [same], same, rowsLen⟩

section Helpers

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem usize_max_ge_slice_len {α : Type} (s : Slice α) :
    s.length ≤ UScalar.max UScalarTy.Usize := by
  have hb := s.len.hBounds
  rw [UScalar.max_def]
  simp only [Slice.len_val, Slice.length] at hb ⊢
  omega

private theorem usize_le_u64 (x : Usize) : x.val < 2 ^ 64 := by
  have hb := x.hBounds
  have hs : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  omega

private theorem cast_u64_usize (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (usize_le_u64 x)

private theorem slice_len_lt_usize_bits {α : Type} (s : Slice α) :
    s.length < 2 ^ UScalarTy.Usize.numBits := by
  have := s.len.hBounds
  simpa [Slice.len_val] using this

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

private theorem sub_ok {ty : UScalarTy} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z : UScalar ty, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

private theorem one_usize_val : (1#usize).val = 1 := rfl
private theorem zero_usize_val : (0#usize).val = 0 := rfl

private theorem add_mod_eq {a b c m : Nat} (h : a % m = c) (hc : c < m) :
    (a + b) % m = (c + b) % m := by
  rw [Nat.add_mod a b m, Nat.add_mod c b m, h, Nat.mod_eq_of_lt hc]

private theorem seq_min64_total (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val :=
  seq_min64_spec a b

private theorem slice_index_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  exact ⟨x, hx, hxv⟩

private theorem setSlice_length {α : Type} (l s : List α) (i : Nat) :
    (l.setSlice! i s).length = l.length := by
  simp [List.length_setSlice!]

private theorem setSlice_getElem_outside {α : Type} [Inhabited α] (l s : List α) (i k : Nat)
    (hk : k < l.length) (hout : k < i ∨ i + s.length ≤ k) :
    (l.setSlice! i s)[k]'(by rw [setSlice_length]; exact hk) = l[k] := by
  have h1 := List.getElem!_setSlice!_same l s i k hout
  rw [getElem!_pos _ k (by rw [setSlice_length]; exact hk), getElem!_pos l k hk] at h1
  exact h1

private theorem setSlice_getElem_inside {α : Type} [Inhabited α] (l s : List α) (i j : Nat)
    (hj : j < s.length) (hfit : i + j < l.length) :
    (l.setSlice! i s)[i + j]'(by rw [setSlice_length]; exact hfit) = s[j] := by
  have h1 : (l.setSlice! i s)[i + j]! = s[j]! := by
    have := List.getElem!_setSlice!_middle l s i (i + j) ⟨by omega, by omega, by omega⟩
    simpa [Nat.add_sub_cancel_left] using this
  rw [getElem!_pos _ (i + j) (by rw [setSlice_length]; exact hfit), getElem!_pos s j hj] at h1
  exact h1

theorem ring_wrap_spec (at_ cap : Usize) (_hcap : 0 < cap.val) (hbound : at_.val < 2 * cap.val) :
    ∃ w : Usize, ring.wrap at_ cap = ok w ∧ w.val = at_.val % cap.val ∧ w.val < cap.val := by
  unfold ring.wrap
  by_cases hlt : at_ < cap
  · have hv : at_.val < cap.val := hlt
    exact ⟨at_, by simp [hlt], (Nat.mod_eq_of_lt hv).symm, hv⟩
  · have hge : cap.val ≤ at_.val := by have : ¬ (at_.val < cap.val) := hlt; omega
    obtain ⟨w, hw, hwv⟩ := sub_ok at_ cap hge
    have hmod : at_.val % cap.val = at_.val - cap.val := by
      have h1 : at_.val = (at_.val - cap.val) + cap.val := by omega
      conv_lhs => rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨w, by simp only [hlt, ↓reduceIte, hw], by omega, by omega⟩

theorem ring_extend_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (count : Usize)
    (hwf : RingWf lwB r) (hfit : count.val ≤ (lwB.view r.storage).length - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.extend iR iM r count = ok r' ∧
      r'.storage = r.storage ∧ r'.start = r.start ∧
      r'.len.val = r.len.val + count.val ∧
      RingWf lwB r' := by
  unfold ring.Ring.extend
  have hlen_le : r.len.val ≤ (lwB.view r.storage).length := hwf.2.1
  have hmax := usize_max_ge_slice_len (lwB.view r.storage)
  obtain ⟨room, hroom, hroomv⟩ := sub_ok (lwB.view r.storage).len r.len (by simpa [Slice.len_val] using hlen_le)
  simp only [Slice.len_val] at hroomv
  set c1 : Usize := if count < room then count else room
  have hc1_ok : (if count < room then ok count else ok room) = ok c1 := by dsimp only [c1]; split <;> rfl
  have hc1_v : c1.val = count.val := by
    dsimp only [c1]; split
    · rfl
    · rename_i h; have : ¬ (count.val < room.val) := h; omega
  obtain ⟨l', hl', hl'v⟩ := add_ok r.len c1 (by omega)
  refine ⟨{ r with len := l' }, ?_, rfl, rfl, by dsimp only; omega,
    ⟨hwf.1, by dsimp only; omega, hwf.2.2.1,
     fun h0 => ⟨(hwf.2.2.2 h0).1, by dsimp only at h0 ⊢; omega⟩⟩⟩
  rw [lwB.as_ref, bind_ok]; dsimp only
  rw [hroom, bind_ok, hc1_ok, bind_ok, hl', bind_ok]

private theorem ring_copy_at_total {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lwB r) (hpos : 0 < data.length)
    (hfit : offset.val + data.length ≤ (lwB.view r.storage).length - r.len.val) :
    let cap := (lwB.view r.storage).length
    ∃ (t : B),
      (do
        let i ← r.start + r.len
        let i1 ← i + offset
        let at_ ← ring.wrap i1 (lwB.view r.storage).len
        let i2 ← (lwB.view r.storage).len - at_
        let first ← if data.len < i2 then ok data.len else ok i2
        let (s1, as_mut_back) ← iM.as_mut r.storage
        let i3 ← at_ + first
        let (s2, index_mut_back) ←
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s1
            { start := at_, «end» := i3 }
        let s3 ←
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
            { «end» := first }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
        if first < data.len then
          let s5 := index_mut_back s4
          let t0 := as_mut_back s5
          let (s6, as_mut_back1) ← iM.as_mut t0
          let i4 ← data.len - first
          let (s7, index_mut_back1) ←
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s6
              { «end» := i4 }
          let s8 ←
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data
              { start := first }
          let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
          let s10 := index_mut_back1 s9
          ok { r with storage := as_mut_back1 s10 }
        else
          let s5 := index_mut_back s4
          ok { r with storage := as_mut_back s5 }) = ok { r with storage := t } ∧
      (lwB.view t).length = cap ∧
      (∀ k, k < cap →
        (∀ j, j < data.length → k ≠ (r.start.val + r.len.val + offset.val + j) % cap) →
        (lwB.view t).val[k]? = (lwB.view r.storage).val[k]?) ∧
      (∀ j, j < data.length →
        (lwB.view t).val[(r.start.val + r.len.val + offset.val + j) % cap]? = data.val[j]?) := by
  intro cap
  have hcap_half : cap ≤ Usize.max / 2 := hwf.1
  have hcap_pos : 0 < cap := by omega
  have hst_lt : r.start.val < cap := hwf.2.2.1 hcap_pos
  have hlen_le : r.len.val ≤ cap := hwf.2.1
  have hmax : Usize.max = UScalar.max UScalarTy.Usize := by
    simp [Usize.max_def, UScalar.max_def, Usize.numBits, UScalarTy.numBits]
  obtain ⟨i, hi, hiv⟩ := add_ok r.start r.len (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := add_ok i offset (by omega)
  obtain ⟨at_, hat, hatv, hat_lt⟩ := ring_wrap_spec i1 (lwB.view r.storage).len (by simpa using hcap_pos) (by simpa [Slice.len_val] using (by omega : i1.val < 2 * cap))
  simp only [Slice.len_val] at hatv hat_lt
  obtain ⟨i2, hi2, hi2v⟩ := sub_ok (lwB.view r.storage).len at_ (by simpa [Slice.len_val] using (by omega : at_.val ≤ cap))
  simp only [Slice.len_val] at hi2v
  set first : Usize := if data.len < i2 then data.len else i2
  have hfirst_ok : (if data.len < i2 then ok data.len else ok i2) = ok first := by dsimp only [first]; split <;> rfl
  have hfirst_v : first.val = min data.length (cap - at_.val) := by
    dsimp only [first]; split
    · rename_i h; have : data.len.val < i2.val := h; simp only [Slice.len_val] at this; rw [Slice.len_val]; omega
    · rename_i h; have : ¬ (data.len.val < i2.val) := h; simp only [Slice.len_val] at this; omega
  obtain ⟨back0, hmut0, hback0⟩ := lwB.as_mut r.storage
  obtain ⟨i3, hi3, hi3v⟩ := add_ok at_ first (by omega)
  obtain ⟨⟨s2, idx_back0⟩, him0, hs2_val, hs2_len, hidx0⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := at_, «end» := i3 }
      (lwB.view r.storage) (by change at_.val ≤ i3.val; omega) (by change i3.val ≤ cap; omega))
  dsimp only at hs2_len
  obtain ⟨s3, hi_s3, hs3_val, hs3_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first }
      data (by change first.val ≤ data.length; omega))
  dsimp only at hs3_len
  obtain ⟨s4, hcopy0, hs4_eq⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3 (by omega))
  have hs5_len : (idx_back0 s4).length = cap := by
    have h1 := hidx0 s4
    rw [h1]; simp [Slice.length, Slice.setSlice!, setSlice_length, cap]
  have hs5_l : (idx_back0 s4).val.length = cap := hs5_len
  have hs5_val : (idx_back0 s4).val = (lwB.view r.storage).val.setSlice! at_.val s3.val := by
    rw [hidx0 s4, hs4_eq]; simp [Slice.setSlice!]
  have ht0_view : lwB.view (back0 (idx_back0 s4)) = idx_back0 s4 := hback0 (idx_back0 s4) hs5_len
  have hat_eq : (r.start.val + r.len.val + offset.val) % cap = at_.val := by
    dsimp only [cap]; rw [hatv, hi1v, hiv]
  by_cases hwrap : first < data.len
  · have hwrapv : first.val < data.length := by simpa [Slice.len_val] using hwrap
    have hfirst_eq : first.val = cap - at_.val := by omega
    obtain ⟨back1, hmut1, hback1⟩ := lwB.as_mut (back0 (idx_back0 s4))
    obtain ⟨i4, hi4, hi4v⟩ := sub_ok data.len first (by simpa [Slice.len_val] using (by omega : first.val ≤ data.length))
    simp only [Slice.len_val] at hi4v
    obtain ⟨⟨s7, idx_back1⟩, him1, hs7_val, hs7_len, hidx1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i4 }
        (lwB.view (back0 (idx_back0 s4))) (by rw [ht0_view, hs5_len]; change i4.val ≤ cap; omega))
    dsimp only at hs7_len
    obtain ⟨s8, hi_s8, hs8_val, hs8_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := first }
        data (by change first.val ≤ data.length; omega))
    dsimp only at hs8_len
    obtain ⟨s9, hcopy1, hs9_eq⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 (by omega))
    have hs10_len : (idx_back1 s9).length = cap := by
      change (idx_back1 s9).val.length = cap
      rw [hidx1 s9, setSlice_length, ht0_view]; exact hs5_len
    have hs10_l : (idx_back1 s9).val.length = cap := hs10_len
    have ht1_view : lwB.view (back1 (idx_back1 s9)) = idx_back1 s9 :=
      hback1 (idx_back1 s9) (by rw [ht0_view, hs5_len]; exact hs10_len)
    have ht1_val : (lwB.view (back1 (idx_back1 s9))).val =
        ((lwB.view r.storage).val.setSlice! at_.val s3.val).setSlice! 0 s8.val := by
      rw [ht1_view, hidx1 s9, hs9_eq, ht0_view, hs5_val]
    have hlt_at : i4.val ≤ at_.val := by omega
    refine ⟨back1 (idx_back1 s9), ?_, by rw [ht1_view]; exact hs10_len, ?_, ?_⟩
    · simp only [hi, bind_ok, hi1, hat, hi2, hfirst_ok, hmut0, uncurry_apply_pair, hi3,
        core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, him0,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, hi_s3, hcopy0,
        hwrap, ↓reduceIte, hmut1, hi4, core.slice.index.SliceIndexRangeToUsizeSlice, him1,
        core.slice.index.SliceIndexRangeFromUsizeSlice, hi_s8, hcopy1]
    · intro k hk hnot
      rw [List.getElem?_eq_getElem (by rw [ht1_view, hs10_l]; exact hk),
          List.getElem?_eq_getElem (show k < (lwB.view r.storage).val.length from hk)]
      congr 1
      have hmid_len : ((lwB.view r.storage).val.setSlice! at_.val s3.val).length = cap := by
        rw [setSlice_length]
      have hk_ge_i4 : i4.val ≤ k := by
        by_contra hlt_k
        have hlt_k' : k < i4.val := by omega
        apply hnot (first.val + k) (by omega)
        rw [add_mod_eq hat_eq hat_lt, show at_.val + (first.val + k) = k + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hk_lt_at : k < at_.val := by
        by_contra hge_at
        have hge_at' : at_.val ≤ k := by omega
        apply hnot (k - at_.val) (by omega)
        rw [add_mod_eq hat_eq hat_lt, show at_.val + (k - at_.val) = k by omega, Nat.mod_eq_of_lt hk]
      have hstep1 := setSlice_getElem_outside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 k
        (by rw [hmid_len]; exact hk) (Or.inr (by rw [Nat.zero_add]; change s8.length ≤ k; omega))
      have hstep2 := setSlice_getElem_outside (lwB.view r.storage).val s3.val at_.val k hk (Or.inl hk_lt_at)
      simpa only [ht1_val] using hstep1.trans hstep2
    · intro j hj
      have hidx_eq : (r.start.val + r.len.val + offset.val + j) % cap = (at_.val + j) % cap :=
        add_mod_eq hat_eq hat_lt
      rw [hidx_eq]
      have hmod_lt : (at_.val + j) % cap < cap := Nat.mod_lt _ hcap_pos
      rw [List.getElem?_eq_getElem (by rw [ht1_view, hs10_l]; exact hmod_lt),
          List.getElem?_eq_getElem (show j < data.val.length from hj)]
      congr 1
      by_cases hj1 : j < first.val
      · have hm : (at_.val + j) % cap = at_.val + j := Nat.mod_eq_of_lt (by omega)
        have hstep1 := setSlice_getElem_outside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 (at_.val + j)
          (by rw [setSlice_length]; change at_.val + j < cap; omega)
          (Or.inr (by rw [Nat.zero_add]; change s8.length ≤ at_.val + j; omega))
        have hstep2 := setSlice_getElem_inside (lwB.view r.storage).val s3.val at_.val j
          (by change j < s3.length; omega) (by change at_.val + j < cap; omega)
        have hs3_get : s3.val[j]'(by change j < s3.length; omega) = data.val[j] := by
          simp only [hs3_val]
          simpa only [Nat.zero_add] using
            List.getElem_slice 0 first.val j data.val ⟨by change first.val ≤ data.length; omega, by omega⟩
        simpa only [hm, ht1_val] using (hstep1.trans hstep2).trans hs3_get
      · have hm : (at_.val + j) % cap = j - first.val := by
          rw [show at_.val + j = (j - first.val) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hstep1 := setSlice_getElem_inside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 (j - first.val)
          (by change j - first.val < s8.length; omega) (by rw [setSlice_length]; change 0 + (j - first.val) < cap; omega)
        have hs8_get : s8.val[j - first.val]'(by change j - first.val < s8.length; omega) = data.val[j] := by
          simp [hs8_val, List.getElem_drop, Nat.add_sub_of_le (by omega : first.val ≤ j)]
        simpa only [hm, ht1_val, Nat.zero_add] using hstep1.trans hs8_get
  · have hnowrap : data.length ≤ cap - at_.val := by
      have : ¬ (first.val < data.len.val) := hwrap; simp only [Slice.len_val] at this; omega
    have hfirst_eq : first.val = data.length := by omega
    refine ⟨back0 (idx_back0 s4), ?_, by rw [ht0_view]; exact hs5_len, ?_, ?_⟩
    · simp only [hi, bind_ok, hi1, hat, hi2, hfirst_ok, hmut0, uncurry_apply_pair, hi3,
        core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, him0,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, hi_s3, hcopy0,
        hwrap, ↓reduceIte]
    · intro k hk hnot
      rw [List.getElem?_eq_getElem (by rw [ht0_view, hs5_l]; exact hk),
          List.getElem?_eq_getElem (show k < (lwB.view r.storage).val.length from hk)]
      congr 1
      have hout : k < at_.val ∨ at_.val + s3.val.length ≤ k := by
        by_contra h
        push Not at h
        have hs3_l : s3.val.length = first.val := hs3_len
        apply hnot (k - at_.val) (by omega)
        rw [add_mod_eq hat_eq hat_lt, show at_.val + (k - at_.val) = k by omega, Nat.mod_eq_of_lt hk]
      have hstep := setSlice_getElem_outside (lwB.view r.storage).val s3.val at_.val k hk hout
      simpa only [ht0_view, hs5_val] using hstep
    · intro j hj
      have hidx_eq : (r.start.val + r.len.val + offset.val + j) % cap = at_.val + j := by
        rw [add_mod_eq hat_eq hat_lt]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hidx_eq]
      rw [List.getElem?_eq_getElem (by rw [ht0_view, hs5_l]; omega),
          List.getElem?_eq_getElem (show j < data.val.length from hj)]
      congr 1
      have hstep := setSlice_getElem_inside (lwB.view r.storage).val s3.val at_.val j
        (by change j < s3.length; omega) (by change at_.val + j < cap; omega)
      have hs3_get : s3.val[j]'(by change j < s3.length; omega) = data.val[j] := by
        simp only [hs3_val]
        simpa only [Nat.zero_add] using
          List.getElem_slice 0 first.val j data.val ⟨by change first.val ≤ data.length; omega, by omega⟩
      simpa only [ht0_view, hs5_val] using hstep.trans hs3_get

theorem ring_write_at_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lwB r)
    (hfit : offset.val + data.length ≤ (lwB.view r.storage).length - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.write_at iR iM r offset data = ok r' ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      (lwB.view r'.storage).length = (lwB.view r.storage).length ∧
      RingWf lwB r' ∧
      (∀ k, k < (lwB.view r.storage).length →
        (k < r.len.val + offset.val ∨ r.len.val + offset.val + data.length ≤ k) →
        ringByteAt lwB r' k = ringByteAt lwB r k) ∧
      (∀ j, j < data.length →
        ringByteAt lwB r' (r.len.val + offset.val + j) = UInt8.ofNat (data.val[j]!).val) := by
  unfold ring.Ring.write_at
  rw [lwB.as_ref, bind_ok]
  by_cases h0 : data.len = 0#usize
  · have hlen0 : data.length = 0 := by
      have := congrArg UScalar.val h0; simpa [Slice.len_val] using this
    exact ⟨r, by simp [h0], rfl, rfl, rfl, hwf, fun _ _ _ => rfl, fun j hj => by omega⟩
  · have hpos : 0 < data.length := by
      by_contra h
      apply h0; apply UScalar.eq_of_val_eq
      have : data.length = 0 := by omega
      simpa [Slice.len_val] using this
    obtain ⟨t, ht, hcap_eq, hout, hin⟩ := ring_copy_at_total iR iM lwB r offset data hwf hpos hfit
    have hcap_pos : 0 < (lwB.view r.storage).length := by omega
    refine ⟨{ r with storage := t }, by dsimp only; rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]; exact ht, rfl, rfl, hcap_eq,
      ⟨by rw [hcap_eq]; exact hwf.1, by rw [hcap_eq]; exact hwf.2.1,
       fun h => by rw [hcap_eq]; exact hwf.2.2.1 (by rw [← hcap_eq]; exact h),
       fun h => hwf.2.2.2 (by rw [← hcap_eq]; exact h)⟩, ?_, ?_⟩
    · intro k hk hnot
      unfold ringByteAt
      simp only [hcap_eq, show (lwB.view r.storage).length ≠ 0 by omega, ↓reduceIte]
      have hidx_lt : (r.start.val + k) % (lwB.view r.storage).length < (lwB.view r.storage).length :=
        Nat.mod_lt _ hcap_pos
      have hne : ∀ j, j < data.length →
          (r.start.val + k) % (lwB.view r.storage).length ≠
          (r.start.val + r.len.val + offset.val + j) % (lwB.view r.storage).length := by
        intro j hj heq
        have h1 : r.len.val + offset.val + j < (lwB.view r.storage).length := by omega
        have hmod_cancel : ∀ a b : Nat, a < (lwB.view r.storage).length → b < (lwB.view r.storage).length →
            (r.start.val + a) % (lwB.view r.storage).length = (r.start.val + b) % (lwB.view r.storage).length → a = b := by
          intro a b ha hb hab
          have hst := hwf.2.2.1 hcap_pos
          have ha_case : (r.start.val + a) % (lwB.view r.storage).length =
              if r.start.val + a < (lwB.view r.storage).length then r.start.val + a else r.start.val + a - (lwB.view r.storage).length := by
            split
            · rename_i hlt; exact Nat.mod_eq_of_lt hlt
            · conv_lhs => rw [show r.start.val + a = (r.start.val + a - (lwB.view r.storage).length) + (lwB.view r.storage).length by omega]
              rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          have hb_case : (r.start.val + b) % (lwB.view r.storage).length =
              if r.start.val + b < (lwB.view r.storage).length then r.start.val + b else r.start.val + b - (lwB.view r.storage).length := by
            split
            · rename_i hlt; exact Nat.mod_eq_of_lt hlt
            · conv_lhs => rw [show r.start.val + b = (r.start.val + b - (lwB.view r.storage).length) + (lwB.view r.storage).length by omega]
              rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          rw [ha_case, hb_case] at hab
          split at hab <;> split at hab <;> omega
        have := hmod_cancel k (r.len.val + offset.val + j) hk h1
          (by simpa [Nat.add_assoc] using heq)
        omega
      have hget := hout ((r.start.val + k) % (lwB.view r.storage).length) hidx_lt hne
      simp only [List.getD, hget]
    · intro j hj
      unfold ringByteAt
      simp only [hcap_eq, show (lwB.view r.storage).length ≠ 0 by omega, ↓reduceIte]
      have hget := hin j hj
      rw [show r.start.val + r.len.val + offset.val + j = r.start.val + (r.len.val + offset.val + j) by omega] at hget
      rw [List.getD, hget, List.getElem?_eq_getElem (show j < data.val.length from hj), Option.getD_some,
        getElem!_pos data.val j hj]

theorem ring_write_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (data : Slice U8)
    (hwf : RingWf lwB r)
    (hfit : data.length ≤ (lwB.view r.storage).length - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.write iR iM r data = ok (data.len, r') ∧
      r'.start = r.start ∧ r'.len.val = r.len.val + data.length ∧
      (lwB.view r'.storage).length = (lwB.view r.storage).length ∧
      RingWf lwB r' ∧
      (∀ k, k < r.len.val → ringByteAt lwB r' k = ringByteAt lwB r k) ∧
      (∀ j, j < data.length → ringByteAt lwB r' (r.len.val + j) = UInt8.ofNat (data.val[j]!).val) := by
  unfold ring.Ring.write
  rw [lwB.as_ref, bind_ok]
  set cap := (lwB.view r.storage).length
  by_cases hcap0 : (lwB.view r.storage).len = 0#usize
  · have hc0 : cap = 0 := by have := congrArg UScalar.val hcap0; simpa [Slice.len_val, cap] using this
    have hd0 : data.length = 0 := by omega
    have hdl0 : data.len = 0#usize := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hd0)
    refine ⟨r, by simp [hcap0, hdl0], rfl, by omega, rfl, hwf, fun _ _ => rfl, fun j hj => by omega⟩
  · have hcap_pos : 0 < cap := by
      by_contra h
      apply hcap0; apply UScalar.eq_of_val_eq
      have : cap = 0 := by omega
      simpa [Slice.len_val, cap] using this
    have hlen_le : r.len.val ≤ cap := hwf.2.1
    have hst_lt : r.start.val < cap := hwf.2.2.1 hcap_pos
    have hcap_half : cap ≤ Usize.max / 2 := hwf.1
    have hmax : Usize.max = UScalar.max UScalarTy.Usize := by
      simp [Usize.max_def, UScalar.max_def, Usize.numBits, UScalarTy.numBits]
    obtain ⟨room, hroom, hroomv⟩ := sub_ok (lwB.view r.storage).len r.len (by simpa [Slice.len_val] using hlen_le)
    simp only [Slice.len_val] at hroomv
    have hcount_ok : (if data.len < room then ok data.len else ok room) = ok data.len := by
      by_cases hlt : data.len < room
      · simp [hlt]
      · have hge : room.val ≤ data.len.val := by have : ¬ (data.len.val < room.val) := hlt; omega
        simp only [Slice.len_val] at hge
        have heq : room = data.len := UScalar.eq_of_val_eq (by rw [Slice.len_val]; omega)
        simp [hlt, heq]
    obtain ⟨i1, hi1, hi1v⟩ := add_ok r.start r.len (by omega)
    obtain ⟨at_, hat, hatv, hat_lt⟩ := ring_wrap_spec i1 (lwB.view r.storage).len (by simpa using hcap_pos)
      (by simpa [Slice.len_val] using (by omega : i1.val < 2 * cap))
    simp only [Slice.len_val] at hatv hat_lt
    obtain ⟨i2, hi2, hi2v⟩ := sub_ok (lwB.view r.storage).len at_ (by simpa [Slice.len_val] using (by omega : at_.val ≤ cap))
    simp only [Slice.len_val] at hi2v
    set first : Usize := if data.len < i2 then data.len else i2
    have hfirst_ok : (if data.len < i2 then ok data.len else ok i2) = ok first := by dsimp only [first]; split <;> rfl
    have hfirst_v : first.val = min data.length (cap - at_.val) := by
      dsimp only [first]; split
      · rename_i h; have : data.len.val < i2.val := h; simp only [Slice.len_val] at this; rw [Slice.len_val]; omega
      · rename_i h; have : ¬ (data.len.val < i2.val) := h; simp only [Slice.len_val] at this; omega
    obtain ⟨back0, hmut0, hback0⟩ := lwB.as_mut r.storage
    obtain ⟨i3, hi3, hi3v⟩ := add_ok at_ first (by omega)
    obtain ⟨⟨s2, idx_back0⟩, him0, _, hs2_len, hidx0⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := at_, «end» := i3 }
        (lwB.view r.storage) (by change at_.val ≤ i3.val; omega) (by change i3.val ≤ cap; omega))
    dsimp only at hs2_len
    obtain ⟨s3, hi_s3, hs3_val, hs3_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first }
        data (by change first.val ≤ data.length; omega))
    dsimp only at hs3_len
    obtain ⟨s4, hcopy0, hs4_eq⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3 (by omega))
    have hs5_len : (idx_back0 s4).length = cap := by
      rw [hidx0 s4]; simp [Slice.length, Slice.setSlice!, setSlice_length, cap]
    have hs5_l : (idx_back0 s4).val.length = cap := hs5_len
    have hs5_val : (idx_back0 s4).val = (lwB.view r.storage).val.setSlice! at_.val s3.val := by
      rw [hidx0 s4, hs4_eq]; simp [Slice.setSlice!]
    have ht0_view : lwB.view (back0 (idx_back0 s4)) = idx_back0 s4 := hback0 (idx_back0 s4) hs5_len
    have hat_eq : (r.start.val + r.len.val) % cap = at_.val := by
      dsimp only [cap]; rw [hatv, hi1v]
    obtain ⟨len', hlen', hlen'v⟩ := add_ok r.len data.len (by simp only [Slice.len_val]; omega)
    simp only [Slice.len_val] at hlen'v
    have hmod_cancel : ∀ a b : Nat, a < cap → b < cap →
        (r.start.val + a) % cap = (r.start.val + b) % cap → a = b := by
      intro a b ha hb hab
      have ha_c : (r.start.val + a) % cap = if r.start.val + a < cap then r.start.val + a else r.start.val + a - cap := by
        split
        · rename_i hlt; exact Nat.mod_eq_of_lt hlt
        · conv_lhs => rw [show r.start.val + a = (r.start.val + a - cap) + cap by omega]
          rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      have hb_c : (r.start.val + b) % cap = if r.start.val + b < cap then r.start.val + b else r.start.val + b - cap := by
        split
        · rename_i hlt; exact Nat.mod_eq_of_lt hlt
        · conv_lhs => rw [show r.start.val + b = (r.start.val + b - cap) + cap by omega]
          rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      rw [ha_c, hb_c] at hab; split at hab <;> split at hab <;> omega
    by_cases hwrap : first < data.len
    · have hwrapv : first.val < data.length := by simpa [Slice.len_val] using hwrap
      have hfirst_eq : first.val = cap - at_.val := by omega
      obtain ⟨back1, hmut1, hback1⟩ := lwB.as_mut (back0 (idx_back0 s4))
      obtain ⟨i4, hi4, hi4v⟩ := sub_ok data.len first (by simpa [Slice.len_val] using (by omega : first.val ≤ data.length))
      simp only [Slice.len_val] at hi4v
      obtain ⟨⟨s7, idx_back1⟩, him1, _, hs7_len, hidx1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i4 }
          (lwB.view (back0 (idx_back0 s4))) (by rw [ht0_view, hs5_len]; change i4.val ≤ cap; omega))
      dsimp only at hs7_len
      obtain ⟨s8, hi_s8, hs8_val, hs8_len⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := first, «end» := data.len }
          data (by change first.val ≤ data.len.val; rw [Slice.len_val]; omega) (by rw [Slice.len_val]))
      dsimp only at hs8_len
      obtain ⟨s9, hcopy1, hs9_eq⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 (by simp only [Slice.len_val] at hs8_len; omega))
      have hs10_len : (idx_back1 s9).length = cap := by
        change (idx_back1 s9).val.length = cap
        rw [hidx1 s9, setSlice_length, ht0_view]; exact hs5_len
      have hs10_l : (idx_back1 s9).val.length = cap := hs10_len
      have ht1_view : lwB.view (back1 (idx_back1 s9)) = idx_back1 s9 :=
        hback1 (idx_back1 s9) (by rw [ht0_view, hs5_len]; exact hs10_len)
      have ht1_val : (lwB.view (back1 (idx_back1 s9))).val =
          ((lwB.view r.storage).val.setSlice! at_.val s3.val).setSlice! 0 s8.val := by
        rw [ht1_view, hidx1 s9, hs9_eq, ht0_view, hs5_val]
      refine ⟨{ r with storage := back1 (idx_back1 s9), len := len' }, ?_, rfl, hlen'v,
        by rw [ht1_view]; exact hs10_len,
        ⟨by dsimp only; rw [ht1_view, hs10_len]; exact hwf.1,
         by dsimp only; rw [ht1_view, hs10_len]; omega,
         fun _ => by dsimp only; rw [ht1_view, hs10_len]; exact hst_lt,
         fun h => by dsimp only at h; rw [ht1_view, hs10_len] at h; omega⟩, ?_, ?_⟩
      · simp only [hcap0, ↓reduceIte, hroom, bind_ok, hcount_ok, hi1, hat, hi2, hfirst_ok, hmut0,
          uncurry_apply_pair, hi3, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, him0,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, hi_s3, hcopy0,
          hwrap, hmut1, hi4, core.slice.index.SliceIndexRangeToUsizeSlice, him1, hi_s8, hcopy1, hlen']
      · intro k hk
        unfold ringByteAt
        simp only [show (lwB.view (back1 (idx_back1 s9))).length = cap by rw [ht1_view]; exact hs10_len,
          show (lwB.view r.storage).length = cap from rfl, show cap ≠ 0 by omega, ↓reduceIte]
        set p := (r.start.val + k) % cap
        have hp_lt : p < cap := Nat.mod_lt _ hcap_pos
        have hp_ge_i4 : i4.val ≤ p := by
          by_contra hlt_p
          have := hmod_cancel k (r.len.val + (first.val + p)) (by omega) (by omega) (by
            rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt,
              show at_.val + (first.val + p) = p + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt])
          omega
        have hp_lt_at : p < at_.val := by
          by_contra hge_at
          have := hmod_cancel k (r.len.val + (p - at_.val)) (by omega) (by omega) (by
            rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt,
              show at_.val + (p - at_.val) = p by omega, Nat.mod_eq_of_lt hp_lt])
          omega
        have hstep1 := setSlice_getElem_outside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 p
          (by rw [setSlice_length]; exact hp_lt)
          (Or.inr (by rw [Nat.zero_add]; change s8.length ≤ p; simp only [Slice.len_val] at hs8_len; omega))
        have hstep2 := setSlice_getElem_outside (lwB.view r.storage).val s3.val at_.val p hp_lt (Or.inl hp_lt_at)
        have hget1 := List.getElem?_eq_getElem (l := (lwB.view (back1 (idx_back1 s9))).val) (i := p) (by rw [ht1_view, hs10_l]; exact hp_lt)
        have hget2 := List.getElem?_eq_getElem (l := (lwB.view r.storage).val) (i := p) hp_lt
        rw [List.getD, hget1, List.getD, hget2, Option.getD_some, Option.getD_some]
        congr 1; congr 1
        simp only [ht1_val]; exact hstep1.trans hstep2
      · intro j hj
        unfold ringByteAt
        simp only [show (lwB.view (back1 (idx_back1 s9))).length = cap by rw [ht1_view]; exact hs10_len,
          show cap ≠ 0 by omega, ↓reduceIte]
        have hidx_eq : (r.start.val + (r.len.val + j)) % cap = (at_.val + j) % cap := by
          rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt]
        rw [hidx_eq]
        have hmod_lt : (at_.val + j) % cap < cap := Nat.mod_lt _ hcap_pos
        have hget1 := List.getElem?_eq_getElem (l := (lwB.view (back1 (idx_back1 s9))).val) (i := (at_.val + j) % cap)
          (by rw [ht1_view, hs10_l]; exact hmod_lt)
        rw [List.getD, hget1, Option.getD_some, getElem!_pos data.val j hj]
        congr 1; congr 1
        by_cases hj1 : j < first.val
        · have hm : (at_.val + j) % cap = at_.val + j := Nat.mod_eq_of_lt (by omega)
          have hstep1 := setSlice_getElem_outside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 (at_.val + j)
            (by rw [setSlice_length]; change at_.val + j < cap; omega)
            (Or.inr (by rw [Nat.zero_add]; change s8.length ≤ at_.val + j; simp only [Slice.len_val] at hs8_len; omega))
          have hstep2 := setSlice_getElem_inside (lwB.view r.storage).val s3.val at_.val j
            (by change j < s3.length; omega) (by change at_.val + j < cap; omega)
          have hs3_get : s3.val[j]'(by change j < s3.length; omega) = data.val[j] := by
            simp only [hs3_val]
            simpa only [Nat.zero_add] using
              List.getElem_slice 0 first.val j data.val ⟨by change first.val ≤ data.length; omega, by omega⟩
          simp only [hm, ht1_val]; exact (hstep1.trans hstep2).trans hs3_get
        · have hm : (at_.val + j) % cap = j - first.val := by
            rw [show at_.val + j = (j - first.val) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hstep1 := setSlice_getElem_inside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 (j - first.val)
            (by change j - first.val < s8.length; simp only [Slice.len_val] at hs8_len; omega)
            (by rw [setSlice_length]; change 0 + (j - first.val) < cap; omega)
          have hs8_get : s8.val[j - first.val]'(by change j - first.val < s8.length; simp only [Slice.len_val] at hs8_len; omega) = data.val[j] := by
            simp only [hs8_val]
            have := List.getElem_slice first.val data.len.val (j - first.val) data.val
              ⟨by rw [Slice.len_val], by rw [Slice.len_val]; omega⟩
            simpa [Nat.add_sub_of_le (by omega : first.val ≤ j)] using this
          simp only [hm, ht1_val]; simpa only [Nat.zero_add] using hstep1.trans hs8_get
    · have hnowrap : data.length ≤ cap - at_.val := by
        have : ¬ (first.val < data.len.val) := hwrap; simp only [Slice.len_val] at this; omega
      have hfirst_eq : first.val = data.length := by omega
      refine ⟨{ r with storage := back0 (idx_back0 s4), len := len' }, ?_, rfl, hlen'v,
        by rw [ht0_view]; exact hs5_len,
        ⟨by dsimp only; rw [ht0_view, hs5_len]; exact hwf.1,
         by dsimp only; rw [ht0_view, hs5_len]; omega,
         fun _ => by dsimp only; rw [ht0_view, hs5_len]; exact hst_lt,
         fun h => by dsimp only at h; rw [ht0_view, hs5_len] at h; omega⟩, ?_, ?_⟩
      · simp only [hcap0, ↓reduceIte, hroom, bind_ok, hcount_ok, hi1, hat, hi2, hfirst_ok, hmut0,
          uncurry_apply_pair, hi3, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, him0,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, hi_s3, hcopy0,
          hwrap, hlen']
      · intro k hk
        unfold ringByteAt
        simp only [show (lwB.view (back0 (idx_back0 s4))).length = cap by rw [ht0_view]; exact hs5_len,
          show (lwB.view r.storage).length = cap from rfl, show cap ≠ 0 by omega, ↓reduceIte]
        set p := (r.start.val + k) % cap
        have hp_lt : p < cap := Nat.mod_lt _ hcap_pos
        have hout : p < at_.val ∨ at_.val + s3.val.length ≤ p := by
          by_contra h; push Not at h
          have hs3_l : s3.val.length = first.val := hs3_len
          have := hmod_cancel k (r.len.val + (p - at_.val)) (by omega) (by omega) (by
            rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt,
              show at_.val + (p - at_.val) = p by omega, Nat.mod_eq_of_lt hp_lt])
          omega
        have hget1 := List.getElem?_eq_getElem (l := (lwB.view (back0 (idx_back0 s4))).val) (i := p) (by rw [ht0_view, hs5_l]; exact hp_lt)
        have hget2 := List.getElem?_eq_getElem (l := (lwB.view r.storage).val) (i := p) hp_lt
        rw [List.getD, hget1, List.getD, hget2, Option.getD_some, Option.getD_some]
        congr 1; congr 1
        simp only [ht0_view, hs5_val]; exact setSlice_getElem_outside (lwB.view r.storage).val s3.val at_.val p hp_lt hout
      · intro j hj
        unfold ringByteAt
        simp only [show (lwB.view (back0 (idx_back0 s4))).length = cap by rw [ht0_view]; exact hs5_len,
          show cap ≠ 0 by omega, ↓reduceIte]
        have hidx_eq : (r.start.val + (r.len.val + j)) % cap = at_.val + j := by
          rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hidx_eq]
        have hget1 := List.getElem?_eq_getElem (l := (lwB.view (back0 (idx_back0 s4))).val) (i := at_.val + j)
          (by rw [ht0_view, hs5_l]; omega)
        rw [List.getD, hget1, Option.getD_some, getElem!_pos data.val j hj]
        congr 1; congr 1
        have hstep := setSlice_getElem_inside (lwB.view r.storage).val s3.val at_.val j
          (by change j < s3.length; omega) (by change at_.val + j < cap; omega)
        have hs3_get : s3.val[j]'(by change j < s3.length; omega) = data.val[j] := by
          simp only [hs3_val]
          simpa only [Nat.zero_add] using
            List.getElem_slice 0 first.val j data.val ⟨by change first.val ≤ data.length; omega, by omega⟩
        simp only [ht0_view, hs5_val]; exact hstep.trans hs3_get

end Helpers

/-! ## 2. `note_urgent`, `record_sack_recent`, `text_taken`, `runs_reached`, `join_early_held` -/

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem note_urgent_total_spec (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hbase_lim : base.val < seq.LIMIT.val) (hbuf_lt : c.recv_buffer.len.val < 2 ^ 64 - 1)
    (hcms : ColdMaskSound c) :
    ∃ (cm : U8) (up_new : U64) (reps : conn.Reports) (rcold : conn.RecvCold),
      arrive.Conn.note_urgent iR iM eR eM c seg base =
        ok { c with
          incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up_new },
          reports := reps, incarnation.recv_cold := rcold } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up_new },
          reports := reps, incarnation.recv_cold := rcold } ∧
      reps.close = c.reports.close ∧ reps.icmp = c.reports.icmp ∧
      reps.r1 = c.reports.r1 ∧
      rcold.consumed.val = c.recv.next.val - (c.recv_buffer.len.val + if c.recv.fin then 1 else 0) ∧
      rcold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      rcold.sack_recent = c.recv_cold.sack_recent ∧
      rcold.sack_recent_len = c.recv_cold.sack_recent_len ∧
      rcold.early_last = c.recv_cold.early_last := by
  unfold arrive.Conn.note_urgent
  have hlen_u64 : (UScalar.cast .U64 c.recv_buffer.len).val = c.recv_buffer.len.val := cast_u64_usize _
  have hfin_u64 : (UScalar.cast_fromBool .U64 c.recv.fin).val = if c.recv.fin then 1 else 0 := by
    cases c.recv.fin <;> rfl
  obtain ⟨held, hheld, hheldv⟩ := add_ok (UScalar.cast .U64 c.recv_buffer.len) (UScalar.cast_fromBool .U64 c.recv.fin)
    (by rw [u64_max_eq, hlen_u64, hfin_u64]; split <;> omega)
  obtain ⟨i2, hi2, hi2v⟩ := seq_sub0_spec c.recv.next held
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨up, hup, _⟩ := ok_of_spec
    (lift_seq_spec base (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) (by omega))
  set i5 : U64 := if up > c.recv.urgent then up else c.recv.urgent
  have hi5_ok : (if up > c.recv.urgent then ok up else ok c.recv.urgent) = ok i5 := by
    dsimp only [i5]; split <;> rfl
  have hi5_ge : up.val ≤ i5.val := by
    dsimp only [i5]; split
    · exact Nat.le_refl _
    · rename_i h; have : ¬ (c.recv.urgent.val < up.val) := h; omega
  have hcons_eq : i2.val = c.recv.next.val - (c.recv_buffer.len.val + if c.recv.fin then 1 else 0) := by omega
  by_cases hgt : up > i2
  · have hgtv : i2.val < up.val := hgt
    by_cases hsig : (¬ c.recv_cold.urgent_signaled) || (up > c.recv.urgent)
    · obtain ⟨i6, hi6, _⟩ := sub_ok i5 i2 (by omega)
      let c1 : conn.Conn B E := { c with
        incarnation.recv := { c.recv with urgent := i5 },
        reports := { c.reports with urgent := true, urgent_remaining := i6, pending := true },
        incarnation.recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := true } }
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
      refine ⟨cm, i5, c1.reports, c1.recv_cold, ?_, hdef, hsound, rfl, rfl, rfl,
        hcons_eq, rfl, rfl, rfl, rfl⟩
      simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, ↓reduceIte, hsig, hi6, hcm, c1]
    · have hcms' : ColdMaskSound { c with
          incarnation.recv := { c.recv with urgent := i5 },
          incarnation.recv_cold := { c.recv_cold with consumed := i2 } } := by
        constructor
        · intro htx; exact hcms.1 (by unfold coldTx at htx ⊢; exact htx)
        · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
      refine ⟨c.cold_mask, i5, c.reports, { c.recv_cold with consumed := i2 }, ?_, rfl, hcms',
        rfl, rfl, rfl, hcons_eq, rfl, rfl, rfl, rfl⟩
      simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, ↓reduceIte, hsig, Bool.false_eq_true]
  · have hcms' : ColdMaskSound { c with
        incarnation.recv := { c.recv with urgent := i5 },
        incarnation.recv_cold := { c.recv_cold with consumed := i2 } } := by
      constructor
      · intro htx; exact hcms.1 (by unfold coldTx at htx ⊢; exact htx)
      · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
    refine ⟨c.cold_mask, i5, c.reports, { c.recv_cold with consumed := i2 }, ?_, rfl, hcms',
      rfl, rfl, rfl, hcons_eq, rfl, rfl, rfl, rfl⟩
    simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, Bool.false_eq_true, ↓reduceIte]

private theorem record_sack_recent_loop_total (a : Array U64 4#usize) (start end_ : U64) (len : Usize) :
    ∀ fuel (next : Array U64 4#usize) (out i : Usize),
      4 - i.val ≤ fuel → out.val ≤ 4 →
      ∃ (next' : Array U64 4#usize) (out' : Usize),
        arrive.Conn.record_sack_recent_loop a start end_ next out i len = ok (next', out') ∧
        out'.val ≤ 4 := by
  intro fuel
  induction fuel with
  | zero =>
    intro next out i hfuel hout
    rw [arrive.Conn.record_sack_recent_loop]
    have hnot : ¬ (((i < len) && (i < 4#usize)) && (out < 4#usize)) := by
      intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have : i.val < 4 := h.1.2; omega
    exact ⟨next, out, by simp only [hnot, Bool.false_eq_true, ↓reduceIte], hout⟩
  | succ k ih =>
    intro next out i hfuel hout
    rw [arrive.Conn.record_sack_recent_loop]
    by_cases hcond : ((i < len) && (i < 4#usize)) && (out < 4#usize)
    · have hc := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hi4 : i.val < 4 := hc.1.2
      have ho4 : out.val < 4 := hc.2
      have h1u := one_usize_val
      have husize : 4 ≤ UScalar.max UScalarTy.Usize := by
        rw [UScalar.max_def]; rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      obtain ⟨old, hidx, _⟩ := ok_of_spec (Array.index_usize_spec a i (by simp; omega))
      obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by omega)
      simp only [hcond, ↓reduceIte, hidx, bind_ok]
      by_cases hin : (start <= old) && (old < end_)
      · obtain ⟨n', o', hrec, ho'⟩ := ih next out i1 (by omega) hout
        exact ⟨n', o', by simp only [hin, ↓reduceIte, bind_ok, uncurry_apply_pair, hi1, hrec], ho'⟩
      · obtain ⟨a1, ha1, _⟩ := ok_of_spec (Array.update_spec next out old (by simp; omega))
        obtain ⟨out2, hout2, hout2v⟩ := add_ok out 1#usize (by omega)
        obtain ⟨n', o', hrec, ho'⟩ := ih a1 out2 i1 (by omega) (by omega)
        exact ⟨n', o', by simp only [hin, Bool.false_eq_true, ↓reduceIte, ha1, bind_ok, hout2, uncurry_apply_pair, hi1, hrec], ho'⟩
    · exact ⟨next, out, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], hout⟩

theorem record_sack_recent_total_spec (c : conn.Conn B E) (start end_ : U64) :
    ∃ (sr : Array U64 4#usize) (srl : Usize),
      arrive.Conn.record_sack_recent iR iM eR eM c start end_ =
        ok { c with incarnation.recv_cold := { c.recv_cold with sack_recent := sr, sack_recent_len := srl } } ∧
      srl.val ≤ 4 := by
  unfold arrive.Conn.record_sack_recent
  obtain ⟨a, ha, _⟩ := ok_of_spec (Array.update_spec (Array.repeat 4#usize 0#u64) 0#usize start (by simp))
  obtain ⟨sr, srl, hloop, hsrl⟩ :=
    record_sack_recent_loop_total c.recv_cold.sack_recent start end_ c.recv_cold.sack_recent_len
      4 a 1#usize 0#usize (by decide) (by decide)
  exact ⟨sr, srl, by simp only [ha, bind_ok, hloop, uncurry_apply_pair], hsrl⟩

theorem text_taken_total_spec (c : conn.Conn B E) :
    ∃ (ao : Bool) (tm : conn.Timers),
      arrive.Conn.text_taken iR iM eR eM c =
        ok { c with
          incarnation.ack_owed := ao, incarnation.timers := tm,
          incarnation.recv := { c.recv with unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 } } ∧
      tm.retransmit = c.timers.retransmit ∧ tm.time_wait = c.timers.time_wait ∧
      tm.persist = c.timers.persist ∧ tm.idle = c.timers.idle ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
       tm = c.timers) ∧
      (c.ack_owed = true → ao = true) := by
  unfold arrive.Conn.text_taken
  simp only [lift, bind_ok]
  set u1 := core.num.U8.saturating_add c.recv.unacknowledged 1#u8
  by_cases hnow : (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8)
  · refine ⟨true, c.timers, ?_, rfl, rfl, rfl, rfl, Or.inr rfl, fun _ => rfl⟩
    change (if (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8) then _ else _) = _
    simp only [hnow, ↓reduceIte]
  · change ∃ ao tm, (if (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8) then _ else _) = _ ∧ _
    simp only [hnow, Bool.false_eq_true, ↓reduceIte]
    unfold arrive.Conn.text_taken_delayed
    have hfar_pos : 1 ≤ seq.FAR.val := by unfold seq.FAR; decide
    obtain ⟨fm1, hfm1, _⟩ := sub_ok seq.FAR 1#u64 hfar_pos
    rw [hfm1, bind_ok]
    by_cases hge : c.now >= fm1
    · exact ⟨true, c.timers, by simp only [hge, ↓reduceIte], rfl, rfl, rfl, rfl, Or.inr rfl, fun _ => rfl⟩
    · by_cases hfar : c.timers.ack = seq.FAR
      · set at_ := if core.num.U64.saturating_add c.now c.ack_delay_ms = seq.FAR then fm1 else core.num.U64.saturating_add c.now c.ack_delay_ms
        have harm : seq.arm c.now c.ack_delay_ms = ok at_ := by
          unfold seq.arm; simp only [lift, bind_ok]; dsimp only [at_]; split
          · exact hfm1
          · rfl
        obtain ⟨w, hw, hwv⟩ := TcpLayerTopCloseArriveAckSpec.timers_settle_spec { c.timers with ack := at_ }
        refine ⟨c.ack_owed, { c.timers with ack := at_, wake := w },
          ?_, rfl, rfl, rfl, rfl, Or.inl hwv, id⟩
        simp only [hge, ↓reduceIte, hfar, harm, bind_ok, conn.Conn.set_ack, hw]
      · exact ⟨c.ack_owed, c.timers, by simp only [hge, hfar, ↓reduceIte], rfl, rfl, rfl, rfl, Or.inr rfl, id⟩

private theorem reached_loop_total (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi) (_hlo_hi : lo ≤ hi) :
    ∀ fuel (cur : U64) (gone : Usize),
      len.val - gone.val ≤ fuel → gone.val ≤ len.val →
      lo ≤ cur.val → cur.val ≤ hi →
      ∃ (end_ : U64) (gone' : Usize),
        assemble.reached_loop rows len cur gone = ok (end_, gone') ∧
        cur.val ≤ end_.val ∧ end_.val ≤ hi ∧ gone'.val ≤ len.val ∧
        (∀ j (_hj : gone'.val ≤ j) (hjlt : j < len.val),
          end_.val < (rows.val[j]'(Nat.lt_of_lt_of_le hjlt hok.le_len)).start.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur gone hfuel hgle hclo hchi
    have hnot : ¬ (gone < len) := by change ¬ (gone.val < len.val); omega
    rw [assemble.reached_loop]
    exact ⟨cur, gone, by simp [hnot], Nat.le_refl _, hchi, hgle, fun j hj hjlt => by omega⟩
  | succ k ih =>
    intro cur gone hfuel hgle hclo hchi
    rw [assemble.reached_loop]
    by_cases hlt : gone < len
    · have hltv : gone.val < len.val := hlt
      have hlen_le : len.val ≤ rows.length := hok.le_len
      obtain ⟨run, hrun, hrun_eq⟩ := slice_index_total rows gone (by omega)
      have hb := hok.bounds gone.val hltv
      have hrun_hi : run.«end».val ≤ hi := by simpa [hrun_eq] using hb.2.2
      simp only [hlt, ↓reduceIte, hrun, bind_ok]
      by_cases hgt : run.start > cur
      · have hgtv : cur.val < run.start.val := hgt
        refine ⟨cur, gone, by simp [hgt], Nat.le_refl _, hchi, hgle, ?_⟩
        intro j hj hjlt
        by_cases heq : j = gone.val
        · subst heq; simpa [hrun_eq] using hgtv
        · have hmono : ∀ a b (ha : a < len.val) (hb' : b < len.val), a < b →
              (rows.val[a]'(Nat.lt_of_lt_of_le ha hok.le_len)).start.val <
              (rows.val[b]'(Nat.lt_of_lt_of_le hb' hok.le_len)).start.val := by
            intro a b ha hb' hab
            induction b with
            | zero => omega
            | succ m ihm =>
              by_cases ham : a = m
              · subst ham
                have h1 := (hok.bounds a ha).2.1
                have h2 := hok.apart a hb'
                omega
              · have h1 := ihm (by omega) (by omega)
                have h2 := (hok.bounds m (by omega)).2.1
                have h3 := hok.apart m hb'
                omega
          have hlt_s := hmono gone.val j hltv hjlt (by omega)
          have hr_s : run.start.val = (rows.val[gone.val]'(by change gone.val < rows.length; omega)).start.val := by simp [hrun_eq]
          omega
      · set cur1 : U64 := if run.«end» > cur then run.«end» else cur
        have hcur1_ok : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
          dsimp only [cur1]; split <;> rfl
        have hcur1_ge : cur.val ≤ cur1.val := by
          dsimp only [cur1]; split
          · rename_i h; have : cur.val < run.«end».val := h; omega
          · exact Nat.le_refl _
        have hcur1_hi : cur1.val ≤ hi := by dsimp only [cur1]; split <;> omega
        have hmax := usize_max_ge_slice_len rows
        have h1u := one_usize_val
        obtain ⟨g1, hg1, hg1v⟩ := add_ok gone 1#usize (by omega)
        obtain ⟨end_, gone', hrec, h1, h2, h3, h4⟩ :=
          ih cur1 g1 (by omega) (by omega) (by omega) hcur1_hi
        exact ⟨end_, gone', by simp only [hgt, ↓reduceIte, hcur1_ok, bind_ok, hg1, hrec],
          by omega, h2, h3, h4⟩
    · exact ⟨cur, gone, by simp [hlt], Nat.le_refl _, hchi, hgle, fun j hj hjlt => by
        have : ¬ (gone.val < len.val) := hlt; omega⟩

private theorem remove_loop_shift (len count : Usize) (hcount : 0 < count.val) :
    ∀ fuel (rows : Slice assemble.Run) (k : Usize),
      len.val - (k.val + count.val) ≤ fuel → len.val ≤ rows.length →
      k.val + count.val ≤ len.val →
      ∃ rows', assemble.remove_loop rows len count k = ok rows' ∧
        rows'.length = rows.length ∧
        (∀ j, j < k.val → rows'.val[j]? = rows.val[j]?) ∧
        (∀ j, k.val ≤ j → j < len.val - count.val → rows'.val[j]? = rows.val[j + count.val]?) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rows k hfuel hlen hk
    have hnot : ¬ (k.val + count.val < len.val) := by omega
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨kc, hkc, hkcv⟩ := add_ok k count (by omega)
    have hltf : ¬ (kc < len) := by change ¬ (kc.val < len.val); omega
    exact ⟨rows, by simp only [hkc, bind_ok, hltf, ↓reduceIte], rfl, fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
  | succ m ih =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    have h1u := one_usize_val
    obtain ⟨kc, hkc, hkcv⟩ := add_ok k count (by omega)
    by_cases hlt : kc < len
    · have hltv : kc.val < len.val := hlt
      obtain ⟨v, hv, hveq⟩ := slice_index_total rows kc (by omega)
      obtain ⟨rows1, hrows1, hr1_eq⟩ := ok_of_spec (Slice.update_spec rows k v (by omega))
      have hr1v : rows1.val = rows.val.set k.val v := by rw [hr1_eq]; simp [Slice.set, Slice.setAtNat]
      have hr1len : rows1.length = rows.length := by change rows1.val.length = rows.val.length; rw [hr1v, List.length_set]
      obtain ⟨k1, hk1, hk1v⟩ := add_ok k 1#usize (by omega)
      obtain ⟨rows', hrec, hr'len, hpre, hsh⟩ := ih rows1 k1 (by omega) (by omega) (by omega)
      refine ⟨rows', by simp only [hkc, bind_ok, hlt, ↓reduceIte, hv, hrows1, hk1, hrec],
        hr'len.trans hr1len, ?_, ?_⟩
      · intro j hj
        rw [hpre j (by omega), hr1v, List.getElem?_set_ne (by omega)]
      · intro j hj1 hj2
        by_cases hjk : j = k.val
        · subst hjk
          rw [hpre k.val (by omega), hr1v, List.getElem?_set_self (by change k.val < rows.length; omega), hveq,
              List.getElem?_eq_getElem (by change k.val + count.val < rows.length; omega)]
          have hget_eq : ∀ a b (ha : a < rows.val.length) (hb : b < rows.val.length), a = b →
              rows.val[a]'ha = rows.val[b]'hb := by intro a b _ _ hab; subst hab; rfl
          exact congrArg some (hget_eq _ _ _ _ hkcv)
        · rw [hsh j (by omega) hj2, hr1v, List.getElem?_set_ne (by omega)]
    · have hge : len.val ≤ kc.val := by have : ¬ (kc.val < len.val) := hlt; omega
      exact ⟨rows, by simp only [hkc, bind_ok, hlt, ↓reduceIte], rfl, fun _ _ => rfl, fun j hj1 hj2 => by omega⟩

theorem runs_reached_total_spec (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (next : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hlo_le : lo ≤ next.val) (hle : next.val ≤ hi) :
    ∃ (end_ : U64) (r' : assemble.Runs E),
      assemble.Runs.reached eR eM r next = ok (end_, r') ∧
      next.val ≤ end_.val ∧ end_.val ≤ hi ∧
      r'.len.val ≤ r.len.val ∧
      TcpLayerSackInv.RunsInv lwE r' end_.val hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length := by
  unfold assemble.Runs.reached assemble.reached
  obtain ⟨back, hmut, hback⟩ := lwE.as_mut r.rows
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  have hok_len : r.len.val ≤ (lwE.view r.rows).length := hok.le_len
  obtain ⟨end_, gone, hloop, hend_ge, hend_hi, hgone_le, hrem_gt⟩ :=
    reached_loop_total (lwE.view r.rows) r.len lo hi hok (by omega)
      r.len.val next 0#usize (by omega) (Nat.zero_le _) hlo_le hle
  have hrem : ∃ left s1, assemble.remove (lwE.view r.rows) r.len 0#usize gone = ok (left, s1) ∧
      left.val = r.len.val - gone.val ∧ s1.length = (lwE.view r.rows).length ∧
      ∀ j, j < left.val → s1.val[j]? = (lwE.view r.rows).val[j + gone.val]? := by
    unfold assemble.remove
    by_cases hg0 : gone = 0#usize
    · subst hg0
      exact ⟨r.len, lwE.view r.rows, by simp, by simp, rfl, fun j _ => by simp⟩
    · have hgpos : 0 < gone.val := by
        have : gone.val ≠ 0 := fun h => hg0 (UScalar.eq_of_val_eq h); omega
      have h0u := zero_usize_val
      obtain ⟨s1, hs1, hs1len, _, hsh⟩ := remove_loop_shift r.len gone hgpos r.len.val
        (lwE.view r.rows) 0#usize (by omega) hok_len (by omega)
      obtain ⟨left, hleft, hleftv⟩ := sub_ok r.len gone hgone_le
      exact ⟨left, s1, by simp only [hg0, ↓reduceIte, hs1, bind_ok, hleft], hleftv, hs1len,
        fun j hj => hsh j (Nat.zero_le _) (by omega)⟩
  obtain ⟨left, s1, hrem_ok, hleftv, hs1len, hsh⟩ := hrem
  have hs1_view : lwE.view (back s1) = s1 := hback s1 hs1len
  have hsok' : TcpLayerSackInv.SliceRunsOk s1.val left.val end_.val hi := by
    have hs1_l : s1.val.length = (lwE.view r.rows).length := hs1len
    have hr_l : (lwE.view r.rows).val.length = (lwE.view r.rows).length := rfl
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      have hsrc := hsh j hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hsrc
      have heq := Option.some.inj hsrc
      have hb := hok.bounds (j + gone.val) (by omega)
      have hgt := hrem_gt (j + gone.val) (by omega) (by omega)
      rw [heq]; exact ⟨by omega, hb.2.1, hb.2.2⟩
    · intro j hj
      have h1 := hsh j (by omega)
      have h2 := hsh (j + 1) hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h2
      have he1 := Option.some.inj h1
      have he2 := Option.some.inj h2
      have hap := hok.apart (j + gone.val) (by omega)
      have hidx : j + 1 + gone.val = j + gone.val + 1 := by omega
      rw [he1, he2]; simpa [hidx] using hap
  have hinv' : TcpLayerSackInv.RunsInv lwE { r with rows := back s1, len := left } end_.val hi := by
    apply TcpLayerSackInv.sliceRunsOk_to_runsInv
    simpa [hs1_view] using hsok'
  refine ⟨end_, { r with rows := back s1, len := left }, ?_, hend_ge, hend_hi, by dsimp only; omega, hinv', by dsimp only; rw [hs1_view]; exact hs1len⟩
  simp only [hmut, bind_ok, uncurry_apply_pair, hloop, hrem_ok]

/-- Read the row after joining the held text, before any stored FIN is taken. -/
theorem join_early_held_before_fin_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo : Nat) (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hlo_le : lo ≤ c.recv.next.val) (hnext_le : c.recv.next.val ≤ c.recv.edge.val) :
    ∃ (cm : U8) (nxt' : U64) (buf' : ring.Ring B) (early' : assemble.Runs E),
      let beforeFin := { c with
        incarnation.ack_owed := true, incarnation.cold_mask := cm,
        incarnation.recv.next := nxt', recv_buffer := buf', early := early' }
      arrive.Conn.join_early_held iR iM eR eM c =
        (if nxt' = c.recv_cold.early_fin ∧ nxt' < c.recv.edge
          then arrive.Conn.arrive_fin iR iM eR eM beforeFin else ok beforeFin) ∧
      c.recv.next.val ≤ nxt'.val ∧
      nxt'.val ≤ min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ∧
      buf'.storage = c.recv_buffer.storage ∧ buf'.start = c.recv_buffer.start ∧
      buf'.len.val = c.recv_buffer.len.val + (nxt'.val - c.recv.next.val) ∧
      RingWf lwB buf' ∧
      TcpLayerSackInv.RunsInv lwE early' nxt'.val
        (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
      (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        incarnation.ack_owed := true, incarnation.cold_mask := cm,
        incarnation.recv.next := nxt', recv_buffer := buf', early := early' } ∧
      assemble.Runs.reached eR eM c.early c.recv.next = ok (nxt', early') := by
  unfold arrive.Conn.join_early_held
  set hi := min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
  obtain ⟨end_, early', hreach, hend_ge, hend_hi, hlen_le, hearly', hcap'⟩ :=
    runs_reached_total_spec eR eM lwE c.early c.recv.next lo hi hearly hlo_le (by dsimp only [hi]; omega)
  simp only [hreach, bind_ok, uncurry_apply_pair]
  by_cases hgt : end_ > c.recv.next
  · obtain ⟨delta, hdelta, hdeltav⟩ := sub_ok end_ c.recv.next hend_ge
    have hdelta_le_cap : delta.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
      dsimp only [hi] at hend_hi; omega
    have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
      slice_len_lt_usize_bits _
    have hcast_d : (UScalar.cast .Usize delta).val = delta.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨buf', hext, hst, hstart, hlen', hwfB'⟩ :=
      ring_extend_total_spec iR iM lwB c.recv_buffer (UScalar.cast .Usize delta) hwfB (by omega)
    let c1 : conn.Conn B E := { c with
      incarnation.ack_owed := true,
      incarnation.recv.next := end_, recv_buffer := buf', early := early' }
    obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
    have hhi_eq : min c.recv.edge.val (end_.val + ((lwB.view buf'.storage).length - buf'.len.val)) = hi := by
      rw [hst, hlen']; dsimp only [hi]; omega
    refine ⟨cm, end_, buf', early', ?_, hend_ge, hend_hi, hst, hstart, by omega, hwfB',
      by rw [hhi_eq]; exact hearly', hcap', hdef, hsound, rfl⟩
    simp only [hgt, ↓reduceIte, hdelta, bind_ok, lift, hext, hcm, c1]
    rw [TcpLayerArrive.join_kept_cond c { c1 with incarnation.cold_mask := cm } end_ _ _ rfl rfl rfl]
  · have heq : end_.val = c.recv.next.val := by have : ¬ (c.recv.next.val < end_.val) := hgt; omega
    have hcms' : ColdMaskSound { c with incarnation.ack_owed := true, early := early' } := by
      constructor
      · intro htx
        apply hcms.1
        unfold coldTx at htx ⊢
        by_cases hpos : 0 < early'.len.val
        · have hpos0 : 0 < c.early.len.val := by omega
          simp [hpos0]
        · simp only [decide_eq_false hpos, Bool.or_false] at htx
          cases decide (0 < c.early.len.val) <;> simp_all
      · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
    have heq' : c.recv.next = end_ := UScalar.eq_of_val_eq heq.symm
    refine ⟨c.cold_mask, c.recv.next, c.recv_buffer, early', ?_, Nat.le_refl _, by dsimp only [hi]; omega,
      rfl, rfl, by omega, hwfB, by simpa [heq] using hearly', hcap', rfl, hcms', by rw [heq']⟩
    simp only [hgt, ↓reduceIte, bind_ok]
    rw [TcpLayerArrive.join_kept_cond c _ end_ _ _ rfl rfl heq']

theorem join_early_held_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo : Nat) (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hlo_le : lo ≤ c.recv.next.val) (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ (cm : U8) (nxt' : U64) (buf' : ring.Ring B) (early' : assemble.Runs E),
      arrive.Conn.join_early_held iR iM eR eM c =
        ok { c with
          incarnation.ack_owed := true, incarnation.cold_mask := cm,
          incarnation.recv.next := nxt', recv_buffer := buf', early := early' } ∧
      c.recv.next.val ≤ nxt'.val ∧
      nxt'.val ≤ min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ∧
      buf'.storage = c.recv_buffer.storage ∧ buf'.start = c.recv_buffer.start ∧
      buf'.len.val = c.recv_buffer.len.val + (nxt'.val - c.recv.next.val) ∧
      RingWf lwB buf' ∧
      TcpLayerSackInv.RunsInv lwE early' nxt'.val
        (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
      (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        incarnation.ack_owed := true, incarnation.cold_mask := cm,
        incarnation.recv.next := nxt', recv_buffer := buf', early := early' } := by
  obtain ⟨mask, next, buffer, early, run, lower, upper, storage, start, len, ring, runs,
    capacity, deferred, sound, _⟩ :=
    join_early_held_before_fin_spec iR iM eR eM lwB lwE c lo hcms hwfB hearly hlo_le hnext_le
  let beforeFin := { c with
    incarnation.ack_owed := true, incarnation.cold_mask := mask,
    incarnation.recv.next := next, recv_buffer := buffer, early := early }
  change arrive.Conn.join_early_held iR iM eR eM c =
    (if beforeFin.recv.next = c.recv_cold.early_fin ∧ beforeFin.recv.next < c.recv.edge
      then arrive.Conn.arrive_fin iR iM eR eM beforeFin else ok beforeFin) at run
  rw [TcpLayerArrive.join_nokept_ite c beforeFin _ _ lower hnk] at run
  exact ⟨mask, next, buffer, early, run, lower, upper, storage, start, len, ring, runs,
    capacity, deferred, sound⟩

/-- Host row fields that survive a text stage that leaves the peer FIN pending. -/
structure TextHostFrame {B E : Type} (before after : conn.Conn B E) : Prop where
  generation : after.generation = before.generation
  ends : after.ends = before.ends
  clock : after.now = before.now
  advice : after.retrans.negative_advice_owed = before.retrans.negative_advice_owed
  deferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (before.cold_mask.val &&& conn.COLD_DEFERRED.val)

theorem TextHostFrame.trans {B E : Type} {a b c : conn.Conn B E}
    (first : TextHostFrame a b) (second : TextHostFrame b c) : TextHostFrame a c :=
  ⟨second.generation.trans first.generation, second.ends.trans first.ends,
    second.clock.trans first.clock, second.advice.trans first.advice,
    second.deferred.trans first.deferred⟩

/-- The record updates and timers of text that leaves the peer FIN pending. -/
structure TextTimerFrame {B E : Type} (before after : conn.Conn B E) : Prop where
  shape : after = { before with
    changed := after.changed
    incarnation.ack_owed := after.ack_owed
    incarnation.cold_mask := after.cold_mask
    incarnation.timers := after.timers
    incarnation.recv.next := after.recv.next
    incarnation.recv.unacknowledged := after.recv.unacknowledged
    recv_buffer := after.recv_buffer
    early := after.early }
  retransmit : after.timers.retransmit = before.timers.retransmit
  persist : after.timers.persist = before.timers.persist
  time_wait : after.timers.time_wait = before.timers.time_wait
  idle : after.timers.idle = before.timers.idle
  wake : (after.timers.wake.val = min after.timers.retransmit.val
      (min after.timers.ack.val (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val)))) ∨
    after.timers = before.timers

theorem TextTimerFrame.trans {B E : Type} {a b c : conn.Conn B E}
    (first : TextTimerFrame a b) (second : TextTimerFrame b c) : TextTimerFrame a c := by
  refine ⟨second.shape.trans (by rw [first.shape]), second.retransmit.trans first.retransmit,
    second.persist.trans first.persist, second.time_wait.trans first.time_wait,
    second.idle.trans first.idle, ?_⟩
  rcases second.wake with settled | same
  · exact Or.inl settled
  · rw [same]
    exact first.wake

/-- The actual join either returns the assembled text or takes the stored FIN
at exactly the next sequence position inside the receive window. -/
theorem join_early_held_readback (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo : Nat) (sound : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (lower : lo ≤ c.recv.next.val) (window : c.recv.next.val ≤ c.recv.edge.val)
    (edge : c.recv.edge.val ≤ seq.LIMIT.val) :
    ∃ beforeFin final, arrive.Conn.join_early_held iR iM eR eM c = ok final ∧
      beforeFin.recv.edge = c.recv.edge ∧ beforeFin.recv.fin = c.recv.fin ∧
      beforeFin.recv.irs = c.recv.irs ∧
      beforeFin.recv.urgent = c.recv.urgent ∧ beforeFin.recv_cold = c.recv_cold ∧ beforeFin.state = c.state ∧
      beforeFin.send = c.send ∧ beforeFin.now = c.now ∧ beforeFin.reports = c.reports ∧ beforeFin.ack_owed = true ∧
      beforeFin.recv.unacknowledged = c.recv.unacknowledged ∧
      TextHostFrame c beforeFin ∧ TextTimerFrame c beforeFin ∧
      c.recv.next.val ≤ beforeFin.recv.next.val ∧ beforeFin.recv.next.val ≤ c.recv.edge.val ∧
      beforeFin.recv_buffer.len.val =
        c.recv_buffer.len.val + (beforeFin.recv.next.val - c.recv.next.val) ∧
      beforeFin.recv_buffer.storage = c.recv_buffer.storage ∧
      beforeFin.recv_buffer.start = c.recv_buffer.start ∧
      RingWf lwB beforeFin.recv_buffer ∧
      assemble.Runs.reached eR eM c.early c.recv.next = ok (beforeFin.recv.next, beforeFin.early) ∧
      (((beforeFin.recv.next = c.recv_cold.early_fin ∧ beforeFin.recv.next < c.recv.edge) ∧
          arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok final ∧
          final.recv.next.val = beforeFin.recv.next.val + (if c.recv.fin then 0 else 1)) ∨
        (¬ (beforeFin.recv.next = c.recv_cold.early_fin ∧ beforeFin.recv.next < c.recv.edge) ∧
          final = beforeFin)) := by
  obtain ⟨mask, next, buffer, early, runsJoin, ge, le, storage, start, len, wf, _, _, deferred, _, scan⟩ :=
    join_early_held_before_fin_spec iR iM eR eM lwB lwE c lo sound ring runs lower window
  let beforeFin := { c with
    incarnation.ack_owed := true, incarnation.cold_mask := mask,
    incarnation.recv.next := next, recv_buffer := buffer, early := early }
  have hostFrame : TextHostFrame c beforeFin := ⟨rfl, rfl, rfl, rfl, deferred⟩
  have timerFrame : TextTimerFrame c beforeFin := ⟨rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
  have nextLe : next.val ≤ c.recv.edge.val := (Nat.le_min.mp le).1
  change arrive.Conn.join_early_held iR iM eR eM c =
    (if next = c.recv_cold.early_fin ∧ next < c.recv.edge
      then arrive.Conn.arrive_fin iR iM eR eM beforeFin else ok beforeFin) at runsJoin
  by_cases reached : next = c.recv_cold.early_fin ∧ next < c.recv.edge
  · have nextEdge : next.val < c.recv.edge.val := reached.2
    have nextLimit : beforeFin.recv.next.val < seq.LIMIT.val := by
      change next.val < seq.LIMIT.val
      omega
    obtain ⟨final, finRun, _, _⟩ := arrive_fin_spec iR iM eR eM beforeFin nextLimit
    have finNext := (TcpLayerArrive.arrive_fin_next iR iM eR eM beforeFin final finRun).1
    refine ⟨beforeFin, final, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hostFrame, timerFrame,
      ge, nextLe, len, storage, start, wf, scan,
      Or.inl ⟨reached, finRun, finNext⟩⟩
    rw [runsJoin, ite_eq_left_of_eq_true _ _ (eq_true reached), finRun]
  · refine ⟨beforeFin, beforeFin, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hostFrame, timerFrame,
      ge, nextLe, len, storage, start, wf, scan,
      Or.inr ⟨reached, rfl⟩⟩
    rw [runsJoin, ite_eq_right_of_eq_false _ _ (eq_false reached)]


/-! ## 3. `write_uncovered`, `hold_early`, `take_text`, and `arrive_text` -/

private theorem write_uncovered_loop_total (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (t : E) (start_pos : U64) (data : Slice U8) (base end_pos : U64) (len : Usize)
    (hlen : len.val ≤ (lwE.view t).length)
    (hbase_st : base.val ≤ start_pos.val) (hend_eq : end_pos.val = start_pos.val + data.length) :
    ∀ fuel (r : ring.Ring B) (cur : U64) (i : Usize),
      len.val - i.val ≤ fuel → i.val ≤ len.val →
      RingWf lwB r →
      start_pos.val ≤ cur.val → cur.val ≤ end_pos.val →
      end_pos.val - base.val ≤ (lwB.view r.storage).length - r.len.val →
      ∃ (r' : ring.Ring B) (cur' : U64),
        arrive.Conn.write_uncovered_loop iR iM eR r t start_pos data base end_pos cur i len =
          ok (r', cur') ∧
        r'.start = r.start ∧ r'.len = r.len ∧
        (lwB.view r'.storage).length = (lwB.view r.storage).length ∧
        RingWf lwB r' ∧ start_pos.val ≤ cur'.val ∧
        (∀ k, k < r.len.val → ringByteAt lwB r' k = ringByteAt lwB r k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r cur i hfuel hile hwf hsc hce hfit
    rw [arrive.Conn.write_uncovered_loop]
    have hnot : ¬ ((i < len) && (cur < end_pos)) := by
      intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have : i.val < len.val := h.1; omega
    exact ⟨r, cur, by simp only [hnot, Bool.false_eq_true, ↓reduceIte], rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩
  | succ m ih =>
    intro r cur i hfuel hile hwf hsc hce hfit
    rw [arrive.Conn.write_uncovered_loop]
    by_cases hcond : (i < len) && (cur < end_pos)
    · have hc := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hilt : i.val < len.val := hc.1
      have hclt : cur.val < end_pos.val := hc.2
      obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view t) i (by omega)
      have hmaxE := usize_max_ge_slice_len (lwE.view t)
      have h1u := one_usize_val
      obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by omega)
      simp only [hcond, ↓reduceIte, lwE.as_ref, bind_ok, hrun]
      by_cases h1 : run.«end» <= cur
      · obtain ⟨r', cur', hrec, hst, hln, hcp, hwf', hsc', hby⟩ :=
          ih r cur i1 (by omega) (by omega) hwf hsc hce hfit
        exact ⟨r', cur', by simp only [h1, ↓reduceIte, hi1, bind_ok, hrec], hst, hln, hcp, hwf', hsc', hby⟩
      · by_cases h2 : run.start >= end_pos
        · exact ⟨r, cur, by simp only [h1, h2, ↓reduceIte], rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩
        · have hrun_lt_end : run.start.val < end_pos.val := by
            have : ¬ (end_pos.val ≤ run.start.val) := h2; omega
          have hr1 : ∃ r1 : ring.Ring B,
              (if cur < run.start then do
                let i1 ← cur - base
                let off ← lift (UScalar.cast .Usize i1)
                let i2 ← cur - start_pos
                let d_from ← lift (UScalar.cast .Usize i2)
                let i3 ← run.start - start_pos
                let d_to ← lift (UScalar.cast .Usize i3)
                let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
                  { start := d_from, «end» := d_to }
                ring.Ring.write_at iR iM r off s1
               else ok r) = ok r1 ∧
              r1.start = r.start ∧ r1.len = r.len ∧
              (lwB.view r1.storage).length = (lwB.view r.storage).length ∧
              RingWf lwB r1 ∧
              (∀ k, k < r.len.val → ringByteAt lwB r1 k = ringByteAt lwB r k) := by
            by_cases h3 : cur < run.start
            · have h3v : cur.val < run.start.val := h3
              obtain ⟨j1, hj1, hj1v⟩ := sub_ok cur base (by omega)
              obtain ⟨j2, hj2, hj2v⟩ := sub_ok cur start_pos hsc
              obtain ⟨j3, hj3, hj3v⟩ := sub_ok run.start start_pos (by omega)
              have hcap_lt : (lwB.view r.storage).length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
              have hdata_lt : data.length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
              have hoff_v : (UScalar.cast .Usize j1).val = j1.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              have hdf_v : (UScalar.cast .Usize j2).val = j2.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              have hdt_v : (UScalar.cast .Usize j3).val = j3.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨s1, hs1, _, hs1_len⟩ := ok_of_spec
                (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                  { start := UScalar.cast .Usize j2, «end» := UScalar.cast .Usize j3 }
                  data (by change (UScalar.cast .Usize j2).val ≤ (UScalar.cast .Usize j3).val; omega)
                  (by change (UScalar.cast .Usize j3).val ≤ data.length; omega))
              dsimp only at hs1_len
              obtain ⟨r1, hwa, hst1, hln1, hcp1, hwf1, hout1, _⟩ :=
                ring_write_at_total_spec iR iM lwB r (UScalar.cast .Usize j1) s1 hwf (by omega)
              refine ⟨r1, ?_, hst1, hln1, hcp1, hwf1,
                fun k hk => hout1 k (by have := hwf.2.1; omega) (Or.inl (by omega))⟩
              simp only [h3, ↓reduceIte, hj1, bind_ok, lift, hj2, hj3,
                core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hs1, hwa]
            · exact ⟨r, by simp only [h3, ↓reduceIte], rfl, rfl, rfl, hwf, fun _ _ => rfl⟩
          obtain ⟨r1, hr1_ok, hst1, hln1, hcp1, hwf1, hby1⟩ := hr1
          set cur1 : U64 := if run.«end» > cur then run.«end» else cur
          have hcur1_ok : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
            dsimp only [cur1]; split <;> rfl
          have hcur1_ge : start_pos.val ≤ cur1.val := by
            dsimp only [cur1]; split
            · rename_i h; have : cur.val < run.«end».val := h; omega
            · exact hsc
          by_cases hcur1_le : cur1.val ≤ end_pos.val
          · obtain ⟨r', cur', hrec, hst', hln', hcp', hwf', hsc', hby'⟩ :=
              ih r1 cur1 i1 (by omega) (by omega) hwf1 hcur1_ge hcur1_le (by rw [hcp1, hln1]; exact hfit)
            exact ⟨r', cur', by simp only [h1, h2, ↓reduceIte, hr1_ok, bind_ok, hcur1_ok, hi1, hrec],
              hst'.trans hst1, hln'.trans hln1, hcp'.trans hcp1, hwf', hsc',
              fun k hk => (hby' k (by rw [hln1]; exact hk)).trans (hby1 k hk)⟩
          · have hnext : arrive.Conn.write_uncovered_loop iR iM eR r1 t start_pos data base end_pos cur1 i1 len =
                ok (r1, cur1) := by
              rw [arrive.Conn.write_uncovered_loop]
              have hnot : ¬ ((i1 < len) && (cur1 < end_pos)) := by
                intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                have : cur1.val < end_pos.val := h.2; omega
              simp only [hnot, Bool.false_eq_true, ↓reduceIte]
            exact ⟨r1, cur1, by simp only [h1, h2, ↓reduceIte, hr1_ok, bind_ok, hcur1_ok, hi1, hnext],
              hst1, hln1, hcp1, hwf1, hcur1_ge, hby1⟩
    · exact ⟨r, cur, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩

theorem write_uncovered_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8)
    (hwfB : RingWf lwB c.recv_buffer)
    (hlenE : c.early.len.val ≤ (lwE.view c.early.rows).length)
    (hbase_st : c.recv.next.val ≤ start_pos.val)
    (hfit : start_pos.val + data.length ≤ c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
    (hlim : start_pos.val + data.length ≤ seq.LIMIT.val) :
    ∃ r' : ring.Ring B,
      arrive.Conn.write_uncovered iR iM eR eM c start_pos data =
        ok { c with recv_buffer := r' } ∧
      r'.start = c.recv_buffer.start ∧ r'.len = c.recv_buffer.len ∧
      (lwB.view r'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      RingWf lwB r' ∧
      (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB r' k = ringByteAt lwB c.recv_buffer k) := by
  unfold arrive.Conn.write_uncovered
  have hcast_d : (UScalar.cast .U64 data.len).val = data.length := by
    rw [cast_u64_usize, Slice.len_val]
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  obtain ⟨end_pos, hend, hendv⟩ := add_ok start_pos (UScalar.cast .U64 data.len) (by rw [u64_max_eq, hcast_d]; omega)
  have h0u := zero_usize_val
  obtain ⟨r1, cur1, hloop, hst1, hln1, hcp1, hwf1, hsc1, hby1⟩ :=
    write_uncovered_loop_total iR iM eR eM lwB lwE c.early.rows start_pos data c.recv.next end_pos
      c.early.len hlenE hbase_st (by omega) c.early.len.val c.recv_buffer start_pos 0#usize
      (by omega) (Nat.zero_le _) hwfB (Nat.le_refl _) (by omega) (by omega)
  simp only [lift, bind_ok, hend, hloop, uncurry_apply_pair]
  by_cases hlt : cur1 < end_pos
  · have hltv : cur1.val < end_pos.val := hlt
    obtain ⟨j2, hj2, hj2v⟩ := sub_ok cur1 c.recv.next (by omega)
    obtain ⟨j3, hj3, hj3v⟩ := sub_ok cur1 start_pos hsc1
    have hcap_lt : (lwB.view r1.storage).length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
    have hdata_lt : data.length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
    have hoff_v : (UScalar.cast .Usize j2).val = j2.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hdf_v : (UScalar.cast .Usize j3).val = j3.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨s, hs, _, hs_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := UScalar.cast .Usize j3 }
        data (by change (UScalar.cast .Usize j3).val ≤ data.length; omega))
    dsimp only at hs_len
    obtain ⟨r2, hwa, hst2, hln2, hcp2, hwf2, hout2, _⟩ :=
      ring_write_at_total_spec iR iM lwB r1 (UScalar.cast .Usize j2) s hwf1 (by rw [hcp1, hln1]; omega)
    refine ⟨r2, ?_, hst2.trans hst1, hln2.trans hln1, hcp2.trans hcp1, hwf2,
      fun k hk => (hout2 k (by rw [hcp1]; have := hwfB.2.1; omega) (Or.inl (by rw [hln1]; omega))).trans (hby1 k hk)⟩
    simp only [hlt, ↓reduceIte, hj2, bind_ok, lift, hj3,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice, hs, hwa]
  · exact ⟨r1, by simp only [hlt, ↓reduceIte], hst1, hln1, hcp1, hwf1, hby1⟩

private theorem receive_window_total (c : conn.Conn B E) :
    ∃ w : U64, conn.Conn.receive_window iR iM eR eM c = ok w ∧ w.val = c.recv.edge.val - c.recv.next.val := by
  unfold conn.Conn.receive_window; exact seq_sub0_spec c.recv.edge c.recv.next

private theorem conn_room_total (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hwfB : RingWf lwB c.recv_buffer) :
    ∃ rm : U64, conn.Conn.room iR iM eR eM c = ok rm ∧
      rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
  unfold conn.Conn.room ring.Ring.room
  obtain ⟨rm, hrm, hrmv⟩ := sub_ok (lwB.view c.recv_buffer.storage).len c.recv_buffer.len
    (by simpa [Slice.len_val] using hwfB.2.1)
  simp only [Slice.len_val] at hrmv
  refine ⟨UScalar.cast .U64 rm, by simp only [lwB.as_ref, bind_ok, hrm], by rw [cast_u64_usize, hrmv]⟩

theorem hold_early_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hpos_gt : c.recv.next.val < position.val) (hat_fit : at_.val + text.val ≤ bytes.length) :
    ∃ (cm : U8) (buf' : ring.Ring B) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
      arrive.Conn.hold_early iR iM eR eM c at_ text bytes position =
        ok { c with
          incarnation.ack_owed := true, incarnation.cold_mask := cm,
          recv_buffer := buf', early := early', incarnation.recv_cold := rcold' } ∧
      buf'.start = c.recv_buffer.start ∧ buf'.len = c.recv_buffer.len ∧
      (lwB.view buf'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      RingWf lwB buf' ∧
      (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k) ∧
      TcpLayerSackInv.RunsInv lwE early' c.recv.next.val
        (min c.recv.edge.val (c.recv.next.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
      (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        incarnation.ack_owed := true, incarnation.cold_mask := cm,
        recv_buffer := buf', early := early', incarnation.recv_cold := rcold' } ∧
      rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
      rcold'.ts_recent_at = c.recv_cold.ts_recent_at := by
  unfold arrive.Conn.hold_early
  obtain ⟨off, hoff, hoffv⟩ := sub_ok position c.recv.next (by omega)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB { c with incarnation.ack_owed := true } hwfB
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  change rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val at hrmv
  obtain ⟨lim0, hlim0, hlim0v⟩ := seq_min64_total win rm
  obtain ⟨frm, hfrm, -⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨lim, hlim, hlimv'⟩ := seq_min64_total lim0 frm
  have hlimv : lim.val ≤ min win.val rm.val := by rw [hlimv', ← hlim0v]; exact Nat.min_le_left _ _
  rw [hoff, bind_ok, hwin, bind_ok, hrm, bind_ok, hlim0, bind_ok, hfrm, bind_ok, hlim, bind_ok]
  by_cases hge : off >= lim
  · have hcms' : ColdMaskSound { c with incarnation.ack_owed := true } := by
      constructor <;> [exact hcms.1; exact hcms.2]
    exact ⟨c.cold_mask, c.recv_buffer, c.early, c.recv_cold, by simp only [hge, ↓reduceIte],
      rfl, rfl, rfl, hwfB, fun _ _ => rfl, hearly, rfl, rfl, hcms', rfl, rfl, rfl⟩
  · have hlt_lim : off.val < lim.val := by have : ¬ (lim.val ≤ off.val) := hge; omega
    obtain ⟨rem, hrem, hremv⟩ := sub_ok lim off (by omega)
    obtain ⟨cnt, hcnt, hcntv⟩ := seq_min64_total (UScalar.cast .U64 text) rem
    have htxt_u64 : (UScalar.cast .U64 text).val = text.val := cast_u64_usize text
    have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
      slice_len_lt_usize_bits _
    have hcnt_u : (UScalar.cast .Usize cnt).val = cnt.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hoff_u : (UScalar.cast .Usize off).val = off.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
    have hmaxB := usize_max_ge_slice_len bytes
    obtain ⟨end_p, hend_p, hend_pv⟩ := add_ok position cnt (by rw [u64_max_eq]; omega)
    obtain ⟨at_end, hat_end, hat_endv⟩ := add_ok at_ (UScalar.cast .Usize cnt) (by omega)
    obtain ⟨sl, hsl, _, hsl_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := at_end } bytes
        (by change at_.val ≤ at_end.val; omega) (by change at_end.val ≤ bytes.length; omega))
    dsimp only at hsl_len
    set hi := min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
    have hpos_lo : c.recv.next.val ≤ position.val := by omega
    have hend_hi : end_p.val ≤ hi := by dsimp only [hi]; omega
    simp only [hge, ↓reduceIte, lift, bind_ok, hrem, hcnt]
    by_cases he0 : c.early.len = 0#usize
    · simp only [he0, ↓reduceIte, hend_p, bind_ok]
      obtain ⟨o, early1, hadd, hearly1, hcap1, hnone1, hidx_lt⟩ :=
        runs_add_at_total eR eM lwE c.early position end_p c.recv.next.val hi hearly hpos_lo hend_hi
      simp only [hadd, bind_ok, uncurry_apply_pair]
      cases o with
      | none =>
        have he1_eq : early1.len = c.early.len := hnone1 rfl
        have hcms' : ColdMaskSound { c with incarnation.ack_owed := true, early := early1 } := by
          constructor
          · intro htx; apply hcms.1; unfold coldTx at htx ⊢; rwa [he1_eq] at htx
          · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
        exact ⟨c.cold_mask, c.recv_buffer, early1, c.recv_cold, rfl,
          rfl, rfl, rfl, hwfB, fun _ _ => rfl, hearly1, hcap1, rfl, hcms', rfl, rfl, rfl⟩
      | some idx =>
        have hidx_v : idx.val < (lwE.view early1.rows).length := Nat.lt_of_lt_of_le (hidx_lt idx rfl) hearly1.len_le
        obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view early1.rows) idx hidx_v
        let s1_pre : conn.Conn B E := { c with
          incarnation.ack_owed := true,
          early := early1,
          incarnation.recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨sr, srl, hsr, _⟩ := record_sack_recent_total_spec iR iM eR eM s1_pre run.start run.«end»
        obtain ⟨buf1, hwa, hst1, hln1, hcp1, hwf1, hout1, _⟩ :=
          ring_write_at_total_spec iR iM lwB c.recv_buffer (UScalar.cast .Usize off) sl hwfB (by omega)
        let c_fin : conn.Conn B E := { s1_pre with
          recv_buffer := buf1, early := early1,
          incarnation.recv_cold := { s1_pre.recv_cold with sack_recent := sr, sack_recent_len := srl } }
        obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c_fin
        have hhi_eq : min c.recv.edge.val (c.recv.next.val + ((lwB.view buf1.storage).length - buf1.len.val)) = hi := by
          rw [hcp1, hln1]
        refine ⟨cm, buf1, early1, c_fin.recv_cold, ?_, hst1, hln1, hcp1, hwf1,
          fun k hk => hout1 k (by have := hwfB.2.1; omega) (Or.inl (by omega)),
          by rw [hhi_eq]; exact hearly1, hcap1, hdef, hsound, rfl, rfl, rfl⟩
        simp only [lwE.as_ref, bind_ok, hrun, hsr, lift, hat_end,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwa, hcm, c_fin, s1_pre]
    · simp only [he0, ↓reduceIte, hat_end, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl]
      obtain ⟨buf1, hwu, hst1, hln1, hcp1, hwf1, hby1⟩ :=
        write_uncovered_total_spec iR iM eR eM lwB lwE { c with incarnation.ack_owed := true } position sl
          hwfB hearly.len_le (by exact hpos_lo)
          (by change position.val + sl.length ≤ c.recv.next.val +
              ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val); omega)
          (by omega)
      rw [hwu, bind_ok, hend_p, bind_ok]
      obtain ⟨o, early1, hadd1, hearly1, hcap1, hnone1, hidx1⟩ :=
        runs_add_at_total eR eM lwE c.early position end_p c.recv.next.val hi hearly hpos_lo hend_hi
      simp only [hadd1, bind_ok, uncurry_apply_pair]
      have he_pos : 0 < c.early.len.val := by
        have : c.early.len.val ≠ 0 := fun hv => he0 (UScalar.eq_of_val_eq hv); omega
      have hhi_eq : min c.recv.edge.val (c.recv.next.val + ((lwB.view buf1.storage).length - buf1.len.val)) = hi := by
        rw [hcp1, hln1]
      have hfinish : ∀ (early2 : assemble.Runs E) (added : Option Usize) (fin : U64),
          TcpLayerSackInv.RunsInv lwE early2 c.recv.next.val hi →
          (lwE.view early2.rows).length = (lwE.view c.early.rows).length →
          (∀ idx, added = some idx → idx.val < early2.len.val) →
          ∃ (cm : U8) (buf' : ring.Ring B) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
            (match added with
             | none => ok { c with
                 incarnation.ack_owed := true, recv_buffer := buf1, early := early2,
                 incarnation.recv_cold.early_fin := fin }
             | some idx => do
                 let s1 ← eR.as_ref early2.rows
                 let run ← Slice.index_usize s1 idx
                 let self2 ← arrive.Conn.record_sack_recent iR iM eR eM
                   { c with
                     incarnation.ack_owed := true, recv_buffer := buf1, early := early2,
                     incarnation.recv_cold := { c.recv_cold with early_last := idx, early_fin := fin } }
                   run.start run.«end»
                 conn.Conn.refresh_cold_mask iR iM eR eM self2) =
            ok { c with
              incarnation.ack_owed := true, incarnation.cold_mask := cm,
              recv_buffer := buf', early := early', incarnation.recv_cold := rcold' } ∧
            buf'.start = c.recv_buffer.start ∧ buf'.len = c.recv_buffer.len ∧
            (lwB.view buf'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
            RingWf lwB buf' ∧
            (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k) ∧
            TcpLayerSackInv.RunsInv lwE early' c.recv.next.val
              (min c.recv.edge.val (c.recv.next.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
            (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
            (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            ColdMaskSound { c with
              incarnation.ack_owed := true, incarnation.cold_mask := cm,
              recv_buffer := buf', early := early', incarnation.recv_cold := rcold' } ∧
            rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
            rcold'.ts_recent_at = c.recv_cold.ts_recent_at := by
        intro early2 added fin hearly2 hcap2 hidx2
        cases added with
        | none =>
          have hcms' : ColdMaskSound { c with
              incarnation.ack_owed := true,
              recv_buffer := buf1, early := early2, incarnation.recv_cold.early_fin := fin } := by
            constructor
            · intro htx; apply hcms.1; unfold coldTx at htx ⊢
              have h1 : decide (0 < c.early.len.val) = true := decide_eq_true he_pos
              simp [h1]
            · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
          exact ⟨c.cold_mask, buf1, early2, { c.recv_cold with early_fin := fin }, rfl,
            hst1, hln1, hcp1, hwf1, hby1, by rw [hhi_eq]; exact hearly2, hcap2, rfl, hcms', rfl, rfl, rfl⟩
        | some idx =>
          have hidx_v : idx.val < (lwE.view early2.rows).length := Nat.lt_of_lt_of_le (hidx2 idx rfl) hearly2.len_le
          obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view early2.rows) idx hidx_v
          let s2_pre : conn.Conn B E := { c with
            incarnation.ack_owed := true,
            recv_buffer := buf1, early := early2,
            incarnation.recv_cold := { c.recv_cold with early_last := idx, early_fin := fin } }
          obtain ⟨sr, srl, hsr, _⟩ := record_sack_recent_total_spec iR iM eR eM s2_pre run.start run.«end»
          let c_fin : conn.Conn B E := { s2_pre with
            incarnation.recv_cold := { s2_pre.recv_cold with sack_recent := sr, sack_recent_len := srl } }
          obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c_fin
          refine ⟨cm, buf1, early2, c_fin.recv_cold, ?_, hst1, hln1, hcp1, hwf1, hby1,
            by rw [hhi_eq]; exact hearly2, hcap2, hdef, hsound, rfl, rfl, rfl⟩
          simp only [lwE.as_ref, bind_ok, hrun, hsr, hcm, c_fin, s2_pre]
      cases o with
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair]
        exact hfinish early1 (some idx) c.recv_cold.early_fin hearly1 hcap1
          (fun idx' h => hidx1 idx' h)
      | none =>
        have he1_eq : early1.len = c.early.len := hnone1 rfl
        let c1 := { c with incarnation.ack_owed := true, recv_buffer := buf1, early := early1 }
        obtain ⟨i4, removed, evicted, last, -, evictRun, evictFrame⟩ :=
          TcpLayerTopDataArriveText.evict_highest_kept_fin_spec (bR := iR) (bM := iM) lwE c1
            (by change 0 < early1.len.val; rw [he1_eq]; exact he_pos) hearly1.len_le
        change i4.val + 1 = early1.len.val at last
        have htrunc_inv : TcpLayerSackInv.RunsInv lwE { early1 with len := i4 } c.recv.next.val hi := by
          have hsok := TcpLayerSackInv.runsInv_to_sliceRunsOk hearly1
          apply TcpLayerSackInv.sliceRunsOk_to_runsInv
          exact ⟨by dsimp only; have := hsok.le_len; omega,
            fun j hj => hsok.bounds j (by dsimp only at hj; omega),
            fun j hj => hsok.apart j (by dsimp only at hj; omega)⟩
        obtain ⟨added1, r2, hadd2, hr2_inv, hr2_cap, _, hidx2⟩ :=
          runs_add_at_total eR eM lwE { early1 with len := i4 } position end_p c.recv.next.val hi htrunc_inv hpos_lo hend_hi
        have earlyAfter : evicted.early = { early1 with len := i4 } := by rw [evictFrame]
        simp only [c1, evictRun, bind_ok, earlyAfter, hadd2, uncurry_apply_pair]
        have result := hfinish r2 added1 evicted.recv_cold.early_fin hr2_inv (hr2_cap.trans hcap1) hidx2
        by_cases onFin : removed.«end» = c1.recv_cold.early_fin
        all_goals
          simp only [onFin, ↓reduceIte] at evictFrame
          cases added1 <;> simpa only [evictFrame, c1] using result

/-- The native early-run branch caps its text count at the stored FIN. The
capped count is a valid slice index and never exceeds the offered count. -/
theorem take_text_fin_cap_readback {A : Type} (c : conn.Conn B E) (count : Usize)
    (tail : Usize → Result A) :
    ∃ capped, (do
      let wide ← lift (UScalar.cast .U64 count)
      let room ← arrive.Conn.fin_room iR iM eR eM c
      let minimum ← seq.min64 wide room
      let capped ← lift (UScalar.cast .Usize minimum)
      tail capped) = tail capped ∧
      capped.val = min count.val (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
        c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) := by
  obtain ⟨room, roomRun, roomValue⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
  obtain ⟨minimum, minRun, minValue⟩ := seq_min64_total (UScalar.cast .U64 count) room
  rw [cast_u64_usize] at minValue
  let capped := UScalar.cast .Usize minimum
  have capValue : capped.val = minimum.val := by
    dsimp only [capped]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have bounded : count.val < 2 ^ UScalarTy.Usize.numBits := by simpa using count.hBounds
    have le : minimum.val ≤ count.val := by rw [minValue]; exact Nat.min_le_left _ _
    exact Nat.lt_of_le_of_lt le bounded
  refine ⟨capped, ?_, ?_⟩
  · simp only [lift, bind_ok, roomRun, minRun, capped]
  · rw [capValue, minValue, roomValue]


/-- The receive ring when the last text before a stored peer FIN has been
joined. The FIN itself occupies no ring byte. -/
def BackedFinReceiveBytes {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c beforeFin : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) : Prop :=
  let board := TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len
  RingWf lwB beforeFin.recv_buffer ∧
  (lwB.view beforeFin.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  beforeFin.recv_buffer.start = c.recv_buffer.start ∧
  beforeFin.recv_buffer.len.val = c.recv_buffer.len.val + (c.recv_cold.early_fin.val - c.recv.next.val) ∧
  (∀ q, c.recv.next.val ≤ q → q < c.recv_cold.early_fin.val →
    inBoard board q ∨
      (max position.val c.recv.next.val ≤ q ∧ q < min (position.val + seg.text.val) c.recv.edge.val)) ∧
  (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB beforeFin.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
  (∀ k, k < c.recv_cold.early_fin.val - c.recv.next.val →
    let q := c.recv.next.val + k
    ringByteAt lwB beforeFin.recv_buffer (c.recv_buffer.len.val + k) =
      if inBoard board q then ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - position.val)) 0#u8).val)

private theorem keptFin_copy_bounds {position base text edge cap q : Nat}
    (inOrder : position ≤ base) (left : base ≤ q)
    (textFits : cap ≤ text - (base - position)) (windowFits : cap ≤ edge - base)
    (copied : q < base + cap) :
    max position base ≤ q ∧ q < min (position + text) edge := by
  omega

private theorem keptFin_source_index {position base text offset cap k : Nat}
    (inOrder : position ≤ base) (textFits : cap ≤ text - (base - position)) (copied : k < cap) :
    base + k - position = (base - position) + k ∧
      offset + (base + k - position) < offset + text := by
  omega

/-- A non-FIN arrival supplying new text at RCV.NXT consumes a stored FIN
when its capped text reaches the start or interior of the backing run. -/
theorem take_text_reaches_backed_fin_with_bytes (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) (lo : Nat)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (inOrder : position.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - position.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - position.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (whole : Bool) (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
      BackedFinReceiveBytes lwB lwE c beforeFin seg bytes position ∧
      final.recv_buffer = afterFin.recv_buffer ∧ final.early = afterFin.early ∧
      beforeFin.recv.fin = false ∧
      beforeFin.recv.edge = c.recv.edge ∧ beforeFin.recv.irs = c.recv.irs ∧
      final.recv.edge = afterFin.recv.edge ∧ final.recv.irs = afterFin.recv.irs ∧
      final.state = afterFin.state ∧
      (c.state = .Established → final.ack_owed = true) ∧
      beforeFin.congestion = c.congestion ∧ final.send = afterFin.send ∧
      final.congestion = afterFin.congestion ∧
      beforeFin = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := beforeFin.cold_mask
        incarnation.recv := { c.recv with next := beforeFin.recv.next },
        recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
      (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length ∧
      ∃ (ao : Bool) (tm : conn.Timers),
        final = { afterFin with
          changed := true, incarnation.ack_owed := ao, incarnation.timers := tm,
          incarnation.recv := { afterFin.recv with
            unacknowledged := core.num.U8.saturating_add afterFin.recv.unacknowledged 1#u8 } } ∧
        tm.retransmit = afterFin.timers.retransmit ∧ tm.time_wait = afterFin.timers.time_wait ∧
        tm.persist = afterFin.timers.persist ∧ tm.idle = afterFin.timers.idle ∧
        (tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
         tm = afterFin.timers) := by
  have finAhead : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have finInside : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  have early : c.early.len ≠ 0#usize := by
    intro empty
    obtain ⟨run, member, _⟩ := backed
    have emptyLength : c.early.len.val = 0 := by rw [empty]; rfl
    simp [TcpLayerSackInv.boardOf, emptyLength] at member
  obtain ⟨diff, difference, differenceVal⟩ := sub_ok c.recv.next position inOrder
  let skipped := UScalar.cast .Usize diff
  have skippedValue : skipped.val = c.recv.next.val - position.val := by
    dsimp only [skipped]
    rw [UScalar.cast_val_eq, differenceVal]
    apply Nat.mod_eq_of_lt
    exact Nat.lt_trans newText (by simpa using seg.text.hBounds)
  obtain ⟨offered, offerRun, offerValue⟩ := sub_ok seg.text skipped (by omega)
  have offeredLen : offered.val = seg.text.val - (c.recv.next.val - position.val) := by
    rw [offerValue, skippedValue]
  obtain ⟨window, windowRun, windowValue⟩ := receive_window_total iR iM eR eM c
  change window.val = c.recv.edge.val - c.recv.next.val at windowValue
  obtain ⟨limited, limitRun, limitValue⟩ := seq_min64_total (UScalar.cast .U64 offered) window
  obtain ⟨space, spaceRun, spaceValue⟩ := conn_room_total iR iM eR eM lwB c ringWf
  obtain ⟨roomLimited, roomRun, roomValue⟩ := seq_min64_total limited space
  rw [cast_u64_usize, offeredLen, windowValue] at limitValue
  rw [limitValue, spaceValue] at roomValue
  let count := UScalar.cast .Usize roomLimited
  have countValue : count.val = roomLimited.val := by
    dsimp only [count]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have capacity := slice_len_lt_usize_bits (lwB.view c.recv_buffer.storage)
    omega
  obtain ⟨finRoom, finRoomRun, finRoomValue⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
  change finRoom.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
    c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at finRoomValue
  rw [ite_eq_left_of_eq_true _ _ (eq_true finAhead)] at finRoomValue
  obtain ⟨cappedWide, capRun, capValue⟩ := seq_min64_total (UScalar.cast .U64 count) finRoom
  rw [cast_u64_usize, countValue, roomValue, finRoomValue] at capValue
  let capped := UScalar.cast .Usize cappedWide
  have cappedValue : capped.val = cappedWide.val := by
    dsimp only [capped]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have capacity := slice_len_lt_usize_bits (lwB.view c.recv_buffer.storage)
    omega
  have maxBytes := usize_max_ge_slice_len bytes
  obtain ⟨from_, fromRun, fromValue⟩ := add_ok seg.at skipped (by omega)
  obtain ⟨to_, toRun, toValue⟩ := add_ok from_ capped (by omega)
  obtain ⟨text, sliceRun, sliceContents, sliceLen⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := from_, «end» := to_ } bytes
      (by change from_.val ≤ to_.val; omega)
      (by change to_.val ≤ bytes.length; omega))
  dsimp only at sliceContents sliceLen
  let high := min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
  have highLe : high ≤ seq.LIMIT.val := (Nat.le_min.mp (Nat.le_refl high)).1.trans edge
  have starts : c.recv.next.val ≤ high :=
    Nat.le_min.mpr ⟨finAhead.trans finInside.le, Nat.le_add_right _ _⟩
  obtain ⟨writtenRow0, writeRun0, writtenEq, writtenWf, writtenCapacity, writtenStart,
    writtenLen, _, oldBytes, uncoveredBytes⟩ :=
    TcpLayerTopDataRunsMem.arrive_write_uncovered_bytes_spec lwB lwE c c.recv.next text lo high
      ringWf runs (Nat.le_refl _) (by omega) (by
        have limitValue : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
        have maxValue : U64.max = 2 ^ 64 - 1 := by
          rw [U64.max_def]
          simp only [U64.numBits, UScalarTy.numBits]
        have limit : seq.LIMIT.val ≤ U64.max := by rw [limitValue, maxValue]; decide
        exact (show c.recv.next.val + text.length ≤ seq.LIMIT.val by omega).trans limit)
  let written := writtenRow0.recv_buffer
  have writeRun : arrive.Conn.write_uncovered iR iM eR eM c c.recv.next text =
      ok { c with recv_buffer := written } := writeRun0.trans (congrArg ok writtenEq)
  obtain ⟨extended, extendRun, extendStorage, extendStart, extendLen, extendWf⟩ :=
    ring_extend_total_spec iR iM lwB written capped writtenWf (by
      change capped.val ≤ (lwB.view writtenRow0.recv_buffer.storage).length - writtenRow0.recv_buffer.len.val
      rw [writtenCapacity, writtenLen]
      omega)
  have wide : (UScalar.cast .U64 capped).val = capped.val := cast_u64_usize capped
  obtain ⟨newNext, newNextRun, newNextValue⟩ := add_ok c.recv.next (UScalar.cast .U64 capped) (by
    have limitVal : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    rw [u64_max_eq, wide]
    omega)
  let writtenRow : conn.Conn B E := { c with incarnation.recv.next := newNext, recv_buffer := extended }
  have nextBelow : newNext.val ≤ high := by dsimp only [high]; omega
  have fits : high - newNext.val ≤ (lwB.view extended.storage).length - extended.len.val := by
    rw [extendStorage, writtenCapacity, extendLen, writtenLen]
    dsimp only [high]
    omega
  have backed' : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧ run.1 ≤ newNext.val ∧ newNext.val ≤ run.2 := by
    obtain ⟨run, member, right, left⟩ := backed
    refine ⟨run, member, right, ?_, ?_⟩
    · rw [newNextValue, wide, cappedValue, capValue]
      exact left
    · rw [right, newNextValue, wide, cappedValue, capValue]
      exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans
        (Nat.add_sub_of_le finAhead).le
  obtain ⟨remaining, reached⟩ :=
    TcpLayerTopDataRunsMem.assemble_runs_reaches_stored_fin lwE c.early newNext
      c.recv_cold.early_fin lo high runs backed'
  obtain ⟨beforeFin, afterFin, joined, finRun, stored, joinedLen, beforeEdge, beforeFresh, state, sender, now,
    finNext, done, _, _, joinedWf, joinedStorage, joinedStart, joinedCoverage, beforeIrs,
    beforeCong, beforeShape, beforeRows⟩ :=
    arrive_join_held_fin_at_reached lwB lwE writtenRow lo high extendWf runs
      nextBelow fits reached (by change c.recv_cold.early_fin.val < c.recv.edge.val; exact finInside)
      edge fresh
  let changed : conn.Conn B E := { afterFin with changed := true }
  obtain ⟨owed, timers, textRun, takenRt, takenTw, takenPersist, takenIdle, takenWake, keepsAck⟩ :=
    text_taken_total_spec iR iM eR eM changed
  let final : conn.Conn B E := { changed with
    incarnation.ack_owed := owed, incarnation.timers := timers,
    incarnation.recv := { changed.recv with
      unacknowledged := core.num.U8.saturating_add changed.recv.unacknowledged 1#u8 } }
  have finAck : afterFin.ack_owed = true :=
    TcpLayerArrive.arrive_fin_ack_owed iR iM eR eM beforeFin afterFin finRun
  have reachedAt : beforeFin.recv.next = c.recv_cold.early_fin := stored
  have writtenLen' : written.len.val = c.recv_buffer.len.val := congrArg UScalar.val writtenLen
  have extendedLen : extended.len.val = c.recv_buffer.len.val + capped.val := by
    rw [extendLen, writtenLen']
  have cappedAtFin : capped.val ≤ c.recv_cold.early_fin.val - c.recv.next.val := by
    rw [cappedValue, capValue]
    exact Nat.min_le_right _ _
  have nextValue : newNext.val = c.recv.next.val + capped.val :=
    newNextValue.trans (congrArg (c.recv.next.val + ·) wide)
  have composedLen : beforeFin.recv_buffer.len.val =
      c.recv_buffer.len.val + (c.recv_cold.early_fin.val - c.recv.next.val) := by as_aux_lemma =>
    change beforeFin.recv_buffer.len.val =
      extended.len.val + (c.recv_cold.early_fin.val - newNext.val) at joinedLen
    rw [joinedLen, extendedLen, nextValue, Nat.add_assoc, ← Nat.sub_sub, Nat.add_sub_of_le cappedAtFin]
  have ringOrigin (k : Nat) :
      ringByteAt lwB beforeFin.recv_buffer k = ringByteAt lwB writtenRow0.recv_buffer k := by as_aux_lemma =>
    change beforeFin.recv_buffer.storage = extended.storage at joinedStorage
    change beforeFin.recv_buffer.start = extended.start at joinedStart
    simp only [ringByteAt, joinedStorage, joinedStart, extendStorage, extendStart, written]
  have capText : capped.val ≤ seg.text.val - (c.recv.next.val - position.val) := by
    rw [cappedValue, capValue]
    exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans (Nat.min_le_left _ _))
  have capWindow : capped.val ≤ c.recv.edge.val - c.recv.next.val := by
    rw [cappedValue, capValue]
    exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans (Nat.min_le_right _ _))
  have coverage : ∀ q, c.recv.next.val ≤ q → q < c.recv_cold.early_fin.val →
      inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q ∨
        (max position.val c.recv.next.val ≤ q ∧ q < min (position.val + seg.text.val) c.recv.edge.val) := by as_aux_lemma =>
    intro q left right
    by_cases copied : q < newNext.val
    · right
      rw [nextValue] at copied
      exact keptFin_copy_bounds inOrder left capText capWindow copied
    · left
      exact joinedCoverage q (Nat.le_of_not_gt copied) (by rwa [reachedAt])
  have finishFits : c.recv_cold.early_fin.val ≤ high := by
    obtain ⟨run, member, ending, _⟩ := backed
    rw [← ending]
    exact (runs.within run member).2
  have ringBytes : BackedFinReceiveBytes lwB lwE c beforeFin seg bytes position := by as_aux_lemma =>
    refine ⟨joinedWf, ?_, ?_, composedLen, coverage, ?_, ?_⟩
    · change beforeFin.recv_buffer.storage = extended.storage at joinedStorage
      rw [joinedStorage, extendStorage]
      exact writtenCapacity
    · change beforeFin.recv_buffer.start = extended.start at joinedStart
      rw [joinedStart, extendStart]
      exact writtenStart
    · intro k hk
      rw [ringOrigin]
      exact oldBytes k hk
    · intro k hk
      dsimp only
      have finishCapacity : c.recv_cold.early_fin.val ≤
          c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :=
        finishFits.trans (Nat.min_le_right _ _)
      have available : k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
        have upper := Nat.sub_le_sub_right finishCapacity c.recv.next.val
        rw [Nat.add_sub_cancel_left] at upper
        exact hk.trans_le upper
      rw [ringOrigin, uncoveredBytes k available]
      by_cases held : inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
          (c.recv.next.val + k)
      · have noWrite : ¬ (c.recv.next.val ≤ c.recv.next.val + k ∧
            c.recv.next.val + k < c.recv.next.val + text.length ∧
            ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
              (c.recv.next.val + k)) := fun writing => writing.2.2 held
        rw [ite_eq_right_of_eq_false _ _ (eq_false noWrite),
          ite_eq_left_of_eq_true _ _ (eq_true held)]
      · have copied : c.recv.next.val + k < newNext.val := by
          by_contra beyond
          have beforeMarker : c.recv.next.val + k < beforeFin.recv.next.val := by
            rw [reachedAt, ← Nat.add_sub_of_le finAhead]
            exact Nat.add_lt_add_left hk _
          exact held (joinedCoverage _ (Nat.le_of_not_gt beyond) beforeMarker)
        have copiedIndex : k < capped.val := by
          rw [nextValue] at copied
          exact Nat.lt_of_add_lt_add_left copied
        have textSize : text.length = capped.val := by
          rw [sliceLen, toValue, Nat.add_sub_cancel_left]
        have index : k < text.val.length := by
          change k < text.length
          rwa [textSize]
        obtain ⟨source, sourceBound⟩ := keptFin_source_index (offset := seg.at.val)
          inOrder capText copiedIndex
        have originalIndex : seg.at.val + (c.recv.next.val + k - position.val) < bytes.val.length :=
          sourceBound.trans_le fit
        have sliced : text.val.getD k 0#u8 =
            bytes.val.getD (seg.at.val + (c.recv.next.val + k - position.val)) 0#u8 := by
          rw [List.getD_eq_getElem _ _ index, List.getD_eq_getElem _ _ originalIndex]
          have item : text.val[k]? = bytes.val[seg.at.val + (c.recv.next.val + k - position.val)]? := by
            rw [sliceContents]
            have withinSlice : k < to_.val - from_.val := by
              rw [toValue, Nat.add_sub_cancel_left]
              exact copiedIndex
            simp only [List.slice, List.getElem?_take_of_lt withinSlice, List.getElem?_drop]
            rw [fromValue, skippedValue, source, Nat.add_assoc]
          rw [List.getElem?_eq_getElem index, List.getElem?_eq_getElem originalIndex] at item
          exact Option.some.inj item
        have writtenAt : c.recv.next.val ≤ c.recv.next.val + k ∧
            c.recv.next.val + k < c.recv.next.val + text.length ∧
            ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
              (c.recv.next.val + k) := ⟨Nat.le_add_right _ _, Nat.add_lt_add_left index _, held⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true writtenAt),
          ite_eq_right_of_eq_false _ _ (eq_false held), Nat.add_sub_cancel_left, sliced]
  refine ⟨decide (capped = offered), beforeFin, afterFin, final, ?_,
    finRun, stored, state, sender, now, done, finNext, ringBytes, rfl, rfl, beforeFresh,
    beforeEdge, beforeIrs, rfl, rfl, rfl, fun _ => keepsAck finAck, beforeCong, rfl, rfl,
    beforeShape, beforeRows, owed, timers, rfl, takenRt, takenTw, takenPersist, takenIdle, takenWake⟩
  have notAhead : ¬ position > c.recv.next := by change ¬ c.recv.next.val < position.val; omega
  have notSkipped : ¬ skipped ≥ seg.text := by change ¬ seg.text.val ≤ skipped.val; omega
  have noFlag : ((0#u8) != 0#u8) = false := by decide
  unfold arrive.Conn.take_text
  dsimp only [count] at capRun
  dsimp only [skipped] at notSkipped offerRun fromRun
  dsimp only [capped] at toRun wide newNextRun
  dsimp only [writtenRow] at joined
  simp only [notAhead, ↓reduceIte, difference, bind_ok, lift, notSkipped,
    windowRun, offerRun, limitRun, spaceRun, roomRun, fromRun, early, finRoomRun, capRun,
    toRun, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, sliceRun,
    writeRun, extendRun, newNextRun, arrive_has_spec, noNewFin, noFlag,
    Bool.false_eq_true, Bool.false_and, joined, uncurry_apply_pair, changed, textRun, final, capped]


theorem take_text_reaches_backed_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) (lo : Nat)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (inOrder : position.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - position.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - position.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (whole : Bool) (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 := by
  obtain ⟨whole, beforeFin, afterFin, final, took, finish, atFin, state, sender, now,
    consumed, next, -⟩ := take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c seg bytes position lo
      ringWf runs kept edge fresh inOrder newText noNewFin fit backed
  exact ⟨whole, beforeFin, afterFin, final, took, finish, atFin, state, sender, now, consumed, next⟩

/-- A non-FIN segment at RCV.NXT consumes a stored FIN when its capped
text reaches the start or interior of the FIN's backing run. -/
theorem take_text_with_backed_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (lo : Nat)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fresh : c.recv.fin = false) (_early : c.early.len ≠ 0#usize)
    (nonempty : seg.text > 0#usize) (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min seg.text.val (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (whole : Bool) (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.take_text iR iM eR eM c seg bytes c.recv.next = ok (whole, final) ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 := by
  refine take_text_reaches_backed_fin iR iM eR eM lwB lwE c seg bytes c.recv.next lo
    ringWf runs kept edge fresh (Nat.le_refl _) ?_ noNewFin fit ?_
  · have text : 0 < seg.text.val := nonempty
    simpa using text
  · simpa using backed

theorem take_text_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ (whole : Bool) (ao ch : Bool) (cm : U8) (tm : conn.Timers)
      (nxt' : U64) (buf' : ring.Ring B) (unack' : U8) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
      arrive.Conn.take_text iR iM eR eM c seg bytes position =
        ok (whole, { c with
          incarnation.ack_owed := ao, changed := ch, incarnation.cold_mask := cm, incarnation.timers := tm,
          incarnation.recv := { c.recv with next := nxt', unacknowledged := unack' }, recv_buffer := buf', early := early',
          incarnation.recv_cold := rcold' }) ∧
      c.recv.next.val ≤ nxt'.val ∧ nxt'.val ≤ c.recv.edge.val ∧
      (lwB.view buf'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      RingWf lwB buf' ∧
      buf'.len.val = c.recv_buffer.len.val + (nxt'.val - c.recv.next.val) ∧
      (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8 ∧ whole = true ∧ nxt'.val < c.recv.edge.val) ∨
        TcpLayerSackInv.RunsInv lwE early' nxt'.val
          (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val)))) ∧
      (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        incarnation.ack_owed := ao, changed := ch, incarnation.cold_mask := cm, incarnation.timers := tm,
        incarnation.recv := { c.recv with next := nxt', unacknowledged := unack' }, recv_buffer := buf', early := early',
        incarnation.recv_cold := rcold' } ∧
      tm.retransmit = c.timers.retransmit ∧ tm.time_wait = c.timers.time_wait ∧
      tm.persist = c.timers.persist ∧ tm.idle = c.timers.idle ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = c.timers) ∧
      rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
      rcold'.ts_recent_at = c.recv_cold.ts_recent_at ∧ (c.ack_owed = true → ao = true) := by
  unfold arrive.Conn.take_text
  by_cases hgt : position > c.recv.next
  · have hgtv : c.recv.next.val < position.val := hgt
    obtain ⟨cm, buf', early', rcold', hhe, _, hln, hcp, hwf', hby, hearly', hcapE, hdef, hcms', hrc1, hrc2, hrc3⟩ :=
      hold_early_total_spec iR iM eR eM lwB lwE c seg.at seg.text bytes position hcms hwfB hearly
        hnext_le hedge_lim hgtv hat_fit
    exact ⟨false, true, c.changed, cm, c.timers, c.recv.next, buf', c.recv.unacknowledged, early', rcold',
      by simp only [hgt, ↓reduceIte, hhe, bind_ok], Nat.le_refl _, hnext_le, hcp, hwf', by rw [hln]; omega,
      hby, Or.inr hearly', hcapE, hdef, hcms', rfl, rfl, rfl, rfl, Or.inr rfl, hrc1, hrc2, hrc3, fun _ => rfl⟩
  · have hle : position.val ≤ c.recv.next.val := by have : ¬ (c.recv.next.val < position.val) := hgt; omega
    obtain ⟨diff, hdiff, hdiffv⟩ := sub_ok c.recv.next position hle
    have hskip_v : (UScalar.cast .Usize diff).val = diff.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    set skip := UScalar.cast .Usize diff
    simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
    by_cases hsk : skip >= seg.text
    · have hcms' : ColdMaskSound { c with incarnation.ack_owed := true } := by constructor <;> [exact hcms.1; exact hcms.2]
      refine ⟨decide (skip = seg.text), true, c.changed, c.cold_mask, c.timers, c.recv.next, c.recv_buffer,
        c.recv.unacknowledged, c.early, c.recv_cold, ?_,
        Nat.le_refl _, hnext_le, rfl, hwfB, by omega, fun _ _ => rfl, Or.inr hearly, rfl, rfl, hcms',
        rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, fun _ => rfl⟩
      change (if skip >= seg.text then _ else _) = _
      simp only [hsk, ↓reduceIte]; rfl
    · have hsk_lt : skip.val < seg.text.val := by have : ¬ (seg.text.val ≤ skip.val) := hsk; omega
      obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM c
      change win.val = c.recv.edge.val - c.recv.next.val at hwinv
      obtain ⟨offd, hoffd, hoffdv⟩ := sub_ok seg.text skip (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total (UScalar.cast .U64 offd) win
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB c hwfB
      obtain ⟨i4, hi4, hi4v⟩ := seq_min64_total i2 rm
      have hoffd_u64 : (UScalar.cast .U64 offd).val = offd.val := cast_u64_usize offd
      have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
        slice_len_lt_usize_bits _
      have hcnt_v : (UScalar.cast .Usize i4).val = i4.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      set cnt := UScalar.cast .Usize i4
      have hmaxB := usize_max_ge_slice_len bytes
      obtain ⟨fr, hfr, hfrv⟩ := add_ok seg.at skip (by omega)
      obtain ⟨to_, hto, htov⟩ := add_ok fr cnt (by omega)
      obtain ⟨sl, hsl, _, hsl_len⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := fr, «end» := to_ } bytes
          (by change fr.val ≤ to_.val; omega) (by change to_.val ≤ bytes.length; omega))
      dsimp only at hsl_len
      have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      have hcnt_u64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_u64_usize cnt
      obtain ⟨nxt1, hnxt1, hnxt1v⟩ := add_ok c.recv.next (UScalar.cast .U64 cnt) (by rw [u64_max_eq]; omega)
      have hmid : ∃ (ao1 : Bool) (cm1 : U8) (nxt' : U64) (buf' : ring.Ring B) (early' : assemble.Runs E),
          (if c.early.len = 0#usize then do
            let i5 ← fr + cnt
            let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
            let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
            let i6 ← lift (UScalar.cast .U64 n)
            let i7 ← c.recv.next + i6
            ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
           else do
            let i5 ← lift (UScalar.cast .U64 cnt)
            let i6 ← arrive.Conn.fin_room iR iM eR eM c
            let i7 ← seq.min64 i5 i6
            let count1 ← lift (UScalar.cast .Usize i7)
            let i8 ← fr + count1
            let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
            let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
            let r ← ring.Ring.extend iR iM self2.recv_buffer count1
            let i9 ← lift (UScalar.cast .U64 count1)
            let i10 ← self2.recv.next + i9
            let b ← arrive.has seg.flags arrive.FIN
            let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
                ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
              else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
            ok (c', count1)) =
          ok ({ c with incarnation.ack_owed := ao1, incarnation.cold_mask := cm1, incarnation.recv.next := nxt', recv_buffer := buf', early := early' }, cnt) ∧
          c.recv.next.val ≤ nxt'.val ∧ nxt'.val ≤ c.recv.edge.val ∧
          (lwB.view buf'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
          RingWf lwB buf' ∧ buf'.len.val = c.recv_buffer.len.val + (nxt'.val - c.recv.next.val) ∧
          (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k) ∧
          (((seg.flags &&& arrive.FIN) != 0#u8 ∧ decide (cnt = offd) = true ∧ nxt'.val < c.recv.edge.val) ∨
            TcpLayerSackInv.RunsInv lwE early' nxt'.val
              (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val)))) ∧
          (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
          (cm1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          ColdMaskSound { c with incarnation.ack_owed := ao1, incarnation.cold_mask := cm1, incarnation.recv.next := nxt', recv_buffer := buf', early := early' } ∧
          (c.ack_owed = true → ao1 = true) := by
        by_cases he0 : c.early.len = 0#usize
        · obtain ⟨buf', hwr, _, hln', hcp', hwf', hby', _⟩ :=
            ring_write_total_spec iR iM lwB c.recv_buffer sl hwfB (by omega)
          have hsl_eq : sl.len = cnt := UScalar.eq_of_val_eq (by rw [Slice.len_val, hsl_len]; omega)
          have he0_v : c.early.len.val = 0 := by rw [he0]; rfl
          have hearly' : TcpLayerSackInv.RunsInv lwE c.early nxt1.val
              (min c.recv.edge.val (nxt1.val + ((lwB.view buf'.storage).length - buf'.len.val))) :=
            ⟨hearly.len_le, hearly.apart, fun x hx => by simp [TcpLayerSackInv.boardOf, he0_v] at hx⟩
          have hcms' : ColdMaskSound { c with incarnation.recv.next := nxt1, recv_buffer := buf' } := by
            constructor <;> [exact hcms.1; exact hcms.2]
          refine ⟨c.ack_owed, c.cold_mask, nxt1, buf', c.early, ?_,
            by omega, by omega, hcp', hwf', by omega, hby', Or.inr hearly', rfl, rfl, hcms', fun h => h⟩
          simp only [he0, ↓reduceIte, hto, bind_ok,
            core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwr, hsl_eq, lift, hnxt1,
            uncurry_apply_pair]
        · have hcap_win : cnt.val ≤ c.recv.edge.val - c.recv.next.val := by
            have h1 : i4.val ≤ i2.val := by rw [hi4v]; exact Nat.min_le_left _ _
            have h2 : i2.val ≤ win.val := by rw [hi2v]; exact Nat.min_le_right _ _
            rw [hcnt_v]; omega
          rw [TcpLayerArrive.take_text_cap_nokept iR iM eR eM c cnt hcap_win hnk]
          obtain ⟨buf1, hwu, hst1, hln1, hcp1, hwf1, hby1⟩ :=
            write_uncovered_total_spec iR iM eR eM lwB lwE c c.recv.next sl hwfB hearly.len_le
              (Nat.le_refl _) (by omega) (by omega)
          obtain ⟨buf2, hext, hst2, hstart2, hln2, hwf2⟩ :=
            ring_extend_total_spec iR iM lwB buf1 cnt hwf1 (by rw [hcp1, hln1]; omega)
          have hby2 : ∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf2 k = ringByteAt lwB c.recv_buffer k := by
            intro k hk
            have h1 : ringByteAt lwB buf2 k = ringByteAt lwB buf1 k := by
              unfold ringByteAt; rw [hst2, hstart2]
            exact h1.trans (hby1 k hk)
          have hhi_eq : min c.recv.edge.val (nxt1.val + ((lwB.view buf2.storage).length - buf2.len.val)) =
              min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) := by
            rw [hst2, hcp1, hln2, hln1]; omega
          let c_mid : conn.Conn B E := { c with incarnation.recv.next := nxt1, recv_buffer := buf2 }
          have hcms_mid : ColdMaskSound c_mid := by constructor <;> [exact hcms.1; exact hcms.2]
          by_cases hskip_join : (((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)
          · have hsp := hskip_join
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
            refine ⟨c.ack_owed, c.cold_mask, nxt1, buf2, c.early, ?_,
              by omega, by omega, by rw [hst2, hcp1], hwf2, by rw [hln2, hln1]; omega, hby2,
              Or.inl ⟨hsp.1.1, decide_eq_true hsp.1.2, hsp.2⟩, rfl, rfl, hcms_mid, fun h => h⟩
            simp only [he0, ↓reduceIte, hto, bind_ok,
              core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
              hnxt1, arrive_has_spec, hskip_join]
          · obtain ⟨cm', nxt', buf', early', hje, hge', hle', hst', hstart', hlen', hwf', hearly', hcapE', hdef', hcms'⟩ :=
              join_early_held_total_spec iR iM eR eM lwB lwE c_mid c.recv.next.val hcms_mid hwf2
                (by change TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val _; rw [hhi_eq]; exact hearly)
                (by change c.recv.next.val ≤ nxt1.val; omega)
                (by change nxt1.val ≤ c.recv.edge.val; omega)
                (by
                  change ¬ (nxt1.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
                  change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
                    c.recv_cold.early_fin.val < c.recv.edge.val) at hnk
                  omega)
            dsimp only [c_mid] at hge' hle' hst' hstart' hlen' hearly' hcapE' hdef'
            have hby' : ∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k := by
              intro k hk
              have h1 : ringByteAt lwB buf' k = ringByteAt lwB buf2 k := by
                unfold ringByteAt; rw [hst', hstart']
              exact h1.trans (hby2 k hk)
            change nxt1.val ≤ nxt'.val at hge'
            change nxt'.val ≤ min c.recv.edge.val
              (nxt1.val + ((lwB.view buf2.storage).length - buf2.len.val)) at hle'
            refine ⟨true, cm', nxt', buf', early', ?_, by omega, (Nat.le_min.mp hle').1,
              by rw [hst', hst2, hcp1], hwf', by rw [hlen', hln2, hln1]; omega, hby',
              Or.inr hearly', hcapE', hdef', hcms', fun _ => rfl⟩
            simp only [he0, ↓reduceIte, hto, bind_ok,
              core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
              hnxt1, arrive_has_spec, hskip_join, Bool.false_eq_true, hje, c_mid]
      obtain ⟨ao1, cm1, nxt', buf', early', hmid_ok, hge', hle', hcp', hwf', hlen', hby', hearly_or, hcapE', hdef', hcms1,
        hmono1⟩ := hmid
      let c1 : conn.Conn B E := { c with
        incarnation.ack_owed := ao1, changed := true, incarnation.cold_mask := cm1,
        incarnation.recv.next := nxt', recv_buffer := buf', early := early' }
      obtain ⟨ao2, tm2, htt, hr, htw, hp, hi, hwk, hkeep⟩ := text_taken_total_spec iR iM eR eM c1
      have hcms2 : ColdMaskSound { c1 with
          incarnation.ack_owed := ao2, incarnation.timers := tm2,
          incarnation.recv := { c1.recv with unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 } } := by
        constructor <;> [exact hcms1.1; exact hcms1.2]
      refine ⟨decide (cnt = offd), ao2, true, cm1, tm2, nxt', buf',
        core.num.U8.saturating_add c.recv.unacknowledged 1#u8, early', c.recv_cold, ?_,
        hge', hle', hcp', hwf', hlen', hby', hearly_or, hcapE', hdef', hcms2, hr, htw, hp, hi, hwk, rfl, rfl, rfl,
        fun h => hkeep (hmono1 h)⟩
      dsimp only [skip] at hsk hoffd hfr
      dsimp only [cnt] at hmid_ok
      simp only [hsk, ↓reduceIte, hwin, bind_ok, hoffd, lift, hi2, hrm, hi4, hfr]
      refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hmid_ok)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      rw [htt, bind_ok]

/-- A count cut at the window, short of the segment's rest, leaves the
segment's end at or past the edge. -/
private theorem cut_at_edge_absurd {cn o e n f : Nat} (h1 : cn = min o (e - n)) (h2 : cn ≠ o)
    (h3 : o = f - n) (h4 : f < e) (h5 : n ≤ e) : False := by
  omega

/-- Receive-ring contents after taking the in-order text immediately before a peer FIN. -/
def FinTextReceiveBytes (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (position next : Nat) (result : ring.Ring B) : Prop :=
  c.recv.next.val ≤ next ∧
  (∀ q, c.recv.next.val ≤ q → q < next →
    inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q ∨
      (max position c.recv.next.val ≤ q ∧ q < min (position + seg.text.val) c.recv.edge.val)) ∧
  RingWf lwB result ∧
  (lwB.view result.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  result.start = c.recv_buffer.start ∧
  result.len.val = c.recv_buffer.len.val + (next - c.recv.next.val) ∧
  (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB result k = ringByteAt lwB c.recv_buffer k) ∧
  (∀ k, k < next - c.recv.next.val →
    let q := c.recv.next.val + k
    ringByteAt lwB result (c.recv_buffer.len.val + k) =
      if inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q then
        ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - position)) 0#u8).val)

private theorem finTextReceiveBytes_of_write (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (position next : Nat) (slice : Slice U8) (from_ to_ count : Usize)
    (buf1 buf2 : ring.Ring B)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (room : count.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (edge : c.recv.edge.val ≤ seq.LIMIT.val) (inWindow : next ≤ c.recv.edge.val)
    (length : slice.length = count.val) (advance : next = c.recv.next.val + count.val)
    (inOrder : position ≤ c.recv.next.val) (textEnd : next = position + seg.text.val)
    (start : from_.val = seg.at.val + (c.recv.next.val - position))
    (finish : to_.val = from_.val + count.val) (withinBytes : to_.val ≤ bytes.length)
    (contents : slice.val = bytes.val.slice from_.val to_.val)
    (write : arrive.Conn.write_uncovered iR iM eR eM c c.recv.next slice =
      ok { c with recv_buffer := buf1 })
    (extend : ring.Ring.extend iR iM buf1 count = ok buf2) :
    FinTextReceiveBytes iR iM eR eM lwB lwE c seg bytes position next buf2 := by
  obtain ⟨written, writeRun, _, writtenWf, capacity, origin, len, _, oldBytes, newBytes⟩ :=
    TcpLayerTopDataRunsMem.arrive_write_uncovered_bytes_spec lwB lwE c c.recv.next slice
      c.recv.next.val c.recv.edge.val ringWf runs (Nat.le_refl _) (by omega) (by
        rw [U64.max_def]
        simp only [U64.numBits, UScalarTy.numBits]
        have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
        omega)
  have writtenBuf : written.recv_buffer = buf1 :=
    congrArg conn.Conn.recv_buffer (TcpLayerArrive.ok_inj (writeRun.symm.trans write))
  rw [writtenBuf] at writtenWf capacity origin len oldBytes newBytes
  obtain ⟨extended, extendRun, storage, sameStart, newLen, wf⟩ :=
    ring_extend_total_spec iR iM lwB buf1 count writtenWf (by rw [capacity, len]; exact room)
  have same := TcpLayerArrive.ok_inj (extendRun.symm.trans extend)
  subst extended
  have read (k : Nat) : ringByteAt lwB buf2 k = ringByteAt lwB buf1 k :=
    TcpLayerTopDataRunsMem.ringByteAt_of_storage_eq lwB _ _ k storage sameStart
  refine ⟨by omega, ?_, wf, by rw [storage]; exact capacity, sameStart.trans origin, ?_, ?_, ?_⟩
  · intro q lower upper
    exact Or.inr ⟨by omega, by omega⟩
  · rw [newLen, len]
    omega
  · exact fun k hk => (read k).trans (oldBytes k hk)
  · intro k hk
    dsimp only
    have within : k < slice.length := by omega
    rw [read, newBytes k (by omega), Nat.add_sub_cancel_left]
    by_cases held : inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
        (c.recv.next.val + k)
    · have noWrite : ¬ (c.recv.next.val ≤ c.recv.next.val + k ∧
          c.recv.next.val + k < c.recv.next.val + slice.length ∧
          ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
            (c.recv.next.val + k)) := fun writes => writes.2.2 held
      rw [ite_eq_right_of_eq_false _ _ (eq_false noWrite), ite_eq_left_of_eq_true _ _ (eq_true held)]
    · have writes : c.recv.next.val ≤ c.recv.next.val + k ∧
          c.recv.next.val + k < c.recv.next.val + slice.length ∧
          ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
            (c.recv.next.val + k) := ⟨by omega, by omega, held⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true writes), ite_eq_right_of_eq_false _ _ (eq_false held)]
      have source : from_.val + k = seg.at.val + (c.recv.next.val + k - position) := by omega
      have originalIndex : from_.val + k < bytes.val.length := by
        change from_.val + k < bytes.length
        omega
      change k < slice.val.length at within
      have item : slice.val[k]? = bytes.val[from_.val + k]? := by
        rw [contents]
        have withinSlice : k < to_.val - from_.val := by omega
        simp only [List.slice, List.getElem?_take_of_lt withinSlice, List.getElem?_drop]
      rw [← source, List.getD_eq_getElem _ _ within, List.getD_eq_getElem _ _ originalIndex]
      rw [List.getElem?_eq_getElem within, List.getElem?_eq_getElem originalIndex] at item
      rw [Option.some.inj item]

/-- The timers `text_taken` leaves on a row `c` (`text_taken_total_spec`): the
retransmission, TIME-WAIT, persist and idle timers kept, the wake settled
over them or the timers unchanged. -/
structure TakenTimers (c : conn.Conn B E) (tm : conn.Timers) : Prop where
  retransmit : tm.retransmit = c.timers.retransmit
  time_wait : tm.time_wait = c.timers.time_wait
  persist : tm.persist = c.timers.persist
  idle : tm.idle = c.timers.idle
  wake : (tm.wake.val = min tm.retransmit.val
      (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))) ∨
    tm = c.timers

/-- **The FIN bit in `take_text`.** `take_text` reads a segment's FIN only
to skip joining held text after in-order text that took the whole segment
below the window's edge (`fin_here`, arrive.rs `take_text`). So for a FIN
segment `seg` and a segment `seg0` with the same octets and no FIN, either
`take_text` answers the same on both, and then `whole` says the text ended
at RCV.NXT afterwards (`whole = false`: it did not, or RCV.NXT is at the
edge, and a segment end at or past the old RCV.NXT and below the edge is
past the new RCV.NXT: the text was held, or cut at the edge); or it is
that case: `seg` is taken whole with nothing joined, RCV.NXT moved to the
segment's end below the edge, the timers as `text_taken` leaves them
(`TakenTimers`). -/
theorem take_text_fin_split (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg seg0 : arrive.Seg) (bytes : Slice U8) (position : U64)
    (hat : seg0.at = seg.at) (htext : seg0.text = seg.text)
    (hfin0 : (seg0.flags &&& arrive.FIN) = 0#u8)
    (hb : ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    (arrive.Conn.take_text iR iM eR eM c seg bytes position =
        arrive.Conn.take_text iR iM eR eM c seg0 bytes position ∧
      ∀ whole x, arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, x) →
        (whole = true → x.recv.next.val = position.val + seg.text.val) ∧
        (whole = false → position.val + seg.text.val ≠ x.recv.next.val ∨
          x.recv.next.val = c.recv.edge.val) ∧
        (whole = false → c.recv.next.val ≤ position.val + seg.text.val →
          position.val + seg.text.val < c.recv.edge.val →
          x.recv.next.val < position.val + seg.text.val) ∧
        x.recv.next.val ≤ c.recv.edge.val) ∨
    ∃ (ao : Bool) (tm : conn.Timers) (nxt' : U64) (buf' : ring.Ring B),
      arrive.Conn.take_text iR iM eR eM c seg bytes position =
        ok (true, { c with
          incarnation.ack_owed := ao, changed := true, incarnation.cold_mask := c.cold_mask,
          incarnation.timers := tm,
          incarnation.recv := { c.recv with next := nxt', unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 },
          recv_buffer := buf', early := c.early, incarnation.recv_cold := c.recv_cold }) ∧
      position.val ≤ c.recv.next.val ∧ nxt'.val = position.val + seg.text.val ∧
      nxt'.val < c.recv.edge.val ∧
      FinTextReceiveBytes iR iM eR eM lwB lwE c seg bytes position.val nxt'.val buf' ∧
      TakenTimers c tm := by
  have hroomE : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))) := by
    rw [hroomE]; exact hruns
  have hfin0b : ((seg0.flags &&& arrive.FIN) != 0#u8) = false := by
    rw [hfin0]; exact bne_self_eq_false _
  by_cases hgt : position > c.recv.next
  · -- Ahead of RCV.NXT: held, nothing read of the FIN.
    have hgtv : c.recv.next.val < position.val := hgt
    left
    refine ⟨?_, ?_⟩
    · unfold arrive.Conn.take_text
      rw [hat, htext]
      simp only [hgt, ↓reduceIte]
    · intro whole x run
      obtain ⟨_, _, _, _, hhe, _⟩ :=
        hold_early_total_spec iR iM eR eM lwB lwE c seg.at seg.text bytes position hcms hwfB hearly
          hnext_le hedge_lim hgtv hat_fit
      unfold arrive.Conn.take_text at run
      simp only [hgt, ↓reduceIte, hhe, bind_ok] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
      refine ⟨(fun h => by cases h), fun _ => Or.inl ?_, fun _ _ _ => ?_, hnext_le⟩
      · show position.val + seg.text.val ≠ c.recv.next.val
        omega
      · show c.recv.next.val < position.val + seg.text.val
        omega
  have hle : position.val ≤ c.recv.next.val := by
    have : ¬ (c.recv.next.val < position.val) := hgt; omega
  obtain ⟨diff, hdiff, hdiffv⟩ := sub_ok c.recv.next position hle
  have hskip_v : (UScalar.cast .Usize diff).val = diff.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  set skip := UScalar.cast .Usize diff
  by_cases hsk : skip >= seg.text
  · -- Old text only: an ACK, nothing read of the FIN.
    have hskv : seg.text.val ≤ skip.val := hsk
    have hrunS : ∀ s : arrive.Seg, s.text = seg.text →
        arrive.Conn.take_text iR iM eR eM c s bytes position =
          ok (decide (skip = seg.text), { c with incarnation.ack_owed := true }) := by
      intro s hs
      unfold arrive.Conn.take_text
      rw [hs]
      simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
      change (if skip >= seg.text then _ else _) = _
      simp only [hsk, ↓reduceIte]
      try rfl
    left
    refine ⟨(hrunS seg rfl).trans (hrunS seg0 htext).symm, ?_⟩
    intro whole x run
    rw [hrunS seg rfl] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
    refine ⟨fun h => ?_, fun h => Or.inl ?_, fun h _ _ => ?_, hnext_le⟩
    · have heq : skip = seg.text := of_decide_eq_true h
      have := congrArg UScalar.val heq
      show c.recv.next.val = position.val + seg.text.val
      omega
    · have hne : ¬ skip = seg.text := of_decide_eq_false h
      have hne' : skip.val ≠ seg.text.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      show position.val + seg.text.val ≠ c.recv.next.val
      omega
    · have hne : ¬ skip = seg.text := of_decide_eq_false h
      have hne' : skip.val ≠ seg.text.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      show c.recv.next.val < position.val + seg.text.val
      omega
  -- In-order text: the values `take_text` computes.
  have hsk_lt : skip.val < seg.text.val := by have : ¬ (seg.text.val ≤ skip.val) := hsk; omega
  obtain ⟨win, hwin', hwinv⟩ := receive_window_total iR iM eR eM c
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  obtain ⟨offd, hoffd, hoffdv⟩ := sub_ok seg.text skip (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total (UScalar.cast .U64 offd) win
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB c hwfB
  obtain ⟨i4, hi4, hi4v⟩ := seq_min64_total i2 rm
  have hoffd_u64 : (UScalar.cast .U64 offd).val = offd.val := cast_u64_usize offd
  have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
    slice_len_lt_usize_bits _
  have hcnt_v : (UScalar.cast .Usize i4).val = i4.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  set cnt := UScalar.cast .Usize i4
  have hmaxB := usize_max_ge_slice_len bytes
  obtain ⟨fr, hfr, hfrv⟩ := add_ok seg.at skip (by omega)
  obtain ⟨to_, hto, htov⟩ := add_ok fr cnt (by omega)
  obtain ⟨sl, hsl, hsl_eq, hsl_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := fr, «end» := to_ } bytes
      (by change fr.val ≤ to_.val; omega) (by change to_.val ≤ bytes.length; omega))
  dsimp only at hsl_eq hsl_len
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hcnt_u64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_u64_usize cnt
  obtain ⟨nxt1, hnxt1, hnxt1v⟩ := add_ok c.recv.next (UScalar.cast .U64 cnt) (by rw [u64_max_eq]; omega)
  -- The count: the segment's rest, cut at the window (no larger than the room).
  have hcnt_eq : cnt.val = min offd.val (c.recv.edge.val - c.recv.next.val) := by
    rw [hcnt_v, hi4v, hi2v, hoffd_u64, hwinv, hrmv]; omega
  have hoffd_eq : offd.val = position.val + seg.text.val - c.recv.next.val := by
    rw [hoffdv, hskip_v, hdiffv]; omega
  have hnxt1_eq : nxt1.val = c.recv.next.val + cnt.val := by rw [hnxt1v, hcnt_u64]
  -- The step after the count, with the FIN bit `f` as the code reads it.
  have hinner : ∀ (f : U8) (ao1 : Bool) (cm1 : U8) (nxt' : U64) (buf' : ring.Ring B)
      (early' : assemble.Runs E),
      (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has f arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := ao1, incarnation.cold_mask := cm1, incarnation.recv.next := nxt', recv_buffer := buf', early := early' }, cnt) →
      ∀ s : arrive.Seg, s.at = seg.at → s.text = seg.text → s.flags = f →
      ∃ ao2 tm2,
        arrive.Conn.take_text iR iM eR eM c s bytes position =
          ok (decide (cnt = offd), { c with
            incarnation.ack_owed := ao2, changed := true, incarnation.cold_mask := cm1,
            incarnation.timers := tm2,
            incarnation.recv := { c.recv with next := nxt', unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 },
            recv_buffer := buf', early := early', incarnation.recv_cold := c.recv_cold }) ∧
        TakenTimers c tm2 := by
    intro f ao1 cm1 nxt' buf' early' hmid_ok s hsat hstext hsf
    let c1 : conn.Conn B E := { c with
      incarnation.ack_owed := ao1, changed := true, incarnation.cold_mask := cm1,
      incarnation.recv.next := nxt', recv_buffer := buf', early := early' }
    obtain ⟨ao2, tm2, htt, t1, t2, t3, t4, t5, -⟩ := text_taken_total_spec iR iM eR eM c1
    refine ⟨ao2, tm2, ?_, ⟨t1, t2, t3, t4, t5⟩⟩
    unfold arrive.Conn.take_text
    rw [hsat, hstext, hsf]
    simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
    dsimp only [skip] at hsk hoffd hfr
    dsimp only [cnt] at hmid_ok
    simp only [hsk, ↓reduceIte, hwin', bind_ok, hoffd, lift, hi2, hrm, hi4, hfr]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hmid_ok)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    rw [htt, bind_ok]
  by_cases he0 : c.early.len = 0#usize
  · -- No held text: written in order, nothing read of the FIN.
    obtain ⟨buf', hwr, _, _, _, _, _, _⟩ :=
      ring_write_total_spec iR iM lwB c.recv_buffer sl hwfB (by omega)
    have hsl_eq : sl.len = cnt := UScalar.eq_of_val_eq (by rw [Slice.len_val, hsl_len]; omega)
    have hmid : ∀ f : U8, (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has f arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := c.ack_owed, incarnation.cold_mask := c.cold_mask, incarnation.recv.next := nxt1, recv_buffer := buf', early := c.early }, cnt) := by
      intro f
      simp only [he0, ↓reduceIte, hto, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwr, hsl_eq, lift, hnxt1,
        uncurry_apply_pair]
    obtain ⟨ao2, tm2, hrunS, -⟩ := hinner seg.flags _ _ _ _ _ (hmid seg.flags) seg rfl rfl rfl
    left
    refine ⟨?_, ?_⟩
    · -- Both runs read the same: the branch without held text reads no FIN.
      unfold arrive.Conn.take_text
      rw [hat, htext]
      simp only [he0, ↓reduceIte]
    · intro whole x run
      rw [hrunS] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
      refine ⟨fun h => ?_, fun h => Or.inl ?_, fun h _ _ => ?_, ?_⟩
      · have heq := congrArg UScalar.val (of_decide_eq_true h)
        show nxt1.val = position.val + seg.text.val
        omega
      · have hne : ¬ cnt = offd := of_decide_eq_false h
        have hne' : cnt.val ≠ offd.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        show position.val + seg.text.val ≠ nxt1.val
        omega
      · have hne : ¬ cnt = offd := of_decide_eq_false h
        have hne' : cnt.val ≠ offd.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        show nxt1.val < position.val + seg.text.val
        omega
      · show nxt1.val ≤ c.recv.edge.val
        omega
  -- Held text: the FIN bit decides whether the held runs are joined.
  have hcap_win : cnt.val ≤ c.recv.edge.val - c.recv.next.val := by omega
  obtain ⟨buf1, hwu, _, hln1, hcp1, hwf1, _⟩ :=
    write_uncovered_total_spec iR iM eR eM lwB lwE c c.recv.next sl hwfB hearly.len_le
      (Nat.le_refl _) (by omega) (by omega)
  obtain ⟨buf2, hext, hst2, _, hln2, hwf2⟩ :=
    ring_extend_total_spec iR iM lwB buf1 cnt hwf1 (by rw [hcp1, hln1]; omega)
  by_cases hhere : cnt = offd ∧ nxt1 < c.recv.edge
  · -- `fin_here`: the FIN segment is taken whole, nothing joined.
    have hjoin : (((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge) := by
      rw [hb]; simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; exact hhere
    have hmid : (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has seg.flags arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := c.ack_owed, incarnation.cold_mask := c.cold_mask, incarnation.recv.next := nxt1, recv_buffer := buf2, early := c.early }, cnt) := by
      rw [TcpLayerArrive.take_text_cap_nokept iR iM eR eM c cnt hcap_win hnk]
      simp only [he0, ↓reduceIte, hto, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
        hnxt1, arrive_has_spec, hjoin]
    obtain ⟨ao2, tm2, hrunS, htm⟩ := hinner seg.flags _ _ _ _ _ hmid seg rfl rfl rfl
    have textEnd : nxt1.val = position.val + seg.text.val := by
      have := congrArg UScalar.val hhere.1
      omega
    right
    refine ⟨ao2, tm2, nxt1, buf2, ?_, hle, textEnd, hhere.2, ?_, htm⟩
    · rw [hrunS]
      have : decide (cnt = offd) = true := decide_eq_true hhere.1
      rw [this]
    · exact finTextReceiveBytes_of_write iR iM eR eM lwB lwE c seg bytes
        position.val nxt1.val sl fr to_ cnt buf1 buf2 hwfB hruns (hcap_win.trans hwin)
        hedge_lim (Nat.le_of_lt hhere.2) (by rw [hsl_len, htov, Nat.add_sub_cancel_left])
        hnxt1_eq hle textEnd (by rw [hfrv, hskip_v, hdiffv]) htov
        (by omega) hsl_eq hwu hext
  · -- Not `fin_here`: both segments join the held runs.
    clear hsl_eq
    let c_mid : conn.Conn B E := { c with incarnation.recv.next := nxt1, recv_buffer := buf2 }
    have hcms_mid : ColdMaskSound c_mid := by constructor <;> [exact hcms.1; exact hcms.2]
    have hhi_eq : min c.recv.edge.val (nxt1.val + ((lwB.view buf2.storage).length - buf2.len.val)) =
        min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) := by
      rw [hst2, hcp1, hln2, hln1]; omega
    obtain ⟨cm', nxt', buf', early', hje, hge', hle', _⟩ :=
      join_early_held_total_spec iR iM eR eM lwB lwE c_mid c.recv.next.val hcms_mid hwf2
        (by change TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val _; rw [hhi_eq]; exact hearly)
        (by change c.recv.next.val ≤ nxt1.val; omega)
        (by change nxt1.val ≤ c.recv.edge.val; omega)
        (by
          change ¬ (nxt1.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
          change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
            c.recv_cold.early_fin.val < c.recv.edge.val) at hnk
          omega)
    dsimp only [c_mid] at hge' hle'
    change nxt1.val ≤ nxt'.val at hge'
    have hle'' : nxt'.val ≤ c.recv.edge.val := (Nat.le_min.mp hle').1
    have hmid : ∀ f : U8,
        ¬ ((((f &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)) = true →
        (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has f arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := true, incarnation.cold_mask := cm', incarnation.recv.next := nxt', recv_buffer := buf', early := early' }, cnt) := by
      intro f hskip_join
      rw [TcpLayerArrive.take_text_cap_nokept iR iM eR eM c cnt hcap_win hnk]
      simp only [he0, ↓reduceIte, hto, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
        hnxt1, arrive_has_spec, hskip_join, Bool.false_eq_true, hje, c_mid]
    have hnot : ¬ ((((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)) = true := by
      rw [hb]; simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; exact hhere
    have hnot0 : ¬ ((((seg0.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)) = true := by
      rw [hfin0b]; simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true]
    obtain ⟨ao2, tm2, hrunS, -⟩ := hinner seg.flags _ _ _ _ _ (hmid seg.flags hnot) seg rfl rfl rfl
    left
    refine ⟨?_, ?_⟩
    · unfold arrive.Conn.take_text
      rw [hat, htext]
      simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
      dsimp only [skip] at hsk hoffd hfr
      simp only [hsk, ↓reduceIte, hwin', bind_ok, hoffd, lift, hi2, hrm, hi4, hfr]
      have hL := hmid seg.flags hnot
      have hR := hmid seg0.flags hnot0
      dsimp only [cnt] at hL hR
      refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hL)).trans ?_
      exact (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hR)).symm
    · intro whole x run
      rw [hrunS] at run
      simp only [Result.ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      -- Not `fin_here` for the FIN segment: the whole segment did not end below the edge.
      have hedge_hit : cnt = offd → c.recv.edge.val ≤ nxt1.val := by
        intro hc
        by_contra hlt
        exact hhere ⟨hc, by change nxt1.val < c.recv.edge.val; omega⟩
      refine ⟨fun h => ?_, fun h => Or.inr ?_, fun h _ hlt => ?_, hle''⟩
      · have hc : cnt = offd := of_decide_eq_true h
        have e1 := congrArg UScalar.val hc
        have e2 := hedge_hit hc
        clear h hc hedge_hit hhere hnot hnot0 hrunS hmid hinner
        show nxt'.val = position.val + seg.text.val
        omega
      · have hne : ¬ cnt = offd := of_decide_eq_false h
        have hne' : cnt.val ≠ offd.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        clear h hne hedge_hit hhere hnot hnot0 hrunS hmid hinner
        show nxt'.val = c.recv.edge.val
        have hmin : cnt.val = c.recv.edge.val - c.recv.next.val := by
          rw [hcnt_eq] at hne' ⊢
          rcases Nat.le_total offd.val (c.recv.edge.val - c.recv.next.val) with hle0 | hle0
          · exact absurd (Nat.min_eq_left hle0) hne'
          · exact Nat.min_eq_right hle0
        refine Nat.le_antisymm hle'' ?_
        calc c.recv.edge.val = c.recv.next.val + cnt.val := by
              rw [hmin]; exact (Nat.add_sub_cancel' hnext_le).symm
          _ = nxt1.val := hnxt1_eq.symm
          _ ≤ nxt'.val := hge'
      · -- A FIN segment not taken whole cut by the edge: its FIN is at or past the edge.
        have hne : ¬ cnt = offd := of_decide_eq_false h
        have hne' : cnt.val ≠ offd.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        exact (cut_at_edge_absurd hcnt_eq hne' hoffd_eq hlt hnext_le).elim

/-- The cap at a FIN kept beyond RCV.NXT leaves a count at or below the
room up to it as it was (`take_text_cap_nokept` with the kept FIN's room). -/
theorem take_text_cap_le {α : Type} (c : conn.Conn B E) (cnt : Usize)
    (hcap : c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val →
      cnt.val ≤ c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val)
    (K : Usize → Result α) :
    (do
      let i5 ← lift (UScalar.cast .U64 cnt)
      let i6 ← arrive.Conn.fin_room iR iM eR eM c
      let i7 ← seq.min64 i5 i6
      let count1 ← lift (UScalar.cast .Usize i7)
      K count1) = K cnt := by
  obtain ⟨fr, hfr, hfrv⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
  have hfr_ge : cnt.val ≤ fr.val := by
    have := TcpLayerArrive.usize_lt cnt
    rw [hfrv]; split
    · rename_i h; exact hcap h
    · omega
  have hcnt64 : (UScalar.cast .U64 cnt).val = cnt.val := TcpLayerArrive.cast_usize_u64 cnt
  obtain ⟨m, hm⟩ : ∃ m, seq.min64 (UScalar.cast .U64 cnt) fr = ok m := by
    unfold seq.min64; split <;> exact ⟨_, rfl⟩
  have hmv := TcpLayerArrive.min64_val _ _ _ hm
  have hmc : UScalar.cast .Usize m = cnt := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hmv, hcnt64, Nat.min_eq_left hfr_ge]
    exact Nat.mod_eq_of_lt (by simpa using cnt.hBounds)
  simp only [lift, bind_ok, hfr, hm, hmc]

/-- **In-order new text with a FIN on a row keeping the peer's FIN** at
`kf` beyond RCV.NXT (`KeptFin`, held text present). The cap at the kept FIN
(`fin_room`, arrive.rs `take_text`) decides: a segment ending at or before
`kf` is taken whole below the edge (`fin_here`, nothing joined), RCV.NXT at
its end; one ending past `kf` is cut at `kf`, never `fin_here`, so
`take_text` reads it as the same segment without its FIN (`seg0`). -/
theorem take_text_kept_fin_split (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg seg0 : arrive.Seg) (bytes : Slice U8) (position : U64)
    (hat : seg0.at = seg.at) (htext : seg0.text = seg.text)
    (hfin0 : (seg0.flags &&& arrive.FIN) = 0#u8)
    (hb : ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (hwfB : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hkept : TcpLayerArrive.KeptFin c) (hne0 : ¬ c.early.len = 0#usize)
    (hle : position.val ≤ c.recv.next.val)
    (hnew : c.recv.next.val < position.val + seg.text.val) :
    (position.val + seg.text.val ≤ c.recv_cold.early_fin.val →
      ∃ x : conn.Conn B E,
        arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (true, x) ∧
        x.recv.next.val = position.val + seg.text.val ∧ x.recv.edge = c.recv.edge ∧
        x.recv.fin = c.recv.fin ∧ x.state = c.state) ∧
    (c.recv_cold.early_fin.val < position.val + seg.text.val →
      arrive.Conn.take_text iR iM eR eM c seg bytes position =
        arrive.Conn.take_text iR iM eR eM c seg0 bytes position) := by
  have hroomE : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))) := by
    rw [hroomE]; exact hruns
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  have hgt : ¬ position > c.recv.next := by
    change ¬ c.recv.next.val < position.val; omega
  have hskip_usize : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits := by
    have := seg.text.hBounds
    omega
  obtain ⟨diff, hdiff, hdiffv⟩ := sub_ok c.recv.next position hle
  have hskip_v : (UScalar.cast .Usize diff).val = diff.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  set skip := UScalar.cast .Usize diff
  have hsk : ¬ skip >= seg.text := by
    change ¬ seg.text.val ≤ skip.val
    rw [hskip_v, hdiffv]; omega
  -- In-order text: the values `take_text` computes.
  have hsk_lt : skip.val < seg.text.val := by have : ¬ (seg.text.val ≤ skip.val) := hsk; omega
  obtain ⟨win, hwin', hwinv⟩ := receive_window_total iR iM eR eM c
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  obtain ⟨offd, hoffd, hoffdv⟩ := sub_ok seg.text skip (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total (UScalar.cast .U64 offd) win
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB c hwfB
  obtain ⟨i4, hi4, hi4v⟩ := seq_min64_total i2 rm
  have hoffd_u64 : (UScalar.cast .U64 offd).val = offd.val := cast_u64_usize offd
  have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
    slice_len_lt_usize_bits _
  have hcnt_v : (UScalar.cast .Usize i4).val = i4.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  set cnt := UScalar.cast .Usize i4
  have hmaxB := usize_max_ge_slice_len bytes
  obtain ⟨fr, hfr, hfrv⟩ := add_ok seg.at skip (by omega)
  obtain ⟨to_, hto, htov⟩ := add_ok fr cnt (by omega)
  obtain ⟨sl, hsl, -, hsl_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := fr, «end» := to_ } bytes
      (by change fr.val ≤ to_.val; omega) (by change to_.val ≤ bytes.length; omega))
  dsimp only at hsl_len
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hcnt_u64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_u64_usize cnt
  obtain ⟨nxt1, hnxt1, hnxt1v⟩ := add_ok c.recv.next (UScalar.cast .U64 cnt) (by rw [u64_max_eq]; omega)
  -- The count: the segment's rest, cut at the window (no larger than the room).
  have hcnt_eq : cnt.val = min offd.val (c.recv.edge.val - c.recv.next.val) := by
    rw [hcnt_v, hi4v, hi2v, hoffd_u64, hwinv, hrmv]; omega
  have hoffd_eq : offd.val = position.val + seg.text.val - c.recv.next.val := by
    rw [hoffdv, hskip_v, hdiffv]; omega
  have hnxt1_eq : nxt1.val = c.recv.next.val + cnt.val := by rw [hnxt1v, hcnt_u64]
  -- The step after the count, with the FIN bit `f` as the code reads it.
  have hinner : ∀ (f : U8) (ao1 : Bool) (cm1 : U8) (nxt' : U64) (buf' : ring.Ring B)
      (early' : assemble.Runs E),
      (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has f arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := ao1, incarnation.cold_mask := cm1, incarnation.recv.next := nxt', recv_buffer := buf', early := early' }, cnt) →
      ∀ s : arrive.Seg, s.at = seg.at → s.text = seg.text → s.flags = f →
      ∃ ao2 tm2,
        arrive.Conn.take_text iR iM eR eM c s bytes position =
          ok (decide (cnt = offd), { c with
            incarnation.ack_owed := ao2, changed := true, incarnation.cold_mask := cm1,
            incarnation.timers := tm2,
            incarnation.recv := { c.recv with next := nxt', unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 },
            recv_buffer := buf', early := early', incarnation.recv_cold := c.recv_cold }) ∧
        TakenTimers c tm2 := by
    intro f ao1 cm1 nxt' buf' early' hmid_ok s hsat hstext hsf
    let c1 : conn.Conn B E := { c with
      incarnation.ack_owed := ao1, changed := true, incarnation.cold_mask := cm1,
      incarnation.recv.next := nxt', recv_buffer := buf', early := early' }
    obtain ⟨ao2, tm2, htt, t1, t2, t3, t4, t5, -⟩ := text_taken_total_spec iR iM eR eM c1
    refine ⟨ao2, tm2, ?_, ⟨t1, t2, t3, t4, t5⟩⟩
    unfold arrive.Conn.take_text
    rw [hsat, hstext, hsf]
    simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
    dsimp only [skip] at hsk hoffd hfr
    dsimp only [cnt] at hmid_ok
    simp only [hsk, ↓reduceIte, hwin', bind_ok, hoffd, lift, hi2, hrm, hi4, hfr]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hmid_ok)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    rw [htt, bind_ok]
  have hcap_win : cnt.val ≤ c.recv.edge.val - c.recv.next.val := by omega
  -- The kept FIN's room and the count cut at it.
  obtain ⟨frm, hfrm, hfrmv⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
  change frm.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
    c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at hfrmv
  rw [ite_eq_left_of_eq_true _ _ (eq_true hkf1)] at hfrmv
  refine ⟨fun hwithin => ?_, fun hpast => ?_⟩
  · -- At or before the kept FIN: the count is the whole rest, `fin_here`.
    have hcapfin : c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val →
        cnt.val ≤ c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val := by
      intro _
      change cnt.val ≤ c.recv_cold.early_fin.val - c.recv.next.val
      omega
    obtain ⟨buf1, hwu, _, hln1, hcp1, hwf1, _⟩ :=
      write_uncovered_total_spec iR iM eR eM lwB lwE c c.recv.next sl hwfB hearly.len_le
        (Nat.le_refl _) (by omega) (by omega)
    obtain ⟨buf2, hext, -, -, -, -⟩ :=
      ring_extend_total_spec iR iM lwB buf1 cnt hwf1 (by rw [hcp1, hln1]; omega)
    have hhere : cnt = offd ∧ nxt1 < c.recv.edge :=
      ⟨UScalar.eq_of_val_eq (by omega), by change nxt1.val < c.recv.edge.val; omega⟩
    have hjoin : (((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge) := by
      rw [hb]; simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; exact hhere
    have hmid : (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has seg.flags arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := c.ack_owed, incarnation.cold_mask := c.cold_mask, incarnation.recv.next := nxt1, recv_buffer := buf2, early := c.early }, cnt) := by
      rw [take_text_cap_le iR iM eR eM c cnt hcapfin]
      simp only [hne0, ↓reduceIte, hto, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
        hnxt1, arrive_has_spec, hjoin]
    obtain ⟨ao2, tm2, hrunS, -⟩ := hinner seg.flags _ _ _ _ _ hmid seg rfl rfl rfl
    have hdec : decide (cnt = offd) = true := decide_eq_true hhere.1
    rw [hdec] at hrunS
    exact ⟨_, hrunS, by show nxt1.val = _; omega, rfl, rfl, rfl⟩
  · -- Past the kept FIN: cut at it, never `fin_here`; the FIN bit is not read.
    obtain ⟨m, hm, hmv⟩ := seq_min64_total (UScalar.cast .U64 (UScalar.cast .Usize i4)) frm
    have hcnt64 : (UScalar.cast .U64 (UScalar.cast .Usize i4)).val = cnt.val := cast_u64_usize cnt
    have hmle : m.val ≤ Usize.max := by
      rw [hmv, hcnt64]; have := TcpLayerArrive.usize_lt cnt; rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> simp only [Usize.numBits, h] at * <;> omega
    have hmc : (UScalar.cast .Usize m).val = m.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := hmle; rw [Usize.max_def] at this; omega)
    have hcne : ¬ (UScalar.cast .Usize m = offd) := by
      intro heq
      have := congrArg UScalar.val heq
      rw [hmc, hmv, hcnt64, hfrmv] at this
      omega
    unfold arrive.Conn.take_text
    rw [hat, htext]
    simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
    dsimp only [skip] at hsk hoffd hfr
    simp only [hsk, ↓reduceIte, hwin', bind_ok, hoffd, lift, hi2, hrm, hi4, hfr, hne0, hfrm, hm,
      arrive_has_spec, hcne, decide_false, Bool.and_false, Bool.false_and, hfin0,
      bne_self_eq_false, Bool.false_eq_true]

/-- FIN retains the sender, clock and RTT. Entering TIME-WAIT clears the timers. -/
theorem arrive_fin_open_timer_frame (c final : conn.Conn B E)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (fresh : c.recv.fin = false) (bounded : c.recv.next.val < seq.LIMIT.val)
    (called : arrive.Conn.arrive_fin iR iM eR eM c = ok final) :
    final.send = c.send ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) := by
  obtain ⟨actual, run, _, completed⟩ := arrive_fin_spec iR iM eR eM c bounded
  rw [called] at run
  rw [Result.ok.injEq] at run
  obtain rfl := run
  obtain ⟨next, nextValue, mask, deferred, sound, established, wait1, wait2, other⟩ := completed fresh
  rcases state with state | state | state
  · obtain ⟨off, on⟩ := established state
    cases idle : c.idle with
    | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | On =>
      obtain ⟨timer, wake, same, _, _⟩ := on idle
      exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
  · obtain ⟨unsent, sent⟩ := wait1 state
    cases fin : c.send.fin with
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl fin)
      cases idle : c.idle with
      | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
      | On =>
        obtain ⟨timer, wake, same, _, _⟩ := on idle
        exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr fin)
      cases idle : c.idle with
      | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
      | On =>
        obtain ⟨timer, wake, same, _, _⟩ := on idle
        exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | Sent position =>
      obtain ⟨acked, pending⟩ := sent position fin
      by_cases done : c.send.una.val > position.val
      · obtain ⟨timers, same, retransmit, _, clear, _⟩ := acked done
        exact ⟨by rw [same], Or.inr (by rw [same]; exact clear),
          by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩
      · obtain ⟨off, on⟩ := pending done
        cases idle : c.idle with
        | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
        | On =>
          obtain ⟨timer, wake, same, _, _⟩ := on idle
          exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
  · obtain ⟨timers, same, retransmit, _, clear, _⟩ := wait2 state
    exact ⟨by rw [same], Or.inr (by rw [same]; exact clear),
          by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩

/-- The row `x` is `c` with only what `arrive_text` writes on a row that takes
text, a FIN included, changed: `TextFrame`'s fields, the peer's FIN taken, the
state, the keep-alive and user-timeout deadlines and the TIME-WAIT flag
(`arrive_fin`). Everything else (the send side, the generation, the
agreement, the clock, the ends, the settings, the RTT and retransmission
state, the ECN state) is `c`'s. -/
def TailFrame (c x : conn.Conn B E) : Prop :=
  x = { c with
    incarnation.ack_owed := x.ack_owed
    changed := x.changed
    incarnation.cold_mask := x.cold_mask
    incarnation.timers := x.timers
    reports := x.reports
    incarnation.recv_cold := x.recv_cold
    incarnation.recv := { c.recv with
      next := x.recv.next
      urgent := x.recv.urgent
      unacknowledged := x.recv.unacknowledged
      fin := x.recv.fin }
    recv_buffer := x.recv_buffer
    early := x.early
    incarnation.state := x.state
    incarnation.keep_alive_at := x.keep_alive_at
    incarnation.user_timeout_at := x.user_timeout_at
    incarnation.tw_at_far := x.tw_at_far }

theorem tailFrame_refl (c : conn.Conn B E) : TailFrame c c := rfl

theorem tailFrame_trans {a b c : conn.Conn B E} (h1 : TailFrame a b) (h2 : TailFrame b c) :
    TailFrame a c := by
  unfold TailFrame at h1 h2 ⊢
  conv_lhs => rw [h2]
  conv_lhs => rw [h1]

/-- **`arrive_fin` changes only `TailFrame`'s fields**, from ESTABLISHED,
FIN-WAIT-1 or FIN-WAIT-2 with RCV.NXT below the limit, whatever the peer's FIN
and ours (`TcpLayerTopCloseArriveSpec.arrive_fin_spec`): the cold mask,
RCV.NXT, the FIN taken, the held runs, the state, the ACK and changed bits,
the timers, the keep-alive and user-timeout deadlines and the TIME-WAIT flag. -/
theorem arrive_fin_tailFrame {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) : TailFrame x c6 := by
  obtain ⟨c', run', again, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  cases hf : x.recv.fin
  · obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hf
    rcases hst with hE | hW | h2
    · obtain ⟨off, on⟩ := est hE
      cases idle : x.idle
      · rw [off idle]; rfl
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]; rfl
    · obtain ⟨unsent, sent⟩ := wait1 hW
      cases hxf : x.send.fin with
      | Sent at' =>
        obtain ⟨acked, pending⟩ := sent at' hxf
        by_cases done : x.send.una.val > at'.val
        · obtain ⟨_, e, -⟩ := acked done
          rw [e]; rfl
        · obtain ⟨off, on⟩ := pending done
          cases idle : x.idle
          · rw [off idle]; rfl
          · obtain ⟨_, _, e, -⟩ := on idle
            rw [e]; rfl
      | None =>
        obtain ⟨off, on⟩ := unsent (Or.inl hxf)
        cases idle : x.idle
        · rw [off idle]; rfl
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; rfl
      | Queued =>
        obtain ⟨off, on⟩ := unsent (Or.inr hxf)
        cases idle : x.idle
        · rw [off idle]; rfl
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; rfl
    · obtain ⟨_, e, -⟩ := wait2 h2
      rw [e]; rfl
  · have hntw : x.incarnation.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> (change x.incarnation.state = _ at h; rw [h]; intro h'; cases h')
    rw [(again hf).2 hntw]; rfl

/-- **The state `arrive_text` leaves on an open row** (RFC 9293 section
3.10.7.4, eighth check): the row's state, or, on the peer's FIN taken in
order, CLOSE-WAIT from ESTABLISHED ("Enter the CLOSE-WAIT state"), CLOSING
from FIN-WAIT-1 with our FIN not acknowledged, TIME-WAIT from FIN-WAIT-1 with
our FIN acknowledged ("If our FIN has been ACKed ... enter TIME-WAIT"), and
TIME-WAIT from FIN-WAIT-2 ("Enter the TIME-WAIT state"). -/
def OpenTailState (a b : conn.Conn B E) : Prop :=
  b.state = a.state ∨
  (a.state = .Established ∧ b.state = .CloseWait) ∨
  (a.state = .FinWait1 ∧ b.state = .Closing) ∨
  (a.state = .FinWait1 ∧ b.state = .TimeWait ∧
    ∃ at' : U64, a.send.fin = .Sent at' ∧ at'.val < a.send.una.val) ∨
  (a.state = .FinWait2 ∧ b.state = .TimeWait)

/-- **`arrive_fin` from ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2** leaves one of
`OpenTailState`'s states (`TcpLayerTopCloseArriveSpec.arrive_fin_spec`, the
arms of `arrive_fin_tailFrame`). -/
theorem arrive_fin_open_state {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) : OpenTailState x c6 := by
  obtain ⟨c', run', again, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  cases hf : x.recv.fin
  · obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hf
    rcases hst with hE | hW | h2
    · obtain ⟨off, on⟩ := est hE
      cases idle : x.idle
      · rw [off idle]; exact Or.inr (Or.inl ⟨hE, rfl⟩)
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]; exact Or.inr (Or.inl ⟨hE, rfl⟩)
    · obtain ⟨unsent, sent⟩ := wait1 hW
      cases hxf : x.send.fin with
      | Sent at' =>
        obtain ⟨acked, pending⟩ := sent at' hxf
        by_cases done : x.send.una.val > at'.val
        · obtain ⟨_, e, -⟩ := acked done
          rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hW, rfl, at', hxf, done⟩)))
        · obtain ⟨off, on⟩ := pending done
          cases idle : x.idle
          · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
          · obtain ⟨_, _, e, -⟩ := on idle
            rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
      | None =>
        obtain ⟨off, on⟩ := unsent (Or.inl hxf)
        cases idle : x.idle
        · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
      | Queued =>
        obtain ⟨off, on⟩ := unsent (Or.inr hxf)
        cases idle : x.idle
        · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
    · obtain ⟨_, e, -⟩ := wait2 h2
      rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, rfl⟩)))
  · have hntw : x.incarnation.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> (change x.incarnation.state = _ at h; rw [h]; intro h'; cases h')
    rw [(again hf).2 hntw]; exact Or.inl rfl

#print axioms arrive_fin_open_state

/-- A row with the state and the send side of `a` stands in for `a` in
`OpenTailState`. -/
theorem openTailState_of_same {a x b : conn.Conn B E} (h : OpenTailState x b)
    (hs : x.state = a.state) (hsend : x.send = a.send) : OpenTailState a b := by
  rcases h with e | ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e, at', hf, hlt⟩ | ⟨h1, e⟩
  · exact Or.inl (e.trans hs)
  · exact Or.inr (Or.inl ⟨hs.symm.trans h1, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hs.symm.trans h1, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs.symm.trans h1, e, at', (by rw [← hsend]; exact hf), (by rw [← hsend]; exact hlt)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs.symm.trans h1, e⟩)))

/-- What `TailFrame` keeps: the receive edge, the send side, the clock and the
RTT estimator. -/
theorem tailFrame_facts {c d : conn.Conn B E} (h : TailFrame c d) :
    d.recv.edge = c.recv.edge ∧ d.send = c.send ∧ d.now = c.now ∧ d.rtt = c.rtt :=
  ⟨by rw [h], by rw [h], by rw [h], by rw [h]⟩

/-- A row in the state of `b` stands in for `b` in `OpenTailState`. -/
theorem openTailState_restate {a b b' : conn.Conn B E} (h : OpenTailState a b)
    (hs : b'.state = b.state) : OpenTailState a b' := by
  unfold OpenTailState at h ⊢
  rw [hs]
  exact h

/-- **One step of the text stage on a row that takes text** (`arrive_text`
and its parts on ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2 rows, RFC 9293
section 3.10.7.4, seventh and eighth checks): only `TailFrame`'s fields
change; the state moves only as `OpenTailState` allows; the retransmission
timer is kept, or off in TIME-WAIT; the state and the receive FIN bit are
kept, or the peer's FIN is taken with its ACK owed and the state left; an
owed ACK stays owed; the cold summary is sound; RCV.NXT is at most the old
receive edge. -/
structure OpenTextStep (c d : conn.Conn B E) : Prop where
  frame : TailFrame c d
  state : OpenTailState c d
  timer : d.timers.retransmit = c.timers.retransmit ∨
    (d.state = .TimeWait ∧ d.timers.retransmit = seq.FAR)
  fin : (d.state = c.state ∧ d.recv.fin = c.recv.fin) ∨
    (d.recv.fin = true ∧ d.ack_owed = true ∧ d.state ≠ c.state)
  owed : c.ack_owed = true → d.ack_owed = true
  sound : ColdMaskSound d
  next : d.recv.next.val ≤ c.recv.edge.val

/-- **A step of the text stage that keeps the state** (`note_urgent`,
`hold_early`, in-order text before a held FIN, `text_taken`, `hold_fin`): an
`OpenTextStep` with the state, the receive FIN bit and the retransmission
timer kept. -/
structure KeepTextStep (c d : conn.Conn B E) : Prop where
  frame : TailFrame c d
  state : d.state = c.state
  fin : d.recv.fin = c.recv.fin
  timer : d.timers.retransmit = c.timers.retransmit
  owed : c.ack_owed = true → d.ack_owed = true
  sound : ColdMaskSound d
  next : d.recv.next.val ≤ c.recv.edge.val

theorem KeepTextStep.trans {a b c : conn.Conn B E} (h1 : KeepTextStep a b)
    (h2 : KeepTextStep b c) : KeepTextStep a c :=
  ⟨tailFrame_trans h1.frame h2.frame, h2.state.trans h1.state, h2.fin.trans h1.fin,
    h2.timer.trans h1.timer, fun h => h2.owed (h1.owed h), h2.sound,
    by rw [← (tailFrame_facts h1.frame).1]; exact h2.next⟩

theorem openTextStep_of_keep {c d : conn.Conn B E} (h : KeepTextStep c d) : OpenTextStep c d :=
  ⟨h.frame, Or.inl h.state, Or.inl h.timer, Or.inl ⟨h.state, h.fin⟩, h.owed, h.sound, h.next⟩

/-- An `OpenTextStep` that kept the state and the receive FIN bit from an
ESTABLISHED / FIN-WAIT row kept its timer too. -/
theorem OpenTextStep.toKeep {c d : conn.Conn B E} (h : OpenTextStep c d)
    (hs : d.state = c.state) (hf : d.recv.fin = c.recv.fin) (hc : c.state ≠ .TimeWait) :
    KeepTextStep c d := by
  refine ⟨h.frame, hs, hf, ?_, h.owed, h.sound, h.next⟩
  rcases h.timer with t | ⟨tw, -⟩
  · exact t
  · exact absurd (hs.symm.trans tw) hc

theorem OpenTextStep.keep {a b c : conn.Conn B E} (h1 : OpenTextStep a b)
    (h2 : KeepTextStep b c) : OpenTextStep a c := by
  refine ⟨tailFrame_trans h1.frame h2.frame, openTailState_restate h1.state h2.state, ?_, ?_,
    fun h => h2.owed (h1.owed h), h2.sound, by rw [← (tailFrame_facts h1.frame).1]; exact h2.next⟩
  · rw [h2.timer, h2.state]
    exact h1.timer
  · rw [h2.state, h2.fin]
    rcases h1.fin with ⟨e, f⟩ | ⟨f, o, ne⟩
    · exact Or.inl ⟨e, f⟩
    · exact Or.inr ⟨f, h2.owed o, ne⟩

theorem KeepTextStep.then_open {a b c : conn.Conn B E} (h1 : KeepTextStep a b)
    (h2 : OpenTextStep b c) : OpenTextStep a c := by
  refine ⟨tailFrame_trans h1.frame h2.frame,
    openTailState_of_same h2.state h1.state (tailFrame_facts h1.frame).2.1, ?_, ?_,
    fun h => h2.owed (h1.owed h), h2.sound, by rw [← (tailFrame_facts h1.frame).1]; exact h2.next⟩
  · rw [← h1.timer]
    exact h2.timer
  · rw [← h1.state, ← h1.fin]
    exact h2.fin

/-- **`arrive_fin` on a row that has not taken the peer's FIN** (ESTABLISHED,
FIN-WAIT-1, FIN-WAIT-2; RFC 9293 section 3.10.7.4, eighth check): it takes the
FIN (`recv.fin`), owes its ACK, and leaves the state for CLOSE-WAIT, CLOSING or
TIME-WAIT (`arrive_fin_spec`). -/
theorem arrive_fin_fresh {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) :
    c6.recv.fin = true ∧ c6.ack_owed = true ∧ c6.state ≠ x.state := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  have hc : c6 = c' := TcpLayerArrive.ok_inj run'
  rw [hc]
  obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hfresh
  rcases hst with hE | hW | h2
  · rw [hE]
    cases idle : x.idle
    · rw [(est hE).1 idle]
      exact ⟨rfl, rfl, by show conn.State.CloseWait ≠ conn.State.Established; intro h; cases h⟩
    · obtain ⟨_, _, e, -⟩ := (est hE).2 idle
      rw [e]
      exact ⟨rfl, rfl, by show conn.State.CloseWait ≠ conn.State.Established; intro h; cases h⟩
  · rw [hW]
    have closing : ∀ (h : x.send.fin = .None ∨ x.send.fin = .Queued),
        c'.recv.fin = true ∧ c'.ack_owed = true ∧ c'.state ≠ .FinWait1 := by
      intro h
      cases idle : x.idle
      · rw [((wait1 hW).1 h).1 idle]
        exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
      · obtain ⟨_, _, e, -⟩ := ((wait1 hW).1 h).2 idle
        rw [e]
        exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
    cases hf : x.send.fin with
    | None => exact closing (Or.inl hf)
    | Queued => exact closing (Or.inr hf)
    | Sent at' =>
      by_cases hu : x.send.una.val > at'.val
      · obtain ⟨tm, e, -⟩ := ((wait1 hW).2 at' hf).1 hu
        rw [e]
        exact ⟨rfl, rfl, by show conn.State.TimeWait ≠ conn.State.FinWait1; intro h; cases h⟩
      · cases idle : x.idle
        · rw [(((wait1 hW).2 at' hf).2 hu).1 idle]
          exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
        · obtain ⟨_, _, e, -⟩ := (((wait1 hW).2 at' hf).2 hu).2 idle
          rw [e]
          exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
  · obtain ⟨tm, e, -⟩ := wait2 h2
    rw [h2, e]
    exact ⟨rfl, rfl, by show conn.State.TimeWait ≠ conn.State.FinWait2; intro h; cases h⟩

/-- **`arrive_fin` keeps the cold summary sound** on a row that has not taken
the peer's FIN: the summary refreshed over the cleared runs
(`arrive_fin_spec`), the state moved between synchronized states (the
summary reads the state only to tell CLOSED, LISTEN and SYN-SENT apart). -/
theorem arrive_fin_open_sound {x y : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok y) : ColdMaskSound y := by
  obtain ⟨actual, eq, -, first⟩ := arrive_fin_spec iR iM eR eM x hlim
  rw [run] at eq
  obtain rfl := TcpLayerArrive.ok_inj eq
  obtain ⟨_, _, _, _, sound, est, wait1, wait2, -⟩ := first hfresh
  rcases hst with hE | hW | h2
  · change x.incarnation.state = .Established at hE
    cases idle : x.idle
    · rw [(est hE).1 idle]
      simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hE] using sound
    · obtain ⟨_, _, e, -⟩ := (est hE).2 idle
      rw [e]
      simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hE] using sound
  · change x.incarnation.state = .FinWait1 at hW
    cases hf : x.send.fin with
    | None =>
      cases idle : x.idle
      · rw [((wait1 hW).1 (Or.inl hf)).1 idle]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
      · obtain ⟨_, _, e, -⟩ := ((wait1 hW).1 (Or.inl hf)).2 idle
        rw [e]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
    | Queued =>
      cases idle : x.idle
      · rw [((wait1 hW).1 (Or.inr hf)).1 idle]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
      · obtain ⟨_, _, e, -⟩ := ((wait1 hW).1 (Or.inr hf)).2 idle
        rw [e]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
    | Sent at' =>
      by_cases hu : x.send.una.val > at'.val
      · obtain ⟨tm, e, -⟩ := ((wait1 hW).2 at' hf).1 hu
        rw [e]
        simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
      · cases idle : x.idle
        · rw [(((wait1 hW).2 at' hf).2 hu).1 idle]
          simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
        · obtain ⟨_, _, e, -⟩ := (((wait1 hW).2 at' hf).2 hu).2 idle
          rw [e]
          simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, hW] using sound
  · change x.incarnation.state = .FinWait2 at h2
    obtain ⟨tm, e, -⟩ := wait2 h2
    rw [e]
    simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, h2] using sound

/-- **`arrive_fin` as a text-stage step** from ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2: a first FIN (RCV.NXT below the edge) is taken (`arrive_fin_fresh`,
`arrive_fin_tailFrame`, `arrive_fin_open_state`, `arrive_fin_open_timer_frame`,
`arrive_fin_open_sound`); a repeated one only owes an ACK. -/
theorem arrive_fin_open_step {x y : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hle : x.recv.next.val ≤ x.recv.edge.val)
    (hlt : x.recv.fin = false → x.recv.next.val < x.recv.edge.val)
    (hlim : x.recv.next.val < seq.LIMIT.val) (mask : ColdMaskSound x)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok y) : OpenTextStep x y := by
  cases hf : x.recv.fin
  · obtain ⟨r6, o6, s6⟩ := arrive_fin_fresh iR iM eR eM hst hf hlim run
    have timer := (arrive_fin_open_timer_frame iR iM eR eM x y hst hf hlim run).2.2.2.2
    have next := (TcpLayerArrive.arrive_fin_next iR iM eR eM x y run).1
    refine ⟨arrive_fin_tailFrame iR iM eR eM hst hlim run,
      arrive_fin_open_state iR iM eR eM hst hlim run, timer, Or.inr ⟨r6, o6, s6⟩, fun _ => o6,
      arrive_fin_open_sound iR iM eR eM hst hf hlim run, ?_⟩
    have lt := hlt hf
    change y.incarnation.recv.next.val ≤ x.recv.edge.val
    rw [next]
    change x.recv.next.val + (if x.recv.fin = true then 0 else 1) ≤ x.recv.edge.val
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · obtain ⟨y', run', again, -⟩ := arrive_fin_spec iR iM eR eM x hlim
    have hy : y = y' := TcpLayerArrive.ok_inj (run.symm.trans run')
    have hntw : x.incarnation.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> (change x.incarnation.state = _ at h; rw [h]; intro h'; cases h')
    rw [hy, (again hf).2 hntw]
    exact openTextStep_of_keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, mask, hle⟩

/-- **`arrive_fin` again after the peer's FIN was taken** (the segment's own
FIN after held text reached a kept FIN): in TIME-WAIT the 2 MSL timer
restarts (`enter_time_wait`, the retransmission timer off), elsewhere only an
ACK is owed; the step from `c` stays an `OpenTextStep`. -/
theorem OpenTextStep.repeat_fin {c x y : conn.Conn B E} (h : OpenTextStep c x)
    (hf : x.recv.fin = true) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok y) : OpenTextStep c y := by
  obtain ⟨y', run', again, -⟩ := arrive_fin_spec iR iM eR eM x hlim
  have hy : y = y' := TcpLayerArrive.ok_inj (run.symm.trans run')
  have hxe : x.recv.edge = c.recv.edge := (tailFrame_facts h.frame).1
  by_cases htw : x.incarnation.state = .TimeWait
  · obtain ⟨tm, e0, far, -⟩ := (again hf).1 htw
    have e := hy.trans e0
    have ys : y.state = x.state := by rw [e]; exact htw.symm
    have ystw : y.state = .TimeWait := by rw [e]
    have yo : y.ack_owed = true := by rw [e]
    have yf : y.recv.fin = x.recv.fin := by rw [e]
    refine ⟨tailFrame_trans h.frame (by rw [e]; rfl), openTailState_restate h.state ys,
      Or.inr ⟨ystw, by rw [e]; exact far⟩, ?_, fun _ => yo, ?_, ?_⟩
    · rcases h.fin with ⟨s, f⟩ | ⟨f, -, ne⟩
      · exact Or.inl ⟨ys.trans s, yf.trans f⟩
      · exact Or.inr ⟨yf.trans f, yo, by rw [ys]; exact ne⟩
    · rw [e]
      simpa only [ColdMaskSound, coldTx, coldRx, conn.Conn.state, htw] using h.sound
    · rw [e]
      exact h.next
  · rw [hy, (again hf).2 htw]
    exact h.keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, h.sound, by rw [hxe]; exact h.next⟩

/-- **Joining held text as a text-stage step** from ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2: the join keeps the state (`join_early_held_before_fin_spec`); if
RCV.NXT reaches a kept FIN below the edge, `arrive_fin` takes it
(`arrive_fin_open_step`). -/
theorem join_early_held_open_frame (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) {c final : conn.Conn B E} (lo : Nat)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (sound : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (lower : lo ≤ c.recv.next.val) (window : c.recv.next.val ≤ c.recv.edge.val)
    (bounded : c.recv.edge.val ≤ seq.LIMIT.val)
    (run : arrive.Conn.join_early_held iR iM eR eM c = ok final) :
    OpenTextStep c final := by
  obtain ⟨mask, next, buffer, early, joined, _, upper, _, _, _, _, _, _, _, assembled, _⟩ :=
    join_early_held_before_fin_spec iR iM eR eM lwB lwE c lo sound ring runs lower window
  let beforeFin := { c with
    incarnation.ack_owed := true, incarnation.cold_mask := mask,
    incarnation.recv.next := next, recv_buffer := buffer, early := early }
  have keep : KeepTextStep c beforeFin :=
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, assembled, (Nat.le_min.mp upper).1⟩
  change arrive.Conn.join_early_held iR iM eR eM c =
    (if next = c.recv_cold.early_fin ∧ next < c.recv.edge
      then arrive.Conn.arrive_fin iR iM eR eM beforeFin else ok beforeFin) at joined
  rw [run] at joined
  by_cases reached : next = c.recv_cold.early_fin ∧ next < c.recv.edge
  · rw [ite_eq_left reached] at joined
    have nextLimit : beforeFin.recv.next.val < seq.LIMIT.val := Nat.lt_of_lt_of_le reached.2 bounded
    exact keep.then_open (arrive_fin_open_step iR iM eR eM (x := beforeFin) state
      (Nat.le_of_lt reached.2) (fun _ => reached.2) nextLimit assembled joined.symm)
  · rw [ite_eq_right reached] at joined
    obtain rfl := TcpLayerArrive.ok_inj joined
    exact openTextStep_of_keep keep

/-- The accepted portion of an in-order segment ends before the run
that backs the active peer FIN. -/
def CappedTextBeforeFinRun (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (seg : arrive.Seg) (position : U64) : Prop :=
  ∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
    held.2 = c.recv_cold.early_fin.val ∧
    c.recv.next.val + min
      (min (min (seg.text.val - (c.recv.next.val - position.val))
        (c.recv.edge.val - c.recv.next.val))
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
      (c.recv_cold.early_fin.val - c.recv.next.val) < held.1

/-- Exact receive-ring and run-table readback for in-order text that
stops before consuming a backed FIN. -/
def PendingFinReceiveBytes (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) (c final : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8) (position : U64) : Prop :=
  let board := TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len
  let remaining := TcpLayerSackInv.boardOf (lwE.view final.early.rows) final.early.len
  c.recv.next.val ≤ final.recv.next.val ∧
  final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
  final.recv_buffer.len.val = c.recv_buffer.len.val + (final.recv.next.val - c.recv.next.val) ∧
  RingWf lwB final.recv_buffer ∧
  TcpLayerSackInv.RunsInv lwE final.early final.recv.next.val c.recv.edge.val ∧
  (∀ q, c.recv.next.val ≤ q → q < final.recv.next.val →
    inBoard board q ∨
      (max position.val c.recv.next.val ≤ q ∧ q < min (position.val + seg.text.val) c.recv.edge.val)) ∧
  ¬ inBoard board final.recv.next.val ∧
  (c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
    ¬ (max position.val c.recv.next.val ≤ final.recv.next.val ∧
      final.recv.next.val < min (position.val + seg.text.val) c.recv.edge.val)) ∧
  (∀ q, inBoard remaining q ↔ inBoard board q ∧ final.recv.next.val ≤ q) ∧
  (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB final.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
  (∀ k, k < final.recv.next.val - c.recv.next.val →
    let q := c.recv.next.val + k
    ringByteAt lwB final.recv_buffer (c.recv_buffer.len.val + k) =
      if inBoard board q then ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - position.val)) 0#u8).val) ∧
  (∀ q, inBoard remaining q →
    ringByteAt lwB final.recv_buffer (final.recv_buffer.len.val + (q - final.recv.next.val)) =
      ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val))) ∧
  (lwB.view final.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  (lwE.view final.early.rows).length = (lwE.view c.early.rows).length

private theorem keptFin_no_text_at_join {start joined position text edge room finish : Nat}
    (inOrder : position ≤ start) (progress : start ≤ joined) (beforeFin : joined < finish)
    (windowFits : edge - start ≤ room)
    (pastCopy : start + min (min (min (text - (start - position)) (edge - start)) room)
      (finish - start) ≤ joined) :
    ¬ (max position start ≤ joined ∧ joined < min (position + text) edge) := by
  intro incoming
  obtain ⟨throughText, inWindow⟩ := Nat.lt_min.mp incoming.2
  have suffix : joined - start < text - (start - position) := by omega
  have span : joined - start < edge - start := by omega
  have marker : joined - start < finish - start := by omega
  have beforeCopy := Nat.lt_min.mpr
    ⟨Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨suffix, span⟩, span.trans_le windowFits⟩, marker⟩
  omega

set_option maxHeartbeats 600000 in
/-- **In-order text on a row holding the peer's FIN beyond RCV.NXT**
(`KeptFin`), from ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2: an `OpenTextStep`
(the text taken up to the kept FIN, which `arrive_fin` takes when the text
or the held runs reach it), the receive edge kept; with the state kept, the
FIN stays pending with its backing run and the ring's bytes read back. -/
theorem take_text_inorder_kept_open_frame (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (sound : ColdMaskSound c)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (inOrder : position.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - position.val < seg.text.val)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) :
    ∃ whole final, arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      OpenTextStep c final ∧ final.recv.edge = c.recv.edge ∧
      (c.recv.fin = false → final.state = c.state →
        final.recv.fin = false ∧ final.recv_cold = c.recv_cold ∧
        final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧
        TextHostFrame c final ∧ TextTimerFrame c final ∧
        ((seg.flags &&& arrive.FIN) = 0#u8 →
          (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
            held.2 = c.recv_cold.early_fin.val) →
          final.recv.next.val < c.recv_cold.early_fin.val ∧
          (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view final.early.rows) final.early.len,
            held.2 = c.recv_cold.early_fin.val) ∧
          PendingFinReceiveBytes iR iM eR eM lwB lwE c final seg bytes position ∧ final.ack_owed = true ∧
          final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8)) ∧
      (CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg position → final.state = c.state) := by
  have finAhead : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have finInside : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  obtain ⟨diff, difference, differenceVal⟩ := sub_ok c.recv.next position inOrder
  let skipped := UScalar.cast .Usize diff
  have skippedValue : skipped.val = c.recv.next.val - position.val := by
    dsimp only [skipped]
    rw [UScalar.cast_val_eq, differenceVal]
    apply Nat.mod_eq_of_lt
    exact Nat.lt_trans newText (by simpa using seg.text.hBounds)
  obtain ⟨offered, offerRun, offerValue⟩ := sub_ok seg.text skipped (by omega)
  have offeredLen : offered.val = seg.text.val - (c.recv.next.val - position.val) := by
    rw [offerValue, skippedValue]
  obtain ⟨window, windowRun, windowValue⟩ := receive_window_total iR iM eR eM c
  change window.val = c.recv.edge.val - c.recv.next.val at windowValue
  obtain ⟨limited, limitRun, limitValue⟩ := seq_min64_total (UScalar.cast .U64 offered) window
  obtain ⟨space, spaceRun, spaceValue⟩ := conn_room_total iR iM eR eM lwB c ringWf
  obtain ⟨roomLimited, roomRun, roomValue⟩ := seq_min64_total limited space
  rw [cast_u64_usize, offeredLen, windowValue] at limitValue
  rw [limitValue, spaceValue] at roomValue
  let count := UScalar.cast .Usize roomLimited
  have countValue : count.val = roomLimited.val := by
    dsimp only [count]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have capacity := slice_len_lt_usize_bits (lwB.view c.recv_buffer.storage)
    omega
  have notAhead : ¬ position > c.recv.next := by change ¬ c.recv.next.val < position.val; omega
  have notSkipped : ¬ skipped ≥ seg.text := by change ¬ seg.text.val ≤ skipped.val; omega
  have maxBytes := usize_max_ge_slice_len bytes
  obtain ⟨from_, fromRun, fromValue⟩ := add_ok seg.at skipped (by omega)
  by_cases earlyEmpty : c.early.len = 0#usize
  · obtain ⟨to_, toRun, toValue⟩ := add_ok from_ count (by omega)
    obtain ⟨text, sliceRun, _, sliceLen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := from_, «end» := to_ } bytes
        (by change from_.val ≤ to_.val; omega)
        (by change to_.val ≤ bytes.length; omega))
    have len : text.len = count := UScalar.eq_of_val_eq (by rw [Slice.len_val]; dsimp only at sliceLen; omega)
    obtain ⟨buffer, writeRun, _⟩ :=
      ring_write_total_spec iR iM lwB c.recv_buffer text ringWf (by dsimp only at sliceLen; omega)
    rw [len] at writeRun
    have wide : (UScalar.cast .U64 count).val = count.val := cast_u64_usize count
    obtain ⟨next, nextRun, nextVal⟩ := add_ok c.recv.next (UScalar.cast .U64 count) (by
      have limit : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      rw [u64_max_eq, wide]
      omega)
    let changed : conn.Conn B E := { c with
      incarnation.recv.next := next, recv_buffer := buffer, changed := true }
    obtain ⟨owed, timers, textRun, timer, timeWait, persist, idle, wake, keepAck⟩ :=
      text_taken_total_spec iR iM eR eM changed
    let final : conn.Conn B E := { changed with
      incarnation.ack_owed := owed, incarnation.timers := timers,
      incarnation.recv.unacknowledged := core.num.U8.saturating_add changed.recv.unacknowledged 1#u8 }
    refine ⟨decide (count = offered), final, ?_,
      openTextStep_of_keep ⟨rfl, rfl, rfl, timer, keepAck, sound, ?_⟩, rfl,
      fun fresh _ => ⟨fresh, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, timer, persist, timeWait, idle, wake⟩, fun _ backing => by
        obtain ⟨held, member, _⟩ := backing
        simp [TcpLayerSackInv.boardOf, earlyEmpty] at member⟩, fun _ => rfl⟩
    swap
    · change next.val ≤ c.recv.edge.val
      omega
    dsimp only [skipped] at notSkipped offerRun fromRun
    dsimp only [count] at toRun writeRun nextRun
    unfold arrive.Conn.take_text
    simp only [notAhead, ↓reduceIte, difference, bind_ok, lift, notSkipped,
      windowRun, offerRun, limitRun, spaceRun, roomRun, fromRun, earlyEmpty,
      toRun, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, sliceRun,
      writeRun, nextRun, uncurry_apply_pair, changed, textRun, final, count]
  · obtain ⟨finRoom, finRoomRun, finRoomValue⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
    change finRoom.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
      c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at finRoomValue
    rw [ite_eq_left_of_eq_true _ _ (eq_true finAhead)] at finRoomValue
    obtain ⟨cappedWide, capRun, capValue⟩ := seq_min64_total (UScalar.cast .U64 count) finRoom
    rw [cast_u64_usize, countValue, roomValue, finRoomValue] at capValue
    let capped := UScalar.cast .Usize cappedWide
    have cappedValue : capped.val = cappedWide.val := by
      dsimp only [capped]
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have capacity := slice_len_lt_usize_bits (lwB.view c.recv_buffer.storage)
      omega
    obtain ⟨to_, toRun, toValue⟩ := add_ok from_ capped (by omega)
    obtain ⟨text, sliceRun, sliceContents, sliceLen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := from_, «end» := to_ } bytes
        (by change from_.val ≤ to_.val; omega)
        (by change to_.val ≤ bytes.length; omega))
    dsimp only at sliceLen sliceContents
    let high := min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
    obtain ⟨writtenRow0, writeRun0, writtenEq, writtenWf, writtenCapacity, writtenStart,
      writtenLen, _, oldBytes, uncoveredBytes⟩ :=
      TcpLayerTopDataRunsMem.arrive_write_uncovered_bytes_spec lwB lwE c c.recv.next text
        c.recv.next.val high ringWf runs (Nat.le_refl _) (by omega) (by
          have limitVal : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
          have maxValue : U64.max = 2 ^ 64 - 1 := by
            rw [U64.max_def]
            simp only [U64.numBits, UScalarTy.numBits]
          rw [maxValue]
          omega)
    let written := writtenRow0.recv_buffer
    have writeRun : arrive.Conn.write_uncovered iR iM eR eM c c.recv.next text =
        ok { c with recv_buffer := written } := writeRun0.trans (congrArg ok writtenEq)
    obtain ⟨extended, extendRun, extendStorage, extendStart, extendLen, extendWf⟩ :=
      ring_extend_total_spec iR iM lwB written capped writtenWf (by rw [writtenCapacity, writtenLen]; omega)
    have wide : (UScalar.cast .U64 capped).val = capped.val := cast_u64_usize capped
    obtain ⟨newNext, newNextRun, newNextValue⟩ := add_ok c.recv.next (UScalar.cast .U64 capped) (by
      have limitVal : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      rw [u64_max_eq, wide]
      omega)
    let writtenRow : conn.Conn B E := { c with incarnation.recv.next := newNext, recv_buffer := extended }
    have highEq : min writtenRow.recv.edge.val (writtenRow.recv.next.val +
          ((lwB.view writtenRow.recv_buffer.storage).length - writtenRow.recv_buffer.len.val)) = high := by
      change min c.recv.edge.val (newNext.val + ((lwB.view extended.storage).length - extended.len.val)) = high
      dsimp only [high]
      congr 1
      rw [extendStorage, writtenCapacity, extendLen, writtenLen, newNextValue, wide]
      omega
    have newRuns : TcpLayerSackInv.RunsInv lwE writtenRow.early c.recv.next.val
        (min writtenRow.recv.edge.val
          (writtenRow.recv.next.val +
            ((lwB.view writtenRow.recv_buffer.storage).length - writtenRow.recv_buffer.len.val))) := by
      rw [highEq]
      exact runs
    have lo : c.recv.next.val ≤ writtenRow.recv.next.val := by
      change c.recv.next.val ≤ newNext.val
      omega
    have wnd : writtenRow.recv.next.val ≤ writtenRow.recv.edge.val := by
      change newNext.val ≤ c.recv.edge.val
      omega
    obtain ⟨finFlag, hadFin, _⟩ :=
      TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.has_spec seg.flags arrive.FIN)
    let finHere : Bool := (finFlag && capped = offered) && newNext < c.recv.edge
    have selected : ∃ row,
        (if finHere then ok writtenRow else arrive.Conn.join_early_held iR iM eR eM writtenRow) = ok row ∧
          OpenTextStep c row ∧ row.recv.edge = c.recv.edge ∧
          (c.recv.fin = false → row.state = c.state →
            row.recv.fin = false ∧ row.recv_cold = c.recv_cold ∧
            row.recv.urgent = c.recv.urgent ∧ row.reports = c.reports ∧
            TextHostFrame c row ∧ TextTimerFrame c row ∧
            ((seg.flags &&& arrive.FIN) = 0#u8 →
              (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
                held.2 = c.recv_cold.early_fin.val) →
              row.recv.next.val < c.recv_cold.early_fin.val ∧
              (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
                held.2 = c.recv_cold.early_fin.val) ∧
              PendingFinReceiveBytes iR iM eR eM lwB lwE c row seg bytes position ∧ row.ack_owed = true ∧
              row.recv.unacknowledged = c.recv.unacknowledged)) ∧
          (CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg position → row.state = c.state) := by
      by_cases here : finHere = true
      · refine ⟨writtenRow, ite_eq_left here,
          openTextStep_of_keep ⟨rfl, rfl, rfl, rfl, fun h => h, sound, wnd⟩, rfl,
          (fun fresh _ => ⟨fresh, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
            ⟨rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩, ?_⟩), fun _ => rfl⟩
        intro noFin _
        have noFlag : finFlag = false := by
          have decoded := TcpLayerTopDataArriveText.arrive_has_spec seg.flags arrive.FIN
          have zero : ((0#u8) != 0#u8) = false := by decide
          rw [hadFin, noFin, zero] at decoded
          exact TcpLayerArrive.ok_inj decoded
        simp [finHere, noFlag] at here
      · obtain ⟨beforeFin, joined, jun, savedEdge, finBefore, savedIrs, urgentBefore, coldBefore, stateBefore, _, _,
          reportsBefore, owedBefore, unackBefore, hostBefore, timersBefore, joinedGe, upper, joinedLen,
          joinedStorage, joinedStart, joinedWf, scanned, branch⟩ :=
          join_early_held_readback iR iM eR eM lwB lwE writtenRow c.recv.next.val
            sound extendWf newRuns lo wnd edge
        have writtenKeep : KeepTextStep c writtenRow := ⟨rfl, rfl, rfl, rfl, fun h => h, sound, wnd⟩
        have joinedStep := join_early_held_open_frame iR iM eR eM lwB lwE
            (c := writtenRow) c.recv.next.val state sound extendWf newRuns lo wnd edge jun
        refine ⟨joined, (ite_eq_right here).trans jun, writtenKeep.then_open joinedStep, ?_, ?_, ?_⟩
        · rcases branch with ⟨_, finRun, _⟩ | ⟨_, rfl⟩
          · exact (TcpLayerArrive.arrive_fin_fin_edge iR iM eR eM beforeFin joined finRun).2.trans savedEdge
          · exact savedEdge
        · intro fresh remains
          rcases branch with ⟨⟨_, inside⟩, finRun, _⟩ | ⟨notReached, sameJoined⟩
          · have bound : beforeFin.recv.next.val < seq.LIMIT.val :=
              (show beforeFin.recv.next.val < c.recv.edge.val from inside).trans_le edge
            have beforeState : beforeFin.state = .Established ∨ beforeFin.state = .FinWait1 ∨
                beforeFin.state = .FinWait2 := by rw [stateBefore]; exact state
            exact absurd (remains.trans stateBefore.symm)
              (arrive_fin_fresh iR iM eR eM beforeState (finBefore.trans fresh) bound finRun).2.2
          · rw [sameJoined]
            have writtenHost : TextHostFrame c writtenRow := ⟨rfl, rfl, rfl, rfl, rfl⟩
            have writtenTimers : TextTimerFrame c writtenRow := ⟨rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
            refine ⟨finBefore.trans fresh, coldBefore, urgentBefore, reportsBefore, writtenHost.trans hostBefore,
              writtenTimers.trans timersBefore, ?_⟩
            intro _ backing
            have before : newNext.val ≤ c.recv_cold.early_fin.val := by
              rw [newNextValue, wide, cappedValue, capValue]
              exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans
                (Nat.add_sub_of_le finAhead).le
            have notFinished : beforeFin.recv.next ≠ c.recv_cold.early_fin := by
              intro finished
              exact notReached ⟨finished, by rw [finished]; exact kept.2⟩
            obtain ⟨below, retains⟩ := TcpLayerTopDataRunsMem.assemble_runs_retains_fin_before_gap lwE
              newRuns backing before notFinished scanned
            refine ⟨below, retains, ?_, owedBefore, unackBefore⟩
            as_aux_lemma =>
              have nextValue : newNext.val = c.recv.next.val + capped.val :=
                newNextValue.trans (congrArg (c.recv.next.val + ·) wide)
              have scanHigh : newNext.val ≤ high := by dsimp only [high]; omega
              obtain ⟨actual, rest, reads, earlyCapacity, _, upper', remainingRuns, coversRun, gap, maps⟩ :=
                TcpLayerTopDataRunsMem.assemble_runs_reached_mem_spec lwE c.early newNext
                  c.recv.next.val high runs scanHigh
              rw [scanned] at reads
              obtain ⟨readNext, readRuns⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj reads)
              rw [← readNext] at upper' coversRun gap maps
              rw [← readRuns] at maps earlyCapacity
              rw [← readNext, ← readRuns] at remainingRuns
              have remaining : TcpLayerSackInv.RunsInv lwE beforeFin.early beforeFin.recv.next.val c.recv.edge.val :=
                ⟨remainingRuns.len_le, remainingRuns.apart, fun r member =>
                  ⟨(remainingRuns.within r member).1,
                    (remainingRuns.within r member).2.trans (Nat.min_le_left _ _)⟩⟩
              have le : c.recv.next.val ≤ beforeFin.recv.next.val := lo.trans joinedGe
              have len : beforeFin.recv_buffer.len.val =
                  c.recv_buffer.len.val + (beforeFin.recv.next.val - c.recv.next.val) := by
                change beforeFin.recv_buffer.len.val =
                  extended.len.val + (beforeFin.recv.next.val - newNext.val) at joinedLen
                rw [joinedLen, extendLen, writtenLen, nextValue]
                change newNext.val ≤ beforeFin.recv.next.val at joinedGe
                rw [nextValue] at joinedGe
                omega
              have seen (k : Nat) : ringByteAt lwB beforeFin.recv_buffer k =
                  ringByteAt lwB writtenRow0.recv_buffer k := by
                change beforeFin.recv_buffer.storage = extended.storage at joinedStorage
                change beforeFin.recv_buffer.start = extended.start at joinedStart
                exact TcpLayerTopDataRunsMem.ringByteAt_of_storage_eq lwB _ _ k
                  (joinedStorage.trans extendStorage) (joinedStart.trans extendStart)
              have capText : capped.val ≤ seg.text.val - (c.recv.next.val - position.val) := by
                rw [cappedValue, capValue]
                exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans (Nat.min_le_left _ _))
              have capWindow : capped.val ≤ c.recv.edge.val - c.recv.next.val := by
                rw [cappedValue, capValue]
                exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans (Nat.min_le_right _ _))
              have textSize : text.length = capped.val := by
                rw [sliceLen, toValue, Nat.add_sub_cancel_left]
              have capacity : (lwB.view beforeFin.recv_buffer.storage).length =
                  (lwB.view c.recv_buffer.storage).length := by
                change beforeFin.recv_buffer.storage = extended.storage at joinedStorage
                rw [joinedStorage, extendStorage]
                exact writtenCapacity
              refine ⟨le, savedEdge, savedIrs, len, joinedWf, remaining, ?_, gap, ?_, maps, ?_, ?_, ?_,
                capacity, earlyCapacity⟩
              · intro q lower upper
                by_cases copied : q < newNext.val
                · rw [nextValue] at copied
                  exact Or.inr (keptFin_copy_bounds inOrder lower capText capWindow copied)
                · exact Or.inl (coversRun q (Nat.le_of_not_gt copied) upper)
              · intro room
                change newNext.val ≤ beforeFin.recv.next.val at joinedGe
                rw [nextValue, cappedValue, capValue] at joinedGe
                exact keptFin_no_text_at_join inOrder le below room joinedGe
              · intro k hk
                rw [seen]
                exact oldBytes k hk
              · intro k hk
                dsimp only
                have bound : beforeFin.recv.next.val ≤
                    c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :=
                  upper'.trans (Nat.min_le_right _ _)
                have available : k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
                rw [seen, uncoveredBytes k available]
                by_cases held : inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
                    (c.recv.next.val + k)
                · have noWrite : ¬ (c.recv.next.val ≤ c.recv.next.val + k ∧
                      c.recv.next.val + k < c.recv.next.val + text.length ∧
                      ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
                        (c.recv.next.val + k)) := fun writes => writes.2.2 held
                  rw [ite_eq_right_of_eq_false _ _ (eq_false noWrite),
                    ite_eq_left_of_eq_true _ _ (eq_true held)]
                · have copied : c.recv.next.val + k < newNext.val := by
                    by_contra later
                    exact held (coversRun _ (by omega) (by omega))
                  have within : k < capped.val := by rw [nextValue] at copied; omega
                  have index : k < text.val.length := by change k < text.length; rwa [textSize]
                  obtain ⟨source, sourceBound⟩ := keptFin_source_index (offset := seg.at.val)
                    inOrder capText within
                  have originalIndex : seg.at.val + (c.recv.next.val + k - position.val) < bytes.val.length :=
                    sourceBound.trans_le fit
                  have sliced : text.val.getD k 0#u8 =
                      bytes.val.getD (seg.at.val + (c.recv.next.val + k - position.val)) 0#u8 := by
                    rw [List.getD_eq_getElem _ _ index, List.getD_eq_getElem _ _ originalIndex]
                    have item : text.val[k]? = bytes.val[seg.at.val + (c.recv.next.val + k - position.val)]? := by
                      rw [sliceContents]
                      have withinSlice : k < to_.val - from_.val := by
                        rw [toValue, Nat.add_sub_cancel_left]
                        exact within
                      simp only [List.slice, List.getElem?_take_of_lt withinSlice, List.getElem?_drop]
                      rw [fromValue, skippedValue, source, Nat.add_assoc]
                    rw [List.getElem?_eq_getElem index, List.getElem?_eq_getElem originalIndex] at item
                    exact Option.some.inj item
                  have writes : c.recv.next.val ≤ c.recv.next.val + k ∧
                      c.recv.next.val + k < c.recv.next.val + text.length ∧
                        ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
                          (c.recv.next.val + k) :=
                    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left index _, held⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true writes),
                    ite_eq_right_of_eq_false _ _ (eq_false held), Nat.add_sub_cancel_left, sliced]
              · intro q member
                obtain ⟨old, after⟩ := (maps q).mp member
                obtain ⟨r, oldMember, left, right⟩ := old
                have endBound := (runs.within r oldMember).2.trans (Nat.min_le_right _ _)
                have available : q - c.recv.next.val <
                    (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
                have index : beforeFin.recv_buffer.len.val + (q - beforeFin.recv.next.val) =
                    c.recv_buffer.len.val + (q - c.recv.next.val) := by rw [len]; omega
                have base : c.recv.next.val + (q - c.recv.next.val) = q := by omega
                rw [index, seen, uncoveredBytes _ available, base]
                have noWrite : ¬ (c.recv.next.val ≤ q ∧ q < c.recv.next.val + text.length ∧
                    ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q) :=
                  fun writes => writes.2.2 ⟨r, oldMember, left, right⟩
                exact ite_eq_right_of_eq_false _ _ (eq_false noWrite)
        · rintro ⟨held, member, atMarker, short⟩
          rcases branch with ⟨⟨reached, _⟩, _, _⟩ | ⟨_, sameJoined⟩
          · have before : newNext.val < held.1 := by
              rw [newNextValue, wide, cappedValue, capValue]
              exact short
            have stops := TcpLayerTopDataRunsMem.assemble_runs_stops_before_backed_fin lwE
              newRuns member atMarker before scanned
            rw [reached] at stops
            exact (Nat.lt_irrefl _ stops.2.1).elim
          · rw [sameJoined]
            exact stateBefore
    obtain ⟨row, selectedRun, selectedStep, selectedEdge, selectedFin, selectedGap⟩ := selected
    let changed : conn.Conn B E := { row with changed := true }
    obtain ⟨owed, timers, textRun, sameTimer, timeWait, persist, idle, wake, keepAck⟩ :=
      text_taken_total_spec iR iM eR eM changed
    let final : conn.Conn B E := { changed with
      incarnation.ack_owed := owed, incarnation.timers := timers,
      incarnation.recv.unacknowledged := core.num.U8.saturating_add changed.recv.unacknowledged 1#u8 }
    have takenHost : TextHostFrame row final := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have takenTimers : TextTimerFrame row final := ⟨rfl, sameTimer, persist, timeWait, idle, wake⟩
    have finalKeep : KeepTextStep row final :=
      ⟨rfl, rfl, rfl, sameTimer, keepAck, selectedStep.sound, by
        change row.recv.next.val ≤ row.recv.edge.val
        rw [selectedEdge]
        exact selectedStep.next⟩
    refine ⟨decide (capped = offered), final, ?_, selectedStep.keep finalKeep, selectedEdge,
      ?_, selectedGap⟩
    swap
    · intro fresh stays
      obtain ⟨pending, cold, pointer, reports, host, timer, reads⟩ := selectedFin fresh stays
      refine ⟨pending, cold, pointer, reports, host.trans takenHost, timer.trans takenTimers, ?_⟩
      intro noFin backed
      obtain ⟨below, holds, bytesRead, priorAck, unack⟩ := reads noFin backed
      refine ⟨below, holds, bytesRead, keepAck priorAck, ?_⟩
      change core.num.U8.saturating_add row.recv.unacknowledged 1#u8 = _
      rw [unack]
    dsimp only [count] at capRun
    dsimp only [skipped] at notSkipped offerRun fromRun
    dsimp only [capped] at toRun wide newNextRun
    dsimp only [finHere, writtenRow] at selectedRun
    unfold arrive.Conn.take_text
    simp only [notAhead, ↓reduceIte, difference, bind_ok, lift, notSkipped,
      windowRun, offerRun, limitRun, spaceRun, roomRun, fromRun, earlyEmpty, finRoomRun, capRun,
      toRun, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, sliceRun,
      writeRun, extendRun, newNextRun, hadFin, selectedRun, uncurry_apply_pair, changed, textRun, final, capped]

/-- When in-order text leaves the established receive phase open, the
native arrival retains its earlier FIN marker, with or without URG: the run's
urgent step (`note_urgent` when URG is set, the row itself when not) leaves
`u`, which differs from `c` only in the cold mask, RCV.UP, the reports and the
cold receive state, and the text stage takes the text from `u` up to the
kept FIN. -/
theorem arrive_text_inorder_urgent_keeps_pending_fin
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {position textPos : U64}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) (sound : ColdMaskSound c)
    (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (edge : c.recv.edge.val < seq.LIMIT.val)
    (lifted : seq.lift_seq c.recv.next seg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (hasText : c.recv.next.val - textPos.val < seg.text.val)
    (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final)
    (staysOpen : final.state = c.state ∨ CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg textPos) :
    ∃ u : conn.Conn B E,
      (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok u ∧
      u = { c with
        incarnation.cold_mask := u.cold_mask,
        incarnation.recv := { c.recv with urgent := u.recv.urgent },
        reports := u.reports, incarnation.recv_cold := u.recv_cold } ∧
      ((seg.flags &&& arrive.URG) = 0#u8 → u = c) ∧
      u.recv_cold.early_fin = c.recv_cold.early_fin ∧
      (u.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      final.state = c.state ∧ final.recv.fin = false ∧ final.recv_cold = u.recv_cold ∧
      final.recv.urgent = u.recv.urgent ∧ final.reports = u.reports ∧
      TextHostFrame u final ∧ TextTimerFrame u final ∧
      ((∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val) →
        final.recv.next.val < c.recv_cold.early_fin.val ∧
        (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view final.early.rows) final.early.len,
          held.2 = c.recv_cold.early_fin.val) ∧
        PendingFinReceiveBytes iR iM eR eM lwB lwE c final seg bytes textPos ∧ final.ack_owed = true ∧
        final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
      ColdMaskSound final := by
  have urgent : ∃ s : conn.Conn B E,
      (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok s ∧
      s = { c with
        incarnation.cold_mask := s.cold_mask,
        incarnation.recv := { c.recv with urgent := s.recv.urgent },
        reports := s.reports, incarnation.recv_cold := s.recv_cold } ∧
      ((seg.flags &&& arrive.URG) = 0#u8 → s = c) ∧
      s.recv_cold.early_fin = c.recv_cold.early_fin ∧
      (s.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound s := by
    by_cases flag : ((seg.flags &&& arrive.URG) != 0#u8) = true
    · have bounded : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
        have h1 := ring.2.1
        have h2 := ring.1
        have max : Usize.max < 2 ^ 64 := by
          rw [Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
        omega
      obtain ⟨cm, up, reports, cold, urgentRun, deferred, urgentSound, -⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next
          (Nat.lt_of_le_of_lt kept.1 (Nat.lt_trans kept.2 edge))
          bounded sound
      let updated : conn.Conn B E :=
        { c with incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up },
                 reports := reports, incarnation.recv_cold := cold }
      refine ⟨updated, by simp only [flag, ↓reduceIte, urgentRun, updated], rfl, fun noUrg => ?_,
        TcpLayerArrive.note_urgent_early_fin iR iM eR eM c _ seg _ urgentRun, deferred, urgentSound⟩
      have unset : ((seg.flags &&& arrive.URG) != 0#u8) = false := by rw [noUrg]; decide
      rw [unset] at flag
      cases flag
    · exact ⟨c, by simp only [flag, Bool.false_eq_true, ↓reduceIte], by cases c; rfl, fun _ => rfl,
        rfl, rfl, sound⟩
  obtain ⟨s, urgentRun, sShape, sSame, sFin, sDeferred, sSound⟩ := urgent
  have sNext : s.recv.next = c.recv.next := by rw [sShape]
  have sEdge : s.recv.edge = c.recv.edge := by rw [sShape]
  have sIrs : s.recv.irs = c.recv.irs := by rw [sShape]
  have sRecvFin : s.recv.fin = c.recv.fin := by rw [sShape]
  have sRing : s.recv_buffer = c.recv_buffer := by rw [sShape]
  have sEarly : s.early = c.early := by rw [sShape]
  have sState : s.state = c.state := by rw [sShape]
  have sUnack : s.recv.unacknowledged = c.recv.unacknowledged := by rw [sShape]
  have keptS : TcpLayerArrive.KeptFin s := by
    change s.recv.next.val ≤ s.recv_cold.early_fin.val ∧ s.recv_cold.early_fin.val < s.recv.edge.val
    rw [sNext, sEdge, sFin]
    exact kept
  obtain ⟨whole, taken, takeRun, step, _, pending, stops⟩ :=
    take_text_inorder_kept_open_frame iR iM eR eM lwB lwE s seg bytes textPos
      (by rw [sState]; exact state) sSound (by rw [sRing]; exact ring)
      (by rw [sEarly, sNext, sEdge, sRing]; exact runs) keptS (by rw [sEdge]; exact edge.le)
      (by rw [sNext]; exact inOrder) (by rw [sNext]; exact hasText) fit
  have finalMask := step.sound
  have next := step.next
  obtain ⟨window, readWindow, width⟩ := receive_window_total iR iM eR eM s
  change window.val = s.recv.edge.val - s.recv.next.val at width
  have openWindow : window > 0#u64 := by
    change 0 < window.val
    rw [width]
    exact Nat.sub_pos_of_lt (keptS.1.trans_lt keptS.2)
  have nonempty : seg.text > 0#usize := by change 0 < seg.text.val; omega
  have noReset : ¬ taken.recv.next ≥ seq.LIMIT := by
    have e : taken.recv.next.val ≤ s.recv.edge.val := next
    rw [sEdge] at e
    exact Nat.not_le_of_gt (e.trans_lt edge)
  have noBit : ((0#u8) != 0#u8) = false := by decide
  have stateSelf : { c with incarnation.state := c.state } = c := by cases c; rfl
  have stateRun : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, true) := by
    rcases state with e | e | e <;> rw [e]
  have urgentRun' : (if (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin) then
      arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok s := by
    simpa [fresh] using urgentRun
  have executed : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok taken := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _) stateRun).trans ?_
    simp only [bind_ok, uncurry_apply_pair, lifted, arrive_has_spec, lift, textLifted, stateSelf]
    refine (congrArg (fun result => Std.bind result _) urgentRun').trans ?_
    simp only [bind_ok, nonempty, decide_true, Bool.true_and, ↓reduceIte, readWindow, openWindow,
      takeRun, uncurry_apply_pair, arrive_has_spec, noFin, noBit, Bool.false_and,
      Bool.false_eq_true, noReset]
  rw [run] at executed
  obtain rfl := TcpLayerArrive.ok_inj executed
  have capS : CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg textPos →
      CappedTextBeforeFinRun iR iM eR eM lwB lwE s seg textPos := by
    unfold CappedTextBeforeFinRun
    rw [sEarly, sFin, sNext, sEdge, sRing]
    exact id
  have stillOpen : final.state = c.state :=
    staysOpen.elim id (fun capped => (stops (capS capped)).trans sState)
  obtain ⟨heldFin, cold, urgentKept, reports, host, timers, backing⟩ :=
    pending (sRecvFin.trans fresh) (stillOpen.trans sState.symm)
  refine ⟨s, urgentRun, sShape, sSame, sFin, sDeferred, stillOpen, heldFin, cold, urgentKept, reports,
    host, timers, fun held => ?_, finalMask⟩
  obtain ⟨short, kept6, bytesS, owed, unack⟩ := backing noFin (by rw [sEarly, sFin]; exact held)
  rw [sFin] at short kept6
  refine ⟨short, kept6, ?_, owed, by rw [unack, sUnack]⟩
  unfold PendingFinReceiveBytes at bytesS ⊢
  rw [sNext, sEdge, sIrs, sRing, sEarly] at bytesS
  exact bytesS

#print axioms arrive_text_inorder_urgent_keeps_pending_fin

/-- When in-order text leaves the established receive phase open, the
native arrival retains its earlier FIN marker. -/
theorem arrive_text_inorder_keeps_pending_fin
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {position textPos : U64}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) (sound : ColdMaskSound c)
    (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (edge : c.recv.edge.val < seq.LIMIT.val)
    (lifted : seq.lift_seq c.recv.next seg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (hasText : c.recv.next.val - textPos.val < seg.text.val)
    (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (noUrg : (seg.flags &&& arrive.URG) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final)
    (staysOpen : final.state = c.state ∨ CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg textPos) :
    final.state = c.state ∧ final.recv.fin = false ∧ final.recv_cold = c.recv_cold ∧
    final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧
    TextHostFrame c final ∧ TextTimerFrame c final ∧
    ((∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val) →
      final.recv.next.val < c.recv_cold.early_fin.val ∧
      (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view final.early.rows) final.early.len,
        held.2 = c.recv_cold.early_fin.val) ∧
      PendingFinReceiveBytes iR iM eR eM lwB lwE c final seg bytes textPos ∧ final.ack_owed = true ∧
      final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
    ColdMaskSound final := by
  obtain ⟨whole, taken, takeRun, step, _, pending, stops⟩ :=
    take_text_inorder_kept_open_frame iR iM eR eM lwB lwE c seg bytes textPos
      state sound ring runs kept edge.le inOrder hasText fit
  have finalMask := step.sound
  have next := step.next
  obtain ⟨window, readWindow, width⟩ := receive_window_total iR iM eR eM c
  change window.val = c.recv.edge.val - c.recv.next.val at width
  have openWindow : window > 0#u64 := by
    change 0 < window.val
    rw [width]
    exact Nat.sub_pos_of_lt (kept.1.trans_lt kept.2)
  have nonempty : seg.text > 0#usize := by change 0 < seg.text.val; omega
  have noReset : ¬ taken.recv.next ≥ seq.LIMIT := Nat.not_le_of_gt (next.trans_lt edge)
  have noBit : ((0#u8) != 0#u8) = false := by decide
  have executed : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok taken := by
    unfold arrive.Conn.arrive_text
    have same : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
    rcases state with e | e | e <;>
    · change c.incarnation.state = _ at e
      rw [e] at same
      rw [e]
      simp only [bind_ok, uncurry_apply_pair, lifted, arrive_has_spec, lift, textLifted, same,
        noUrg, noFin, noBit, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nonempty, decide_true,
        Bool.true_and, readWindow, openWindow, takeRun, noReset]
  rw [run] at executed
  obtain rfl := TcpLayerArrive.ok_inj executed
  have stillOpen : final.state = c.state :=
    staysOpen.elim id (fun capped => stops capped)
  obtain ⟨heldFin, cold, urgent, reports, host, timers, backing⟩ :=
    pending fresh stillOpen
  exact ⟨stillOpen, heldFin, cold, urgent, reports, host, timers, backing noFin, finalMask⟩

#print axioms arrive_text_inorder_keeps_pending_fin

#print axioms take_text_inorder_kept_open_frame
#print axioms take_text_kept_fin_split

/-- **`take_text` as a text-stage step** on an ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 row (RFC 9293 section 3.10.7.4, seventh check): text ahead of
RCV.NXT is held (`hold_early_total_spec`); in-order text before a kept FIN is
taken up to it and the FIN taken when reached
(`take_text_inorder_kept_open_frame`); text already received owes an ACK;
without a kept FIN, `take_text_total_spec`. -/
theorem take_text_open_frame (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (sound : ColdMaskSound c)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (skip : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ whole final, arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      OpenTextStep c final ∧ final.recv.edge = c.recv.edge := by
  by_cases kept : TcpLayerArrive.KeptFin c
  · by_cases ahead : position > c.recv.next
    · obtain ⟨mask, buffer, early, cold, held, _, _, _, _, _, _, _, _, newSound, _⟩ :=
        hold_early_total_spec iR iM eR eM lwB lwE c seg.at seg.text bytes position
          sound ringWf runs window edge ahead fit
      let row : conn.Conn B E := { c with
        incarnation.ack_owed := true, incarnation.cold_mask := mask,
        recv_buffer := buffer, early := early, incarnation.recv_cold := cold }
      exact ⟨false, row,
        by unfold arrive.Conn.take_text; simp only [ahead, ↓reduceIte, held, bind_ok, row],
        openTextStep_of_keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, newSound, window⟩, rfl⟩
    · have inOrder : position.val ≤ c.recv.next.val := Nat.le_of_not_gt ahead
      by_cases fresh : c.recv.next.val - position.val < seg.text.val
      · obtain ⟨whole, final, run, step, edge', _⟩ :=
          take_text_inorder_kept_open_frame iR iM eR eM lwB lwE
            c seg bytes position state sound ringWf runs kept edge inOrder fresh fit
        exact ⟨whole, final, run, step, edge'⟩
      · obtain ⟨diff, diffRun, diffValue⟩ := sub_ok c.recv.next position inOrder
        let skipped := UScalar.cast .Usize diff
        have skippedValue : skipped.val = diff.val := by
          dsimp only [skipped]
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by rwa [diffValue])
        have exhausted : skipped ≥ seg.text := by
          change seg.text.val ≤ skipped.val
          omega
        exact ⟨decide (skipped = seg.text), { c with incarnation.ack_owed := true },
          by unfold arrive.Conn.take_text; simp only [ahead, ↓reduceIte, diffRun, bind_ok, lift, exhausted, skipped],
          openTextStep_of_keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, sound, window⟩, rfl⟩
  · obtain ⟨whole, _, _, _, _, _, _, _, _, _, run, _, bound, _, _, _, _, _, _, _,
      newSound, timer, _, _, _, _, _, _, _, mono⟩ :=
      take_text_total_spec iR iM eR eM lwB lwE c seg bytes position
        sound ringWf runs window edge fit skip kept
    exact ⟨whole, _, run, openTextStep_of_keep ⟨rfl, rfl, rfl, timer, mono, newSound, bound⟩, rfl⟩

#print axioms take_text_open_frame

#print axioms arrive_fin_open_step
#print axioms join_early_held_open_frame

export TcpLayerTier1 (hold_fin_cases)

/-- `hold_fin` keeps the cold summary sound and its deferred bit: a kept FIN
leaves at least one held run; dropping runs refreshes the summary. -/
theorem hold_fin_mask (c c' : conn.Conn B E) (at_ : U64)
    (run : arrive.Conn.hold_fin iR iM eR eM c at_ = ok c') :
    (ColdMaskSound c → ColdMaskSound c') ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  rcases hold_fin_cases iR iM eR eM c c' at_ run with rfl | ⟨tbl, n, rfl, positive, within⟩ |
    ⟨n, mask, refreshed, -, -⟩
  · exact ⟨id, rfl⟩
  · have cPositive : 0 < c.early.len.val := Nat.lt_of_lt_of_le positive within
    exact ⟨fun sound => by simpa [ColdMaskSound, coldTx, coldRx, positive, cPositive] using sound,
      rfl⟩
  · obtain ⟨cm, again, deferred, sound'⟩ := refresh_cold_mask_spec iR iM eR eM
      { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := n }
    rw [again] at refreshed
    obtain rfl := TcpLayerArrive.ok_inj refreshed
    exact ⟨fun _ => sound', deferred⟩

/-- The native text-arrival path can consume a previously queued FIN without
a FIN bit on the segment that fills the gap. -/
theorem arrive_text_reaches_backed_fin_with_bytes (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position textPos : U64) (lo : Nat)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (positionRun : seq.lift_seq c.recv.next seg.seq = ok position)
    (textPosRun : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPos.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - textPos.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
      BackedFinReceiveBytes lwB lwE c beforeFin seg bytes textPos ∧
      final.recv_buffer = beforeFin.recv_buffer ∧ final.early.len = 0#usize ∧
      final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
      (c.state = .Established → final.state = .CloseWait ∧ final.ack_owed = true ∧
        final.send = c.send ∧ final.congestion = c.congestion) ∧
      (∃ u : conn.Conn B E,
        (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
          arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok u ∧
        u = { c with
          incarnation.cold_mask := u.cold_mask,
          incarnation.recv := { c.recv with urgent := u.recv.urgent },
          reports := u.reports, incarnation.recv_cold := u.recv_cold } ∧
        ((seg.flags &&& arrive.URG) = 0#u8 → u = c) ∧
        beforeFin = { u with
          incarnation.ack_owed := true
          incarnation.cold_mask := beforeFin.cold_mask
          incarnation.recv := { u.recv with next := beforeFin.recv.next },
          recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
        (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length) ∧
      ∃ (ao : Bool) (tm : conn.Timers),
        final = { afterFin with
          changed := true, incarnation.ack_owed := ao, incarnation.timers := tm,
          incarnation.recv := { afterFin.recv with
            unacknowledged := core.num.U8.saturating_add afterFin.recv.unacknowledged 1#u8 } } ∧
        tm.retransmit = afterFin.timers.retransmit ∧ tm.time_wait = afterFin.timers.time_wait ∧
        tm.persist = afterFin.timers.persist ∧ tm.idle = afterFin.timers.idle ∧
        (tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
         tm = afterFin.timers) := by
  have stateSelf : { c with incarnation.state := c.state } = c := by cases c; rfl
  have stateRun : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, true) := by
    rcases state with h | h | h <;> rw [h]
  have urgent : ∃ s : conn.Conn B E,
      (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok s ∧
      s.recv.next = c.recv.next ∧ s.recv.edge = c.recv.edge ∧ s.recv_buffer = c.recv_buffer ∧
      s.recv.fin = c.recv.fin ∧ s.early = c.early ∧
      s.recv_cold.early_fin = c.recv_cold.early_fin ∧
      s.state = c.state ∧ s.send = c.send ∧ s.now = c.now ∧ s.recv.irs = c.recv.irs ∧
      s.congestion = c.congestion ∧ ((seg.flags &&& arrive.URG) = 0#u8 → s = c) ∧
      s = { c with
        incarnation.cold_mask := s.cold_mask,
        incarnation.recv := { c.recv with urgent := s.recv.urgent },
        reports := s.reports, incarnation.recv_cold := s.recv_cold } := by
    by_cases flag : ((seg.flags &&& arrive.URG) != 0#u8) = true
    · have bounded : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
        have h1 := ringWf.2.1
        have h2 := ringWf.1
        have max : Usize.max < 2 ^ 64 := by
          rw [Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
        omega
      obtain ⟨cm, up, reports, cold, run, _, _, _, _, _, _, _, _, _, _⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next
          (Nat.lt_of_le_of_lt kept.1 (Nat.lt_trans kept.2 edge))
          bounded mask
      let updated : conn.Conn B E :=
        { c with incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up },
                 reports := reports, incarnation.recv_cold := cold }
      refine ⟨updated, by simp only [flag, ↓reduceIte, run, updated],
        rfl, rfl, rfl, rfl, rfl, TcpLayerArrive.note_urgent_early_fin iR iM eR eM c _ seg _ run,
        rfl, rfl, rfl, rfl, rfl, fun noUrg => ?_, rfl⟩
      have unset : ((seg.flags &&& arrive.URG) != 0#u8) = false := by rw [noUrg]; decide
      rw [unset] at flag
      cases flag
    · exact ⟨c, by simp only [flag, Bool.false_eq_true, ↓reduceIte], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, fun _ => rfl, by cases c; rfl⟩
  obtain ⟨s, urgentRun, sNext, sEdge, sRing, sFin, sEarly, sMarker, sState, sSend, sNow, sIrs,
    sCong, sSame, sShape⟩ := urgent
  have keptS : TcpLayerArrive.KeptFin s := by
    change s.recv.next.val ≤ s.recv_cold.early_fin.val ∧ s.recv_cold.early_fin.val < s.recv.edge.val
    rw [sNext, sEdge, sMarker]
    exact kept
  obtain ⟨window, windowRun, windowVal⟩ := receive_window_total iR iM eR eM s
  change window.val = s.recv.edge.val - s.recv.next.val at windowVal
  have openWindow : window > 0#u64 := by
    change 0 < window.val
    rw [windowVal]
    exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt keptS.1 keptS.2)
  obtain ⟨whole, beforeFin, afterFin, final, taken, finish, beforeNext, beforeState,
      beforeSend, beforeNow, consumed, next, storage, finalBuffer, finalRuns, beforeFresh,
      beforeEdge, beforeIrs, finalEdge, finalIrs, finalState, finalAck, beforeCong, finalSend,
      finalCong, beforeShape, beforeRows, finalShape⟩ :=
    take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE s seg bytes textPos lo
      (by rw [sRing]; exact ringWf) (by rw [sEarly, sNext, sEdge, sRing]; exact runs)
      keptS (by rw [sEdge]; exact edge.le) (sFin.trans fresh)
      (by rw [sNext]; exact inOrder) (by rw [sNext]; exact newText) noNewFin fit
      (by rw [sEarly, sMarker, sNext, sEdge, sRing]; exact backed)
  rw [sMarker] at beforeNext next
  have nonempty : seg.text > 0#usize := by change 0 < seg.text.val; omega
  have noReset : ¬ final.recv.next ≥ seq.LIMIT := by
    change ¬ seq.LIMIT.val ≤ final.recv.next.val
    have below : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
    omega
  have storage' : BackedFinReceiveBytes lwB lwE c beforeFin seg bytes textPos := by
    simpa only [BackedFinReceiveBytes, sRing, sNext, sEdge, sEarly, sMarker] using storage
  have actualState : beforeFin.state = .Established ∨ beforeFin.state = .FinWait1 ∨
      beforeFin.state = .FinWait2 := by rw [beforeState, sState]; exact state
  have beforeBound : beforeFin.recv.next.val < seq.LIMIT.val := by
    rw [beforeNext]
    exact Nat.lt_trans kept.2 edge
  obtain ⟨ringAfterFin, runsAfterFin, edgeAfterFin, irsAfterFin⟩ :=
    arrive_fin_open_receive_frame actualState beforeFresh beforeBound finish
  have closes : c.state = .Established → final.state = .CloseWait ∧ final.ack_owed = true ∧
      final.send = c.send ∧ final.congestion = c.congestion := by
    intro established
    refine ⟨?_, finalAck (sState.trans established), ?_, ?_⟩
    all_goals
      have beforeEstablished := (beforeState.trans sState).trans established
      obtain ⟨actual, run, _, completed⟩ := arrive_fin_spec iR iM eR eM beforeFin beforeBound
      rw [finish] at run
      obtain rfl := TcpLayerArrive.ok_inj run
      obtain ⟨_, _, _, _, _, response, _⟩ := completed beforeFresh
      obtain ⟨off, on⟩ := response beforeEstablished
    · rw [finalState]
      cases idle : beforeFin.idle with
      | Off => rw [off idle]
      | On =>
        obtain ⟨_, _, same, _⟩ := on idle
        rw [same]
    · rw [finalSend]
      cases idle : beforeFin.idle with
      | Off => rw [off idle]; exact beforeSend.trans sSend
      | On =>
        obtain ⟨_, _, same, _⟩ := on idle
        rw [same]; exact beforeSend.trans sSend
    · rw [finalCong]
      cases idle : beforeFin.idle with
      | Off => rw [off idle]; exact beforeCong.trans sCong
      | On =>
        obtain ⟨_, _, same, _⟩ := on idle
        rw [same]; exact beforeCong.trans sCong
  refine ⟨beforeFin, afterFin, final, ?_, finish, beforeNext, beforeState.trans sState,
    beforeSend.trans sSend, beforeNow.trans sNow, consumed, next, storage',
    finalBuffer.trans ringAfterFin, by rw [finalRuns, runsAfterFin],
    finalEdge.trans (edgeAfterFin.trans (beforeEdge.trans sEdge)),
    finalIrs.trans (irsAfterFin.trans (beforeIrs.trans sIrs)), closes,
    ⟨s, urgentRun, sShape, sSame, beforeShape, beforeRows.trans (by rw [sEarly])⟩,
    finalShape⟩
  have noFlag : ((0#u8) != 0#u8) = false := by decide
  have urgentRun' : (if (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin) then
      arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok s := by
    simpa [fresh] using urgentRun
  unfold arrive.Conn.arrive_text
  refine (congrArg (fun result => Std.bind result _) stateRun).trans ?_
  simp only [bind_ok, uncurry_apply_pair, positionRun, arrive_has_spec, lift, textPosRun, stateSelf]
  refine (congrArg (fun result => Std.bind result _) urgentRun').trans ?_
  simp only [bind_ok, nonempty, decide_true, Bool.true_and, ↓reduceIte, windowRun, openWindow,
    taken, uncurry_apply_pair, arrive_has_spec, noNewFin, noFlag, Bool.false_and,
    Bool.false_eq_true, noReset]

theorem arrive_text_reaches_backed_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position textPos : U64) (lo : Nat)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (positionRun : seq.lift_seq c.recv.next seg.seq = ok position)
    (textPosRun : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPos.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - textPos.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 := by
  obtain ⟨beforeFin, afterFin, final, arrived, finished, atFin, beforeState, beforeSend, beforeNow,
    consumed, next, -⟩ := arrive_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c seg bytes
      position textPos lo state mask ringWf runs kept edge fresh positionRun textPosRun inOrder
      newText noNewFin fit backed
  exact ⟨beforeFin, afterFin, final, arrived, finished, atFin, beforeState, beforeSend,
    beforeNow, consumed, next⟩

theorem arrive_text_open_total_timer_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) (htext : seg.text.val < 2 ^ 62) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      -- RCV.NXT stays at most the receive edge, so the closing `reset` never runs
      (c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c'.timers.persist ≠ seq.FAR → c'.send.next = c.send.next ∧ c'.send.una = c.send.una) ∧
      c'.now = c.now ∧ c'.rtt = c.rtt ∧
      (c'.timers.retransmit = c.timers.retransmit ∨
        (c'.state = .TimeWait ∧ c'.timers.retransmit = seq.FAR) ∨
        (c'.state = .Closed ∧ c'.timers.retransmit = seq.FAR)) := by
  have hc_st : { c with incarnation.state := c.state } = c := by cases c; rfl
  have hst_m : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, true) := by
    rcases hstate with h | h | h <;> rw [h]
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
  have hsyn_le : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  have hpos_le : pos.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  obtain ⟨tpos, htpos, htposv⟩ := add_ok pos (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; omega)
  have hbuf_lt : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwfB.2.1; have h2 := hwfB.1
    have hmax_le : Usize.max < 2 ^ 64 := by
      rw [Usize.max_def]; rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
    omega
  -- Step 1: note_urgent
  have hs1 : ∃ s1 : conn.Conn B E,
      (if (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin) then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next
       else ok c) = ok s1 ∧
      s1.state = c.state ∧ ColdMaskSound s1 ∧
      (s1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      s1.recv.next = c.recv.next ∧ s1.recv.edge = c.recv.edge ∧ s1.recv_buffer = c.recv_buffer ∧
      s1.recv.fin = c.recv.fin ∧ s1.early = c.early ∧
      s1.send = c.send ∧ s1.send_buffer = c.send_buffer ∧
      s1.sacked = c.sacked ∧ s1.timers.persist = c.timers.persist ∧
      s1.timers.retransmit = c.timers.retransmit ∧ s1.now = c.now ∧ s1.rtt = c.rtt ∧
      s1.recv_cold.early_fin = c.recv_cold.early_fin := by
    by_cases hurg : (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin)
    · obtain ⟨cm1, up1, reps1, rc1, hnu, hdef1, hcms1, _, _, _, _, _, _, _, _⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next hrx_lim hbuf_lt hcms
      exact ⟨{ c with incarnation.cold_mask := cm1, incarnation.recv := { c.recv with urgent := up1 }, reports := reps1, incarnation.recv_cold := rc1 },
        by simp only [hurg, ↓reduceIte, hnu], rfl, hcms1, hdef1,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        TcpLayerArrive.note_urgent_early_fin iR iM eR eM c _ seg _ hnu⟩
    · exact ⟨c, by simp only [hurg, Bool.false_eq_true, ↓reduceIte], rfl, hcms, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, hs1_ok, h1_st, h1_cms, h1_def, h1_nxt, h1_ed, h1_buf, h1_fin, h1_ear, h1_snd, h1_sbuf, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt, h1_ef⟩ := hs1
  have hnk1 : ¬ TcpLayerArrive.KeptFin s1 := by
    unfold TcpLayerArrive.KeptFin at hnk ⊢; rw [h1_ef, h1_ed, h1_nxt]; exact hnk
  -- Step 2: take_text / zero-length check
  have hs2 : ∃ (s2 : conn.Conn B E) (whole : Bool),
      (if true && (seg.text > 0#usize) then do
        let i1 ← conn.Conn.receive_window iR iM eR eM s1
        if i1 > 0#u64 then do
          let (w1, s3) ← arrive.Conn.take_text iR iM eR eM s1 seg bytes tpos
          ok (s3, w1)
        else ok (s1, false)
       else do
        let (b2, b3) ← if tpos = s1.recv.next then ok (s1.ack_owed, true)
          else do
            let b4 ← arrive.has seg.flags arrive.FIN
            let b5 ← if b4 && (tpos > s1.recv.next) then ok true else ok s1.ack_owed
            ok (b5, false)
        ok ({ s1 with incarnation.ack_owed := b2 }, b3)) = ok (s2, whole) ∧
      s2.state = c.state ∧ ColdMaskSound s2 ∧
      (s2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      RingWf lwB s2.recv_buffer ∧
      (lwB.view s2.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      s2.recv.edge = c.recv.edge ∧ s2.recv.next.val ≤ s2.recv.edge.val ∧
      s2.recv.fin = false ∧
      (((seg.flags &&& arrive.FIN) != 0#u8 ∧ whole = true ∧ s2.recv.next.val < s2.recv.edge.val) ∨
        TcpLayerSackInv.RunsInv lwE s2.early s2.recv.next.val
          (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val)))) ∧
      (lwE.view s2.early.rows).length = (lwE.view c.early.rows).length ∧
      s2.send = c.send ∧ s2.send_buffer = c.send_buffer ∧
      s2.sacked = c.sacked ∧ s2.timers.persist = c.timers.persist ∧
      s2.timers.retransmit = c.timers.retransmit ∧ s2.now = c.now ∧ s2.rtt = c.rtt := by
    by_cases htxt : true && (seg.text > 0#usize)
    · obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM s1
      by_cases hwpos : win > 0#u64
      · have hsk_u : s1.recv.next.val - tpos.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [h1_nxt]; have := hskip_usize pos hpos; omega
        obtain ⟨whole, ao, ch, cm2, tm2, nxt2, buf2, unack2, ear2, rc2, htt,
          _, hle2, hcp2, hwf2, _, _, hear2, hcapE2, hdef2, hcms2, retransmit2, _, persist2, _, _, _, _, _⟩ :=
          take_text_total_spec iR iM eR eM lwB lwE s1 seg bytes tpos h1_cms
            (by rw [h1_buf]; exact hwfB) (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly)
            (by rw [h1_nxt, h1_ed]; exact hnext_le) (by rw [h1_ed]; omega) hat_fit hsk_u hnk1
        refine ⟨{ s1 with
            incarnation.ack_owed := ao, changed := ch, incarnation.cold_mask := cm2, incarnation.timers := tm2,
            incarnation.recv := { s1.recv with next := nxt2, unacknowledged := unack2 }, recv_buffer := buf2, early := ear2,
            incarnation.recv_cold := rc2 }, whole,
          by simp only [htxt, ↓reduceIte, hwin, bind_ok, hwpos, htt, uncurry_apply_pair],
          h1_st, hcms2, hdef2.trans h1_def, hwf2, by dsimp only; rw [hcp2, h1_buf], h1_ed,
          by dsimp only; exact hle2, h1_fin.trans hno_fin,
          by dsimp only; exact hear2, by dsimp only; rw [hcapE2, h1_ear], h1_snd, h1_sbuf, h1_sk, persist2.trans h1_persist, retransmit2.trans h1_retransmit, h1_now, h1_rtt⟩
      · refine ⟨s1, false, by simp only [htxt, ↓reduceIte, hwin, bind_ok, hwpos],
          h1_st, h1_cms, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sbuf, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
    · by_cases heq : tpos = s1.recv.next
      · refine ⟨{ s1 with incarnation.ack_owed := s1.ack_owed }, true, by simp only [htxt, Bool.false_eq_true, ↓reduceIte, heq, bind_ok, uncurry_apply_pair],
          h1_st, h1_cms, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sbuf, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
      · set ao2 := if ((seg.flags &&& arrive.FIN) != 0#u8) && (tpos > s1.recv.next) then true else s1.ack_owed
        have hao2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) && (tpos > s1.recv.next) then ok true else ok s1.ack_owed) = ok ao2 := by
          dsimp only [ao2]; split <;> rfl
        have hcms2 : ColdMaskSound { s1 with incarnation.ack_owed := ao2 } := by constructor <;> [exact h1_cms.1; exact h1_cms.2]
        refine ⟨{ s1 with incarnation.ack_owed := ao2 }, false,
          by simp only [htxt, Bool.false_eq_true, ↓reduceIte, heq, arrive_has_spec, bind_ok, hao2, uncurry_apply_pair],
          h1_st, hcms2, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sbuf, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
  obtain ⟨s2, whole, hs2_ok, h2_st, h2_cms, h2_def, h2_bwf, h2_bcap, h2_ed, h2_nle, h2_fin, h2_ear_or, h2_ecap, h2_snd, h2_sbuf, h2_sk, h2_persist, h2_retransmit, h2_now, h2_rtt⟩ := hs2
  -- Step 3: arrive_fin if FIN && whole
  have hs3 : ∃ s3 : conn.Conn B E,
      (if ((seg.flags &&& arrive.FIN) != 0#u8) && whole then
        if s2.recv.fin || (s2.recv.next < s2.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM s2
        else ok { s2 with incarnation.ack_owed := true }
       else if ((seg.flags &&& arrive.FIN) != 0#u8) && true then do
         let i2 ← tpos + UScalar.cast .U64 seg.text
         arrive.Conn.hold_fin iR iM eR eM s2 i2
       else ok s2) = ok s3 ∧
      s3.state ≠ .Closed ∧ s3.state ≠ .SynReceived ∧ ColdMaskSound s3 ∧
      (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      RingWf lwB s3.recv_buffer ∧
      (lwB.view s3.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwB.view s3.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwE.view s3.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view s3.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      s3.recv.edge = c.recv.edge ∧
      s3.recv.next.val ≤ s3.recv.edge.val ∧
      TcpLayerSackInv.RunsInv lwE s3.early s3.recv.next.val
        (min s3.recv.edge.val (s3.recv.next.val + ((lwB.view s3.recv_buffer.storage).length - s3.recv_buffer.len.val))) := by
    have h2_nc : s2.state ≠ .Closed := by rw [h2_st]; rcases hstate with h | h | h <;> (rw [h]; intro hx; cases hx)
    have h2_nsr : s2.state ≠ .SynReceived := by rw [h2_st]; rcases hstate with h | h | h <;> (rw [h]; intro hx; cases hx)
    by_cases hfw : ((seg.flags &&& arrive.FIN) != 0#u8) && whole
    · by_cases hroom : s2.recv.fin || (s2.recv.next < s2.recv.edge)
      · have live : s2.recv.next.val < seq.LIMIT.val :=
          Nat.lt_of_le_of_lt h2_nle (by rw [h2_ed]; exact hedge_lim)
        obtain ⟨s3, haf, hrf_t, hrf_f⟩ := arrive_fin_spec iR iM eR eM s2 live
        cases hrf : s2.recv.fin with
        | true => rw [h2_fin] at hrf; cases hrf
        | false =>
          obtain ⟨next1, hnxt1v, cm3, hdef3, hcms3, hest, hfw1, hfw2, hoth⟩ := hrf_f hrf
          have hroom_lt : s2.recv.next.val < s2.recv.edge.val := by simpa [hrf] using hroom
          change next1.val = s2.recv.next.val + 1 at hnxt1v
          have hnext1_le : next1.val ≤ s2.recv.edge.val := by omega
          have hcms_zero_early : ∀ (x : conn.Conn B E),
              x.early = { s2.early with len := 0#usize, dropped := 0#u64 } →
              (lwE.view x.early.rows).length = (lwE.view c.early.rows).length ∧
              TcpLayerSackInv.RunsInv lwE x.early x.recv.next.val
                (min x.recv.edge.val (x.recv.next.val + ((lwB.view x.recv_buffer.storage).length - x.recv_buffer.len.val))) := by
            intro x hx
            refine ⟨by rw [hx, h2_ecap], ?_⟩
            have h0 : x.early.len.val = 0 := by rw [hx]; rfl
            refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, fun y hy => by simp [TcpLayerSackInv.boardOf, h0] at hy⟩
            simp [TcpLayerSackInv.boardOf, h0]; trivial
          have hcms_state_eq : ∀ (x : conn.Conn B E),
              (x.state = .CloseWait ∨ x.state = .Closing ∨ x.state = .TimeWait) →
              x.tos = s2.tos → x.hop_limit = s2.hop_limit → x.ecn = s2.ecn →
              x.agreed = s2.agreed → x.send_cold = s2.send_cold → x.congestion = s2.congestion →
              x.send = s2.send → x.early = { s2.early with len := 0#usize, dropped := 0#u64 } →
              x.settings.algorithm = s2.settings.algorithm →
              x.sacked = s2.sacked → x.reopen.from_tw = s2.reopen.from_tw →
              x.retrans = s2.retrans → x.recv_cold = s2.recv_cold → x.cold_mask = cm3 →
              ColdMaskSound x := by
            intro x hxst htos hhl hecn hag hsc hcg hsnd hear hcc hsk hftw hret hrc hcm
            constructor
            · intro htx
              rw [hcm]; apply hcms3.1
              unfold coldTx at htx ⊢; dsimp only
              rw [htos, hhl, hecn, hag, hsc, hcg, hsnd, hear, hcc] at htx
              rcases hxst with hx | hx | hx <;> (rw [hx] at htx; rcases hstate with hs | hs | hs <;> (rw [h2_st, hs]; exact htx))
            · intro hrx
              rw [hcm]; apply hcms3.2
              unfold coldRx at hrx ⊢; dsimp only
              rw [hsc, hcg, hsk, hftw, hret, hecn, hag, hcc, hrc] at hrx
              exact hrx
          -- Dispatch on s2.state = Established | FinWait1 | FinWait2:
          rw [hrf] at hroom
          rcases hstate with hst | hst | hst
          · -- Established -> CloseWait
            obtain ⟨h_off, h_on⟩ := hest (h2_st.trans hst)
            have hs3_fields : s3.state = .CloseWait ∧ ColdMaskSound s3 ∧
                (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                s3.recv = { s2.recv with next := next1, fin := true } ∧
                s3.early = { s2.early with len := 0#usize, dropped := 0#u64 } ∧
                s3.recv_buffer = s2.recv_buffer ∧ s3.send_buffer = s2.send_buffer ∧ s3.sacked = s2.sacked := by
              cases hid : s2.idle with
              | Off =>
                have heq := h_off hid
                refine ⟨by rw [heq], hcms_state_eq s3 (Or.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]),
                  by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
              | On =>
                obtain ⟨_, _, heq, _, _⟩ := h_on hid
                refine ⟨by rw [heq], hcms_state_eq s3 (Or.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]),
                  by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
            obtain ⟨hst3, hcms3', hdef3', hrcv3, hearly3, hbuf3, hsnd3, hsk3⟩ := hs3_fields
            have hea := hcms_zero_early s3 hearly3
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), (by rw [hst3]; intro hx; cases hx), (by rw [hst3]; intro hx; cases hx),
              hcms3', hdef3', by rw [hbuf3]; exact h2_bwf, by rw [hbuf3]; exact h2_bcap,
              by rw [hsnd3, h2_sbuf], hea.1, by rw [hsk3, h2_sk], by rw [hrcv3]; exact h2_ed,
              ⟨by rw [hrcv3]; exact hnext1_le, hea.2⟩⟩
          · -- FinWait1 -> Closing | TimeWait
            obtain ⟨h_nq, h_snt⟩ := hfw1 (h2_st.trans hst)
            have hs3_fields : s3.state ≠ .Closed ∧ s3.state ≠ .SynReceived ∧ ColdMaskSound s3 ∧
                (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                s3.recv = { s2.recv with next := next1, fin := true } ∧
                s3.early = { s2.early with len := 0#usize, dropped := 0#u64 } ∧
                s3.recv_buffer = s2.recv_buffer ∧ s3.send_buffer = s2.send_buffer ∧ s3.sacked = s2.sacked := by
              cases hfin : s2.send.fin with
              | None | Queued =>
                obtain ⟨h_off, h_on⟩ := h_nq (by simp [hfin])
                cases hid : s2.idle with
                | Off =>
                  have heq := h_off hid
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
                | On =>
                  obtain ⟨_, _, heq, _, _⟩ := h_on hid
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
              | Sent at' =>
                obtain ⟨h_gt, h_ngt⟩ := h_snt at' hfin
                by_cases hgt : s2.send.una.val > at'.val
                · obtain ⟨_, heq, _, _, _, _, _, _⟩ := h_gt hgt
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inr (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
                · obtain ⟨h_off, h_on⟩ := h_ngt hgt
                  cases hid : s2.idle with
                  | Off =>
                    have heq := h_off hid
                    refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                      hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]),
                      by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
                  | On =>
                    obtain ⟨_, _, heq, _, _⟩ := h_on hid
                    refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                      hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]),
                      by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
            obtain ⟨hnc3, hnsr3, hcms3', hdef3', hrcv3, hearly3, hbuf3, hsnd3, hsk3⟩ := hs3_fields
            have hea := hcms_zero_early s3 hearly3
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), hnc3, hnsr3,
              hcms3', hdef3', by rw [hbuf3]; exact h2_bwf, by rw [hbuf3]; exact h2_bcap,
              by rw [hsnd3, h2_sbuf], hea.1, by rw [hsk3, h2_sk], by rw [hrcv3]; exact h2_ed,
              ⟨by rw [hrcv3]; exact hnext1_le, hea.2⟩⟩
          · -- FinWait2 -> TimeWait
            obtain ⟨_, heq, _, _, _, _, _, _⟩ := hfw2 (h2_st.trans hst)
            have hea := hcms_zero_early s3 (by rw [heq])
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), (by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
              hcms_state_eq s3 (Or.inr (Or.inr (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                (by rw [heq]) (by rw [heq]) (by rw [heq]),
              by rw [heq]; exact hdef3.trans h2_def, by rw [heq]; exact h2_bwf, by rw [heq]; exact h2_bcap,
              by rw [heq, h2_sbuf], hea.1, by rw [heq, h2_sk], by rw [heq]; exact h2_ed,
              ⟨by rw [heq]; exact hnext1_le, hea.2⟩⟩
      · have hnr : ¬ (s2.recv.next.val < s2.recv.edge.val) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hroom; exact hroom.2
        have hear2 : TcpLayerSackInv.RunsInv lwE s2.early s2.recv.next.val
            (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val))) := by
          rcases h2_ear_or with ⟨_, _, hlt⟩ | hinv
          · exact absurd hlt hnr
          · exact hinv
        have hcms3 : ColdMaskSound { s2 with incarnation.ack_owed := true } := by constructor <;> [exact h2_cms.1; exact h2_cms.2]
        refine ⟨{ s2 with incarnation.ack_owed := true }, by simp only [hfw, hroom, Bool.false_eq_true, ↓reduceIte], h2_nc, h2_nsr, hcms3, h2_def,
          h2_bwf, h2_bcap, by rw [h2_sbuf], h2_ecap, by rw [h2_sk], h2_ed, ⟨h2_nle, hear2⟩⟩
    · have hear2 : TcpLayerSackInv.RunsInv lwE s2.early s2.recv.next.val
          (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val))) := by
        rcases h2_ear_or with ⟨h1, h2, _⟩ | hinv
        · exfalso; apply hfw; simp only [Bool.and_eq_true, h1, h2, and_self]
        · exact hinv
      by_cases hhf : ((seg.flags &&& arrive.FIN) != 0#u8) = true
      · obtain ⟨i2, hi2, -⟩ := add_ok tpos (UScalar.cast .U64 seg.text) (by
          have : (UScalar.cast .U64 seg.text).val = seg.text.val := cast_u64_usize seg.text
          rw [u64_max_eq, this]; omega)
        obtain ⟨s3, hs3, hcases3⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE s2 i2 hear2.len_le
        have hwh : whole = false := by
          cases hw : whole
          · rfl
          · exfalso; apply hfw; rw [hhf, hw]; rfl
        have hrun : (do
            let at_ ← tpos + UScalar.cast .U64 seg.text
            arrive.Conn.hold_fin iR iM eR eM s2 at_) = ok s3 := by
          rw [hi2, bind_ok, hs3]
        obtain ⟨hcms3, hdef3⟩ := hold_fin_mask iR iM eR eM s2 s3 i2 hs3
        replace hcms3 := hcms3 h2_cms
        have old := TcpLayerSackInv.runsInv_to_sliceRunsOk hear2
        rcases hcases3 with ⟨e, -⟩ |
          ⟨-, -, -, index, run, hidx, hget, hend, -, ⟨hstart, tbl, n, hn, hview, e⟩ | ⟨-, _, -, e⟩⟩
        · refine ⟨s3, by simp only [hwh, hhf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hrun],
            by rw [e]; exact h2_nc, by rw [e]; exact h2_nsr, by rw [e]; exact h2_cms, by rw [e]; exact h2_def,
            by rw [e]; exact h2_bwf, by rw [e]; exact h2_bcap, by rw [e, h2_sbuf], by rw [e]; exact h2_ecap,
            by rw [e, h2_sk], by rw [e]; exact h2_ed, by rw [e]; exact ⟨h2_nle, hear2⟩⟩
        · refine ⟨s3, by simp only [hwh, hhf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hrun],
            by rw [e]; exact h2_nc, by rw [e]; exact h2_nsr, hcms3, hdef3.trans h2_def,
            by rw [e]; exact h2_bwf, by rw [e]; exact h2_bcap, by rw [e, h2_sbuf],
            by rw [e]; show (lwE.view tbl).val.length = _; rw [hview, List.length_set]; exact h2_ecap,
            by rw [e, h2_sk], by rw [e]; exact h2_ed, ?_⟩
          rw [e]
          refine ⟨h2_nle, TcpLayerSackInv.sliceRunsOk_to_runsInv ?_⟩
          show TcpLayerSackInv.SliceRunsOk (lwE.view tbl).val n.val _ _
          rw [hview, hn]
          exact TcpLayerTopDataRunsMem.sliceRunsOk_cut old index.val run i2 hidx hget hstart hend
        · refine ⟨s3, by simp only [hwh, hhf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hrun],
            by rw [e]; exact h2_nc, by rw [e]; exact h2_nsr, hcms3, hdef3.trans h2_def,
            by rw [e]; exact h2_bwf, by rw [e]; exact h2_bcap, by rw [e, h2_sbuf], by rw [e]; exact h2_ecap,
            by rw [e, h2_sk], by rw [e]; exact h2_ed, ?_⟩
          rw [e]
          refine ⟨h2_nle, TcpLayerSackInv.sliceRunsOk_to_runsInv ?_⟩
          exact ⟨hidx.le.trans old.le_len,
            fun i hi => old.bounds i (by have hi' : i < index.val := hi; omega),
            fun i hi => old.apart i (by have hi' : i + 1 < index.val := hi; omega)⟩
      · have hhf' : ((seg.flags &&& arrive.FIN) != 0#u8) = false := Bool.eq_false_iff.mpr hhf
        refine ⟨s2, by simp only [hhf', Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte], h2_nc, h2_nsr, h2_cms, h2_def,
          h2_bwf, h2_bcap, by rw [h2_sbuf], h2_ecap, by rw [h2_sk], h2_ed, ⟨h2_nle, hear2⟩⟩
  obtain ⟨s3, hs3_ok, h3_nc, -, h3_cms, h3_def, h3_bwf, h3_bcap, h3_sbcap, h3_ecap, h3_skcap, h3_ed, hnle, hear3⟩ := hs3
  have h3_frame : s3.send = c.send ∧
      (s3.timers.persist = c.timers.persist ∨ s3.timers.persist = seq.FAR) ∧
      s3.now = c.now ∧ s3.rtt = c.rtt ∧
      (s3.timers.retransmit = c.timers.retransmit ∨
        s3.state = .TimeWait ∧ s3.timers.retransmit = seq.FAR) := by
    by_cases fin : ((seg.flags &&& arrive.FIN) != 0#u8) && whole
    · by_cases room : s2.recv.fin || (s2.recv.next < s2.recv.edge)
      · have called : arrive.Conn.arrive_fin iR iM eR eM s2 = ok s3 := by
          simpa only [fin, room, ↓reduceIte] using hs3_ok
        obtain ⟨sender, timer, clock, rtt, retransmit⟩ := arrive_fin_open_timer_frame iR iM eR eM s2 s3
          (by rw [h2_st]; exact hstate) h2_fin (by rw [h2_ed] at h2_nle; omega) called
        refine ⟨sender.trans h2_snd, ?_, clock.trans h2_now, rtt.trans h2_rtt, ?_⟩
        · rcases timer with same | clear
          · exact Or.inl (same.trans h2_persist)
          · exact Or.inr clear
        · exact retransmit.imp_left (fun same => same.trans h2_retransmit)
      · have same : { s2 with incarnation.ack_owed := true } = s3 := by
          simpa only [fin, room, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] using hs3_ok
        rw [← same]
        exact ⟨h2_snd, Or.inl h2_persist, h2_now, h2_rtt, Or.inl h2_retransmit⟩
    · by_cases hhf : ((seg.flags &&& arrive.FIN) != 0#u8) = true
      · obtain ⟨i2, hi2, -⟩ := add_ok tpos (UScalar.cast .U64 seg.text) (by
          have : (UScalar.cast .U64 seg.text).val = seg.text.val := cast_u64_usize seg.text
          rw [u64_max_eq, this]; omega)
        have hwh : whole = false := by
          cases hw : whole
          · rfl
          · exfalso; apply fin; rw [hhf, hw]; rfl
        have called : arrive.Conn.hold_fin iR iM eR eM s2 i2 = ok s3 := by
          simpa only [hwh, hhf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] using hs3_ok
        obtain ⟨_, _, _, _, e⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM s2 s3 i2 called
        rw [e]
        exact ⟨h2_snd, Or.inl h2_persist, h2_now, h2_rtt, Or.inl h2_retransmit⟩
      · have hhf' : ((seg.flags &&& arrive.FIN) != 0#u8) = false := Bool.eq_false_iff.mpr hhf
        have same : s2 = s3 := by
          simpa only [hhf', Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] using hs3_ok
        rw [← same]
        exact ⟨h2_snd, Or.inl h2_persist, h2_now, h2_rtt, Or.inl h2_retransmit⟩
  obtain ⟨h3_sender, h3_persist, h3_now, h3_rtt, h3_retransmit⟩ := h3_frame
  have hrun_pre : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if s3.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM s3 else ok s3) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.state, true))).trans ?_
    · exact hst_m
    simp only [bind_ok, uncurry_apply_pair, hpos, arrive_has_spec, lift, htpos, hc_st]
    refine (congrArg (fun x => Std.bind x _) hs1_ok).trans ?_
    rw [bind_ok]
    simp only [ite_true]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [arrive_has_spec, bind_ok] using hs2_ok)).trans ?_
    simp only [bind_ok, uncurry_apply_pair, arrive_has_spec]
    refine (congrArg (fun x => Std.bind x _) hs3_ok).trans ?_
    rw [bind_ok]
  by_cases hge : s3.recv.next >= seq.LIMIT
  · -- RCV.NXT is at most the receive edge, which is below `seq.LIMIT`: the closing
    -- `reset` does not run.
    exfalso
    have hge' : seq.LIMIT.val ≤ s3.recv.next.val := hge
    have e' : s3.recv.edge.val = c.recv.edge.val := congrArg UScalar.val h3_ed
    omega
  · have hlt : s3.recv.next.val < seq.LIMIT.val := by have : ¬ (seq.LIMIT.val ≤ s3.recv.next.val) := hge; omega
    refine ⟨s3, by rw [hrun_pre]; simp only [hge, ↓reduceIte], h3_cms,
      by cases hst : s3.state with | Closed => exact absurd hst h3_nc | _ => exact h3_def,
      h3_bwf, h3_bcap, h3_sbcap, h3_ecap, h3_skcap, ⟨hlt, h3_ed, hnle, hear3⟩,
      h3_persist, (fun _ => by rw [h3_sender]; exact ⟨rfl, rfl⟩),
      h3_now, h3_rtt, h3_retransmit.imp_right Or.inl⟩


theorem arrive_text_open_total_frame_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) (htext : seg.text.val < 2 ^ 62) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state ≠ .Closed →
        c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c'.timers.persist ≠ seq.FAR → c'.send.next = c.send.next ∧ c'.send.una = c.send.una) := by
  obtain ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize,
    bounds, persist, sender, _⟩ :=
    arrive_text_open_total_timer_spec iR iM eR eM lwB lwE c seg bytes hstate hno_fin
      hcms hwfB hearly hnext_le hrx_lim hedge_lim hat_fit hskip_usize hnk htext
  exact ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize,
    fun _ => bounds, persist, sender⟩

/-- The original open receive contract with its existing caller interface. -/
theorem arrive_text_open_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) (htext : seg.text.val < 2 ^ 62) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state ≠ .Closed →
        c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)))) := by
  obtain ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize, bounds, _, _⟩ :=
    arrive_text_open_total_frame_spec iR iM eR eM lwB lwE c seg bytes hstate hno_fin
      hcms hwfB hearly hnext_le hrx_lim hedge_lim hat_fit hskip_usize hnk htext
  exact ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize, bounds⟩

/-- FIN outside the text-receiving states preserves the sender, clock and RTT.
A duplicate FIN in TIME-WAIT clears the timers while renewing TIME-WAIT. -/
theorem arrive_fin_nonreceiving_timer_frame (c : conn.Conn B E)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_fin iR iM eR eM c = ok final ∧
      final.state = c.state ∧ final.send = c.send ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) := by
  obtain ⟨final, run, duplicate, fresh⟩ := arrive_fin_spec iR iM eR eM c bounded
  refine ⟨final, run, ?_⟩
  cases received : c.recv.fin with
  | false =>
    obtain ⟨next, nextValue, mask, deferred, sound, established, wait1, wait2, other⟩ := fresh received
    have same := other state
    exact ⟨by rw [same], by rw [same], Or.inl (by rw [same]),
      by rw [same], by rw [same], Or.inl (by rw [same])⟩
  | true =>
    obtain ⟨waiting, other⟩ := duplicate received
    by_cases timeWait : c.state = .TimeWait
    · obtain ⟨timers, same, retransmit, _, clear, _⟩ := waiting timeWait
      exact ⟨by rw [same, timeWait], by rw [same], Or.inr (by rw [same]; exact clear),
        by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩
    · have same := other timeWait
      exact ⟨by rw [same], by rw [same], Or.inl (by rw [same]),
      by rw [same], by rw [same], Or.inl (by rw [same])⟩

/-- The actual nonreceiving text path includes FIN processing and the final
sequence-limit reset. A finite persist timer retains both sender cursors. -/
theorem arrive_text_nonreceiving_timer_spec (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      (final.timers.persist ≠ seq.FAR →
        final.send.next = c.send.next ∧ final.send.una = c.send.una) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        (final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) ∨
        (final.state = .Closed ∧ final.timers.retransmit = seq.FAR)) := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rcases state with same | same | same | same <;> rw [same]
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, textValue⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with incarnation.ack_owed := true }
       else ok c) = ok next ∧
      next.state = c.state ∧ next.send = c.send ∧
      (next.timers.persist = c.timers.persist ∨ next.timers.persist = seq.FAR) ∧
      next.now = c.now ∧ next.rtt = c.rtt ∧
      (next.timers.retransmit = c.timers.retransmit ∨
        next.state = .TimeWait ∧ next.timers.retransmit = seq.FAR) := by
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · by_cases room : c.recv.fin || (c.recv.next < c.recv.edge)
      · obtain ⟨next, run, sameState, sender, timer, clock, rtt, retransmit⟩ :=
          arrive_fin_nonreceiving_timer_frame iR iM eR eM c state bounded
        exact ⟨next, by simp only [fin, room, ↓reduceIte, run], sameState, sender, timer, clock, rtt, retransmit⟩
      · exact ⟨{ c with incarnation.ack_owed := true },
          by simp only [fin, room, Bool.false_eq_true, ↓reduceIte], rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
  obtain ⟨next, pendingRun, sameState, sender, timer, clock, rtt, retransmit⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, arrive_has_spec, lift, added,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with incarnation.state := c.state } : conn.Conn B E) = c := by cases c; rfl
    simp only [unchanged, bind_ok, uncurry_apply_pair, arrive_has_spec, Bool.and_true, pendingRun]
  by_cases reset : next.recv.next >= seq.LIMIT
  · have notSynReceived : next.state ≠ .SynReceived := by
      rw [sameState]
      rcases state with same | same | same | same <;> rw [same] <;> intro impossible <;> cases impossible
    obtain ⟨mask, run, deferred, sound⟩ := reset_sync_spec iR iM eR eM next notSynReceived
    have completed : ∃ final, arrive.Conn.reset iR iM eR eM next = ok final ∧
        final.now = next.now ∧ final.rtt = next.rtt ∧
        final.state = .Closed ∧ final.timers = conn.Timers.NONE :=
      ⟨_, run, rfl, rfl, rfl, rfl⟩
    obtain ⟨final, resetRun, resetClock, resetRtt, resetState, resetTimers⟩ := completed
    refine ⟨final, by rw [execute]; simp only [reset, ↓reduceIte]; exact resetRun,
      Or.inr (by simp [resetTimers, conn.Timers.NONE]), ?_,
      resetClock.trans clock, resetRtt.trans rtt,
      Or.inr (Or.inr ⟨resetState, by simp [resetTimers, conn.Timers.NONE]⟩)⟩
    intro finite
    exact False.elim (finite (by simp [resetTimers, conn.Timers.NONE]))
  · exact ⟨next, by rw [execute]; simp only [reset, Bool.false_eq_true, ↓reduceIte],
      timer, (fun _ => by rw [sender]; exact ⟨rfl, rfl⟩), clock, rtt, retransmit.imp_right Or.inl⟩

theorem arrive_text_nonreceiving_frame_spec (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      (final.timers.persist ≠ seq.FAR →
        final.send.next = c.send.next ∧ final.send.una = c.send.una) := by
  obtain ⟨final, run, timer, sender, _⟩ :=
    arrive_text_nonreceiving_timer_spec iR iM eR eM c seg bytes state bounded
  exact ⟨final, run, timer, sender⟩

/-- **The text stage of an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row is one
`OpenTextStep`** (RFC 9293 section 3.10.7.4, seventh and eighth checks;
`arrive_text`), with or without a FIN held beyond RCV.NXT: the URG step keeps
the state (`note_urgent_total_spec`); the text is held, taken, or owes an ACK
(`take_text_open_frame`); a FIN in order is taken by `arrive_fin` (first:
`arrive_fin_open_step`; after held text reached a kept FIN:
`OpenTextStep.repeat_fin`), at the edge owes an ACK, out of order is offered
to `hold_fin`; RCV.NXT stays at most the receive edge, so the closing `reset`
does not run. -/
theorem arrive_text_open_frame
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final) :
    OpenTextStep c final := by
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have bounded := Nat.lt_of_le_of_lt window edge
  have bufferBound : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have used := ring.2.1
    have storage := ring.1
    have usizeBound : Usize.max < 2 ^ 64 := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.numBits, bits]
    omega
  have notTw : c.state ≠ .TimeWait := by
    rcases state with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  unfold arrive.Conn.arrive_text at run
  obtain ⟨⟨st, takes⟩, stRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  have stTakes : st = c.incarnation.state ∧ takes = true := by
    rcases state with h | h | h <;>
      (change c.incarnation.state = _ at h
       rw [h] at stRun ⊢
       simp only [Result.ok.injEq, Prod.mk.injEq] at stRun
       exact ⟨by rw [stRun.1], by rw [stRun.2]⟩)
  obtain ⟨hst, htakes⟩ := stTakes
  subst hst
  subst htakes
  have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
  simp only [bind_ok, uncurry_apply_pair, arrive_has_spec, lift, unchanged, Bool.and_true] at run
  obtain ⟨position, liftRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  obtain ⟨textPos, posRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  obtain ⟨input, urgentRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  have inputFrame : KeepTextStep c input ∧ input.recv.next = c.recv.next ∧
      input.recv_buffer = c.recv_buffer ∧ input.early = c.early := by
    split at urgentRun
    · obtain ⟨_, _, _, _, actual, _, sound, _⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next bounded bufferBound mask
      rw [urgentRun] at actual
      obtain rfl := TcpLayerArrive.ok_inj actual
      exact ⟨⟨rfl, rfl, rfl, rfl, fun h => h, sound, window⟩, rfl, rfl, rfl⟩
    · rw [← TcpLayerArrive.ok_inj urgentRun]
      exact ⟨⟨rfl, rfl, rfl, rfl, fun h => h, mask, window⟩, rfl, rfl, rfl⟩
  obtain ⟨inputKeep, inputNext, inputRing, inputEarly⟩ := inputFrame
  have inputEdge : input.recv.edge = c.recv.edge := (tailFrame_facts inputKeep.frame).1
  have inputState : input.state = .Established ∨ input.state = .FinWait1 ∨
      input.state = .FinWait2 := by rw [inputKeep.state]; exact state
  have localSkip : input.recv.next.val - textPos.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [inputNext]
    obtain ⟨actual, lifted, value⟩ := ok_of_spec
      (lift_seq_spec c.recv.next seg.seq (by rwa [← limit]))
    rw [liftRun] at lifted
    obtain rfl := TcpLayerArrive.ok_inj lifted
    have size : 2147483648 < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
    have offset := TcpLayerArrive.add_ok position
      (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)) textPos posRun
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at value
    split at value <;> omega
  obtain ⟨⟨body, whole⟩, textRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  simp only [uncurry_apply_pair, bind_ok, arrive_has_spec] at run
  have bodyStep : OpenTextStep c body := by
    split at textRun
    · obtain ⟨wnd, _, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
      split at textRun
      · obtain ⟨⟨takenWhole, taken⟩, takeRun, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at textRun
        obtain ⟨rfl, rfl⟩ := textRun
        obtain ⟨_, result, resultRun, resultStep, _⟩ := take_text_open_frame iR iM eR eM lwB lwE
          input seg bytes textPos inputState inputKeep.sound
          (by rw [inputRing]; exact ring)
          (by rw [inputEarly, inputRing, inputNext, inputEdge]; exact runs)
          (by rw [inputNext, inputEdge]; exact window)
          (by rw [inputEdge]; exact edge.le) fits localSkip
        rw [takeRun] at resultRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj resultRun)
        exact inputKeep.then_open resultStep
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj textRun)
        exact openTextStep_of_keep inputKeep
    · simp only [↓reduceIte] at textRun
      obtain ⟨⟨owed, ws⟩, owedRun, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
      simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at textRun
      obtain ⟨rfl, _⟩ := textRun
      have owedMono : input.ack_owed = true → owed = true := by
        intro h
        split at owedRun
        · simp only [Result.ok.injEq, Prod.mk.injEq] at owedRun
          rw [← owedRun.1]
          exact h
        · split at owedRun <;> simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq] at owedRun <;>
            rw [← owedRun.1]
          exact h
      exact openTextStep_of_keep (inputKeep.trans
        ⟨rfl, rfl, rfl, rfl, owedMono, inputKeep.sound, by rw [inputEdge]; exact inputKeep.next⟩)
  have bodyEdge : body.recv.edge = c.recv.edge := (tailFrame_facts bodyStep.frame).1
  have bodyNext : body.recv.next.val ≤ body.recv.edge.val := by rw [bodyEdge]; exact bodyStep.next
  have bodyLim : body.recv.next.val < seq.LIMIT.val := Nat.lt_of_le_of_lt bodyStep.next edge
  obtain ⟨next, finRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  have nextStep : OpenTextStep c next := by
    split at finRun
    · split at finRun
      · rename_i inOrder
        rcases bodyStep.fin with ⟨bs, bf⟩ | ⟨bf, -, -⟩
        · have bodyKeep := bodyStep.toKeep bs bf notTw
          refine bodyKeep.then_open (arrive_fin_open_step iR iM eR eM (by rw [bs]; exact state)
            bodyNext ?_ bodyLim bodyStep.sound finRun)
          intro fresh
          have fresh' : body.incarnation.recv.fin = false := fresh
          simp only [fresh', Bool.false_or, decide_eq_true_eq] at inOrder
          exact inOrder
        · exact bodyStep.repeat_fin iR iM eR eM bf bodyLim finRun
      · rw [← TcpLayerArrive.ok_inj finRun]
        exact bodyStep.keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, bodyStep.sound, bodyNext⟩
    · split at finRun
      · obtain ⟨positionFin, _, finRun⟩ := TcpLayerArrive.bind_ok_inv finRun
        obtain ⟨heldMask, -⟩ := hold_fin_mask iR iM eR eM body next positionFin finRun
        obtain ⟨_, _, _, _, held⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM body next positionFin finRun
        exact bodyStep.keep ⟨by rw [held]; rfl, by rw [held], by rw [held], by rw [held],
          fun h => by rw [held]; exact h, heldMask bodyStep.sound, by rw [held]; exact bodyNext⟩
      · rw [← TcpLayerArrive.ok_inj finRun]
        exact bodyStep
  have nextBound : next.recv.next.val < seq.LIMIT.val := Nat.lt_of_le_of_lt nextStep.next edge
  split at run
  · rename_i over
    exact absurd over (Nat.not_le_of_gt nextBound)
  · rw [← TcpLayerArrive.ok_inj run]
    exact nextStep

#print axioms arrive_text_open_frame

/-- A successful receive on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row
preserves the cold mask and its RTO, except where a FIN-WAIT row enters
TIME-WAIT (`arrive_text_open_frame`; from ESTABLISHED the text stage leaves
ESTABLISHED or CLOSE-WAIT, never TIME-WAIT). -/
theorem arrive_text_established_timer_mask_frame
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) (mask : ColdMaskSound c)
    (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final) :
    final.now = c.now ∧ final.rtt = c.rtt ∧ ColdMaskSound final ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        c.state ≠ .Established ∧ final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) := by
  have step := arrive_text_open_frame iR iM eR eM lwB lwE state mask ring runs window
    edge fits run
  have facts := tailFrame_facts step.frame
  refine ⟨facts.2.2.1, facts.2.2.2, step.sound, ?_⟩
  rcases step.timer with t | ⟨tw, far⟩
  · exact Or.inl t
  · refine Or.inr ⟨?_, tw, far⟩
    intro est
    rcases step.state with e | ⟨-, e⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [tw, est] at e
      cases e
    · rw [tw] at e
      cases e
    all_goals (rw [est] at h; cases h)

#print axioms arrive_text_established_timer_mask_frame

end ConnText

#print axioms join_early_held_before_fin_spec
#print axioms join_early_held_readback
#print axioms take_text_fin_cap_readback
#print axioms take_text_reaches_backed_fin
#print axioms take_text_reaches_backed_fin_with_bytes
#print axioms take_text_with_backed_fin
#print axioms arrive_fin_open_timer_frame
#print axioms arrive_fin_nonreceiving_timer_frame
#print axioms arrive_text_reaches_backed_fin
#print axioms arrive_text_reaches_backed_fin_with_bytes
#print axioms arrive_text_open_total_timer_spec
#print axioms arrive_text_open_total_frame_spec
#print axioms arrive_text_open_total_spec
#print axioms arrive_text_nonreceiving_timer_spec
#print axioms arrive_text_nonreceiving_frame_spec
#print axioms arrive_join_held_fin_at_reached

end TcpLayerTopCloseArriveTextSpec
#print axioms TcpLayerTopCloseArriveTextSpec.take_text_fin_split
