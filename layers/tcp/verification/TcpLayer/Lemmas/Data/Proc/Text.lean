import TcpLayer.Lemmas.Data.Runs.Mem
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataRunsMem
open TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcText

open TcpLayerAcceptable (lifted ok_of_spec lift_seq_spec)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat cast_usize_u64)
open TcpLayerSackInv (boardOf RunsInv)

/-! ## Byte-exact `arrive.Conn.arrive_text` for open rows (Phase 2, no-FIN) -/

private theorem ringByteAt_of_write_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (data : Slice U8)
    (hwf : RingWf lw r) (hfit : data.length ≤ (lw.view r.storage).length - r.len.val) :
    ∃ taken r', ring.Ring.write bR bM r data = ok (taken, r') ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      taken.val = data.length ∧
      r'.start = r.start ∧
      r'.len.val = r.len.val + data.length ∧
      (∀ k, k < r.len.val → ringByteAt lw r' k = ringByteAt lw r k) ∧
      (∀ j, j < data.length → ringByteAt lw r' (r.len.val + j) = UInt8.ofNat (data.val.getD j 0#u8).val) := by
  obtain ⟨taken, r', hwr, hwf', hcap', htakv, hst', hlen', hrb', -⟩ := ring_write_spec lw r data hwf
  have htak_eq : taken.val = data.length := by omega
  refine ⟨taken, r', hwr, hwf', hcap', htak_eq, hst', by omega, ?_, ?_⟩
  · intro k hk
    have h1 := (ringByteAt_eq_of_ringBytes_getElem? lw r' hwf' (k := k) (by omega)).1.symm
    have h2 := (ringByteAt_eq_of_ringBytes_getElem? lw r hwf (k := k) hk).1
    have hlen_rb : (ringBytes lw r).length = r.len.val :=
      ringSlice_length (lw.view r.storage).val r.start.val r.len.val (by show 0 < (lw.view r.storage).length; have := hwf.2.1; omega)
    have hrb_k : (ringBytes lw r')[k]? = (ringBytes lw r)[k]? := by
      rw [hrb', List.getElem?_append_left (by omega)]
    have hget_eq := Option.some.inj (h1.trans (hrb_k.trans h2))
    unfold ringByteAt
    have hpos1 : (lw.view r'.storage).length ≠ 0 := by have := hwf'.2.1; omega
    have hpos2 : (lw.view r.storage).length ≠ 0 := by have := hwf.2.1; omega
    simp only [hpos1, hpos2, ↓reduceIte, hget_eq]
  · intro j hj
    have h1 := (ringByteAt_eq_of_ringBytes_getElem? lw r' hwf' (k := r.len.val + j) (by omega)).1
    have hlen_rb : (ringBytes lw r).length = r.len.val :=
      ringSlice_length (lw.view r.storage).val r.start.val r.len.val (by show 0 < (lw.view r.storage).length; have := hwf.2.1; omega)
    have hrb_j : (ringBytes lw r')[r.len.val + j]? = some (data.val.getD j 0#u8) := by
      rw [hrb', List.getElem?_append_right (by omega), hlen_rb, Nat.add_sub_cancel_left]
      have hlt_t : j < (data.val.take taken.val).length := by rw [List.length_take]; show j < min taken.val data.length; omega
      rw [List.getElem?_eq_getElem hlt_t, List.getElem_take, List.getD_eq_getElem _ _ (show j < data.val.length from hj)]
    have hget_eq := Option.some.inj (h1.symm.trans hrb_j)
    unfold ringByteAt
    have hpos1 : (lw.view r'.storage).length ≠ 0 := by have := hwf'.2.1; omega
    simp only [hpos1, ↓reduceIte, hget_eq]

/-- Postcondition of `arrive.Conn.take_text` (no-FIN segment) on an open pre-FIN row. -/
def TakeTextBytesPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : Nat) : Prop :=
  let lo_acc := max pos c.recv.next.val
  let hi_acc := min (pos + seg.text.val) c.recv.edge.val
  let b0 := boardOf (lwE.view c.early.rows) c.early.len
  let b1 := boardOf (lwE.view c'.early.rows) c'.early.len
  c' = { c with
    incarnation.ack_owed := c'.ack_owed
    changed := c'.changed
    incarnation.cold_mask := c'.cold_mask
    incarnation.timers := c'.timers
    incarnation.recv_cold := { c.recv_cold with
      early_last := c'.recv_cold.early_last
      sack_recent := c'.recv_cold.sack_recent
      sack_recent_len := c'.recv_cold.sack_recent_len
      early_fin := c'.recv_cold.early_fin }
    incarnation.recv := { c.recv with
      next := c'.recv.next
      unacknowledged := c'.recv.unacknowledged }
    recv_buffer := c'.recv_buffer
    early := c'.early } ∧
  RingWf lwB c'.recv_buffer ∧
  (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  c'.recv_buffer.start = c.recv_buffer.start ∧
  c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.next.val ≤ c.recv.edge.val ∧
  c'.recv_buffer.len.val = c.recv_buffer.len.val + (c'.recv.next.val - c.recv.next.val) ∧
  RunsInv lwE c'.early c'.recv.next.val c.recv.edge.val ∧
  (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
  (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  (c.ack_owed = true → c'.ack_owed = true) ∧
  c'.timers.retransmit = c.timers.retransmit ∧
  c'.timers.time_wait = c.timers.time_wait ∧
  c'.timers.persist = c.timers.persist ∧
  c'.timers.idle = c.timers.idle ∧
  (c'.timers.wake.val =
    min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
   c'.timers = c.timers) ∧
  (∀ q, c.recv.next.val ≤ q → q < c'.recv.next.val → inBoard b0 q ∨ (lo_acc ≤ q ∧ q < hi_acc)) ∧
  (¬ (inBoard b0 c'.recv.next.val ∨ (lo_acc ≤ c'.recv.next.val ∧ c'.recv.next.val < hi_acc))) ∧
  (∀ q, inBoard b1 q → inBoard b0 q ∨ (lo_acc ≤ q ∧ q < hi_acc)) ∧
  (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
  (∀ k, k < c'.recv.next.val - c.recv.next.val →
    let q := c.recv.next.val + k
    ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + k) =
      if inBoard b0 q then ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - pos)) 0#u8).val) ∧
  (∀ q, inBoard b1 q →
    let k1 := c'.recv_buffer.len.val + (q - c'.recv.next.val)
    let k0 := c.recv_buffer.len.val + (q - c.recv.next.val)
    ringByteAt lwB c'.recv_buffer k1 =
      if inBoard b0 q then ringByteAt lwB c.recv_buffer k0
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - pos)) 0#u8).val)

/-- The FIN marker a step leaves: the one it had, or none (`FAR`). -/
def MarkerKept {B E : Type} (c c' : conn.Conn B E) : Prop :=
  c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR

private theorem noKeptFin_of_marker_frame {B E : Type} {c c' : conn.Conn B E}
    (old : ¬ TcpLayerArrive.KeptFin c)
    (next : c.recv.next.val ≤ c'.recv.next.val) (edge : c'.recv.edge = c.recv.edge)
    (marker : c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR)
    (bounded : c.recv.edge.val < seq.LIMIT.val) :
    ¬ TcpLayerArrive.KeptFin c' ∧ MarkerKept c c' := by
  refine ⟨?_, marker⟩
  rintro ⟨ahead, inside⟩
  rw [edge] at inside
  rcases marker with same | far
  · rw [same] at ahead inside
    exact old ⟨next.trans ahead, inside⟩
  · rw [far] at inside
    have horizon : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
    exact Nat.not_lt_of_ge (bounded.le.trans horizon) inside

/-- Non-empty `early` sub-branch of `take_text_nofin_bytes_spec`, factored for
modularity and fast elaboration. -/
private theorem take_text_nofin_early_nonempty_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes s_sl : Slice U8) (pos_u : U64) (cnt off : Usize)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hle_pos : pos_u.val ≤ c.recv.next.val)
    (hsk_lt : c.recv.next.val < pos_u.val + seg.text.val)
    (hcntv : cnt.val = min (pos_u.val + seg.text.val) c.recv.edge.val - c.recv.next.val)
    (hs_sll : s_sl.length = cnt.val)
    (hs_sl_get : ∀ j, j < cnt.val →
      s_sl.val.getD j 0#u8 = bytes.val.getD (seg.at.val + (c.recv.next.val + j - pos_u.val)) 0#u8)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c3,
      (do
        let (self1, taken) ← (do
          let self2 ← arrive.Conn.write_uncovered bR bM eR eM c c.recv.next s_sl
          let r ← ring.Ring.extend bR bM self2.recv_buffer cnt
          let i7 ← self2.recv.next + UScalar.cast .U64 cnt
          let b ← arrive.has seg.flags arrive.FIN
          let c1 ←
            if (b && decide (cnt = off) && decide (i7 < self2.recv.edge)) = true then
              ok { self2 with incarnation.recv.next := i7, recv_buffer := r }
            else
              arrive.Conn.join_early_held bR bM eR eM
                { self2 with incarnation.recv.next := i7, recv_buffer := r }
          ok (c1, cnt))
        let self2 ← arrive.Conn.text_taken bR bM eR eM { self1 with changed := true }
        ok (decide (taken = off), self2)) = ok (decide (cnt = off), c3) ∧
      TakeTextBytesPost lwB lwE c c3 seg bytes pos_u.val ∧ ¬ TcpLayerArrive.KeptFin c3 ∧
        MarkerKept c c3 := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have h64_eq : U64.max = 2 ^ 64 - 1 := by
    rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits]
  set hi_acc := min (pos_u.val + seg.text.val) c.recv.edge.val
  have hcnt_eq : cnt.val = hi_acc - c.recv.next.val := hcntv
  have hhi_ge : c.recv.next.val ≤ hi_acc := by dsimp only [hi_acc]; omega
  have hhi_le : hi_acc ≤ c.recv.edge.val := by dsimp only [hi_acc]; omega
  obtain ⟨c_u, hc_u, hc_ueq, hwf_u, hcap_u, hst_u, hlen_u, -, hbuf_u, hbytes_u⟩ :=
    arrive_write_uncovered_bytes_spec lwB lwE c c.recv.next s_sl c.recv.next.val c.recv.edge.val
      hwf_rx hinv_early (Nat.le_refl _) (by omega) (by omega)
  have hcu_nxt : c_u.recv.next = c.recv.next := by rw [hc_ueq]
  have hcu_early : c_u.early = c.early := by rw [hc_ueq]
  obtain ⟨r1, hr1, hr1_st, hr1_start, hr1_wf, hr1_len⟩ := ring_extend_spec lwB c_u.recv_buffer cnt hwf_u
  have hcnt64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_usize_u64 cnt
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
    (UScalar.add_spec (x := c_u.recv.next) (y := UScalar.cast .U64 cnt) (by rw [u64_max_eq, hcu_nxt, hcnt64]; omega))
  have hi7_eq : i7.val = hi_acc := by rw [hi7v, hcu_nxt, hcnt64]; omega
  obtain ⟨c_ext, hc_ext⟩ : ∃ c_ext : conn.Conn B E,
      c_ext = { c_u with incarnation.recv.next := i7, recv_buffer := r1 } := ⟨_, rfl⟩
  have hcext_early : c_ext.early = c.early := by rw [hc_ext]; exact hcu_early
  have hcext_buf : c_ext.recv_buffer = r1 := by rw [hc_ext]
  have hcext_nxt : c_ext.recv.next = i7 := by rw [hc_ext]
  have hcext_cm : c_ext.cold_mask = c.cold_mask := by rw [hc_ext]; dsimp only; rw [hc_ueq]
  have hcext_tm : c_ext.timers = c.timers := by rw [hc_ext]; dsimp only; rw [hc_ueq]
  have hr1_cap : (lwB.view r1.storage).length = (lwB.view c.recv_buffer.storage).length := by
    rw [hr1_st, hcap_u]
  have hr1_len_eq : r1.len.val = c.recv_buffer.len.val + cnt.val := by rw [hr1_len, hlen_u]; omega
  have hhi_room_ext : c.recv.edge.val - c_ext.recv.next.val ≤
      (lwB.view c_ext.recv_buffer.storage).length - c_ext.recv_buffer.len.val := by
    rw [hcext_nxt, hcext_buf, hr1_cap, hr1_len_eq]; omega
  have hnxt_le_ext : c_ext.recv.next.val ≤ c.recv.edge.val := by rw [hcext_nxt]; omega
  obtain ⟨c_j, hc_j, hc_jeq, hwf_j, hst_j, hstart_j, hinv_j, hcapE_j, hge_j, hle_j, hlen_j, hring_j, hcov_j, hnot_j, hmem_j⟩ :=
    arrive_join_early_held_bytes_spec lwB lwE c_ext c.recv.next.val c.recv.edge.val
      (by rw [hcext_buf]; exact hr1_wf)
      (by rw [hcext_early]; exact hinv_early)
      hnxt_le_ext hhi_room_ext
  obtain ⟨c_j', hc_j', -, -, -, -, -, -, hge', -, -, hdef_j, -⟩ :=
    arrive_join_early_held_spec lwB lwE c_ext c.recv.next.val c.recv.edge.val
      (by rw [hcext_buf]; exact hr1_wf)
      (by rw [hcext_early]; exact hinv_early)
      hnxt_le_ext hhi_room_ext
  have noKept : ¬ TcpLayerArrive.KeptFin c_ext := by
    have sameFin : c_ext.recv_cold.early_fin = c.recv_cold.early_fin := by
      rw [hc_ext, hc_ueq]
    have sameEdge : c_ext.recv.edge = c.recv.edge := by rw [hc_ext, hc_ueq]
    have nextLe : c.recv.next.val ≤ c_ext.recv.next.val := by rw [hcext_nxt, hi7_eq]; exact hhi_ge
    change ¬ (c_ext.recv.next.val ≤ c_ext.recv_cold.early_fin.val ∧
      c_ext.recv_cold.early_fin.val < c_ext.recv.edge.val)
    change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
      c.recv_cold.early_fin.val < c.recv.edge.val) at hnk
    rw [sameFin, sameEdge]
    omega
  rw [TcpLayerArrive.join_nokept_ite c_ext c_j _ _ hge_j noKept] at hc_j
  rw [TcpLayerArrive.join_nokept_ite c_ext c_j' _ _ hge' noKept] at hc_j'
  have hjeq' : c_j = c_j' := TcpLayerArrive.ok_inj (hc_j.symm.trans hc_j')
  have hdef_j_c : (c_j.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hjeq', hdef_j, hcext_cm]
  obtain ⟨c3, hc3, hc3eq, hack3, hrt3, htw3, hper3, hidle3, hwake3, -⟩ :=
    arrive_text_taken_spec bR bM eR eM { c_j with changed := true }
  rw [hc_ext] at hc_j
  have hdo : (do
      let (self1, taken) ← (do
        let self2 ← arrive.Conn.write_uncovered bR bM eR eM c c.recv.next s_sl
        let r ← ring.Ring.extend bR bM self2.recv_buffer cnt
        let i7 ← self2.recv.next + UScalar.cast .U64 cnt
        let b ← arrive.has seg.flags arrive.FIN
        let c1 ←
          if (b && decide (cnt = off) && decide (i7 < self2.recv.edge)) = true then
            ok { self2 with incarnation.recv.next := i7, recv_buffer := r }
          else
            arrive.Conn.join_early_held bR bM eR eM
              { self2 with incarnation.recv.next := i7, recv_buffer := r }
        ok (c1, cnt))
      let self2 ← arrive.Conn.text_taken bR bM eR eM { self1 with changed := true }
      ok (decide (taken = off), self2)) = ok (decide (cnt = off), c3) := by
    simp only [hc_u, hr1, hi7, arrive_has_spec, hno_fin, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, hc_j, hc3, bind_ok, uncurry_apply_pair]
  have hc3_c : c3 = { c with
      incarnation.ack_owed := c3.ack_owed
      changed := c3.changed
      incarnation.cold_mask := c3.cold_mask
      incarnation.timers := c3.timers
      incarnation.recv_cold := { c.recv_cold with
        early_last := c3.recv_cold.early_last, early_fin := c3.recv_cold.early_fin }
      incarnation.recv := { c.recv with
        next := c3.recv.next
        unacknowledged := c3.recv.unacknowledged }
      recv_buffer := c3.recv_buffer
      early := c3.early } := by
    rw [hc3eq]; dsimp only; rw [hc_jeq, hc_ext]; dsimp only; rw [hc_ueq]
  have hc3_buf : c3.recv_buffer = c_j.recv_buffer := by rw [hc3eq]
  have hc3_nxt : c3.recv.next = c_j.recv.next := by rw [hc3eq]
  have hc3_early : c3.early = c_j.early := by rw [hc3eq]
  have hc3_cm : c3.cold_mask = c_j.cold_mask := by rw [hc3eq]
  have hring_c3_u : ∀ k, ringByteAt lwB c3.recv_buffer k = ringByteAt lwB c_u.recv_buffer k := by
    intro k; rw [hc3_buf, hring_j k, hcext_buf]
    exact ringByteAt_of_storage_eq lwB r1 c_u.recv_buffer k hr1_st hr1_start
  rw [hcext_nxt] at hge_j hcov_j
  rw [hcext_early] at hcov_j hnot_j hmem_j
  have hc3_len : c3.recv_buffer.len.val = c.recv_buffer.len.val + (c3.recv.next.val - c.recv.next.val) := by
    rw [hc3_buf, hc3_nxt, hlen_j, hcext_buf, hcext_nxt, hr1_len_eq]
    have h1 : c.recv.next.val ≤ i7.val := by rw [hi7_eq]; exact hhi_ge
    have h2 : i7.val ≤ c_j.recv.next.val := hge_j
    have h3 : cnt.val = i7.val - c.recv.next.val := by rw [hi7_eq]; exact hcnt_eq
    exact (by omega : ∀ a b d e f : Nat, b ≤ d → d ≤ e → f = d - b → a + f + (e - d) = a + (e - b))
      c.recv_buffer.len.val c.recv.next.val i7.val c_j.recv.next.val cnt.val h1 h2 h3
  have outputNoKept : ¬ TcpLayerArrive.KeptFin c3 ∧ MarkerKept c c3 :=
    noKeptFin_of_marker_frame hnk
      (by rw [hc3_nxt]; exact (show c.recv.next.val ≤ i7.val by rw [hi7_eq]; exact hhi_ge).trans hge_j)
      (by rw [hc3_c]) (Or.inl (by rw [hc3eq, hc_jeq, hc_ext, hc_ueq])) hedge_lt
  refine ⟨c3, hdo, ?_, outputNoKept⟩
  refine ⟨
    (by have hs1 : c3.recv_cold.sack_recent = c.recv_cold.sack_recent := by rw [hc3_c]
        have hs2 : c3.recv_cold.sack_recent_len = c.recv_cold.sack_recent_len := by rw [hc3_c]
        rw [hs1, hs2]; exact hc3_c),
    by rw [hc3_buf]; exact hwf_j,
    by rw [hc3_buf, hst_j, hcext_buf]; exact hr1_cap,
    by rw [hc3_buf, hstart_j, hcext_buf, hr1_start, hst_u],
    by rw [hc3_nxt]; clear hdo hc3_c hc_ext hc_j hc_j' hc_u hc3 hc3eq hc_jeq hc_ueq; omega,
    by rw [hc3_nxt]; exact hle_j, hc3_len,
    by rw [hc3_early, hc3_nxt]; exact hinv_j,
    by rw [hc3_early, hcapE_j, hcext_early],
    by rw [hc3_cm]; exact hdef_j_c, fun _ => hack3 (by rw [hc_jeq]),
    by rw [hrt3, hc_jeq, hcext_tm],
    by rw [htw3, hc_jeq, hcext_tm],
    by rw [hper3, hc_jeq, hcext_tm],
    by rw [hidle3, hc_jeq, hcext_tm],
    by rcases hwake3 with hw | hw; exact Or.inl hw; right; rw [hw, hc_jeq, hcext_tm],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals clear hdo hc3_c hc_ext hc_j hc_j' hc_u hc3 hc3eq hc_jeq hc_ueq hrt3 htw3 hper3 hidle3 hwake3 hack3 hdef_j hdef_j_c hjeq' hcext_cm hcext_tm
  · intro q hq1 hq2; rw [hc3_nxt] at hq2
    by_cases hlt : q < i7.val
    · right; omega
    · left; exact hcov_j q (by omega) hq2
  · rw [hc3_nxt]; rintro (h0 | ⟨_, h2⟩); exact hnot_j h0; omega
  · intro q hq; rw [hc3_early] at hq; exact Or.inl ((hmem_j q).mp hq).1
  · intro k hk; rw [hring_c3_u k]; exact hbuf_u k hk
  · intro k hk
    dsimp only
    rw [hring_c3_u]
    have hk_lt : k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
      rw [hc3_nxt] at hk; omega
    have hby := hbytes_u k hk_lt
    rw [hby]
    by_cases hin0 : inBoard (boardOf (lwE.view c.early.rows) c.early.len) (c.recv.next.val + k)
    · have hf : ¬ (c.recv.next.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < c.recv.next.val + s_sl.length ∧
          ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) (c.recv.next.val + k)) :=
        fun h => h.2.2 hin0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hin0), ite_eq_right_of_eq_false _ _ (eq_false hf)]
    · have hlt_i7 : c.recv.next.val + k < i7.val := by
        by_contra hge; rw [hc3_nxt] at hk; exact hin0 (hcov_j (c.recv.next.val + k) (by omega) (by omega))
      have hcond : c.recv.next.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < c.recv.next.val + s_sl.length ∧
          ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) (c.recv.next.val + k) :=
        ⟨by omega, by omega, hin0⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hin0), ite_eq_left_of_eq_true _ _ (eq_true hcond),
          Nat.add_sub_cancel_left, hs_sl_get k (by omega)]
  · intro q hq
    dsimp only
    rw [hc3_early] at hq
    obtain ⟨hin0, hge_q⟩ := (hmem_j q).mp hq
    have hidx_eq : c3.recv_buffer.len.val + (q - c3.recv.next.val) = c.recv_buffer.len.val + (q - c.recv.next.val) := by
      rw [hc3_len, hc3_nxt]; omega
    rw [hidx_eq, hring_c3_u, ite_eq_left_of_eq_true _ _ (eq_true hin0)]
    have hk_lt : q - c.recv.next.val < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
      obtain ⟨run0, hrun0, h1, h2⟩ := hin0
      have hbd := hinv_early.within run0 hrun0; omega
    have hby := hbytes_u (q - c.recv.next.val) hk_lt
    dsimp only at hby
    have hq_eq : c.recv.next.val + (q - c.recv.next.val) = q := by omega
    rw [hq_eq] at hby
    have hf : ¬ (c.recv.next.val ≤ q ∧ q < c.recv.next.val + s_sl.length ∧
        ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) q) := fun h => h.2.2 hin0
    rw [ite_eq_right_of_eq_false _ _ (eq_false hf)] at hby
    exact hby

/-- What `arrive_text` / `take_text` leave of a FIN kept ahead of RCV.NXT (`KeptFin`) when the
segment's text does not reach RCV.NXT in order (it starts past RCV.NXT, or all of it is below):
RCV.NXT stays, an ACK is owed for text, nothing is counted as taken, the FIN marker stays or is
forgotten (`evict_highest_run`), newly held octets lie below the FIN, and the FIN's backing run
keeps its octets while the FIN stays kept. -/
abbrev KeptOffNextPost {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c c' : conn.Conn B E) (seg : arrive.Seg) : Prop :=
  TcpLayerArrive.KeptFin c →
    c'.recv.next = c.recv.next ∧ (0 < seg.text.val → c'.ack_owed = true) ∧
    c'.recv.unacknowledged = c.recv.unacknowledged ∧
    (c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR) ∧
    (∀ q, inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) q →
      ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) q → q < c.recv_cold.early_fin.val) ∧
    (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val → c'.recv_cold.early_fin ≠ seq.FAR →
      ∀ p, held.1 ≤ p → p < held.2 → inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p)

private theorem take_text_nofin_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos_u : U64)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hskip_bound : c.recv.next.val - pos_u.val ≤ Usize.max)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c ∨
      (c.recv.next.val < pos_u.val ∨ pos_u.val + seg.text.val ≤ c.recv.next.val)) :
    ∃ whole c', arrive.Conn.take_text bR bM eR eM c seg bytes pos_u = ok (whole, c') ∧
      TakeTextBytesPost lwB lwE c c' seg bytes pos_u.val ∧
      (¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c') ∧ KeptOffNextPost lwE c c' seg ∧
      MarkerKept c c' := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hedge_u64 : c.recv.edge.val ≤ U64.max := by
    have := c.recv.edge.hBounds; rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits] at *; omega
  set lo_acc := max pos_u.val c.recv.next.val
  set hi_acc := min (pos_u.val + seg.text.val) c.recv.edge.val
  set b0 := boardOf (lwE.view c.early.rows) c.early.len
  unfold arrive.Conn.take_text
  by_cases hgt : pos_u > c.recv.next
  · have hgtv : c.recv.next.val < pos_u.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨c2, hc2, hc2eq, marker, backed2, hwf2, hcap2, hst2, hlen2, hrb2, hinv2, hcapE2, hboard2,
      hbytes2⟩ :=
      arrive_hold_early_bytes_spec lwB lwE c seg.at seg.text bytes pos_u c.recv.next.val c.recv.edge.val
        hwf_rx hinv_early (by omega) (Nat.le_refl _) (by omega) hseg hwin_le_rm rfl hedge_u64
    obtain ⟨c2', hc2', -, -, -, -, -, -, -, -, hdef2⟩ :=
      arrive_hold_early_spec lwB lwE c seg.at seg.text bytes pos_u c.recv.next.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        hwf_rx (runsInv_mono_hi hinv_early (by omega)) (by omega) (by omega) hseg (Nat.le_refl _)
        (by have := hwf_rx.1; have h64 : Usize.max ≤ 2 ^ 64 - 1 := by
              have h := usize_max_le_u64_max; simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
            rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits]; omega)
    have heq2 : c2 = c2' := TcpLayerArrive.ok_inj (hc2.symm.trans hc2')
    have hc2_nxt : c2.recv.next = c.recv.next := by rw [hc2eq]
    rw [hc2, bind_ok]
    refine ⟨false, c2, rfl, ?_, fun hnk' => (noKeptFin_of_marker_frame hnk'
      (by rw [hc2_nxt]) (by rw [hc2eq]) marker hedge_lt).1, fun kept => ?_, marker⟩
    swap
    · refine ⟨hc2_nxt, fun _ => by rw [hc2eq], by rw [hc2eq], marker, fun q hq hn => ?_, backed2⟩
      rcases hboard2 q hq with h0 | ⟨-, -, below⟩
      · exact absurd h0 hn
      · exact below kept.1
    refine ⟨by rw [hc2eq], hwf2, hcap2, hst2,
      by rw [hc2_nxt], by rw [hc2_nxt]; exact hnext_le_edge,
      by rw [hc2_nxt, hlen2]; simp, by rw [hc2_nxt]; exact hinv2, hcapE2,
      by rw [heq2]; exact hdef2, fun _ => by rw [hc2eq],
      by rw [hc2eq], by rw [hc2eq], by rw [hc2eq], by rw [hc2eq], Or.inr (by rw [hc2eq]),
      fun q h1 h2 => by rw [hc2_nxt] at h2; omega,
      by rw [hc2_nxt]; rintro (h0 | ⟨h1, _⟩); exact hnot_at_next h0; omega,
      ?_, ?_, fun k hk => by rw [hc2_nxt] at hk; omega, ?_⟩
    · intro q hq
      rcases hboard2 q hq with h0 | ⟨hp1, hp2, -⟩
      · exact Or.inl h0
      · right; omega
    · intro k hk
      have h1 := (ringByteAt_eq_of_ringBytes_getElem? lwB c2.recv_buffer hwf2 (k := k) (by rw [hlen2]; exact hk)).1.symm
      have h2 := (ringByteAt_eq_of_ringBytes_getElem? lwB c.recv_buffer hwf_rx (k := k) hk).1
      have hget_eq := Option.some.inj (h1.trans (by rw [hrb2]; exact h2))
      unfold ringByteAt
      have hpos1 : (lwB.view c2.recv_buffer.storage).length ≠ 0 := by have := hwf2.2.1; rw [hlen2] at this; omega
      have hpos2 : (lwB.view c.recv_buffer.storage).length ≠ 0 := by have := hwf_rx.2.1; omega
      simp only [hpos1, hpos2, ↓reduceIte, hget_eq]
    · intro q hq
      have hby := hbytes2 q hq
      rw [hc2_nxt, hlen2]; exact hby
  · have hle_pos : pos_u.val ≤ c.recv.next.val := by have : ¬ c.recv.next.val < pos_u.val := hgt; omega
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := c.recv.next) (y := pos_u) hle_pos)
    rw [hdiff, bind_ok]; simp only [lift, bind_ok]
    set skip := UScalar.cast .Usize diff
    have hskipv : skip.val = c.recv.next.val - pos_u.val := by
      rw [cast_u64_usize diff (by omega), hdiffv]
    by_cases hsk : skip >= seg.text
    · have hskv : seg.text.val ≤ skip.val := hsk
      simp only [hsk, ↓reduceIte]
      refine ⟨decide (skip = seg.text), { c with incarnation.ack_owed := true }, rfl, ?_, id,
        fun _ => ⟨rfl, fun _ => rfl, rfl, Or.inl rfl, fun q hq hn => absurd hq hn,
          fun held hm _ _ p h1 h2 => ⟨held, hm, h1, h2⟩⟩, Or.inl rfl⟩
      refine ⟨rfl, hwf_rx, rfl, rfl,
        Nat.le_refl _, hnext_le_edge, by simp, hinv_early, rfl, rfl, fun _ => rfl,
        rfl, rfl, rfl, rfl, Or.inr rfl,
        fun q h1 h2 => by change q < c.recv.next.val at h2; omega,
        by rintro (h0 | ⟨_, h2⟩); exact hnot_at_next h0; omega,
        fun q hq => Or.inl hq, fun _ _ => rfl, fun _ hk => by
          change _ < c.recv.next.val - c.recv.next.val at hk; omega,
        fun q hq => by dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]⟩
    · have hsk_lt : skip.val < seg.text.val := by have : ¬ seg.text.val ≤ skip.val := hsk; omega
      have hnk' : ¬ TcpLayerArrive.KeptFin c := hnk.resolve_right (by omega)
      have offPost : ∀ c' : conn.Conn B E, KeptOffNextPost lwE c c' seg :=
        fun _ kept => absurd kept hnk'
      simp only [hsk, ↓reduceIte]
      obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c
      change win.val = c.recv.edge.val - c.recv.next.val at hwinv
      obtain ⟨off, hoff, hoffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := seg.text) (y := skip) (by omega))
      obtain ⟨i2, hi2, hi2v⟩ := min64_spec (UScalar.cast .U64 off) win
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c hwf_rx
      obtain ⟨i4, hi4, hi4v⟩ := min64_spec i2 rm
      have hoff64 : (UScalar.cast .U64 off).val = off.val := cast_usize_u64 off
      have hi4_eq : i4.val = hi_acc - c.recv.next.val := by
        rw [hi4v, hi2v, hoff64, hoffv, hwinv, hrmv]; dsimp only [hi_acc]; omega
      have hi4_us : i4.val ≤ Usize.max := by have := hwf_rx.1; omega
      set cnt := UScalar.cast .Usize i4
      have hcntv : cnt.val = hi_acc - c.recv.next.val := by rw [cast_u64_usize i4 hi4_us, hi4_eq]
      have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
      have hbytes_le : bytes.length ≤ Usize.max := by
        have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
      obtain ⟨from_, hfrom, hfromv⟩ := ok_of_spec (UScalar.add_spec (x := seg.at) (y := skip) (by rw [usize_max_eq]; omega))
      obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := from_) (y := cnt) (by rw [usize_max_eq]; omega))
      obtain ⟨s_sl, hs_sl, hs_slv, hs_sll⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := from_, «end» := i5 } bytes (by change from_.val ≤ i5.val; omega) (by dsimp only; omega))
      dsimp only at hs_slv hs_sll
      have hs_sl_get : ∀ j, j < cnt.val → s_sl.val.getD j 0#u8 = bytes.val.getD (seg.at.val + (c.recv.next.val + j - pos_u.val)) 0#u8 := by
        intro j hj
        have hjs : j < s_sl.val.length := by show j < s_sl.length; omega
        have hjb : seg.at.val + (c.recv.next.val + j - pos_u.val) < bytes.val.length := by show _ < bytes.length; omega
        rw [List.getD_eq_getElem _ _ hjs, List.getD_eq_getElem _ _ hjb]
        have hg : s_sl.val[j]? = bytes.val[seg.at.val + (c.recv.next.val + j - pos_u.val)]? := by
          rw [hs_slv]; simp only [List.slice, List.getElem?_take_of_lt (by omega : j < i5.val - from_.val), List.getElem?_drop]
          congr 1; omega
        rw [List.getElem?_eq_getElem hjs, List.getElem?_eq_getElem hjb] at hg
        exact Option.some.inj hg
      simp only [hwin, hoff, hi2, hrm, hi4, hfrom, lift, bind_ok]
      dsimp only [cnt] at hi5
      by_cases hz : c.early.len = 0#usize
      · simp only [hz, ↓reduceIte]
        have hb0_nil : b0 = [] := by dsimp only [b0]; rw [hz]; exact boardOf_zero
        obtain ⟨taken, r1, hwr, hr1_wf, hr1_cap, htakv, hr1_st, hr1_len, hr1_old, hr1_new⟩ :=
          ringByteAt_of_write_spec lwB c.recv_buffer s_sl hwf_rx (by omega)
        have htak64 : (UScalar.cast .U64 taken).val = taken.val := cast_usize_u64 taken
        obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
          (UScalar.add_spec (x := c.recv.next) (y := UScalar.cast .U64 taken) (by rw [u64_max_eq]; omega))
        set c2 := { c with incarnation.recv.next := i7, recv_buffer := r1 }
        obtain ⟨c3, hc3, hc3eq, hack3, hrt3, htw3, hper3, hidle3, hwake3, -⟩ :=
          arrive_text_taken_spec bR bM eR eM { c2 with changed := true }
        dsimp only [c2] at hc3
        simp only [hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hs_sl, hwr, hi7, lift, hc3,
          bind_ok, uncurry_apply_pair]
        have hi7_eq : i7.val = hi_acc := by rw [hi7v, htak64, htakv, hs_sll]; omega
        have hc3_nxt : c3.recv.next = i7 := by rw [hc3eq]
        have hc3_early : c3.early = c.early := by rw [hc3eq]
        have hc3_buf : c3.recv_buffer = r1 := by rw [hc3eq]
        refine ⟨decide (taken = off), c3, rfl, ?_, fun _ => (noKeptFin_of_marker_frame hnk'
          (by rw [hc3_nxt]; omega) (by rw [hc3eq]) (Or.inl (by rw [hc3eq])) hedge_lt).1, offPost c3,
          Or.inl (by rw [hc3eq])⟩
        refine ⟨by rw [hc3eq], by rw [hc3_buf]; exact hr1_wf,
          by rw [hc3_buf]; exact hr1_cap, by rw [hc3_buf]; exact hr1_st,
          by rw [hc3_nxt]; omega,
          by rw [hc3_nxt]; omega,
          by rw [hc3_buf, hc3_nxt]; omega,
          by rw [hc3_early, hc3_nxt]
             have he : c.early = { c.early with len := 0#usize } := by cases hr : c.early; simp [hr] at hz; simp [hz]
             rw [he]; exact runsInv_clear lwE c.early i7.val c.recv.edge.val,
          by rw [hc3_early], by rw [hc3eq], fun ha => hack3 ha,
          hrt3, htw3, hper3, hidle3, hwake3,
          fun q h1 h2 => by rw [hc3_nxt] at h2; right; omega,
          by rw [hc3_nxt]; change ¬ (inBoard b0 i7.val ∨ _); rw [hb0_nil]; rintro (hn | ⟨_, h2⟩); exact inBoard_nil _ hn; omega,
          fun q hq => by rw [hc3_early] at hq; exact Or.inl hq,
          fun k hk => by rw [hc3_buf]; exact hr1_old k hk,
          fun k hk => ?_,
          fun q hq => by rw [hc3_early] at hq; change inBoard b0 q at hq; rw [hb0_nil] at hq; exact False.elim (inBoard_nil _ hq)⟩
        rw [hc3_nxt] at hk
        rw [hc3_buf]
        dsimp only
        have hnot0 : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) (c.recv.next.val + k) := by
          change ¬ inBoard b0 _; rw [hb0_nil]; exact inBoard_nil _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0), hr1_new k (by omega), hs_sl_get k (by omega)]
      · simp only [hz, ↓reduceIte]
        obtain ⟨room, roomRun, roomValue⟩ := TcpLayerArrive.fin_room_spec bR bM eR eM c
        change room.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
          c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at roomValue
        have countFits : (UScalar.cast .Usize i4).val ≤ room.val := by
          have size := TcpLayerArrive.usize_lt (UScalar.cast .Usize i4)
          change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
            c.recv_cold.early_fin.val < c.recv.edge.val) at hnk'
          dsimp only [cnt, hi_acc] at hcntv
          rw [roomValue]
          split <;> omega
        obtain ⟨kept, keptRun, keptValue⟩ :=
          min64_spec (UScalar.cast .U64 (UScalar.cast .Usize i4)) room
        have keptEq : UScalar.cast .Usize kept = UScalar.cast .Usize i4 := by
          apply UScalar.eq_of_val_eq
          have castValue : (UScalar.cast .U64 (UScalar.cast .Usize i4)).val =
              (UScalar.cast .Usize i4).val := cast_usize_u64 _
          have keptFits : kept.val ≤ Usize.max := by
            rw [keptValue, castValue, show (UScalar.cast .Usize i4).val = _ from hcntv]
            dsimp only [hi_acc]
            have := hwf_rx.1
            omega
          rw [cast_u64_usize kept keptFits, keptValue, castValue]
          omega
        simp only [roomRun, bind_ok, keptRun, keptEq]
        simp only [hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hs_sl, lift, bind_ok, uncurry_apply_pair]
        obtain ⟨c3, hdo, hpost, noKept⟩ := take_text_nofin_early_nonempty_spec lwB lwE c seg bytes s_sl pos_u cnt off
          hno_fin hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hle_pos (by omega) hcntv (by omega)
          hs_sl_get hnk'
        dsimp only [cnt] at hdo
        exact ⟨decide (cnt = off), c3, hdo, hpost, fun _ => noKept.1, offPost c3, noKept.2⟩

/-- Full postcondition of `arrive.Conn.arrive_text` on an open pre-FIN row (no-FIN segment). -/
def ArriveTextOpenPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) : Prop :=
  let pos := lifted c.recv.next.val seg.seq.val
  let urg_on := ((seg.flags &&& arrive.URG) != 0#u8)
  let cons := c.recv.next.val - c.recv_buffer.len.val
  let up := lifted c.recv.next.val ((seg.seq.val + seg.urgent.val) % 4294967296)
  let newUrg := if urg_on then max c.recv.urgent.val up else c.recv.urgent.val
  let notify := urg_on && decide (cons < up) && ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))
  c' = { c with
    incarnation.ack_owed := c'.ack_owed
    changed := c'.changed
    incarnation.cold_mask := c'.cold_mask
    incarnation.timers := c'.timers
    reports := c'.reports
    incarnation.recv_cold := c'.recv_cold
    incarnation.recv := { c.recv with
      next := c'.recv.next
      urgent := c'.recv.urgent
      unacknowledged := c'.recv.unacknowledged }
    recv_buffer := c'.recv_buffer
    early := c'.early } ∧
  c'.recv.urgent.val = newUrg ∧
  (urg_on = true → c'.recv_cold.consumed.val = cons) ∧
  (urg_on = false → c'.recv_cold.consumed = c.recv_cold.consumed) ∧
  c'.recv_cold.urgent_signaled = (notify || c.recv_cold.urgent_signaled) ∧
  (notify = true →
    c'.reports = { c.reports with urgent := true, urgent_remaining := c'.reports.urgent_remaining, pending := true } ∧
    c'.reports.urgent_remaining.val = newUrg - cons) ∧
  (notify = false → c'.reports = c.reports) ∧
  TakeTextBytesPost lwB lwE
    { c with
      incarnation.recv := { c.recv with urgent := c'.recv.urgent }
      reports := c'.reports
      incarnation.recv_cold := { c'.recv_cold with
        early_last := c.recv_cold.early_last
        sack_recent := c.recv_cold.sack_recent
        sack_recent_len := c.recv_cold.sack_recent_len
        early_fin := c.recv_cold.early_fin }
      incarnation.cold_mask := c.cold_mask }
    c' seg bytes pos

/-- The urgent step of `arrive_text` (`note_urgent` when URG is set, the row itself
when not) on a row before the peer's FIN: it changes only RCV.UP, the reports, the cold
receive state and the cold mask (keeping the deferred bit), as RFC 9293 section 3.10.7.4
(sixth check) reads it. -/
theorem arrive_urgent_stage_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (seg : arrive.Seg)
    (hwf_rx : RingWf lwB c.recv_buffer) (hnext_lt : c.recv.next.val < 2 ^ 62)
    (hnofin_row : c.recv.fin = false) :
    let urg_on := ((seg.flags &&& arrive.URG) != 0#u8)
    let cons := c.recv.next.val - c.recv_buffer.len.val
    let up := lifted c.recv.next.val ((seg.seq.val + seg.urgent.val) % 4294967296)
    let newUrg := if urg_on then max c.recv.urgent.val up else c.recv.urgent.val
    let notify := urg_on && decide (cons < up) && ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))
    ∃ c1,
    (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
      arrive.Conn.note_urgent bR bM eR eM c seg c.recv.next else ok c) = ok c1 ∧
    c1 = { c with
      incarnation.recv := { c.recv with urgent := c1.recv.urgent }
      reports := c1.reports
      incarnation.recv_cold := c1.recv_cold
      incarnation.cold_mask := c1.cold_mask } ∧
    c1.recv_cold.early_last = c.recv_cold.early_last ∧
    c1.recv_cold.sack_recent = c.recv_cold.sack_recent ∧
    c1.recv_cold.sack_recent_len = c.recv_cold.sack_recent_len ∧
    (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    c1.recv.urgent.val = newUrg ∧
    (urg_on = true → c1.recv_cold.consumed.val = cons) ∧
    (urg_on = false → c1.recv_cold.consumed = c.recv_cold.consumed) ∧
    c1.recv_cold.urgent_signaled = (notify || c.recv_cold.urgent_signaled) ∧
    (notify = true →
      c1.reports = { c.reports with urgent := true, urgent_remaining := c1.reports.urgent_remaining, pending := true } ∧
      c1.reports.urgent_remaining.val = newUrg - cons) ∧
    (notify = false → c1.reports = c.reports) := by
  intro urg_on cons up newUrg notify
  by_cases hu : urg_on = true
  · simp only [urg_on] at hu
    simp only [hu, ↓reduceIte]
    obtain ⟨c1, hc1, hc1eq, hcons1, hurg1, hsig1, hrep_t, hrep_f⟩ :=
      arrive_note_urgent_exact_spec bR bM eR eM c seg c.recv.next
        (by have := hwf_rx.1; have := hwf_rx.2.1; omega) hnext_lt
    obtain ⟨c1', hc1', -, hdef1, -⟩ :=
      arrive_note_urgent_spec bR bM eR eM c seg c.recv.next
        (by have := hwf_rx.1; have := hwf_rx.2.1; omega) hnext_lt
    have heq1 : c1 = c1' := TcpLayerArrive.ok_inj (hc1.symm.trans hc1')
    have hel1 : c1.recv_cold.early_last = c.recv_cold.early_last ∧
        c1.recv_cold.sack_recent = c.recv_cold.sack_recent ∧
        c1.recv_cold.sack_recent_len = c.recv_cold.sack_recent_len := by
      unfold arrive.Conn.note_urgent at hc1
      simp only [lift, bind_ok] at hc1
      obtain ⟨h_u, _, hc1⟩ := TcpLayerArrive.bind_ok_inv hc1
      obtain ⟨i2, _, hc1⟩ := TcpLayerArrive.bind_ok_inv hc1
      obtain ⟨up_u, _, hc1⟩ := TcpLayerArrive.bind_ok_inv hc1
      obtain ⟨i5, _, hc1⟩ := TcpLayerArrive.bind_ok_inv hc1
      split at hc1
      · split at hc1
        · obtain ⟨i6, _, hc1⟩ := TcpLayerArrive.bind_ok_inv hc1
          obtain ⟨c1'', hc1'', hc1''eq, -⟩ := refresh_cold_mask_spec bR bM eR eM
            { c with
              incarnation.recv := { c.recv with urgent := i5 }
              reports := { c.reports with urgent := true, urgent_remaining := i6, pending := true }
              incarnation.recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := true } }
          have h := TcpLayerArrive.ok_inj (hc1''.symm.trans hc1)
          rw [← h, hc1''eq]; exact ⟨rfl, rfl, rfl⟩
        · have h := TcpLayerArrive.ok_inj hc1
          rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · have h := TcpLayerArrive.ok_inj hc1
        rw [← h]; exact ⟨rfl, rfl, rfl⟩
    have hnot_eq : (decide (cons < up) && ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) = notify := by
      simp [notify, urg_on, hu]
    have hcons_eq : c.recv.next.val - (c.recv_buffer.len.val + if c.recv.fin = true then 1 else 0) = cons := by
      simp [cons, hnofin_row]
    refine ⟨c1, hc1, hc1eq, hel1.1, hel1.2.1, hel1.2.2, (by rw [heq1]; exact hdef1),
      (by rw [hurg1]; simp [newUrg, urg_on, hu, up]),
      (fun _ => by rw [hcons1, hcons_eq]),
      (fun hf => by dsimp only [urg_on] at hf; rw [hu] at hf; cases hf),
      (by rw [hsig1, hcons_eq, hnot_eq]),
      (fun ht => by
        have ht' : (decide (c.recv.next.val - (c.recv_buffer.len.val + if c.recv.fin = true then 1 else 0) < up) &&
            (!c.recv_cold.urgent_signaled || decide (c.recv.urgent.val < up))) = true := by
          rw [hcons_eq, hnot_eq]; exact ht
        obtain ⟨hr1, hr2⟩ := hrep_t ht'
        exact ⟨hr1, by rw [hr2, hcons_eq]; simp [newUrg, urg_on, hu, up]⟩),
      (fun hf => by
        have hf' : (decide (c.recv.next.val - (c.recv_buffer.len.val + if c.recv.fin = true then 1 else 0) < up) &&
            (!c.recv_cold.urgent_signaled || decide (c.recv.urgent.val < up))) = false := by
          rw [hcons_eq, hnot_eq]; exact hf
        exact hrep_f hf')⟩
  · have huf : urg_on = false := Bool.eq_false_iff.mpr hu
    simp only [urg_on] at huf; simp only [huf, Bool.false_eq_true, ↓reduceIte]
    have hnf : notify = false := by simp [notify, urg_on, huf]
    refine ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, (by simp [newUrg, urg_on, huf]),
      (fun ht => by dsimp only [urg_on] at ht; rw [huf] at ht; cases ht),
      (fun _ => rfl), (by simp [hnf]),
      (fun ht => by rw [hnf] at ht; cases ht), (fun _ => rfl)⟩

#print axioms arrive_urgent_stage_spec

/-- A segment without text, SYN or FIN on an ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 row before the peer's FIN, at any SEG.SEQ: `arrive_text` runs only its urgent step (`note_urgent`
when URG is set, the row itself when not). Nothing is taken, no ACK is owed
(only a FIN ahead of RCV.NXT owes one) and the FIN steps do not run (RFC 9293
section 3.10.7.4, seventh and eighth checks). -/
theorem arrive_text_empty_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) (hnofin_row : c.recv.fin = false)
    (hno_syn : (seg.flags &&& arrive.SYN) = 0#u8)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer) (hnext_lt : c.recv.next.val < 2 ^ 62)
    (htxt : ¬ seg.text > 0#usize) :
    ∃ c1, (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
        arrive.Conn.note_urgent bR bM eR eM c seg c.recv.next else ok c) = ok c1 ∧
      arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c1 := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨pos_u, hpos_u, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext_lt)
  have hadd0 : pos_u + 0#u64 = ok pos_u := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := pos_u) (y := 0#u64) (by
      have := pos_u.hBounds; have h0v : (0#u64).val = 0 := rfl
      simp only [UScalar.max, U64.max_def, U64.numBits, UScalarTy.numBits] at *; omega))
    have h0v : (0#u64).val = 0 := rfl
    rw [hz]; congr 1; exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨c1, hc1, hc1eq, -⟩ := arrive_urgent_stage_spec lwB c seg hwf_rx hnext_lt hnofin_row
  refine ⟨c1, hc1, ?_⟩
  have hc1_next : c1.recv.next = c.recv.next := by rw [hc1eq]
  have hc1_lim : ¬ (c1.recv.next >= seq.LIMIT) := fun h => by
    have : seq.LIMIT.val ≤ c1.recv.next.val := h
    rw [hc1_next] at this; omega
  have hrec_id : { c with incarnation.state := c.state } = c := rfl
  have hfrom0 : core.convert.num.FromU64Bool.from false = 0#u64 := rfl
  have hrec_id2 : { c1 with incarnation.ack_owed := c1.ack_owed } = c1 := rfl
  have hstate_run : ∀ s : conn.State, s = c.state →
      (do
        let position ← seq.lift_seq c.recv.next seg.seq
        let b ← arrive.has seg.flags arrive.SYN
        let i ← lift (core.convert.num.FromU64Bool.from b)
        let text_pos ← position + i
        let b1 ← arrive.has seg.flags arrive.URG
        let self1 ← if (b1 && true) && decide (¬ c.recv.fin = true) then
          arrive.Conn.note_urgent bR bM eR eM { c with incarnation.state := s } seg c.recv.next
        else ok { c with incarnation.state := s }
        let (self2, whole) ← if true && (seg.text > 0#usize) then do
          let i1 ← conn.Conn.receive_window bR bM eR eM self1
          if i1 > 0#u64 then do
            let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM self1 seg bytes text_pos
            ok (self3, whole1)
          else ok (self1, false)
        else
          if True then do
            let (b2, b3) ←
              if text_pos = self1.recv.next then ok (self1.ack_owed, true)
              else do
                let b4 ← arrive.has seg.flags arrive.FIN
                let b5 ← if b4 && (text_pos > self1.recv.next) then ok true else ok self1.ack_owed
                ok (b5, false)
            ok ({ self1 with incarnation.ack_owed := b2 }, b3)
          else ok (self1, true)
        let b2 ← arrive.has seg.flags arrive.FIN
        let self3 ← if b2 && whole then
          if self2.recv.fin || (self2.recv.next < self2.recv.edge) then
            arrive.Conn.arrive_fin bR bM eR eM self2
          else ok { self2 with incarnation.ack_owed := true }
        else if b2 && true then do
          let len ← lift (UScalar.cast .U64 seg.text)
          let finAt ← text_pos + len
          arrive.Conn.hold_fin bR bM eR eM self2 finAt
        else ok self2
        if self3.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM self3 else ok self3) =
        ok c1 := by
    intro s hs; subst hs
    simp only [hpos_u, arrive_has_spec, hno_syn, bne_self_eq_false, hfrom0, hadd0, hrec_id,
      Bool.and_true, Bool.true_and, hnofin_row,
      Bool.false_eq_true, not_false_eq_true, decide_true, lift, bind_ok]
    rw [hc1, bind_ok]
    simp only [htxt, decide_false, Bool.false_eq_true, ↓reduceIte, hno_fin, bne_self_eq_false,
      Bool.false_and, bind_ok]
    by_cases hp : pos_u = c1.recv.next
    · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair, hrec_id2, Bool.false_and,
        Bool.false_eq_true, hc1_lim]
    · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair, hrec_id2, Bool.false_and,
        Bool.false_eq_true, hc1_lim]
  cases hst' : c.state with
  | Established | FinWait1 | FinWait2 =>
    simp only [arrive.Conn.arrive_text, hst', bind_ok, uncurry_apply_pair]
    exact hstate_run _ hst'.symm
  | _ => rw [hst'] at hst; rcases hst with h | h | h <;> cases h

#print axioms arrive_text_empty_open_spec

/-- Exact byte + board + urgent specification of `arrive.Conn.arrive_text` for a
pre-FIN open data row (`Established | FinWait1 | FinWait2`, `c.recv.fin = false`)
on a no-FIN segment (`(seg.flags &&& arrive.FIN) = 0#u8`), with no FIN kept ahead of RCV.NXT
or with text that does not reach RCV.NXT in order (`KeptOffNextPost`). -/
theorem arrive_text_open_bytes_marker {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hnofin_row : c.recv.fin = false)
    (hno_syn : (seg.flags &&& arrive.SYN) = 0#u8)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hoff : ¬ TcpLayerArrive.KeptFin c ∨
      (c.recv.next.val < lifted c.recv.next.val seg.seq.val ∨
        lifted c.recv.next.val seg.seq.val + seg.text.val ≤ c.recv.next.val)) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      ArriveTextOpenPost lwB lwE c c' seg bytes ∧
      (¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c') ∧ KeptOffNextPost lwE c c' seg ∧
      MarkerKept c c' := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos_u, hpos_u, hpos_uv⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext_lt)
  have hadd0 : pos_u + 0#u64 = ok pos_u := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := pos_u) (y := 0#u64) (by
      have := pos_u.hBounds; have h0v : (0#u64).val = 0 := rfl
      simp only [UScalar.max, U64.max_def, U64.numBits, UScalarTy.numBits] at *; omega))
    have h0v : (0#u64).val = 0 := rfl
    rw [hz]; congr 1; exact UScalar.eq_of_val_eq (by omega)
  have hskip_bound : c.recv.next.val - pos_u.val ≤ Usize.max := by
    have h231 : 2 ^ 31 ≤ Usize.max := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
    unfold lifted TcpLayerAcceptable.dist at hpos_uv; split at hpos_uv <;> omega
  set urg_on := ((seg.flags &&& arrive.URG) != 0#u8)
  set cons := c.recv.next.val - c.recv_buffer.len.val
  set up := lifted c.recv.next.val ((seg.seq.val + seg.urgent.val) % 4294967296)
  set newUrg := if urg_on then max c.recv.urgent.val up else c.recv.urgent.val
  set notify := urg_on && decide (cons < up) && ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))
  have hstep_body : ∀ (s : conn.State), s = c.state →
      ∃ c', (do
        let position ← seq.lift_seq c.recv.next seg.seq
        let b ← arrive.has seg.flags arrive.SYN
        let i ← lift (core.convert.num.FromU64Bool.from b)
        let text_pos ← position + i
        let b1 ← arrive.has seg.flags arrive.URG
        let self1 ← if (b1 && true) && decide (¬ c.recv.fin = true) then
          arrive.Conn.note_urgent bR bM eR eM { c with incarnation.state := s } seg c.recv.next
        else ok { c with incarnation.state := s }
        let (self2, whole) ← if true && (seg.text > 0#usize) then do
          let i1 ← conn.Conn.receive_window bR bM eR eM self1
          if i1 > 0#u64 then do
            let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM self1 seg bytes text_pos
            ok (self3, whole1)
          else ok (self1, false)
        else
          if True then do
            let (b2, b3) ←
              if text_pos = self1.recv.next then ok (self1.ack_owed, true)
              else do
                let b4 ← arrive.has seg.flags arrive.FIN
                let b5 ← if b4 && (text_pos > self1.recv.next) then ok true else ok self1.ack_owed
                ok (b5, false)
            ok ({ self1 with incarnation.ack_owed := b2 }, b3)
          else ok (self1, true)
        let b2 ← arrive.has seg.flags arrive.FIN
        let self3 ← if b2 && whole then
          if self2.recv.fin || (self2.recv.next < self2.recv.edge) then
            arrive.Conn.arrive_fin bR bM eR eM self2
          else ok { self2 with incarnation.ack_owed := true }
        else if b2 && true then do
          let len ← lift (UScalar.cast .U64 seg.text)
          let finAt ← text_pos + len
          arrive.Conn.hold_fin bR bM eR eM self2 finAt
        else ok self2
        if self3.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM self3 else ok self3) = ok c' ∧
        ArriveTextOpenPost lwB lwE c c' seg bytes ∧
        (¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c') ∧ KeptOffNextPost lwE c c' seg ∧
        MarkerKept c c' := by
    intro s hs; subst hs
    have hrec_id : { c with incarnation.state := c.state } = c := rfl
    have hfrom0 : core.convert.num.FromU64Bool.from false = 0#u64 := rfl
    simp only [hpos_u, arrive_has_spec, hno_syn, bne_self_eq_false, hfrom0, hadd0, hrec_id,
      Bool.and_true, Bool.true_and, hnofin_row,
      Bool.false_eq_true, not_false_eq_true, decide_true, lift, bind_ok]
    have hurg : ∃ c1,
        (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
          arrive.Conn.note_urgent bR bM eR eM c seg c.recv.next else ok c) = ok c1 ∧
        c1 = { c with
          incarnation.recv := { c.recv with urgent := c1.recv.urgent }
          reports := c1.reports
          incarnation.recv_cold := c1.recv_cold
          incarnation.cold_mask := c1.cold_mask } ∧
        c1.recv_cold.early_last = c.recv_cold.early_last ∧
        c1.recv_cold.sack_recent = c.recv_cold.sack_recent ∧
        c1.recv_cold.sack_recent_len = c.recv_cold.sack_recent_len ∧
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        c1.recv.urgent.val = newUrg ∧
        (urg_on = true → c1.recv_cold.consumed.val = cons) ∧
        (urg_on = false → c1.recv_cold.consumed = c.recv_cold.consumed) ∧
        c1.recv_cold.urgent_signaled = (notify || c.recv_cold.urgent_signaled) ∧
        (notify = true →
          c1.reports = { c.reports with urgent := true, urgent_remaining := c1.reports.urgent_remaining, pending := true } ∧
          c1.reports.urgent_remaining.val = newUrg - cons) ∧
        (notify = false → c1.reports = c.reports) :=
      arrive_urgent_stage_spec lwB c seg hwf_rx hnext_lt hnofin_row
    obtain ⟨c1, hc1, hc1eq, hel1, hsr1, hsrl1, hdef1, hurg1, hcons1_t, hcons1_f, hsig1, hrep1_t, hrep1_f⟩ := hurg
    have hc1_early_fin : c1.recv_cold.early_fin = c.recv_cold.early_fin := by
      split at hc1
      · exact TcpLayerArrive.note_urgent_early_fin bR bM eR eM c c1 seg _ hc1
      · rw [← TcpLayerArrive.ok_inj hc1]
    rw [hc1, bind_ok]
    simp only [hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hc1_next : c1.recv.next = c.recv.next := by rw [hc1eq]
    have hc1_edge : c1.recv.edge = c.recv.edge := by rw [hc1eq]
    have hc1_buf : c1.recv_buffer = c.recv_buffer := by rw [hc1eq]
    have hc1_early : c1.early = c.early := by rw [hc1eq]
    have keptIff : TcpLayerArrive.KeptFin c1 ↔ TcpLayerArrive.KeptFin c := by
      change (c1.recv.next.val ≤ c1.recv_cold.early_fin.val ∧
        c1.recv_cold.early_fin.val < c1.recv.edge.val) ↔ _
      rw [hc1_next, hc1_early_fin, hc1_edge]
      rfl
    have selfOff : seg.text.val = 0 → KeptOffNextPost lwE c1 c1 seg := fun h0 _ =>
      ⟨rfl, fun hp => absurd hp (by omega), rfl, Or.inl rfl, fun _ hq hn => absurd hq hn,
        fun held hm _ _ _ h1 h2 => ⟨held, hm, h1, h2⟩⟩
    have hfinish : ∀ (c2 : conn.Conn B E),
        TakeTextBytesPost lwB lwE c1 c2 seg bytes pos_u.val →
        (¬ TcpLayerArrive.KeptFin c1 → ¬ TcpLayerArrive.KeptFin c2) → KeptOffNextPost lwE c1 c2 seg →
        MarkerKept c1 c2 →
        ∃ c', (if c2.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM c2 else ok c2) = ok c' ∧
          ArriveTextOpenPost lwB lwE c c' seg bytes ∧
          (¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c') ∧ KeptOffNextPost lwE c c' seg ∧
          MarkerKept c c' := by
      intro c2 hpost2 noKeptOutput off2 mark2
      obtain ⟨hc2eq, hwf2, hcap2, hst2, hge2, hle2, hlen2, hinv2, hcapE2, hdef2, hack2,
        hrt2, htw2, hper2, hidle2, hwake2, hcov2, hstop2, hb1_2, hold2, hnew2, hearly2⟩ := hpost2
      have hnot_lim : ¬ (c2.recv.next >= seq.LIMIT) := fun h => by
        have : seq.LIMIT.val ≤ c2.recv.next.val := h; rw [hc1_edge] at hle2; omega
      simp only [hnot_lim, ↓reduceIte]
      have hc2_c : c2 = { c with
          incarnation.ack_owed := c2.ack_owed
          changed := c2.changed
          incarnation.cold_mask := c2.cold_mask
          incarnation.timers := c2.timers
          reports := c2.reports
          incarnation.recv_cold := c2.recv_cold
          incarnation.recv := { c.recv with
            next := c2.recv.next
            urgent := c2.recv.urgent
            unacknowledged := c2.recv.unacknowledged }
          recv_buffer := c2.recv_buffer
          early := c2.early } := by
        rw [hc2eq]; dsimp only; rw [hc1eq]
      have hc2_urg : c2.recv.urgent = c1.recv.urgent := by rw [hc2eq]
      have hc2_rep : c2.reports = c1.reports := by rw [hc2eq]
      have hc2_cons : c2.recv_cold.consumed = c1.recv_cold.consumed := by rw [hc2eq]
      have hc2_sig : c2.recv_cold.urgent_signaled = c1.recv_cold.urgent_signaled := by rw [hc2eq]
      have hc2_rc_eq : { c2.recv_cold with
          early_last := c.recv_cold.early_last
          sack_recent := c.recv_cold.sack_recent
          sack_recent_len := c.recv_cold.sack_recent_len
          early_fin := c.recv_cold.early_fin } = c1.recv_cold := by
        rw [hc2eq]; cases hrc : c1.recv_cold
        simp [hrc] at hel1 hsr1 hsrl1 hc1_early_fin
        simp [hel1, hsr1, hsrl1, hc1_early_fin]
      have hc1_view : { c with
          incarnation.recv := { c.recv with urgent := c2.recv.urgent }
          reports := c2.reports
          incarnation.recv_cold := { c2.recv_cold with
            early_last := c.recv_cold.early_last
            sack_recent := c.recv_cold.sack_recent
            sack_recent_len := c.recv_cold.sack_recent_len
            early_fin := c.recv_cold.early_fin }
          incarnation.cold_mask := c.cold_mask } = { c1 with incarnation.cold_mask := c.cold_mask } := by
        rw [hc2_urg, hc2_rep, hc2_rc_eq]; rw [hc1eq]
      refine ⟨c2, rfl, ?_, fun h => noKeptOutput (fun k => h (keptIff.mp k)), ?_, by
        unfold MarkerKept; rw [← hc1_early_fin]; exact mark2⟩
      swap
      · intro kept
        obtain ⟨n2, a2, u2, m2, q2, b2⟩ := off2 (keptIff.mpr kept)
        refine ⟨n2.trans hc1_next, a2, u2.trans (by rw [hc1eq]), by rw [hc1_early_fin] at m2; exact m2,
          ?_, ?_⟩
        · rw [hc1_early, hc1_early_fin] at q2; exact q2
        · rw [hc1_early, hc1_early_fin] at b2; exact b2
      refine ⟨hc2_c, by rw [hc2_urg]; exact hurg1,
        fun ht => by rw [hc2_cons]; exact hcons1_t ht,
        fun hf => by rw [hc2_cons]; exact hcons1_f hf,
        by rw [hc2_sig]; exact hsig1,
        fun ht => by rw [hc2_rep]; exact hrep1_t ht,
        fun hf => by rw [hc2_rep]; exact hrep1_f hf, ?_⟩
      rw [hc1_view, ← hpos_uv]
      refine ⟨by rw [hc2eq], hwf2, hcap2, hst2, hge2, hle2, hlen2, hinv2, hcapE2,
        by rw [hdef2]; exact hdef1, hack2, hrt2, htw2, hper2, hidle2, hwake2,
        hcov2, hstop2, hb1_2, hold2, hnew2, hearly2⟩
    by_cases htxt : seg.text > 0#usize
    · simp only [htxt, decide_true, ↓reduceIte]
      obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec bR bM eR eM c1
      rw [hrwin, bind_ok]
      by_cases hwpos : rwin > 0#u64
      · simp only [hwpos, ↓reduceIte]
        obtain ⟨whole, c2, htk, hpost2, noKeptOutput, off2, mark2⟩ := take_text_nofin_bytes_spec lwB lwE c1 seg bytes pos_u hno_fin
          (by rw [hc1_buf]; exact hwf_rx) (by rw [hc1_early, hc1_next, hc1_edge]; exact hinv_early)
          (by rw [hc1_edge, hc1_next, hc1_buf]; exact hwin_le_rm)
          (by rw [hc1_next, hc1_edge]; exact hnext_le_edge) (by rw [hc1_edge]; exact hedge_lt)
          (by rw [hc1_next]; exact hskip_bound) (by rw [hc1_early, hc1_next]; exact hnot_at_next) hseg
          (hoff.imp (fun h k => h (keptIff.mp k)) (fun h => by rw [hc1_next, hpos_uv]; exact h))
        simp only [htk, bind_ok, uncurry_apply_pair]
        exact hfinish c2 hpost2 noKeptOutput off2 mark2
      · simp only [hwpos, ↓reduceIte, bind_ok, uncurry_apply_pair]
        have hedge_eq : c1.recv.edge.val = c1.recv.next.val := by
          have h0 : ¬ (0 < rwin.val) := hwpos
          rw [hc1_next, hc1_edge] at hrwinv ⊢; omega
        have hc1_nv : c1.recv.next.val = c.recv.next.val := by rw [hc1_next]
        have hc1_ev : c1.recv.edge.val = c.recv.edge.val := by rw [hc1_edge]
        have hpost_c1 : TakeTextBytesPost lwB lwE c1 c1 seg bytes pos_u.val := by
          refine ⟨rfl, by rw [hc1_buf]; exact hwf_rx, rfl, rfl, Nat.le_refl _,
            by rw [hc1_next, hc1_edge]; exact hnext_le_edge, by simp,
            by rw [hc1_early, hc1_next, hc1_edge]; exact hinv_early, rfl, rfl, fun h => h,
            rfl, rfl, rfl, rfl, Or.inr rfl,
            fun _ h1 h2 => by omega,
            by rw [hc1_early, hc1_next]; rintro (h0 | ⟨h1, h2⟩); exact hnot_at_next h0; omega,
            fun _ hq => Or.inl hq, fun _ _ => rfl, fun _ hk => by omega,
            fun q hq => by dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]⟩
        exact hfinish c1 hpost_c1 id (fun kept => absurd kept (fun k => by
          change c1.recv.next.val ≤ c1.recv_cold.early_fin.val ∧
            c1.recv_cold.early_fin.val < c1.recv.edge.val at k
          omega)) (Or.inl rfl)
    · have htxt0 : seg.text.val = 0 := by have : ¬ 0 < seg.text.val := htxt; omega
      simp only [htxt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpost_c1 : TakeTextBytesPost lwB lwE c1 c1 seg bytes pos_u.val := by
        refine ⟨rfl, by rw [hc1_buf]; exact hwf_rx, rfl, rfl, Nat.le_refl _,
          by rw [hc1_next, hc1_edge]; exact hnext_le_edge, by simp,
          by rw [hc1_early, hc1_next, hc1_edge]; exact hinv_early, rfl, rfl, fun h => h,
          rfl, rfl, rfl, rfl, Or.inr rfl,
          fun _ h1 h2 => by omega,
          by rw [hc1_early, hc1_next]; rintro (h0 | ⟨h1, h2⟩); exact hnot_at_next h0; omega,
          fun _ hq => Or.inl hq, fun _ _ => rfl, fun _ hk => by omega,
          fun q hq => by dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]⟩
      by_cases hp : pos_u = c1.recv.next
      · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
        have hrec_id2 : { c1 with incarnation.ack_owed := c1.ack_owed } = c1 := rfl
        rw [hrec_id2]; exact hfinish c1 hpost_c1 id (selfOff htxt0) (Or.inl rfl)
      · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
        have hrec_id2 : { c1 with incarnation.ack_owed := c1.ack_owed } = c1 := rfl
        rw [hrec_id2]; exact hfinish c1 hpost_c1 id (selfOff htxt0) (Or.inl rfl)
  cases hst : c.state with
  | Established | FinWait1 | FinWait2 =>
    simp only [arrive.Conn.arrive_text, hst, bind_ok, uncurry_apply_pair]
    exact hstep_body _ hst.symm
  | _ => rcases hstate with h | h | h <;> rw [hst] at h <;> cases h

/-- Exact byte + board + urgent specification of `arrive.Conn.arrive_text` for a
pre-FIN open data row (`Established | FinWait1 | FinWait2`, `c.recv.fin = false`)
on a no-FIN segment (`(seg.flags &&& arrive.FIN) = 0#u8`). -/
theorem arrive_text_nofin_open_bytes_with_fin_frame {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hnofin_row : c.recv.fin = false)
    (hno_syn : (seg.flags &&& arrive.SYN) = 0#u8)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      ArriveTextOpenPost lwB lwE c c' seg bytes ∧ ¬ TcpLayerArrive.KeptFin c' ∧ MarkerKept c c' := by
  obtain ⟨c', run, post, noKept, -, mark⟩ := arrive_text_open_bytes_marker lwB lwE c seg bytes hstate
    hnofin_row hno_syn hno_fin hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hnot_at_next hseg
    (Or.inl hnk)
  exact ⟨c', run, post, noKept hnk, mark⟩

/-- Post-FIN `arrive.Conn.arrive_text` (`CloseWait | Closing | LastAck | TimeWait`,
no-FIN segment): leaves the connection completely unchanged (`ok c`). -/
theorem arrive_text_nofin_open_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hnofin_row : c.recv.fin = false)
    (hno_syn : (seg.flags &&& arrive.SYN) = 0#u8)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      ArriveTextOpenPost lwB lwE c c' seg bytes := by
  obtain ⟨final, run, post, _⟩ :=
    arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c seg bytes hstate hnofin_row hno_syn hno_fin
      hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hnot_at_next hseg hnk
  exact ⟨final, run, post⟩

theorem arrive_text_nofin_after_fin_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hnext_lt : c.recv.next.val < seq.LIMIT.val) :
    arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨pos_u, hpos_u, hpos_uv⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
  have hpos_bd : pos_u.val ≤ c.recv.next.val + 2 ^ 31 := by
    unfold lifted TcpLayerAcceptable.dist at hpos_uv; split at hpos_uv <;> omega
  set syn_inc : U64 := core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)
  have hinc_bd : syn_inc.val ≤ 1 := by
    dsimp only [syn_inc]; cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨tp, htp, -⟩ := ok_of_spec (UScalar.add_spec (x := pos_u) (y := syn_inc) (by
    simp only [UScalar.max, U64.max_def, U64.numBits, UScalarTy.numBits]; omega))
  have hnot_lim : ¬ (c.recv.next >= seq.LIMIT) := fun h => by have : seq.LIMIT.val ≤ c.recv.next.val := h; omega
  unfold arrive.Conn.arrive_text
  rcases hstate with h | h | h | h <;>
    (simp only [h, hpos_u, arrive_has_spec, show core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = syn_inc from rfl,
      htp, hno_fin, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, uncurry_apply_pair, hnot_lim];
     show ok { c with incarnation.state := _ } = ok c; rw [← h])

#print axioms arrive_text_open_bytes_marker
#print axioms arrive_text_nofin_open_bytes_with_fin_frame
#print axioms arrive_text_nofin_open_bytes_spec
#print axioms arrive_text_nofin_after_fin_spec

end TcpLayerTopDataProcText
