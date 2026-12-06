import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataRunsMem
open TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcText

open TcpLayerAcceptable (lifted ok_of_spec lift_seq_spec)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat cast_usize_u64)
open TcpLayerSackInv (boardOf RunsInv)

/-! ## Byte-exact `arrive.Conn.arrive_text` for open rows (Phase 2, no-FIN) -/

theorem ringByteAt_of_write_spec {B : Type}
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
structure TakeTextBytesPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : Nat) : Prop where
  shape : c' = { c with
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
    early := c'.early }
  ring : RingWf lwB c'.recv_buffer
  storage : (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length
  start : c'.recv_buffer.start = c.recv_buffer.start
  next_lower : c.recv.next.val ≤ c'.recv.next.val
  next_upper : c'.recv.next.val ≤ c.recv.edge.val
  length : c'.recv_buffer.len.val = c.recv_buffer.len.val + (c'.recv.next.val - c.recv.next.val)
  runs : RunsInv lwE c'.early c'.recv.next.val c.recv.edge.val
  run_storage : (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length
  deferred : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val)
  ack_owed : (c.ack_owed = true → c'.ack_owed = true)
  retransmit : c'.timers.retransmit = c.timers.retransmit
  time_wait : c'.timers.time_wait = c.timers.time_wait
  persist : c'.timers.persist = c.timers.persist
  idle : c'.timers.idle = c.timers.idle
  wake : (c'.timers.wake.val =
    min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
   c'.timers = c.timers)
  covered : ∀ q, c.recv.next.val ≤ q → q < c'.recv.next.val →
    inBoard (boardOf (lwE.view c.early.rows) c.early.len) q ∨
      (max pos c.recv.next.val ≤ q ∧ q < min (pos + seg.text.val) c.recv.edge.val)
  first_gap : ¬ (inBoard (boardOf (lwE.view c.early.rows) c.early.len) c'.recv.next.val ∨
    (max pos c.recv.next.val ≤ c'.recv.next.val ∧
      c'.recv.next.val < min (pos + seg.text.val) c.recv.edge.val))
  retained : ∀ q, inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) q →
    inBoard (boardOf (lwE.view c.early.rows) c.early.len) q ∨
      (max pos c.recv.next.val ≤ q ∧ q < min (pos + seg.text.val) c.recv.edge.val)
  old_bytes : ∀ k, k < c.recv_buffer.len.val →
    ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k
  new_bytes : ∀ k, k < c'.recv.next.val - c.recv.next.val →
    let q := c.recv.next.val + k
    ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + k) =
      if inBoard (boardOf (lwE.view c.early.rows) c.early.len) q then
        ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - pos)) 0#u8).val
  queued_bytes : ∀ q, inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) q →
    let k1 := c'.recv_buffer.len.val + (q - c'.recv.next.val)
    let k0 := c.recv_buffer.len.val + (q - c.recv.next.val)
    ringByteAt lwB c'.recv_buffer k1 =
      if inBoard (boardOf (lwE.view c.early.rows) c.early.len) q then
        ringByteAt lwB c.recv_buffer k0
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - pos)) 0#u8).val

/-- The FIN marker a step leaves: the one it had, or none (`FAR`). -/
def MarkerKept {B E : Type} (c c' : conn.Conn B E) : Prop :=
  c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR

theorem noKeptFin_of_marker_frame {B E : Type} {c c' : conn.Conn B E}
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
    have horizon : seq.LIMIT.val ≤ seq.FAR.val := by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
    exact Nat.not_lt_of_ge (bounded.le.trans horizon) inside

/-- Non-empty `early` sub-branch of `take_text_nofin_bytes_spec`, factored for
modularity and fast elaboration. -/
theorem take_text_nofin_early_nonempty_spec {B E : Type}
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
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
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
    simp only [hc_u, hr1, hi7, TcpLayerHas.has_eq, hno_fin, bne_self_eq_false, Bool.false_and,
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
  refine {
    shape := by
      have hs1 : c3.recv_cold.sack_recent = c.recv_cold.sack_recent := by rw [hc3_c]
      have hs2 : c3.recv_cold.sack_recent_len = c.recv_cold.sack_recent_len := by rw [hc3_c]
      rw [hs1, hs2]
      exact hc3_c,
    ring := by rw [hc3_buf]; exact hwf_j,
    storage := by rw [hc3_buf, hst_j, hcext_buf]; exact hr1_cap,
    start := by rw [hc3_buf, hstart_j, hcext_buf, hr1_start, hst_u],
    next_lower := by rw [hc3_nxt]; clear hdo hc3_c hc_ext hc_j hc_j' hc_u hc3 hc3eq hc_jeq hc_ueq; omega,
    next_upper := by rw [hc3_nxt]; exact hle_j,
    length := hc3_len,
    runs := by rw [hc3_early, hc3_nxt]; exact hinv_j,
    run_storage := by rw [hc3_early, hcapE_j, hcext_early],
    deferred := by rw [hc3_cm]; exact hdef_j_c,
    ack_owed := fun _ => hack3 (by rw [hc_jeq]),
    retransmit := by rw [hrt3, hc_jeq, hcext_tm],
    time_wait := by rw [htw3, hc_jeq, hcext_tm],
    persist := by rw [hper3, hc_jeq, hcext_tm],
    idle := by rw [hidle3, hc_jeq, hcext_tm],
    wake := by rcases hwake3 with hw | hw; exact Or.inl hw; right; rw [hw, hc_jeq, hcext_tm],
    covered := ?_,
    first_gap := ?_,
    retained := ?_,
    old_bytes := ?_,
    new_bytes := ?_,
    queued_bytes := ?_ }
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
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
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
    simp only [hpos_u, TcpLayerHas.has_eq, hno_syn, bne_self_eq_false, hfrom0, hadd0, hrec_id,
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

theorem arrive_text_nofin_after_fin_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hnext_lt : c.recv.next.val < seq.LIMIT.val) :
    arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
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
    (simp only [h, hpos_u, TcpLayerHas.has_eq, show core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = syn_inc from rfl,
      htp, hno_fin, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, uncurry_apply_pair, hnot_lim];
     show ok { c with incarnation.state := _ } = ok c; rw [← h])

#print axioms arrive_text_nofin_after_fin_spec

end TcpLayerTopDataProcText
