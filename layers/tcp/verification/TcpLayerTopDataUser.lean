import TcpLayerTopDataRing

/-! # Per-function `*_spec` lemmas for `user.Conn` and `Tcp.{host_send, host_receive}`

Total, invariant-independent per-function specifications for:
* `seq.min64`, `seq.max64`, `conn.Timers.settle`, `conn.Conn.set_ack`
* `conn.Conn.refresh_cold_mask`, `conn.Conn.receive_window`, `conn.Conn.room`,
  `conn.Conn.update_step`
* `user.Conn.receive`, `user.Conn.consume_cold`, `user.Conn.consume`
* `user.Conn.send_refusal`, `user.Conn.send_data`
* `Tcp.host_receive`, `Tcp.host_send`

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUser

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)

/-! ## Scalar and timer helpers -/

theorem min64_spec (a b : U64) :
    ∃ v : U64, seq.min64 a b = ok v ∧ v.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hv : a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩
  · have hv : ¬ a.val < b.val := h
    exact ⟨b, by simp [h], by omega⟩

theorem max64_spec (a b : U64) :
    ∃ v : U64, seq.max64 a b = ok v ∧ v.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a < b
  · have hv : a.val < b.val := h
    exact ⟨b, by simp [h], by omega⟩
  · have hv : ¬ a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩

theorem timers_settle_spec (t : conn.Timers) :
    ∃ t', conn.Timers.settle t = ok t' ∧
      t' = { t with wake := t'.wake } ∧
      t'.wake.val =
        min t.retransmit.val
          (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  unfold conn.Timers.settle
  obtain ⟨f, hf, hfv⟩ := min64_spec t.retransmit t.persist
  obtain ⟨s, hs, hsv⟩ := min64_spec t.time_wait t.ack
  obtain ⟨i, hi, hiv⟩ := min64_spec f s
  obtain ⟨w, hw, hwv⟩ := min64_spec i t.idle
  rw [hf, bind_ok, hs, bind_ok, hi, bind_ok, hw, bind_ok]
  refine ⟨{ t with wake := w }, rfl, rfl, ?_⟩
  simp only; omega

theorem set_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∃ c', conn.Conn.set_ack bR bM eR eM c at_ = ok c' ∧
      c' = { c with timers := c'.timers } ∧
      c'.timers.retransmit = c.timers.retransmit ∧
      c'.timers.ack = at_ ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.idle = c.timers.idle ∧
      c'.timers.wake.val =
        min c.timers.retransmit.val
          (min at_.val (min c.timers.time_wait.val (min c.timers.persist.val c.timers.idle.val))) := by
  unfold conn.Conn.set_ack
  obtain ⟨t', ht', ht'eq, ht'w⟩ := timers_settle_spec { c.timers with ack := at_ }
  rw [ht', bind_ok]
  refine ⟨{ c with timers := t' }, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ht'w⟩
  · rw [ht'eq]
  · rw [ht'eq]
  · rw [ht'eq]
  · rw [ht'eq]
  · rw [ht'eq]

/-! ## `conn.Conn.refresh_cold_mask`, `receive_window`, `room`, `update_step` -/

private theorem cold_mask_shl_preserved (btx brx : Bool) (m : U8) :
    ∃ i2 : U8, (UScalar.cast_fromBool .U8 brx) <<< 1#i32 = ok i2 ∧
      ((((UScalar.cast_fromBool .U8 btx ||| i2) ||| (m &&& conn.COLD_DEFERRED)).val) &&&
        conn.COLD_DEFERRED.val) = (m.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 brx) 1#i32
      (UScalar.size .U8) (by decide) (by decide) rfl)
  refine ⟨i2, hi2, ?_⟩
  set i0 := UScalar.cast_fromBool .U8 btx
  set i5 : U8 := (i0 ||| i2) ||| (m &&& conn.COLD_DEFERRED)
  have hdef : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  have hi2_le : i2.val = (UScalar.cast_fromBool .U8 brx).val * 2 := by
    have hsz : UScalar.size .U8 = 256 := by simp only [UScalar.size, UScalarTy.numBits]; decide
    have hto : (1#i32).toNat = 1 := by decide
    have h1 : (UScalar.cast_fromBool .U8 brx).val ≤ 1 := by cases brx <;> decide
    have h2 : (UScalar.cast_fromBool .U8 brx).val <<< 1 < 256 := by
      rw [Nat.shiftLeft_eq]; omega
    rw [hi2v, hsz, hto, Nat.mod_eq_of_lt h2, Nat.shiftLeft_eq]
  have hi2_cases : i2.val = 0 ∨ i2.val = 2 := by cases brx <;> simp [hi2_le]
  have hi0_cases : i0.val = 0 ∨ i0.val = 1 := by cases btx <;> simp [i0]
  have hi3_lt : (i0 ||| i2).val < 4 := by
    rw [UScalar.val_or]
    rcases hi0_cases with h0 | h0 <;> rcases hi2_cases with h2 | h2 <;> rw [h0, h2] <;> decide
  have hbit : ((i0 ||| i2).val &&& 4) = 0 := by
    have : ∀ n < 4, n &&& 4 = 0 := by decide
    exact this _ hi3_lt
  have hval : i5.val = ((i0 ||| i2).val ||| (m.val &&& 4)) := by
    simp only [i5, UScalar.val_or, UScalar.val_and, hdef]
  rw [hval, hdef, Nat.and_or_distrib_right, hbit, Nat.zero_or, Nat.and_assoc, Nat.and_self]

private theorem conn_eta_cold_mask {B E : Type} (c : conn.Conn B E) (m : U8)
    (e1 : conn.Ecn) (o : Option U8) (e : conn.Ecn) (a : congestion.Algorithm)
    (he1 : e1 = c.agreed.ecn) (ho : o = c.hop_limit)
    (he : e = c.ecn.enabled) (ha : a = c.cc.algorithm) :
    { c with cold_mask := m, agreed := { c.agreed with ecn := e1 }, hop_limit := o,
             ecn := { c.ecn with enabled := e }, cc := { c.cc with algorithm := a } } =
      { c with cold_mask := m, hop_limit := o } := by
  subst he1; subst ho; subst he; subst ha; rfl

theorem refresh_cold_mask_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', conn.Conn.refresh_cold_mask bR bM eR eM c = ok c' ∧
      c' = { c with cold_mask := c'.cold_mask } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold conn.Conn.refresh_cold_mask
  cases hhop : c.hop_limit <;> cases hecn : c.ecn.enabled <;>
    cases haecn : c.agreed.ecn <;> cases halg : c.cc.algorithm <;>
    simp only [lift, bind_ok, uncurry_apply_pair] <;>
    (obtain ⟨i2, hi2, hdef⟩ := cold_mask_shl_preserved _ _ c.cold_mask;
     rw [hi2, bind_ok];
     refine ⟨_, rfl, ?_, hdef⟩;
     exact conn_eta_cold_mask c _ _ _ _ _ haecn.symm hhop.symm hecn.symm halg.symm)

theorem receive_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ w : U64, conn.Conn.receive_window bR bM eR eM c = ok w ∧
      w.val = c.recv.edge.val - c.recv.next.val := by
  unfold conn.Conn.receive_window
  exact ok_of_spec (sub0_spec c.recv.edge c.recv.next)

theorem conn_room_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (hwf : RingWf lw c.recv.buffer) :
    ∃ rm : U64, conn.Conn.room bR bM eR eM c = ok rm ∧
      rm.val = (lw.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
  unfold conn.Conn.room
  obtain ⟨r, hr, hrv⟩ := ring_room_spec lw c.recv.buffer hwf
  rw [hr, bind_ok]
  exact ⟨UScalar.cast .U64 r, rfl, by rw [cast_usize_u64, hrv]⟩

theorem update_step_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) :
    ∃ step : U64, conn.Conn.update_step bR bM eR eM c = ok step ∧
      step.val = min ((lw.view c.recv.buffer.storage).length / 2) c.agreed.send_mss.val := by
  unfold conn.Conn.update_step ring.Ring.capacity
  obtain ⟨half, hhalf, hhalfv⟩ := UScalar.div_spec (x := Slice.len (lw.view c.recv.buffer.storage))
    (y := 2#usize) (by decide)
  obtain ⟨st, hst, hstv⟩ := min64_spec (UScalar.cast .U64 half) c.agreed.send_mss
  simp only [lw.as_ref, hhalf, lift, hst, bind_ok]
  refine ⟨st, rfl, ?_⟩
  rw [hstv, cast_usize_u64, hhalfv, Slice.len_val]
  rfl

/-! ## `user.Conn.receive`, `consume_cold`, `consume` -/

theorem user_receive_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ r : user.Receive, user.Conn.receive bR bM eR eM c = ok r ∧
      (0 < c.recv.buffer.len.val → r = .Ready) ∧
      (c.recv.buffer.len.val = 0 → c.recv.fin = true → r = .Closing) ∧
      (c.recv.buffer.len.val = 0 → c.recv.fin = false → c.state = .Closed → r = .DoesNotExist) ∧
      (c.recv.buffer.len.val = 0 → c.recv.fin = false → c.state ≠ .Closed → r = .Ready) := by
  unfold user.Conn.receive
  by_cases hpos : c.recv.buffer.len > 0#usize
  · have hp : 0 < c.recv.buffer.len.val := hpos
    simp only [hpos, ↓reduceIte]
    exact ⟨.Ready, rfl, fun _ => rfl, fun h0 _ => by omega, fun h0 _ _ => by omega, fun _ _ _ => rfl⟩
  · have h0 : c.recv.buffer.len.val = 0 := by
      have hz : (0#usize).val = 0 := rfl
      have : ¬ (0#usize).val < c.recv.buffer.len.val := hpos; omega
    simp only [hpos, ↓reduceIte]
    cases hfin : c.recv.fin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst : c.state <;> simp_all
    · simp only [↓reduceIte]
      exact ⟨.Closing, rfl, fun hp => by omega, fun _ _ => rfl, fun _ hf _ => (by cases hf), fun _ hf _ => (by cases hf)⟩

theorem user_consume_cold_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (hcap : c.recv.buffer.len.val ≤ Usize.max / 2) :
    ∃ c', user.Conn.consume_cold bR bM eR eM c = ok c' ∧
      c' = { c with recv_cold := c'.recv_cold, cold_mask := c'.cold_mask } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.recv_cold.consumed.val =
        c.recv.next.val - (c.recv.buffer.len.val + if c.recv.fin then 1 else 0) ∧
      c'.recv_cold.early_last = c.recv_cold.early_last ∧
      c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      c'.recv_cold.urgent_signaled =
        (if c.recv.urgent.val ≤ c'.recv_cold.consumed.val then false else c.recv_cold.urgent_signaled) := by
  unfold user.Conn.consume_cold
  simp only [lift, bind_ok]
  have hb_len : (UScalar.cast .U64 c.recv.buffer.len).val = c.recv.buffer.len.val := cast_usize_u64 _
  have hb_fin : (UScalar.cast_fromBool .U64 c.recv.fin).val = if c.recv.fin then 1 else 0 := by
    cases c.recv.fin <;> rfl
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  have husize_le : Usize.max ≤ 2 ^ 64 - 1 := by
    have h := usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
  obtain ⟨held, hheld, hheldv⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 c.recv.buffer.len)
      (y := UScalar.cast_fromBool .U64 c.recv.fin)
      (by
        rw [h64, hb_len, hb_fin]
        cases h : c.recv.fin <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> omega))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (sub0_spec c.recv.next held)
  rw [hheld, bind_ok, hi2, bind_ok]
  have hi2_eq : i2.val = c.recv.next.val - (c.recv.buffer.len.val + if c.recv.fin then 1 else 0) := by
    rw [hi2v, hheldv, hb_len, hb_fin]
  by_cases hge : i2 >= c.recv.urgent
  · have hgev : c.recv.urgent.val ≤ i2.val := hge
    simp only [hge, ↓reduceIte]
    obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM
      { c with recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := false } }
    refine ⟨c', hc', ?_, hdef, ?_, ?_, ?_, ?_⟩
    · rw [hc'eq]
    · rw [hc'eq]; exact hi2_eq
    · rw [hc'eq]
    · rw [hc'eq]
    · rw [hc'eq]; simp [hgev]
  · have hlt : ¬ c.recv.urgent.val ≤ i2.val := hge
    simp only [hge, ↓reduceIte]
    refine ⟨{ c with recv_cold := { c.recv_cold with consumed := i2 } }, rfl, rfl, rfl, hi2_eq, rfl, rfl, ?_⟩
    simp [hlt]

theorem user_consume_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (count : Usize)
    (hwf : RingWf lw c.recv.buffer)
    (hw : c.recv.edge.val - c.recv.next.val ≤ 1073741824) :
    ∃ c', user.Conn.consume bR bM eR eM c count = ok c' ∧
      c' = { c with
        recv := { c.recv with buffer := c'.recv.buffer }
        recv_cold := c'.recv_cold
        cold_mask := c'.cold_mask
        owes := c'.owes
        ack_owed := c'.ack_owed } ∧
      RingWf lw c'.recv.buffer ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.len.val = c.recv.buffer.len.val - min count.val c.recv.buffer.len.val ∧
      ringBytes lw c'.recv.buffer =
        (ringBytes lw c.recv.buffer).drop (min count.val c.recv.buffer.len.val) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c.owes = true → c'.owes = true) ∧
      (c.ack_owed = true → c'.ack_owed = true) := by
  unfold user.Conn.consume
  have hbuf_step : ∃ r,
      (if (count >= c.recv.buffer.len) && (c.recv.early.len = 0#usize) then
        ring.Ring.clear bR bM c.recv.buffer
       else ring.Ring.consume bR bM c.recv.buffer count) = ok r ∧
      RingWf lw r ∧
      r.storage = c.recv.buffer.storage ∧
      r.len.val = c.recv.buffer.len.val - min count.val c.recv.buffer.len.val ∧
      ringBytes lw r = (ringBytes lw c.recv.buffer).drop (min count.val c.recv.buffer.len.val) := by
    by_cases hclr : ((count >= c.recv.buffer.len) && (c.recv.early.len = 0#usize)) = true
    · simp only [hclr, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hclr
      have hge : c.recv.buffer.len.val ≤ count.val := hclr.1
      obtain ⟨r, hr, hst, -, hlen0, hwf', hrb⟩ := ring_clear_spec lw c.recv.buffer hwf
      refine ⟨r, hr, hwf', hst, by rw [hlen0]; have h0 : (0#usize).val = 0 := rfl; omega, ?_⟩
      rw [hrb]
      by_cases hcap0 : (lw.view c.recv.buffer.storage).length = 0
      · simp [ringBytes, ringSlice, show (lw.view c.recv.buffer.storage).val.length = 0 from hcap0]
      · have hpos : 0 < (lw.view c.recv.buffer.storage).val.length := Nat.pos_of_ne_zero hcap0
        rw [List.drop_eq_nil_of_le (by rw [ringBytes, ringSlice_length _ _ _ hpos]; omega)]
    · simp only [hclr, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, hr, hst, hwf', hlen', -, hrb⟩ := ring_consume_spec lw c.recv.buffer count hwf
      exact ⟨r, hr, hwf', hst, hlen', hrb⟩
  obtain ⟨r, hr, hwf_r, hst_r, hlen_r, hrb_r⟩ := hbuf_step
  rw [hr, bind_ok]
  simp only [lift, bind_ok]
  set c0 : conn.Conn B E := { c with recv := { c.recv with buffer := r } }
  have hc1_step : ∃ c1,
      (if (c.cold_mask &&& conn.COLD_RX) != 0#u8 then user.Conn.consume_cold bR bM eR eM c0 else ok c0) = ok c1 ∧
      c1 = { c0 with recv_cold := c1.recv_cold, cold_mask := c1.cold_mask } ∧
      (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    by_cases hcold : ((c.cold_mask &&& conn.COLD_RX) != 0#u8) = true
    · simp only [hcold, ↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, hdef, -, -, -, -⟩ := user_consume_cold_spec bR bM eR eM c0
        (by show r.len.val ≤ Usize.max / 2; have := hwf_r.1; have := hwf_r.2.1; omega)
      exact ⟨c1, hc1, hc1eq, hdef⟩
    · simp only [hcold, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c0, rfl, rfl, rfl⟩
  obtain ⟨c1, hc1, hc1eq, hdef1⟩ := hc1_step
  rw [hc1, bind_ok]
  have hc1_recv : c1.recv = c0.recv := by rw [hc1eq]
  have hc1_st : c1.state = c.state := by rw [hc1eq]
  have hc1_owes : c1.owes = c.owes := by rw [hc1eq]
  have hc1_ack : c1.ack_owed = c.ack_owed := by rw [hc1eq]
  obtain ⟨off, hoff, hoffv⟩ := receive_window_spec bR bM eR eM c1
  rw [hoff, bind_ok]
  have hcap_eq : ring.Ring.capacity bR bM c1.recv.buffer = ok (Slice.len (lw.view c1.recv.buffer.storage)) := by
    unfold ring.Ring.capacity; rw [lw.as_ref, bind_ok]
  rw [hcap_eq, bind_ok]
  have hoff_le : off.val ≤ 1073741824 := by rw [hoffv, hc1_recv]; exact hw
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := off) (by
      have h2 : (2#u64).val = 2 := by decide
      rw [h64, h2]; omega))
  rw [hi2, bind_ok]
  set cap64 := UScalar.cast .U64 (Slice.len (lw.view c1.recv.buffer.storage))
  by_cases hle : i2 <= cap64
  · simp only [hle, ↓reduceIte]
    have hsync_true : ∀ (s : conn.State), s = c1.state →
        ∃ c', (do
          let i3 ← conn.Conn.room bR bM eR eM { c1 with state := s }
          let i4 ← conn.Conn.update_step bR bM eR eM { c1 with state := s }
          let i5 ← off + i4
          if i3 >= i5 then ok { c1 with state := s, owes := true, ack_owed := true }
          else ok { c1 with state := s }) = ok c' ∧
          c' = { c with
            recv := { c.recv with buffer := c'.recv.buffer }
            recv_cold := c'.recv_cold
            cold_mask := c'.cold_mask
            owes := c'.owes
            ack_owed := c'.ack_owed } ∧
          RingWf lw c'.recv.buffer ∧
          c'.recv.buffer.storage = c.recv.buffer.storage ∧
          c'.recv.buffer.len.val = c.recv.buffer.len.val - min count.val c.recv.buffer.len.val ∧
          ringBytes lw c'.recv.buffer =
            (ringBytes lw c.recv.buffer).drop (min count.val c.recv.buffer.len.val) ∧
          (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
            (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (c.owes = true → c'.owes = true) ∧
          (c.ack_owed = true → c'.ack_owed = true) := by
      intro s hs
      subst hs
      have hrec_id : { c1 with state := c1.state } = c1 := rfl
      simp only [hrec_id]
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lw c1 (by rw [hc1_recv]; exact hwf_r)
      obtain ⟨us, hus, husv⟩ := update_step_spec eR eM lw c1
      have hus_le : us.val ≤ Usize.max / 4 := by
        have h1 : (lw.view c1.recv.buffer.storage).length ≤ Usize.max / 2 := by
          rw [hc1_recv]; exact hwf_r.1
        omega
      have husize_le : Usize.max ≤ 2 ^ 64 - 1 := by
        have h := usize_max_le_u64_max
        simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
      obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
        (UScalar.add_spec (x := off) (y := us) (by rw [h64]; omega))
      rw [hrm, bind_ok, hus, bind_ok, hi5, bind_ok]
      by_cases hge5 : rm >= i5
      · simp only [hge5, ↓reduceIte]
        refine ⟨{ c1 with owes := true, ack_owed := true }, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
        · rw [hc1eq]
        · rw [hc1_recv]; exact hwf_r
        · rw [hc1_recv]; exact hst_r
        · rw [hc1_recv]; exact hlen_r
        · rw [hc1_recv]; exact hrb_r
        · exact hdef1
      · simp only [hge5, ↓reduceIte]
        refine ⟨c1, rfl, ?_, ?_, ?_, ?_, ?_, hdef1, fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h⟩
        · rw [hc1eq]
        · rw [hc1_recv]; exact hwf_r
        · rw [hc1_recv]; exact hst_r
        · rw [hc1_recv]; exact hlen_r
        · rw [hc1_recv]; exact hrb_r
    have hsync_false : ∀ (s : conn.State), s = c1.state →
        ∃ c', ok { c1 with state := s } = ok c' ∧
          c' = { c with
            recv := { c.recv with buffer := c'.recv.buffer }
            recv_cold := c'.recv_cold
            cold_mask := c'.cold_mask
            owes := c'.owes
            ack_owed := c'.ack_owed } ∧
          RingWf lw c'.recv.buffer ∧
          c'.recv.buffer.storage = c.recv.buffer.storage ∧
          c'.recv.buffer.len.val = c.recv.buffer.len.val - min count.val c.recv.buffer.len.val ∧
          ringBytes lw c'.recv.buffer =
            (ringBytes lw c.recv.buffer).drop (min count.val c.recv.buffer.len.val) ∧
          (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
            (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (c.owes = true → c'.owes = true) ∧
          (c.ack_owed = true → c'.ack_owed = true) := by
      intro s hs
      subst hs
      refine ⟨c1, rfl, ?_, ?_, ?_, ?_, ?_, hdef1, fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h⟩
      · rw [hc1eq]
      · rw [hc1_recv]; exact hwf_r
      · rw [hc1_recv]; exact hst_r
      · rw [hc1_recv]; exact hlen_r
      · rw [hc1_recv]; exact hrb_r
    cases hst : c1.state <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · exact hsync_false _ hst.symm
    · exact hsync_false _ hst.symm
    · exact hsync_false _ hst.symm
    · exact hsync_false _ hst.symm
    · exact hsync_true _ hst.symm
    · exact hsync_true _ hst.symm
    · exact hsync_true _ hst.symm
    · exact hsync_false _ hst.symm
    · exact hsync_false _ hst.symm
    · exact hsync_false _ hst.symm
    · exact hsync_false _ hst.symm
  · simp only [hle, ↓reduceIte]
    refine ⟨c1, rfl, ?_, ?_, ?_, ?_, ?_, hdef1, fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h⟩
    · rw [hc1eq]
    · rw [hc1_recv]; exact hwf_r
    · rw [hc1_recv]; exact hst_r
    · rw [hc1_recv]; exact hlen_r
    · rw [hc1_recv]; exact hrb_r

/-! ## `user.Conn.send_refusal` and `user.Conn.send_data` -/

theorem user_send_refusal_spec {B E : Type} (c : conn.Conn B E) :
    ∃ o : Option user.CallError, user.Conn.send_refusal c = ok o ∧
      (o = none ↔ c.send.fin = .None ∧
        (c.state = .SynSent ∨ c.state = .SynReceived ∨
         c.state = .Established ∨ c.state = .CloseWait)) ∧
      (o = some .ConnectionDoesNotExist ↔ c.send.fin = .None ∧ c.state = .Closed) ∧
      (o = some .RemoteSocketUnspecified ↔ c.send.fin = .None ∧ c.state = .Listen) ∧
      (o = some .ConnectionClosing ↔
        c.send.fin ≠ .None ∨
        c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
        c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait) := by
  unfold user.Conn.send_refusal
  cases hfin : c.send.fin with
  | None =>
    simp only [bind_ok, ↓reduceIte]
    cases hst : c.state <;> exact ⟨_, rfl, by simp, by simp, by simp, by simp⟩
  | Queued =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨some .ConnectionClosing, rfl, by simp, by simp, by simp, by simp⟩
  | Sent _ =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨some .ConnectionClosing, rfl, by simp, by simp, by simp, by simp⟩

theorem user_send_data_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (data : Slice U8) (urgent : Bool)
    (hwf : RingWf lw c.send.buffer) :
    ∃ res c', user.Conn.send_data bR bM eR eM c data urgent = ok (res, c') ∧
      RingWf lw c'.send.buffer ∧
      (lw.view c'.send.buffer.storage).length = (lw.view c.send.buffer.storage).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (∀ e, res = .Err e →
        c' = c ∧
        ((user.Conn.send_refusal c = ok (some e)) ∨
         (user.Conn.send_refusal c = ok none ∧
          e = .InsufficientResources ∧
          (lw.view c.send.buffer.storage).length - c.send.buffer.len.val < data.length))) ∧
      (res = .Ok () →
        user.Conn.send_refusal c = ok none ∧
        data.length ≤ (lw.view c.send.buffer.storage).length - c.send.buffer.len.val ∧
        c' = { c with
          owes := true
          send := { c.send with buffer := c'.send.buffer }
          send_cold := c'.send_cold
          cold_mask := c'.cold_mask } ∧
        c'.send.buffer.start = c.send.buffer.start ∧
        c'.send.buffer.len.val = c.send.buffer.len.val + data.length ∧
        ringBytes lw c'.send.buffer = ringBytes lw c.send.buffer ++ data.val ∧
        (urgent = false → c'.send_cold = c.send_cold ∧ c'.cold_mask = c.cold_mask) ∧
        (urgent = true →
          c'.send_cold.urgent_active = true ∧
          c'.send_cold.urgent =
            core.num.U64.saturating_add c.send.una (UScalar.cast .U64 c'.send.buffer.len))) := by
  unfold user.Conn.send_data
  obtain ⟨o, ho, -, -, -, -⟩ := user_send_refusal_spec c
  rw [ho, bind_ok]
  cases o with
  | some e =>
    refine ⟨.Err e, c, rfl, hwf, rfl, rfl,
      fun e' he' => ⟨rfl, Or.inl (by cases he'; rfl)⟩,
      fun hok => by cases hok⟩
  | none =>
    obtain ⟨rm, hrm, hrmv⟩ := ring_room_spec lw c.send.buffer hwf
    rw [hrm, bind_ok]
    by_cases hgt : Slice.len data > rm
    · have hgtv : (lw.view c.send.buffer.storage).length - c.send.buffer.len.val < data.length := by
        have : rm.val < (Slice.len data).val := hgt
        rw [Slice.len_val, hrmv] at this; exact this
      simp only [hgt, ↓reduceIte]
      refine ⟨.Err .InsufficientResources, c, rfl, hwf, rfl, rfl,
        fun e' he' => ⟨rfl, Or.inr ⟨trivial, by cases he'; rfl, hgtv⟩⟩,
        fun hok => by cases hok⟩
    · have hle : data.length ≤ (lw.view c.send.buffer.storage).length - c.send.buffer.len.val := by
        have : ¬ rm.val < (Slice.len data).val := hgt
        rw [Slice.len_val, hrmv] at this; omega
      simp only [hgt, ↓reduceIte]
      obtain ⟨taken, r', hwr, hwf', hcap', htakv, hst', hlen', hrb', -⟩ :=
        ring_write_spec lw c.send.buffer data hwf
      have htak_eq : taken.val = data.length := by omega
      have htake_all : data.val.take taken.val = data.val :=
        List.take_of_length_le (Nat.le_of_eq htak_eq.symm)
      simp only [hwr, bind_ok, uncurry_apply_pair]
      cases urgent with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨.Ok (), { c with owes := true, send := { c.send with buffer := r' } }, rfl,
          hwf', hcap', rfl, (fun _ h => by cases h), fun _ => ?_⟩
        refine ⟨trivial, hle, rfl, hst', by show r'.len.val = c.send.buffer.len.val + data.length; omega,
          by rw [hrb', htake_all], fun _ => ⟨rfl, rfl⟩, (fun h => by cases h)⟩
      | true =>
        simp only [↓reduceIte, lift, bind_ok]
        set endU := core.num.U64.saturating_add c.send.una (UScalar.cast .U64 r'.len)
        obtain ⟨c1, hc1, hc1eq, hdef1⟩ := refresh_cold_mask_spec bR bM eR eM
          { c with
            owes := true
            send := { c.send with buffer := r' }
            send_cold := { c.send_cold with urgent := endU, urgent_active := true } }
        rw [hc1, bind_ok]
        refine ⟨.Ok (), c1, rfl, by rw [hc1eq]; exact hwf', by rw [hc1eq]; exact hcap', hdef1,
          (fun _ h => by cases h), fun _ => ?_⟩
        refine ⟨trivial, hle, ?_, ?_, ?_, ?_, (fun h => by cases h), fun _ => ?_⟩
        · rw [hc1eq]
        · rw [hc1eq]; exact hst'
        · rw [hc1eq]; show r'.len.val = c.send.buffer.len.val + data.length; omega
        · rw [hc1eq, hrb', htake_all]
        · rw [hc1eq]; exact ⟨rfl, rfl⟩

/-! ## `Tcp.host_receive` and `Tcp.host_send` -/

theorem tcp_host_receive_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (out : Slice U8)
    (hwf : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.recv.buffer ∧
      (row.state ≠ .Closed → row.recv.edge.val - row.recv.next.val ≤ 1073741824)) :
    ∃ ans s' out', Tcp.host_receive mem s now nm out = ok (ans, s', out') ∧
      s'.clock = s.clock ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      out'.length = out.length ∧
      (∀ i, i ≠ nm.row →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
      (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
        ans = .Refused .ConnectionDoesNotExist ∧ s' = s ∧ out' = out) ∧
      (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) →
        (row.generation ≠ nm.generation →
          ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some row)) ∧
        (row.generation = nm.generation →
          let now' := if now > row.now then now else row.now
          (row.state = .Closed →
            ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
              ok (some { row with now := now' })) ∧
          (row.state ≠ .Closed → row.recv.fin = true → row.send.fin ≠ .None →
            ans = .Refused .ConnectionClosing ∧ out' = out ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
              ok (some { row with now := now' })) ∧
          (row.state ≠ .Closed → (row.recv.fin = false ∨ row.send.fin = .None) →
            (row.recv.buffer.len.val = 0 → row.recv.fin = true →
              ans = .Refused .ConnectionClosing ∧ out' = out ∧
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                ok (some { row with now := now' })) ∧
            ((0 < row.recv.buffer.len.val ∨ row.recv.fin = false) →
              ∃ n row', ans = .Received n ∧
                n.val = min out.length row.recv.buffer.len.val ∧
                out'.val.take n.val = (ringBytes (bufLaw laws) row.recv.buffer).take n.val ∧
                user.Conn.consume
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  { row with now := now' } n = ok row' ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                  ok (some row'))))) := by
  unfold Tcp.host_receive
  obtain ⟨o, back, hrow, hmut⟩ := laws.rows.1 s.rows nm.row
  simp only [hmut, bind_ok, uncurry_apply_pair]
  cases o with
  | none =>
    have hback_id : back none = s.rows := laws.rows.2.2.2 s.rows nm.row back hmut
    have hs_eq : ({ s with rows := back none } : Tcp M Bf Rn Rw Ow) = s := by rw [hback_id]
    refine ⟨.Refused .ConnectionDoesNotExist, s, out, by rw [hs_eq],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl, rfl⟩,
      fun row hr => by rw [hrow] at hr; cases ok_inj hr⟩
  | some row =>
    have hrow_inj : ∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) → r = row := by
      intro r hr; rw [hrow] at hr; exact (Option.some.inj (ok_inj hr)).symm
    by_cases hgen : row.generation ≠ nm.generation
    · have hne_b : (row.generation != nm.generation) = true := by simp [hgen]
      simp only [hne_b, ↓reduceIte]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row
      refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some row) }, out, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, rfl,
        (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
        (fun hn => by rw [hrow] at hn; cases ok_inj hn),
        fun r hr => by
          obtain rfl := hrow_inj r hr
          exact ⟨fun _ => ⟨rfl, rfl, by rw [hread nm.row]; simp⟩, fun heq => absurd heq hgen⟩⟩
    · have hgen_eq : row.generation = nm.generation := Classical.not_not.mp hgen
      have hne_b : (row.generation != nm.generation) = false := by simp [hgen_eq]
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      let now' : U64 := if now > row.now then now else row.now
      have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
        by_cases h : now > row.now <;> simp [now', h]
      rw [hnow_eq, bind_ok]
      have hclosed : row.state = .Closed →
          ∃ ans s' out',
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                  fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist,
                { s with rows := back (some { row with now := now' }) }, out) = ok (ans, s', out') ∧
            s'.clock = s.clock ∧
            s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
            s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
            s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
            out'.length = out.length ∧
            (∀ i, i ≠ nm.row →
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
            (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
              ans = .Refused .ConnectionDoesNotExist ∧ s' = s ∧ out' = out) ∧
            (∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) →
              (r.generation ≠ nm.generation →
                ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some r)) ∧
              (r.generation = nm.generation →
                let rnow := if now > r.now then now else r.now
                (r.state = .Closed →
                  ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → r.recv.fin = true → r.send.fin ≠ .None →
                  ans = .Refused .ConnectionClosing ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → (r.recv.fin = false ∨ r.send.fin = .None) →
                  (r.recv.buffer.len.val = 0 → r.recv.fin = true →
                    ans = .Refused .ConnectionClosing ∧ out' = out ∧
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                      ok (some { r with now := rnow })) ∧
                  ((0 < r.recv.buffer.len.val ∨ r.recv.fin = false) →
                    ∃ n row', ans = .Received n ∧
                      n.val = min out.length r.recv.buffer.len.val ∧
                      out'.val.take n.val = (ringBytes (bufLaw laws) r.recv.buffer).take n.val ∧
                      user.Conn.consume
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst
                        { r with now := rnow } n = ok row' ∧
                      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                        ok (some row'))))) := by
        intro hcl
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut { row with now := now' }
        refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some { row with now := now' }) }, out,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, rfl,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun _ => ⟨rfl, rfl, by rw [hread nm.row]; simp [now']⟩,
               fun hne => absurd hcl hne, fun hne => absurd hcl hne⟩⟩⟩
      obtain ⟨rec, hrec, hrec_pos, hrec_cl, -, hrec_ok⟩ := user_receive_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := now' }
      simp only [hrec, bind_ok]
      have hopen_wrap : ∀ (b1 : Bool)
          (else_res : Result (fictionet_interface_streams.tcp.TcpHostAnswer × Tcp M Bf Rn Rw Ow × Slice U8)),
          row.state ≠ .Closed →
          (b1 = true ↔ row.send.fin = .None) →
          (row.recv.fin = false ∨ row.send.fin = .None →
            ∃ ans s' out', else_res = ok (ans, s', out') ∧
            s'.clock = s.clock ∧
            s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
            s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
            s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
            out'.length = out.length ∧
            (∀ i, i ≠ nm.row →
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
            (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
              ans = .Refused .ConnectionDoesNotExist ∧ s' = s ∧ out' = out) ∧
            (∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) →
              (r.generation ≠ nm.generation →
                ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some r)) ∧
              (r.generation = nm.generation →
                let rnow := if now > r.now then now else r.now
                (r.state = .Closed →
                  ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → r.recv.fin = true → r.send.fin ≠ .None →
                  ans = .Refused .ConnectionClosing ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → (r.recv.fin = false ∨ r.send.fin = .None) →
                  (r.recv.buffer.len.val = 0 → r.recv.fin = true →
                    ans = .Refused .ConnectionClosing ∧ out' = out ∧
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                      ok (some { r with now := rnow })) ∧
                  ((0 < r.recv.buffer.len.val ∨ r.recv.fin = false) →
                    ∃ n row', ans = .Received n ∧
                      n.val = min out.length r.recv.buffer.len.val ∧
                      out'.val.take n.val = (ringBytes (bufLaw laws) r.recv.buffer).take n.val ∧
                      user.Conn.consume
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst
                        { r with now := rnow } n = ok row' ∧
                      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                        ok (some row')))))) →
          ∃ ans s' out',
            (if row.recv.fin && decide (¬ b1 = true) then
              ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                    fictionet_interface_streams.tcp.TcpError.ConnectionClosing,
                  { s with rows := back (some { row with now := now' }) }, out)
             else else_res) = ok (ans, s', out') ∧
            s'.clock = s.clock ∧
            s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
            s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
            s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
            out'.length = out.length ∧
            (∀ i, i ≠ nm.row →
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
            (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
              ans = .Refused .ConnectionDoesNotExist ∧ s' = s ∧ out' = out) ∧
            (∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) →
              (r.generation ≠ nm.generation →
                ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some r)) ∧
              (r.generation = nm.generation →
                let rnow := if now > r.now then now else r.now
                (r.state = .Closed →
                  ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → r.recv.fin = true → r.send.fin ≠ .None →
                  ans = .Refused .ConnectionClosing ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → (r.recv.fin = false ∨ r.send.fin = .None) →
                  (r.recv.buffer.len.val = 0 → r.recv.fin = true →
                    ans = .Refused .ConnectionClosing ∧ out' = out ∧
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                      ok (some { r with now := rnow })) ∧
                  ((0 < r.recv.buffer.len.val ∨ r.recv.fin = false) →
                    ∃ n row', ans = .Received n ∧
                      n.val = min out.length r.recv.buffer.len.val ∧
                      out'.val.take n.val = (ringBytes (bufLaw laws) r.recv.buffer).take n.val ∧
                      user.Conn.consume
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst
                        { r with now := rnow } n = ok row' ∧
                      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                        ok (some row'))))) := by
        intro b1 else_res hcl hb1_iff helse
        by_cases hclosing : (row.recv.fin && decide (¬ b1 = true)) = true
        · simp only [hclosing, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hclosing
          have hfn_ne : row.send.fin ≠ .None := fun h => hclosing.2 (hb1_iff.mpr h)
          obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut { row with now := now' }
          refine ⟨.Refused .ConnectionClosing, { s with rows := back (some { row with now := now' }) }, out,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, rfl,
            (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
            (fun hn => by rw [hrow] at hn; cases ok_inj hn),
            fun r hr => by
              obtain rfl := hrow_inj r hr
              refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
                ⟨fun hc => absurd hc hcl,
                 fun _ _ _ => ⟨rfl, rfl, by rw [hread nm.row]; simp [now']⟩,
                 fun _ hor => hor.elim (fun hf => absurd hf (by simp [hclosing.1])) (fun hfn => absurd hfn hfn_ne)⟩⟩⟩
        · simp only [hclosing, Bool.false_eq_true, ↓reduceIte]
          have hor_fin : row.recv.fin = false ∨ row.send.fin = .None := by
            by_cases hf : row.recv.fin = true
            · right; apply hb1_iff.mp
              cases hb : b1
              · exfalso; apply hclosing; simp [hf, hb]
              · rfl
            · left; cases h : row.recv.fin
              · rfl
              · exact absurd h hf
          exact helse hor_fin
      have hdne : row.state ≠ .Closed → rec = .DoesNotExist → False := by
        intro hcl hrd
        subst hrd
        by_cases hp : 0 < row.recv.buffer.len.val
        · exact absurd (hrec_pos hp) (by simp)
        · have h0 : row.recv.buffer.len.val = 0 := by omega
          cases hf : row.recv.fin
          · exact absurd (hrec_ok h0 hf hcl) (by simp)
          · exact absurd (hrec_cl h0 hf) (by simp)
      have hclosing_rec : row.state ≠ .Closed → (row.recv.fin = false ∨ row.send.fin = .None) →
          rec = .Closing →
          ∃ ans s' out',
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                  fictionet_interface_streams.tcp.TcpError.ConnectionClosing,
                { s with rows := back (some { row with now := now' }) }, out) = ok (ans, s', out') ∧
            s'.clock = s.clock ∧
            s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
            s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
            s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
            out'.length = out.length ∧
            (∀ i, i ≠ nm.row →
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
            (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
              ans = .Refused .ConnectionDoesNotExist ∧ s' = s ∧ out' = out) ∧
            (∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) →
              (r.generation ≠ nm.generation →
                ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some r)) ∧
              (r.generation = nm.generation →
                let rnow := if now > r.now then now else r.now
                (r.state = .Closed →
                  ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → r.recv.fin = true → r.send.fin ≠ .None →
                  ans = .Refused .ConnectionClosing ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → (r.recv.fin = false ∨ r.send.fin = .None) →
                  (r.recv.buffer.len.val = 0 → r.recv.fin = true →
                    ans = .Refused .ConnectionClosing ∧ out' = out ∧
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                      ok (some { r with now := rnow })) ∧
                  ((0 < r.recv.buffer.len.val ∨ r.recv.fin = false) →
                    ∃ n row', ans = .Received n ∧
                      n.val = min out.length r.recv.buffer.len.val ∧
                      out'.val.take n.val = (ringBytes (bufLaw laws) r.recv.buffer).take n.val ∧
                      user.Conn.consume
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst
                        { r with now := rnow } n = ok row' ∧
                      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                        ok (some row'))))) := by
        intro hcl hor_fin hrc
        subst hrc
        have h0 : row.recv.buffer.len.val = 0 := by
          by_contra hp
          exact absurd (hrec_pos (by show 0 < row.recv.buffer.len.val; omega)) (by simp)
        have hf : row.recv.fin = true := by
          cases h : row.recv.fin
          · exact absurd (hrec_ok h0 h hcl) (by simp)
          · rfl
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut { row with now := now' }
        refine ⟨.Refused .ConnectionClosing, { s with rows := back (some { row with now := now' }) }, out,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, rfl,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun hc => absurd hc hcl,
               fun _ _ hfn => hor_fin.elim (fun hff => by rw [hf] at hff; cases hff) (fun hfn0 => absurd hfn0 hfn),
               fun _ _ => ⟨fun _ _ => ⟨rfl, rfl, by rw [hread nm.row]; simp [now']⟩,
                 fun hor => hor.elim (fun hp => by omega) (fun hff => by rw [hf] at hff; cases hff)⟩⟩⟩⟩
      have hready : row.state ≠ .Closed → (row.recv.fin = false ∨ row.send.fin = .None) →
          rec = .Ready →
          ∃ ans s' out',
            (do
              let n ← if Slice.len out < row.recv.buffer.len then ok (Slice.len out) else ok row.recv.buffer.len
              let (s0, back_out) ← core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := n }
              let s1 ← ring.Ring.read_at
                mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                row.recv.buffer 0#usize s0
              let row1 ← user.Conn.consume
                mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                { row with now := now' } n
              ok (fictionet_interface_streams.tcp.TcpHostAnswer.Received n,
                  { s with rows := back (some row1) }, back_out s1)) = ok (ans, s', out') ∧
            s'.clock = s.clock ∧
            s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
            s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
            s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
            out'.length = out.length ∧
            (∀ i, i ≠ nm.row →
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
            (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
              ans = .Refused .ConnectionDoesNotExist ∧ s' = s ∧ out' = out) ∧
            (∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) →
              (r.generation ≠ nm.generation →
                ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some r)) ∧
              (r.generation = nm.generation →
                let rnow := if now > r.now then now else r.now
                (r.state = .Closed →
                  ans = .Refused .ConnectionDoesNotExist ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → r.recv.fin = true → r.send.fin ≠ .None →
                  ans = .Refused .ConnectionClosing ∧ out' = out ∧
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                    ok (some { r with now := rnow })) ∧
                (r.state ≠ .Closed → (r.recv.fin = false ∨ r.send.fin = .None) →
                  (r.recv.buffer.len.val = 0 → r.recv.fin = true →
                    ans = .Refused .ConnectionClosing ∧ out' = out ∧
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                      ok (some { r with now := rnow })) ∧
                  ((0 < r.recv.buffer.len.val ∨ r.recv.fin = false) →
                    ∃ n row', ans = .Received n ∧
                      n.val = min out.length r.recv.buffer.len.val ∧
                      out'.val.take n.val = (ringBytes (bufLaw laws) r.recv.buffer).take n.val ∧
                      user.Conn.consume
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst
                        { r with now := rnow } n = ok row' ∧
                      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row =
                        ok (some row'))))) := by
        intro hcl hor_fin hrr
        subst hrr
        have hready_cond : 0 < row.recv.buffer.len.val ∨ row.recv.fin = false := by
          by_cases hp : 0 < row.recv.buffer.len.val
          · exact Or.inl hp
          · right; cases hf : row.recv.fin
            · rfl
            · exact absurd (hrec_cl (by show row.recv.buffer.len.val = 0; omega) hf) (by simp)
        obtain ⟨hwf_rx, hwin_rx⟩ := hwf row hrow
        have hwin_rx' : row.recv.edge.val - row.recv.next.val ≤ 1073741824 := hwin_rx hcl
        let n : Usize := if Slice.len out < row.recv.buffer.len then Slice.len out else row.recv.buffer.len
        have hn_eq : (if Slice.len out < row.recv.buffer.len then ok (Slice.len out) else ok row.recv.buffer.len) = ok n := by
          by_cases h : Slice.len out < row.recv.buffer.len <;> simp [n, h]
        have hnv : n.val = min out.length row.recv.buffer.len.val := by
          have hol := Slice.len_val out
          by_cases h : Slice.len out < row.recv.buffer.len
          · have : (Slice.len out).val < row.recv.buffer.len.val := h
            simp only [n, h, ↓reduceIte]; omega
          · have : ¬ (Slice.len out).val < row.recv.buffer.len.val := h
            simp only [n, h, ↓reduceIte]; omega
        obtain ⟨⟨s0, back_out⟩, hs0, hs0v, hs0l, hback_out⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
            { «end» := n } out (by dsimp only; omega))
        dsimp only at hs0v hs0l hback_out
        obtain ⟨s1, hs1, hs1l, hs1v⟩ := ring_read_at_zero_spec (bufLaw laws) row.recv.buffer s0
          hwf_rx (by rw [hs0l]; omega)
        obtain ⟨row1, hcons, -, -, -, -, -, -, -, -⟩ := user_consume_spec
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) { row with now := now' } n hwf_rx hwin_rx'
        simp only [hn_eq, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs0, hs1, hcons,
          bind_ok, uncurry_apply_pair]
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row1
        have hout1_len : (back_out s1).length = out.length := by
          show (back_out s1).val.length = out.val.length; rw [hback_out, setSlice_length]
        have hout1_take : (back_out s1).val.take n.val =
            (ringBytes (bufLaw laws) row.recv.buffer).take n.val := by
          rw [hback_out, CodecMeaning.setSlice_eq out.val s1.val 0
            (by show 0 + s1.length ≤ out.length; rw [hs1l, hs0l]; omega)]
          simp only [List.append_assoc, List.take_zero, List.nil_append, Nat.zero_add]
          rw [List.take_append_of_le_length (by show n.val ≤ s1.length; rw [hs1l, hs0l]),
              List.take_of_length_le (by show s1.length ≤ n.val; rw [hs1l, hs0l]),
              hs1v, hs0l]
        refine ⟨.Received n, { s with rows := back (some row1) }, back_out s1, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt, hout1_len,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun hc => absurd hc hcl,
               fun _ hf hfn => hor_fin.elim (fun hff => by rw [hf] at hff; cases hff) (fun hfn0 => absurd hfn0 hfn),
               fun _ _ => ⟨fun h0 hf => hready_cond.elim (fun hp => by omega) (fun hff => by rw [hf] at hff; cases hff),
                 fun _ => ⟨n, row1, rfl, hnv, hout1_take, hcons, by rw [hread nm.row]; simp⟩⟩⟩⟩⟩
      cases hst : row.state with
      | Closed =>
        simp only [bind_ok, ↓reduceIte]
        have := hclosed hst; simpa only [hst] using this
      | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        have hst_ne : row.state ≠ .Closed := by simp [hst]
        cases hfn : row.send.fin <;> simp only [bind_ok]
        all_goals
          simp only [← hst]
          refine hopen_wrap _ _ hst_ne (by simp [hfn]) (fun hor => ?_)
          cases hrc : rec with
          | DoesNotExist => exact False.elim (hdne hst_ne hrc)
          | Closing => exact hclosing_rec hst_ne hor hrc
          | Ready => exact hready hst_ne hor hrc

theorem tcp_host_send_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8) (urgent : Bool)
    (hwf : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send.buffer) :
    ∃ ans s', Tcp.host_send mem s now nm data urgent = ok (ans, s') ∧
      s'.clock = s.clock ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ i, i ≠ nm.row →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
      (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none →
        ans = .Refused .ConnectionDoesNotExist ∧ s' = s) ∧
      (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) →
        (row.generation ≠ nm.generation →
          ans = .Refused .ConnectionDoesNotExist ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some row)) ∧
        (row.generation = nm.generation →
          let now' := if now > row.now then now else row.now
          ∃ res row',
            user.Conn.send_data
              mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { row with now := now' } data urgent = ok (res, row') ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some row') ∧
            (res = .Ok () → ans = .Taken) ∧
            (∀ e, res = .Err e → ∃ te, tcp_error_of e = ok te ∧ ans = .Refused te))) := by
  unfold Tcp.host_send
  obtain ⟨o, back, hrow, hmut⟩ := laws.rows.1 s.rows nm.row
  simp only [hmut, bind_ok, uncurry_apply_pair]
  cases o with
  | none =>
    have hback_id : back none = s.rows := laws.rows.2.2.2 s.rows nm.row back hmut
    have hs_eq : ({ s with rows := back none } : Tcp M Bf Rn Rw Ow) = s := by rw [hback_id]
    refine ⟨.Refused .ConnectionDoesNotExist, s, by rw [hs_eq],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun row hr => by rw [hrow] at hr; cases ok_inj hr⟩
  | some row =>
    have hrow_inj : ∀ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) → r = row := by
      intro r hr; rw [hrow] at hr; exact (Option.some.inj (ok_inj hr)).symm
    by_cases hgen : row.generation ≠ nm.generation
    · have hne_b : (row.generation != nm.generation) = true := by simp [hgen]
      simp only [hne_b, ↓reduceIte]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row
      refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some row) }, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
        (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
        (fun hn => by rw [hrow] at hn; cases ok_inj hn),
        fun r hr => by
          obtain rfl := hrow_inj r hr
          exact ⟨fun _ => ⟨rfl, by rw [hread nm.row]; simp⟩, fun heq => absurd heq hgen⟩⟩
    · have hgen_eq : row.generation = nm.generation := Classical.not_not.mp hgen
      have hne_b : (row.generation != nm.generation) = false := by simp [hgen_eq]
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      let now' : U64 := if now > row.now then now else row.now
      have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
        by_cases h : now > row.now <;> simp [now', h]
      rw [hnow_eq, bind_ok]
      obtain ⟨res, row', hsd, -, -, -, -, -⟩ := user_send_data_spec
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := now' } data urgent (hwf row hrow)
      simp only [hsd, bind_ok, uncurry_apply_pair]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row'
      cases res with
      | Ok u =>
        cases u
        refine ⟨.Taken, { s with rows := back (some row') }, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            exact ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨.Ok (), row', hsd, by rw [hread nm.row]; simp, fun _ => rfl, (fun _ h => by cases h)⟩⟩⟩
      | Err e =>
        have hte : ∃ te, tcp_error_of e = ok te := by cases e <;> exact ⟨_, rfl⟩
        obtain ⟨te, hte_eq⟩ := hte
        simp only [hte_eq, bind_ok]
        refine ⟨.Refused te, { s with rows := back (some row') }, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            exact ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨.Err e, row', hsd, by rw [hread nm.row]; simp,
               (fun h => by cases h),
               fun e' he' => by cases he'; exact ⟨te, hte_eq, rfl⟩⟩⟩⟩

#print axioms min64_spec
#print axioms max64_spec
#print axioms timers_settle_spec
#print axioms set_ack_spec
#print axioms refresh_cold_mask_spec
#print axioms receive_window_spec
#print axioms conn_room_spec
#print axioms update_step_spec
#print axioms user_receive_spec
#print axioms user_consume_cold_spec
#print axioms user_consume_spec
#print axioms user_send_refusal_spec
#print axioms user_send_data_spec
#print axioms tcp_host_receive_spec
#print axioms tcp_host_send_spec

/-! ## Companion `ColdMaskSound`, `recv_cold`, and `Tcp.step_clock` specs -/

private theorem cold_mask_bits_sound (btx brx : Bool) (m : U8) :
    ∃ i2 : U8, (UScalar.cast_fromBool .U8 brx) <<< 1#i32 = ok i2 ∧
      (btx = true → ((((UScalar.cast_fromBool .U8 btx ||| i2) ||| (m &&& conn.COLD_DEFERRED)).val) &&&
        conn.COLD_TX.val) ≠ 0) ∧
      (brx = true → ((((UScalar.cast_fromBool .U8 btx ||| i2) ||| (m &&& conn.COLD_DEFERRED)).val) &&&
        conn.COLD_RX.val) ≠ 0) := by
  obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 brx) 1#i32
      (UScalar.size .U8) (by decide) (by decide) rfl)
  have hi2_eq : i2.val = (UScalar.cast_fromBool .U8 brx).val * 2 := by
    have hsz : UScalar.size .U8 = 256 := by simp only [UScalar.size, UScalarTy.numBits]; decide
    have hto : (1#i32).toNat = 1 := by decide
    have h1 : (UScalar.cast_fromBool .U8 brx).val ≤ 1 := by cases brx <;> decide
    have h2 : (UScalar.cast_fromBool .U8 brx).val <<< 1 < 256 := by
      rw [Nat.shiftLeft_eq]; omega
    rw [hi2v, hsz, hto, Nat.mod_eq_of_lt h2, Nat.shiftLeft_eq]
  have htx_v : conn.COLD_TX.val = 1 := by unfold conn.COLD_TX; decide
  have hrx_v : conn.COLD_RX.val = 2 := by unfold conn.COLD_RX; decide
  refine ⟨i2, hi2, ?_, ?_⟩
  · intro hbtx
    subst hbtx
    rw [htx_v, UScalar.val_or, UScalar.val_or, Nat.and_or_distrib_right, Nat.and_or_distrib_right]
    have h1 : (UScalar.cast_fromBool .U8 true).val &&& 1 = 1 := by decide
    rw [h1]
    intro h0
    have hge : 1 ≤ (1 ||| (i2.val &&& 1)) ||| ((m &&& conn.COLD_DEFERRED).val &&& 1) := by
      have : ((1 ||| (i2.val &&& 1)) ||| ((m &&& conn.COLD_DEFERRED).val &&& 1)) % 2 = 1 := by
        simp [Nat.or_mod_two_eq_one]
      omega
    omega
  · intro hbrx
    subst hbrx
    have hi2_two : i2.val = 2 := by simp [hi2_eq]
    rw [hrx_v, UScalar.val_or, UScalar.val_or, Nat.and_or_distrib_right, Nat.and_or_distrib_right, hi2_two]
    have h2 : 2 &&& 2 = 2 := by decide
    rw [h2]
    intro h0
    have hbit : (((((UScalar.cast_fromBool .U8 btx).val &&& 2) ||| 2) |||
        ((m &&& conn.COLD_DEFERRED).val &&& 2)) &&& 2) = 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases h2i : Nat.testBit 2 i <;> simp [h2i]
    rw [h0] at hbit; simp at hbit

theorem refresh_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok c') :
    ColdMaskSound c' := by
  have hgt_early : (c.recv.early.len > 0#usize) ↔ (0 < c.recv.early.len.val) := Iff.rfl
  have hgt_sack : (c.sacked.len > 0#usize) ↔ (0 < c.sacked.len.val) := Iff.rfl
  unfold conn.Conn.refresh_cold_mask at h
  cases hhop : c.hop_limit <;> cases hecn : c.ecn.enabled <;>
    cases haecn : c.agreed.ecn <;> cases halg : c.cc.algorithm <;>
    simp only [hhop, hecn, haecn, halg, lift, bind_ok, uncurry_apply_pair] at h <;>
    (obtain ⟨i2, hi2, htx, hrx⟩ := cold_mask_bits_sound _ _ c.cold_mask;
     rw [hi2, bind_ok] at h;
     obtain rfl := ok_inj h;
     refine ⟨fun h1 => htx (by
         first
         | (simp only [coldTx, hhop, hecn, haecn, halg, Option.isSome_none, Option.isSome_some,
             Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true,
             not_true_eq_false, not_false_eq_true, decide_true, decide_false, hgt_early]; done)
         | (simp only [coldTx, hhop, hecn, haecn, halg, Option.isSome_none, Option.isSome_some,
             Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true,
             not_true_eq_false, not_false_eq_true, decide_true, decide_false, hgt_early] at h1 ⊢
            simp only [Bool.or_eq_true] at h1 ⊢
            rcases h1 with (((((h | h) | h) | h) | h) | h) <;> simp [h])),
       fun h2 => hrx (by
         first
         | (simp only [coldRx, hhop, hecn, haecn, halg, Option.isSome_none, Option.isSome_some,
             Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true,
             not_true_eq_false, not_false_eq_true, decide_true, decide_false, hgt_sack]; done)
         | (simp only [coldRx, hhop, hecn, haecn, halg, Option.isSome_none, Option.isSome_some,
             Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true,
             not_true_eq_false, not_false_eq_true, decide_true, decide_false, hgt_sack] at h2 ⊢
            simp only [Bool.or_eq_true] at h2 ⊢
            rcases h2 with ((((h | h) | h) | h) | h) <;> simp [h]))⟩)

theorem user_consume_cold_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : user.Conn.consume_cold bR bM eR eM c = ok c')
    (hcm : ColdMaskSound c) :
    ColdMaskSound c' := by
  unfold user.Conn.consume_cold at h
  simp only [lift, bind_ok] at h
  obtain ⟨held, hheld, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  by_cases hge : i2 >= c.recv.urgent
  · simp only [hge, ↓reduceIte] at h
    exact refresh_cold_mask_sound bR bM eR eM _ c' h
  · simp only [hge, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact hcm

theorem user_consume_urgent_and_cold {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E) (count : Usize)
    (hwf : RingWf lw c.recv.buffer)
    (h : user.Conn.consume bR bM eR eM c count = ok c')
    (hcm : ColdMaskSound c) :
    ColdMaskSound c' ∧
    (0 < c.recv.early.len.val → 0 < (lw.view c.recv.buffer.storage).length →
      c'.recv.buffer.start.val =
        (c.recv.buffer.start.val + min count.val c.recv.buffer.len.val) %
          (lw.view c.recv.buffer.storage).length) ∧
    (c.recv_cold.urgent_signaled = false → c'.recv_cold.urgent_signaled = false) ∧
    (c.recv_cold.urgent_signaled = true →
      c'.recv_cold.consumed.val =
        c'.recv.next.val - (c'.recv.buffer.len.val + if c'.recv.fin then 1 else 0) ∧
      c'.recv_cold.urgent_signaled =
        (if c.recv.urgent.val ≤ c'.recv_cold.consumed.val then false else true)) ∧
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by
  unfold user.Conn.consume at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hr_props : RingWf lw r ∧
      (0 < c.recv.early.len.val → 0 < (lw.view c.recv.buffer.storage).length →
        r.start.val =
          (c.recv.buffer.start.val + min count.val c.recv.buffer.len.val) %
            (lw.view c.recv.buffer.storage).length) := by
    by_cases hclr : ((count >= c.recv.buffer.len) && (c.recv.early.len = 0#usize)) = true
    · simp only [hclr, ↓reduceIte] at hr
      obtain ⟨r0, hr0, -, -, -, hwf0, -⟩ := ring_clear_spec lw c.recv.buffer hwf
      rw [hr0] at hr; obtain rfl := ok_inj hr
      refine ⟨hwf0, fun hearly _ => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hclr
      have h0 : c.recv.early.len.val = 0 := by rw [hclr.2]; rfl
      omega
    · simp only [hclr, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨r0, hr0, -, hwf0, -, hstart0, -⟩ := ring_consume_spec lw c.recv.buffer count hwf
      rw [hr0] at hr; obtain rfl := ok_inj hr
      exact ⟨hwf0, fun _ hcap => hstart0 hcap⟩
  obtain ⟨hwf_r, hstart_r⟩ := hr_props
  set c0 : conn.Conn B E := { c with recv := { c.recv with buffer := r } }
  have hcm0 : ColdMaskSound c0 := hcm
  simp only [lift, bind_ok] at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have hc1_props :
      c1 = { c0 with recv_cold := c1.recv_cold, cold_mask := c1.cold_mask } ∧
      ColdMaskSound c1 ∧
      (c.recv_cold.urgent_signaled = false → c1.recv_cold.urgent_signaled = false) ∧
      (c.recv_cold.urgent_signaled = true →
        c1.recv_cold.consumed.val =
          c1.recv.next.val - (c1.recv.buffer.len.val + if c1.recv.fin then 1 else 0) ∧
        c1.recv_cold.urgent_signaled =
          (if c.recv.urgent.val ≤ c1.recv_cold.consumed.val then false else true)) ∧
      c1.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by
    by_cases hcold : ((c.cold_mask &&& conn.COLD_RX) != 0#u8) = true
    · simp only [hcold, ↓reduceIte] at hc1
      obtain ⟨c1', hc1', hc1'eq, -, hcons, -, htsra, hurg⟩ := user_consume_cold_spec bR bM eR eM c0
        (by show r.len.val ≤ Usize.max / 2; have := hwf_r.1; have := hwf_r.2.1; omega)
      rw [hc1'] at hc1; obtain rfl := ok_inj hc1
      refine ⟨hc1'eq, user_consume_cold_sound bR bM eR eM c0 c1' hc1' hcm0,
        fun huf => by rw [hurg, huf]; split <;> rfl,
        fun hus => ⟨by rw [hc1'eq]; exact hcons, by rw [hurg, hus]⟩, htsra⟩
    · simp only [hcold, Bool.false_eq_true, ↓reduceIte] at hc1
      obtain rfl := ok_inj hc1
      refine ⟨rfl, hcm0, fun huf => huf, fun hus => ?_, rfl⟩
      exfalso
      have hrx : coldRx c = true := by simp [coldRx, hus]
      have hne : (c.cold_mask.val &&& conn.COLD_RX.val) ≠ 0 := hcm.2 hrx
      have hne_u8 : (c.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
        intro heq; apply hne
        have hv := congrArg UScalar.val heq
        simpa [UScalar.val_and] using hv
      exact hcold (by simp [hne_u8])
  obtain ⟨hc1eq, hcm1, hurg0, hurg1, htsra1⟩ := hc1_props
  obtain ⟨off, -, h⟩ := bind_ok_inv h
  obtain ⟨cap, -, h⟩ := bind_ok_inv h
  obtain ⟨i2, -, h⟩ := bind_ok_inv h
  have hc'_eq : c' = { c1 with owes := c'.owes, ack_owed := c'.ack_owed } := by
    split at h
    · cases hst : c1.state <;> simp only [hst, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      all_goals
        first
        | (obtain rfl := ok_inj h; rfl)
        | (obtain ⟨_, -, h⟩ := bind_ok_inv h
           obtain ⟨_, -, h⟩ := bind_ok_inv h
           obtain ⟨_, -, h⟩ := bind_ok_inv h
           split at h <;> (obtain rfl := ok_inj h; rfl))
    · obtain rfl := ok_inj h; rfl
  have hcm' : ColdMaskSound c' := by
    have htx : coldTx c' = coldTx c1 := by rw [hc'_eq]; rfl
    have hrx : coldRx c' = coldRx c1 := by rw [hc'_eq]; rfl
    have hmask : c'.cold_mask = c1.cold_mask := by rw [hc'_eq]
    exact ⟨fun h1 => by rw [hmask]; exact hcm1.1 (htx ▸ h1),
           fun h2 => by rw [hmask]; exact hcm1.2 (hrx ▸ h2)⟩
  refine ⟨hcm', ?_, fun huf => by rw [hc'_eq]; exact hurg0 huf, fun hus => ?_, by rw [hc'_eq]; exact htsra1⟩
  · intro hearly hcap
    have hrv : c'.recv = c1.recv := by rw [hc'_eq]
    have hrv1 : c1.recv = c0.recv := by rw [hc1eq]
    rw [hrv, hrv1]
    exact hstart_r hearly hcap
  · have hrc : c'.recv_cold = c1.recv_cold := by rw [hc'_eq]
    have hrv : c'.recv = c1.recv := by rw [hc'_eq]
    rw [hrc, hrv]
    exact hurg1 hus

theorem user_send_data_cold_sound {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E) (data : Slice U8) (urgent : Bool)
    (res : core.result.Result Unit user.CallError)
    (_hwf : RingWf lw c.send.buffer)
    (h : user.Conn.send_data bR bM eR eM c data urgent = ok (res, c'))
    (hcm : ColdMaskSound c) :
    ColdMaskSound c' := by
  unfold user.Conn.send_data at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some e =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact hcm
  | none =>
    obtain ⟨rm, hrm, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact hcm
    · obtain ⟨⟨_, r'⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases urgent with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact hcm
      | true =>
        simp only [↓reduceIte, lift, bind_ok] at h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact refresh_cold_mask_sound bR bM eR eM _ c1 hc1

theorem tcp_step_clock_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    let now1 : U64 := if now > s.clock then now else s.clock
    let s1 : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
    Tcp.step_clock mem s now = ok (now1, s1) ∧
    now1.val = max now.val s.clock.val ∧
    s1 = { s with clock := now1 } := by
  intro now1 s1
  unfold Tcp.step_clock
  by_cases h : now > s.clock
  · have hv : s.clock.val < now.val := h
    have hnow1 : now1 = now := by simp [now1, h]
    have hs1 : s1 = { s with clock := now } := by simp [s1, h]
    refine ⟨by simp [h, hnow1, hs1], ?_, by rw [hnow1, hs1]⟩
    rw [hnow1]; exact (Nat.max_eq_left (Nat.le_of_lt hv)).symm
  · have hv : ¬ s.clock.val < now.val := h
    have hnow1 : now1 = s.clock := by simp [now1, h]
    have hs1 : s1 = s := by simp [s1, h]
    refine ⟨by simp [h, hnow1, hs1], ?_, by rw [hnow1, hs1]⟩
    rw [hnow1]; exact (Nat.max_eq_right (by omega)).symm

#print axioms refresh_cold_mask_sound
#print axioms user_consume_cold_sound
#print axioms user_consume_urgent_and_cold
#print axioms user_send_data_cold_sound
#print axioms tcp_step_clock_spec

end TcpLayerTopDataUser
