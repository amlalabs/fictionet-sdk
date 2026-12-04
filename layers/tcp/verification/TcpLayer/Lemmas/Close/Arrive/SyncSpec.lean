import TcpLayer.Lemmas.Close.Arrive.Spec
import TcpLayer.Lemmas.Arrive
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Data.Rfc.Rx
/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for synchronized-state arrivals

Shared total, named-projection Aeneas `*_spec` lemmas for `arrive_open_with`,
`arrive_open_general_with`, and every sub-helper they call on synchronized rows
(`Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`,
`TimeWait`). Used across `TimeWait`, `Closing`/`LastAck`, and `OpenFin` without
duplicating Aeneas plumbing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSyncSpec

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem seq_sub0_spec (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  unfold seq.sub0
  refine ⟨core.num.U64.saturating_sub a b, rfl, ?_⟩
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have ha : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem seq_le32_spec (a b : U32) :
    seq.le32 a b = ok (TcpProtoSpec.le32 (UInt32.ofNat a.val) (UInt32.ofNat b.val)) := by
  unfold seq.le32 TcpProtoSpec.le32
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp only [lift, bind_ok]
  have hsub : (core.num.U32.wrapping_sub b a).val =
      (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat := by
    change (b.bv - a.bv).toNat = (BitVec.ofNat 32 b.val - BitVec.ofNat 32 a.val).toNat
    have ha : BitVec.ofNat 32 a.val = a.bv := by apply BitVec.eq_of_toNat_eq; simp [a.hBounds]
    have hb : BitVec.ofNat 32 b.val = b.bv := by apply BitVec.eq_of_toNat_eq; simp [b.hBounds]
    rw [ha, hb]
  congr 1
  have h2 : (core.num.U32.wrapping_sub b a < 2147483648#u32) ↔
      (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat < 2 ^ 31 := by
    change (core.num.U32.wrapping_sub b a).val < 2147483648 ↔ _; rw [hsub]; rfl
  by_cases heq : UInt32.ofNat a.val = UInt32.ofNat b.val
  · have hz : (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat = 0 := by
      rw [heq, UInt32.sub_self]; rfl
    have ha2 : core.num.U32.wrapping_sub b a < 2147483648#u32 := h2.mpr (by omega)
    simp [heq, ha2]
  · have hbeq : (UInt32.ofNat a.val == UInt32.ofNat b.val) = false := beq_eq_false_iff_ne.mpr heq
    have hpos : 0 < (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat := by
      by_contra h0
      have h0' : UInt32.ofNat b.val - UInt32.ofNat a.val = 0 := by
        apply UInt32.ext; change (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat = 0; omega
      apply heq
      have := congrArg (· + UInt32.ofNat a.val) h0'
      simpa using this.symm
    have h231 : (2 ^ 31 : Nat) = 2147483648 := by decide
    by_cases hc2 : (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat < 2 ^ 31
    · have ha2 : core.num.U32.wrapping_sub b a < 2147483648#u32 := h2.mpr hc2
      simp only [hbeq, ha2, hpos, Bool.false_or, decide_true, Bool.true_and]
      exact (decide_eq_true (by omega)).symm
    · have ha2 : ¬ (core.num.U32.wrapping_sub b a < 2147483648#u32) := mt h2.mp hc2
      simp only [hbeq, ha2, hpos, Bool.false_or, decide_false, decide_true, Bool.true_and]
      exact (decide_eq_false (by omega)).symm

theorem conn_unsent_spec (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent iR iM eR eM c = ok u ∧
      u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) := by
  unfold conn.Conn.unsent
  obtain ⟨s1, hs1, hs1v⟩ := seq_sub0_spec c.incarnation.send.next c.incarnation.send.una
  obtain ⟨s2, hs2, hs2v⟩ := seq_sub0_spec (UScalar.cast .U64 c.send_buffer.len) s1
  have hcast : (UScalar.cast .U64 c.send_buffer.len).val = c.send_buffer.len.val := by
    rw [UScalar.cast_val_eq]
    have hlt : c.send_buffer.len.val < 2 ^ 64 := by
      have hb : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
      have hs : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
  refine ⟨s2, ?_, by omega⟩
  simp only [hs1, bind_ok, lift, hs2]

theorem ts_idle_limit_ms_spec :
    arrive.TS_IDLE_LIMIT_MS = ok 2073600000#u64 :=
  TcpLayerArrive.ts_idle_limit_ms_eq

theorem segment_length_spec_sync (seg : arrive.Seg) (htext : seg.text.val ≤ 65535) :
    ∃ len : U64, arrive.segment_length seg = ok len ∧
      len.val = seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
  unfold arrive.segment_length
  simp only [arrive_has_spec, bind_ok, lift]
  have hcast : (UScalar.cast .U64 seg.text).val = seg.text.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  set syn : U64 := if ((seg.flags &&& arrive.SYN) != 0#u8) then 1#u64 else 0#u64
  set fin : U64 := if ((seg.flags &&& arrive.FIN) != 0#u8) then 1#u64 else 0#u64
  have hsyn_eq : (if ((seg.flags &&& arrive.SYN) != 0#u8) then ok 1#u64 else ok 0#u64) = ok syn := by
    dsimp only [syn]; split <;> rfl
  have hfin_eq : (if ((seg.flags &&& arrive.FIN) != 0#u8) then ok 1#u64 else ok 0#u64) = ok fin := by
    dsimp only [fin]; split <;> rfl
  have hsyn_v : syn.val = if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0 := by
    dsimp only [syn]; split <;> rfl
  have hfin_v : fin.val = if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0 := by
    dsimp only [fin]; split <;> rfl
  have hsyn_le : syn.val ≤ 1 := by rw [hsyn_v]; split <;> omega
  have hfin_le : fin.val ≤ 1 := by rw [hfin_v]; split <;> omega
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 seg.text) (y := syn) (by omega))
  obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
    (UScalar.add_spec (x := s1) (y := fin) (by omega))
  refine ⟨s2, ?_, by omega⟩
  rw [hsyn_eq, bind_ok, hfin_eq, bind_ok, hs1, bind_ok, hs2]

/-- A fixed challenge window restarts when it is empty or has expired. -/
def challengeWindowRestart (c : conn.Conn B E) : Bool :=
  (c.incarnation.challenge.count = 0#u32) ||
    decide (c.settings.challenge_interval_ms.val ≤ c.now.val - c.incarnation.challenge.window_ms.val)

def challengeWindowStart (c : conn.Conn B E) : U64 :=
  if challengeWindowRestart c then c.now else c.incarnation.challenge.window_ms

def challengeWindowUsed (c : conn.Conn B E) : Nat :=
  if challengeWindowRestart c then 0 else c.incarnation.challenge.count.val

def challengeAckAvailable (c : conn.Conn B E) : Bool :=
  decide (challengeWindowUsed c < c.settings.challenge_limit.val)

theorem challengeWindowStart_le_now (c : conn.Conn B E)
    (old : c.incarnation.challenge.window_ms.val ≤ c.now.val) :
    (challengeWindowStart c).val ≤ c.now.val := by
  unfold challengeWindowStart
  split
  · exact Nat.le_refl _
  · exact old

/-- Suppression either uses all of a live window or a configured zero limit. -/
theorem challengeAckUnavailable {c : conn.Conn B E}
    (blocked : challengeAckAvailable c = false) :
    c.settings.challenge_limit.val = 0 ∨
      (c.now.val < c.incarnation.challenge.window_ms.val + c.settings.challenge_interval_ms.val ∧
        c.settings.challenge_limit.val ≤ c.incarnation.challenge.count.val) := by
  unfold challengeAckAvailable challengeWindowUsed at blocked
  have used : c.settings.challenge_limit.val ≤
      (if challengeWindowRestart c then 0 else c.incarnation.challenge.count.val) :=
    Nat.le_of_not_gt (of_decide_eq_false blocked)
  cases reset : challengeWindowRestart c
  · right
    simp only [reset, Bool.false_eq_true, ↓reduceIte] at used
    unfold challengeWindowRestart at reset
    have age := (Bool.or_eq_false_iff.mp reset).2
    have stillLive : ¬ c.settings.challenge_interval_ms.val ≤
        c.now.val - c.incarnation.challenge.window_ms.val := of_decide_eq_false age
    exact ⟨by omega, used⟩
  · left
    simp only [reset, ↓reduceIte] at used
    exact Nat.eq_zero_of_le_zero used

/-- Read the actual admission and fixed-window update, even if an ACK was
already owed before the challenge. -/
theorem owe_challenge_ack_window_spec (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c' ∧
      ∃ (sent : Bool) (ch : conn.ChallengeLimit),
        c' = { c with incarnation.ack_owed := if sent then true else c.incarnation.ack_owed, incarnation.challenge := ch } ∧
        c'.settings.challenge_limit = c.settings.challenge_limit ∧
        c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms ∧
        (c.incarnation.challenge.count.val ≤ c.settings.challenge_limit.val → ch.count.val ≤ c.settings.challenge_limit.val) ∧
        sent = challengeAckAvailable c ∧
        ch.window_ms = challengeWindowStart c ∧
        ch.count.val = challengeWindowUsed c + (if sent then 1 else 0) := by
  unfold conn.Conn.owe_challenge_ack
  obtain ⟨diff, hdiff, diffVal⟩ := seq_sub0_spec c.now c.incarnation.challenge.window_ms
  simp only [hdiff, bind_ok]
  set i1 := if (c.incarnation.challenge.count = 0#u32) || (diff >= c.settings.challenge_interval_ms)
    then c.now else c.incarnation.challenge.window_ms
  set i2 := if (c.incarnation.challenge.count = 0#u32) || (diff >= c.settings.challenge_interval_ms)
    then 0#u32 else c.incarnation.challenge.count
  have hpair : (if (c.incarnation.challenge.count = 0#u32) || (diff >= c.settings.challenge_interval_ms)
      then ok (c.now, 0#u32) else ok (c.incarnation.challenge.window_ms, c.incarnation.challenge.count)) = ok (i1, i2) := by
    dsimp only [i1, i2]; split <;> rfl
  have restart :
      ((c.incarnation.challenge.count = 0#u32) || (diff >= c.settings.challenge_interval_ms)) =
      challengeWindowRestart c := by
    unfold challengeWindowRestart
    change (decide (c.incarnation.challenge.count = 0#u32) ||
      decide (c.settings.challenge_interval_ms.val ≤ diff.val)) = _
    rw [diffVal]
  have start : i1 = challengeWindowStart c := by
    dsimp only [i1, challengeWindowStart]
    rw [restart]
  have used : i2.val = challengeWindowUsed c := by
    dsimp only [i2, challengeWindowUsed]
    rw [restart]
    split <;> rfl
  rw [hpair, bind_ok]
  by_cases hlt : i2 < c.settings.challenge_limit
  · have hltv : i2.val < c.settings.challenge_limit.val := hlt
    have hmax : c.settings.challenge_limit.val ≤ UScalar.max UScalarTy.U32 := by
      have hb : c.settings.challenge_limit.val < 2 ^ UScalarTy.U32.numBits := c.settings.challenge_limit.hBounds
      rw [UScalar.max_def]; simp [UScalarTy.numBits] at hb ⊢; omega
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.add_spec (x := i2) (y := 1#u32) (by have h1 : (1#u32).val = 1 := rfl; omega))
    refine ⟨{ c with incarnation.ack_owed := true, incarnation.challenge := { c.incarnation.challenge with window_ms := i1, count := i3 } },
      ?_, true, { c.incarnation.challenge with window_ms := i1, count := i3 }, rfl, rfl, rfl, ?_, ?_, start, ?_⟩
    · simp only [uncurry_apply_pair, hlt, ↓reduceIte, hi3, bind_ok]
    · intro _
      have one : (1#u32).val = 1 := rfl
      dsimp only
      omega
    · simp [challengeAckAvailable, ← used, hltv]
    · rw [hi3v, used]
      rfl
  · refine ⟨{ c with incarnation.challenge := { c.incarnation.challenge with window_ms := i1, count := i2 } },
      ?_, false, { c.incarnation.challenge with window_ms := i1, count := i2 }, rfl, rfl, rfl, ?_, ?_, start, ?_⟩
    · simp only [uncurry_apply_pair, hlt, ↓reduceIte]
    · intro hle
      have zero : (0#u32).val = 0 := rfl
      dsimp only [i2]
      split <;> omega
    · have tooMany : ¬ i2.val < c.settings.challenge_limit.val := hlt
      simp [challengeAckAvailable, ← used, tooMany]
    · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using used

/-- The challenge write stays within the live configured limit. -/
theorem owe_challenge_ack_spec (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c' ∧
      ∃ (sent : Bool) (ch : conn.ChallengeLimit),
        c' = { c with incarnation.ack_owed := if sent then true else c.incarnation.ack_owed, incarnation.challenge := ch } ∧
        c'.settings.challenge_limit = c.settings.challenge_limit ∧
        c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms ∧
        (c.incarnation.challenge.count.val ≤ c.settings.challenge_limit.val → ch.count.val ≤ c.settings.challenge_limit.val) := by
  obtain ⟨row, run, sent, challenge, frame, limit, interval, bound, _⟩ :=
    owe_challenge_ack_window_spec iR iM eR eM c
  exact ⟨row, run, sent, challenge, frame, limit, interval, bound⟩

/-- Read the modeled challenge condition from a suppressed native admission. -/
theorem native_challenge_arrival_ok {M : Type} {lcfg : LocalConfig} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry M)} {x : Rx} {c : conn.Conn B E}
    (clock : x.t = c.now.val)
    (limit : c.settings.challenge_limit.val = challengeLimitNow cfg tr)
    (interval : c.settings.challenge_interval_ms.val = challengeIntervalNow cfg tr)
    (count : c.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince lcfg a tr c.incarnation.challenge.window_ms.val)
    (host : x.d.hostThrottled = false)
    (suppressed : x.d.throttled = true → challengeAckAvailable c = false) :
    ChallengeArrivalOk lcfg cfg a tr x := by
  apply TcpLayerTopDataRfcRx.challengeArrivalOk_of_window host
    (nativeCount := c.incarnation.challenge.count.val) (start := c.incarnation.challenge.window_ms.val)
  intro blocked
  rcases challengeAckUnavailable (suppressed blocked) with zero | ⟨live, reached⟩
  · exact Or.inl (limit.symm.trans zero)
  · exact Or.inr ⟨by rw [clock, ← interval]; exact live, by rwa [← limit], count⟩

/-- The fixed-window challenge write (`owe_challenge_ack_window_spec`'s window start and
count) preserves the count bound when its admission is recorded in the receive history. -/
theorem challenge_window_count_of_write {M : Type} {lcfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} {x : Rx} {m : RecvMore} {c : conn.Conn B E} {ch : conn.ChallengeLimit}
    (clock : x.t = c.now.val)
    (window : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (count : c.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince lcfg a tr c.incarnation.challenge.window_ms.val)
    (started : ch.window_ms = challengeWindowStart c)
    (used : ch.count.val = challengeWindowUsed c + (if challengeAckAvailable c = true then 1 else 0))
    (recorded : challengeAckAvailable c = true → challengeAnswered lcfg a (proj tr) x = true) :
    ch.window_ms.val ≤ c.now.val ∧
      ch.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince lcfg a (tr ++ [.received x m])
        ch.window_ms.val := by
  have start : (challengeWindowStart c).val ≤ c.now.val := challengeWindowStart_le_now c window
  rw [started, used]
  refine ⟨start, TcpLayerTopDataRfcRx.challengeCountSince_received_bound x m
    (challengeAckAvailable c) ?_ (fun yes => ⟨recorded yes, by rwa [clock]⟩)⟩
  unfold challengeWindowStart challengeWindowUsed
  cases restarted : challengeWindowRestart c
  · simpa [restarted] using count
  · simp [restarted]

/-- The exact native challenge write preserves the count bound when its
admission is recorded in the receive history. -/
theorem native_challenge_window_count_after {M : Type} {lcfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} {x : Rx} {m : RecvMore} {c after : conn.Conn B E}
    (run : conn.Conn.owe_challenge_ack iR iM eR eM c = ok after)
    (clock : x.t = c.now.val)
    (window : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (count : c.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince lcfg a tr c.incarnation.challenge.window_ms.val)
    (recorded : challengeAckAvailable c = true → challengeAnswered lcfg a (proj tr) x = true) :
    after.incarnation.challenge.window_ms.val ≤ after.now.val ∧
      after.incarnation.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince lcfg a (tr ++ [.received x m])
          after.incarnation.challenge.window_ms.val := by
  obtain ⟨result, read, sent, challenge, frame, _, _, _, admission, started, used⟩ :=
    owe_challenge_ack_window_spec iR iM eR eM c
  rw [run] at read
  obtain rfl := Result.ok_injective read
  rw [frame]
  change challenge.window_ms.val ≤ c.now.val ∧ challenge.count.val ≤ _
  exact challenge_window_count_of_write clock window count started
    (by rw [used, admission]) recorded

/-- Total spec for `arrive.Conn.paws_rejects_fields`. -/
theorem paws_rejects_fields_spec (c : conn.Conn B E) (flags : U8)
    (stamps : Option (U32 × U32)) :
    arrive.Conn.paws_rejects_fields iR iM eR eM c flags stamps =
      ok (if ((flags &&& arrive.RST) != 0#u8) then false
          else match c.incarnation.agreed.stamps, stamps with
            | .On, some (v, _) =>
              TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
            | _, _ => false) := by
  unfold arrive.Conn.paws_rejects_fields
  rw [arrive_has_spec, bind_ok]
  cases hrst : ((flags &&& arrive.RST) != 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hst : c.incarnation.agreed.stamps with
    | Off => simp
    | On =>
      simp only [bind_ok, ↓reduceIte]
      cases hss : stamps with
      | none => rfl
      | some p =>
        rcases p with ⟨v, echo⟩
        simp only [uncurry_apply_pair, seq_lt32_spec, bind_ok]
        cases hlt : TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val)
        · simp
        · simp only [↓reduceIte, Bool.true_and]
          obtain ⟨d, hd, hdv⟩ := seq_sub0_spec c.now c.incarnation.recv_cold.ts_recent_at
          rw [hd, bind_ok, ts_idle_limit_ms_spec, bind_ok]
          congr 1
          have hlim : (2073600000#u64).val = TcpProtoSpec.tsIdleLimitMs := by decide
          by_cases hle : d <= 2073600000#u64
          · have hlev : d.val ≤ (2073600000#u64).val := hle
            rw [decide_eq_true hle, decide_eq_true (by omega)]
          · have hlev : ¬ (d.val ≤ (2073600000#u64).val) := hle
            rw [decide_eq_false hle, decide_eq_false (by omega)]
  · simp

theorem paws_rejects_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.paws_rejects iR iM eR eM c seg =
      ok (if ((seg.flags &&& arrive.RST) != 0#u8) then false
          else match c.incarnation.agreed.stamps, seg.stamps with
            | .On, some (v, _) =>
              TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
            | _, _ => false) :=
  paws_rejects_fields_spec iR iM eR eM c seg.flags seg.stamps

/-- Total spec for 2H `arrive.Conn.note_timestamp` (with antipode/24-day idle guard). -/
theorem note_timestamp_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.note_timestamp iR iM eR eM c seg = ok c' ∧
      match seg.stamps with
      | none => c' = c
      | some (val, _) =>
        ∃ pos : U64, seq.lift_seq c.incarnation.recv.next seg.seq = ok pos ∧
          let upd : Bool := decide (pos.val ≤ c.last_ack_sent.val) &&
            (TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat val.val) ||
              decide (TcpProtoSpec.tsIdleLimitMs < c.now.val - c.incarnation.recv_cold.ts_recent_at.val))
          c' = if upd then
                 { c with incarnation.ts_recent := val, incarnation.recv_cold := { c.incarnation.recv_cold with ts_recent_at := c.now } }
               else c := by
  unfold arrive.Conn.note_timestamp
  cases hst : seg.stamps with
  | none => exact ⟨c, rfl, rfl⟩
  | some p =>
    rcases p with ⟨val, echo⟩
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    obtain ⟨pos, hpos, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
    obtain ⟨d, hd, hdv⟩ := seq_sub0_spec c.now c.incarnation.recv_cold.ts_recent_at
    have hidle : (2073600000#u64).val = TcpProtoSpec.tsIdleLimitMs := by decide
    refine ⟨_, ?_, pos, hpos, rfl⟩
    simp only [uncurry_apply_pair, hpos, bind_ok]
    by_cases hle : pos <= c.last_ack_sent
    · have hlev : pos.val ≤ c.last_ack_sent.val := hle
      simp only [hle, hlev, decide_true, Bool.true_and, ↓reduceIte, seq_le32_spec, bind_ok]
      cases hle32 : TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat val.val)
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hd, bind_ok, ts_idle_limit_ms_spec]
        by_cases hgt : d > 2073600000#u64
        · have hgtv : (2073600000#u64).val < d.val := hgt
          simp [hgt, show TcpProtoSpec.tsIdleLimitMs < c.now.val - c.incarnation.recv_cold.ts_recent_at.val by omega]
        · have hgtv : ¬ ((2073600000#u64).val < d.val) := hgt
          simp [hgt, show ¬ (TcpProtoSpec.tsIdleLimitMs < c.now.val - c.incarnation.recv_cold.ts_recent_at.val) by omega]
      · simp
    · have hlev : ¬ (pos.val ≤ c.last_ack_sent.val) := hle
      simp [hle, hlev]

/-- Total spec for `alive.Conn.heard`. -/
theorem heard_spec (c : conn.Conn B E) (now : U64) :
    ∃ c', alive.Conn.heard iR iM eR eM c now = ok c' ∧
      (c.incarnation.idle = conn.Idle.Off → c' = c) ∧
      (c.incarnation.idle = conn.Idle.On →
        let c1 : conn.Conn B E := { c with
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          incarnation.probes_unanswered := 0#u8,
          incarnation.last_heard := now,
          incarnation.keep_alive_from := now }
        ∃ tm : conn.Timers,
          c' = { c1 with
            incarnation.keep_alive_at := keepAliveVal c1,
            incarnation.user_timeout_at := userTimeoutVal c1,
            incarnation.timers := tm } ∧
          tm.retransmit = c.incarnation.timers.retransmit ∧
          tm.ack = c.incarnation.timers.ack ∧
          tm.time_wait = c.incarnation.timers.time_wait ∧
          tm.persist = c.incarnation.timers.persist ∧
          tm.idle.val = min (keepAliveVal c1).val (userTimeoutVal c1).val ∧
          tm.wake.val = min c.incarnation.timers.retransmit.val
            (min c.incarnation.timers.ack.val (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val tm.idle.val)))) := by
  unfold alive.Conn.heard alive.Conn.idle_on
  cases hi : c.incarnation.idle with
  | Off =>
    refine ⟨c, by simp [hi], fun _ => rfl, fun h => by cases h⟩
  | On =>
    let c1 : conn.Conn B E := { c with
      incarnation.keep_alive_owed := conn.KeepAlive.No,
      incarnation.probes_unanswered := 0#u8,
      incarnation.last_heard := now,
      incarnation.keep_alive_from := now }
    obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c1
    refine ⟨_, ?_, (fun h => by cases h), fun _ =>
      ⟨{ c1.incarnation.timers with idle := idl, wake := w }, rfl, rfl, rfl, rfl, rfl, hidlv, hwv⟩⟩
    have hc1_idle :
        ({ c with
          incarnation.idle := conn.Idle.On,
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          incarnation.probes_unanswered := 0#u8,
          incarnation.last_heard := now,
          incarnation.keep_alive_from := now } : conn.Conn B E) = c1 := by
      dsimp only [c1]; rw [hi]
    simp only [hi, bind_ok, ↓reduceIte]
    rw [hc1_idle, harm]
    simp only [c1, hi]

/-- Before SYN acknowledgment, only the inactive probe clock and cold mask are updated. -/
theorem zwp_acked_before_syn_ack (c : conn.Conn B E)
    (unacked : c.send.una.val ≤ c.send.iss.val) :
    let inactive := { c with incarnation.retrans.probe_since := seq.FAR }
    ∃ cm : U8, alive.Conn.zwp_acked iR iM eR eM c = ok { inactive with incarnation.cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { inactive with incarnation.cold_mask := cm } := by
  unfold alive.Conn.zwp_acked
  rw [ite_eq_left (show c.send.una ≤ c.send.iss from unacked)]
  exact refresh_cold_mask_spec iR iM eR eM { c with incarnation.retrans.probe_since := seq.FAR }

/-- After the local SYN is acknowledged, a zero-window ACK restarts the stall clock. -/
theorem zwp_acked_spec (c : conn.Conn B E)
    (acked : c.send.iss.val < c.send.una.val) :
    let c1 : conn.Conn B E := { c with
      incarnation.probe_answered := if c.incarnation.retrans.probe_seen then conn.Answered.Yes else c.incarnation.probe_answered,
      incarnation.outstanding_since := c.now,
      incarnation.retrans := { c.incarnation.retrans with
        una_since := c.now,
        retry_since := c.now,
        probe_since := seq.FAR,
        retransmissions := 0#u8,
        r1_advised := false } }
    ∃ cm : U8, alive.Conn.zwp_acked iR iM eR eM c = ok { c1 with incarnation.cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c1 with incarnation.cold_mask := cm } := by
  let c1 : conn.Conn B E := { c with
    incarnation.probe_answered := if c.incarnation.retrans.probe_seen then conn.Answered.Yes else c.incarnation.probe_answered,
    incarnation.outstanding_since := c.now,
    incarnation.retrans := { c.incarnation.retrans with
      una_since := c.now,
      retry_since := c.now,
      probe_since := seq.FAR,
      retransmissions := 0#u8,
      r1_advised := false } }
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
  refine ⟨cm, ?_, hdef, hsound⟩
  unfold alive.Conn.zwp_acked
  rw [ite_eq_right (show ¬ c.send.una ≤ c.send.iss from Nat.not_le_of_gt acked)]
  have ha : (if c.incarnation.retrans.probe_seen then ok conn.Answered.Yes else ok c.incarnation.probe_answered) =
      ok (if c.incarnation.retrans.probe_seen then conn.Answered.Yes else c.incarnation.probe_answered) := by
    split <;> rfl
  rw [ha, bind_ok]
  exact hcm

/-- Both zero-window ACK branches keep the same row apart from stall bookkeeping. -/
theorem zwp_acked_frame_spec (c : conn.Conn B E) :
    ∃ d, alive.Conn.zwp_acked iR iM eR eM c = ok d ∧
      d = { c with
        incarnation.cold_mask := d.cold_mask
        incarnation.probe_answered := d.probe_answered
        incarnation.outstanding_since := d.outstanding_since
        incarnation.retrans := d.retrans } ∧
      (d.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      d.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      ColdMaskSound d := by
  by_cases acked : c.send.iss.val < c.send.una.val
  · obtain ⟨cm, run, deferred, sound⟩ := zwp_acked_spec iR iM eR eM c acked
    exact ⟨_, run, rfl, deferred, rfl, sound⟩
  · obtain ⟨cm, run, deferred, sound⟩ :=
      zwp_acked_before_syn_ack iR iM eR eM c (Nat.le_of_not_gt acked)
    exact ⟨_, run, rfl, deferred, rfl, sound⟩

/-- Total spec for 2H `arrive.Conn.reset` in any non-`SynReceived` state. -/
theorem reset_sync_spec (c : conn.Conn B E) (hns : c.incarnation.state ≠ conn.State.SynReceived) :
    ∃ cm : U8,
      let c1 : conn.Conn B E :=
        { c with
          incarnation.state := conn.State.Closed,
          owes := resetOwes c.reset,
          incarnation.ack_owed := false,
          changed := true,
          incarnation.cold_mask := c.incarnation.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
          incarnation.timers := conn.Timers.NONE,
          incarnation.send.fin := conn.Fin.None,
          incarnation.retrans.first_handoff := .None,
          incarnation.tw_at_far := false,
          send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
          recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
          early := { c.early with len := 0#usize, dropped := 0#u64 },
          sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
          incarnation.keep_alive_at := seq.FAR,
          incarnation.user_timeout_at := seq.FAR,
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          reopen := reopenStateNoneVal,
          reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } }
      arrive.Conn.reset iR iM eR eM c = ok { c1 with incarnation.cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      ColdMaskSound { c1 with incarnation.cold_mask := cm } := by
  let c1 : conn.Conn B E :=
    { c with
      incarnation.state := conn.State.Closed,
      owes := resetOwes c.reset,
      incarnation.ack_owed := false,
      changed := true,
      incarnation.cold_mask := c.incarnation.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
      incarnation.timers := conn.Timers.NONE,
      incarnation.send.fin := conn.Fin.None,
      incarnation.retrans.first_handoff := .None,
      incarnation.tw_at_far := false,
      send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
      early := { c.early with len := 0#usize, dropped := 0#u64 },
      sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
      incarnation.keep_alive_at := seq.FAR,
      incarnation.user_timeout_at := seq.FAR,
      incarnation.keep_alive_owed := conn.KeepAlive.No,
      reopen := reopenStateNoneVal,
      reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } }
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
  have hdef0 : (cm.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef]
    dsimp only [c1]
    have hbv_val : ∀ u : U8, u.val = u.bv.toNat := fun _ => rfl
    have hbv : ((c.incarnation.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) =
        (((c.incarnation.cold_mask.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_DEFERRED.bv) :
          BitVec 8).toNat := by
      rw [hbv_val, hbv_val, ← BitVec.toNat_and]; rfl
    rw [hbv, BitVec.and_assoc]
    have hnot : (~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_DEFERRED.bv : BitVec 8) = 0#8 := by
      unfold conn.COLD_DEFERRED conn.COLD_IW; decide
    rw [hnot, BitVec.and_zero]; rfl
  refine ⟨cm, ?_, hdef0, hsound⟩
  unfold arrive.Conn.reset
  have hst_eta : ∀ o, c.incarnation.opened = o →
      ({ c with
        incarnation.state := c.incarnation.state,
        incarnation.opened := o,
        reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } } : conn.Conn B E) =
      { c with reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } } := by
    intro o ho; rw [← ho]
  cases hst : c.incarnation.state with
  | SynReceived => exact absurd hst hns
  | Closed | Listen | SynSent | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ho : c.incarnation.opened <;> (
      simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsub := hst_eta _ ho
      rw [hst] at hsub
      rw [hsub, close_row_spec, bind_ok]
      simp only [closedRow, conn.Conn.send, conn.Conn.cold_mask, ring.Ring.clear, assemble.Runs.clear, bind_ok]
      rw [← ho, TcpLayerTier1.reopen_has_saved_eq, bind_ok]
      have hcm' : conn.Conn.refresh_cold_mask iR iM eR eM c1 = ok { c1 with incarnation.cold_mask := cm } := hcm
      change (do
        let self2 ← conn.Conn.refresh_cold_mask iR iM eR eM c1
        ok { self2 with changed := true }) = ok { c1 with incarnation.cold_mask := cm }
      rw [hcm', bind_ok])

private theorem receive_window_range_spec (c : conn.Conn B E) (pos : U64)
    (limit : c.incarnation.recv.next.val < seq.LIMIT.val)
    (bounded : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824) :
    ∃ wnd : U64, conn.Conn.receive_window iR iM eR eM c = ok wnd ∧
      wnd.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val ∧
      seq.in_window c.incarnation.recv.next wnd pos =
        ok (decide (c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + wnd.val)) := by
  have limitVal : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨wnd, hwnd, hwndv⟩ : ∃ wnd : U64, conn.Conn.receive_window iR iM eR eM c = ok wnd ∧
      wnd.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
    unfold conn.Conn.receive_window; exact seq_sub0_spec c.incarnation.recv.edge c.incarnation.recv.next
  have hwrap : (core.num.U64.wrapping_add c.incarnation.recv.next wnd).val = c.incarnation.recv.next.val + wnd.val := by
    change (c.incarnation.recv.next.bv + wnd.bv).toNat = c.incarnation.recv.next.bv.toNat + wnd.bv.toNat
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by
      have h1 : c.incarnation.recv.next.bv.toNat = c.incarnation.recv.next.val := rfl
      have h2 : wnd.bv.toNat = wnd.val := rfl
      omega)
  have hinw : seq.in_window c.incarnation.recv.next wnd pos =
      ok (decide (c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + wnd.val)) := by
    unfold seq.in_window
    simp only [lift, bind_ok]
    congr 1
    by_cases h1 : c.incarnation.recv.next <= pos
    · have h1v : c.incarnation.recv.next.val ≤ pos.val := h1
      by_cases h2 : pos < core.num.U64.wrapping_add c.incarnation.recv.next wnd
      · have h2v : pos.val < (core.num.U64.wrapping_add c.incarnation.recv.next wnd).val := h2
        simp [h1, h2, show c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + wnd.val by omega]
      · have h2v : ¬ (pos.val < (core.num.U64.wrapping_add c.incarnation.recv.next wnd).val) := h2
        simp [h1, h2, show ¬ (c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + wnd.val) by omega]
    · have h1v : ¬ (c.incarnation.recv.next.val ≤ pos.val) := h1
      simp [h1, show ¬ (c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + wnd.val) by omega]
  exact ⟨wnd, hwnd, hwndv, hinw⟩

/-- An in-window RST away from RCV.NXT enters the native challenge path in
every state, including SYN-RECEIVED. -/
theorem arrive_reset_runs_challenge (c : conn.Conn B E) (sequence : U32) (pos : U64)
    (limit : c.incarnation.recv.next.val < seq.LIMIT.val)
    (bounded : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (read : seq.lift_seq c.incarnation.recv.next sequence = ok pos)
    (inside : c.incarnation.recv.next.val < pos.val ∧
      pos.val < c.incarnation.recv.next.val + (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)) :
    arrive.Conn.arrive_reset iR iM eR eM c sequence = (do
      let after ← conn.Conn.owe_challenge_ack iR iM eR eM c
      ok (if after.incarnation.ack_owed then { after with owes := true } else after)) := by
  obtain ⟨wnd, window, size, accept⟩ := receive_window_range_spec iR iM eR eM c pos limit bounded
  have different : pos ≠ c.incarnation.recv.next := by
    intro same
    rw [same] at inside
    exact (Nat.lt_irrefl _) inside.1
  have admits : c.incarnation.recv.next.val ≤ pos.val ∧
      pos.val < c.incarnation.recv.next.val + wnd.val := by rw [size]; omega
  unfold arrive.Conn.arrive_reset
  rw [read, bind_ok]
  simp only [different, ↓reduceIte, window, bind_ok, accept, admits, and_self, decide_true]
  congr 1
  funext after
  cases after.incarnation.ack_owed <;> rfl

/-- Outside SYN-RECEIVED the SYN check challenges the unchanged row. -/
theorem arrive_open_syn_runs_challenge (c : conn.Conn B E) (seg : arrive.Seg)
    (hns : c.incarnation.state ≠ conn.State.SynReceived) :
    arrive.Conn.arrive_open_syn iR iM eR eM c seg = (do
      let after ← conn.Conn.owe_challenge_ack iR iM eR eM c
      ok (if after.incarnation.ack_owed then { after with owes := true } else after)) := by
  obtain ⟨c1, howe, sent, ch, hc1, -⟩ := owe_challenge_ack_spec iR iM eR eM c
  have inact := TcpLayerArrive.crossing_arrived_inactive iR iM eR eM c1 seg
    (.inl (by rw [hc1]; exact hns))
  unfold arrive.Conn.arrive_open_syn
  cases state : c.incarnation.state
  case SynReceived => exact (hns state).elim
  all_goals
    have frame : {c with incarnation.state := c.incarnation.state} = c := rfl
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← state, frame, howe, bind_ok, bind_ok]
    cases c1.incarnation.ack_owed <;>
      simp [TcpLayerArrive.has_ack, inact]

/-- Total spec for 2H `arrive.Conn.arrive_reset` in any non-`SynReceived` state. -/
theorem arrive_reset_sync_spec (c : conn.Conn B E) (sequence : U32)
    (hns : c.incarnation.state ≠ conn.State.SynReceived)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824) :
    ∃ pos : U64, seq.lift_seq c.incarnation.recv.next sequence = ok pos ∧
      ∃ c' : conn.Conn B E, arrive.Conn.arrive_reset iR iM eR eM c sequence = ok c' ∧
        (pos = c.incarnation.recv.next →
          ∃ cm : U8,
            c' = { c with
              incarnation.state := conn.State.Closed,
              owes := resetOwes c.reset,
              incarnation.ack_owed := false,
              changed := true,
              incarnation.cold_mask := cm, incarnation.timers := conn.Timers.NONE,
              incarnation.send.fin := conn.Fin.None,
              incarnation.retrans.first_handoff := .None,
              incarnation.tw_at_far := false,
              send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
              recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
              early := { c.early with len := 0#usize, dropped := 0#u64 },
              sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
              incarnation.keep_alive_at := seq.FAR,
              incarnation.user_timeout_at := seq.FAR,
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              reopen := reopenStateNoneVal,
              reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } } ∧
            (cm.val &&& conn.COLD_DEFERRED.val) = 0 ∧
            ColdMaskSound c') ∧
        (pos ≠ c.incarnation.recv.next →
          c.incarnation.recv.next.val < pos.val ∧ pos.val < c.incarnation.recv.next.val + (c.incarnation.recv.edge.val - c.incarnation.recv.next.val) →
          ∃ (sent : Bool) (ch : conn.ChallengeLimit),
            let c1 := { c with incarnation.ack_owed := if sent then true else c.incarnation.ack_owed, incarnation.challenge := ch }
            c' = (if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
            c'.settings.challenge_limit = c.settings.challenge_limit ∧
            c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms ∧
            (c.incarnation.challenge.count.val ≤ c.settings.challenge_limit.val → ch.count.val ≤ c.settings.challenge_limit.val)) ∧
        (pos ≠ c.incarnation.recv.next →
          ¬ (c.incarnation.recv.next.val < pos.val ∧ pos.val < c.incarnation.recv.next.val + (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)) →
          c' = c) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨pos, hpos, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sequence (by omega))
  by_cases heq : pos = c.incarnation.recv.next
  · obtain ⟨cm, hrst, hdef0, hsound⟩ := reset_sync_spec iR iM eR eM c hns
    refine ⟨pos, hpos, _, ?_, (fun _ => ⟨cm, rfl, hdef0, hsound⟩),
      (fun hne => absurd heq hne), (fun hne => absurd heq hne)⟩
    unfold arrive.Conn.arrive_reset
    rw [hpos, bind_ok]
    simp only [heq, ↓reduceIte, hrst]
  · obtain ⟨wnd, hwnd, hwndv, hinw⟩ := receive_window_range_spec iR iM eR eM c pos hrx_lim hW
    have hpos_ne_val : pos.val ≠ c.incarnation.recv.next.val := fun hv => heq (UScalar.eq_of_val_eq hv)
    by_cases hin : c.incarnation.recv.next.val < pos.val ∧ pos.val < c.incarnation.recv.next.val + (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
    · obtain ⟨c1, howe, sent, ch, hc1, hlim_eq, hint_eq, hch_le⟩ := owe_challenge_ack_spec iR iM eR eM c
      refine ⟨pos, hpos, if c1.incarnation.ack_owed then { c1 with owes := true } else c1, ?_,
        (fun h => absurd h heq),
        (fun _ _ => ⟨sent, ch, by rw [hc1],
          by split <;> exact hlim_eq, by split <;> exact hint_eq, hch_le⟩),
        (fun _ hnot => absurd hin hnot)⟩
      unfold arrive.Conn.arrive_reset
      rw [hpos, bind_ok]
      simp only [heq, ↓reduceIte, hwnd, bind_ok, hinw, hwndv,
        show c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + (c.incarnation.recv.edge.val - c.incarnation.recv.next.val) by omega,
        and_self, decide_true, howe]
      cases c1.incarnation.ack_owed <;> rfl
    · refine ⟨pos, hpos, c, ?_,
        (fun h => absurd h heq),
        (fun _ h => absurd h hin),
        (fun _ _ => rfl)⟩
      unfold arrive.Conn.arrive_reset
      rw [hpos, bind_ok]
      have hnot_in : ¬ (c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)) := by
        omega
      simp only [heq, ↓reduceIte, hwnd, bind_ok, hinw, hwndv, hnot_in, decide_false, Bool.false_eq_true]

/-- Total spec for `arrive.Conn.arrive_open_syn` in any non-`SynReceived` state. -/
theorem arrive_open_syn_sync_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (hns : c.incarnation.state ≠ conn.State.SynReceived)
    (_hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_open_syn iR iM eR eM c seg = ok c' ∧
      ∃ (sent : Bool) (ch : conn.ChallengeLimit),
        let c1 := { c with incarnation.ack_owed := if sent then true else c.incarnation.ack_owed, incarnation.challenge := ch }
        c' = (if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
        c'.settings.challenge_limit = c.settings.challenge_limit ∧
        c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms ∧
        (c.incarnation.challenge.count.val ≤ c.settings.challenge_limit.val → ch.count.val ≤ c.settings.challenge_limit.val) ∧
        conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 := by
  obtain ⟨c1, howe, sent, ch, hc1, hlim_eq, hint_eq, hch_le⟩ := owe_challenge_ack_spec iR iM eR eM c
  refine ⟨if c1.incarnation.ack_owed then { c1 with owes := true } else c1, ?_,
    sent, ch, by rw [hc1], by split <;> exact hlim_eq,
    by split <;> exact hint_eq, hch_le, hc1 ▸ howe⟩
  rw [arrive_open_syn_runs_challenge iR iM eR eM c seg hns, howe, bind_ok]

/-- Total spec for `arrive.Conn.arrive_text` when `takes_text = false` (`CloseWait`,
`Closing`, `LastAck`, `TimeWait`) and `c.incarnation.recv.fin = true`. -/
theorem arrive_text_no_data_spec (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.incarnation.state = conn.State.CloseWait ∨ c.incarnation.state = conn.State.Closing ∨
              c.incarnation.state = conn.State.LastAck ∨ c.incarnation.state = conn.State.TimeWait)
    (hrfin : c.incarnation.recv.fin = true)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = false → c' = c) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = true →
        (c.incarnation.state = conn.State.TimeWait →
          ∃ tm : conn.Timers,
            c' = { c with
              incarnation.state := conn.State.TimeWait, changed := true, incarnation.ack_owed := true, incarnation.timers := tm,
              incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.incarnation.state ≠ conn.State.TimeWait → c' = { c with incarnation.ack_owed := true })) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨pos, hpos, hpos_v⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
  have hpos_le : pos.val ≤ c.incarnation.recv.next.val + 2147483648 := by
    rw [hpos_v]; unfold TcpLayerAcceptable.lifted
    have hdist_lt : TcpLayerAcceptable.dist c.incarnation.recv.next.val seg.seq.val < 4294967296 := by
      unfold TcpLayerAcceptable.dist; exact Nat.mod_lt _ (by decide)
    split <;> omega
  have hfrom_le : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  obtain ⟨tp, htp, _⟩ := ok_of_spec
    (UScalar.add_spec (x := pos)
      (y := core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)) (by omega))
  have hnot_lim : ¬ (c.incarnation.recv.next >= seq.LIMIT) := by
    intro h; have : c.incarnation.recv.next.val ≥ seq.LIMIT.val := h; omega
  have heta : { c with incarnation.state := c.incarnation.state } = c := rfl
  have hcase : ∀ (b_fin : Bool), ((seg.flags &&& arrive.FIN) != 0#u8) = b_fin →
      arrive.Conn.arrive_text iR iM eR eM c seg bytes =
        if b_fin then
          (do let self1 ← arrive.Conn.arrive_fin iR iM eR eM c
              if self1.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM self1 else ok self1)
        else ok c := by
    intro b_fin hfin
    unfold arrive.Conn.arrive_text
    rcases hstate with hst | hst | hst | hst <;> (
      rw [hst]
      simp only [bind_ok, uncurry_apply_pair, lift, hpos, arrive_has_spec, htp, hfin,
        Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      have statePreserved (st : conn.State) (eq : c.incarnation.state = st) :
          ({ c with incarnation.state := st } : conn.Conn B E) = c := by
        exact congrArg (fun st => { c with incarnation.state := st }) eq.symm
      cases b_fin
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hnot_lim, statePreserved _ hst]
      · simp only [↓reduceIte, hrfin, Bool.true_or, statePreserved _ hst])
  cases hfin : ((seg.flags &&& arrive.FIN) != 0#u8)
  · refine ⟨c, by rw [hcase false hfin]; rfl, fun _ => rfl, fun h => by cases h⟩
  · obtain ⟨c', haf, hrf_t, _⟩ := arrive_fin_spec iR iM eR eM c hrx_lim
    have hspec_rf := hrf_t hrfin
    have hnot_lim' : ¬ (c'.incarnation.recv.next >= seq.LIMIT) := by
      by_cases htw : c.incarnation.state = conn.State.TimeWait
      · obtain ⟨tm, hc', _⟩ := hspec_rf.1 htw; rw [hc']; exact hnot_lim
      · rw [hspec_rf.2 htw]; exact hnot_lim
    refine ⟨c', ?_, (fun h => by cases h), fun _ => hspec_rf⟩
    rw [hcase true hfin]
    simp only [↓reduceIte, haf, bind_ok, hnot_lim']

/-- For any Phase 3 arrival (`state ≠ Established` or `FIN = true`), header
prediction is always `false`, so `arrive_open` equals `arrive_open_general`. -/
theorem arrive_open_eq_general_of_phase3 (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hp3 : c.incarnation.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true) :
    arrive.Conn.arrive_open iR iM eR eM c seg bytes =
      arrive.Conn.arrive_open_general iR iM eR eM c seg bytes := by
  unfold arrive.Conn.arrive_open
  obtain ⟨w, hw, _⟩ := TcpLayerArrive.wire_val c.incarnation.recv.next
  have hmask_ne : ((seg.flags &&& arrive.FIN) != 0#u8) = true →
      (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) ≠ arrive.ACK := by
    intro hfin heq
    have hfv : (seg.flags.val &&& 1) ≠ 0 := by
      have hne : (seg.flags &&& arrive.FIN) ≠ 0#u8 := bne_iff_ne.mp hfin
      intro hz; apply hne; apply UScalar.eq_of_val_eq
      have hand : (seg.flags &&& arrive.FIN).val = seg.flags.val &&& arrive.FIN.val :=
        BitVec.toNat_and seg.flags.bv arrive.FIN.bv
      have hfinv : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
      rw [hand, hfinv]; exact hz
    have hm : ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) = 247#u8 := by
      unfold arrive.SYN arrive.RST arrive.FIN arrive.URG arrive.ECE arrive.CWR arrive.ACK; decide
    have hbit0 : ((seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)).val &&& 1) ≠ 0 := by
      rw [hm]
      have hand : (seg.flags &&& 247#u8).val = seg.flags.val &&& (247#u8).val :=
        BitVec.toNat_and seg.flags.bv (247#u8).bv
      have h247 : (247#u8).val = 247 := rfl
      rw [hand, h247, Nat.and_assoc]
      have h1 : (247 &&& 1) = 1 := by decide
      rw [h1]; exact hfv
    have hack0 : (arrive.ACK.val &&& 1) = 0 := by unfold arrive.ACK; decide
    rw [heq] at hbit0
    exact hbit0 hack0
  have heta : ∀ (fi : conn.Fin) (id_ : conn.Idle) (st : conn.Stamps),
      c.incarnation.send.fin = fi → c.incarnation.idle = id_ → c.incarnation.agreed.stamps = st →
      ({ c with
        incarnation.state := c.incarnation.state,
        incarnation.idle := id_,
        incarnation.agreed := { c.incarnation.agreed with stamps := st },
        incarnation.send := { c.incarnation.send with fin := fi } } : conn.Conn B E) = c := by
    intro fi id_ st hfi hid_ hst; rw [← hfi, ← hid_, ← hst]
  cases hst : c.incarnation.state with
  | Established =>
    rcases hp3 with hne | hfin
    · exact absurd hst hne
    · have hne_ack : decide ((seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
          arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK) = false :=
        decide_eq_false (hmask_ne hfin)
      simp only [bind_ok, uncurry_apply_pair, lift, hw]
      cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;> cases hs : c.incarnation.agreed.stamps <;> (
        have he := heta _ _ _ hf hi hs; rw [hst] at he
        simp only [bind_ok, uncurry_apply_pair, he, paws_rejects_fields_spec,
          Bool.true_and, hne_ack, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
  | Closed | Listen | SynSent | SynReceived | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    simp only [bind_ok, uncurry_apply_pair, lift, hw]
    cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;> cases hs : c.incarnation.agreed.stamps <;> (
      have he := heta _ _ _ hf hi hs; rw [hst] at he
      simp only [bind_ok, uncurry_apply_pair, he, paws_rejects_fields_spec,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte])

/-- Reduces `arrive.Conn.arrive_open_with` (when `canReopenTw = false` and Phase 3)
to a single `arrive.Conn.arrive_open_general_with` call with exact effective
`(sack', sack_len', ce')`. -/
theorem arrive_open_with_reduce_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (ordinary : reopenTwScope c seg = false)
    (hp3 : c.incarnation.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (hns : c.incarnation.state ≠ conn.State.SynReceived) :
    let useWith : Bool :=
      ((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) &&
        ((seg.flags &&& arrive.ACK) != 0#u8)) ||
      (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))
    let sack' : Array fictionet_proto_tcp.segment.SackBlock 4#usize :=
      if useWith then decoded.options.sack else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len' : U8 := if useWith then decoded.options.sack_len else 0#u8
    let ce' : Bool := if useWith then ce else false
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack' sack_len' ce' := by
  unfold arrive.Conn.arrive_open_with
  rw [time_wait_syn_freshness_spec, ordinary]
  have notAwaited : arrive.Conn.crossing_awaited iR iM eR eM c = ok false := by
    unfold arrive.Conn.crossing_awaited
    cases state : c.incarnation.state
    case SynReceived => exact (hns state).elim
    all_goals
      cases c.incarnation.send_cold.crossing <;> simp only [bind_ok, Bool.false_and]
  simp only [notAwaited, Bool.false_eq_true, ↓reduceIte, arrive_has_spec, bind_ok]
  have restoreOrder (run : Result (arrive.Reply × conn.Conn B E)) :
      (do
        let (row, reply) ← (do let (reply, row) ← run; ok (row, reply))
        ok (reply, row)) = run := by
    rw [Std.bind_assoc]
    calc
      _ = Std.bind run Result.ok := by
        congr 1
        funext value
        cases value
        simp only [bind_ok, uncurry_apply_pair]
      _ = run := Std.bind_pure run
  have heta : ∀ (e : conn.Ecn) (s : conn.Sack),
      c.incarnation.agreed.ecn = e → c.incarnation.agreed.sack = s →
      ({ c with incarnation.agreed := { c.incarnation.agreed with sack := s, ecn := e } } : conn.Conn B E) = c := by
    intro e s he hs; rw [← he, ← hs]
  cases he : c.incarnation.agreed.ecn <;> cases hs : c.incarnation.agreed.sack <;> (
    have h_eq := heta _ _ he hs
    simp only [bind_ok, uncurry_apply_pair, h_eq]
    by_cases hcond : ((((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8)) &&
        ((seg.flags &&& arrive.ACK) != 0#u8)) ||
      (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))) = true
    · simp only [he, hs] at hcond ⊢
      simp only [hcond, ↓reduceIte]
      exact restoreOrder _
    · simp only [he, hs] at hcond ⊢
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [arrive_open_eq_general_of_phase3 iR iM eR eM c seg bytes hp3]
      exact restoreOrder _)

/-- `accept_ack` in `TimeWait`: MAX.SND.WND raised to the offered window and the
window field noted, nothing else. -/
theorem accept_ack_tw_spec (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack offered : U64)
    (hst : x.incarnation.state = conn.State.TimeWait)
    (hoff : (core.convert.num.FromU64U16.from seg.window <<< x.incarnation.agreed.send_shift) = ok offered) :
    arrive.Conn.accept_ack iR iM eR eM x seg sack sack_len ack =
      ok (arrive.Step.Go, { x with
        incarnation.has_rx_ack_window := true,
        incarnation.last_rx_ack_window := seg.window,
        incarnation.send := { x.incarnation.send with
          max_window := if offered > x.incarnation.send.max_window then offered else x.incarnation.send.max_window }, recovery_exit := none }) := by
  unfold arrive.Conn.accept_ack
  simp only [lift, bind_ok, hoff]
  by_cases hgt : offered > x.incarnation.send.max_window <;>
    simp only [hgt, ↓reduceIte, bind_ok, hst, uncurry_apply_pair]

/-- Total spec for 2H `arrive.Conn.arrive_ack_with` in `TimeWait`. An in-range
ACK raises MAX.SND.WND and notes the window field; when SND.UNA = ISS and the
ACK advances SND.UNA it also takes the window from the segment (RFC 9293
section 3.10.7.4). -/
theorem arrive_ack_with_tw_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.incarnation.state = conn.State.TimeWait)
    (huna_lim : c.incarnation.send.una.val < seq.LIMIT.val) (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (hsh : c.incarnation.agreed.send_shift.val ≤ 14) :
    ∃ ack : U64, seq.lift_seq c.incarnation.send.una seg.ack = ok ack ∧
      ∃ step c', arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
        let bad := ack.val < c.incarnation.send.una.val - c.incarnation.send.max_window.val ∨ ack.val > c.incarnation.send.max.val
        (bad → step = arrive.Step.Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
        (¬ bad → step = arrive.Step.Go ∧
          ∃ maxw' : U64,
            maxw'.val = max (seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val) c.incarnation.send.max_window.val ∧
            (¬ (c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val) →
              c' = { c with
                incarnation.has_rx_ack_window := true,
                incarnation.last_rx_ack_window := seg.window,
                incarnation.send := { c.incarnation.send with max_window := maxw' }, recovery_exit := none }) ∧
            (c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val →
              ∃ (wnd pos : U64) (cm : U8),
                seq.lift_seq c.incarnation.recv.next seg.seq = ok pos ∧
                wnd.val = seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val ∧
                c' = { c with
                  incarnation.has_rx_ack_window := true,
                  incarnation.last_rx_ack_window := seg.window,
                  incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := maxw' }, recovery_exit := none })) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una seg.ack (by omega))
  obtain ⟨low, hlow, hlowv⟩ := seq_sub0_spec c.incarnation.send.una c.incarnation.send.max_window
  by_cases hbad : (ack < low) || (ack > c.incarnation.send.max)
  · have hbadp : ack.val < c.incarnation.send.una.val - c.incarnation.send.max_window.val ∨ ack.val > c.incarnation.send.max.val := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbad
      rcases hbad with h1 | h2
      · left; have : ack.val < low.val := h1; omega
      · right; exact h2
    refine ⟨ack, hack, arrive.Step.Drop, { c with incarnation.ack_owed := true }, ?_,
      fun _ => ⟨rfl, rfl⟩, fun hnot => absurd hbadp hnot⟩
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hbad, ↓reduceIte]
  · have hgoodp : ¬ (ack.val < c.incarnation.send.una.val - c.incarnation.send.max_window.val ∨ ack.val > c.incarnation.send.max.val) := by
      intro h; apply hbad
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      rcases h with h1 | h2
      · left; change ack.val < low.val; omega
      · right; exact h2
    have hin : ((ack < low) || (ack > c.incarnation.send.max)) = false := Bool.eq_false_iff.mpr hbad
    have hns : c.incarnation.state ≠ conn.State.SynReceived := by rw [hstate]; intro h; cases h
    obtain ⟨offered, hoff, hoff_val⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.incarnation.agreed.send_shift hsh
    obtain ⟨hnt_run, ht_run⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack sack_len
        ack low hack hlow hin hns
    by_cases ht : c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val
    · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
      obtain ⟨cm, -, -, -, hrun⟩ := ht_run ht offered pos hpos hoff
      set mw : U64 := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window with hmw
      have hmwv : mw.val = max c.incarnation.send.max_window.val offered.val :=
        TcpLayerTopCloseArriveAckOfSynSpec.max_if_val offered c.incarnation.send.max_window
      have hacc := accept_ack_tw_spec iR iM eR eM
        { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := offered, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack offered hstate hoff
      refine ⟨ack, hack, arrive.Step.Go, _, hrun.trans hacc, fun h => absurd h hgoodp,
        fun _ => ⟨rfl, if offered > mw then offered else mw, ?_, fun hn => absurd ht hn,
          fun _ => ⟨offered, pos, cm, hpos, hoff_val, rfl⟩⟩⟩
      by_cases hgt : offered > mw
      · simp only [hgt, ↓reduceIte]; have : mw.val < offered.val := hgt; omega
      · simp only [hgt, ↓reduceIte]; have : ¬ (mw.val < offered.val) := hgt; omega
    · have hacc := accept_ack_tw_spec iR iM eR eM c seg sack sack_len ack offered hstate hoff
      refine ⟨ack, hack, arrive.Step.Go, _, (hnt_run ht).trans hacc, fun h => absurd h hgoodp,
        fun _ => ⟨rfl, if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window, ?_,
          fun _ => rfl, fun h => absurd h ht⟩⟩
      by_cases hgt : offered > c.incarnation.send.max_window
      · simp only [hgt, ↓reduceIte]; have : c.incarnation.send.max_window.val < offered.val := hgt; omega
      · simp only [hgt, ↓reduceIte]; have : ¬ (c.incarnation.send.max_window.val < offered.val) := hgt; omega

private theorem arrive_open_general_ack_go_eval (c c2 c3 c4 c5 c6 : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (len wnd lifted_seq u : U64) (paws acc zwAllow : Bool)
    (hns : c.incarnation.state ≠ conn.State.SynReceived)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hmiss_bool : ((match c.incarnation.agreed.stamps with | .On => true | .Off => false) &&
        core.option.Option.is_none seg.stamps) = false)
    (hlen : arrive.segment_length seg = ok len)
    (hpaws_eq : arrive.Conn.paws_rejects iR iM eR eM c seg = ok paws)
    (hwnd : conn.Conn.receive_window iR iM eR eM c = ok wnd)
    (hacc_eq : arrive.acceptable c.incarnation.recv.next wnd seg.seq len = ok acc)
    (hlifted : seq.lift_seq c.incarnation.recv.next seg.seq = ok lifted_seq)
    (hzw_eq :
      (((decide (wnd = 0#u64) && decide (¬ ((seg.flags &&& arrive.SYN) != 0#u8) = true)) &&
        ((decide (lifted_seq = c.incarnation.recv.next) &&
          (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
         (decide (lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64) &&
          ((seg.flags &&& arrive.ACK) != 0#u8))))) = zwAllow)
    (hrej_f : (paws || ((!acc) && (!zwAllow))) = false)
    (hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hack_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (haa : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (arrive.Step.Go, c2))
    (hheard : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4_spec :
      if acc && (match c3.incarnation.agreed.stamps with | .On => true | .Off => false)
      then arrive.Conn.note_timestamp iR iM eR eM c3 seg = ok c4
      else c4 = c3)
    (hc5_spec :
      let es : conn.EcnState :=
        if (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
           ((seg.flags &&& arrive.CWR) != 0#u8)
        then { c4.incarnation.ecn with ece_owed := false } else c4.incarnation.ecn
      if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
        conn.Conn.refresh_cold_mask iR iM eR eM { c4 with incarnation.ecn := { es with ece_owed := true } } = ok c5
      else c5 = { c4 with incarnation.ecn := es })
    (htxt : arrive.Conn.arrive_text iR iM eR eM c5 seg bytes = ok c6)
    (hu : conn.Conn.unsent iR iM eR eM
      (if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
       then { c6 with incarnation.ack_owed := true } else c6) = ok u)
    (hu_gt0 :
      let c7 := if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
                then { c6 with incarnation.ack_owed := true } else c6
      decide (u > 0#u64) = decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))) :
    let c7 := if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
              then { c6 with incarnation.ack_owed := true } else c6
    let unsentPos : Bool :=
      decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))
    let shouldOwe : Bool :=
      c7.incarnation.ack_owed || unsentPos ||
      (match c7.incarnation.send.fin with | .None => false | _ => true) ||
      (match c7.incarnation.resend with | .No => false | _ => true) ||
      (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false) ||
      decide (c7.incarnation.send.next = c7.incarnation.send.iss)
    let cFinal := if (match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe
                  then { c7 with owes := true } else c7
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sack_len ce =
      ok (arrive.Reply.None, cFinal) := by
  intro c7 unsentPos shouldOwe cFinal
  have he_c : ({ c with incarnation.agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps } } : conn.Conn B E) = c := rfl
  have hnot_acc : decide (¬ acc = true) = (!acc) := by cases acc <;> rfl
  have hnot_zw : decide (¬ zwAllow = true) = (!zwAllow) := by cases zwAllow <;> rfl
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  unfold arrive.Conn.arrive_open_general_with
  rw [arrive_has_spec, bind_ok]
  simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  refine (congrArg (fun x => Std.bind x _)
    (show _ = ok (c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .On => true | .Off => false) from by
      cases c.incarnation.agreed.stamps <;> rfl)).trans ?_
  simp only [bind_ok, uncurry_apply_pair, hmiss_bool, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    hlen, he_c, hpaws_eq, hwnd, hacc_eq, hlifted, arrive_has_spec, lift, hzw_eq,
    hnot_acc, hnot_zw]
  rw [hrej_f]
  simp only [Bool.false_eq_true, ↓reduceIte, hsyn, hack_b, haa, bind_ok,
    uncurry_apply_pair, hheard]
  -- Step c3 -> c4
  refine (congrArg (fun x => Std.bind x _) (show _ = ok c4 from by
    have he3 : ({ c3 with incarnation.agreed := { c3.incarnation.agreed with stamps := c3.incarnation.agreed.stamps } } : conn.Conn B E) = c3 := rfl
    cases ha_b : acc <;> cases hs3 : c3.incarnation.agreed.stamps <;> (
      simp only [ha_b, hs3, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, bind_ok, uncurry_apply_pair] at hc4_spec ⊢
      try (rw [← hs3, he3])
      first | exact hc4_spec | rw [hc4_spec]))).trans ?_
  rw [bind_ok]
  -- Step c4 -> c5
  let es : conn.EcnState :=
    if (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
       ((seg.flags &&& arrive.CWR) != 0#u8)
    then { c4.incarnation.ecn with ece_owed := false } else c4.incarnation.ecn
  refine (congrArg (fun x => Std.bind x _)
    (show _ = ok (c4.incarnation.agreed.ecn, match c4.incarnation.agreed.ecn with | .On => true | .Off => false) from by
      cases c4.incarnation.agreed.ecn <;> rfl)).trans ?_
  simp only [bind_ok, uncurry_apply_pair, arrive_has_spec]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok es)).trans ?_
  · by_cases h : ((match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
        ((seg.flags &&& arrive.CWR) != 0#u8)) = true <;>
      simp only [es, h, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok]
  refine (congrArg (fun x => Std.bind x _)
    (?_ : _ = ok (match c4.incarnation.agreed.ecn with | .On => true | .Off => false))).trans ?_
  · cases c4.incarnation.agreed.ecn <;> rfl
  rw [bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok c5)).trans ?_
  · have he4 : ∀ ec, ({ c4 with incarnation.agreed := { c4.incarnation.agreed with ecn := c4.incarnation.agreed.ecn }, incarnation.ecn := ec } : conn.Conn B E) =
        { c4 with incarnation.ecn := ec } := fun _ => rfl
    by_cases hce_on : (ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false)) = true
    · simp only [hce_on, ↓reduceIte, he4] at hc5_spec ⊢; exact hc5_spec
    · simp only [hce_on, Bool.false_eq_true, ↓reduceIte, he4, es] at hc5_spec ⊢; rw [hc5_spec]
  rw [bind_ok, htxt, bind_ok]
  -- Step c6 -> c7
  refine (congrArg (fun x => Std.bind x _) (show _ = ok c7 from by
    cases ha_b : acc
    · simp only [ha_b, c7, Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
      refine (congrArg (fun x => Std.bind x _)
        (show _ = ok (c6.incarnation.state, match c6.incarnation.state with | .Closed => true | _ => false) from by
          cases c6.incarnation.state <;> rfl)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      have he6 : ({ c6 with incarnation.state := c6.incarnation.state, incarnation.ack_owed := c6.incarnation.ack_owed } : conn.Conn B E) = c6 := rfl
      have he6a : ({ c6 with incarnation.state := c6.incarnation.state, incarnation.ack_owed := true } : conn.Conn B E) =
          { c6 with incarnation.ack_owed := true } := rfl
      by_cases hcl6 : (match c6.incarnation.state with | .Closed => true | _ => false) = true
      · have hnot6 : (match c6.incarnation.state with | .Closed => false | _ => true) = false := by
          cases hc : c6.incarnation.state <;> simp [hc] at hcl6 ⊢
        simp only [hcl6, hnot6, Bool.false_eq_true, ↓reduceIte, bind_ok, he6]
      · have hnot6 : (match c6.incarnation.state with | .Closed => false | _ => true) = true := by
          cases hc : c6.incarnation.state <;> simp [hc] at hcl6 ⊢
        simp only [hcl6, hnot6, Bool.false_eq_true, ↓reduceIte, bind_ok, he6a]
    · simp [ha_b, c7])).trans ?_
  rw [bind_ok]
  -- Step c7 -> cFinal
  refine (congrArg (fun x => Std.bind x _)
    (show _ = ok (c7.incarnation.state, match c7.incarnation.state with | .Closed => true | _ => false) from by
      cases c7.incarnation.state <;> rfl)).trans ?_
  simp only [bind_ok, uncurry_apply_pair]
  have he7 : ({ c7 with incarnation.state := c7.incarnation.state } : conn.Conn B E) = c7 := rfl
  by_cases hcl : (match c7.incarnation.state with | .Closed => true | _ => false) = true
  · have hnotcl : (match c7.incarnation.state with | .Closed => false | _ => true) = false := by
      cases hc : c7.incarnation.state <;> simp [hc] at hcl ⊢
    simp only [hcl, hnotcl, cFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte, he7]
  · have hnotcl : (match c7.incarnation.state with | .Closed => false | _ => true) = true := by
      cases hc : c7.incarnation.state <;> simp [hc] at hcl ⊢
    simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun x => Std.bind x _) (hu : _ = ok u)).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (c7.incarnation.send.fin, match c7.incarnation.send.fin with | .None => true | _ => false))).trans ?_
    · cases c7.incarnation.send.fin <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (c7.incarnation.resend, match c7.incarnation.resend with | .No => true | _ => false))).trans ?_
    · cases c7.incarnation.resend <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (c7.incarnation.keep_alive_owed, match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false))).trans ?_
    · cases c7.incarnation.keep_alive_owed <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    have hcond_eq :
        (((((c7.incarnation.ack_owed || decide (u > 0#u64)) ||
          decide (¬ (match c7.incarnation.send.fin with | .None => true | _ => false) = true)) ||
          decide (¬ (match c7.incarnation.resend with | .No => true | _ => false) = true)) ||
          (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false)) ||
          decide (c7.incarnation.send.next = c7.incarnation.send.iss)) = shouldOwe := by
      dsimp only [shouldOwe, unsentPos]
      rw [hu_gt0]
      have hf_b : decide (¬ (match c7.incarnation.send.fin with | .None => true | _ => false) = true) =
          (match c7.incarnation.send.fin with | .None => false | _ => true) := by cases c7.incarnation.send.fin <;> rfl
      have hr_b : decide (¬ (match c7.incarnation.resend with | .No => true | _ => false) = true) =
          (match c7.incarnation.resend with | .No => false | _ => true) := by cases c7.incarnation.resend <;> rfl
      rw [hf_b, hr_b]
    have he7b :
        ({ c7 with
           incarnation.state := c7.incarnation.state, owes := true, incarnation.resend := c7.incarnation.resend,
           incarnation.keep_alive_owed := c7.incarnation.keep_alive_owed, incarnation.send := { c7.incarnation.send with fin := c7.incarnation.send.fin } } : conn.Conn B E) =
        { c7 with owes := true } := rfl
    have he7c :
        ({ c7 with
           incarnation.state := c7.incarnation.state, incarnation.resend := c7.incarnation.resend,
           incarnation.keep_alive_owed := c7.incarnation.keep_alive_owed, incarnation.send := { c7.incarnation.send with fin := c7.incarnation.send.fin } } : conn.Conn B E) =
        c7 := rfl
    simp only [cFinal, hnotcl, Bool.true_and, hcond_eq, he7b, he7c]
    by_cases hso : shouldOwe = true <;> simp only [hso, Bool.false_eq_true, ↓reduceIte]

private theorem arrive_open_general_no_ack_eval (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (len wnd lifted_seq : U64) (paws acc zwAllow : Bool)
    (hns : c.incarnation.state ≠ conn.State.SynReceived)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hmiss_bool : ((match c.incarnation.agreed.stamps with | .On => true | .Off => false) &&
        core.option.Option.is_none seg.stamps) = false)
    (hlen : arrive.segment_length seg = ok len)
    (hpaws_eq : arrive.Conn.paws_rejects iR iM eR eM c seg = ok paws)
    (hwnd : conn.Conn.receive_window iR iM eR eM c = ok wnd)
    (hacc_eq : arrive.acceptable c.incarnation.recv.next wnd seg.seq len = ok acc)
    (hlifted : seq.lift_seq c.incarnation.recv.next seg.seq = ok lifted_seq)
    (hzw_eq :
      (((decide (wnd = 0#u64) && decide (¬ ((seg.flags &&& arrive.SYN) != 0#u8) = true)) &&
        ((decide (lifted_seq = c.incarnation.recv.next) &&
          (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
         (decide (lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64) &&
          ((seg.flags &&& arrive.ACK) != 0#u8))))) = zwAllow)
    (hrej_f : (paws || ((!acc) && (!zwAllow))) = false)
    (hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sack_len ce =
      ok (arrive.Reply.None, c) := by
  have he_c : ({ c with incarnation.agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps } } : conn.Conn B E) = c := rfl
  have hnot_acc : decide (¬ acc = true) = (!acc) := by cases acc <;> rfl
  have hnot_zw : decide (¬ zwAllow = true) = (!zwAllow) := by cases zwAllow <;> rfl
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  unfold arrive.Conn.arrive_open_general_with
  rw [arrive_has_spec, bind_ok]
  simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  refine (congrArg (fun x => Std.bind x _)
    (show _ = ok (c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .On => true | .Off => false) from by
      cases c.incarnation.agreed.stamps <;> rfl)).trans ?_
  simp only [bind_ok, uncurry_apply_pair, hmiss_bool, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    hlen, he_c, hpaws_eq, hwnd, hacc_eq, hlifted, arrive_has_spec, lift, hzw_eq,
    hnot_acc, hnot_zw]
  rw [hrej_f]
  simp only [Bool.false_eq_true, ↓reduceIte, hsyn, hack, bind_ok, uncurry_apply_pair]

/-- Clearing an ECN echo obligation preserves the cold mask's over-approximation. -/
theorem cold_mask_clear_ece {c : conn.Conn B E} (sound : ColdMaskSound c) :
    ColdMaskSound { c with incarnation.ecn := { c.incarnation.ecn with ece_owed := false } } := by
  constructor
  · intro cold
    apply sound.1
    cases old : c.incarnation.ecn.ece_owed <;>
      simp_all only [coldTx, old, Bool.or_false, Bool.or_true, Bool.true_or]
  · exact sound.2

/-- Master branch-by-branch spec for 2H `arrive.Conn.arrive_open_general_with`
on ANY non-`SynReceived` row (`state ≠ SynReceived`), handling RST, missing
TSopt, PAWS/unacceptable (with `zw_allow`), SYN challenge ACK, non-ACK, and delegating the ACK-present path cleanly to `arrive_ack_with` and
`arrive_text`. -/
theorem arrive_open_general_with_sync_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (bytes : Slice U8) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : U8) (ce : Bool)
    (hns : c.incarnation.state ≠ conn.State.SynReceived)
    (hB : 4294967296 ≤ c.incarnation.recv.next.val) (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (htext : seg.text.val ≤ 65535)
    (hack_total :
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      ¬ (c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps.isNone = true) →
      ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ∃ step c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2) ∧
        step ≠ arrive.Step.Reset (arrive.Reply.Reset seg.ack) ∧
        (∀ r, step ≠ arrive.Step.Reset r) ∧
        (step = arrive.Step.Go →
          c2.incarnation.recv.next.val < seq.LIMIT.val ∧
          ∀ c5 : conn.Conn B E,
            c5.incarnation.state = c2.incarnation.state → c5.incarnation.recv = c2.incarnation.recv → c5.incarnation.send = c2.incarnation.send →
            c5.incarnation.agreed = c2.incarnation.agreed → c5.now = c2.now → c5.incarnation.idle = c2.incarnation.idle →
            c5.recv_buffer = c2.recv_buffer → c5.early = c2.early →
            (ColdMaskSound c2 → ColdMaskSound c5) →
            ∃ c6, arrive.Conn.arrive_text iR iM eR eM c5 seg bytes = ok c6)) :
    let lenNat : Nat := seg.text.val +
      (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
      (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
    let paws : Bool :=
      if ((seg.flags &&& arrive.RST) != 0#u8) then false
      else match c.incarnation.agreed.stamps, seg.stamps with
        | .On, some (v, _) =>
          TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
          decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
        | _, _ => false
    let acc : Bool := TcpLayerAcceptable.layerOk c.incarnation.recv.next.val (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
      seg.seq.val lenNat
    ∃ lifted_seq : U64, seq.lift_seq c.incarnation.recv.next seg.seq = ok lifted_seq ∧
      let zwAllow : Bool :=
        decide (c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0) &&
        (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
        ((decide (lifted_seq.val = c.incarnation.recv.next.val) &&
          (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
         (decide (lifted_seq.val = c.incarnation.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))
      ∃ c', arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sack_len ce =
          ok (arrive.Reply.None, c') ∧
        -- Branch 1: RST
        (((seg.flags &&& arrive.RST) != 0#u8) = true →
          arrive.Conn.arrive_reset iR iM eR eM c seg.seq = ok c') ∧
        -- Branch 2: non-RST, missing TSopt when stamps On
        (((seg.flags &&& arrive.RST) != 0#u8) = false →
          c.incarnation.agreed.stamps = conn.Stamps.On → seg.stamps = none → c' = c) ∧
        -- Branch 3: non-RST, not missing TSopt, PAWS or (!acc && !zwAllow)
        (((seg.flags &&& arrive.RST) != 0#u8) = false →
          ¬ (c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps = none) →
          (paws = true ∨ (acc = false ∧ zwAllow = false)) →
          (paws = true → c' = { c with owes := true, incarnation.ack_owed := true }) ∧
          (paws = false →
            arrive.Conn.time_wait_again iR iM eR eM { c with owes := true, incarnation.ack_owed := true }
              seg.flags seg.seq seg.text = ok c')) ∧
        -- Branch 4: non-RST, not missing TSopt, !paws, (acc || zwAllow)
        (((seg.flags &&& arrive.RST) != 0#u8) = false →
          ¬ (c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps = none) →
          paws = false → (acc = true ∨ zwAllow = true) →
          -- 4a: SYN
          (((seg.flags &&& arrive.SYN) != 0#u8) = true →
            arrive.Conn.arrive_open_syn iR iM eR eM c seg = ok c') ∧
          -- 4b: non-SYN, no ACK
          (((seg.flags &&& arrive.SYN) != 0#u8) = false →
            ((seg.flags &&& arrive.ACK) != 0#u8) = false →
            c' = c) ∧
          -- 4c: non-SYN, ACK
          (((seg.flags &&& arrive.SYN) != 0#u8) = false →
            ((seg.flags &&& arrive.ACK) != 0#u8) = true →
            ∃ step c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2) ∧
              ((step = arrive.Step.Drop ∧
                c' = { c2 with owes := if c2.incarnation.ack_owed then true else c2.owes }) ∨
               (step = arrive.Step.Go ∧
                ∃ c3 c4 c5 c6,
                  alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
                  (if acc && (match c3.incarnation.agreed.stamps with | .On => true | .Off => false)
                   then arrive.Conn.note_timestamp iR iM eR eM c3 seg = ok c4
                   else c4 = c3) ∧
                  (let es := if (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
                                ((seg.flags &&& arrive.CWR) != 0#u8)
                             then { c4.incarnation.ecn with ece_owed := false } else c4.incarnation.ecn
                   if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
                     ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
                       (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                       ColdMaskSound c5 ∧
                       (cm5.val &&& conn.COLD_LIMITED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)
                   else c5 = { c4 with incarnation.ecn := es }) ∧
                  arrive.Conn.arrive_text iR iM eR eM c5 seg bytes = ok c6 ∧
                  c5.incarnation.state = c2.incarnation.state ∧ c5.incarnation.recv = c2.incarnation.recv ∧ c5.incarnation.send = c2.incarnation.send ∧
                  c5.incarnation.agreed = c2.incarnation.agreed ∧ c5.incarnation.timers.persist = c2.incarnation.timers.persist ∧
                  c'.incarnation.send = c6.incarnation.send ∧ c'.incarnation.timers.persist = c6.incarnation.timers.persist ∧
                  let c7 := if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
                            then { c6 with incarnation.ack_owed := true } else c6
                  let unsentPos : Bool :=
                    decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))
                  let shouldOwe : Bool :=
                    c7.incarnation.ack_owed || unsentPos ||
                    (match c7.incarnation.send.fin with | .None => false | _ => true) ||
                    (match c7.incarnation.resend with | .No => false | _ => true) ||
                    (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false) ||
                    decide (c7.incarnation.send.next = c7.incarnation.send.iss)
                  c' = if (match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe
                       then { c7 with owes := true } else c7)))) := by
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨lifted_seq, hlifted, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
  refine ⟨lifted_seq, hlifted, ?_⟩
  by_cases hrst_b : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · obtain ⟨_, _, c', har, _, _, _⟩ := arrive_reset_sync_spec iR iM eR eM c seg.seq hns hrx_lim hW
    refine ⟨c', ?_, (fun _ => har),
      (fun h => absurd (hrst_b.symm.trans h) (by decide)),
      (fun h => absurd (hrst_b.symm.trans h) (by decide)),
      (fun h => absurd (hrst_b.symm.trans h) (by decide))⟩
    unfold arrive.Conn.arrive_open_general_with
    rw [arrive_has_spec, bind_ok]
    simp only [hrst_b, ↓reduceIte, har, bind_ok]
  · have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := Bool.eq_false_iff.mpr hrst_b
    have hst_eta : ∀ st : conn.Stamps, c.incarnation.agreed.stamps = st →
        ({ c with incarnation.agreed := { c.incarnation.agreed with stamps := st } } : conn.Conn B E) = c := fun st h => by
      rw [← h]
    by_cases hmiss : c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps = none
    · refine ⟨c, ?_, (fun h => absurd (hrst.symm.trans h) (by decide)),
        (fun _ _ _ => rfl),
        (fun _ h => absurd hmiss h),
        (fun _ h => absurd hmiss h)⟩
      unfold arrive.Conn.arrive_open_general_with
      rw [arrive_has_spec, bind_ok]
      have hnone : core.option.Option.is_none (none : Option (U32 × U32)) = true := rfl
      simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte, hmiss.1, hmiss.2, uncurry_apply_pair,
        hnone, Bool.and_self]
      rw [hst_eta _ hmiss.1]
    · have hno_miss_isNone : ¬ (c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps.isNone = true) := by
        rintro ⟨h1, h2⟩; exact hmiss ⟨h1, Option.isNone_iff_eq_none.mp h2⟩
      have hmiss_bool : ((match c.incarnation.agreed.stamps with | .On => true | .Off => false) &&
          core.option.Option.is_none seg.stamps) = false := by
        cases hst : c.incarnation.agreed.stamps <;> cases hss : seg.stamps
        · rfl
        · rfl
        · exact absurd ⟨hst, hss⟩ hmiss
        · rfl
      obtain ⟨len, hlen, hlenv⟩ := segment_length_spec_sync seg htext
      have hlen_le : len.val ≤ 65537 := by
        rw [hlenv]
        have h1 : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
        have h2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
        omega
      obtain ⟨wnd, hwnd, hwndv⟩ : ∃ wnd : U64, conn.Conn.receive_window iR iM eR eM c = ok wnd ∧
          wnd.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
        unfold conn.Conn.receive_window; exact seq_sub0_spec c.incarnation.recv.edge c.incarnation.recv.next
      set lenNat : Nat := seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
      set paws : Bool :=
        if ((seg.flags &&& arrive.RST) != 0#u8) then false
        else match c.incarnation.agreed.stamps, seg.stamps with
          | .On, some (v, _) =>
            TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
            decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
          | _, _ => false
      set acc : Bool := TcpLayerAcceptable.layerOk c.incarnation.recv.next.val (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
        seg.seq.val lenNat
      have hpaws_eq : arrive.Conn.paws_rejects iR iM eR eM c seg = ok paws :=
        paws_rejects_spec iR iM eR eM c seg
      have hacc_eq : arrive.acceptable c.incarnation.recv.next wnd seg.seq len = ok acc := by
        obtain ⟨b, hb, hbv⟩ := ok_of_spec
          (TcpLayerAcceptable.acceptable_spec c.incarnation.recv.next wnd seg.seq len
            (by omega) (by omega) (by omega) (by omega))
        rw [hb, hbv, hwndv, hlenv]
      have hsat_next : (core.num.U64.saturating_add c.incarnation.recv.next 1#u64).val = c.incarnation.recv.next.val + 1 := by
        change (min (UScalar.max UScalarTy.U64) (c.incarnation.recv.next.val + (1#u64).val)) %
          2 ^ UScalarTy.U64.numBits = c.incarnation.recv.next.val + 1
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          rw [UScalar.max_def]; simp [UScalarTy.numBits]
        have hpow : (2 ^ UScalarTy.U64.numBits : Nat) = 18446744073709551616 := by
          simp [UScalarTy.numBits]
        have h1 : (1#u64).val = 1 := rfl
        rw [hmax, hpow, h1]
        omega
      set zwAllow : Bool :=
        decide (c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0) &&
        (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
        ((decide (lifted_seq.val = c.incarnation.recv.next.val) &&
          (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
         (decide (lifted_seq.val = c.incarnation.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))
      have hzw_eq :
          (((decide (wnd = 0#u64) && decide (¬ ((seg.flags &&& arrive.SYN) != 0#u8) = true)) &&
            ((decide (lifted_seq = c.incarnation.recv.next) &&
              (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
             (decide (lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64) &&
              ((seg.flags &&& arrive.ACK) != 0#u8))))) = zwAllow := by
        have hw0 : decide (wnd = 0#u64) = decide (c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0) := by
          by_cases h : wnd = 0#u64
          · subst h; simp [hwndv.symm]
          · have hne : wnd.val ≠ 0 := fun hv => h (UScalar.eq_of_val_eq hv)
            simp [h, show c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≠ 0 by omega]
        have hl0 : decide (lifted_seq = c.incarnation.recv.next) = decide (lifted_seq.val = c.incarnation.recv.next.val) := by
          by_cases h : lifted_seq = c.incarnation.recv.next
          · subst h; simp
          · have hne : lifted_seq.val ≠ c.incarnation.recv.next.val := fun hv => h (UScalar.eq_of_val_eq hv)
            simp [h, hne]
        have hl1 : decide (lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64) =
            decide (lifted_seq.val = c.incarnation.recv.next.val + 1) := by
          by_cases h : lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64
          · rw [h, hsat_next]; simp
          · have hne : lifted_seq.val ≠ c.incarnation.recv.next.val + 1 := fun hv =>
              h (UScalar.eq_of_val_eq (by rw [hsat_next]; exact hv))
            simp [h, hne]
        have hsyn_neg : decide (¬ ((seg.flags &&& arrive.SYN) != 0#u8) = true) =
            (!((seg.flags &&& arrive.SYN) != 0#u8)) := by
          cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> rfl
        dsimp only [zwAllow]
        rw [hw0, hsyn_neg, hl0, hl1]
      have hnot_acc : decide (¬ acc = true) = (!acc) := by cases acc <;> rfl
      have hnot_zw : decide (¬ zwAllow = true) = (!zwAllow) := by cases zwAllow <;> rfl
      have hco :
          ({ c with
            owes := true,
            incarnation.ack_owed := true,
            incarnation.agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps } } : conn.Conn B E) =
          { c with owes := true, incarnation.ack_owed := true } := rfl
      by_cases hrej : paws = true ∨ (acc = false ∧ zwAllow = false)
      · have hrej_b : (paws || ((!acc) && (!zwAllow))) = true := by
          rcases hrej with h | ⟨h1, h2⟩
          · simp [h]
          · simp [h1, h2]
        cases hp : paws
        · obtain ⟨c', htw, _⟩ := time_wait_again_spec iR iM eR eM
            { c with owes := true, incarnation.ack_owed := true } seg.flags seg.seq seg.text hrx_lim htext
          refine ⟨c', ?_, (fun h => absurd (hrst.symm.trans h) (by decide)),
            (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
            (fun _ _ _ => ⟨(fun h => by cases h), fun _ => htw⟩),
            (fun _ _ _ hor => False.elim (by
              rcases hrej with h | ⟨h1, h2⟩
              · rw [hp] at h; cases h
              · rcases hor with h | h <;> simp_all))⟩
          unfold arrive.Conn.arrive_open_general_with
          rw [arrive_has_spec, bind_ok]
          simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          cases hst : c.incarnation.agreed.stamps <;> (
            have hmb := hmiss_bool; rw [hst] at hmb
            have he := hst_eta _ hst
            simp only [bind_ok, uncurry_apply_pair, hmb, Bool.false_eq_true, ↓reduceIte,
              hlen, he, hpaws_eq, hwnd, hacc_eq, hlifted, arrive_has_spec, lift, hzw_eq,
              hnot_acc, hnot_zw]
            rw [hrej_b]
            simp only [↓reduceIte, hp, Bool.false_eq_true]
            rw [← hst, hco]
            simp only [TcpLayerArrive.crossing_arrived_inactive iR iM eR eM
              { c with owes := true, incarnation.ack_owed := true } seg (Or.inl hns), ite_self, bind_ok, htw])
        · refine ⟨{ c with owes := true, incarnation.ack_owed := true }, ?_,
            (fun h => absurd (hrst.symm.trans h) (by decide)),
            (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
            (fun _ _ _ => ⟨fun _ => rfl, (fun h => by cases h)⟩),
            (fun _ _ hpf _ => by cases hpf)⟩
          unfold arrive.Conn.arrive_open_general_with
          rw [arrive_has_spec, bind_ok]
          simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          cases hst : c.incarnation.agreed.stamps <;> (
            have hmb := hmiss_bool; rw [hst] at hmb
            have he := hst_eta _ hst
            simp only [bind_ok, uncurry_apply_pair, hmb, Bool.false_eq_true, ↓reduceIte,
              hlen, he, hpaws_eq, hwnd, hacc_eq, hlifted, arrive_has_spec, lift, hzw_eq,
              hnot_acc, hnot_zw]
            rw [hrej_b]
            simp only [↓reduceIte, hp]
            rw [← hst, hco])
      · have hpf : paws = false := by
          cases hp : paws
          · rfl
          · exact False.elim (hrej (Or.inl hp))
        have hor : acc = true ∨ zwAllow = true := by
          cases ha : acc <;> cases hz : zwAllow
          · exact False.elim (hrej (Or.inr ⟨ha, hz⟩))
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
        have hrej_f : (paws || ((!acc) && (!zwAllow))) = false := by
          rcases hor with h | h <;> simp [hpf, h]
        by_cases hsyn_b : ((seg.flags &&& arrive.SYN) != 0#u8) = true
        · obtain ⟨c', hsyn_ok, _⟩ := arrive_open_syn_sync_spec iR iM eR eM c seg hns hrx_lim
          refine ⟨c', ?_, (fun h => absurd (hrst.symm.trans h) (by decide)),
            (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
            (fun _ _ h => absurd h hrej),
            (fun _ _ _ _ => ⟨fun _ => hsyn_ok,
              fun h => absurd (hsyn_b.symm.trans h) (by decide),
              fun h => absurd (hsyn_b.symm.trans h) (by decide)⟩)⟩
          unfold arrive.Conn.arrive_open_general_with
          rw [arrive_has_spec, bind_ok]
          simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          cases hst : c.incarnation.agreed.stamps <;> (
            have hmb := hmiss_bool; rw [hst] at hmb
            have he := hst_eta _ hst
            simp only [bind_ok, uncurry_apply_pair, hmb, Bool.false_eq_true, ↓reduceIte,
              hlen, he, hpaws_eq, hwnd, hacc_eq, hlifted, arrive_has_spec, lift, hzw_eq,
              hnot_acc, hnot_zw]
            rw [hrej_f]
            simp only [Bool.false_eq_true, ↓reduceIte, hsyn_b, hsyn_ok, bind_ok, uncurry_apply_pair])
        · have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false := Bool.eq_false_iff.mpr hsyn_b
          by_cases hack_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true
          · obtain ⟨step, c2, haa, _, hno_rst, hgo⟩ :=
              hack_total hrst hno_miss_isNone hsyn hack_b
            cases step with
            | Reset r => exact absurd rfl (hno_rst r)
            | Drop =>
              set b7 := if c2.incarnation.ack_owed then true else c2.owes
              have hb7 : (if c2.incarnation.ack_owed then ok true else ok c2.owes) = ok b7 := by
                dsimp only [b7]; split <;> rfl
              refine ⟨{ c2 with owes := b7 }, ?_,
                (fun h => absurd (hrst.symm.trans h) (by decide)),
                (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
                (fun _ _ h => absurd h hrej),
                (fun _ _ _ _ => ⟨fun h => absurd (hsyn.symm.trans h) (by decide),
                  fun _ h => absurd (hack_b.symm.trans h) (by decide),
                  fun _ _ => ⟨.Drop, c2, haa, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩
              unfold arrive.Conn.arrive_open_general_with
              rw [arrive_has_spec, bind_ok]
              simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
              cases hst : c.incarnation.agreed.stamps <;> (
                have hmb := hmiss_bool; rw [hst] at hmb
                have he := hst_eta _ hst
                simp only [bind_ok, uncurry_apply_pair, hmb, Bool.false_eq_true, ↓reduceIte,
                  hlen, he, hpaws_eq, hwnd, hacc_eq, hlifted, arrive_has_spec, lift, hzw_eq,
                  hnot_acc, hnot_zw]
                rw [hrej_f]
                simp only [Bool.false_eq_true, ↓reduceIte, hsyn, hack_b, haa, bind_ok,
                  uncurry_apply_pair, hb7])
            | Go =>
              obtain ⟨hc2_lim, htxt_total⟩ := hgo rfl
              obtain ⟨c3, hheard, hheard_off, hheard_on⟩ := heard_spec iR iM eR eM c2 c2.now
              have hc3_pres : c3.incarnation.state = c2.incarnation.state ∧ c3.incarnation.recv = c2.incarnation.recv ∧ c3.incarnation.send = c2.incarnation.send ∧
                  c3.incarnation.agreed = c2.incarnation.agreed ∧ c3.now = c2.now ∧ c3.incarnation.idle = c2.incarnation.idle ∧
                  c3.incarnation.timers.persist = c2.incarnation.timers.persist ∧
                  (ColdMaskSound c2 → ColdMaskSound c3) := by
                cases hi : c2.incarnation.idle
                · rw [hheard_off hi]; exact ⟨rfl, rfl, rfl, rfl, rfl, hi, rfl, id⟩
                · obtain ⟨tm, hc3, _, _, _, timer, _, _⟩ := hheard_on hi
                  rw [hc3]; exact ⟨rfl, rfl, rfl, rfl, rfl, hi, timer, id⟩
              have hc4_ex : ∃ c4,
                  (if acc && (match c3.incarnation.agreed.stamps with | .On => true | .Off => false)
                   then arrive.Conn.note_timestamp iR iM eR eM c3 seg = ok c4
                   else c4 = c3) ∧
                  c4.incarnation.state = c2.incarnation.state ∧ c4.incarnation.recv = c2.incarnation.recv ∧ c4.incarnation.send = c2.incarnation.send ∧
                  c4.incarnation.agreed = c2.incarnation.agreed ∧ c4.now = c2.now ∧ c4.incarnation.idle = c2.incarnation.idle ∧
                  c4.incarnation.timers.persist = c2.incarnation.timers.persist ∧
                  (ColdMaskSound c2 → ColdMaskSound c4) := by
                by_cases hcond : (acc && (match c3.incarnation.agreed.stamps with | .On => true | .Off => false)) = true
                · obtain ⟨c4, hnt, hnt_spec⟩ := note_timestamp_spec iR iM eR eM c3 seg
                    (by rw [hc3_pres.2.1]; exact hc2_lim)
                  have h4p : c4.incarnation.state = c3.incarnation.state ∧ c4.incarnation.recv = c3.incarnation.recv ∧ c4.incarnation.send = c3.incarnation.send ∧
                      c4.incarnation.agreed = c3.incarnation.agreed ∧ c4.now = c3.now ∧ c4.incarnation.idle = c3.incarnation.idle ∧
                      c4.incarnation.timers.persist = c3.incarnation.timers.persist ∧
                      (ColdMaskSound c3 → ColdMaskSound c4) := by
                    cases hss : seg.stamps with
                    | none => rw [hss] at hnt_spec; rw [hnt_spec]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
                    | some p =>
                      rcases p with ⟨v, e⟩; rw [hss] at hnt_spec
                      obtain ⟨pos, _, hc4⟩ := hnt_spec; rw [hc4]
                      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
                  refine ⟨c4, by simp only [hcond, ↓reduceIte]; exact hnt,
                    h4p.1.trans hc3_pres.1, h4p.2.1.trans hc3_pres.2.1,
                    h4p.2.2.1.trans hc3_pres.2.2.1, h4p.2.2.2.1.trans hc3_pres.2.2.2.1,
                    h4p.2.2.2.2.1.trans hc3_pres.2.2.2.2.1, h4p.2.2.2.2.2.1.trans hc3_pres.2.2.2.2.2.1,
                    h4p.2.2.2.2.2.2.1.trans hc3_pres.2.2.2.2.2.2.1,
                    h4p.2.2.2.2.2.2.2 ∘ hc3_pres.2.2.2.2.2.2.2⟩
                · exact ⟨c3, by simp [hcond], hc3_pres⟩
              obtain ⟨c4, hc4_spec, h4s, h4r, h4sd, h4a, h4n, h4i, h4p, h4cold⟩ := hc4_ex
              let es : conn.EcnState :=
                if (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
                   ((seg.flags &&& arrive.CWR) != 0#u8)
                then { c4.incarnation.ecn with ece_owed := false } else c4.incarnation.ecn
              have hc5_ex : ∃ c5,
                  (if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
                    conn.Conn.refresh_cold_mask iR iM eR eM
                      { c4 with incarnation.ecn := { es with ece_owed := true } } = ok c5 ∧
                    ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
                      (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                      ColdMaskSound c5 ∧
                      (cm5.val &&& conn.COLD_LIMITED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)
                   else c5 = { c4 with incarnation.ecn := es }) ∧
                  c5.incarnation.state = c2.incarnation.state ∧ c5.incarnation.recv = c2.incarnation.recv ∧ c5.incarnation.send = c2.incarnation.send ∧
                  c5.incarnation.agreed = c2.incarnation.agreed ∧ c5.now = c2.now ∧ c5.incarnation.idle = c2.incarnation.idle ∧
                  c5.incarnation.timers.persist = c2.incarnation.timers.persist ∧
                  (ColdMaskSound c2 → ColdMaskSound c5) := by
                by_cases hce_on : (ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false)) = true
                · obtain ⟨cm5, hcm5, hdef5, hsound5⟩ :=
                    refresh_cold_mask_spec iR iM eR eM { c4 with incarnation.ecn := { es with ece_owed := true } }
                  have hlim5 := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of iR iM eR eM
                    { c4 with incarnation.ecn := { es with ece_owed := true } } cm5 hcm5
                  refine ⟨{ c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } },
                    by simp only [hce_on, ↓reduceIte]; exact ⟨hcm5, cm5, rfl, hdef5, hsound5, hlim5⟩,
                    h4s, h4r, h4sd, h4a, h4n, h4i, h4p, fun _ => hsound5⟩
                · refine ⟨{ c4 with incarnation.ecn := es }, by simp [hce_on],
                    h4s, h4r, h4sd, h4a, h4n, h4i, h4p, ?_⟩
                  intro sound
                  dsimp only [es]
                  by_cases clear : ((match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
                      ((seg.flags &&& arrive.CWR) != 0#u8)) = true
                  · rw [ite_eq_left clear]
                    exact cold_mask_clear_ece (h4cold sound)
                  · rw [ite_eq_right clear]
                    exact h4cold sound
              obtain ⟨c5, hc5_spec, h5s, h5r, h5sd, h5a, h5n, h5i, h5p, h5cold⟩ := hc5_ex
              obtain ⟨_, _, _, _, c3Buffer, c3Early⟩ :=
                TcpLayerArrive.heard_frame iR iM eR eM c2 c3 c2.now hheard
              have c4Storage : c4.recv_buffer = c3.recv_buffer ∧ c4.early = c3.early := by
                by_cases notes : (acc && (match c3.incarnation.agreed.stamps with
                    | .On => true | .Off => false)) = true
                · rw [ite_eq_left notes] at hc4_spec
                  obtain ⟨_, _, _, _, _, _, _, _, hb, he⟩ :=
                    TcpLayerArrive.note_timestamp_full_frame iR iM eR eM c3 c4 seg hc4_spec
                  exact ⟨hb, he⟩
                · rw [ite_eq_right notes] at hc4_spec
                  rw [hc4_spec]; exact ⟨rfl, rfl⟩
              have c5Storage : c5.recv_buffer = c4.recv_buffer ∧ c5.early = c4.early := by
                by_cases marks : (ce && acc && (match c4.incarnation.agreed.ecn with
                    | .On => true | .Off => false)) = true
                · rw [ite_eq_left marks] at hc5_spec
                  obtain ⟨_, _, row, _, _⟩ := hc5_spec
                  rw [row]; exact ⟨rfl, rfl⟩
                · rw [ite_eq_right marks] at hc5_spec
                  rw [hc5_spec]; exact ⟨rfl, rfl⟩
              obtain ⟨c6, htxt⟩ := htxt_total c5 h5s h5r h5sd h5a h5n h5i
                (c5Storage.1.trans (c4Storage.1.trans c3Buffer))
                (c5Storage.2.trans (c4Storage.2.trans c3Early)) h5cold
              let c7 : conn.Conn B E :=
                if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
                then { c6 with incarnation.ack_owed := true } else c6
              let unsentPos : Bool :=
                decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))
              let shouldOwe : Bool :=
                c7.incarnation.ack_owed || unsentPos ||
                (match c7.incarnation.send.fin with | .None => false | _ => true) ||
                (match c7.incarnation.resend with | .No => false | _ => true) ||
                (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false) ||
                decide (c7.incarnation.send.next = c7.incarnation.send.iss)
              let cFinal : conn.Conn B E :=
                if (match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe
                then { c7 with owes := true } else c7
              have hc7 : c7.incarnation.send = c6.incarnation.send ∧ c7.incarnation.timers.persist = c6.incarnation.timers.persist := by
                by_cases amend : (!acc &&
                    (match c6.incarnation.state with | .Closed => false | _ => true)) = true
                · dsimp only [c7]; rw [ite_eq_left amend]; exact ⟨rfl, rfl⟩
                · dsimp only [c7]; rw [ite_eq_right amend]; exact ⟨rfl, rfl⟩
              have hf : cFinal.send = c6.incarnation.send ∧ cFinal.timers.persist = c6.incarnation.timers.persist := by
                by_cases owes : ((match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe) = true
                · dsimp only [cFinal]; rw [ite_eq_left owes]; exact hc7
                · dsimp only [cFinal]; rw [ite_eq_right owes]; exact hc7
              have hc5_prop :
                  (if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
                    ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
                      (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                      ColdMaskSound c5 ∧
                      (cm5.val &&& conn.COLD_LIMITED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)
                   else c5 = { c4 with incarnation.ecn := es }) := by
                by_cases h : (ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false)) = true
                · simp only [h, ↓reduceIte] at hc5_spec ⊢; exact hc5_spec.2
                · simp only [h, ↓reduceIte] at hc5_spec ⊢; exact hc5_spec
              refine ⟨cFinal, ?_,
                (fun h => absurd (hrst.symm.trans h) (by decide)),
                (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
                (fun _ _ h => absurd h hrej),
                (fun _ _ _ _ => ⟨fun h => absurd (hsyn.symm.trans h) (by decide),
                  fun _ h => absurd (hack_b.symm.trans h) (by decide),
                  fun _ _ => ⟨.Go, c2, haa, Or.inr ⟨rfl, c3, c4, c5, c6, hheard, hc4_spec, hc5_prop,
                    htxt, h5s, h5r, h5sd, h5a, h5p, hf.1, hf.2, rfl⟩⟩⟩)⟩
              obtain ⟨u, hu, huv⟩ := conn_unsent_spec iR iM eR eM c7
              have hu_gt0 : decide (u > 0#u64) = unsentPos := by
                dsimp only [unsentPos]
                by_cases h : u > 0#u64
                · have hv : 0 < u.val := h
                  simp [h, show 0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val) by omega]
                · have hv : ¬ (0 < u.val) := h
                  simp [h, show ¬ (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val)) by omega]
              have hc5_exec :
                  if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
                    conn.Conn.refresh_cold_mask iR iM eR eM { c4 with incarnation.ecn := { es with ece_owed := true } } = ok c5
                  else c5 = { c4 with incarnation.ecn := es } := by
                by_cases h : (ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false)) = true
                · simp only [h, ↓reduceIte] at hc5_spec ⊢; exact hc5_spec.1
                · simp only [h, ↓reduceIte] at hc5_spec ⊢; exact hc5_spec
              exact arrive_open_general_ack_go_eval iR iM eR eM c c2 c3 c4 c5 c6 seg
                bytes sack sack_len ce len wnd lifted_seq u paws acc zwAllow hns hrst
                hmiss_bool hlen hpaws_eq hwnd hacc_eq hlifted hzw_eq hrej_f hsyn
                hack_b haa hheard hc4_spec hc5_exec htxt hu hu_gt0
          · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := Bool.eq_false_iff.mpr hack_b
            have hto_noack := arrive_open_general_no_ack_eval iR iM eR eM c seg bytes sack sack_len
              ce len wnd lifted_seq paws acc zwAllow hns hrst hmiss_bool hlen hpaws_eq hwnd hacc_eq
              hlifted hzw_eq hrej_f hsyn hack
            exact ⟨c, hto_noack, (fun h => absurd (hrst.symm.trans h) (by decide)),
              (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
              (fun _ _ h => absurd h hrej),
              (fun _ _ _ _ => ⟨fun h => absurd (hsyn.symm.trans h) (by decide),
                fun _ _ => rfl,
                fun _ h => absurd (hack.symm.trans h) (by decide)⟩)⟩

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.native_challenge_arrival_ok
#print axioms TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
#print axioms TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.heard_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_sync_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_open_eq_general_of_phase3
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec

end TcpLayerTopCloseArriveSyncSpec
