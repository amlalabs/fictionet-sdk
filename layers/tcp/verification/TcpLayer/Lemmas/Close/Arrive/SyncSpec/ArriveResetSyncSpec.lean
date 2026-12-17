import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Rfc.Rx.ChallengeArrivalOkOfWindow
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.OweChallengeAck
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Seq.InWindow
import TcpLayer.Effect.Seq.Le32
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Conn.OweChallengeAck
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Arrive.ArriveOpenSyn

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

/-! # Phase 3 (close): total Aeneas `*_spec` lemmas for synchronized-state arrivals

Shared total, named-projection Aeneas `*_spec` lemmas for `arrive_open_with`,
`arrive_open_general_with`, and every sub-helper they call on synchronized rows
(`Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`,
`TimeWait`). Used across `TimeWait`, `Closing`/`LastAck`, and `OpenFin` without
duplicating Aeneas plumbing.
-/

theorem seq_sub0_spec (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  simp only [TcpEffect.sub0_eq]
  refine ⟨core.num.U64.saturating_sub a b, rfl, ?_⟩
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have ha : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem seq_le32_spec (a b : U32) :
    seq.le32 a b = ok (TcpProtoSpec.le32 (UInt32.ofNat a.val) (UInt32.ofNat b.val)) := by
  unfold TcpProtoSpec.le32; simp only [TcpEffect.le32_eq]
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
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
  rewrite [conn.Conn.unsent_eq]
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

theorem segment_length_spec_sync (seg : arrive.Seg) (htext : seg.text.val ≤ 65535) :
    ∃ len : U64, arrive.segment_length seg = ok len ∧
      len.val = seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
  unfold arrive.segment_length
  simp only [TcpLayerHas.has_eq, bind_ok, lift]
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

def challengeAckWindowAvailable (c : conn.Conn B E) : Bool :=
  decide (challengeWindowUsed c < c.settings.challenge_limit.val)

def challengeAckAvailable (c : conn.Conn B E) : Bool :=
  !TcpEffect.invalidAckWithinPace c && challengeAckWindowAvailable c

theorem challengeWindowStart_le_now (c : conn.Conn B E)
    (old : c.incarnation.challenge.window_ms.val ≤ c.now.val) :
    (challengeWindowStart c).val ≤ c.now.val := by
  unfold challengeWindowStart
  split
  · exact Nat.le_refl _
  · exact old

/-- Suppression either hits the 500 ms invalid/challenge ACK pace, uses all of
a live window, or hits a configured zero limit. -/
theorem challengeAckUnavailable {c : conn.Conn B E}
    (blocked : challengeAckAvailable c = false) :
    TcpEffect.invalidAckWithinPace c = true ∨
      c.settings.challenge_limit.val = 0 ∨
      (c.now.val < c.incarnation.challenge.window_ms.val + c.settings.challenge_interval_ms.val ∧
        c.settings.challenge_limit.val ≤ c.incarnation.challenge.count.val) := by
  unfold challengeAckAvailable challengeAckWindowAvailable challengeWindowUsed at blocked
  cases hp : TcpEffect.invalidAckWithinPace c
  · right
    simp only [hp, Bool.not_false, Bool.true_and] at blocked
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
  · exact Or.inl rfl

/-- Read the actual admission, pacing timestamp update, and fixed-window update,
even if an ACK was already owed before the challenge. -/
theorem owe_challenge_ack_window_spec (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c' ∧
      ∃ (sent : Bool) (ch : conn.ChallengeLimit),
        c' = { c with
          incarnation.ack_owed := if sent then true else c.incarnation.ack_owed,
          incarnation.challenge := ch,
          incarnation.recv_cold.invalid_ack_at :=
            if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now } ∧
        c'.settings.challenge_limit = c.settings.challenge_limit ∧
        c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms ∧
        (c.incarnation.challenge.count.val ≤ c.settings.challenge_limit.val → ch.count.val ≤ c.settings.challenge_limit.val) ∧
        sent = challengeAckAvailable c ∧
        (TcpEffect.invalidAckWithinPace c = true → ch = c.incarnation.challenge) ∧
        (TcpEffect.invalidAckWithinPace c = false →
          ch.window_ms = challengeWindowStart c ∧
          ch.count.val = challengeWindowUsed c + (if sent then 1 else 0)) := by
  refine ⟨TcpEffect.oweChallengeAckRow c, TcpEffect.owe_challenge_ack_eq iR iM eR eM c, ?_⟩
  have hroll : TcpEffect.challengeWindowRolls c = challengeWindowRestart c := by
    unfold TcpEffect.challengeWindowRolls challengeWindowRestart
    rfl
  have hwin : TcpEffect.challengeEffWindow c = challengeWindowStart c := by
    unfold TcpEffect.challengeEffWindow challengeWindowStart
    rw [hroll]
  have hused : (TcpEffect.challengeEffCountU32 c).val = challengeWindowUsed c := by
    unfold TcpEffect.challengeEffCountU32 challengeWindowUsed
    rw [hroll]
    cases challengeWindowRestart c <;> rfl
  cases hp : TcpEffect.invalidAckWithinPace c
  · unfold TcpEffect.oweChallengeAckRow
    rw [hp]
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : TcpEffect.challengeEffCountU32 c < c.settings.challenge_limit
    · have hltV : (TcpEffect.challengeEffCountU32 c).val < c.settings.challenge_limit.val := hlt
      have hsatV : (core.num.U32.saturating_add (TcpEffect.challengeEffCountU32 c) 1#u32).val =
          (TcpEffect.challengeEffCountU32 c).val + 1 := by
        simp only [core.num.U32.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
        have hb : (TcpEffect.challengeEffCountU32 c).val + 1 < 2 ^ 32 := by
          have := c.settings.challenge_limit.hBounds; simp [UScalarTy.numBits] at this; omega
        have hm : UScalar.max UScalarTy.U32 = 4294967295 := by rw [UScalar.max_def]; simp [UScalarTy.numBits]
        rw [hm]
        change min 4294967295 ((TcpEffect.challengeEffCountU32 c).val + 1) % 2 ^ 32 =
          (TcpEffect.challengeEffCountU32 c).val + 1
        omega
      rw [ite_eq_left hlt]
      refine ⟨true, conn.ChallengeLimit.mk (TcpEffect.challengeEffWindow c)
          (core.num.U32.saturating_add (TcpEffect.challengeEffCountU32 c) 1#u32),
        rfl, rfl, rfl, ?_, ?_, (fun h => by cases h), fun _ => ⟨hwin, ?_⟩⟩
      · intro _
        dsimp only
        rw [hsatV]
        omega
      · unfold challengeAckAvailable challengeAckWindowAvailable
        rw [hp, ← hused]
        simpa using hltV
      · dsimp only
        rw [hsatV, hused]
        rfl
    · have hgeV : c.settings.challenge_limit.val ≤ (TcpEffect.challengeEffCountU32 c).val := by
        have : ¬ (TcpEffect.challengeEffCountU32 c).val < c.settings.challenge_limit.val := hlt
        omega
      rw [ite_eq_right hlt]
      refine ⟨false, conn.ChallengeLimit.mk (TcpEffect.challengeEffWindow c)
          (TcpEffect.challengeEffCountU32 c),
        rfl, rfl, rfl, ?_, ?_, (fun h => by cases h), fun _ => ⟨hwin, ?_⟩⟩
      · intro hle
        dsimp only
        rw [hused]
        unfold challengeWindowUsed
        split <;> omega
      · unfold challengeAckAvailable challengeAckWindowAvailable
        rw [hp, ← hused]
        simp [Nat.not_lt.mpr hgeV]
      · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hused
  · unfold TcpEffect.oweChallengeAckRow
    rw [hp]
    dsimp only [↓reduceIte]
    refine ⟨false, c.incarnation.challenge, rfl, rfl, rfl, fun h => h, ?_, fun _ => rfl, fun h => by cases h⟩
    unfold challengeAckAvailable
    rw [hp]; rfl

/-- The challenge write stays within the live configured limit. -/
theorem owe_challenge_ack_spec (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c' ∧
      ∃ (sent : Bool) (ch : conn.ChallengeLimit),
        c' = { c with
          incarnation.ack_owed := if sent then true else c.incarnation.ack_owed,
          incarnation.challenge := ch,
          incarnation.recv_cold.invalid_ack_at :=
            if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now } ∧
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
    (pace : TcpEffect.invalidAckWithinPace c = true → invalidAckPaced lcfg a (proj tr) x.t = true)
    (host : x.d.hostThrottled = false)
    (suppressed : x.d.throttled = true → challengeAckAvailable c = false) :
    ChallengeArrivalOk lcfg cfg a tr x := by
  apply TcpLayerTopDataRfcRx.challengeArrivalOk_of_paced_or_window host
    (nativeCount := c.incarnation.challenge.count.val) (start := c.incarnation.challenge.window_ms.val)
  intro blocked
  rcases challengeAckUnavailable (suppressed blocked) with paced | zero | ⟨live, reached⟩
  · exact Or.inl (pace paced)
  · exact Or.inr (Or.inl (limit.symm.trans zero))
  · exact Or.inr (Or.inr ⟨by rw [clock, ← interval]; exact live, by rwa [← limit], count⟩)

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
  obtain ⟨result, read, sent, challenge, frame, _, _, _, admission, hpaced, hunpaced⟩ :=
    owe_challenge_ack_window_spec iR iM eR eM c
  rw [run] at read
  obtain rfl := Result.ok_injective read
  rw [frame]
  change challenge.window_ms.val ≤ c.now.val ∧ challenge.count.val ≤ _
  cases hp : TcpEffect.invalidAckWithinPace c
  · obtain ⟨started, used⟩ := hunpaced hp
    exact challenge_window_count_of_write clock window count started
      (by rw [used, admission]) recorded
  · rw [hpaced hp]
    exact ⟨window, Nat.le_trans count (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ _ _)⟩

/-- Total spec for `alive.Conn.heard`. -/
theorem heard_spec (c : conn.Conn B E) (now : U64) :
    ∃ c', alive.Conn.heard iR iM eR eM c now = ok c' ∧
      (c.incarnation.idle = conn.Idle.Off → c' = { c with incarnation := { c.incarnation with last_keep_alive := seq.FAR } }) ∧
      (c.incarnation.idle = conn.Idle.On →
        let c1 : conn.Conn B E := { c with
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          incarnation.probes_unanswered := 0#u8,
          incarnation.last_heard := now,
          incarnation.keep_alive_from := now, incarnation.last_keep_alive := seq.FAR }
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
  cases hi : c.incarnation.idle with
  | Off =>
    exact ⟨{ c with incarnation := { c.incarnation with last_keep_alive := seq.FAR } },
      TcpLayerHeard.heard_off_eq iR iM eR eM c now hi, fun _ => rfl, fun h => by cases h⟩
  | On =>
    let c1 : conn.Conn B E := { c with
      incarnation.keep_alive_owed := conn.KeepAlive.No,
      incarnation.probes_unanswered := 0#u8,
      incarnation.last_heard := now,
      incarnation.keep_alive_from := now, incarnation.last_keep_alive := seq.FAR }
    obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c1
    refine ⟨_, ?_, (fun h => by cases h), fun _ =>
      ⟨{ c1.incarnation.timers with idle := idl, wake := w }, rfl, rfl, rfl, rfl, rfl, hidlv, hwv⟩⟩
    rw [TcpLayerHeard.heard_on_eq iR iM eR eM c now hi]
    exact harm

/-- Before SYN acknowledgment, only the inactive probe clock and cold mask are updated. -/
theorem zwp_acked_before_syn_ack (c : conn.Conn B E)
    (unacked : c.send.una.val ≤ c.send.iss.val) :
    let inactive := { c with incarnation.retrans.probe_since := seq.FAR }
    ∃ cm : U8, alive.Conn.zwp_acked iR iM eR eM c = ok { inactive with incarnation.cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { inactive with incarnation.cold_mask := cm } := by
  obtain ⟨cm, hcm, hdef, hsound⟩ :=
    refresh_cold_mask_spec iR iM eR eM (TcpEffect.zwpAckedBeforeSyn c)
  exact ⟨cm, (TcpEffect.zwp_acked_effect iR iM eR eM c _).mpr (.beforeSyn unacked hcm),
    hdef, hsound⟩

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
  obtain ⟨cm, hcm, hdef, hsound⟩ :=
    refresh_cold_mask_spec iR iM eR eM (TcpEffect.zwpAckedAfterSyn c)
  exact ⟨cm, (TcpEffect.zwp_acked_effect iR iM eR eM c _).mpr (.afterSyn acked hcm),
    hdef, hsound⟩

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

/-- Total spec for `arrive.Conn.reset` in any non-`SynReceived` state. -/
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
          incarnation.ended := some (TcpLayerReset.endReason c),
          early := { c.early with len := 0#usize, dropped := 0#u64 },
          sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
          flight := TcpEffect.flightCleared c.flight,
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
      incarnation.ended := some (TcpLayerReset.endReason c),
      early := { c.early with len := 0#usize, dropped := 0#u64 },
      sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
      flight := TcpEffect.flightCleared c.flight,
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
      rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq]; decide
    rw [hnot, BitVec.and_zero]; rfl
  refine ⟨cm, ?_, hdef0, hsound⟩
  have notSynRcvd : TcpLayerStateRead.synReceived c.incarnation.state = false := by
    cases hst : c.incarnation.state <;> first | exact absurd hst hns | rfl
  have reported : TcpLayerReset.reported c =
      { c with
        incarnation.ended := some (TcpLayerReset.endReason c)
        reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } } := by
    simp only [TcpLayerReset.reported, TcpLayerReset.closeReport, notSynRcvd, Bool.false_eq_true,
      ↓reduceIte]
  have closeRow : arrive.Conn.close_row iR iM eR eM (TcpLayerReset.reported c) =
      ok (TcpLayerTopCloseSpec.closedRow
        { c with
          incarnation.ended := some (TcpLayerReset.endReason c)
          reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } }) := by
    rw [reported]
    exact TcpLayerTopCloseSpec.close_row_spec iR iM eR eM _
  have notBack : (TcpLayerStateRead.synReceived c.incarnation.state &&
      TcpLayerReturnsToListen.returnsToListen c) = false := by simp [notSynRcvd]
  have run := TcpLayerReset.ResetRun.close (iR := iR) (iM := iM) (eR := eR) (eM := eM) (row := c)
    (TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c) notBack closeRow rfl rfl rfl hcm
  exact (TcpLayerReset.reset_effect iR iM eR eM c _).mpr run

private theorem receive_window_range_spec (c : conn.Conn B E) (pos : U64)
    (limit : c.incarnation.recv.next.val < seq.LIMIT.val)
    (bounded : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824) :
    ∃ wnd : U64, conn.Conn.receive_window iR iM eR eM c = ok wnd ∧
      wnd.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val ∧
      seq.in_window c.incarnation.recv.next wnd pos =
        ok (decide (c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + wnd.val)) := by
  have limitVal : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨wnd, hwnd, hwndv⟩ : ∃ wnd : U64, conn.Conn.receive_window iR iM eR eM c = ok wnd ∧
      wnd.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
    rewrite [conn.Conn.receive_window_eq]; exact seq_sub0_spec c.incarnation.recv.edge c.incarnation.recv.next
  have hwrap : (core.num.U64.wrapping_add c.incarnation.recv.next wnd).val = c.incarnation.recv.next.val + wnd.val := by
    change (c.incarnation.recv.next.bv + wnd.bv).toNat = c.incarnation.recv.next.bv.toNat + wnd.bv.toNat
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by
      have h1 : c.incarnation.recv.next.bv.toNat = c.incarnation.recv.next.val := rfl
      have h2 : wnd.bv.toNat = wnd.val := rfl
      omega)
  have hinw : seq.in_window c.incarnation.recv.next wnd pos =
      ok (decide (c.incarnation.recv.next.val ≤ pos.val ∧ pos.val < c.incarnation.recv.next.val + wnd.val)) := by
    rw [TcpEffect.in_window_eq]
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
  rw [howe, bind_ok]
  cases owed : c1.incarnation.ack_owed
  · exact (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c seg _).mpr
      (.openChallenge hns (.withheld howe owed))
  · cases ack : (TcpProtoSpec.Flags.ofNat seg.flags.val).ack
    · exact (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c seg _).mpr
        (.openChallenge hns (.bare howe owed (by rw [TcpLayerArrive.has_ack, ack])))
    · exact (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c seg _).mpr
        (.openChallenge hns (.acked howe owed (by rw [TcpLayerArrive.has_ack, ack]) inact))

/-- Total spec for `arrive.Conn.arrive_reset` in any non-`SynReceived` state. -/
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
              incarnation.ended := some (TcpLayerReset.endReason c),
              early := { c.early with len := 0#usize, dropped := 0#u64 },
              sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
              flight := TcpEffect.flightCleared c.flight,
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
            let c1 := { c with
              incarnation.ack_owed := if sent then true else c.incarnation.ack_owed,
              incarnation.challenge := ch,
              incarnation.recv_cold.invalid_ack_at :=
                if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now }
            c' = (if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
            c'.settings.challenge_limit = c.settings.challenge_limit ∧
            c'.settings.challenge_interval_ms = c.settings.challenge_interval_ms ∧
            (c.incarnation.challenge.count.val ≤ c.settings.challenge_limit.val → ch.count.val ≤ c.settings.challenge_limit.val)) ∧
        (pos ≠ c.incarnation.recv.next →
          ¬ (c.incarnation.recv.next.val < pos.val ∧ pos.val < c.incarnation.recv.next.val + (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)) →
          c' = c) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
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
        let c1 := { c with
          incarnation.ack_owed := if sent then true else c.incarnation.ack_owed,
          incarnation.challenge := ch,
          incarnation.recv_cold.invalid_ack_at :=
            if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now }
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

/-- Clearing an ECN echo obligation preserves the cold mask's over-approximation. -/
theorem cold_mask_clear_ece {c : conn.Conn B E} (sound : ColdMaskSound c) :
    ColdMaskSound { c with incarnation.ecn := { c.incarnation.ecn with ece_owed := false } } := by
  constructor
  · intro cold
    apply sound.1
    cases old : c.incarnation.ecn.ece_owed <;>
      simp_all only [coldTx, old, Bool.or_false, Bool.or_true, Bool.true_or]
  · exact sound.2

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.native_challenge_arrival_ok
#print axioms TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
#print axioms TcpLayerTopCloseArriveSyncSpec.heard_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_sync_spec
end TcpLayerTopCloseArriveSyncSpec
