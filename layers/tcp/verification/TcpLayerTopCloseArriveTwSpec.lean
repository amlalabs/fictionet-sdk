import TcpLayerTopCloseArriveTwRfc
import TcpLayerTopCloseArriveCommon
import TcpLayerTopCloseReceiveState
import TcpLayerTopDataGeneralEnvTraceSyn
import TcpLayerTopCloseArriveSyncSpec

/-! # Phase 3 (close): pure RFC helpers and total Aeneas `*_spec` lemmas for non-reopen `TIME-WAIT` arrivals

1. Pure RFC helpers:
   * `receiveState_isSome_iff_peerSyn_of_valid`: under `ValidTraceUntimed`,
     `(receiveState a p).isSome = (peerSyn p).isSome`.
   * `peerFinSeq_eq_next_sub_one`: once `rs.finDone = true`, `peerFinSeq a p = some (rs.next - 1)`.
   * `acceptable_false_of_finSeq_eq_prev`: a FIN with `finSeqOf seg = rcvNxt - 1` is never acceptable.
   * `finSeqOf_eq_prev_iff_lifted`: connects `time_wait_again`'s `lifted + text + 1 = recv.next`
     with `finSeqOf seg = UInt32.ofNat recv.next.val - 1`.
   * `lift_seq_le_lastAckSent_iff_le32`: aligns Rust's `lift_seq recv.next seg.seq ≤ last_ack_sent`
     with `TcpProtoSpec.le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat last_ack_sent.val)` on
     acceptable segments.
   * `ackAction_tw_iff`: aligns `arrive_ack`'s `ack < low || ack > max` check in `TimeWait`
     (`una = max`) with `TcpProtoSpec.ackAction true false`.
2. Total Aeneas `*_spec` lemmas for non-reopen `TimeWait` arrivals:
   * `owe_challenge_ack_spec`, `paws_rejects_fields_spec`, `paws_rejects_spec`,
     `arrive_text_tw_spec`. The arrival itself runs through
     `TcpLayerTopCloseArriveSyncSpec` (`arrive_open_with_reduce_spec`,
     `arrive_open_general_with_sync_spec`, `arrive_reset_sync_spec`, `note_timestamp_spec`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveCommon
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwSpec

/-! ## Section 1: Pure RFC helpers -/

/-- A FIN whose sequence position equals `rcvNxt - 1` is never acceptable under Table 6. -/
theorem acceptable_false_of_finSeq_eq_prev {seg : Segment} {rcvNxt : UInt32} {w : Nat}
    (hf : seg.header.flags.fin = true) (hsyn : seg.header.flags.syn = false)
    (hdata : seg.data.length ≤ 65535) (hw : w ≤ 1073741824)
    (heq : finSeqOf seg = rcvNxt - 1) :
    acceptable rcvNxt w seg = false := by
  have hlen : seg.segLen = seg.data.length + 1 := by
    unfold Segment.segLen; simp [hsyn, hf]
  have hlen_ne : seg.segLen ≠ 0 := by omega
  have hfin_seq : finSeqOf seg = seg.header.seq + UInt32.ofNat seg.data.length := by
    unfold finSeqOf; rw [hlen]; simp
  have hsz : UInt32.size = 4294967296 := rfl
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hseq_lt : seg.header.seq.toNat < 4294967296 := seg.header.seq.toNat_lt
  have hrn_lt : rcvNxt.toNat < 4294967296 := rcvNxt.toNat_lt
  have hend_eq : seg.header.seq + UInt32.ofNat seg.segLen - 1 = rcvNxt - 1 := by
    rw [← heq, hfin_seq, hlen]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega), h1]
    omega
  unfold acceptable
  simp only [hlen_ne, ↓reduceIte]
  by_cases hw0 : w = 0
  · simp [hw0]
  · simp only [hw0, ↓reduceIte, TcpLayerAcceptable.inRange32_eq, hend_eq, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, Nat.not_lt]
    have hprev_tn : (rcvNxt - 1).toNat = (rcvNxt.toNat + 4294967295) % 4294967296 := by
      rw [UInt32.toNat_sub, h1]; omega
    have hfin_tn : (seg.header.seq + UInt32.ofNat seg.data.length).toNat =
        (seg.header.seq.toNat + seg.data.length) % 4294967296 := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
    have heq_tn : (seg.header.seq.toNat + seg.data.length) % 4294967296 =
        (rcvNxt.toNat + 4294967295) % 4294967296 := by
      rw [← hfin_tn, ← hprev_tn, ← hfin_seq, heq]
    constructor
    · omega
    · rw [hprev_tn]; omega

/-- Equivalence between `time_wait_again`'s lifted FIN check (`lifted + text + 1 = next`)
and `restartsTimeWait`'s wire FIN check (`finSeqOf seg = UInt32.ofNat next.val - 1`). -/
theorem finSeqOf_eq_prev_iff_lifted {seg : Segment} {next lifted : U64} {sg_seq : U32} {text : Usize}
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < seq.LIMIT.val)
    (hf : seg.header.flags.fin = true) (hsyn : seg.header.flags.syn = false)
    (hdata : seg.data.length ≤ 65535)
    (hseq : seg.header.seq.toNat = sg_seq.val) (htext : seg.data.length = text.val)
    (hlift : seq.lift_seq next sg_seq = ok lifted) :
    lifted.val + text.val + 1 = next.val ↔ finSeqOf seg = UInt32.ofNat next.val - 1 := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsz : UInt32.size = 4294967296 := rfl
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec next sg_seq (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_seq.val < 4294967296 := by scalar_tac
  have hfin_seq : finSeqOf seg = seg.header.seq + UInt32.ofNat seg.data.length := by
    unfold finSeqOf Segment.segLen; simp [hsyn, hf]
  have hfin_tn : (finSeqOf seg).toNat = (sg_seq.val + text.val) % 4294967296 := by
    rw [hfin_seq, UInt32.toNat_add, hseq, htext, UInt32.toNat_ofNat_of_lt' (by omega)]
  have hprev_tn : (UInt32.ofNat next.val - 1).toNat = (next.val % 4294967296 + 4294967295) % 4294967296 := by
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hn : (UInt32.ofNat next.val).toNat = next.val % 4294967296 := by simp
    rw [UInt32.toNat_sub, hn, h1]; omega
  rw [hlv]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  constructor
  · intro heq
    apply UInt32.toNat_inj.mp
    rw [hfin_tn, hprev_tn]
    split at heq <;> omega
  · intro heq
    have htn := congrArg UInt32.toNat heq
    rw [hfin_tn, hprev_tn] at htn
    split <;> omega

/-- On an acceptable segment (with `las ≤ next` and `next + w - las ≤ 2^30`),
`lift_seq next seg.seq ≤ last_ack_sent` is identical to `le32 seg.seq (UInt32.ofNat las)`. -/
theorem lift_seq_le_lastAckSent_iff_le32 {seg : Segment} {next las pos : U64} {sg_seq : U32} {w : Nat}
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < seq.LIMIT.val)
    (hW : w ≤ 1073741824) (hL : seg.segLen ≤ 65537)
    (hLas1 : las.val ≤ next.val) (hLas2 : next.val + w - las.val ≤ 1073741824)
    (hAcc : acceptable (UInt32.ofNat next.val) w seg = true)
    (hseq : seg.header.seq.toNat = sg_seq.val)
    (hlift : seq.lift_seq next sg_seq = ok pos) :
    decide (pos.val ≤ las.val) = le32 seg.header.seq (UInt32.ofNat las.val) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec next sg_seq (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_seq.val < 4294967296 := by scalar_tac
  have hlayer := TcpLayerAcceptable.layerOk_eq next.val w sg_seq.val seg.segLen
    hB hsg_lt hW (by omega) seg hseq rfl
  rw [hAcc] at hlayer
  have hpos_bounds : next.val - 65537 ≤ pos.val ∧ pos.val ≤ next.val + w := by
    rw [hlv]
    unfold TcpLayerAcceptable.layerOk at hlayer
    by_cases hL0 : seg.segLen = 0
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp [hW0] at hlayer
      · simp only [hW0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hlayer
        rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hpos_mod : pos.val % 4294967296 = sg_seq.val := by
    rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have hsub_tn : (UInt32.ofNat las.val - seg.header.seq).toNat =
      (las.val % 4294967296 + 4294967296 - sg_seq.val) % 4294967296 := by
    have h1 : (UInt32.ofNat las.val).toNat = las.val % 4294967296 := by simp
    rw [UInt32.toNat_sub, h1, hseq]; omega
  by_cases hle : pos.val ≤ las.val
  · rw [decide_eq_true hle]
    symm; rw [le32_iff_sub_lt, hsub_tn]
    omega
  · rw [decide_eq_false hle]
    symm
    cases h : le32 seg.header.seq (UInt32.ofNat las.val)
    · rfl
    · exfalso
      have hlt := (le32_iff_sub_lt _ _).mp h
      rw [hsub_tn] at hlt
      omega

/-- Exact alignment between `arrive_ack`'s RFC 5961 §5.2 window check in `TimeWait` (`una = max`)
and `TcpProtoSpec.ackAction true false`. -/
theorem ackAction_tw_iff {una maxW ack : U64} {sg_ack : U32} {s_ack : UInt32}
    (hU : 4294967296 ≤ una.val) (hU2 : una.val < seq.LIMIT.val)
    (hM : maxW.val < 1073741824)
    (hack : s_ack.toNat = sg_ack.val)
    (hlift : seq.lift_seq una sg_ack = ok ack) :
    ackAction true false (UInt32.ofNat una.val) (UInt32.ofNat una.val) maxW.val s_ack =
      if (ack.val < una.val - maxW.val ∨ ack.val > una.val) then .replyAck else .process := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsz : UInt32.size = 4294967296 := rfl
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec una sg_ack (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_ack.val < 4294967296 := by scalar_tac
  have huna_tn : (UInt32.ofNat una.val).toNat = una.val % 4294967296 := by simp
  have hlow_tn : (UInt32.ofNat una.val - UInt32.ofNat maxW.val).toNat =
      (una.val % 4294967296 + 4294967296 - maxW.val) % 4294967296 := by
    rw [UInt32.toNat_sub, huna_tn, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hsub1_tn : (s_ack - (UInt32.ofNat una.val - UInt32.ofNat maxW.val)).toNat =
      (sg_ack.val + 4294967296 - (una.val % 4294967296 + 4294967296 - maxW.val) % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, hack, hlow_tn]; omega
  have hsub2_tn : (UInt32.ofNat una.val - s_ack).toNat =
      (una.val % 4294967296 + 4294967296 - sg_ack.val) % 4294967296 := by
    rw [UInt32.toNat_sub, huna_tn, hack]; omega
  have hle_iff : (le32 (UInt32.ofNat una.val - UInt32.ofNat maxW.val) s_ack = true ∧
      le32 s_ack (UInt32.ofNat una.val) = true) ↔
      ¬ (ack.val < una.val - maxW.val ∨ ack.val > una.val) := by
    rw [le32_iff_sub_lt, le32_iff_sub_lt, hsub1_tn, hsub2_tn, hlv]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  unfold ackAction
  by_cases hbad : ack.val < una.val - maxW.val ∨ ack.val > una.val
  · simp only [hbad, ↓reduceIte]
    have hnot : ¬ (le32 (UInt32.ofNat una.val - UInt32.ofNat maxW.val) s_ack = true ∧
        le32 s_ack (UInt32.ofNat una.val) = true) := fun h => hle_iff.mp h hbad
    simp [hnot]
  · simp only [hbad, ↓reduceIte]
    have hok := hle_iff.mpr hbad
    simp [hok.1, hok.2]

/-! ## Section 2: Total Aeneas `*_spec` lemmas for non-reopen `TimeWait` arrivals -/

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

theorem conn_unsent_spec (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent iR iM eR eM c = ok u ∧
      u.val = c.send.buffer.len.val - (c.send.next.val - c.send.una.val) := by
  unfold conn.Conn.unsent
  obtain ⟨s1, hs1, hs1v⟩ := seq_sub0_spec c.send.next c.send.una
  obtain ⟨s2, hs2, hs2v⟩ := seq_sub0_spec (UScalar.cast .U64 c.send.buffer.len) s1
  have hcast : (UScalar.cast .U64 c.send.buffer.len).val = c.send.buffer.len.val := by
    rw [UScalar.cast_val_eq]
    have hlt : c.send.buffer.len.val < 2 ^ 64 := by
      have hb : c.send.buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send.buffer.len.hBounds
      have hs : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
  refine ⟨s2, ?_, by omega⟩
  simp only [hs1, bind_ok, lift, hs2]

theorem ts_idle_limit_ms_spec :
    arrive.TS_IDLE_LIMIT_MS = ok 2073600000#u64 := by
  unfold arrive.TS_IDLE_LIMIT_MS
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.mul_spec (x := 24#u64) (y := 24#u64) (by rw [hmax]; decide))
  have ha_eq : a = 576#u64 := UScalar.eq_of_val_eq (by rw [hav]; decide)
  subst ha_eq
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.mul_spec (x := 576#u64) (y := 60#u64) (by rw [hmax]; decide))
  have hb_eq : b = 34560#u64 := UScalar.eq_of_val_eq (by rw [hbv]; decide)
  subst hb_eq
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.mul_spec (x := 34560#u64) (y := 60#u64) (by rw [hmax]; decide))
  have hc_eq : c = 2073600#u64 := UScalar.eq_of_val_eq (by rw [hcv]; decide)
  subst hc_eq
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.mul_spec (x := 2073600#u64) (y := 1000#u64) (by rw [hmax]; decide))
  have hd_eq : d = 2073600000#u64 := UScalar.eq_of_val_eq (by rw [hdv]; decide)
  subst hd_eq
  rw [ha, bind_ok, hb, bind_ok, hc, bind_ok, hd]

theorem owe_challenge_ack_spec (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c' ∧
      ∃ (sent : Bool) (ch : conn.ChallengeLimit),
        c' = { c with ack_owed := if sent then true else c.ack_owed, challenge := ch } ∧
        ch.limit = c.challenge.limit ∧
        (c.challenge.count.val ≤ c.challenge.limit.val → ch.count.val ≤ ch.limit.val) := by
  obtain ⟨c', h, sent, ch, hc, hl, _, hle⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
  exact ⟨c', h, sent, ch, hc, hl, hle⟩

theorem paws_rejects_fields_spec (c : conn.Conn B E) (flags : U8)
    (stamps : Option (U32 × U32)) :
    arrive.Conn.paws_rejects_fields iR iM eR eM c flags stamps =
      ok (if ((flags &&& arrive.RST) != 0#u8) then false
          else match c.agreed.stamps, stamps with
            | .On, some (v, _) =>
              TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val) &&
              decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
            | _, _ => false) := by
  unfold arrive.Conn.paws_rejects_fields
  rw [arrive_has_spec, bind_ok]
  cases hrst : ((flags &&& arrive.RST) != 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hst : c.agreed.stamps with
    | Off => simp
    | On =>
      simp only [bind_ok, ↓reduceIte]
      cases hss : stamps with
      | none => rfl
      | some p =>
        rcases p with ⟨v, echo⟩
        simp only [uncurry_apply_pair, seq_lt32_spec, bind_ok]
        cases hlt : TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val)
        · simp
        · simp only [↓reduceIte, Bool.true_and]
          obtain ⟨d, hd, hdv⟩ := seq_sub0_spec c.now c.recv_cold.ts_recent_at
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
          else match c.agreed.stamps, seg.stamps with
            | .On, some (v, _) =>
              TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val) &&
              decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
            | _, _ => false) :=
  paws_rejects_fields_spec iR iM eR eM c seg.flags seg.stamps

theorem arrive_text_tw_spec (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = conn.State.TimeWait) (hrfin : c.recv.fin = true)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = true →
        ∃ tm : conn.Timers,
          c' = { c with
            state := conn.State.TimeWait, changed := true, ack_owed := true, timers := tm,
            keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
            reopen := { c.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
          tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
          tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
          tm.wake = tm.time_wait) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = false → c' = c) := by
  obtain ⟨c', h, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec iR iM eR eM
    c seg bytes (Or.inr (Or.inr (Or.inr hstate))) hrfin hrx_lim
  exact ⟨c', h, fun hfin => (hon hfin).1 hstate, hoff⟩

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveTwSpec.peerFinSeq_eq_next_sub_one
#print axioms TcpLayerTopCloseArriveTwSpec.arrive_text_tw_spec

private theorem ite_t {α : Type} {p : Bool} {a b : α} (h : p = true) :
    (if p = true then a else b) = a := by rw [h]; rfl

private theorem ite_f {α : Type} {p : Bool} {a b : α} (h : p = false) :
    (if p = true then a else b) = b := by rw [h]; rfl

/-- TIME-WAIT records the ACK window without changing the echo fields. -/
theorem time_wait_ack_echo_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c row : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {step : arrive.Step}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (step, row))
    (state : c.state = .TimeWait) (una : c.send.una.val < seq.LIMIT.val)
    (recv : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (echo : TcpLayerTopInv.EchoRow c) :
    (step = .Drop ∨ step = .Go) ∧ row.state = .TimeWait ∧ row.recv = c.recv ∧
      TcpLayerTopInv.EchoRow row := by
  obtain ⟨ack, _, _, _, actual, drop, go⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec iR iM eR eM
      c seg sack sackLen state una recv shift
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans actual))
  by_cases bad : ack.val < c.send.una.val - c.send.max_window.val ∨ ack.val > c.send.max.val
  · obtain ⟨rfl, rfl⟩ := drop bad
    exact ⟨Or.inl rfl, state, rfl, echo⟩
  · obtain ⟨rfl, _, _, held, taken⟩ := go bad
    by_cases update : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · obtain ⟨_, _, _, _, _, rfl⟩ := taken update
      exact ⟨Or.inr rfl, state, rfl, echo⟩
    · obtain rfl := held update
      exact ⟨Or.inr rfl, state, rfl, echo⟩

/-- TIME-WAIT ignores arriving text and may renew the timer for a repeated
FIN. Neither branch alters the live or saved echo. -/
theorem time_wait_text_echo {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c row : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok row)
    (state : c.state = .TimeWait) (fin : c.recv.fin = true)
    (recv : c.recv.next.val < seq.LIMIT.val)
    (echo : TcpLayerTopInv.EchoRow c) :
    TcpLayerTopInv.EchoRow row := by
  obtain ⟨_, actual, plain, restarted⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec iR iM eR eM
      c seg bytes (Or.inr (Or.inr (Or.inr state))) fin recv
  obtain rfl := Result.ok_injective (run.symm.trans actual)
  cases flag : ((seg.flags &&& arrive.FIN) != 0#u8)
  · obtain rfl := plain flag
    exact echo
  · obtain ⟨_, rfl, _⟩ := (restarted flag).1 state
    exact echo

/-- Every general arrival to a TIME-WAIT row preserves the
congestion echo property, including a processed CWR and a repeated FIN. -/
theorem time_wait_arrive_echo {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c row : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sackLen ce = ok (reply, row))
    (state : c.state = .TimeWait) (fin : c.recv.fin = true)
    (una : c.send.una.val < seq.LIMIT.val) (base : 4294967296 ≤ c.recv.next.val)
    (recv : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (window : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (text : seg.text.val ≤ 65535)
    (echo : EchoRow c) : EchoRow row := by
  have ns : c.state ≠ .SynReceived := by rw [state]; intro h; cases h
  have challengeEcho (sent : Bool) (limit : conn.ChallengeLimit) :
      let challenged := { c with ack_owed := if sent then true else c.ack_owed, challenge := limit }
      EchoRow (if challenged.ack_owed then { challenged with owes := true } else challenged) := by
    intro challenged
    cases challenged.ack_owed <;> exact echo
  let length := seg.text.val +
    (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
    (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
  let paws :=
    if ((seg.flags &&& arrive.RST) != 0#u8) then false
    else match c.agreed.stamps, seg.stamps with
      | .On, some (v, _) =>
        TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val) &&
        decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
      | _, _ => false
  let acc := TcpLayerAcceptable.layerOk c.recv.next.val (c.recv.edge.val - c.recv.next.val)
    seg.seq.val length
  have produced := TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec
      iR iM eR eM c seg bytes sack sackLen ce ns base recv window text (by
    intro _ _ _ _
    obtain ⟨_, _, actualStep, after, ackRun, _, _⟩ :=
      TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec iR iM eR eM
        c seg sack sackLen state una recv shift
    obtain ⟨ackStep, afterState, afterRecv, _⟩ :=
      time_wait_ack_echo_frame iR iM eR eM ackRun state una recv shift echo
    have noReset : ∀ r, actualStep ≠ .Reset r := by
      intro r reset
      rcases ackStep with h | h <;> rw [h] at reset <;> cases reset
    refine ⟨actualStep, after, ackRun, noReset _, noReset, fun _ => ⟨?_, ?_⟩⟩
    · rw [afterRecv]
      exact recv
    · intro staged stagedState stagedRecv _ _ _ _ _
      obtain ⟨final, actual, _, _⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec
        iR iM eR eM staged seg bytes (Or.inr (Or.inr (Or.inr (stagedState.trans afterState))))
        (by rw [stagedRecv, afterRecv]; exact fin) (by rw [stagedRecv, afterRecv]; exact recv)
      exact ⟨final, actual⟩)
  obtain ⟨lifted, _, _, actual, reset, missing, rejected, passed⟩ := produced
  let allow : Bool :=
    decide (c.recv.edge.val - c.recv.next.val = 0) &&
      (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
      ((decide (lifted.val = c.recv.next.val) &&
        (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
       (decide (lifted.val = c.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))
  rw [(Prod.mk.inj (Result.ok_injective (run.symm.trans actual))).2]
  by_cases rst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · obtain ⟨pos, _, _, rstRun, exactRst, inWindow, outside⟩ :=
      TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec iR iM eR eM c seg.seq ns recv window
    rw [Result.ok_injective ((reset rst).symm.trans rstRun)]
    by_cases here : pos = c.recv.next
    · obtain ⟨_, shaped, _, _⟩ := exactRst here
      rw [shaped]
      exact ⟨echo.1, TcpLayerTopStart.reopen_none_echo
        TcpLayerTopCloseSpec.reopenState_NONE_eq⟩
    · by_cases inside : c.recv.next.val < pos.val ∧
          pos.val < c.recv.next.val + (c.recv.edge.val - c.recv.next.val)
      · obtain ⟨sent, limit, shaped, _⟩ := inWindow here inside
        rw [shaped]
        exact challengeEcho sent limit
      · rw [outside here inside]
        exact echo
  · have noRst := Bool.eq_false_iff.mpr rst
    by_cases noStamp : c.agreed.stamps = .On ∧ seg.stamps = none
    · rw [missing noRst noStamp.1 noStamp.2]
      exact echo
    by_cases blocked : paws = true ∨ (acc = false ∧ allow = false)
    · obtain ⟨byPaws, byWindow⟩ := rejected noRst noStamp blocked
      cases paused : paws
      · obtain ⟨_, actual, renewed, same⟩ := TcpLayerTopCloseArriveSpec.time_wait_again_spec iR iM eR eM
          { c with owes := true, ack_owed := true } seg.flags seg.seq seg.text recv text
        rw [Result.ok_injective ((byWindow paused).symm.trans actual)]
        by_cases duplicate : c.state = .TimeWait ∧
            ((seg.flags &&& arrive.FIN) != 0#u8) = true ∧ ((seg.flags &&& arrive.SYN) != 0#u8) = false ∧
            c.recv.fin = true ∧ ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
              pos.val + seg.text.val + 1 = c.recv.next.val
        · obtain ⟨_, shaped, _⟩ := renewed duplicate
          rw [shaped]
          exact echo
        · rw [same duplicate]
          exact echo
      · rw [byPaws paused]
        exact echo
    have noPaws : paws = false := Bool.eq_false_iff.mpr (fun h => blocked (Or.inl h))
    have admissible : acc = true ∨ allow = true := by
      cases ha : acc
      · cases hw : allow
        · exact False.elim (blocked (Or.inr ⟨ha, hw⟩))
        · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨onSyn, onNoAck, onAck⟩ := passed noRst noStamp noPaws admissible
    by_cases syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨_, synRun, sent, limit, shaped, _⟩ :=
        TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_sync_spec iR iM eR eM c seg ns recv
      rw [(Prod.mk.inj (Result.ok_injective ((onSyn syn).symm.trans synRun))).2, shaped]
      exact challengeEcho sent limit
    · by_cases ackFlag : ((seg.flags &&& arrive.ACK) != 0#u8) = true
      · obtain ⟨_, _, ackRun, outcome⟩ := onAck (Bool.eq_false_iff.mpr syn) ackFlag
        have ackFrame := time_wait_ack_echo_frame iR iM eR eM ackRun state una recv shift echo
        rcases outcome with dropped | continued
        · rw [dropped.2]
          exact ackFrame.2.2.2
        · obtain ⟨_, heardRow, stamped, textRow, finalText, heard, stamps, mark, textRun, stagedState, stagedRecv,
            _, _, _, _, _, finish⟩ := continued
          have afterHeard := TcpLayerTopCloseArriveSpec.heard_echo iR iM eR eM heard ackFrame.2.2.2
          let shouldStamp : Bool :=
            acc && (match heardRow.agreed.stamps with | .On => true | .Off => false)
          have afterStamps : EchoRow stamped := by
            change (if shouldStamp then _ else _) at stamps
            cases updated : shouldStamp
            · rw [ite_f updated] at stamps
              rw [stamps]
              exact afterHeard
            · rw [ite_t updated] at stamps
              exact TcpLayerTopCloseArriveSpec.note_timestamp_echo iR iM eR eM stamps afterHeard
          let enabled : Bool := match stamped.agreed.ecn with | .On => true | .Off => false
          let clears : Bool := enabled && ((seg.flags &&& arrive.CWR) != 0#u8)
          let ec := if clears then { stamped.ecn with ece_owed := false } else stamped.ecn
          have heldEcho : EchoNegotiated stamped.agreed ec := by
            intro off
            have clear : clears = false := by simp [clears, enabled, off]
            simpa only [ec, clear, Bool.false_eq_true, ↓reduceIte] using afterStamps.1 off
          let needsEcho : Bool := ce && enabled
          have afterMark : EchoRow textRow := by
            dsimp only at mark
            change (if needsEcho then _ else _) at mark
            cases marked : needsEcho
            · rw [ite_f marked] at mark
              rw [mark]
              exact ⟨heldEcho, afterStamps.2⟩
            · rw [ite_t marked] at mark
              have negotiated : stamped.agreed.ecn = conn.Ecn.On := by
                cases he : stamped.agreed.ecn <;> simp [needsEcho, enabled, he] at marked ⊢
              obtain ⟨_, shaped, _, _⟩ := mark
              rw [shaped]
              exact ⟨EchoNegotiated.of_on negotiated, afterStamps.2⟩
          have textEcho := time_wait_text_echo iR iM eR eM textRun
            (stagedState.trans ackFrame.2.1)
            (by rw [stagedRecv, ackFrame.2.2.1]; exact fin)
            (by rw [stagedRecv, ackFrame.2.2.1]; exact recv) afterMark
          have finalFrame (needAck owe : Bool) :
              let acked := if needAck then { finalText with ack_owed := true } else finalText
              EchoRow (if owe then { acked with owes := true } else acked) := by
            cases needAck <;> cases owe <;> exact textEcho
          dsimp only at finish
          rw [finish]
          exact finalFrame _ _
      · have silent := onNoAck (Bool.eq_false_iff.mpr syn) (Bool.eq_false_iff.mpr ackFlag)
        by_cases marked : ce = true ∧ c.agreed.ecn = .On
        · obtain ⟨_, shape, _, _⟩ := silent.1 marked
          rw [shape]
          exact ⟨EchoNegotiated.of_on marked.2, echo.2⟩
        · rw [silent.2 marked]
          exact echo

end TcpLayerTopCloseArriveTwSpec
