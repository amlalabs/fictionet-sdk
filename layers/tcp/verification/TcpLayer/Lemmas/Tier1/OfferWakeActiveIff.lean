import TcpLayer.Lemmas.Handshake.Listen.MappedPeer
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff.ConflictsAndChallenge
import TcpLayer.Effect.User.SynUnsent

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

open TcpLayerUser (connSynTimestampOffer syn_timestamp_offer_readback)


open OfferWakeInternal
variable {M Bf Rn Rw Ow : Type}

/-- The freshness test for a bare SYN on a reusable TIME-WAIT row.
When both incarnations use Timestamps, a newer TSval suffices and an equal
TSval requires sequence progress. If only the new incarnation uses
Timestamps, it may reopen regardless of sequence. Without Timestamps in
the new incarnation, the sequence number decides. -/
def timeWaitSynFresh {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) (offers : Bool) : Bool :=
  let seqGt := TcpProtoSpec.lt32
    (UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1)
    (UInt32.ofNat seg.seq.val)
  if offers then
    match seg.stamps with
    | none => seqGt
    | some (tsval, _) =>
      !(match c.incarnation.agreed.stamps with | .On => true | .Off => false) ||
        TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat tsval.val) ||
        (decide (tsval = c.incarnation.ts_recent) && seqGt)
  else seqGt

theorem timeWaitSynFresh_congr {B E : Type} {before after : conn.Conn B E}
    (seg : arrive.Seg) (offers : Bool)
    (recv : after.incarnation.recv = before.incarnation.recv)
    (agreement : after.incarnation.agreed = before.incarnation.agreed)
    (timestamp : after.incarnation.ts_recent = before.incarnation.ts_recent) :
    timeWaitSynFresh after seg offers = timeWaitSynFresh before seg offers := by
  unfold timeWaitSynFresh
  rw [recv, agreement, timestamp]

open TcpProtoSpec in
/-- A SYN admitted by the native freshness test meets the RFC reuse test.
The receive and timestamp projections are supplied by the row and decode relations. -/
theorem timeWaitSynFresh_honor {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg)
    (offers : Bool) (a : Agreed) (p : List Event) (s : Segment) {offer : Bool}
    (hOffer : offer = offers)
    (hSequence : s.header.seq = UInt32.ofNat seg.seq.val)
    (hFin : peerFinSeq a p = some (UInt32.ofNat c.incarnation.recv.next.val - 1))
    (hIncoming : s.tsValues.head? = seg.stamps.map fun pair =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val))
    (hOld : tsOkNow a p = true →
      c.incarnation.agreed.stamps = .On ∧ lastTsVal a p = some (UInt32.ofNat c.incarnation.ts_recent.val))
    (hFresh : timeWaitSynFresh c seg offers = true) :
    rfc6191Honor offer a p s = true := by
  have hMod : UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) =
      UInt32.ofNat c.incarnation.recv.next.val := by
    apply UInt32.toNat_inj.mp
    change (c.incarnation.recv.next.val % 4294967296) % 4294967296 = c.incarnation.recv.next.val % 4294967296
    exact Nat.mod_mod _ _
  have hEmpty : s.tsValues.isEmpty = seg.stamps.isNone := by
    rw [← Option.isNone_map (f := fun pair : U32 × U32 =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val)), ← hIncoming]
    cases s.tsValues <;> rfl
  unfold timeWaitSynFresh at hFresh
  rw [hMod] at hFresh
  unfold rfc6191Honor
  rw [hOffer, hSequence, hFin, hIncoming, hEmpty]
  by_cases hOldTs : tsOkNow a p = true
  · obtain ⟨hStamps, hPrevious⟩ := hOld hOldTs
    rw [hStamps] at hFresh
    cases hNew : offers <;> cases hSeg : seg.stamps <;>
      simp [hOldTs, hPrevious, hNew, hSeg] at hFresh ⊢ <;> try exact hFresh
    exact hFresh.imp id (fun ⟨hEq, hSeq⟩ => ⟨by rw [hEq], hSeq⟩)
  · cases hStamps : c.incarnation.agreed.stamps <;> cases hNew : offers <;>
      cases hSeg : seg.stamps <;> simp [hOldTs, hStamps, hNew, hSeg] at hFresh ⊢ <;>
      assumption

open TcpProtoSpec in
/-- The TIME-WAIT freshness test gives the same decision as RFC 6191 when
the row has the established timestamp agreement. -/
theorem timeWaitSynFresh_eq_honor {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg)
    (offers : Bool) (a : Agreed) (p : List Event) (s : Segment) {offer : Bool}
    (hOffer : offer = offers)
    (hSequence : s.header.seq = UInt32.ofNat seg.seq.val)
    (hFin : peerFinSeq a p = some (UInt32.ofNat c.incarnation.recv.next.val - 1))
    (hIncoming : s.tsValues.head? = seg.stamps.map fun pair =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val))
    (hOld : tsOkNow a p = (match c.incarnation.agreed.stamps with | .On => true | .Off => false))
    (hRecent : tsOkNow a p = true →
      lastTsVal a p = some (UInt32.ofNat c.incarnation.ts_recent.val)) :
    timeWaitSynFresh c seg offers = rfc6191Honor offer a p s := by
  have hMod : UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) =
      UInt32.ofNat c.incarnation.recv.next.val := by
    apply UInt32.toNat_inj.mp
    change (c.incarnation.recv.next.val % 4294967296) % 4294967296 = c.incarnation.recv.next.val % 4294967296
    exact Nat.mod_mod _ _
  have hEmpty : s.tsValues.isEmpty = seg.stamps.isNone := by
    rw [← Option.isNone_map (f := fun pair : U32 × U32 =>
      (UInt32.ofNat pair.1.val, UInt32.ofNat pair.2.val)), ← hIncoming]
    cases s.tsValues <;> rfl
  have hEqual (v : U32) :
      (UInt32.ofNat c.incarnation.ts_recent.val == UInt32.ofNat v.val) =
        decide (v = c.incarnation.ts_recent) := by
    by_cases same : v = c.incarnation.ts_recent
    · simp [same]
    · have different : UInt32.ofNat c.incarnation.ts_recent.val ≠ UInt32.ofNat v.val := by
        intro eq
        have natEq := congrArg UInt32.toNat eq
        rw [UInt32.toNat_ofNat_of_lt' c.incarnation.ts_recent.hBounds,
          UInt32.toNat_ofNat_of_lt' v.hBounds] at natEq
        exact same (UScalar.eq_of_val_eq natEq.symm)
      simp [same, beq_eq_false_iff_ne.mpr different]
  unfold timeWaitSynFresh rfc6191Honor
  rw [hMod, hOffer, hSequence, hFin, hIncoming, hEmpty]
  cases old : c.incarnation.agreed.stamps with
  | Off =>
    have hOff : tsOkNow a p = false := by rw [hOld, old]
    cases wanted : offers <;> cases stamps : seg.stamps <;>
      simp [hOff]
  | On =>
    have hOn : tsOkNow a p = true := by rw [hOld, old]
    cases wanted : offers <;> cases stamps : seg.stamps <;>
      simp [hOn, hRecent hOn, hEqual]

/-- The row and wire predicates that must hold before freshness is examined. -/
def timeWaitSynScope {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  (match c.incarnation.state with | .TimeWait => !c.orphaned | _ => false) &&
  (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) &&
  decide (c.recv_buffer.len = 0#usize) &&
  decide (c.send_buffer.len = 0#usize) &&
  decide (c.early.len = 0#usize) &&
  decide (c.sacked.len = 0#usize) &&
  decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) &&
  ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
    !(TcpProtoSpec.Flags.ofNat seg.flags.val).ack &&
    !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
    !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin)

theorem timeWaitSynScope_congr {B E : Type} {before after : conn.Conn B E}
    (seg : arrive.Seg)
    (state : after.incarnation.state = before.incarnation.state)
    (orphaned : after.orphaned = before.orphaned)
    (quiet : (!after.incarnation.ack_owed && decide (after.incarnation.timers.ack = seq.FAR)) =
      (!before.incarnation.ack_owed && decide (before.incarnation.timers.ack = seq.FAR)))
    (recv : after.recv_buffer = before.recv_buffer) (send : after.send_buffer = before.send_buffer)
    (early : after.early = before.early) (sacked : after.sacked = before.sacked)
    (sending : after.incarnation.send = before.incarnation.send) :
    timeWaitSynScope after seg = timeWaitSynScope before seg := by
  unfold timeWaitSynScope
  rw [state, orphaned, quiet, recv, send, early, sacked, sending]

theorem timeWaitSynScope_flags {B E : Type} {row : conn.Conn B E} {seg : arrive.Seg}
    (eligible : timeWaitSynScope row seg = true) :
    let flags := TcpProtoSpec.Flags.ofNat seg.flags.val
    flags.syn = true ∧ flags.ack = false ∧ flags.rst = false ∧ flags.fin = false := by
  have wire := (Bool.and_eq_true_iff.mp eligible).2
  simpa only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] using wire

theorem timeWaitSynScope_ack_inactive {B E : Type} {row : conn.Conn B E} {seg : arrive.Seg}
    (eligible : timeWaitSynScope row seg = true) :
    row.ack_owed = false ∧ row.timers.ack = seq.FAR := by
  simp only [timeWaitSynScope, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at eligible
  obtain ⟨⟨⟨⟨⟨⟨⟨_, quiet⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := eligible
  exact quiet

/-- The native TIME-WAIT classifier distinguishes rows that cannot reuse the
connection from an eligible bare SYN that is fresh or stale. -/
theorem time_wait_syn_freshness_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (offers : Bool) :
    arrive.Conn.time_wait_syn_freshness iR iM eR eM c seg offers =
      ok (if timeWaitSynScope c seg then some (timeWaitSynFresh c seg offers) else none) := by
  unfold arrive.Conn.time_wait_syn_freshness timeWaitSynScope timeWaitSynFresh
  cases c.incarnation.state with
  | TimeWait =>
    by_cases owned : c.orphaned = false
    swap
    · simp [Bool.eq_true_of_not_eq_false owned]
    simp only [owned, Bool.false_or, Bool.not_false, bind_ok, Bool.true_and]
    by_cases hack_ow : (c.incarnation.ack_owed || (c.incarnation.timers.ack != seq.FAR)) = true
    · have hnot : (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) = false := by
        cases h1 : c.incarnation.ack_owed <;> by_cases h2 : c.incarnation.timers.ack = seq.FAR <;>
          simp_all [bne_iff_ne]
      simp [hack_ow, hnot]
    · have hok : (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) = true := by
        cases h1 : c.incarnation.ack_owed <;> by_cases h2 : c.incarnation.timers.ack = seq.FAR <;>
          simp_all [bne_iff_ne]
      simp only [hack_ow, hok, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      by_cases hrecv : c.recv_buffer.len = 0#usize
      swap
      · simp [hrecv, bne_iff_ne]
      by_cases hsend : c.send_buffer.len = 0#usize
      swap
      · simp [hrecv, hsend, bne_iff_ne]
      by_cases hearly : c.early.len = 0#usize
      swap
      · simp [hrecv, hsend, hearly, bne_iff_ne]
      by_cases hsack : c.sacked.len = 0#usize
      swap
      · simp [hrecv, hsend, hearly, hsack, bne_iff_ne]
      have hsh : (1#u64 <<< 33#i32 : Result U64) = ok 8589934592#u64 := by
        have e64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
          rw [UScalar.size_def]; decide
        obtain ⟨z, hz, hzv, -⟩ :=
          ok_of_spec (UScalar.ShiftLeft_IScalar_spec 1#u64 33#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
        have hzval : z.val = 8589934592 := by
          rw [hzv, e64]; decide
        rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq hzval)
      have hlim : (seq.LIMIT - 8589934592#u64 : Result U64) = ok 4611686009837453312#u64 := by
        obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 8589934592#u64) (by rewrite [seq.LIMIT_eq]; decide))
        have hzval : z.val = 4611686009837453312 := by
          rw [hzv.1]; rewrite [seq.LIMIT_eq]; decide
        rw [hz]; exact congrArg ok (UScalar.eq_of_val_eq hzval)
      simp only [bind_ok, hrecv, hsend, hearly, hsack, bne_self_eq_false, decide_true, Bool.true_and, hsh, hlim]
      by_cases hge : c.incarnation.send.max ≥ 4611686009837453312#u64
      · have hltf : decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) = false := by
          have hgev : 4611686009837453312 ≤ c.incarnation.send.max.val := hge
          have : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          simp; omega
        simp [hge, hltf]
      · have hltt : decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) = true := by
          have hltv : ¬ (4611686009837453312 ≤ c.incarnation.send.max.val) := hge
          have : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          simp; omega
        simp only [hge, hltt, Bool.true_and, ↓reduceIte]
        rw [has_syn, bind_ok, has_ack, bind_ok, has_rst, bind_ok, has_fin, bind_ok]
        cases hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn <;>
          cases hack : (TcpProtoSpec.Flags.ofNat seg.flags.val).ack <;>
          cases hrst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst <;>
          cases hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin
        all_goals simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
          Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
          not_true_eq_false, not_false_eq_true, decide_true, decide_false, ↓reduceIte]
        -- Only remaining goal: syn = true, ack = false, rst = false, fin = false
        obtain ⟨w, hw, hwv⟩ := wire_eq c.incarnation.recv.next
        have hw1 : UInt32.ofNat (core.num.U32.wrapping_sub w 1#u32).val =
            UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1 := by
          have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
            rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
          have hdv : (core.num.U32.wrapping_sub w 1#u32).val = (w.val + 4294967295) % 4294967296 := by
            rw [core.num.U32.wrapping_sub_val_eq, h32]
            have h1 : (1#u32).val = 1 := rfl
            rw [h1]
          have hwlt : w.val < 4294967296 := by scalar_tac
          have hsub : (UInt32.ofNat (core.num.U32.wrapping_sub w 1#u32).val).toNat =
              (UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1).toNat := by
            have hsz : UInt32.size = 4294967296 := rfl
            rw [UInt32.toNat_ofNat_of_lt' (by rw [hdv, hsz]; omega), hdv,
              UInt32.toNat_sub, ← hwv, UInt32.toNat_ofNat_of_lt' (by rw [hsz]; exact hwlt)]
            change (w.val + 4294967295) % 4294967296 = (2 ^ 32 - 1 + w.val) % 2 ^ 32
            omega
          exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hsub)
        rw [hw, bind_ok, lift, bind_ok, lt32_eq, hw1, bind_ok]
        cases offers
        · simp
        · simp only [↓reduceIte]
          cases seg.stamps with
          | none => rfl
          | some p =>
            rcases p with ⟨tsval, _⟩
            cases c.incarnation.agreed.stamps <;> simp only [uncurry_apply_pair, bind_ok] <;>
              rw [lt32_eq, bind_ok] <;> simp
  | _ => simp

theorem may_hand_off_time_wait_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (offers : Bool) :
    arrive.Conn.may_hand_off_time_wait iR iM eR eM c seg offers =
      ok (!(match c.incarnation.ends.network with
            | .V4 _ _ => false
            | .V6 _ peer => decide (peer.val >>> 32 = 65535)) &&
          (timeWaitSynScope c seg && timeWaitSynFresh c seg offers)) := by
  unfold arrive.Conn.may_hand_off_time_wait
  rw [TcpLayerMappedPeer.mapped_peer_eq, bind_ok]
  unfold TcpLayerMappedPeer.mapped
  cases c.incarnation.ends.network with
  | V4 _ _ =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    rw [time_wait_syn_freshness_rfc, bind_ok]
    cases timeWaitSynScope c seg <;> cases timeWaitSynFresh c seg offers <;> rfl
  | V6 _ peer =>
    by_cases h : peer.val >>> 32 = 65535
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      rw [time_wait_syn_freshness_rfc, bind_ok]
      cases timeWaitSynScope c seg <;> cases timeWaitSynFresh c seg offers <;> rfl

/-- The native TIME-WAIT hand-off guard applies RFC 6191's timestamp and
sequence ordering once the row is eligible to hand off and the segment is a
bare SYN. -/
theorem may_hand_off_time_wait_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (offers : Bool) :
    arrive.Conn.may_hand_off_time_wait iR iM eR eM c seg offers =
      ok (!(match c.incarnation.ends.network with
            | .V4 _ _ => false
            | .V6 _ peer => decide (peer.val >>> 32 = 65535)) &&
          ((match c.incarnation.state with | .TimeWait => !c.orphaned | _ => false) &&
          (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) &&
          decide (c.recv_buffer.len = 0#usize) &&
  decide (c.send_buffer.len = 0#usize) &&
  decide (c.early.len = 0#usize) &&
  decide (c.sacked.len = 0#usize) &&
          decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) &&
          ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).ack &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin) &&
          (let seqGt := TcpProtoSpec.lt32
              (UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1)
              (UInt32.ofNat seg.seq.val)
            if offers then
              match seg.stamps with
              | none => seqGt
              | some (tsval, _) =>
                !(match c.incarnation.agreed.stamps with | .On => true | .Off => false) ||
                  TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat tsval.val) ||
                  (decide (tsval = c.incarnation.ts_recent) && seqGt)
            else seqGt))) := by
  exact may_hand_off_time_wait_eq iR iM eR eM c seg offers

private theorem hold_preserves_iss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (now : U64)
    (h : output.Conn.hold iR iM eR eM c now = ok c') :
    c'.incarnation.send.iss = c.incarnation.send.iss := by
  match (TcpEffect.hold_effect iR iM eR eM c now c').mp h with
  | .mk (self1 := c1) (arm_ok := hc1) .. =>
    cases (TcpEffect.arm_persist_effect iR iM eR eM c now c1).mp hc1 <;> rfl

private theorem check_retrans_r1_r2_preserves_iss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (now : U64) (allow : Bool)
    (h : arrive.Conn.check_retrans_r1_r2 iR iM eR eM row now = ok (allow, row')) :
    row'.incarnation.send.iss = row.incarnation.send.iss := by
  unfold arrive.Conn.check_retrans_r1_r2 at h
  split at h
  · rw [← (Prod.mk.inj (ok_inj h)).2]
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← (Prod.mk.inj (ok_inj h)).2]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h <;> rw [← (Prod.mk.inj (ok_inj h)).2]

private theorem retransmission_allowed_preserves_iss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (flags : U8) (now : U64) (allow : Bool)
    (h : arrive.Conn.retransmission_allowed iR iM eR eM row flags now = ok (allow, row')) :
    row'.incarnation.send.iss = row.incarnation.send.iss := by
  unfold arrive.Conn.retransmission_allowed at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rw [← (Prod.mk.inj (ok_inj h)).2]
  · exact check_retrans_r1_r2_preserves_iss iR iM eR eM row row' now allow h

private theorem restart_after_idle_preserves_iss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (now : U64) (again : Bool)
    (h : output.Conn.restart_after_idle iR iM eR eM row now = ok (again, row')) :
    row'.incarnation.send.iss = row.incarnation.send.iss := by
  obtain ⟨_, _, _, hshape⟩ := TcpEffect.restart_after_idle_shape iR iM eR eM h
  rw [hshape]

/-- RFC 6191 §2 and RFC 9293 §3.6.1 MAY-2 condition (1)
(`TcpProtoSpec.ReopenIsnOk`): when `row.reopen.from_tw = true` and
`row.syn_unsent = true`, `plan_row` seats an ISS whose wire value strictly
exceeds `wire (sub0 row.reopen.prev_max 1)` in 32-bit serial arithmetic
(`TcpProtoSpec.lt32`), satisfying `TcpProtoSpec.ReopenIsnOk` whenever
`1 ≤ row.reopen.prev_max.val` and `(sndState a old).nxt = UInt32.ofNat
row.reopen.prev_max.val`. -/
theorem plan_row_reopen_isn_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (okFlags : U8)
    (h_unsent : user.Conn.syn_unsent iR iM eR eM row = ok true)
    (h_ftw : row.reopen.from_tw = true)
    (h_plan : plan_row iR iM eR eM row key built now = ok (okFlags, row', built')) :
    TcpProtoSpec.lt32
      (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
      (UInt32.ofNat row'.incarnation.send.iss.val) = true ∧
    (∀ (a : TcpProtoSpec.Agreed) (old : List TcpProtoSpec.Event),
      1 ≤ row.reopen.prev_max.val →
      (TcpProtoSpec.sndState a old).nxt = UInt32.ofNat row.reopen.prev_max.val →
      TcpProtoSpec.ReopenIsnOk a old (UInt32.ofNat row'.incarnation.send.iss.val)) := by
  simp only [TcpEffect.plan_row_eq] at h_plan
  obtain ⟨clock, readClock, h_plan⟩ := bind_ok_inv h_plan
  have unsentThen : user.Conn.syn_unsent iR iM eR eM { row with now := clock } = ok true := by
    rw [TcpEffect.syn_unsent_eq] at h_unsent ⊢
    exact h_unsent
  rw [unsentThen, bind_ok] at h_plan
  obtain ⟨row1, hrow1_blk, h_plan⟩ := bind_ok_inv h_plan
  simp only [↓reduceIte] at hrow1_blk
  simp only [TcpEffect.seat_syn_iss_eq] at hrow1_blk
  simp only [h_ftw] at hrow1_blk
  obtain ⟨iss, _, hrow1_blk⟩ := bind_ok_inv hrow1_blk
  obtain ⟨iss1, hiss1_blk, hrow1⟩ := bind_ok_inv hrow1_blk
  obtain ⟨prev_sub, hprev_sub, hprev_sub_v⟩ := sub0_eq row.reopen.prev_max 1#u64
  rw [hprev_sub, bind_ok] at hiss1_blk
  obtain ⟨prev_last, hprev_last, hprev_last_v⟩ := wire_eq prev_sub
  rw [hprev_last, bind_ok, lt32_eq, bind_ok] at hiss1_blk
  have hprev_last_eq : prev_last.val = (row.reopen.prev_max.val - 1) % 4294967296 := by
    rw [hprev_last_v, hprev_sub_v]; rfl
  have hlt_iss1 :
      TcpProtoSpec.lt32 (UInt32.ofNat prev_last.val) (UInt32.ofNat iss1.val) = true := by
    by_cases hlt : TcpProtoSpec.lt32 (UInt32.ofNat prev_last.val) (UInt32.ofNat iss.val) = true
    · rw [ite_eq_left hlt] at hiss1_blk
      rw [← ok_inj hiss1_blk]; exact hlt
    · rw [ite_eq_right hlt] at hiss1_blk
      obtain ⟨wm, hwm, hwmv⟩ := wire_eq row.reopen.prev_max
      rw [hwm, bind_ok] at hiss1_blk
      have hiss1 := ok_inj hiss1_blk
      subst hiss1
      have hiss1_v : (core.num.U32.wrapping_add wm 1#u32).val =
          (row.reopen.prev_max.val + 1) % 4294967296 := by
        rw [core.num.U32.wrapping_add_val_eq, hwmv]
        have h1 : (1#u32 : U32).val = 1 := rfl
        have hsz : UScalar.size UScalarTy.U32 = 4294967296 := by
          rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
        rw [h1, hsz, Nat.mod_add_mod]
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold TcpProtoSpec.Before.lt32
      have hp_lt : prev_last.val < 4294967296 := by
        rw [hprev_last_eq]; exact Nat.mod_lt _ (by decide)
      have hi_lt : (core.num.U32.wrapping_add wm 1#u32).val < 4294967296 := by
        rw [hiss1_v]; exact Nat.mod_lt _ (by decide)
      have hd := UInt32.toNat_sub (UInt32.ofNat (core.num.U32.wrapping_add wm 1#u32).val)
        (UInt32.ofNat prev_last.val)
      rw [UInt32.toNat_ofNat_of_lt' hi_lt, UInt32.toNat_ofNat_of_lt' hp_lt] at hd
      rw [hd, hiss1_v, hprev_last_eq]
      by_cases hz : row.reopen.prev_max.val = 0
      · rw [hz]; decide
      · have hdiff :
            (2 ^ 32 - (row.reopen.prev_max.val - 1) % 4294967296 +
              (row.reopen.prev_max.val + 1) % 4294967296) % 2 ^ 32 = 2 := by
          omega
        rw [hdiff]; decide
  have hrow1_iss : UInt32.ofNat row1.send.iss.val = UInt32.ofNat iss1.val := by
    obtain ⟨seated, hrow1, stamp⟩ := bind_ok_inv hrow1
    rw [← ok_inj stamp]
    change UInt32.ofNat seated.send.iss.val = UInt32.ofNat iss1.val
    obtain ⟨st, _, hst, rfl, -⟩ := ((TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp hrow1).shape
    change UInt32.ofNat st.val = UInt32.ofNat iss1.val
    have hst_v := add_ok_val hst
    have hcy : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hfr : (core.convert.num.FromU64U32.from iss1).val = iss1.val :=
      core.convert.num.FromU64U32.from_val_eq iss1
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat', hst_v, hcy, hfr]
    have hi_lt : iss1.val < 4294967296 := by scalar_tac
    omega
  have hrow'_iss : row'.incarnation.send.iss = row1.send.iss := by
    obtain ⟨p, _, h_plan⟩ := bind_ok_inv h_plan
    cases p with
    | Segment pl =>
      dsimp only at h_plan
      by_cases hasText : pl.text > 0#u64
      case' neg =>
        rw [ite_eq_right hasText] at h_plan
      case' pos =>
        rw [ite_eq_left hasText] at h_plan
        obtain ⟨idle, -, h_plan⟩ := bind_ok_inv h_plan
        obtain ⟨rto, -, h_plan⟩ := bind_ok_inv h_plan
        by_cases idleDue : idle > rto
        case' neg =>
          rw [ite_eq_right idleDue] at h_plan
        case' pos =>
          rw [ite_eq_left idleDue] at h_plan
          obtain ⟨⟨again, restarted⟩, restartRun, h_plan⟩ := bind_ok_inv h_plan
          simp only [uncurry_apply_pair] at h_plan
          have keptIss := restart_after_idle_preserves_iss iR iM eR eM row1 restarted now again restartRun
          by_cases retry : again = true
          case' neg =>
            rw [ite_eq_right retry] at h_plan
            refine Eq.trans ?_ keptIss
          case' pos =>
            rw [ite_eq_left retry] at h_plan
            rw [← (Prod.mk.inj (Prod.mk.inj (ok_inj h_plan)).2).1]
            exact keptIss
      all_goals
        split at h_plan
        · simp only [lift, bind_ok] at h_plan
          split at h_plan
          · obtain ⟨⟨allow, row2⟩, hchk, h_plan⟩ := bind_ok_inv h_plan
            simp only [uncurry_apply_pair] at h_plan
            have h2_iss := retransmission_allowed_preserves_iss iR iM eR eM _ row2 _ now allow hchk
            split at h_plan
            · obtain ⟨o, _, h_plan⟩ := bind_ok_inv h_plan
              cases o with
              | none =>
                have hpr := Prod.mk.inj (ok_inj h_plan)
                have hpr2 := Prod.mk.inj hpr.2
                rw [← hpr2.1]; exact h2_iss
              | some b1 =>
                have hpr := Prod.mk.inj (ok_inj h_plan)
                have hpr2 := Prod.mk.inj hpr.2
                rw [← hpr2.1]; exact h2_iss
            · obtain ⟨_, -, h_plan⟩ := bind_ok_inv h_plan
              obtain ⟨_, -, h_plan⟩ := bind_ok_inv h_plan
              obtain ⟨ack, -, h_plan⟩ := bind_ok_inv h_plan
              cases ack with
              | none =>
                have hpr := Prod.mk.inj (ok_inj h_plan)
                have hpr2 := Prod.mk.inj hpr.2
                rw [← hpr2.1]; exact h2_iss
              | some ack =>
                obtain ⟨o, -, h_plan⟩ := bind_ok_inv h_plan
                cases o with
                | none =>
                  have hpr := Prod.mk.inj (ok_inj h_plan)
                  have hpr2 := Prod.mk.inj hpr.2
                  rw [← hpr2.1]; exact h2_iss
                | some b1 =>
                  have hpr := Prod.mk.inj (ok_inj h_plan)
                  have hpr2 := Prod.mk.inj hpr.2
                  rw [← hpr2.1]; exact h2_iss
          · obtain ⟨o, _, h_plan⟩ := bind_ok_inv h_plan
            cases o with
            | none =>
              have hpr := Prod.mk.inj (ok_inj h_plan)
              have hpr2 := Prod.mk.inj hpr.2
              rw [← hpr2.1]
            | some b1 =>
              have hpr := Prod.mk.inj (ok_inj h_plan)
              have hpr2 := Prod.mk.inj hpr.2
              rw [← hpr2.1]
        · obtain ⟨o, _, h_plan⟩ := bind_ok_inv h_plan
          cases o with
          | none =>
            have hpr := Prod.mk.inj (ok_inj h_plan)
            have hpr2 := Prod.mk.inj hpr.2
            rw [← hpr2.1]
          | some b1 =>
            have hpr := Prod.mk.inj (ok_inj h_plan)
            have hpr2 := Prod.mk.inj hpr.2
            rw [← hpr2.1]
    | Held =>
      obtain ⟨row2, hrow2, h_plan⟩ := bind_ok_inv h_plan
      have hpr := Prod.mk.inj (ok_inj h_plan)
      have hpr2 := Prod.mk.inj hpr.2
      rw [← hpr2.1]
      exact hold_preserves_iss iR iM eR eM { row1 with owes := false } row2 now hrow2
    | Nothing =>
      have hpr := Prod.mk.inj (ok_inj h_plan)
      have hpr2 := Prod.mk.inj hpr.2
      rw [← hpr2.1]
  have hlt_main :
      TcpProtoSpec.lt32
        (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat row'.incarnation.send.iss.val) = true := by
    rw [hrow'_iss, hrow1_iss, ← hprev_last_eq]
    exact hlt_iss1
  refine ⟨hlt_main, ?_⟩
  intro a old hpos hnxt
  unfold TcpProtoSpec.ReopenIsnOk
  rw [hnxt]
  have hsub_u32 :
      UInt32.ofNat row.reopen.prev_max.val - 1 =
      UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub]
    simp only [UInt32.toNat_ofNat', UInt32.toNat_one]
    omega
  rw [hsub_u32]
  exact hlt_main

/-- SendMSS for the MSS option `mss`, taken at least `MIN_SEND_MSS` (48), or
the default for the network without one (RFC 9293 section 3.7.1 MUST-15;
rfc/tcp/DEVIATIONS.md, "Send MSS floor of 48"). -/
def peerSendMss (n : fictionet_proto_tcp.segment.Network) (mss : Option U16) : Nat :=
  match mss with
  | none => match n with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
  | some m => max m.val 48

/-- This end's MSS for the network. -/
def ownMss (n : fictionet_proto_tcp.segment.Network) : Nat :=
  match n with | .V4 _ _ => conn.MSS_V4.val | .V6 _ _ => conn.MSS_V6.val

/-- RFC 9293 section 3.7.1 (`Conn::send_mss_for`): Eff.snd.MSS =
min(SendMSS + 20, MMS_S) - TCPhdrsize, with SendMSS the MSS option or the
default for the network (MUST-15), MMS_S this end's MSS plus twenty capped by
the path MSS, and the twelve octets of the Timestamps option counted when this
end offers Timestamps and the segment carries them. -/
theorem send_mss_for_val {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v) :
    v.val = min (min (peerSendMss c.incarnation.ends.network mss) c.incarnation.agreed.receive_mss.val)
        c.incarnation.send_cold.path_mss.val - (if connSynTimestampOffer c && b then 12 else 0) := by
  have value := TcpEffect.send_mss_for_val iR iM eR eM c mss b v h
  rw [TcpEffect.sendMssOptions_val] at value
  have peer :
      (TcpEffect.sendMssPeer c.incarnation.ends.network mss).val =
        peerSendMss c.incarnation.ends.network mss := by
    rw [TcpEffect.sendMssPeer_val]
    cases mss <;> cases c.incarnation.ends.network <;>
      simp [peerSendMss, conn.DEFAULT_MSS_V4_val, conn.DEFAULT_MSS_V6_val]
  rw [peer] at value
  exact value

/-- What `Conn::agree` sets: the send MSS `send_mss_for` gives on the row it
starts from, and the Timestamps agreement (on only when this end offers them
and the segment carries them, with TS.Recent from the segment). -/
theorem agree_parts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (mss : Option U16) (window_scale : Option U8)
    (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (c' : conn.Conn B E)
    (hagree : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift = ok c') :
    arrive.Conn.send_mss_for iR iM eR eM c mss stamps.isSome = ok c'.incarnation.agreed.send_mss ∧
    (connSynTimestampOffer c = false → c'.incarnation.agreed.stamps = .Off ∧ c'.incarnation.ts_recent = c.incarnation.ts_recent) ∧
    (connSynTimestampOffer c = true →
      (stamps = none → c'.incarnation.agreed.stamps = .Off) ∧
      (∀ tv te, stamps = some (tv, te) →
        c'.incarnation.agreed.stamps = .On ∧ c'.incarnation.ts_recent = tv ∧
        c'.incarnation.karn = c.incarnation.karn)) := by
  unfold arrive.Conn.agree at hagree
  obtain ⟨rmss, hrmss, hagree⟩ := bind_ok_inv hagree
  rw [TcpEffect.receive_mss_eq] at hrmss
  obtain rfl := ok_inj hrmss
  obtain ⟨⟨i, i1, s⟩, -, hagree⟩ := bind_ok_inv hagree
  simp only [uncurry_apply_pair] at hagree
  have hOffer : conn.Conn.syn_timestamp_offer iR iM eR eM
      { c with
        incarnation.agreed := { c.incarnation.agreed with
          receive_mss := c.incarnation.agreed.receive_mss
          send_shift := i
          receive_shift := i1
          scaling := s } } = ok (connSynTimestampOffer c) :=
    syn_timestamp_offer_readback iR iM eR eM _
  rw [hOffer, bind_ok] at hagree
  obtain ⟨⟨i2, s1, rc, stamps1⟩, hst_res, hagree⟩ := bind_ok_inv hagree
  simp only [uncurry_apply_pair] at hagree
  obtain ⟨b, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨s2, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨i3, hi3, hagree⟩ := bind_ok_inv hagree
  obtain ⟨b2, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨repair, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨⟨s3, b3⟩, -, hagree⟩ := bind_ok_inv hagree
  simp only [uncurry_apply_pair] at hagree
  obtain ⟨b4, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨cgn, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨cg1, -, hagree⟩ := bind_ok_inv hagree
  obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM _
  rw [hmask] at hagree
  obtain rfl := ok_inj hagree
  have hst1 : core.option.Option.is_some stamps1 = stamps.isSome := by
    split at hst_res
    · split at hst_res
      · obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
        rfl
      · obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
        rfl
    · obtain ⟨-, -, -, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
      rfl
  rw [hst1] at hi3
  refine ⟨?_, ?_, ?_⟩
  · rw [TcpEffect.send_mss_for_eq] at hi3 ⊢
    exact hi3
  · intro hoff
    rw [hoff] at hst_res
    simp only [Bool.false_eq_true, ↓reduceIte] at hst_res
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
    exact ⟨rfl, rfl⟩
  · intro hon
    rw [hon] at hst_res
    simp only [↓reduceIte] at hst_res
    refine ⟨fun hst => ?_, fun tv te hst => ?_⟩
    · rw [hst] at hst_res
      obtain ⟨-, rfl, -, -⟩ := Prod.mk.inj (ok_inj hst_res)
      rfl
    · rw [hst] at hst_res
      obtain ⟨rfl, rfl, -, rfl⟩ := Prod.mk.inj (ok_inj hst_res)
      exact ⟨rfl, rfl, rfl⟩

private theorem agree_timestamps_negotiation {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (mss : Option U16) (window_scale : Option U8)
    (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (c' : conn.Conn B E)
    (hagree : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift = ok c') :
    (connSynTimestampOffer c = false →
      c'.incarnation.agreed.stamps = .Off ∧ c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      c'.incarnation.agreed.send_mss.val = min (min
        (match mss with
          | none => match c.incarnation.ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
          | some m => max m.val 48)
        c.incarnation.agreed.receive_mss.val)
        c.incarnation.send_cold.path_mss.val) ∧
    (connSynTimestampOffer c = true →
      (stamps = none → c'.incarnation.agreed.stamps = .Off) ∧
      (∀ tv te, stamps = some (tv, te) →
        c'.incarnation.agreed.stamps = .On ∧ c'.incarnation.ts_recent = tv ∧
        c'.incarnation.karn = c.incarnation.karn ∧
        c'.incarnation.agreed.send_mss.val = min (min
          (match mss with
            | none => match c.incarnation.ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
            | some m => max m.val 48)
          c.incarnation.agreed.receive_mss.val)
          c.incarnation.send_cold.path_mss.val - 12)) := by
  obtain ⟨hmss, hoffp, honp⟩ := agree_parts iR iM eR eM c mss window_scale stamps sack_permitted
    offered_shift c' hagree
  have hv := send_mss_for_val iR iM eR eM c mss stamps.isSome _ hmss
  constructor
  · intro hoff
    obtain ⟨h1, h2⟩ := hoffp hoff
    refine ⟨h1, h2, ?_⟩
    simp only [hoff, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hv
    rw [hv]; cases mss <;> rfl
  · intro hon
    obtain ⟨h1, h2⟩ := honp hon
    refine ⟨h1, fun tv te hst => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h2 tv te hst
    refine ⟨g1, g2, g3, ?_⟩
    simp only [hon, hst, Option.isSome_some, Bool.and_self, ↓reduceIte] at hv
    rw [hv]; cases mss <;> rfl

/-- Combined challenge-ACK, TIME-WAIT hand-off, and reopen ISN floor theorem
(`challenge_ack_and_tw_reopen_rfc`): summarizes RFC 5961 §7 challenge-ACK rate
limiting, RFC 6191 §2 TIME-WAIT SYN reuse acceptance (`may_hand_off_time_wait`),
and RFC 9293 §3.6.1 MAY-2 condition (1) `plan_row` inherited send floor. -/
theorem challenge_ack_and_tw_reopen_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_chal row row' : conn.Conn B E)
    (seg : arrive.Seg) (offers : Bool) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (okFlags : U8)
    (h_chal : conn.Conn.owe_challenge_ack iR iM eR eM c = ok c_chal)
    (h_unsent : user.Conn.syn_unsent iR iM eR eM row = ok true)
    (h_ftw : row.reopen.from_tw = true)
    (h_plan : plan_row iR iM eR eM row key built now = ok (okFlags, row', built')) :
    (let paced : Bool :=
        decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
          c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)
      let rollover : Bool :=
        decide (c.incarnation.challenge.count = 0#u32) ||
          decide (c.settings.challenge_interval_ms.val ≤ c.now.val - c.incarnation.challenge.window_ms.val)
      let effCount : Nat := if rollover then 0 else c.incarnation.challenge.count.val
      (paced = true → c_chal = c) ∧
      (paced = false →
        c_chal.incarnation.recv_cold.invalid_ack_at = c.now ∧
        (effCount < c.settings.challenge_limit.val →
          c_chal.incarnation.ack_owed = true ∧ c_chal.incarnation.challenge.count.val = effCount + 1) ∧
        (c.settings.challenge_limit.val ≤ effCount →
          c_chal.incarnation.ack_owed = c.incarnation.ack_owed ∧ c_chal.incarnation.challenge.count.val = effCount))) ∧
    (arrive.Conn.may_hand_off_time_wait iR iM eR eM c seg offers =
      ok (!(match c.incarnation.ends.network with
            | .V4 _ _ => false
            | .V6 _ peer => decide (peer.val >>> 32 = 65535)) &&
          ((match c.incarnation.state with | .TimeWait => !c.orphaned | _ => false) &&
          (!c.incarnation.ack_owed && decide (c.incarnation.timers.ack = seq.FAR)) &&
          decide (c.recv_buffer.len = 0#usize) &&
  decide (c.send_buffer.len = 0#usize) &&
  decide (c.early.len = 0#usize) &&
  decide (c.sacked.len = 0#usize) &&
          decide (c.incarnation.send.max.val < seq.LIMIT.val - 8589934592) &&
          ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).ack &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
            !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin) &&
          (let seqGt := TcpProtoSpec.lt32
              (UInt32.ofNat (c.incarnation.recv.next.val % 4294967296) - 1)
              (UInt32.ofNat seg.seq.val)
            if offers then
              match seg.stamps with
              | none => seqGt
              | some (tsval, _) =>
                !(match c.incarnation.agreed.stamps with | .On => true | .Off => false) ||
                  TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat tsval.val) ||
                  (decide (tsval = c.incarnation.ts_recent) && seqGt)
            else seqGt)))) ∧
    (TcpProtoSpec.lt32
      (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
      (UInt32.ofNat row'.incarnation.send.iss.val) = true ∧
      ∀ (a : TcpProtoSpec.Agreed) (old : List TcpProtoSpec.Event),
        1 ≤ row.reopen.prev_max.val →
        (TcpProtoSpec.sndState a old).nxt = UInt32.ofNat row.reopen.prev_max.val →
        TcpProtoSpec.ReopenIsnOk a old (UInt32.ofNat row'.incarnation.send.iss.val)) := by
  have hc := owe_challenge_ack_rfc iR iM eR eM c c_chal h_chal
  have hp := plan_row_reopen_isn_rfc iR iM eR eM row row' key built built' now okFlags h_unsent h_ftw h_plan
  exact ⟨⟨hc.1, fun hnp => let h := hc.2.1 hnp; ⟨h.1, h.2.2.1, h.2.2.2⟩⟩,
    may_hand_off_time_wait_rfc iR iM eR eM c seg offers, hp⟩

/-! ## Decision 4: TCP Timestamps toggle & negotiation (RFC 7323 §3.2)

RFC 7323 §3.2:
> A TCP may send the Timestamps option (TSopt) in an initial <SYN> segment (i.e., a
> segment containing a SYN bit and no ACK bit). Once a TSopt has been sent or received in
> a non-<RST> segment, it MUST be sent in all segments.

RFC 7323 §3.2 (passive open):
> If the receiving TCP does not wish to use Timestamps, it MUST NOT send a TSopt in its
> <SYN,ACK>.

All layer theorems quantify universally over `c : conn.Conn B` (covering both
`c.settings.offer_timestamps = false` and `c.settings.offer_timestamps = true`). This theorem directly pins
the toggle (`Conn::set_timestamps`), active `<SYN>` option emission (`Conn::options`), and
option negotiation + MSS adjustment (`Conn::agree`) for BOTH `offer_timestamps = false`
(default, matching `smoltcp` 0.14 with full 1,460 B IPv4 MSS) and `offer_timestamps = true`
(full RFC 7323 Timestamps & PAWS with 12-octet option deduction). -/

theorem timestamps_toggle_and_negotiation_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (enabled : Bool)
    (mss : Option U16) (window_scale : Option U8)
    (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (c' : conn.Conn B E)
    (hagree : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift = ok c') :
    ((c.incarnation.state = .Closed ∨ c.incarnation.state = .Listen ∨ (c.incarnation.state = .SynSent ∧ c.incarnation.send.max = c.incarnation.send.iss)) →
      conn.Conn.set_timestamps iR iM eR eM c enabled = ok { c with settings.offer_timestamps := enabled }) ∧
    (c.incarnation.agreed.stamps = .Off →
      ∃ opts, output.Conn.options iR iM eR eM c arrive.SYN false = ok opts ∧
        (connSynTimestampOffer c = false → opts.timestamps = none) ∧
        (connSynTimestampOffer c = true →
          ∃ w, conn.Conn.tx_tsval iR iM eR eM c = ok w ∧
            opts.timestamps = some { value := w, echo := 0#u32 })) ∧
    (connSynTimestampOffer c = false →
      c'.incarnation.agreed.stamps = .Off ∧ c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      c'.incarnation.agreed.send_mss.val = min (min
        (match mss with
          | none => match c.incarnation.ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
          | some m => max m.val 48)
        c.incarnation.agreed.receive_mss.val)
        c.incarnation.send_cold.path_mss.val) ∧
    (connSynTimestampOffer c = true →
      (stamps = none → c'.incarnation.agreed.stamps = .Off) ∧
      (∀ tv te, stamps = some (tv, te) →
        c'.incarnation.agreed.stamps = .On ∧ c'.incarnation.ts_recent = tv ∧
        c'.incarnation.karn = c.incarnation.karn ∧
        c'.incarnation.agreed.send_mss.val = min (min
          (match mss with
            | none => match c.incarnation.ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4.val | .V6 _ _ => conn.DEFAULT_MSS_V6.val
            | some m => max m.val 48)
          c.incarnation.agreed.receive_mss.val)
          c.incarnation.send_cold.path_mss.val - 12)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro idle
    rw [TcpLayerUser.set_timestamps_readback]
    have hClosed : TcpLayerUser.connSynOfferUnsettled c = false := by
      rcases idle with h | h | ⟨h, hm⟩
      · simp [TcpLayerUser.connSynOfferUnsettled, conn.Conn.state, h]
      · simp [TcpLayerUser.connSynOfferUnsettled, conn.Conn.state, h]
      · simp [TcpLayerUser.connSynOfferUnsettled, conn.Conn.state, conn.Conn.send, h, hm]
    simp only [hClosed, Bool.false_eq_true, ↓reduceIte]
  · intro hoff
    have hsyn : ((arrive.SYN &&& arrive.SYN) != 0#u8) = true := by rw [arrive.SYN_eq]; decide
    have hsynOnly : TcpEffect.optionsSynOnly arrive.SYN = true := by
      unfold TcpEffect.optionsSynOnly; rw [arrive.SYN_eq, arrive.ACK_eq]; decide
    have hstOff : TcpEffect.optionsStampsOn c = false := by
      unfold TcpEffect.optionsStampsOn; rw [hoff]
    have htsEcho : TcpEffect.optionsTsEcho c arrive.SYN = 0#u32 := by
      simp [TcpEffect.optionsTsEcho, hsynOnly]
    have hoffer := syn_timestamp_offer_readback iR iM eR eM c
    by_cases hco : connSynTimestampOffer c = true
    · obtain ⟨w, hw⟩ : ∃ w, conn.Conn.tx_tsval iR iM eR eM c = ok w := by
        rewrite [conn.Conn.tx_tsval_eq, TcpEffect.wire_eq]; simp
      have hbase : TcpEffect.OptionsBase iR iM eR eM c arrive.SYN
          { TcpEffect.optionsAbsent with timestamps := some { value := w, echo := 0#u32 } } := by
        rw [← htsEcho]
        exact .with_timestamps hoffer (by simp [hstOff, hsynOnly, hco]) hw
      exact ⟨_, (TcpEffect.options_effect iR iM eR eM c arrive.SYN false _).mpr (.syn hsyn hbase),
        fun hf => absurd hco (by rw [hf]; decide), fun _ => ⟨w, hw, rfl⟩⟩
    · have hcof : connSynTimestampOffer c = false := Bool.eq_false_iff.mpr hco
      have hbase : TcpEffect.OptionsBase iR iM eR eM c arrive.SYN TcpEffect.optionsAbsent :=
        .no_timestamps hoffer (by simp [hstOff, hsynOnly, hcof])
      exact ⟨_, (TcpEffect.options_effect iR iM eR eM c arrive.SYN false _).mpr (.syn hsyn hbase),
        fun _ => rfl, fun ht => absurd ht (by rw [hcof]; decide)⟩
  · exact agree_timestamps_negotiation iR iM eR eM c mss window_scale stamps sack_permitted offered_shift c' hagree

#print axioms timeWaitSynFresh_eq_honor
end TcpLayerTier1
