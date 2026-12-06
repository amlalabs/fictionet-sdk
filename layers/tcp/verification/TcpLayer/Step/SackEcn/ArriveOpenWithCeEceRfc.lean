import FictionetLayerTcp
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpSegmentRfc
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import Sockets.Spec.Core
import TcpLayer.Lemmas.SackEcn.EarlyFirstHoleSpec
import TcpLayer.Lemmas.SackEcn.FillSackRfc
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveOpenWith
import Library

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerSackEcn

/-- Abstract real-arithmetic `TcpProtoSpec.Cubic.State` view of a `conn.Conn`'s
congestion and CUBIC fields. Written as a local notation so no theorem signature
mentions a package-local definition (required by `#rfc_acceptance`). -/
local notation "cubicState⟦" c "⟧" =>
  ({ cwnd := ((congestion.Congestion.cwnd (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     ssthresh := ((congestion.Congestion.ssthresh (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     smss := ((congestion.Congestion.mss (conn.Incarnation.congestion (conn.Conn.incarnation c))).val : ℝ),
     wMax := ((congestion.Cubic.w_max (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndPrior := ((congestion.Cubic.cwnd_prior (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     cwndEpoch := ((congestion.Cubic.cwnd_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     wEst := ((congestion.Cubic.w_est (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ),
     k := ((congestion.Cubic.k_ms (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     tEpoch := ((congestion.Cubic.t_epoch (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c)))).val : ℝ) / 1000,
     epochActive := congestion.Cubic.epoch_active (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     fastConvergence := congestion.Cubic.fast_convergence (conn.Cc.cubic (conn.Incarnation.cc (conn.Conn.incarnation c))),
     inTimeout := match congestion.Congestion.recovery (conn.Incarnation.congestion (conn.Conn.incarnation c)) with
       | congestion.Recovery.Timeout => true | _ => false } :
    TcpProtoSpec.Cubic.State)

/-- Row `i` of a list of rows of a run table; a place past the list reads as
the empty run. A local notation, so no theorem signature mentions a
package-local definition (required by `#rfc_acceptance`). -/
local notation "row⟦" l ", " i "⟧" =>
  (Option.getD (l[i]?) ({ start := 0#u64, «end» := 0#u64 } : assemble.Run))

/-- RFC 3168 §§6.1.3, 6.1.5: when an acceptable, PAWS-valid, non-RST, non-SYN
segment marked with IP CE (`ce = true`) arrives on an ECN-agreed connection in
`arrive_open_with` (without TIME-WAIT reopen and without being rejected by ACK
validation), a processed ACK sets the ECE obligation. Without ACK, the silent
drop leaves the row unchanged. -/
theorem arrive_open_with_ce_ece_rfc
    {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (now : U64)
    (reply : arrive.Reply)
    (_hno_reopen : arrive.Conn.can_reopen_time_wait iR iM eR eM c seg = ok false)
    (hno_rst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = false)
    (hno_syn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hno_missing_ts : ¬ (c.incarnation.agreed.stamps = .On ∧ seg.stamps = none))
    (hpaws_ok : arrive.Conn.paws_rejects iR iM eR eM c seg = ok false)
    (hacc : ∃ len win, arrive.segment_length seg = ok len ∧
      conn.Conn.receive_window iR iM eR eM c = ok win ∧
      arrive.acceptable c.incarnation.recv.next win seg.seq len = ok true)
    (hack_go : (TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true →
      ∃ c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg decoded.options.sack decoded.options.sack_len = ok (.Go, c2) ∧
        c2.incarnation.agreed.ecn = .On ∧ c2.reopen.from_tw = false)
    (h : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends true now = ok (reply, c')) :
    c.incarnation.agreed.ecn = conn.Ecn.On →
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true → c'.incarnation.ecn.ece_owed = true) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = false → c' = c) := by
  intro hc_ecn
  have hscope : TcpLayerTier1.timeWaitSynScope c seg = false := by
    simp [TcpLayerTier1.timeWaitSynScope, hno_syn]
  have fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM c seg = ok none := by
    simp only [TcpLayerTier1.time_wait_syn_freshness_rfc, hscope, Bool.false_eq_true, ↓reduceIte]
  have hpick : TcpEffect.withOptions c decoded seg true = true := by
    unfold TcpEffect.withOptions TcpEffect.openWithEcnOn
    rw [hc_ecn]
    simp
  obtain ⟨aw, r1, s1, haw, hgw, h⟩ : ∃ (aw : Bool) (r1 : arrive.Reply) (s1 : conn.Conn B E),
      arrive.Conn.crossing_awaited iR iM eR eM c = ok aw ∧
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes decoded.options.sack
        decoded.options.sack_len true = ok (r1, s1) ∧
      (if aw then (do
          let next ← arrive.Conn.crossing_syn_ack iR iM eR eM s1 seg
          ok (r1, next))
        else ok (r1, s1)) = ok (reply, c') := by
    match (TcpEffect.arrive_open_with_effect iR iM eR eM c decoded seg bytes ends true now reply c').mp h with
    | .crossed (crossing := haw) (path := path) (synAck := synAck) .. =>
      match path with
      | .options (general := general) .. =>
        exact ⟨true, _, _, haw, general, by simp only [↓reduceIte, synAck, bind_ok]⟩
      | .plain (pick := pick) .. => rw [hpick] at pick; cases pick
    | .opened (crossing := haw) (path := path) .. =>
      match path with
      | .options (general := general) .. =>
        exact ⟨false, _, _, haw, general, by simp only [Bool.false_eq_true, ↓reduceIte]⟩
      | .plain (pick := pick) .. => rw [hpick] at pick; cases pick
    | .reopened (fresh := fresh') .. => cases Library.ok_inj (fresh.symm.trans fresh')
    | .refused (fresh := fresh') .. => cases Library.ok_inj (fresh.symm.trans fresh')
    | .stale (fresh := fresh') .. => cases Library.ok_inj (fresh.symm.trans fresh')
  suffices core : ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = true → s1.incarnation.ecn.ece_owed = true) ∧
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).ack = false → s1 = c) by
    cases aw
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← (Prod.mk.inj (ok_inj h)).2]; exact core
    · simp only [↓reduceIte] at h
      obtain ⟨fin, hfin, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      refine ⟨fun ack => ?_, fun noAck => ?_⟩
      · rw [crossing_syn_ack_ecn iR iM eR eM _ _ _ hno_syn hfin]; exact core.1 ack
      · rw [core.2 noAck] at hfin
        have awaited := crossing_awaited_true iR iM eR eM c haw
        rw [crossing_syn_ack_unmarked iR iM eR eM c _ (by rw [awaited]; intro e; cases e)] at hfin
        exact (ok_inj hfin).symm
  change arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes decoded.options.sack decoded.options.sack_len true = ok (r1, s1) at hgw
  clear h
  obtain ⟨len, win, hlen, hwin, hacc_ok⟩ := hacc
  have rstBit : arrive.has seg.flags arrive.RST = ok false := by
    rw [TcpLayerHas.has_bit seg.flags arrive.RST 2 (by simp [arrive.RST_eq])]
    exact congrArg ok (hno_rst : seg.flags.val.testBit 2 = false)
  have synBit : arrive.has seg.flags arrive.SYN = ok false := by
    rw [TcpLayerHas.has_bit seg.flags arrive.SYN 1 (by simp [arrive.SYN_eq])]
    exact congrArg ok (hno_syn : seg.flags.val.testBit 1 = false)
  have ackBit : arrive.has seg.flags arrive.ACK = ok (TcpProtoSpec.Flags.ofNat seg.flags.val).ack :=
    TcpLayerHas.has_bit seg.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  have accepted {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c seg r) :
      r.rejected c.incarnation.recv.next = false ∧ r.acceptable = true := by
    have paws : r.paws = false := ok_inj (checks.pawsRejects.symm.trans hpaws_ok)
    obtain rfl : r.length = len := ok_inj (checks.segmentLength.symm.trans hlen)
    obtain rfl : r.window = win := ok_inj (checks.receiveWindow.symm.trans hwin)
    have acc : r.acceptable = true := ok_inj (checks.acceptable.symm.trans hacc_ok)
    refine ⟨?_, acc⟩
    simp only [TcpEffect.OpenReads.rejected, TcpEffect.OpenReads.pawsHit, paws, acc,
      Bool.false_and, Bool.not_true, Bool.false_or]
  have ackFlag {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c seg r) :
      r.ack = (TcpProtoSpec.Flags.ofNat seg.flags.val).ack :=
    ok_inj (checks.readAck.symm.trans ackBit)
  match (TcpEffect.arrive_open_general_with_effect iR iM eR eM c seg bytes decoded.options.sack
    decoded.options.sack_len true r1 s1).mp hgw with
  | .reset (readRst := readRst) .. => rw [rstBit] at readRst; cases ok_inj readRst
  | .stampMissing (on := on) (missing := noStamp) .. => exact absurd ⟨on, noStamp⟩ hno_missing_ts
  | .unacceptable (checks := checks) (rejected := rejected) .. =>
    rw [(accepted checks).1] at rejected; cases rejected
  | .syn (checks := checks) (syn := syn) .. =>
    rw [ok_inj (checks.readSyn.symm.trans synBit)] at syn; cases syn
  | .noAck (checks := checks) (noAck := noAck) .. =>
    refine ⟨fun ack => ?_, fun _ => rfl⟩
    rw [ackFlag checks, ack] at noAck
    cases noAck
  | .beforeSynAck (checks := checks) (ack := ack) (unsent := unsent) .. =>
    obtain ⟨c2, hc2, -, -⟩ := hack_go ((ackFlag checks).symm.trans ack)
    have sent := syn_ack_unsent_false_of_ack_go iR iM eR eM c c2 seg _ _ hc2
    rw [ok_inj (checks.synAckUnsent.symm.trans sent)] at unsent
    cases unsent
  | .stopped (checks := checks) (ack := ack) (ackWith := ackWith) (notGo := notGo) .. =>
    obtain ⟨c2, hc2, -, -⟩ := hack_go ((ackFlag checks).symm.trans ack)
    rw [hc2] at ackWith
    exact absurd (Prod.mk.inj (ok_inj ackWith)).1.symm notGo
  | .go (r := r) (checks := checks) (ack := ack) (ackWith := ackWith) (tail := tail) .. =>
    have ackSet := (ackFlag checks).symm.trans ack
    refine ⟨fun _ => ?_, fun noAck => ?_⟩
    swap
    · rw [noAck] at ackSet; cases ackSet
    obtain ⟨c2, hc2, hc2_ecn, hc2_ftw⟩ := hack_go ackSet
    rw [hc2] at ackWith
    obtain rfl := (Prod.mk.inj (ok_inj ackWith)).2
    match tail with
    | .run (row2 := row2) (row3 := row3) (row4 := row4) (row5 := row5) (heard := heard)
        (stamp := stamp) (mark := mark) (text := text) (owes := owes) .. =>
    have h3 := heard_ecn_eq iR iM eR eM _ _ _ heard
    have h4 : row3.incarnation.agreed = row2.incarnation.agreed ∧ row3.reopen = row2.reopen := by
      match stamp with
      | .noted (note := note) .. => exact (note_timestamp_ecn_eq iR iM eR eM _ _ _ note).2
      | .kept .. => exact ⟨rfl, rfl⟩
    have on3 : row3.incarnation.agreed.ecn = .On := by rw [h4.1, h3.2.1, hc2_ecn]
    have ftw3 : row3.reopen.from_tw = false := by rw [h4.2, h3.2.2, hc2_ftw]
    match mark with
    | .unmarked (skip := skip) .. =>
      rcases skip with off | off | off
      · cases off
      · rw [(accepted checks).2] at off; cases off
      · rw [on3] at off; cases off
    | .marked (refresh := refresh) .. =>
      obtain ⟨_, hm5⟩ := refresh_cold_mask_eq iR iM eR eM _ row4 refresh
      have e6 := arrive_text_ecn_eq iR iM eR eM row4 row5 seg bytes (by rw [hm5]; exact ftw3) text
      have e7 : (TcpEffect.answerOutside r.acceptable row5).incarnation.ecn = row5.incarnation.ecn := by
        unfold TcpEffect.answerOutside
        split
        · rfl
        · cases row5.incarnation.state <;> rfl
      have keep : (TcpEffect.answerOutside r.acceptable row5).incarnation.ecn.ece_owed = true := by
        rw [e7, e6, hm5]
      match owes with
      | .closed .. => exact keep
      | .live .. => split <;> exact keep

end TcpLayerSackEcn
