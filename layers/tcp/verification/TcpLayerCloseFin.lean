import TcpLayerSegmentFin
import TcpLayerTopCloseSpec

/-! # An accepted CLOSE queues a FIN, against `rfc/tcp`

RFC 9293 section 3.10.4:

     SYN-RECEIVED STATE

     *  If no SENDs have been issued and there is no pending data to send,
        then form a FIN segment and send it, and enter FIN-WAIT-1 state;
        otherwise, queue for processing after entering ESTABLISHED state.

     ESTABLISHED STATE

     *  Queue this until all preceding SENDs have been segmentized, then
        form a FIN segment and send it.  In any case, enter FIN-WAIT-1
        state.

     CLOSE-WAIT STATE

     *  Queue this request until all preceding SENDs have been
        segmentized; then send a FIN segment, enter LAST-ACK state.

`TcpLayerUser.calls_rfc` covers the CLOSEs the row refuses. This file covers
the ones it takes:

* `close_rfc`: a CLOSE the row takes in SYN-RECEIVED, ESTABLISHED or
  CLOSE-WAIT is one `rfc/tcp`'s `UserCallsStateOk` allows (a live
  connection, not closing); after it the row's FIN is queued, so the row
  reads against the log with the CLOSE exactly as `calls_rfc`,
  `send_after_close_rfc` and `fin_after_close_rfc` take it (the FIN is
  queued or sent exactly when the log has a CLOSE); the queued text and
  the send positions are kept, so the FIN goes after every octet queued
  before the CLOSE; and the state is the one the RFC names.
* `fin_queued_goes`: a row whose FIN is queued, in a synchronized state,
  with every queued octet sent, sends the FIN on its next pull: the plan is
  a segment at SND.NXT with the FIN bit and no text. With
  `TcpLayerSegmentFin.segment_fin_rfc` (a FIN goes only after every queued
  octet) this is "form a FIN segment and send it" once all preceding SENDs
  have been segmentized. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCloseFin

open TcpLayerArrive (ok_inj bind_ok_inv)

/-- The live connection of an endpoint log: OPENed (or reopened from
TIME-WAIT) and not ended (`TcpProtoSpec.connectionLive`). -/
local notation "LIVE " a:max tr:max =>
  (TcpProtoSpec.connectionLive a tr = true)

section close
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- RFC 9293 section 3.10.4 as `rfc/tcp` states it: a CLOSE the row takes in
SYN-RECEIVED, ESTABLISHED or CLOSE-WAIT is serviced where `UserCallsStateOk`
allows it (a live connection that is not closing), queues the FIN (the row's
FIN is `Queued`, so that, with the CLOSE entered in the log, the row's FIN
is queued or sent exactly when the log has a CLOSE), keeps the queued text
and the send positions (the FIN goes after them), and enters FIN-WAIT-1 from
ESTABLISHED, FIN-WAIT-1 from SYN-RECEIVED when nothing is queued and
SYN-RECEIVED otherwise ("queue for processing after entering ESTABLISHED
state"), and stays in CLOSE-WAIT until the FIN goes.

The row is read against the log as `TcpLayerUser.calls_rfc` reads it: a
row that is neither CLOSED nor LISTEN holds a live connection, not
listening (`heldR`), and a CLOSE in the log means the row's FIN is queued
or sent (`closeR`). -/
theorem close_rfc {M : Type} (c c' : conn.Conn B E) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry M)) (t : Nat)
    (hs : c.incarnation.state = conn.State.SynReceived ∨ c.incarnation.state = conn.State.Established ∨
      c.incarnation.state = conn.State.CloseWait)
    (prior : TcpProtoSpec.UserCallsStateOk a tr)
    (heldR : c.incarnation.state ≠ conn.State.Closed → c.incarnation.state ≠ conn.State.Listen →
      LIVE a tr ∧ TcpProtoSpec.listening tr = false)
    (closeR : List.any tr TcpProtoSpec.Entry.closeCall = true → c.incarnation.send.fin ≠ conn.Fin.None)
    (hclose : user.Conn.close iR iM eR eM c = ok (core.result.Result.Ok (), c')) :
    TcpProtoSpec.UserCallsStateOk a (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close]) ∧
    c'.incarnation.send.fin = conn.Fin.Queued ∧
    (List.any (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close])
        TcpProtoSpec.Entry.closeCall = true ↔ c'.incarnation.send.fin ≠ conn.Fin.None) ∧
    c'.send_buffer = c.send_buffer ∧ c'.incarnation.send.una = c.incarnation.send.una ∧ c'.incarnation.send.next = c.incarnation.send.next ∧
    c'.incarnation.send.max = c.incarnation.send.max ∧
    (c.incarnation.state = conn.State.Established → c'.incarnation.state = conn.State.FinWait1) ∧
    (c.incarnation.state = conn.State.CloseWait → c'.incarnation.state = conn.State.CloseWait) ∧
    (c.incarnation.state = conn.State.SynReceived → c'.incarnation.state = conn.State.SynReceived) := by
  have hnc : c.incarnation.state ≠ conn.State.Closed := by rcases hs with h | h | h <;> rw [h] <;> simp
  have hnl : c.incarnation.state ≠ conn.State.Listen := by rcases hs with h | h | h <;> rw [h] <;> simp
  unfold user.Conn.close at hclose
  simp only [TcpLayerTopCloseSpec.close_finish_spec] at hclose
  obtain ⟨o, ho, hclose⟩ := bind_ok_inv hclose
  -- A CLOSE taken was not refused: no FIN was queued or sent before it.
  have hnone : c.incarnation.send.fin = conn.Fin.None := by
    cases hf : c.incarnation.send.fin with
    | None => rfl
    | Queued =>
      unfold user.Conn.close_refusal at ho
      simp [hf] at ho
      subst ho; simp at hclose
    | Sent _ =>
      unfold user.Conn.close_refusal at ho
      simp [hf] at ho
      subst ho; simp at hclose
  have hon : o = none := by
    unfold user.Conn.close_refusal at ho
    rcases hs with h | h | h <;> simp [hnone, h] at ho <;> exact ho.symm
  subst hon
  have hncl : List.any tr TcpProtoSpec.Entry.closeCall = false := by
    cases hc : List.any tr TcpProtoSpec.Entry.closeCall
    · rfl
    · exact absurd hnone (closeR hc)
  have hcall : TcpProtoSpec.UserCallsStateOk a
      (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close]) := by
    unfold TcpProtoSpec.UserCallsStateOk
    rw [TcpLayerUser.forall_snoc]
    refine ⟨prior, ?_⟩
    simp only
    refine ⟨(heldR hnc hnl).1, ?_⟩
    rw [hncl]; simp
  have hany : List.any (tr ++ [TcpProtoSpec.Entry.user t TcpProtoSpec.UserCall.close])
      TcpProtoSpec.Entry.closeCall = true := by
    simp [TcpProtoSpec.Entry.closeCall]
  simp only at hclose
  rcases hs with h | h | h
  · rw [h] at hclose
    simp only [bind_ok] at hclose
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
    refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, by simp [h], by simp [h],
      fun _ => rfl⟩
  · rw [h] at hclose
    simp only at hclose
    obtain ⟨self1, hself1, hclose⟩ := bind_ok_inv hclose
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
    obtain ⟨b, _, hself1⟩ := bind_ok_inv hself1
    cases b with
    | true =>
      simp only [↓reduceIte] at hself1
      unfold alive.Conn.arm_idle at hself1
      simp only at hself1
      obtain ⟨⟨s, _⟩, hs1, hself1⟩ := bind_ok_inv hself1
      have hs1' : s = conn.State.FinWait1 := (Prod.mk.inj (ok_inj hs1)).1.symm
      subst hs1'
      obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
      obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
      obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
      obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
      obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
      obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1
      have hself1' := ok_inj hself1
      subst hself1'
      refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, fun _ => rfl, by simp [h],
        by simp [h]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hself1
      obtain rfl := ok_inj hself1
      refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, fun _ => rfl, by simp [h],
        by simp [h]⟩
  · rw [h] at hclose
    simp only [bind_ok] at hclose
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hclose)
    refine ⟨hcall, rfl, by simp [hany], rfl, rfl, rfl, rfl, by simp [h], fun _ => rfl,
      by simp [h]⟩

/-- RFC 9293 section 3.10.4, "then form a FIN segment and send it": a row in
a synchronized state (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT,
CLOSING or LAST-ACK) whose FIN is queued and whose queued octets are all
sent (SND.NXT is past them) sends the FIN on its next pull: the plan is a
segment at SND.NXT with no text and the FIN bit. The pull is not one held
for another segment: the SYN,ACK not yet sent (SND.NXT = ISS), a fast
retransmit owed, a segment sent again at once after a smaller path MTU
(`Conn::plan_path_retry`, the immediate retransmission of RFC 1191 section
6.4 that Linux makes in `tcp_simple_retransmit`), or the ECN timer hold;
nor, in fast recovery, one whose round is spent or keeps its budget for a
partial-ACK repair (RFC 5681 section 4.3, RFC 6582 section 3.2 step 3). -/
theorem fin_queued_goes (c : conn.Conn B E)
    (hst : c.incarnation.state ≠ conn.State.Closed ∧ c.incarnation.state ≠ conn.State.Listen ∧
      c.incarnation.state ≠ conn.State.SynSent ∧ c.incarnation.state ≠ conn.State.SynReceived ∧
      c.incarnation.state ≠ conn.State.TimeWait)
    (hfin : c.incarnation.send.fin = conn.Fin.Queued)
    (hsent : c.incarnation.send.una.val + c.send_buffer.len.val ≤ c.incarnation.send.next.val)
    (hiss : c.incarnation.send.next ≠ c.incarnation.send.iss)
    (hres : c.incarnation.resend = conn.Resend.No)
    (hretry : c.flight.retry_end = 0#u64 ∨ output.Conn.plan_path_retry iR iM eR eM c = ok none)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (he : c.ecn.timer_hold = false)
    (hbud : c.incarnation.congestion.recovery ≠ congestion.Recovery.Fast ∨
      (c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
        ¬ (c.incarnation.congestion.repair = congestion.Repair.Partial ∧
          c.incarnation.send_cold.ep_partial = conn.PartialAck.Seen))) :
    ∃ pl : output.Plan, output.Conn.plan iR iM eR eM c = ok (.Segment pl) ∧
      pl.flags.val.testBit 0 = true ∧ pl.seq = c.incarnation.send.next ∧ pl.text.val = 0 := by
  have hu_any : ∀ X : conn.Conn B E, X.incarnation.send = c.incarnation.send →
      X.send_buffer = c.send_buffer → conn.Conn.unsent iR iM eR eM X = ok 0#u64 := by
    intro X hX buffer
    unfold conn.Conn.unsent
    obtain ⟨s1, hs1, hs1v⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec X.incarnation.send.next X.incarnation.send.una)
    rw [hs1]; simp only [bind_ok, lift]
    obtain ⟨s2, hs2, hs2v⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.sub0_spec (UScalar.cast .U64 X.send_buffer.len) s1)
    rw [hs2]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hs2v, TcpLayerArrive.cast_usize_u64, hs1v, hX, buffer]; simp; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := hst
  have hdm_cold : ∀ X : conn.Conn B E, ∃ dm, output.Conn.data_mss_cold iR iM eR eM X = ok dm := by
    intro X
    have hcap : ∃ blk : Usize, output.Conn.sack_blocks_cap iR iM eR eM X true = ok blk ∧ blk.val ≤ 4 := by
      unfold output.Conn.sack_blocks_cap
      cases hsk : X.incarnation.agreed.sack
      · simp only [bind_ok, not_false_eq_true, Bool.true_or, ↓reduceIte]; exact ⟨0#usize, rfl, by decide⟩
      · simp only [bind_ok, not_true_eq_false, Bool.false_or]
        by_cases he0 : X.early.len = 0#usize
        · simp only [he0, decide_true, ↓reduceIte]; exact ⟨0#usize, rfl, by decide⟩
        · simp only [he0, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          cases hst_x : X.incarnation.agreed.stamps <;>
            (simp only [bind_ok, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
             by_cases hm0 : X.incarnation.agreed.send_mss = 0#u64
             · simp only [hm0, decide_true, Bool.true_and, ↓reduceIte]
               split <;> (simp only [bind_ok]; exact ⟨0#usize, rfl, by decide⟩)
             · simp only [hm0, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
               have hmpos : 1 ≤ X.incarnation.agreed.send_mss.val := by
                 by_contra hz; apply hm0; apply UScalar.eq_of_val_eq; show X.incarnation.agreed.send_mss.val = 0; omega
               obtain ⟨avail, hav, havv⟩ := TcpLayerAcceptable.ok_of_spec
                 (UScalar.sub_spec (x := X.incarnation.agreed.send_mss) (y := 1#u64) (by scalar_tac))
               have hfit : ∃ fit : U64,
                   (if (match X.incarnation.agreed.stamps with | .Off => false | .On => true) = true then avail / 8#u64
                    else if avail >= 12#u64 then do let a4 ← avail - 4#u64; a4 / 8#u64 else ok 0#u64) = ok fit := by
                 rw [hst_x]
                 first
                 | (simp only [↓reduceIte]; obtain ⟨q, hq, -⟩ := UScalar.div_spec avail (y := 8#u64) (by decide); exact ⟨q, hq⟩)
                 | (simp only [Bool.false_eq_true, ↓reduceIte]
                    by_cases h12 : avail >= 12#u64
                    · simp only [h12, ↓reduceIte]
                      obtain ⟨a4, ha4, -⟩ := TcpLayerAcceptable.ok_of_spec
                        (UScalar.sub_spec (x := avail) (y := 4#u64) (by scalar_tac))
                      rw [ha4, bind_ok]
                      obtain ⟨q, hq, -⟩ := UScalar.div_spec a4 (y := 8#u64) (by decide); exact ⟨q, hq⟩
                    · simp only [h12, ↓reduceIte]; exact ⟨0#u64, rfl⟩)
               rw [hst_x] at hfit
               obtain ⟨fit, hfit⟩ := hfit
               simp only [↓reduceIte, Bool.false_eq_true] at hfit
               split
               · rename_i hlt
                 rw [bind_ok, hav, bind_ok, hfit, bind_ok]; simp only [lift, bind_ok]
                 have hlen4 : X.early.len.val ≤ 4 := by
                   first
                   | (have h4 : X.early.len.val < 4 := hlt; omega)
                   | (have h3 : X.early.len.val < 3 := hlt; omega)
                 split
                 · exact ⟨X.early.len, rfl, hlen4⟩
                 · rename_i hge
                   have hfl : fit.val ≤ 4 := by
                     have : ¬ ((UScalar.cast .U64 X.early.len).val < fit.val) := hge
                     rw [TcpLayerArrive.cast_usize_u64] at this
                     omega
                   refine ⟨UScalar.cast .Usize fit, rfl, ?_⟩
                   rw [UScalar.cast_val_eq]; exact le_trans (Nat.mod_le _ _) hfl
               · rw [bind_ok, hav, bind_ok, hfit, bind_ok]; simp only [lift, bind_ok]
                 split
                 · exact ⟨_, rfl, by decide⟩
                 · rename_i hge
                   have hfl : fit.val ≤ 4 := by
                     have : ¬ ((UScalar.cast .U64 _).val < fit.val) := hge
                     rw [TcpLayerArrive.cast_usize_u64] at this
                     have : (4#usize).val = 4 := rfl; have : (3#usize).val = 3 := rfl; omega
                   refine ⟨UScalar.cast .Usize fit, rfl, ?_⟩
                   rw [UScalar.cast_val_eq]; exact le_trans (Nat.mod_le _ _) hfl)
    unfold output.Conn.data_mss_cold
    obtain ⟨blk, hblk, hblkle⟩ := hcap
    rw [hblk, bind_ok]; simp only [lift, bind_ok]
    by_cases hb0 : UScalar.cast .U64 blk = 0#u64
    · simp only [hb0, ↓reduceIte]; exact ⟨X.incarnation.agreed.send_mss, rfl⟩
    · simp only [hb0, ↓reduceIte]
      have hm_ok : (8#u64).val * (UScalar.cast .U64 blk).val ≤ UScalar.max .U64 := by
        rw [TcpLayerArrive.cast_usize_u64]
        have h32 : (32#u64).val ≤ UScalar.max .U64 := by scalar_tac
        have h32v : (32#u64).val = 32 := rfl; have h8v : (8#u64).val = 8 := rfl
        rw [h8v]; omega
      obtain ⟨m, hm, hmv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.mul_spec (x := 8#u64) (y := UScalar.cast .U64 blk) hm_ok)
      have hm' : (8#u64 : U64) * UScalar.cast .U64 blk = ok m := hm
      cases hst_x : X.incarnation.agreed.stamps
      · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hm']
        have ha_ok : (4#u64).val + m.val ≤ UScalar.max .U64 := by
          rw [hmv, TcpLayerArrive.cast_usize_u64]
          have h36 : (36#u64).val ≤ UScalar.max .U64 := by scalar_tac
          have h36v : (36#u64).val = 36 := rfl; have h8v : (8#u64).val = 8 := rfl; have h4v : (4#u64).val = 4 := rfl
          rw [h8v, h4v]; omega
        obtain ⟨ex, hex, -⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 4#u64) (y := m) ha_ok)
        have hex' : (4#u64 : U64) + m = ok ex := hex
        simp only [hex', bind_ok]
        obtain ⟨z, hz, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec X.incarnation.agreed.send_mss ex)
        exact ⟨z, hz⟩
      · simp only [bind_ok, ↓reduceIte, hm']
        obtain ⟨z, hz, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec X.incarnation.agreed.send_mss m)
        exact ⟨z, hz⟩
  have hts_room : ∀ X : conn.Conn B E, ∃ r, output.Conn.ts_byte_room iR iM eR eM X = ok r := by
    intro X
    unfold output.Conn.ts_byte_room
    cases X.incarnation.agreed.stamps
    · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨seq.FAR, rfl⟩
    · simp only [bind_ok, ↓reduceIte]
      split <;> (simp only [bind_ok]; obtain ⟨r, hr, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec 2147483647#u64 _); exact ⟨r, hr⟩)
  have noLimited : ∀ X : conn.Conn B E, X.incarnation.congestion.mss = c.incarnation.congestion.mss →
      output.Conn.plan_limited_transmit iR iM eR eM X 0#u64 = ok none := by
    intro X hmssEq
    unfold output.Conn.plan_limited_transmit
    obtain ⟨flight, flightRun, _⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.sub0_spec X.incarnation.send.max X.incarnation.send.una)
    rw [flightRun, bind_ok]
    split
    · rfl
    · have minZero (a : U64) : seq.min64 0#u64 a = ok 0#u64 := by
        obtain ⟨zero, hzero, hval⟩ := TcpLayerTopCloseSpec.min64_spec 0#u64 a
        have hz : zero = 0#u64 := UScalar.eq_of_val_eq (by simpa using hval)
        rwa [hz] at hzero
      obtain ⟨mss, mssRun⟩ := hdm_cold X
      obtain ⟨room, roomRun⟩ := hts_room X
      have doubleFits : (2#u64).val * X.incarnation.congestion.mss.val ≤ UScalar.max .U64 := by
        rw [hmssEq]
        have width : UScalar.max .U64 = 2 ^ 64 - 1 := by
          rw [UScalar.max_def]; simp [UScalarTy.numBits]
        rw [width]
        change 2 * c.incarnation.congestion.mss.val ≤ 2 ^ 64 - 1
        omega
      obtain ⟨bonus, bonusRun, _⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.mul_spec (x := 2#u64) (y := X.incarnation.congestion.mss) doubleFits)
      obtain ⟨lim, limRun, _⟩ := TcpLayerTopCloseSpec.min64_spec X.incarnation.send.window
        (core.num.U64.saturating_add X.incarnation.congestion.cwnd bonus)
      obtain ⟨slack, slackRun, _⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.sub0_spec lim flight)
      simp [mssRun, minZero, roomRun, bonusRun, lift, limRun, slackRun]
  have repairsClear (fast : c.incarnation.congestion.recovery = .Fast)
      (repair : (match c.incarnation.congestion.repair with | .Partial => true | .Sack => false) = true)
      (seen : (match c.incarnation.send_cold.ep_partial with | .NotYet => false | .Seen => true) = true) :
      False := by
    rcases hbud with other | ⟨_, notPartial⟩
    · exact other fast
    · apply notPartial
      exact ⟨by cases hr : c.incarnation.congestion.repair <;> simp_all,
        by cases hp : c.incarnation.send_cold.ep_partial <;> simp_all⟩
  have hnew : output.Conn.plan_new iR iM eR eM c =
      ok (.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
    unfold output.Conn.plan_new
    rw [hu_any c rfl rfl]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true]
    choose dmf hdmf using hdm_cold
    choose tsf htsf using hts_room
    cases hk : c.incarnation.keep_alive_owed
    all_goals
      simp only [hk, hfin, output.Conn.fin_goes, lift, bind_ok, Bool.false_eq_true, Bool.true_and,
        Bool.not_false, Bool.not_true, Bool.and_false, Bool.or_true, ↓reduceIte, decide_false,
        bne_iff_ne, ne_eq]
      split
      · rename_i hcold
        unfold output.Conn.plan_new_cold
        simp only [noLimited, bind_ok]
        simp only [lift, bind_ok]
        split
        · rename_i hiw
          unfold output.Conn.plan_new_initial
          simp only [lift, bind_ok]
          split
          · rename_i htx
            unfold output.Conn.plan_new_tx
            cases hrec : c.incarnation.congestion.recovery
            · simp [he, hres, hdmf, htsf, hrec, TcpLayerSegmentOut.ep_holds_new_spec, TcpLayerSegmentOut.ep_repairing_spec, output.Conn.fin_goes, lift]
            · have hlt : ¬ (c.incarnation.send_cold.ep_seg_sent >= c.incarnation.send_cold.ep_seg_budget) := by
                rcases hbud with hne | ⟨hlt, -⟩
                · exact absurd hrec hne
                · show ¬ (c.incarnation.send_cold.ep_seg_budget.val ≤ c.incarnation.send_cold.ep_seg_sent.val); omega
              have hcredit : c.incarnation.send_cold.ep_seg_sent < c.incarnation.send_cold.ep_seg_budget := by
                show c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val
                exact Nat.lt_of_not_ge hlt
              simp [he, hres, hdmf, htsf, hrec, TcpLayerSegmentOut.ep_holds_new_spec, TcpLayerSegmentOut.ep_repairing_spec, TcpLayerSegmentOut.episodeRepairing, hlt, hcredit, output.Conn.fin_goes, lift]
              intro repair seen
              exact (repairsClear hrec repair seen).elim
            · simp [he, hres, hdmf, htsf, hrec, TcpLayerSegmentOut.ep_holds_new_spec, TcpLayerSegmentOut.ep_repairing_spec, output.Conn.fin_goes, lift]
          · unfold output.Conn.plan_new_text
            simp [output.Conn.fin_goes, lift]
        · rename_i hiw
          unfold output.Conn.plan_new_tx
          cases hrec : c.incarnation.congestion.recovery
          · simp [he, hres, hdmf, htsf, hrec, TcpLayerSegmentOut.ep_holds_new_spec, TcpLayerSegmentOut.ep_repairing_spec, output.Conn.fin_goes, lift]
          · have hlt : ¬ (c.incarnation.send_cold.ep_seg_sent >= c.incarnation.send_cold.ep_seg_budget) := by
              rcases hbud with hne | ⟨hlt, -⟩
              · exact absurd hrec hne
              · show ¬ (c.incarnation.send_cold.ep_seg_budget.val ≤ c.incarnation.send_cold.ep_seg_sent.val); omega
            have hcredit : c.incarnation.send_cold.ep_seg_sent < c.incarnation.send_cold.ep_seg_budget := by
              show c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val
              exact Nat.lt_of_not_ge hlt
            simp [he, hres, hdmf, htsf, hrec, TcpLayerSegmentOut.ep_holds_new_spec, TcpLayerSegmentOut.ep_repairing_spec, TcpLayerSegmentOut.episodeRepairing, hlt, hcredit, output.Conn.fin_goes, lift]
            intro repair seen
            exact (repairsClear hrec repair seen).elim
          · simp [he, hres, hdmf, htsf, hrec, TcpLayerSegmentOut.ep_holds_new_spec, TcpLayerSegmentOut.ep_repairing_spec, output.Conn.fin_goes, lift]
      · unfold output.Conn.plan_new_text
        simp [output.Conn.fin_goes, lift]
  have hopen : output.Conn.plan_open iR iM eR eM c =
      ok (.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }) := by
    have hc : ({ c with incarnation := { c.incarnation with resend := conn.Resend.No } } : conn.Conn B E) = c := by
      rw [← hres]
    unfold output.Conn.plan_open
    dsimp only at hc
    simp only [hiss, ↓reduceIte, hres, bind_ok, uncurry_apply_pair, Bool.false_eq_true, hc]
    rcases hretry with h0 | hnone
    · simp [flight.Flight.has_retry, h0, hnew]
    · simp [flight.Flight.has_retry, hnone, hnew]
  refine ⟨{ seq := c.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }, ?_, ?_, rfl, rfl⟩
  · unfold output.Conn.plan
    cases hs : c.incarnation.state <;> simp_all
  · simp [arrive.ACK, arrive.FIN]

end close

end TcpLayerCloseFin

#print axioms TcpLayerCloseFin.close_rfc
#print axioms TcpLayerCloseFin.fin_queued_goes
