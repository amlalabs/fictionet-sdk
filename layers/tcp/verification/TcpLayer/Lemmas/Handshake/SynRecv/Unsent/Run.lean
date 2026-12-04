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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Scoreboard

/-! # `arrive_open_general_with` before this end's SYN,ACK has gone (`TcpLayerTopHandshakeSynRecvUnsentRun`)

A SYN-RECEIVED row whose SYN,ACK has not gone yet (SND.MAX = SND.UNA = ISS,
`syn_ack_unsent`) answers a segment as if no SYN of its own existed (RFC 9293
section 3.10.7.4, read with SND.UNA = SND.NXT = 0): Timestamps are not in
force, so neither the missing-TSopt drop nor PAWS runs, and the fifth check
judges SEG.ACK against SND.NXT = 0 (`ack_before_syn_ack`).

`unsent_run` reads a completed run of `arrive_open_general_with` on such a
row, branch by branch in the Rust's order (`UnsentRun`):

* `rst`: an `<RST>`, `arrive_reset` (the second check);
* `outside`: not acceptable and no zero-window allowance: an ACK is owed. A
  SYN,ACK here is not marked as crossing this end's SYN: the mark needs
  ISS < SEG.ACK <= SND.MAX, and SND.MAX = ISS;
* `syn`: a `<SYN>` past the first check, `arrive_open_syn` (the fourth check);
* `noAck`: no `<ACK>`: dropped, the row as it was;
* `ack`: an `<ACK>`: `ack_before_syn_ack`, which answers SEG.ACK = 0 with
  `<SEQ=0><CTL=RST>` and owes an ACK for any other (`ack_before_syn_ack_eq`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvUnsentRun

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg)
open TcpLayerTopDataGeneralOpenBranch (zeroWindowAllow)

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem ite_t {α : Type} {p : Bool} {a b : α} (h : p = true) :
    (if p = true then a else b) = a := by rw [h]; rfl

private theorem ite_f {α : Type} {p : Bool} {a b : α} (h : p = false) :
    (if p = true then a else b) = b := by rw [h]; rfl

private theorem stamps_match_eq (c : conn.Conn B E) (s : conn.Stamps) (b : Bool)
    (h : (match c.agreed.stamps with
          | conn.Stamps.Off => (ok (conn.Stamps.Off, false) : Result (conn.Stamps × Bool))
          | conn.Stamps.On => ok (conn.Stamps.On, true)) = ok (s, b)) :
    s = c.agreed.stamps ∧ b = (match c.agreed.stamps with | .On => true | .Off => false) := by
  cases hst : c.agreed.stamps <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); exact ⟨e.1.symm, by simp [e.2]⟩)

private theorem cond_true_of (acc syn ack urg w0 e1 e2 : Bool) (hna : acc = false)
    (hnz : ((w0 && !syn) && ((e1 && (ack || urg)) || (e2 && ack))) = false) :
    (decide (¬ acc = true) && decide (¬
      ((w0 && decide (¬ syn = true)) && ((e1 && (ack || urg)) || (e2 && ack))) = true)) = true := by
  subst hna
  revert hnz
  cases syn <;> cases ack <;> cases urg <;> cases w0 <;> cases e1 <;> cases e2 <;> decide

private theorem cond_false_of (acc syn ack urg w0 e1 e2 : Bool)
    (hgo : acc = true ∨ ((w0 && !syn) && ((e1 && (ack || urg)) || (e2 && ack))) = true) :
    (decide (¬ acc = true) && decide (¬
      ((w0 && decide (¬ syn = true)) && ((e1 && (ack || urg)) || (e2 && ack))) = true)) = false := by
  revert hgo
  cases acc <;> cases syn <;> cases ack <;> cases urg <;> cases w0 <;> cases e1 <;> cases e2 <;>
    decide

/-- The SYN,ACK has not gone: `syn_ack_unsent` holds. -/
theorem syn_ack_unsent_true (c : conn.Conn B E) (hsr : c.incarnation.state = .SynReceived)
    (hmax : c.incarnation.send.max = c.incarnation.send.iss)
    (huna : c.incarnation.send.una = c.incarnation.send.iss) :
    user.Conn.syn_ack_unsent iR iM eR eM c = ok true := by
  rw [TcpLayerArrive.syn_ack_unsent_spec iR iM eR eM c, hsr]
  simp [hmax, huna]

/-- The fifth check before the SYN,ACK has gone: SEG.ACK = 0 is answered with
`<SEQ=0><CTL=RST>`, the row as it was; any other SEG.ACK owes an ACK. -/
theorem ack_before_syn_ack_eq (c : conn.Conn B E) (ack : U32) :
    arrive.Conn.ack_before_syn_ack iR iM eR eM c ack =
      if ack = 0#u32 then ok (.Reset 0#u32, c)
      else ok (.None, { c with incarnation.ack_owed := true, owes := true }) := by
  unfold arrive.Conn.ack_before_syn_ack
  rfl

/-- How a run of `arrive_open_general_with` on a SYN-RECEIVED row whose
SYN,ACK has not gone ended (see the module comment). The values the first
check uses are named by their own results: `L` (`segment_length`), `W`
(`receive_window`), `isAcc` (`acceptable`), `ls` (SEG.SEQ lifted near
RCV.NXT). -/
inductive UnsentRun (c c' : conn.Conn B E) (sg : arrive.Seg) (reply : arrive.Reply) : Prop where
  | rst
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true)
      (hreply : reply = .None)
      (hrow : arrive.Conn.arrive_reset iR iM eR eM c sg.seq = ok c')
  | outside (L W : U64) (isAcc : Bool) (ls : U64)
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
      (hL : arrive.segment_length sg = ok L)
      (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
      (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc)
      (hls : seq.lift_seq c.recv.next sg.seq = ok ls)
      (hna : isAcc = false) (hnz : zeroWindowAllow c sg W ls = false)
      (hreply : reply = .None)
      (hrow : c' = { c with owes := true, incarnation.ack_owed := true })
  | syn (L W : U64) (isAcc : Bool) (ls : U64)
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
      (hL : arrive.segment_length sg = ok L)
      (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
      (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc)
      (hls : seq.lift_seq c.recv.next sg.seq = ok ls)
      (hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true)
      (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
      (hreply : reply = .None)
      (hrow : arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c')
  | noAck (L W : U64) (isAcc : Bool) (ls : U64)
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
      (hL : arrive.segment_length sg = ok L)
      (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
      (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc)
      (hls : seq.lift_seq c.recv.next sg.seq = ok ls)
      (hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true)
      (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
      (hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = false)
      (hreply : reply = .None)
      (hrow : c' = c)
  | ack (L W : U64) (isAcc : Bool) (ls : U64)
      (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
      (hL : arrive.segment_length sg = ok L)
      (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
      (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc)
      (hls : seq.lift_seq c.recv.next sg.seq = ok ls)
      (hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true)
      (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
      (hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
      (hrun : arrive.Conn.ack_before_syn_ack iR iM eR eM c sg.ack = ok (reply, c'))

/-- A completed run of `arrive_open_general_with` on a SYN-RECEIVED row whose
SYN,ACK has not gone is one of the `UnsentRun` branches. -/
theorem unsent_run (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hsr : c.incarnation.state = .SynReceived)
    (hmax : c.incarnation.send.max = c.incarnation.send.iss)
    (huna : c.incarnation.send.una = c.incarnation.send.iss)
    (hiss : c.incarnation.send.iss.val < 2 ^ 62)
    (hnext : c.incarnation.recv.next.val < 2 ^ 62)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    UnsentRun iR iM eR eM c c' sg reply := by
  by_cases hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true
  · obtain ⟨hrep, hreset⟩ :=
      TcpLayerTopDataGeneralOpenBranch.aogw_rst iR iM eR eM c sg bytes sack sack_len ce reply c' h hr
    exact .rst hr hrep hreset
  have hr' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
  have hunsent := syn_ack_unsent_true iR iM eR eM c hsr hmax huna
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr', hunsent] at h
  simp only [bind_ok] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair, eq_self_iff_true, Bool.not_true, decide_true, not_true_eq_false,
    decide_false, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_true, ↓reduceIte] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat'
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW
  by_cases hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true
  · have hcond := cond_false_of _ _ _ _ _ _ _ hgo
    rw [ite_f hcond] at h
    by_cases hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true
    · rw [ite_t hsyn] at h
      obtain ⟨row, hrow, h⟩ := bind_ok_inv h
      obtain ⟨response, final⟩ := Prod.mk.inj (ok_inj h)
      exact .syn L W isAcc ls hr' hL hW' hacc hls hgo hsyn response.symm (final ▸ hrow)
    have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
    rw [ite_f hsyn'] at h
    by_cases hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true
    · rw [ite_t hack] at h
      exact .ack L W isAcc ls hr' hL hW' hacc hls hgo hsyn' hack h
    have hack' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
    rw [ite_f hack'] at h
    obtain ⟨response, row⟩ := Prod.mk.inj (ok_inj h)
    exact .noAck L W isAcc ls hr' hL hW' hacc hls hgo hsyn' hack' response.symm row.symm
  · have hna : isAcc = false := by
      cases hh : isAcc
      · rfl
      · exact absurd (Or.inl hh) hgo
    have hnz : zeroWindowAllow c sg W ls = false := by
      cases hh : zeroWindowAllow c sg W ls
      · rfl
      · exact absurd (Or.inr hh) hgo
    have hcond := cond_true_of _ _ _ _ _ _ _ hna hnz
    rw [ite_t hcond] at h
    simp only [lift, bind_ok] at h
    obtain ⟨crossed, hcrossed, h⟩ := bind_ok_inv h
    obtain ⟨d, hd, h⟩ := bind_ok_inv h
    obtain ⟨response, final⟩ := Prod.mk.inj (ok_inj h)
    let challenge : conn.Conn B E := { c with owes := true, incarnation.ack_owed := true }
    -- No crossing mark: it needs ISS < SEG.ACK <= SND.MAX, and SND.MAX = ISS.
    have unmarked : crossed = challenge := by
      by_cases mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)
      · simp only [mask, ↓reduceIte] at hcrossed
        obtain ⟨out, run, guard⟩ := TcpLayerArrive.crossing_arrived_run iR iM eR eM challenge sg hiss
        have outEq : out = crossed := ok_inj (run.symm.trans hcrossed)
        subst outEq
        rcases guard with same | ⟨_, _, _, ack, _, low, high, _⟩
        · exact same
        · have hl : c.incarnation.send.iss.val < ack.val := low
          have hh : ack.val ≤ c.incarnation.send.max.val := high
          rw [hmax] at hh
          omega
      · simp only [mask, ↓reduceIte] at hcrossed
        exact (ok_inj hcrossed).symm
    rw [unmarked] at hd
    obtain ⟨-, quiet⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM challenge d sg.flags sg.seq
      sg.text hnext hd
    have hdc : d = challenge := quiet (fun hh => by
      have hs : c.incarnation.state = .TimeWait := hh.1
      rw [hsr] at hs
      cases hs)
    exact .outside L W isAcc ls hr' hL hW' hacc hls hna hnz response.symm (by rw [← final, hdc])

#print axioms syn_ack_unsent_true
#print axioms ack_before_syn_ack_eq
#print axioms unsent_run

end TcpLayerTopHandshakeSynRecvUnsentRun
