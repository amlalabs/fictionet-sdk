import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec

/-! # The hold of an ECN-Echo on the same-ACK slice

An ACK check that does not move SND.UNA moves the timer and the end of a hold only later, and an
ECN-Echo at one segment of window holds new data for at least one RTO after now (RFC 3168
section 6.1.2). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoSameAckFields

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `handle_ece` on the row `s1` after the SACK step, which has the old row's ECN state, send
positions, window, clock and RTO: an older hold does not end earlier, and a cut at one segment of
window holds for at least one RTO after now. -/
theorem same_ack_handle_ece_hold_end {c s1 s2 : conn.Conn B E} {sg : arrive.Seg} {ece : Bool}
    (e1ecn : s1.ecn = c.ecn) (e1tim : s1.timers = c.timers) (e1cong : s1.congestion = c.congestion)
    (e1una : s1.send.una = c.send.una) (e1max : s1.send.max = c.send.max)
    (e1fin : s1.send.fin = c.send.fin) (e1now : s1.now = c.now)
    (e1rtt : s1.rtt = c.rtt) (e1iss : s1.send.iss = c.send.iss)
    (hecev : (ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)) = ece)
    (hcall : ece = true → arrive.Conn.handle_ece iR iM eR eM s1 = ok s2)
    (hskip : ece = false → s2 = s1) :
    (c.ecn.timer_hold = true → c.ecn.hold_end.val ≤ s2.ecn.hold_end.val) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val ≤ s2.ecn.hold_end.val) := by
  have marker := (same_ack_handle_ece (iR := iR) (iM := iM) (eR := eR) (eM := eM) (sg := sg)
    e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt e1iss hecev hcall hskip).1
  have rto : TcpEffect.rtoMs s1 = TcpEffect.rtoMs c := by
    unfold TcpEffect.rtoMs; rw [show s1.incarnation.rtt = c.incarnation.rtt from e1rtt]
  constructor
  · intro held
    cases seen : ece
    · rw [hskip seen, e1ecn]
    · rcases TcpLayerTopCloseArriveAckSpec.handle_ece_hold_end (hcall seen) with ⟨-, kept⟩ | ⟨-, started⟩
      · rw [kept, e1ecn]
      · rw [started, e1ecn]
        exact TcpEffect.holdEndFrom_kept held
  · intro cut oneSegment
    have seen : ece = true := hecev.symm.trans cut.1
    have moved : s2.ecn.reduced_until ≠ s1.ecn.reduced_until := by
      rw [(marker cut).2, e1ecn]
      intro same
      exact cut.2 (Or.inr (Or.inr (congrArg UScalar.val same).le))
    rw [TcpLayerTopCloseArriveAckSpec.handle_ece_hold_end_at_one_segment (hcall seen) moved
      (by rw [e1cong]; exact oneSegment), e1now, rto]
    exact TcpEffect.le_holdEndFrom _ _

/-- The ACK check on a segment whose SEG.ACK does not pass SND.UNA, for a row that does not go
from CLOSING to TIME-WAIT: the timer and an older hold only move later, and a cut at one segment of window holds
for at least one RTO after now. -/
theorem same_ack_hold_later (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (live : c.state ≠ .Closing ∨ c2.state ≠ .TimeWait) :
    HoldLater c c2 ∧
    (eceCut c seg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val ≤ c2.ecn.hold_end.val) := by
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt,
      ⟨-, e1iss⟩, hecev, hcall, hskip, hframe, -, -, -, -, -, hdup, hnodup, hkeep, later, -⟩ :=
    same_ack_ecn_walk lwE hsacked hlim hwf hopen hgo hlift hle
  obtain ⟨kept, started⟩ := same_ack_handle_ece_hold_end (iR := iR) (iM := iM) (eR := eR)
    (eM := eM) (sg := seg) e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt e1iss hecev hcall hskip
  have mss : s2.congestion.mss.val ≤ 65535 := by rw [hframe.mss_kept]; exact hwf.1
  have third : s3.ecn.hold_end = s2.ecn.hold_end ∧
      s3.timers.retransmit = s2.timers.retransmit := by
    by_cases quiet : a = c.send.una ∧ (seg.text = 0#usize ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val)
    · have run := hdup quiet.1 quiet.2
      exact ⟨TcpLayerTopCloseArriveCcSpec.duplicate_hold_end mss run, (duplicate_ecn mss run).1⟩
    · rw [hnodup fun same test => quiet ⟨same, test⟩]
      exact ⟨rfl, rfl⟩
  have last : c2.ecn.hold_end = s3.ecn.hold_end ∧
      c2.timers.retransmit = s3.timers.retransmit := by
    rcases hkeep with (⟨keep, -⟩ | entry) | ⟨closing, wait⟩
    · exact ⟨congrArg conn.EcnState.hold_end keep.1, keep.2.1⟩
    · refine ⟨?_, entry.2.1⟩
      rw [entry.1]
      unfold TcpLayerArrive.sackEntryEcn
      split <;> rfl
    · exact (live.elim (fun no => no closing) fun no => no wait).elim
  rw [last.1, third.1]
  refine ⟨HoldLater.of_later (fun held => ?_) (fun held => ?_), started⟩
  · rw [last.2, third.2]; exact later held
  · rw [last.1, third.1]; exact kept held

#print axioms same_ack_hold_later

/-- The receive tail after the ACK check keeps what `HoldLater` says. -/
theorem hold_later_after_tail {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {ce : Bool}
    (later : HoldLater c c2) (timer : c'.timers.retransmit = c2.timers.retransmit)
    (ecn : c'.ecn = tailEcnCe c2 sg ce) : HoldLater c c' := fun held => by
  rw [timer, ecn, tailEcnCe_hold_end]
  exact later held

/-- A deadline at least one RTO after now, in the units of the specification. -/
theorem rto_after_now_le {row : conn.Conn B E} {deadline : U64}
    (later : (core.num.U64.saturating_add row.now (TcpEffect.rtoMs row)).val ≤ deadline.val) :
    min ((row.now.val : Rat) + (row.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
      (deadline.val : Rat) := by
  have rto : (TcpEffect.rtoMs row).val = min row.rtt.rto.val seq.FAR.val := TcpEffect.rtoMs_val row
  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far, rto] at later
  have capped : min (row.now.val + row.rtt.rto.val) seq.FAR.val ≤ deadline.val := by omega
  exact_mod_cast capped

end TcpLayerTopDataGeneralGoSameAckFields
