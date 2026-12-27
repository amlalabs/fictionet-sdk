import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply

/-! # The end of a processed arrival on a TIME-WAIT row

`arrive_open_general_with` after the text stage: the answer outside the window
(`TcpEffect.answerOutside`), which the pacing may withhold, and `owes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv TcpLayerReplyPaced

set_option autoImplicit false

namespace TcpLayerTopCloseArriveTwClassify

/-- The sequence space `seg` occupies, as the native check counts it. -/
def twLen (seg : arrive.Seg) : U64 :=
  UScalar.mk (ty := .U64) (BitVec.ofNat 64 (seg.text.val +
    (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
    (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)))

/-- The row `arrive_open_general_with` returns after `arrive_text` gave `c6`: an
unacceptable segment in the zero-window allowance owes an ACK unless the pacing
withholds it, and the row owes whenever anything is owed. -/
def twOweTail {Bf Rn : Type} (inw : Bool) (seg : arrive.Seg) (c6 : conn.Conn Bf Rn) :
    conn.Conn Bf Rn :=
  let c7 := TcpEffect.answerOutside inw (twLen seg) c6
  let unsentPos : Bool :=
    decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))
  let shouldOwe : Bool :=
    c7.incarnation.ack_owed || unsentPos ||
    (match c7.incarnation.send.fin with | .None => false | _ => true) ||
    (match c7.incarnation.resend with | .No => false | _ => true) ||
    (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false) ||
    decide (c7.incarnation.send.next = c7.incarnation.send.iss)
  if (match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe
  then { c7 with owes := true } else c7

/-- On a TIME-WAIT row whose FIN is sent, the tail always owes. An unpaced answer outside the
window owes an ACK; a paced one keeps the ACK owed as it was. -/
theorem twOweTail_tw {Bf Rn : Type} (inw : Bool) (seg : arrive.Seg) {c6 : conn.Conn Bf Rn}
    (hst : c6.incarnation.state = conn.State.TimeWait) {at' : U64}
    (hfin : c6.incarnation.send.fin = conn.Fin.Sent at') :
    ∃ (ao7 : Bool) (at7 : U64), twOweTail inw seg c6 = { c6 with
        owes := true
        incarnation.ack_owed := ao7
        incarnation.recv_cold.invalid_ack_at := at7 } ∧
      (c6.incarnation.ack_owed = true → ao7 = true) ∧
      (inw = false → replyPaced inw (twLen seg) c6 = false → ao7 = true) ∧
      (replyPaced inw (twLen seg) c6 = true → ao7 = c6.incarnation.ack_owed) ∧
      at7 = replyStamp inw (twLen seg) c6 := by
  have live : c6.incarnation.state ≠ .Closed := by rw [hst]; nofun
  obtain ⟨ao7, at7, answered, kept, stamped, raised, -⟩ :=
    answer_outside_shape inw (twLen seg) c6
  refine ⟨ao7, at7, ?_, kept, fun outside unpaced => raised outside unpaced live,
    fun paced => ?_, stamped live⟩
  · unfold twOweTail
    rw [answered]
    simp [hst, hfin]
  · rw [TcpLayerGoReply.answer_withheld paced] at answered
    exact (congrArg (fun row : conn.Conn Bf Rn => row.incarnation.ack_owed) answered).symm

/-- The native length of a segment without SYN is zero exactly without text and FIN. -/
theorem twLen_zero {seg : arrive.Seg} {spec : TcpProtoSpec.Segment}
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false) (short : seg.text.val ≤ 65535)
    (text : seg.text.val = spec.data.length)
    (fin : spec.header.flags.fin = ((seg.flags &&& arrive.FIN) != 0#u8)) :
    decide ((twLen seg).val = 0) = (spec.data.isEmpty && !spec.header.flags.fin) := by
  have value : (twLen seg).val = seg.text.val +
      (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
    unfold twLen
    rw [noSyn]
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · simp
    · split <;> split <;> omega
  rw [value, fin, text]
  cases spec.data <;> cases ((seg.flags &&& arrive.FIN) != 0#u8) <;> simp

/-- The native decision on the row after the text is the one the log records. -/
theorem twReplyPaced_eq {Bf Rn : Type} {row c1 c6 : conn.Conn Bf Rn} {seg : arrive.Seg}
    {spec : TcpProtoSpec.Segment} (passed : twPawsBool c1 seg = false)
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false) (short : seg.text.val ≤ 65535)
    (text : seg.text.val = spec.data.length)
    (fin : spec.header.flags.fin = ((seg.flags &&& arrive.FIN) != 0#u8))
    (stamp : c6.incarnation.recv_cold.invalid_ack_at = c1.incarnation.recv_cold.invalid_ack_at)
    (clock : c6.now = c1.now) :
    replyPaced (twInWin row spec) (twLen seg) c6 = twReplyPaced row c1 seg spec .process := by
  have within : TcpEffect.invalidAckWithinPace c6 = TcpEffect.invalidAckWithinPace c1 := by
    unfold TcpEffect.invalidAckWithinPace
    rw [stamp, clock]
  rw [replyPaced_eq, twLen_zero noSyn short text fin, within]
  unfold twReplyPaced twVerd twVerdW
  rw [passed]
  cases twInWin row spec <;> simp [Bool.and_assoc]

end TcpLayerTopCloseArriveTwClassify
