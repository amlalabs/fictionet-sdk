import TcpLayerTopDataGeneralGoSendAgreed
import TcpLayerTopOpenGoTail

/-! # TcpLayerTopOpenGoSettle: SND.UNA and the agreement after an open-state `Go` arrival

On an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 or CLOSE-WAIT row whose segment passes the ACK
check (`Go`) and leaves the row open, the processed row keeps the agreed options and its
SND.UNA is the lifted SEG.ACK whenever it advanced (`open_go_una_agreed`): the ACK stage sets
SND.UNA to SEG.ACK on an advancing ACK and keeps the agreement (`arrive_ack_with_sync_total_spec`,
`ack_go_facts`), the pre-text steps and the final row keep both (`aogw_go_tail_keep`), and the
text stage keeps both (`arrive_text_send_agreed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopAssembly (IsOpenDataState)
open TcpLayerTopDataGeneralClassify (OpenEnv)

set_option autoImplicit false

namespace TcpLayerTopOpenGoSettle

open TcpLayerArrive (ok_inj)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **SND.UNA and the agreement after an open-state `Go` arrival.** -/
theorem open_go_una_agreed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hopen : IsOpenDataState c.state)
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (arrive.Reply.None, c'))
    (live : c'.state ≠ .Closed) :
    c'.agreed = c.agreed ∧
      ∀ ack, seq.lift_seq c.send.una sg.ack = ok ack →
        c.send.una.val < c'.send.una.val → c'.send.una = ack := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨ack0, step, post, ackRun, lifted, outside, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sackLen env.state env.cold env.send_buf env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackRun)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack0.val ∧ ack0.val ≤ c.send.max.val := by
    by_contra hn
    have bad := (outside (by omega)).1
    cases bad
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ackUna, -⟩ := inside hrange
  obtain ⟨-, ackRecv, -, ackAgreed, -, -, -, -, ackState⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env go
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, -, -, -, hc3, hc4a, hc4b, hc5a, hc5b, hc6, hcl, htail⟩ :=
    TcpLayerTopCloseArriveClosingGoStep.aogw_go_tail_keep iR iM eR eM c sg bytes sack sackLen ce
      _ c' c2 run noRst stamp checks noSyn hasAck go
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [ackRecv]; exact env.next_lim
  have k25 := TcpLayerTopCloseArriveClosingGoStep.pre_text_keep iR iM eR eM hlim2 hc3 hc4a hc4b
    hc5a hc5b
  have hncl6 : c6.state ≠ .Closed := fun e => live (hcl e)
  obtain ⟨-, k6⟩ := htail hncl6
  have hcns : c.incarnation.state ≠ .SynReceived := by
    intro e
    have h := hopen
    change IsOpenDataState c.incarnation.state at h
    rw [e] at h
    exact h
  have hns5 : c5.incarnation.state ≠ .SynReceived := by
    have e5 : c5.incarnation.state = c2.incarnation.state := k25.state
    rw [e5]
    rcases ackState with e | ⟨-, e⟩ | ⟨-, e⟩
    · change c2.incarnation.state = c.incarnation.state at e
      rw [e]; exact hcns
    · change c2.incarnation.state = .FinWait2 at e
      rw [e]; intro h; cases h
    · change c2.incarnation.state = .TimeWait at e
      rw [e]; intro h; cases h
  obtain ⟨sendE, agE⟩ :=
    TcpLayerTopDataGeneralGoSendAgreed.arrive_text_send_agreed iR iM eR eM hc6 hns5 hncl6
  have send' : c'.incarnation.send = c2.incarnation.send :=
    k6.keep.send.trans (sendE.trans k25.keep.send)
  refine ⟨k6.keep.agreed.trans (agE.trans (k25.keep.agreed.trans ackAgreed)), fun ack hl adv => ?_⟩
  have hack : ack = ack0 := by
    rw [lifted] at hl
    exact (ok_inj hl).symm
  subst hack
  have una' : c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := by
    change c'.incarnation.send.una = _
    rw [send']
    exact ackUna
  by_cases hadv : c.send.una.val < ack.val
  · rw [una', ite_eq_left hadv]
  · rw [una', ite_eq_right hadv] at adv
    exact absurd adv (Nat.lt_irrefl _)

#print axioms open_go_una_agreed

end TcpLayerTopOpenGoSettle
