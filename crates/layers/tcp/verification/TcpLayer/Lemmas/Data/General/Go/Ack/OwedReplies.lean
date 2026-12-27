import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen

/-! # The replies owed after a processed arrival, against the row

What a processed arrival adds to the replies owed on a synchronized log: nothing
for a segment in the window or one whose reply the pacing withheld, else the ACK
of RCV.NXT (RFC 9293 section 3.10.7.4, first check). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpLayerTopDataGeneralRx TcpLayerGoReply

set_option autoImplicit false

namespace TcpLayerOwedReplies

variable {B E : Type}

/-- The log withheld the reply to `x` exactly when the row's pacing did. -/
theorem replyWithheld_eq {c : conn.Conn B E} {x : Rx} {ce : Bool}
    (processed : x.d.action = .process) (verdict : x.d.verdict = rxVerd c x.seg)
    (throttled : x.d.throttled = rxReplyPaced c x.seg .process)
    (passed : AcceptOrZeroWindow c x.seg ce) : x.replyWithheld = goReplyPaced c x.seg := by
  have paws := acceptOrZeroWindow_checks passed
  unfold Rx.replyWithheld zeroWindowEmptyAck
  rw [processed, verdict, throttled, rxReplyPaced_process paws, rxVerd_outside paws]
  unfold goReplyPaced emptyOutside
  cases rxInWin c x.seg <;> cases x.seg.data.isEmpty <;> cases x.seg.header.flags.fin <;> simp

/-- A reply owed after the arrival was owed before it, or it is the ACK of a
segment outside the window whose reply was not withheld. -/
theorem owed_processed {c : conn.Conn B E} {a : Agreed} {p : List Event} {x : Rx} {ce : Bool}
    (synced : phase a p = .synchronized) (notEnded : ended p = false)
    (processed : x.d.action = .process) (verdict : x.d.verdict = rxVerd c x.seg)
    (throttled : x.d.throttled = rxReplyPaced c x.seg .process)
    (passed : AcceptOrZeroWindow c x.seg ce) :
    ∀ r ∈ owedReplies a (p ++ [.received x]), r ∈ owedReplies a p ∨
      (rxInWin c x.seg = false ∧ goReplyPaced c x.seg = false ∧ r = .ack x.d.rcvNxt) := by
  intro r owed
  rcases acceptOrZeroWindow_verd passed with inside | outside
  · rw [(TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open a p x processed
      (verdict.trans inside) synced notEnded).2.2.2] at owed
    exact Or.inl owed
  · rw [(TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside a p x processed
      (verdict.trans outside) synced notEnded).2.2.2, List.mem_append,
      replyWithheld_eq processed verdict throttled passed] at owed
    rcases owed with owed | owed
    · exact Or.inl owed
    · cases paced : goReplyPaced c x.seg
      · rw [paced] at owed
        exact Or.inr ⟨rxInWin_of_outside outside, rfl, List.mem_singleton.mp owed⟩
      · rw [paced] at owed
        cases owed

end TcpLayerOwedReplies
