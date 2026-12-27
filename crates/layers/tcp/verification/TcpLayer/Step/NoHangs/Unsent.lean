import TcpLayer.Lemmas.NoHangs.PrepareSilent
import TcpLayer.Lemmas.NoHangs.UnsentMove

/-! # `unsent` lowers `nhSilent`

A segment `prepare` answered and the layer below refused lowers `nhSilent now`. A reset taken off
the owed ring lowers `2 * owed_len` by 2 and may raise the head's bit by 1. A row's segment that is
put off (`PutsOff`) lowers it as `deferred` does. Any other is recorded as sent and lost (`sent`,
`refused_after_sent`): text or a SYN or FIN moves SND.NXT (or SND.MAX) on, lowering the cursor
`SND.UNA + rowFlight - SND.NXT`, and under a retransmission timeout `refused_after_sent` moves
SND.NXT to SND.MAX; a resend moves the resend cursor on; a segment with no sequence space clears
the ACK or keep-alive it carried. Native check: `crates/layers/tcp/tests/suite/no_hangs.rs`
(`check_silent`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem unsent_silent_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {f : fictionet_interface_datagrams.SendRefusal}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hunsent : (tcpTakes mem).LayerInst.unsent s₁ now f = ok s') :
    nhSilent mem now s' < nhSilent mem now s ∨
      ∃ limit at_, f = .TooLarge limit ∧ s₁.prepared = .Row at_ ∧
        SizeLowered mem s₁ now limit at_ s' := by
  rcases unsent_move_silent_lt now early rel hprep nextRel hunsent with lt | lowered
  · exact Or.inl (Nat.lt_of_lt_of_le lt (prepare_silent_le now early rel hprep))
  · exact Or.inr lowered

#print axioms unsent_silent_lt

end TcpLayerNoHangs
