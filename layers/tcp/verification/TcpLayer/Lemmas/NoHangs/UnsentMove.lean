import TcpLayer.Lemmas.NoHangs.Measure

/-! # `unsent` lowers `nhSilent` from the prepared state

`unsent_move_silent_lt`: from the state `prepare` left, `unsent` lowers
`nhSilent now`. A reset taken off the owed ring lowers `2 * owed_len` by 2
and may raise the head's bit by 1. A row's segment is recorded as sent and
lost (`sent`, `refused_after_sent`): text or a SYN or FIN moves SND.NXT on
(new text ends within SND.UNA plus the send window, below SND.UNA +
FLIGHT), lowering the cursor; under a retransmission timeout
`refused_after_sent` moves SND.NXT to SND.MAX; a resend moves the resend
cursor on; a path repair moves `retry_at` on (`repairPart`); a segment with
no sequence space clears the ACK or keep-alive it carried. Native check:
`no_hangs.rs` (`check_from_prepared`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false
-- While `sorry` stands (work in progress): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem unsent_move_silent_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {f : fictionet_interface_datagrams.SendRefusal}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey s₁ (l ++ es) h)
    (hmove : (tcpTakes mem).LayerInst.unsent s₁ now f = ok s') :
    nhSilent mem now s' < nhSilent mem now s₁ := by
  sorry

#print axioms unsent_move_silent_lt

end TcpLayerNoHangs
