import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt
import TcpLayer.Lemmas.NoHangs.PrepareSilent
import TcpLayer.Lemmas.NoHangs.UnsentMove

/-! # `unsent` lowers `nhWork` and `nhSilent`

A segment `prepare` answered and the layer below can never send lowers
`retryBurst` (`prepare_unsent_burst_lt`), so it lowers `nhWork`.

`unsent_silent_lt`: it lowers `nhSilent now`. A reset taken off the owed
ring lowers `2 * owed_len` by 2 and may raise the head's bit by 1. A row's
segment is recorded as sent and lost (`sent`, `refused_after_sent`): text
or a SYN or FIN moves SND.NXT (or SND.MAX) on, lowering the cursor
`SND.UNA + rowFlight - SND.NXT`, and under a retransmission timeout
`refused_after_sent` moves SND.NXT to SND.MAX; a resend moves the resend
cursor on; a segment with no sequence space clears the ACK or keep-alive
it carried. Native check: `layers/tcp/tests/suite/no_hangs.rs`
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

theorem unsent_work_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {f : fictionet_interface_datagrams.SendRefusal}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hunsent : (tcpTakes mem).LayerInst.unsent s₁ now f = ok s') :
    nhWork mem now s' < nhWork mem now s :=
  nhWork_lt_of_burst mem
    (TcpLayerTopTimersBurstHost.prepare_unsent_burst_lt now hd f rel.toRel hprep nextRel.toRel
      hunsent)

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
      ((∃ limit, f = .TooLarge limit) ∧ ∃ at_ old row, s₁.prepared = .Row at_ ∧
        SlotSome mem s₁ at_ old ∧ SlotSome mem s' at_ row ∧
        row.incarnation.agreed.send_mss < old.incarnation.agreed.send_mss) := by
  rcases unsent_move_silent_lt now early rel hprep nextRel hunsent with lt | lowered
  · exact Or.inl (Nat.lt_of_lt_of_le lt (prepare_silent_le now early rel hprep))
  · exact Or.inr lowered

#print axioms unsent_work_lt
#print axioms unsent_silent_lt

end TcpLayerNoHangs
