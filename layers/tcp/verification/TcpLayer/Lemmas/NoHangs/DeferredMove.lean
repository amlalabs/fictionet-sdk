import TcpLayer.Lemmas.NoHangs.Measure

/-! # `deferred` lowers `nhSilent` from the prepared state

`deferred_move_silent_lt`: from the state `prepare` left, `deferred` lowers
`nhSilent now`: the row's deferral bit (or the owed head's) falls with the
mark set at the time the moves run (`deferred_at` = `effAt now`), and the
mark stops its timers (`tickingAt`, the due timeout's part). Native check:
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

theorem deferred_move_silent_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey s₁ (l ++ es) h)
    (hmove : (tcpTakes mem).LayerInst.deferred s₁ now = ok s') :
    nhSilent mem now s' < nhSilent mem now s₁ := by
  sorry

#print axioms deferred_move_silent_lt

end TcpLayerNoHangs
