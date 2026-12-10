import TcpLayer.Lemmas.NoHangs.Measure

/-! # `prepare` does not raise `nhSilent`

`prepare_silent_le`: a `prepare` at `now` that answers a segment leaves
`nhSilent now` no higher. It runs at the time the measure reads
(`effAt now`: `step_clock`, `choose_len_facts`); deferral marks older than
that time it clears, and they were not counted; a row it ticks loses at
least 8 per timer reached and gains less (the cursor's move back is the due
timeout's part); a row's abort reset moved onto the owed ring lowers 4 to 3.
Native check: `layers/tcp/tests/suite/no_hangs.rs` (`prepare_raised`). -/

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

theorem prepare_silent_le {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁)) :
    nhSilent mem now s₁ ≤ nhSilent mem now s := by
  sorry

#print axioms prepare_silent_le

end TcpLayerNoHangs
