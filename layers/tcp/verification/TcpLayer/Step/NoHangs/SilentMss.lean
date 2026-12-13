import TcpLayer.Lemmas.NoHangs.MssLeft
import TcpLayer.Lemmas.NoHangs.Mss.Deferred
import TcpLayer.Lemmas.NoHangs.Mss.Unsent
import TcpLayer.Lemmas.NoHangs.Mss.Lowered
import TcpLayer.Step.NoHangs.Unsent
import TcpLayer.Step.NoHangs.Deferred

/-! # Silent moves lower `nhSilentMss`

`unsent_silentMss_lt`, `deferred_silentMss_lt_of_below`: `unsent` and
`deferred` lower `nhSilentMss now = nhSilent now + mssLeft`. A move that
lowers `nhSilent` keeps every connected row's send MSS, or lowers it; a size
refusal that lowers a row's send MSS (`Tcp::too_large_chosen`, lib.rs)
lowers `mssLeft` and keeps `nhSilent` (native runs: `no_hangs.rs`,
`no_hangs_below_too_large`, `size_refusals_one_octet_at_a_time`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `prepare` keeps every connected row's send MSS and connects no row. -/
theorem prepare_mssLeft_le {s s₁ : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) {o}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (o, s₁)) :
    mssLeft mem s₁ ≤ mssLeft mem s := by
  -- NOT PROVED yet: a frame lemma over `prepare`'s row moves (offer, tick, idle restart).
  sorry

theorem unsent_silentMss_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {f : fictionet_interface_datagrams.SendRefusal}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hunsent : (tcpTakes mem).LayerInst.unsent s₁ now f = ok s') :
    nhSilentMss mem now s' < nhSilentMss mem now s := by
  have kept := prepare_mssLeft_le now rel hprep
  have quiet := prepare_silent_le now early rel hprep
  rcases unsent_move_silent_lt now early rel hprep nextRel hunsent with lt |
      ⟨_, _, _, selected, lowered⟩
  · have moved := unsent_mssLeft_le now rel hprep nextRel hunsent
    unfold nhSilentMss
    omega
  · have step := lowered_silentMss_lt now rel hprep nextRel selected lowered
    unfold nhSilentMss at step ⊢
    omega

theorem deferred_silentMss_lt_of_below {s s₁ s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s')
    (below : s₁.prepared = .Reset → (effNow s₁ now).val < seq.FAR.val - 1) :
    nhSilentMss mem now s' < nhSilentMss mem now s := by
  have kept := prepare_mssLeft_le now rel hprep
  have moved := deferred_mssLeft_le now rel hprep hdef
  have lt := deferred_silent_lt_of_below now early rel hprep hdef below
  unfold nhSilentMss
  omega

#print axioms unsent_silentMss_lt
#print axioms deferred_silentMss_lt_of_below

end TcpLayerNoHangs
