import LayerJoin.ChainOutput
import TcpLayer.Inv.TopInv.OfFrame

/-! # TCP's `deferred_for` and `lower_progress` keep any relation

`Tcp`'s `Layer` impl (`crates/layers/tcp/src/lib.rs`) keeps the defaults of
`crates/base/core/src/layer.rs` for these two calls: `deferred_for` calls
`deferred`, and `lower_progress` does nothing. So for every relation `inv`:

* `deferred_for_keeps`: after a `deferred` whose result is related,
  `deferred_for` with any retry gives that same result (`JoinCalls.defer`);
* `lower_progress_keeps`: `lower_progress` leaves the state as it was
  (`JoinCalls.progress`).

`join_calls` puts them together with the lower layer's `want_retry` into
`JoinCalls` for a join with TCP directly above. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `deferred_for` is `deferred`, for every retry. -/
theorem deferred_for_eq (u : Tcp M Bf Rn Rw Ow) (now : U64) (r : layer.Retry) :
    (tcpTakes mem).LayerInst.deferred_for u now r = (tcpTakes mem).LayerInst.deferred u now := rfl

/-- `lower_progress` changes nothing. -/
theorem lower_progress_eq (u : Tcp M Bf Rn Rw Ow) :
    (tcpTakes mem).LayerInst.lower_progress u = ok u := rfl

variable {mem}

/-- **`JoinCalls.defer` for TCP**, any relation. -/
theorem deferred_for_keeps {H : Type} {inv : Tcp M Bf Rn Rw Ow → H → Prop}
    {u u' : Tcp M Bf Rn Rw Ow} {h : H} {now : U64}
    (e : (tcpTakes mem).LayerInst.deferred u now = ok u') (i : inv u' h) (r : layer.Retry) :
    ∃ v, (tcpTakes mem).LayerInst.deferred_for u now r = ok v ∧ inv v h :=
  ⟨u', by rw [deferred_for_eq, e], i⟩

/-- **`JoinCalls.progress` for TCP**, any relation. -/
theorem lower_progress_keeps {H : Type} {inv : Tcp M Bf Rn Rw Ow → H → Prop}
    {u : Tcp M Bf Rn Rw Ow} {h : H} (i : inv u h) :
    ∃ v, (tcpTakes mem).LayerInst.lower_progress u = ok v ∧ inv v h :=
  ⟨u, lower_progress_eq mem u, i⟩

/-- **The extra calls of a join with TCP directly above a layer**: TCP's part
is `deferred_for_keeps` and `lower_progress_keeps`; the lower layer's
`want_retry` is taken as given. -/
theorem join_calls {L Rd₀ H : Type} {lower : layer.Layer L Rd Rd₀ Nr}
    {inv : Tcp M Bf Rn Rw Ow → H → Prop}
    (want : ∀ {l l' now q w}, lower.want l now q = ok l' → lower.wake l' = ok w →
      ∃ r, lower.want_retry l now q = ok (r, l')) :
    JoinCalls lower (tcpTakes mem).LayerInst inv where
  want := want
  defer := fun e i r => deferred_for_keeps e i r
  progress := fun i => lower_progress_keeps i

end TcpLayerTopJoin

#print axioms TcpLayerTopJoin.deferred_for_keeps
#print axioms TcpLayerTopJoin.lower_progress_keeps
#print axioms TcpLayerTopJoin.join_calls
