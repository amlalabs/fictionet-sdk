import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Lemmas.NoHangs.Restrict
import TcpLayer.Inv.TopInv.OfFrame

/-! # Every call keeps TCP's arena counts

`keeps_fixed`: every call `MeetsRfc` makes of the TCP layer and of its host
API keeps the row count and the owed places of the host (`Fixed`): the
rows are written only through `row_mut`, whose write-back keeps the count
(`RowsLawful`), and the owed arena only through `as_mut`, whose write-back
keeps its length (`SliceLawful`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Machines Machines.Calls
open TcpLayerTopInv

set_option autoImplicit false
-- While `sorry` stands (work in progress): a `sorry` must not stop the modules after it.
set_option warningAsError false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- **Every call keeps the arena counts.** -/
theorem keeps_fixed (laws : TcpStorageLaws mem) (s₁ : Tcp M Bf Rn Rw Ow) :
    Keeps (tcpTakes mem) (tcpHostApi mem) (Fixed mem s₁) where
  arrive := by
    intro s s' now b a p e
    sorry
  refused := by
    intro s s' now why p e
    sorry
  call := by
    intro s s' now q x p e
    sorry
  pull := by
    intro s s' now pl p e
    sorry
  wrap := by
    intro s s' now rq out out' p e
    sorry
  want := by
    intro s s' now rq p e
    sorry
  prepare := by
    intro s s' now o p e
    sorry
  emit := by
    intro s s' now out out' p e
    sorry
  unsent := by
    intro s s' now f p e
    sorry
  deferred := by
    intro s s' now p e
    sorry
  unblocked := by
    intro s s' p e
    sorry
  release := by
    intro s s' now k p e
    sorry

end TcpLayerNoHangs
