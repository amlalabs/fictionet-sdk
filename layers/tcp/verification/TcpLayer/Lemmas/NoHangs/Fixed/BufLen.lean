import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Inv.TopInv.TaggedList

/-! # `bufLen` is the length of the buffer's view

Under the storage laws `as_ref` reads every buffer as its view, so `bufLen`
(`Defs.lean`) is the view's length. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem bufLen_eq_view (laws : TcpStorageLaws mem) (b : Bf) :
    bufLen mem b = ((bufLaw laws).view b).length := by
  have hv := (bufLaw laws).as_ref b
  have hex : ∃ v, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref b = ok v := ⟨_, hv⟩
  unfold bufLen
  rw [dite_eq_left hex]
  have := (Classical.choose_spec hex).symm.trans hv
  rw [ok.injEq] at this
  rw [this]

end TcpLayerNoHangs
