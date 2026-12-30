import FictionetEngineDhcp.Groups.Entropy
import FictionetEngineDhcp.Groups.Offer

/-! # Return conditions on operations supplied by the DHCP client program -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

def Total {X Y : Type} (f : X → Result Y) : Prop := ∀ x, ∃ y, f x = ok y

variable {B M O Q V W S : Type}

/-- Reading and borrowing can expose unrelated slices. Construction requires
only that the eight operations it calls return. -/
structure BuilderCalls (inst : Memory M B O Q V W S) : Prop where
  offers : Total inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst.as_ref
  outputs : Total inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst.as_ref
  values : Total inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref
  vendors : Total inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref
  scratch : Total inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref
  writeOutputs : Total inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst.as_mut
  writeValues : Total inst.coreconvertAsMutSelf_ValuesSliceU8Inst.as_mut
  writeVendors : Total inst.coreconvertAsMutSelf_VendorsSliceSpanInst.as_mut

structure Supplied (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) : Prop extends BuilderCalls inst where
  writeOffers : Total inst.coreconvertAsMutSelf_OffersSliceOptionOfferInst.as_mut
  writeScratch : Total inst.coreconvertAsMutSelf_ScratchSliceU8Inst.as_mut
  payload : Total read.as_ref
  clone : Total cl.clone

structure Draws {E : Type} (source : Entropy E) : Prop where
  word : ∀ e i, ∃ w, source.word e i = ok w
  bounded : ∀ e i upper, ∃ x, source.bounded e i upper = ok x

end DhcpReturns
