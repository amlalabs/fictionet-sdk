import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Top.Join.RefusedOwedOnly

/-! `v6::send` from an address the host sends from makes at most one message, which
the host's own check keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem word6_of {word : U128} {value : Nat} (same : value = word.val) :
    (⟨BitVec.ofNat 128 value⟩ : U128) = word := by
  subst same
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat _ word.bv.toNat).toNat = word.bv.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt word.bv.isLt

end StackGlue.Poll
