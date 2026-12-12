import IpLayer.Lemmas.Expire

/-! # Reassembly expiration (`Ip.expire`) and progress measures

This file: `reasm_step_bind`, `ipRank`, `ipBurst`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerExpire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem reasm_step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : (x >>= f) = ok y := by
  rw [hx, bind_tc_ok, hf]

/-- A nonzero identification deadline can wake the layer once before it clears. -/
def identificationWeight (raw : U64) : Nat := if raw.val = 0 then 0 else 1

/-- Combined well-founded progress rank for `MeetsRfc.progress`. -/
noncomputable def ipRank
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  2 * activeSlots mem s + wantWeight s.host.want_wake + s.host.icmp.len.val +
    identificationWeight s.host.ident4_wake

/-- Per-instant burst measure for `MeetsRfc.progress` (`emit`/`unsent`). -/
noncomputable def ipBurst
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  2 * activeSlots mem s + s.host.icmp.len.val

end IpLayerExpire
