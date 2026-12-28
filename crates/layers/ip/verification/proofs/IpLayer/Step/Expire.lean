import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.Queue.FramesOwed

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

/-- Combined well-founded progress rank for `MeetsRfc.progress`. -/
noncomputable def ipRank
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  2 * activeSlots mem s + wantWeight s.host.want_wake + framesOwed mem s.host.icmp

/-- Per-instant burst measure for `MeetsRfc.progress` (`emit`/`unsent`). -/
noncomputable def ipBurst
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  2 * activeSlots mem s + framesOwed mem s.host.icmp

end IpLayerExpire
