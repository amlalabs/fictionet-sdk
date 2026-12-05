import FictionetLayerIp

/-! # IP layer proofs: V4 Deliver

This file: `reroute4_nil`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- With nothing owed, `Icmp::reroute4` changes nothing. -/
theorem reroute4_nil
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (src dst : U32) (tos : U8) (gw : U32)
    (h : q.len.val = 0) :
    icmp.Icmp.reroute4 mem q src dst tos gw = ok q := by
  unfold icmp.Icmp.reroute4
  rw [icmp.Icmp.reroute4_loop]
  have : ¬ (0#usize < q.len) := by scalar_tac
  simp [this]

end IpLayerV4
