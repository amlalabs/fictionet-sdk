import IpLayer.Effect.PayloadMax4

/-! # An IPv4 destination's limit does not fall as time passes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- With time an estimate can only expire, so what fitted still fits. -/
theorem payload_max4_later {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {entries : Slice PathMtu4}
    (cache : Pmtu4View mem host entries) {now : U64} (later : host.now.val ≤ now.val) {destination most : U32}
    (run : Host.payload_max4 mem host destination = ok most) :
    ∃ most', Host.payload_max4 mem { host with now } destination = ok most' ∧ most.val ≤ most'.val := by
  obtain ⟨_, before, value⟩ := payload_max4_native mem host entries cache destination
  obtain ⟨most', after, value'⟩ := payload_max4_native mem { host with now } entries cache destination
  cases Library.ok_inj (before.symm.trans run)
  refine ⟨most', after, ?_⟩
  rw [value, value']
  dsimp only
  split_ifs with was is
  · exact le_rfl
  · exact Nat.min_le_left _ _
  · rename_i is
    exact (was ⟨is.1, is.2.1, by have := is.2.2; omega⟩).elim
  · exact le_rfl

end IpLayerPmtu
