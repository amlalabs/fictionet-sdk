import IpLayer.Effect.PayloadMax6

/-! # An IPv6 destination's limit does not fall as time passes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- With time an estimate can only expire, so what fitted still fits. -/
theorem payload_max6_later {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {entries : Slice Pmtu6}
    (cache : Pmtu6View mem host entries) {now : U64} (later : host.now.val ≤ now.val) {destination : U128} {most : U32}
    (run : Host.payload_max6 mem host destination = ok most) :
    ∃ most', Host.payload_max6 mem { host with now } destination = ok most' ∧ most.val ≤ most'.val := by
  obtain ⟨_, before, value⟩ := payload_max6_native mem host entries cache destination
  obtain ⟨most', after, value'⟩ := payload_max6_native mem { host with now } entries cache destination
  cases Library.ok_inj (before.symm.trans run)
  refine ⟨most', after, ?_⟩
  rw [value, value']
  dsimp only
  split_ifs with was is
  · exact le_rfl
  · exact Nat.min_le_right _ _
  · rename_i is
    unfold holds6Spec at was is
    omega
  · exact le_rfl

end IpLayerPmtu
