import IpLayer.Lemmas.Queue.SlotPush
import FictionetLayerIp.Groups.Ip_max_sizes6

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip.max_sizes6` reads its send ceiling directly from `Host.payload_max6`. -/
theorem max_sizes6_of_payload_max6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U128) (pay : U32)
    (hdata : s.reasm.data_max.val < 2 ^ 32)
    (hpay : Host.payload_max6 mem s.host dst = ok pay) :
    ∃ recv : U32, Ip.max_sizes6 mem s dst = ok (recv, pay) := by
  obtain ⟨hln, _⟩ := IpLayerQueue.length_u32_ok s.reasm.data_max (by
    have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    omega)
  unfold Ip.max_sizes6
  rcases hp : s.host.payload_max with ⟨v4, link⟩
  simp only [Std.uncurry_apply_pair]
  rw [hln, bind_ok]
  let reasm := UScalar.cast .U32 s.reasm.data_max
  let recv0 := if reasm > link then reasm else link
  have hrecv0 : (if reasm > link then ok reasm else ok link) = ok recv0 := by
    by_cases h : reasm > link <;> simp [recv0, h]
  rw [hrecv0, bind_ok, lift, bind_ok]
  let cap := UScalar.cast .U32 LENGTH_MAX
  let recv1 := if recv0 > cap then cap else recv0
  have hrecv1 : (if recv0 > cap then ok cap else ok recv0) = ok recv1 := by
    by_cases h : recv0 > cap <;> simp [recv1, h]
  rw [hrecv1, bind_ok, hpay, bind_ok]
  exact ⟨recv1, rfl⟩

end IpLayerPmtu
