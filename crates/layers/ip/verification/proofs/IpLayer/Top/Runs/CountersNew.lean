import IpLayer.Lemmas.Id4.HostIds
import IpLayer.Top.ErrorRate

/-! # IP as it is made has drawn no Identification -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

/-- No counter of IP as it is made and configured has been used. -/
theorem counters_of_new {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {config : Config} {limits : memory.Limits} {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {made ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (run : Ip.new mem config limits arenas = ok (some made))
    (configured : Ip.configured mem made = ok ip) (b : Nat) : (IpLayerId4.hostIds ip.host).counters b = (0, 0) := by
  obtain ⟨_, after⟩ := (IpEffect.configured_effect mem made ip).mp configured
  have same : ip.host.ident4 = made.host.ident4 := by rw [after.outEq]; rfl
  unfold IpLayerId4.hostIds
  dsimp only
  rw [same]
  cases IpEffect.ip_new_to_run mem config limits arenas _ run with
  | created _ _ _ _ hostNew _ hostIs =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect _ _ _ _ _ _ _ _ _).mp hostNew
    rw [hostIs]
    dsimp only
    rw [host.outEq]
    exact IpLayerId4.counters_new _ b

end IpLayerTop
