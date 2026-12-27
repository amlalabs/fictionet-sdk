import IpLayer.Effect.Constants
import IpLayer.Effect.New
import IpLayer.Lemmas.ConfigValid

/-! # `Ip::new` below the least MTU of a link -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Config::new` always answers, with the MTU it was given. -/
theorem config_new_mtu (mtu : Usize) : ∃ config, Config.new mtu = ok config ∧ config.mtu = mtu := by
  unfold Config.new
  exact ⟨_, rfl, rfl⟩

/-- `Ip::new` makes no layer below 68 octets, the least MTU of a link (RFC 791 section 3.2). -/
theorem new_none_below (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {config : Config}
    (low : config.mtu.val < 68) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.new mem config limits arenas = ok none := by
  obtain ⟨valid, run⟩ := IpLayerConfigValid.config_valid_total config
  cases valid with
  | true =>
    obtain ⟨_, settings⟩ := IpLayerConfigValid.config_valid_true.mp run
    have least : LINK_MTU_MIN.val ≤ config.mtu.val := settings.linkMtuLo
    rw [IpEffect.LINK_MTU_MIN_eq] at least
    have : 68 ≤ config.mtu.val := least
    omega
  | false =>
    rw [IpEffect.ip_new_eq, run, bind_ok]
    rfl

end IpLayerTop
