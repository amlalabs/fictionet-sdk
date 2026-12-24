import StackProofs.Top.Accept.BaseAsAsked
import IpLayer.Top.PathMtuExpiry

/-! # IP's settings as asked are the start model's -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {start : PublicNetStart p state} {s : Settings} {m : PublicModel p}

/-- IP's settings are the base's: the fixed fields, the device's loopback, the MTU and the ten minutes. -/
theorem MadeAsAsked.base_ip {o : Offsets} (asked : MadeAsAsked o start s) (initial : p.InitialModel start m) :
    s.ip = m.base.ipCfg := by
  obtain ⟨caps, most, capable, -, -, -, ip⟩ := asked.device
  obtain ⟨caps', mtu, capable', mtuVal, cfg⟩ := initial.ipCfg
  cases Library.ok_inj (capable.symm.trans capable')
  have same : s.ip.mtu = mtu := UScalar.eq_of_val_eq (by rw [asked.ipMtu, asked.base_mtu initial, mtuVal])
  have expiry : fictionet_layer_ip.PATH_MTU_EXPIRY_MS = 600000#u64 :=
    UScalar.eq_of_val_eq IpLayerTop.path_mtu_expiry_ms_val
  rw [ip, cfg, same, asked.expiry]
  unfold initStackIpConfig
  rw [expiry]

#print axioms MadeAsAsked.base_ip

end StackAccept
