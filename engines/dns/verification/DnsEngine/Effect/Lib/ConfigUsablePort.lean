import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Config::usable_port`, the one place proofs read it

`usable_port port` says whether the resolver may send queries from local
port `port`: a reserved port (below 1024, other than 53) never; any other
port when it is not in the configured excluded ports. `usable_port_effect`
states a run as `UsablePortRun`; this file is the only proof that unfolds
`Config.usable_port`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {P X : Usize}

/-- What a run of `usable_port` answered: `false` for a reserved port; for
any other, `true` exactly when the excluded ports do not list it. -/
inductive UsablePortRun (c : Config P X) (port : U16) : Bool → Prop
  | reserved (low : port.val ≠ 53 ∧ port.val < 1024) : UsablePortRun c port false
  | listed {ex : Bool} (range : port.val = 53 ∨ 1024 ≤ port.val)
      (excluded : table.any table.PortIs.Insts.Fictionet_engine_dnsTableTestU16
        c.excluded c.excluded_count port = ok ex) :
      UsablePortRun c port (!ex)

private theorem usable_port_low (port : U16) (low : port.val ≠ 53 ∧ port.val < 1024) :
    ((port != 53#u16) && decide (port < 1024#u16)) = true := by
  have h53 : port ≠ 53#u16 := fun h => low.1 (by rw [h]; rfl)
  have hlt : port < 1024#u16 := by scalar_tac
  simp [h53, hlt]

private theorem usable_port_high (port : U16) (range : port.val = 53 ∨ 1024 ≤ port.val) :
    ((port != 53#u16) && decide (port < 1024#u16)) = false := by
  rw [Bool.and_eq_false_iff]
  rcases range with h53 | hge
  · left; simp [UScalar.eq_of_val_eq (by simpa using h53 : port.val = (53#u16).val)]
  · right; apply decide_eq_false; intro hlt; have : port.val < 1024 := by scalar_tac
    omega

private theorem usable_port_not (ex : Bool) : decide (¬ ex = true) = !ex := by
  cases ex <;> rfl

private theorem usable_port_of_run {c : Config P X} {port : U16} {b : Bool}
    (run : UsablePortRun c port b) : Config.usable_port c port = ok b := by
  unfold Config.usable_port
  cases run with
  | reserved low => simp only [usable_port_low port low, ↓reduceIte]
  | listed range excluded =>
    simp only [usable_port_high port range, Bool.false_eq_true, ↓reduceIte, excluded, bind_ok,
      usable_port_not]

private theorem run_of_usable_port {c : Config P X} {port : U16} {b : Bool}
    (h : Config.usable_port c port = ok b) : UsablePortRun c port b := by
  unfold Config.usable_port at h
  by_cases low : port.val ≠ 53 ∧ port.val < 1024
  · simp only [usable_port_low port low, ↓reduceIte] at h
    rw [← ok_inj h]; exact .reserved low
  · have range : port.val = 53 ∨ 1024 ≤ port.val := by omega
    simp only [usable_port_high port range, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ex, hex, h⟩ := bind_ok_inv h
    rw [← ok_inj h, usable_port_not]
    exact .listed range hex

/-- The effect lemma of `Config::usable_port`. -/
theorem usable_port_effect (c : Config P X) (port : U16) (b : Bool) :
    Config.usable_port c port = ok b ↔ UsablePortRun c port b :=
  ⟨run_of_usable_port, usable_port_of_run⟩

end DnsEffect.Lib
