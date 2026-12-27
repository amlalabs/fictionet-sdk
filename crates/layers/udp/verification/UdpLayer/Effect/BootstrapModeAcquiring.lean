import FictionetLayerUdp.Groups.memory_Memory
import Library
import FictionetLayerUdp.Groups.BootstrapMode_acquiring

/-! # `BootstrapMode::acquiring`, the one place proofs read it

`BootstrapMode::acquiring` reads `mem.BOOTSTRAP` and returns `true` when both
`mem.BOOTSTRAP` and `self.mode` are `Bootstrap.Acquiring`, and `false`
otherwise.

`bootstrap_mode_acquiring_effect` states its run as `BootstrapModeAcquiringRun`. This is the only file that unfolds
`BootstrapMode.acquiring`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether a `Bootstrap` value is `Bootstrap.Acquiring`. -/
def isBootstrapAcquiring : Bootstrap → Bool
  | .Off => false
  | .Acquiring => true

/-- What a run of `BootstrapMode::acquiring` answers. -/
inductive BootstrapModeAcquiringRun {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (self : BootstrapMode X) : Bool → Prop
  /-- Memory's `BOOTSTRAP` constant is `Off`: returns `false`. -/
  | disabled (boot_off : mem.BOOTSTRAP = ok .Off) :
      BootstrapModeAcquiringRun mem self false
  /-- Memory's `BOOTSTRAP` constant is `Acquiring`: returns `isBootstrapAcquiring self.mode`. -/
  | enabled (boot_on : mem.BOOTSTRAP = ok .Acquiring) :
      BootstrapModeAcquiringRun mem self (isBootstrapAcquiring self.mode)

theorem bootstrap_mode_acquiring_to_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {self : BootstrapMode X} {out : Bool}
    (h : BootstrapMode.acquiring mem self = ok out) :
    BootstrapModeAcquiringRun mem self out := by
  unfold BootstrapMode.acquiring at h
  obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv h
  cases b with
  | Off =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
    subst h1
    exact .disabled hb
  | Acquiring =>
    simp only [bind_ok, ↓reduceIte] at h1
    cases hm : self.mode with
    | Off =>
      simp only [hm, Result.ok.injEq] at h1
      subst h1
      simpa [hm, isBootstrapAcquiring] using BootstrapModeAcquiringRun.enabled (self := self) hb
    | Acquiring =>
      simp only [hm, Result.ok.injEq] at h1
      subst h1
      simpa [hm, isBootstrapAcquiring] using BootstrapModeAcquiringRun.enabled (self := self) hb

theorem bootstrap_mode_acquiring_of_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {self : BootstrapMode X} {out : Bool}
    (run : BootstrapModeAcquiringRun mem self out) :
    BootstrapMode.acquiring mem self = ok out := by
  unfold BootstrapMode.acquiring
  match run with
  | .disabled (boot_off := hb) =>
    rw [hb, bind_ok]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  | .enabled (boot_on := hb) =>
    rw [hb, bind_ok]
    simp only [bind_ok, ↓reduceIte]
    cases self.mode <;> rfl

/-- `BootstrapMode::acquiring` returns `out` if and only if a
`BootstrapModeAcquiringRun` yields `out`. -/
theorem bootstrap_mode_acquiring_effect {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (self : BootstrapMode X) (out : Bool) :
    BootstrapMode.acquiring mem self = ok out ↔
      BootstrapModeAcquiringRun mem self out :=
  ⟨bootstrap_mode_acquiring_to_run, bootstrap_mode_acquiring_of_run⟩

end UdpEffect
