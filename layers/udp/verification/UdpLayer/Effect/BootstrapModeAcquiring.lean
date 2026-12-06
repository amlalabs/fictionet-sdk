import FictionetLayerUdp.Groups.memory_Memory
import Library

/-! # `BootstrapMode::acquiring`, the one place proofs read it

`BootstrapMode::acquiring` reads `mem.BOOTSTRAP` and returns `true` when both
`mem.BOOTSTRAP` and `self.mode` are `Bootstrap.Acquiring`, and `false`
otherwise.

`bootstrap_mode_acquiring_effect` states its run as `BootstrapModeAcquiringRun`,
carrying the one step the call takes. This is the only file that unfolds
`BootstrapMode.acquiring`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether a `Bootstrap` value is `Bootstrap.Acquiring`. -/
def isBootstrapAcquiring : Bootstrap → Bool
  | .Off => false
  | .Acquiring => true

/-- What a run of `BootstrapMode::acquiring` answers and the step it takes. -/
inductive BootstrapModeAcquiringRun {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (self : BootstrapMode X) : Bool → Nat → Prop
  /-- Memory's `BOOTSTRAP` constant is `Off`: returns `false`. -/
  | disabled (boot_off : mem.BOOTSTRAP = ok .Off) :
      BootstrapModeAcquiringRun mem self false 1
  /-- Memory's `BOOTSTRAP` constant is `Acquiring`: returns `isBootstrapAcquiring self.mode`. -/
  | enabled (boot_on : mem.BOOTSTRAP = ok .Acquiring) :
      BootstrapModeAcquiringRun mem self (isBootstrapAcquiring self.mode) 1

/-- Every run of `BootstrapMode::acquiring` produces the same boolean and step count. -/
theorem BootstrapModeAcquiringRun.det {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {self : BootstrapMode X}
    {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : BootstrapModeAcquiringRun mem self b1 s1)
    (r2 : BootstrapModeAcquiringRun mem self b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .disabled (boot_off := h1) =>
    match r2 with
    | .disabled .. => exact ⟨rfl, rfl⟩
    | .enabled (boot_on := h2) => rw [h1, Result.ok.injEq] at h2; cases h2
  | .enabled (boot_on := h1) =>
    match r2 with
    | .disabled (boot_off := h2) => rw [h1, Result.ok.injEq] at h2; cases h2
    | .enabled .. => exact ⟨rfl, rfl⟩

theorem bootstrap_mode_acquiring_to_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {self : BootstrapMode X} {out : Bool}
    (h : BootstrapMode.acquiring mem self = ok out) :
    BootstrapModeAcquiringRun mem self out 1 := by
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
    {mem : memory.Memory X M P R AD} {self : BootstrapMode X} {out : Bool} {steps : Nat}
    (run : BootstrapModeAcquiringRun mem self out steps) :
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
      BootstrapModeAcquiringRun mem self out 1 :=
  ⟨bootstrap_mode_acquiring_to_run, bootstrap_mode_acquiring_of_run⟩

end UdpEffect
