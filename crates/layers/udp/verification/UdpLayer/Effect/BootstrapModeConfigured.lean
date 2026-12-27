import FictionetLayerUdp.Groups.memory_Memory
import UdpLayer.Record.Build.BootstrapMode
import Library

/-! # Effect of `BootstrapMode::configured`

The mode a new layer starts in is the memory's `BOOTSTRAP`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `configured` answers the memory's `BOOTSTRAP`, and only that. -/
theorem bootstrap_mode_configured_iff {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (mode : BootstrapMode X) :
    BootstrapMode.configured mem = ok mode ↔
      ∃ b, mem.BOOTSTRAP = ok b ∧ mode = UdpBuild.bootstrapMode b := by
  unfold BootstrapMode.configured
  constructor
  · intro run
    obtain ⟨b, read, run⟩ := Library.bind_ok_inv run
    exact ⟨b, read, (Library.ok_inj run).symm⟩
  · rintro ⟨b, read, rfl⟩
    rw [read, bind_ok]

end UdpEffect
