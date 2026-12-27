import IpLayer.Top.Join.ToldPathsOnly
import IpLayer.Top.Join.HostParts
import FictionetLayerIp.Groups.Ip_path_too_big
import CallTime
import Library

/-! # What `Ip::path_too_big` changes

`Ip::path_too_big` (what `Told<TooBig>::told` calls, `crates/layers/ip/src/lib.rs`) moves the clock (`Host::tick`) and
then lowers a path MTU of the ticked host, and changes nothing else (`told_paths_only`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem tick_ok (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    ∃ n1 h1, Host.tick mem h now = ok (n1, h1) := by
  unfold Host.tick
  rw [Machines.call_time_eq]
  simp only [bind_ok]
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- `path_too_big` changes only the ticked host's path MTUs. -/
theorem told_paths_only (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s₁ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now n1 : U64}
    {H1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t : fictionet_interface_datagrams.TooBig}
    (ht : Host.tick mem s.host now = ok (n1, H1)) (htold : Ip.path_too_big mem s now t = ok s₁) :
    s₁ = { s with host := withPaths H1 (hostPaths s₁.host) } := by
  unfold Ip.path_too_big at htold
  rw [ht] at htold
  simp only [bind_ok, Std.uncurry, lift] at htold
  split at htold
  · obtain ⟨T, hT, htold⟩ := Library.bind_ok_inv htold
    have hs := (lower_path_paths_only mem _ _ _).symm.trans hT
    rw [hT] at hs
    simp only [bind_ok] at hs
    have hTs := (Library.ok_inj hs).symm
    rw [← Library.ok_inj htold]
    exact congrArg (fun T' => { s with host := T' }) hTs
  · split at htold
    · obtain ⟨T, hT, htold⟩ := Library.bind_ok_inv htold
      have hs := (too_big6_paths_only mem _ _ _ _).symm.trans hT
      rw [hT] at hs
      simp only [bind_ok] at hs
      have hTs := (Library.ok_inj hs).symm
      rw [← Library.ok_inj htold]
      exact congrArg (fun T' => { s with host := T' }) hTs
    · rw [← Library.ok_inj htold]

end IpLayerTop
