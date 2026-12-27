import IpLayer.Top.Join.ReleaseToldParts
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerToldTooBig_told

/-! # Releasing a held datagram and being told `TooBig` commute

A join tells IP a lesson from above (`Told<TooBig>::told`, which is
`Ip::path_too_big`) and releases the datagram IP holds (`Holds::release`,
`crates/layers/ip/src/lib.rs`) in either order. Both move the clock to the same
time (`Host::tick` keeps the later of the clock and the call's time). The
lesson then lowers a path MTU and touches nothing else; the release answers
a refused datagram with an ICMP error, which reads no path MTU and changes
only the error rate limits and the ICMP messages owed, and lets the
reassembly slot go. So the two orders end in the same state, and each order
runs to the end exactly when the other does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **Release and told commute**: if telling IP `t` at `now` answers `s₁`
and releasing with `k` at `now` answers `s'`, from the same state `s`, then
releasing with `k` after the lesson and telling `t` after the release
answer the same state. -/
theorem ip_release_told_commute (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s₁ s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {t : fictionet_interface_datagrams.TooBig} {k : Option (Option Refused)}
    (htold : (Ip.Insts.Fictionet_coreLayerToldTooBig mem).told s now t = ok s₁)
    (hrel : (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused mem).release s now k = ok s') :
    ∃ s₂, (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused mem).release s₁ now k = ok s₂ ∧
      (Ip.Insts.Fictionet_coreLayerToldTooBig mem).told s' now t = ok s₂ := by
  change Ip.path_too_big mem s now t = ok s₁ at htold
  change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now k = ok s' at hrel
  change ∃ s₂, Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s₁ now k = ok s₂ ∧
    Ip.path_too_big mem s' now t = ok s₂
  obtain ⟨n1, H1, ht⟩ := tick_ok mem s.host now
  have hs₁ := told_paths_only mem ht htold
  generalize hostPaths s₁.host = pT at hs₁
  subst hs₁
  have hagain : Host.tick mem H1 now = ok (n1, H1) := tick_again mem ht H1 rfl
  by_cases hrefuse : s.reasm.holding < s.reasm.count ∧ ∃ w, k = some (some w)
  · obtain ⟨hh, w, rfl⟩ := hrefuse
    have hs' := release_owed_only mem hh ht hrel
    generalize hostOwed s'.host = oR at hs'
    generalize s'.reasm = R at hs'
    subst hs'
    refine ⟨{ s with host := withOwed (withPaths H1 pT) oR, reasm := R }, ?_, ?_⟩
    · rw [release_paths mem s H1 pT now,
        release_ticked mem (x := s) (y := { s with host := H1 }) w rfl hh ht hagain, hrel]
      simp only [bind_ok]
    · have e := told_owed mem { s with reasm := R } H1 oR now t
      have e' : Ip.path_too_big mem { s with host := withOwed H1 oR, reasm := R } now t =
          Std.bind (Ip.path_too_big mem { s with reasm := R, host := H1 } now t)
            (fun z => ok { z with host := withOwed z.host oR }) := e
      rw [e', told_ticked mem (x := s) (y := { s with reasm := R, host := H1 }) t ht hagain, htold]
      simp only [bind_ok]
  · have hk : ∀ w, s.reasm.holding < s.reasm.count → k ≠ some (some w) :=
      fun w hh hw => hrefuse ⟨hh, w, hw⟩
    have hkeep := release_host mem s s.host now k hk
    have hkeep' : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now k =
        Std.bind (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now k)
          (fun z => ok { z with host := s.host }) := hkeep
    rw [hrel] at hkeep'
    simp only [bind_ok] at hkeep'
    have hs'eq := Library.ok_inj hkeep'
    have hhost : s'.host = s.host := by rw [hs'eq]
    refine ⟨{ s' with host := withPaths H1 pT }, ?_, ?_⟩
    · rw [release_host mem s (withPaths H1 pT) now k hk, hrel]
      simp only [bind_ok]
    · have hy : Host.tick mem s'.host now = ok (n1, H1) := by
        rw [hhost]
        exact ht
      rw [told_ticked mem (x := s) (y := s') t ht hy, htold]
      simp only [bind_ok]

#print axioms ip_release_told_commute

end IpLayerTop
