import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Age
import IpLayer.Lemmas.FrontFitting

/-! # The path-MTU clock at the invariant boundary (`Host::path_mtu_clock`)

`Stack::advance_clock` calls `Host::path_mtu_clock`, which moves the host's
clock to the call's time when a path MTU is learned (so the learned
estimates age by it) and does nothing otherwise. When it moves the clock to
`t`, one silent `age` event at `t` (`IpLayerAge.ip_age`) forgets the
estimates that expired by `t`, and `IpInv` holds of the moved host and the
aged state. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **`Host::path_mtu_clock` keeps `IpInv`.** It returns; it leaves the host
as it was, or it moves only the host's clock, to the later of the clock and
the call's time, and then one silent `age` event at that time steps the RFC
state to one `IpInv` relates the moved host to. -/
theorem ip_tick_keeps_inv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ host', Host.path_mtu_clock mem s.host now = ok host' ∧
      (host' = s.host ∨
        (host' = { s.host with now := host'.now } ∧
          host'.now.val = max s.host.now.val (min now.val (U64.max - 1)) ∧
          ∃ ev qa, IpLayerAge.AgeAt mem c e4 e6 g4 g6 { s with host := host' } q host'.now.val ev qa)) := by
  by_cases hactive : s.host.has_pmtu4 || s.host.has_pmtu6
  · obtain ⟨eff, h1, P⟩ := host_tick_val mem s.host now
    have hh1 := P.host_eq
    subst hh1
    have hbelow := hinv.nowBelowMax
    have hlt : eff.val < U64.max := by rw [P.eff_val]; omega
    have hge : s.host.now.val ≤ eff.val := by rw [P.eff_val]; omega
    have hinv1 := IpLayerV4.ipInv_with_now hinv eff hge hlt
    obtain ⟨ev, qa, A⟩ := IpLayerAge.ip_age hinv1 eff.val (Nat.le_trans hinv.agedLe hge) (Nat.le_refl _)
    refine ⟨{ s.host with now := eff }, ?_, Or.inr ⟨rfl, P.eff_val, ev, qa, A⟩⟩
    rw [IpLayerPmtu.path_mtu_clock_eq, hactive]
    simp [P.run]
  · have h4 : s.host.has_pmtu4 = false := by
      cases h : s.host.has_pmtu4
      · rfl
      · simp [h] at hactive
    have h6 : s.host.has_pmtu6 = false := by
      cases h : s.host.has_pmtu6
      · rfl
      · simp [h] at hactive
    exact ⟨s.host, IpLayerPmtu.path_mtu_clock_idle mem s.host now h4 h6, Or.inl rfl⟩

end IpLayerDriven
