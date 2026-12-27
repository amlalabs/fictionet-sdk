import IpLayer.Effect.V4.DeliverIcmp
import IpLayer.Top.Routed.SettleOwed

/-! # The clock of a host moves as an IPv4 message moves it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The clock moves to `now`, and never back. The host owes what it owed, and its Redirect stays. -/
theorem RoutedInv.ticks4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ host, IpEffect.ticked4 mem s.host now = ok host ∧ host.now.val = max (callNow now).val s.host.now.val ∧
      host.address_limits = s.host.address_limits ∧ host.icmp = s.host.icmp ∧
      host.ident4 = s.host.ident4 ∧ redirOf host = redirOf s.host ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q := by
  obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
  obtain rfl := tick.host_eq
  have value := tick.eff_val
  have below := inv.nowBelowMax
  have ticked := inv.withNow (now := eff) (by omega) (by omega)
  unfold IpEffect.ticked4
  rw [tick.run, bind_ok]
  by_cases routed : (s.host.routes4_len != 0#usize) = true
  · have run := set_now_route_cache_eq mem { s.host with now := eff } eff
    refine ⟨_, (ite_eq_left routed).trans run, ?_, rfl, rfl, rfl, rfl, (ticked.set_now run).1⟩
    rw [set_now_now_val mem _ _ _ run, callNow_val, callNow_val]
    dsimp only
    omega
  · exact ⟨_, ite_eq_right routed, by rw [callNow_val]; dsimp only; omega, rfl, rfl, rfl, rfl, ticked⟩

end IpLayerTop
