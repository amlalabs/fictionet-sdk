import IpLayer.Effect.Configured
import IpLayer.Lemmas.Pmtu
import IpLayer.Top.Idle

/-! # What the first `Ip::configured` and `Ip::configure6` make of a new layer -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {config : Config} {limits : memory.Limits} {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- `Ip::configured` changes nothing of a layer just made. -/
theorem configured_of_new (run : Ip.new mem config limits arenas = ok (some s)) : Ip.configured mem s = ok s := by
  cases IpEffect.ip_new_to_run mem config limits arenas (some s) run with
  | created _ _ _ _ newHost _ hostEq _ deferredEq retryEq =>
  obtain ⟨witness, made⟩ := (IpEffect.host_new_effect ..).mp newHost
  obtain ⟨mtu, asked, value⟩ := IpLayerPmtu.host_mtu6_spec mem (IpEffect.clearedHost s.host)
  have own : mtu = config.mtu := UScalar.eq_of_val_eq (by rw [value, hostEq, made.outEq]; rfl)
  refine IpEffect.configured_of_run mem s s (w := ⟨witness.payloadMax.1, witness.payloadMax.2, mtu,
    witness.payloadMax.1, witness.payloadMax.2⟩) ⟨?_, asked, own ▸ made.payloadCall, ?_⟩
  · rw [hostEq, made.outEq]; exact made.payloadCall
  · obtain ⟨host, reasm, failed, deferred, retry⟩ := s
    dsimp only at hostEq deferredEq retryEq
    subst hostEq deferredEq retryEq
    rw [made.outEq]; rfl

/-- `Ip::configure6` with no address and no router only counts a change. -/
theorem configure6_of_new (new : Ip.new mem config limits arenas = ok (some s)) (no_router : config.gateway6 = 0#u128)
    {none_ : Slice Cidr6} (empty : none_.val = []) (now : U64) :
    Ip.configure6 mem s now none_ 0#u128 =
      ok { s with host := { s.host with six := { s.host.six with changes := 1#u64 } } } := by
  have idle := Idle.of_new new
  cases IpEffect.ip_new_to_run mem config limits arenas (some s) new with
  | created _ _ _ _ hostNew _ hostEq _ _ _ _ _ =>
  obtain ⟨_, made⟩ := (IpEffect.host_new_effect ..).mp hostNew
  have six : s.host.six = NO_CONFIGURED6 := by rw [hostEq, made.outEq]; simp [IpEffect.hostNewState, no_router, NO_CONFIGURED6]
  have blank : { s.host with v6_len := 0#usize, six := { s.host.six with len := 0#usize, gateway := 0#u128 } } = s.host := by
    rw [six, hostEq, made.outEq]
    simp [IpEffect.hostNewState, no_router, NO_CONFIGURED6]
  have holds (deprecated : Bool) : Host.hold6 mem s.host deprecated = ok s.host := by
    unfold Host.hold6
    rw [Host.hold6_loop]
    have none_held : ¬ 0#usize < s.host.six.len := by rw [six]; simp [NO_CONFIGURED6]
    simp only [none_held, ↓reduceIte, bind_ok]
    rfl
  refine (IpLayerSix.configure6_stages mem).mpr ⟨s.host.six, 0#usize, ?_, (IpLayerSix.apply6_stages mem).mpr
    ⟨s.host, s.host, _, (congrArg (Host.hold6 mem · false) blank).trans (holds false), holds true,
      by rw [ite_eq_left idle.owes.2], ?_⟩⟩
  · rw [Ip.configure6_loop, IpEffect.CONFIGURED6_eq]
    simp [Slice.len, empty]
  · rw [IpLayerSix.routedSix, IpLayerSix.gatewayOf, six, hostEq, made.outEq]
    simp only [IpEffect.hostNewState, NO_CONFIGURED6, no_router]
    simp
    exact ⟨by rw [← no_router], by decide⟩

end IpLayerTop
