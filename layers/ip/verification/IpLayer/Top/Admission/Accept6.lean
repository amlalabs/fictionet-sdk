import IpLayer.Top.Form.Taken

/-! # What a host with an address taken in accepts over IPv6: its headers are read as before -/

open Aeneas Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

private theorem optionsRaw_same {cfg other : HostConfig}
    (options : cfg.knownOption6 = other.knownOption6) (p : Bytes) (group hopByHop : Bool) :
    ∀ fuel pos stop, Host.optionsRaw cfg p group hopByHop fuel pos stop =
      Host.optionsRaw other p group hopByHop fuel pos stop
  | 0, _, _ => rfl
  | fuel + 1, pos, stop => by
    unfold Host.optionsRaw
    have ih := fun a => optionsRaw_same options p group hopByHop fuel a stop
    simp only [options, ih]

private theorem options_same {cfg other : HostConfig}
    (options : cfg.knownOption6 = other.knownOption6) (p : Bytes) (group hopByHop : Bool)
    (fuel pos stop : Nat) :
    Host.options cfg p group hopByHop fuel pos stop =
      Host.options other p group hopByHop fuel pos stop := by
  simp only [Host.options, optionsRaw_same options]

private theorem walk_same {cfg other : HostConfig} (options : cfg.knownOption6 = other.knownOption6)
    (uppers : cfg.upper6 = other.upper6) (p : Bytes) (limit : Nat) (group : Bool) :
    ∀ fuel next pos field first, walk cfg p limit group fuel next pos field first =
      walk other p limit group fuel next pos field first
  | 0, _, _, _, _ => rfl
  | fuel + 1, next, pos, field, first => by
    unfold walk
    have ih := fun a b c d => walk_same options uppers p limit group fuel a b c d
    simp only [ih, options_same options, uppers]

/-- How a packet's headers are read depends on the options and upper layers known, nothing else. -/
theorem walkFrom_same {cfg other : HostConfig} (options : cfg.knownOption6 = other.knownOption6)
    (uppers : cfg.upper6 = other.upper6) : walkFrom cfg = walkFrom other := by
  funext p limit next pos field first
  exact walk_same options uppers p limit _ _ next pos field first

theorem walkFrom_taking {cfg : HostConfig} {taken : TakenAddress} :
    walkFrom (hostConfigTaking cfg taken) = walkFrom cfg := walkFrom_same rfl rfl

theorem walkFrom_withStatic {cfg : HostConfig} {sg4 : Option U32} {sg6 : Option U128} :
    walkFrom (hostConfigWithStatic cfg sg4 sg6) = walkFrom cfg := walkFrom_same rfl rfl

/-- What a host accepts does not depend on its default routers. -/
theorem accepted6_hostConfigWithStatic_iff (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (p : Bytes) (pr pos : Nat) :
    Accepted6 (hostConfigWithStatic cfg sg4 sg6) p pr pos ↔ Accepted6 cfg p pr pos := by
  unfold Accepted6
  rw [walkFrom_withStatic]
  rfl

private theorem firstHeaderEnd_same {cfg other : HostConfig}
    (read : protocolConfig6 cfg = protocolConfig6 other) (p : List UInt8) (limit : Nat) :
    ∀ fuel next pos, firstHeaderEnd cfg p limit fuel next pos = firstHeaderEnd other p limit fuel next pos
  | 0, _, _ => rfl
  | fuel + 1, next, pos => by
    unfold firstHeaderEnd
    have ih := fun a b => firstHeaderEnd_same read p limit fuel a b
    simp only [ih, read]

/-- Which fragments are kept depends on the protocols known, nothing else. -/
theorem queueable_same {cfg other : HostConfig} (read : protocolConfig6 cfg = protocolConfig6 other)
    {p : List UInt8} {limit pos : Nat} : Queueable cfg p limit pos ↔ Queueable other p limit pos := by
  unfold Queueable headersIncluded
  rw [firstHeaderEnd_same read]

theorem queueable_taking {cfg : HostConfig} {taken : TakenAddress} {p : List UInt8} {limit pos : Nat} :
    Queueable (hostConfigTaking cfg taken) p limit pos ↔ Queueable cfg p limit pos := queueable_same (by rfl)

/-- The wider host accepts the same protocols, at the same places, as the configured one. -/
theorem accepted6_taking {cfg : HostConfig} {taken : TakenAddress} {p : Bytes}
    {protocol pos : Nat} :
    Accepted6 (hostConfigTaking cfg taken) p protocol pos ↔
      WellFormed6 p ∧ Addressed6 (hostConfigTaking cfg taken) p ∧
        walkFrom cfg p (limit6 p) (v6NextHeader p) 40 6 true = .upper protocol pos := by
  unfold Accepted6
  rw [walkFrom_taking]
  exact Iff.rfl

end IpLayerTop
