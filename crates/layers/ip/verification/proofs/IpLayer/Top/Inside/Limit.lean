import IpLayer.Top.Form.InHost

/-! # Without the sizes that the host learned, the MTU of the host is the limit of a send

`State.withoutSizes` is what a send inside the host starts from. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {cfg : HostConfig} {q : State}

theorem sendLimit4_withoutSizes {req : Send} (four : req.ipv6 = false) (plain : cfg.discover4 = false) :
    sendLimit4 cfg q.withoutSizes.paths q.withoutSizes.pmtu4 req ≤ cfg.mtu4 ∧
      min cfg.mtu4 65535 ≤ sendLimit4 cfg q.withoutSizes.paths q.withoutSizes.pmtu4 req := by
  have all : sendLimit4 cfg q.withoutSizes.paths q.withoutSizes.pmtu4 req = cfg.mtu4 := by
    simp [sendLimit4, HostPaths.sendLimit, discovers, sendKey, four, plain, Pmtu4Cache.limit, State.withoutSizes, Pmtu4Cache.empty]
  exact ⟨all.le, all ▸ min_le_left _ _⟩

/-- So no estimate is locked at its floor (RFC 1191 3). -/
theorem floorHeld_withoutSizes {keep : Nat → Bool} {destination : BitVec 32} :
    (q.withoutSizes.pmtu4.keep keep).floorHeld destination = false := by
  simp [Pmtu4Cache.floorHeld, Pmtu4Cache.keep, Pmtu4Cache.empty, State.withoutSizes]

theorem sendLimit6_withoutSizes {key : PathKey} (six : key.ipv6 = true) (finds : cfg.discover6 = true) :
    q.withoutSizes.paths.sendLimit (q.withoutSizes.cfg6 cfg) key = cfg.mtu6 := by
  simp [HostPaths.sendLimit, discovers, six, finds, HostPaths.estimate,
    HostPaths.pmtuOf, HostPaths.pathOf, State.withoutSizes, firstHopMtu, State.cfg6, HostConfig.withLinkMtu6]

end IpLayerTop
