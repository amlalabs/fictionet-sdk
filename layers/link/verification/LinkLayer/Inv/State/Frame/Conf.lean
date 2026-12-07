import LinkLayer.Inv.State.Invariant
import PartFrame
import LinkLayer.Record.Link
import LinkLayer.Record.Spec

/-! # Frame for `StateInv`: static configuration

`ConfFld` names each field of `LinkLayerState.StateInv` in this group, with
`holds` (the field's statement, word for word), `reads` and `specReads`
(the native and RFC-state parts it reads), `ofInv`, and `frame`: a
field holds after any step that keeps every part it reads. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host
open LinkLayerState LinkRecord

set_option autoImplicit false
open PartFrame

namespace LinkStateFrame

/-- One field of `StateInv` in this group. -/
inductive ConfFld where
  | medium | receiveLimitEq | deviceMtuEq | stationDeviceMtuEq | deviceMtuBounds
  | configuredMtuBound | stationHrd | stationHw | stationMac | stationActive | stationPromisc
  | stationTimeout | stationBroadcasts | keepMsEq | transmitsEq | dadOne | loopbackC | loopbackS
  | timerSlackEq | bareIpFalse | maxAddrs4Eq | maxAddrs6Eq | maxRoutersEq | maxOwedUpEq | upwardNoticesLe
  | maxResolutionOwedUpEq | supportsLifetimesEq | unreachableEq | unreachablePos
  | answerOnlyKnownNsEq | allowClaimEvictionEq
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def ConfFld.reads : ConfFld → List Part
  | .medium => [.medium]
  | .receiveLimitEq => [.receiveLimit]
  | .deviceMtuEq => [.deviceMtu]
  | .stationDeviceMtuEq => [.deviceMtu]
  | .deviceMtuBounds => [.deviceMtu]
  | .configuredMtuBound => []
  | .stationHrd => []
  | .stationHw => [.address]
  | .stationMac => [.address]
  | .stationActive => []
  | .stationPromisc => []
  | .stationTimeout => [.keepMs]
  | .stationBroadcasts => [.ipv4Broadcasts, .broadcastsLen]
  | .keepMsEq => [.keepMs]
  | .unreachableEq => [.unreachableMs]
  | .unreachablePos => [.unreachableMs]
  | .transmitsEq => [.ndDadTransmits]
  | .dadOne => [.ndDadTransmits]
  | .loopbackC => []
  | .loopbackS => [.ndLoopback]
  | .timerSlackEq => []
  | .bareIpFalse => []
  | .maxAddrs4Eq => []
  | .maxAddrs6Eq => []
  | .maxRoutersEq => []
  | .maxOwedUpEq => [.upwardNotices]
  | .upwardNoticesLe => [.upwardNotices]
  | .maxResolutionOwedUpEq => []
  | .supportsLifetimesEq => []
  | .answerOnlyKnownNsEq => []
  | .allowClaimEvictionEq => []

/-- The `SpecPart`s of the RFC state that each field reads. -/
def ConfFld.specReads : ConfFld → List SpecPart
  | .medium => []
  | .receiveLimitEq => []
  | .deviceMtuEq => []
  | .stationDeviceMtuEq => []
  | .deviceMtuBounds => []
  | .configuredMtuBound => []
  | .stationHrd => []
  | .stationHw => []
  | .stationMac => []
  | .stationActive => []
  | .stationPromisc => []
  | .stationTimeout => []
  | .stationBroadcasts => []
  | .keepMsEq => []
  | .unreachableEq => []
  | .unreachablePos => []
  | .transmitsEq => []
  | .dadOne => []
  | .loopbackC => []
  | .loopbackS => []
  | .timerSlackEq => []
  | .bareIpFalse => []
  | .maxAddrs4Eq => []
  | .maxAddrs6Eq => []
  | .maxRoutersEq => []
  | .maxOwedUpEq => []
  | .upwardNoticesLe => []
  | .maxResolutionOwedUpEq => []
  | .supportsLifetimesEq => []
  | .answerOnlyKnownNsEq => []
  | .allowClaimEvictionEq => []

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def ConfFld.Touched (f : ConfFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

/-- Each field's exact statement in `StateInv`. -/
def ConfFld.holds (f : ConfFld) (c : _root_.Link.Calls.Config) (s : ArrayLink) (_q : _root_.Link.Calls.State) : Prop :=
  match f with
  | .medium => s.medium = .Ethernet
  | .receiveLimitEq => s.receive_limit = core.num.Usize.MAX
  | .deviceMtuEq => c.deviceMtu = s.device_mtu.val
  | .stationDeviceMtuEq => c.station.deviceMtu = s.device_mtu.val
  | .deviceMtuBounds => 1280 ≤ s.device_mtu.val ∧ s.device_mtu.val ≤ 65535
  | .configuredMtuBound => c.configuredMtuBound = true
  | .stationHrd => c.station.st.hrd = 1
  | .stationHw => c.station.st.hw = s.address.val.map _root_.Link.ofWire
  | .stationMac => c.station.recog.station = macOf s.address
  | .stationActive => c.station.recog.active = _root_.Link.Eth.isGroup
  | .stationPromisc => c.station.recog.promiscuous = false
  | .stationTimeout => c.station.timeout = s.keep_ms.val
  | .stationBroadcasts => ArpBroadcastsAgree s c.station
  | .keepMsEq => s.keep_ms = KEEP_MS
  | .unreachableEq => c.unreachableMs = s.unreachable_ms.val
  | .unreachablePos => 0 < s.unreachable_ms.val
  | .transmitsEq => c.transmits = s.nd.dad_transmits.val
  | .dadOne => s.nd.dad_transmits = 1#u8
  | .loopbackC => c.loopback = false
  | .loopbackS => s.nd.loopback = .No
  | .timerSlackEq => c.timerSlack = 1000
  | .bareIpFalse => c.bareIp = false
  | .maxAddrs4Eq => c.maxAddrs4 = some 4
  | .maxAddrs6Eq => c.maxAddrs6 = some 4
  | .maxRoutersEq => c.maxRouters = some 2
  | .maxOwedUpEq => c.maxOwedUp = some s.upward_notices.val
  | .maxResolutionOwedUpEq => c.resolutionOwedUp = some 32
  | .upwardNoticesLe => s.upward_notices.val ≤ 16
  | .supportsLifetimesEq => c.supportsLifetimes = false
  | .answerOnlyKnownNsEq => c.answerOnlyKnownNs = true
  | .allowClaimEvictionEq => c.allowClaimEviction = true

/-- Every field of this group holds of a state satisfying `StateInv`. -/
theorem ConfFld.ofInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (h : StateInv c s q) :
    ∀ f : ConfFld, f.holds c s q := by
  intro f
  cases f with
  | medium => exact h.medium
  | receiveLimitEq => exact h.receive_limit_eq
  | deviceMtuEq => exact h.device_mtu_eq
  | stationDeviceMtuEq => exact h.station_device_mtu_eq
  | deviceMtuBounds => exact h.device_mtu_bounds
  | configuredMtuBound => exact h.configured_mtu_bound
  | stationHrd => exact h.station_hrd
  | stationHw => exact h.station_hw
  | stationMac => exact h.station_mac
  | stationActive => exact h.station_active
  | stationPromisc => exact h.station_promisc
  | stationTimeout => exact h.station_timeout
  | stationBroadcasts => exact h.station_broadcasts
  | keepMsEq => exact h.keep_ms_eq
  | unreachableEq => exact h.unreachable_eq
  | unreachablePos => exact h.unreachable_pos
  | transmitsEq => exact h.transmits_eq
  | dadOne => exact h.dad_one
  | loopbackC => exact h.loopback_c
  | loopbackS => exact h.loopback_s
  | timerSlackEq => exact h.timerSlack_eq
  | bareIpFalse => exact h.bareIp_false
  | maxAddrs4Eq => exact h.maxAddrs4_eq
  | maxAddrs6Eq => exact h.maxAddrs6_eq
  | maxRoutersEq => exact h.maxRouters_eq
  | maxOwedUpEq => exact h.maxOwedUp_eq
  | maxResolutionOwedUpEq => exact h.maxResolutionOwedUp_eq
  | upwardNoticesLe => exact h.upward_notices_le
  | supportsLifetimesEq => exact h.supportsLifetimes_eq
  | answerOnlyKnownNsEq => exact h.answerOnlyKnownNs_eq
  | allowClaimEvictionEq => exact h.allowClaimEviction_eq

/-- A field holds after a step that keeps every part it reads. -/
theorem ConfFld.frame (f : ConfFld) {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State}
    (ha : LinkAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds c s q) : f.holds c s' q' := by
  cases f with
  | medium =>
    have e0 : s'.medium = s.medium := ha .medium (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | receiveLimitEq =>
    have e0 : s'.receive_limit = s.receive_limit := ha .receiveLimit (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | deviceMtuEq =>
    have e0 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | stationDeviceMtuEq =>
    have e0 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | deviceMtuBounds =>
    have e0 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | configuredMtuBound =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | stationHrd =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | stationHw =>
    have e0 : s'.address = s.address := ha .address (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | stationMac =>
    have e0 : s'.address = s.address := ha .address (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | stationActive =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | stationPromisc =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | stationTimeout =>
    have e0 : s'.keep_ms = s.keep_ms := ha .keepMs (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | stationBroadcasts =>
    have e0 : s'.ipv4_broadcasts = s.ipv4_broadcasts := ha .ipv4Broadcasts (by decide)
    have e1 : s'.broadcasts_len = s.broadcasts_len := ha .broadcastsLen (by decide)
    simp only [ConfFld.holds] at h ⊢
    unfold ArpBroadcastsAgree at h ⊢
    simp only [e0, e1]
    exact h
  | keepMsEq =>
    have e0 : s'.keep_ms = s.keep_ms := ha .keepMs (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | unreachableEq =>
    have e0 : s'.unreachable_ms = s.unreachable_ms := ha .unreachableMs (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | unreachablePos =>
    have e0 : s'.unreachable_ms = s.unreachable_ms := ha .unreachableMs (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | transmitsEq =>
    have e0 : s'.nd.dad_transmits = s.nd.dad_transmits := ha .ndDadTransmits (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | dadOne =>
    have e0 : s'.nd.dad_transmits = s.nd.dad_transmits := ha .ndDadTransmits (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | loopbackC =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | loopbackS =>
    have e0 : s'.nd.loopback = s.nd.loopback := ha .ndLoopback (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | timerSlackEq =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | bareIpFalse =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | maxAddrs4Eq =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | maxAddrs6Eq =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | maxRoutersEq =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | maxOwedUpEq =>
    have e0 : s'.upward_notices = s.upward_notices := ha .upwardNotices (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | upwardNoticesLe =>
    have e0 : s'.upward_notices = s.upward_notices := ha .upwardNotices (by decide)
    simp only [ConfFld.holds] at h ⊢
    simp only [e0]
    exact h
  | maxResolutionOwedUpEq =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | supportsLifetimesEq =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | answerOnlyKnownNsEq =>
    simp only [ConfFld.holds] at h ⊢
    exact h
  | allowClaimEvictionEq =>
    simp only [ConfFld.holds] at h ⊢
    exact h

end LinkStateFrame
