import StackProofs.Top.Glue.PollEntryIpConfiguredInv
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollLowerStepReplay
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Effect.Ip.Deferred
import IpLayer.Top.SetNow

/-! The static IPv4 routes of the rules, the IPv6 next hop IP remembers (`IpSendLast6Fresh`), and the longest IPv6 payload. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section ConfiguredSendInv

variable {im : IpMemory}

/-- Convert live IPv4 route rows to the RFC static-route representation used by
`LongestPrefixRoute4`. -/
def staticRoutes4Of (r4 : List routes.Route4) : List StaticRoute4 :=
  r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Boundary freshness predicate for reading `s.host.last6` during IPv6 header
selection: vacuously true when `r6 = []` or `last6` is empty, and established
automatically by `Host.set_now` whenever `r6 ≠ []`. -/
def IpSendLast6Fresh (r6 : List routes.Route6) (s : StackDriven.IpState im) : Prop :=
  r6 ≠ [] → s.host.last6.2.2 = none ∨ s.host.now.val < s.host.last6_until.val

end ConfiguredSendInv

section Pmtu6

variable {im : IpMemory}

/-- Read the exact IPv6 path payload limit from the native MTU, payload cap and cache. -/
theorem ip_payload_max6_of_readback
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (mtu : 68 ≤ c.mtu.val) (pmax : PayloadMax c e4 e6 g4 g6 s q)
    (pmtu : Pmtu6Related (ipMem im) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem im) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) := by
  obtain ⟨entries, view, sameCount, records, bounds⟩ := pmtu
  let t := entries.val.take s.host.path_mtu_entries.2.val
  have size : t.length = q.pmtu6Slots := by
    simp [t, List.length_take, sameCount, Nat.min_eq_left view.fits]
  have width : q.pmtu6Slots ≤ 256 ^ 16 := by
    have hv := s.host.path_mtu_entries.2.hBounds
    rw [sameCount]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  let t' := IpLayerPmtu.held6 T s.host.config.path_mtu_expiry_ms.2 t
  have size' : t'.length = q.pmtu6Slots := by simp [t', IpLayerPmtu.held6_length, size]
  have records' : q.paths.paths = IpLayerPmtu.pmtuPaths t' := by
    cases learned : s.host.has_pmtu6
    · have unlearned : ∀ e ∈ t, e.mtu.val = 0 := fun e he => by
        rw [view.empty learned e he]; rfl
      have h1 := IpLayerPmtu.pmtuPaths_held6_of_unlearned (t := t) (now := q.aged)
        (expiry := s.host.config.path_mtu_expiry_ms.2) unlearned
      have h2 := IpLayerPmtu.pmtuPaths_held6_of_unlearned (t := t) (now := T.val)
        (expiry := s.host.config.path_mtu_expiry_ms.2) unlearned
      rw [h2, ← h1]; simpa [t, sameCount] using records
    · simpa [t', t, sameCount, aged learned] using records
  obtain ⟨r, hr, hrv⟩ := IpLayerPmtu.payload_max6_native (ipMem im) { s.host with now := T } entries view d
  refine ⟨r, hr, ?_⟩
  rw [sendLimit6_entry q size' width records' rfl]
  dsimp only at hrv ⊢
  have hslot := IpLayerPmtu.slotOf_natBytes q.pmtu6Slots d.val (by have := d.hmax; simpa using this)
  rw [hslot, sameCount, IpLayerPmtu.slot_held6]
  have hm2 := pmax.payload6
  have floor := pmax.mtu6_floor
  change r.val = (if IpLayerPmtu.holds6Spec (IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val))
      T s.host.config.path_mtu_expiry_ms.2
    then min ((IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val)).mtu.val - 40)
      s.host.payload_max.2.val
    else s.host.payload_max.2.val) at hrv
  by_cases holds : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val))
      T s.host.config.path_mtu_expiry_ms.2
  · have hin : d.val % s.host.path_mtu_entries.2.val < t.length := by
      by_contra hout
      have : IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val) = IpLayerPmtu.none6 := by
        unfold IpLayerPmtu.slot; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this] at holds; exact holds.1 rfl
    have bounds' : IpLayerPmtu.TableOk c.mtu.val t := by simpa [t, sameCount] using bounds
    have hbound := bounds' _ (IpLayerPmtu.slot_mem hin) holds.1
    simp only [holds, ↓reduceIte, holds.1] at hrv ⊢
    omega
  · simp only [holds, ↓reduceIte] at hrv ⊢
    simp only [show IpLayerPmtu.none6.mtu.val = 0 from rfl, ↓reduceIte]; omega

end Pmtu6

end StackGlue.Poll
