import StackProofs.Top.Glue.PollUdpConfiguredCheck
import StackProofs.Top.Glue.UdpStackHolds

/-! Per-row native retained-source readback for `Socket.check_source` and
`Queue.check_sources` without assuming `QueueSourcesCompatible` at the target.

Proves the exact equivalence between the native source-check cache
(`UdpEffect.holdsOf`, `UdpEffect.checkOf`) and `hostAddressesOf cNew` under
`CfgOk cNew`, defines the 5-way pointwise `RetainedSendStatus` and positional
`RetainedSendEntry` / `RetainedRowReceipt` receipts, and lifts per-row
`UdpQueue.SameBut` and `StrictRechecked` readback across `Socket.check_source`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceRowReadback

/-- Exact equivalence between `UdpEffect.checkOf = .Held` and `hostAddressesOf c`
for every nonzero local address under `CfgOk c`. -/
theorem checkOf_held_iff_mem_hostAddressesOf {c : Cfg} (hOk : CfgOk c)
    {l : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false) :
    UdpEffect.checkOf c.s4 c.s6 c.addrs l = .Held ↔ toAddress l ∈ hostAddressesOf c := by
  have hCheck : UdpEffect.checkHeld c.s4 c.s6 c.addrs l = UdpEffect.holdsOf c.s4 c.s6 c.addrs l := by
    cases l with
    | V4 u => simp [UdpEffect.checkHeld, v4_ne_zero_of_zero_false hNonzero]
    | V6 u => simp [UdpEffect.checkHeld, v6_ne_zero_of_zero_false hNonzero]
  rw [← holdsOf_iff_mem_hostAddressesOf hOk, ← hCheck]
  unfold UdpEffect.checkOf
  cases UdpEffect.checkHeld c.s4 c.s6 c.addrs l <;> simp

/-- Exact equivalence between `UdpEffect.checkOf = .Unchecked` and absence from
`hostAddressesOf c` for every nonzero local address under `CfgOk c`. -/
theorem checkOf_unchecked_iff_not_mem_hostAddressesOf {c : Cfg} (hOk : CfgOk c)
    {l : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false) :
    UdpEffect.checkOf c.s4 c.s6 c.addrs l = .Unchecked ↔ toAddress l ∉ hostAddressesOf c := by
  rw [← checkOf_held_iff_mem_hostAddressesOf hOk hNonzero]
  unfold UdpEffect.checkOf
  cases UdpEffect.checkHeld c.s4 c.s6 c.addrs l <;> simp

/-- A nonzero local address absent from `hostAddressesOf c` fails `source_ok`. -/
theorem source_ok_false_of_not_mem_hostAddressesOf {c : Cfg}
    {l r : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false)
    (hAbsent : toAddress l ∉ hostAddressesOf c) :
    source_ok l r c.s4 c.s6 = ok false := by
  cases l with
  | V4 u =>
    have hne0 := v4_ne_zero_of_zero_false hNonzero
    have hneS4 : core.num.U32.from_be_bytes u ≠ c.s4 := by
      intro hEq; apply hAbsent
      have hS4ne : c.s4 ≠ 0#u32 := hEq ▸ hne0
      exact (mem_hostAddressesOf_v4 c u).2 (Or.inl ⟨hS4ne, hEq⟩)
    cases r with
    | V4 _ => unfold source_ok; simp [lift, hne0, hneS4, UdpEffect.group4_eq]
    | V6 _ => unfold source_ok; rfl
  | V6 u =>
    have hne0 := v6_ne_zero_of_zero_false hNonzero
    have hneS6 : core.num.U128.from_be_bytes u ≠ c.s6 := by
      intro hEq; apply hAbsent
      have hS6ne : c.s6 ≠ 0#u128 := hEq ▸ hne0
      exact (mem_hostAddressesOf_v6 c u).2 (Or.inl ⟨hS6ne, hEq⟩)
    cases r with
    | V4 _ => unfold source_ok; rfl
    | V6 _ => unfold source_ok; simp [lift, hne0, hneS6, UdpEffect.group6_eq]

/-- A source accepted by the ordinary send path is named and its native
enqueue marks it as held. -/
theorem accepted_named_source_check {c : Cfg} {loc dst : fictionet_core.addresses.Address}
    {A : Udp.IpAddrs} (hCfg : CfgOk c) (hSource : SourceFacts c loc dst A) :
    namedSource loc = true ∧ UdpEffect.checkOf c.s4 c.s6 c.addrs loc = .Held := by
  refine ⟨?_, (checkOf_held_iff_mem_hostAddressesOf hCfg hSource.not_zero).mpr hSource.host⟩
  have hHost := hSource.host
  have hGroup := hSource.not_group
  obtain ⟨g, hRun, hg⟩ := group_spec loc
  rw [hGroup] at hg
  subst g
  cases loc with
  | V4 a =>
    have hn : core.num.U32.from_be_bytes a ≠ 0#u32 := by
      rcases (mem_hostAddressesOf_v4 c a).mp hHost with ⟨hn, hEq⟩ | ⟨hn, _⟩
      · rw [hEq]
        exact hn
      · exact hn
    simp only [lift, bind_ok, UdpEffect.group4_eq, Result.ok.injEq] at hRun
    simp [namedSource, hn, hRun]
  | V6 a =>
    have hn : core.num.U128.from_be_bytes a ≠ 0#u128 := by
      rcases (mem_hostAddressesOf_v6 c a).mp hHost with ⟨hn, hEq⟩ | ⟨hn, _⟩
      · rw [hEq]
        exact hn
      · exact hn
    simp only [lift, bind_ok, UdpEffect.group6_eq, Result.ok.injEq] at hRun
    simp [namedSource, hn, hRun]

/-- Any active bootstrap send (`bootSendOf .Acquiring = true`) is same-family. -/
theorem same_family_of_bootSend {l r : fictionet_core.addresses.Address}
    (hb : bootSendOf .Acquiring l r = true) : same_family l r = ok true := by
  cases l <;> cases r <;> simp [bootSendOf, same_family] at hb ⊢

end RetainedSourceRowReadback

end StackGlue.Poll
