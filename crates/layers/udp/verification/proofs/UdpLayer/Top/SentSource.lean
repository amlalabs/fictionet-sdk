import UdpLayer.Top.SentUnit
import UdpLayer.Lemmas.Sim.HostAddress
import UdpLayer.Top.Address

/-! # The source of a unit is one the source check holds

`sent_units_source_held`: a unit UDP hands down that is not an initialization send is from an address
the source check (`checkOf`) answers `Held` for, by the addresses UDP has at the event that made it:
the interface's, one of its lists, or any unicast address where `any_ip` is on. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- The source check answers `Held` for each of the host's addresses that is neither zero nor a
group address. -/
theorem checkOf_held {c : Cfg} {a : addresses.Address} (held : toAddress a ∈ hostAddressesOf c)
    (unicast : (toAddress a).groupAddress = false) (nonzero : (toAddress a).zero = false) :
    UdpEffect.checkOf c.s4 c.s6 c.addrs a = .Held := by
  obtain ⟨g, reads, is⟩ := group_spec a
  rw [unicast] at is
  subst is
  cases a with
  | V4 u =>
    have number : core.num.U32.from_be_bytes u ≠ 0#u32 := by
      rw [toAddress_v4_zero] at nonzero; simpa using nonzero
    simp only [lift, bind_ok, UdpEffect.group4_eq, Result.ok.injEq] at reads
    have holds : UdpEffect.holdsOf c.s4 c.s6 c.addrs (.V4 u) = true := by
      simp only [UdpEffect.holdsOf, Bool.or_eq_true, UdpEffect.any_heldTest4_iff, Bool.and_eq_true,
        bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true]
      rcases (mem_hostAddressesOf_v4 c u).1 held with ⟨set, agree⟩ | ⟨-, listed | any⟩
      · exact .inl (.inl ⟨⟨set, agree ▸ reads⟩, agree⟩)
      · exact .inl (.inr ⟨reads, number, listed⟩)
      · exact .inr ⟨⟨any.1, number⟩, reads⟩
    simp only [UdpEffect.checkOf, UdpEffect.checkHeld, number, ↓reduceIte, holds]
  | V6 u =>
    have number : core.num.U128.from_be_bytes u ≠ 0#u128 := by
      rw [toAddress_v6_zero] at nonzero; simpa using nonzero
    simp only [lift, bind_ok, UdpEffect.group6_eq, Result.ok.injEq] at reads
    have holds : UdpEffect.holdsOf c.s4 c.s6 c.addrs (.V6 u) = true := by
      simp only [UdpEffect.holdsOf, Bool.or_eq_true, UdpEffect.any_heldTest6_iff, Bool.and_eq_true,
        bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true]
      rcases (mem_hostAddressesOf_v6 c u).1 held with ⟨set, agree⟩ | ⟨-, listed | any⟩
      · exact .inl (.inl ⟨⟨set, agree ▸ reads⟩, agree⟩)
      · exact .inl (.inr ⟨reads, number, listed⟩)
      · exact .inr ⟨⟨any.1, number⟩, reads⟩
    simp only [UdpEffect.checkOf, UdpEffect.checkHeld, number, ↓reduceIte, holds]

/-- A unit that is not an initialization send is from an address the source check answers `Held`
for, by the settings of the run `q` just before the event that made it. `sent_units_as_asked` gives
that event for every unit. -/
theorem sent_units_source_held {A N Q Ur : Type} {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {rd : Reading (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput) (Sum (Udp.Host.Up Msg) UdpSaid)
      (Sum Udp.Host.Call UdpAsk) Udp.Host.ToIp (Took Bl N) (Told Ab A N) (Asked layer.NoUnit Ur Q)
      (Item Rd Rf)}
    {l : List RetainedUdpEvent} {h : List (Calls.Ev Bl Ab layer.NoUnit Ur Rd Rf Q A N)}
    {earlier later : List (Item Rd Rf)} {unit : Rd} {wire : List U8}
    (kept : Kept (retainedUdpForm facts₀ c₀) rd l h) (reads : rd.down = udpPullReading.down)
    (configured : facts₀.sendFacts = sendFactsOf c₀)
    (handed : downs h = earlier ++ .unit unit wire :: later)
    (ordinary : unit.initializing = false) (q : RunWithConfig) (e : RetainedUdpEvent)
    (req : Udp.Host.SendRequest) (sent : SentAt facts₀ c₀ l earlier.length q e req) :
    UdpEffect.checkOf (cfgWithLive c₀ q.live).s4 (cfgWithLive c₀ q.live).s6
      (cfgWithLive c₀ q.live).addrs unit.source = .Held := by
  obtain ⟨f, rep, o, committed, stands, host, -, allowed⟩ := sent.allowed kept reads handed
  obtain ⟨src, allowed⟩ := UdpClause.sent_allowed_iff.1 allowed
  have notInit : Udp.Host.InitializationSend f src _ = false :=
    allowed.initializing.symm.trans (stands.initializing.trans ordinary)
  obtain ⟨held, unicast, nonzero⟩ := allowed.source_ok.resolve_right (by simp [notInit])
  rw [host, effectiveConfigFacts_sendFacts q.live configured] at held
  obtain ⟨native, rfl⟩ := mem_hostAddressesOf_native held
  have agree : unit.source = native := addrOcts_inj
    (stands.source.symm.trans (allowed.addressed.2.1.trans (by cases native <;> rfl)))
  exact agree ▸ checkOf_held held unicast nonzero

#print axioms sent_units_source_held

end UdpLayerTop
