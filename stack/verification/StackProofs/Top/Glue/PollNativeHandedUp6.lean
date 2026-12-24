import StackProofs.Top.Glue.PollNativeAccounted6

/-! # An IPv6 packet handed up to a transport, and a completed one dropped in silence

A datagram that came whole or in fragments and goes up owes no message. The event of its arrival is
accounted for: no rule drops the packet. A completed packet that ends in silence is accounted for when it has
a reason of `Dropped6`.

Not said here: why the packet of a silent completion has its reason, which is for the caller to say. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- A packet handed up to a transport is one the host accepts for it, with a static router or without. -/
theorem recv6_accepted {cfg : HostConfig} {sg6 : Option U128} {p : List UInt8} {mc : Bool} {pr : Nat}
    {d : Received} (up : Recv6 (hostConfigWithStatic cfg none sg6) p mc (.transport pr d)) :
    ∃ position, Accepted6 cfg p pr position := by
  obtain ⟨position, ⟨well, addressed, walk⟩, -⟩ := up
  exact ⟨position, well, addressed, by
    rw [← walk, walkFrom_same (cfg := cfg) (other := hostConfigWithStatic cfg none sg6) rfl rfl]⟩

/-- A packet the host accepts is not one it drops whatever it is. -/
theorem accepted6_not_dropped {cfg : HostConfig} {loopback : Bool} {p : List UInt8} {pr position : Nat}
    (accepted : Accepted6 cfg p pr position) (same : loopback = cfg.loopback) (short : limit6 p < 2 ^ 32) :
    ¬ Dropped6 cfg loopback p :=
  not_dropped6 accepted.1 accepted.2.1 (.inl ⟨_, _, accepted.2.2⟩) same short

/-- **A packet that came whole and goes up to a transport is accounted for.** `short`: the host hands up no
packet of 2^32 octets. -/
theorem recv6_handed_up_accounted {p : List UInt8} {mc : Bool} {pr : Nat} {d : Received} {t : U64}
    {address sg6 : Option U128} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.recv6 p mc (.transport pr d)) t address sg6) st')
    (short : limit6 p < 2 ^ 32) :
    Accounted c₀ past st (arrivalEv6 (.recv6 p mc (.transport pr d)) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.recv6 p mc (.transport pr d)) t address sg6
  obtain ⟨reads, _⟩ := arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig])
  obtain ⟨position, accepted⟩ : ∃ position,
      Accepted6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) p pr position := by
    rcases reads with ⟨up, -⟩ | ⟨-, none_, -⟩
    · exact recv6_accepted up
    · cases none_
  refine ⟨?_, routedOwn_of_none step ((arrivalEv6_owedMade _ _ _ _).trans rfl), ?_⟩
  · simp only [StackAccept.Explained, event]
  · simp only [StackAccept.Arrived, event, taken, Told6]
    exact accepted6_not_dropped accepted rfl short

/-- **A packet that came in fragments and goes up to a transport is accounted for.** -/
theorem completeReasm6_handed_up_accounted {k : Key} {full : List UInt8} {mc : Bool} {pr : Nat} {d : Received}
    {t : U64} {address sg6 : Option U128} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.completeReasm6 k full mc (.transport pr d)) t address sg6) st') :
    Accounted c₀ past st (arrivalEv6 (.completeReasm6 k full mc (.transport pr d)) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.completeReasm6 k full mc (.transport pr d)) t address sg6
  obtain ⟨_, _, _, _, _, _, _, _, long, finished, bytes, _, whole, _, up, _⟩ :=
    arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig])
  obtain ⟨position, accepted⟩ := recv6_accepted up
  have short := rebuilt6_short finished long bytes whole accepted.1
  refine ⟨?_, routedOwn_of_none step ((arrivalEv6_owedMade _ _ _ _).trans rfl), ?_⟩
  · simp only [StackAccept.Explained, event]
  · simp only [StackAccept.Arrived, event, taken, Told6]
    exact accepted6_not_dropped accepted rfl short

/-- **A completed packet dropped in silence is accounted for when it has a reason of `Dropped6`.** -/
theorem completeReasm6_silent_accounted {k : Key} {full : List UInt8} {mc : Bool} {t : U64}
    {address sg6 : Option U128} (past : List Nat)
    (silent : Dropped6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) st.q.loopback full)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.completeReasm6 k full mc .none) t address sg6) st') :
    Accounted c₀ past st (arrivalEv6 (.completeReasm6 k full mc .none) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.completeReasm6 k full mc .none) t address sg6
  refine ⟨?_, routedOwn_of_none step ((arrivalEv6_owedMade _ _ _ _).trans rfl), ?_⟩
  · simp only [StackAccept.Explained, event]
  · simp only [StackAccept.Arrived, event, taken]
    exact silent

#print axioms recv6_handed_up_accounted
#print axioms completeReasm6_handed_up_accounted
#print axioms completeReasm6_silent_accounted

end StackGlue.Poll
