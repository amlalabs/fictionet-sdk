import IpLayer.Top.Fragment.Arrive6Shows
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! # IP's own theorems on an IPv6 fragment, read on the stack's relation

The two states as IP reads them, the address IP takes in, and what its events leave alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

/-- The two states as IP's own theorems read them. -/
theorem IpNativeUnifiedAt.routedAt
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    RoutedAt (ipMem R MB) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s st := by
  refine atSt.inv.toRoutedInv.at_ atSt.v6_entries ?_ atSt.hostConfig_eq (by rw [atSt.cfgBase]) atSt.addrs4Eq
    atSt.routes4Eq atSt.routes6Eq atSt.noStale4 atSt.clean6
  rintro ⟨k, r⟩ member ⟨n, z, finished⟩
  have held := (ipNativeRoutedRuns_specInv atSt.runsInit).2 k r n z member finished
  rw [atSt.inv.toRoutedInv.heldNone] at held
  cases held

/-- What the rules take in for a packet is one address, that the routes give the host and it does not hold. -/
theorem _root_.IpLayerTop.RoutedAt.takes {h : Hosted} (at_ : RoutedAt (ipMem R MB) c₀ h s st) (now : U64)
    (p : List UInt8) :
    st.takenFor6 c₀ now p = { v6 := (st.takenFor6 c₀ now p).v6 } ∧ TakenAt6 st h.host h.addresses6 now (st.takenFor6 c₀ now p).v6 := by
  unfold IpEvolvedState.takenFor6
  dsimp only
  split
  · rename_i yes
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at yes
    obtain ⟨⟨size, takes⟩, free⟩ := yes
    have long : 40 ≤ p.length := by simp [destination6, slice] at size; omega
    have held := takes
    unfold IpEvolvedState.takes6 at held
    rw [Bool.and_eq_true, Bool.and_eq_true] at held
    obtain ⟨⟨-, unicast⟩, router⟩ := held
    refine ⟨rfl, ⟨fun d named => by cases named; exact unicast, fun _ none_ => ?_⟩, fun d named => ?_⟩
    · obtain ⟨_, _, held⟩ := (Option.any_eq_true _ _).mp router
      rw [at_.inv.six.held, none_] at held
      cases held
    · cases named
      refine ⟨takes, ?_⟩
      rw [← at_.host]
      exact (congrArg _ (natBytes_destination6 long)).trans free
  · exact ⟨rfl, TakenAddress.fits6_none _, fun _ named => by cases named⟩

/-- The event of a packet as IP writes it and as the stack does. -/
theorem routedEv_arrival {address : TakenAddress} (bare : address = { v6 := address.v6 }) (ev : Whole.Ev) (t : U64) :
    routedEv ev t address none = arrivalEv6 ev t address.v6 none := by
  generalize address.v6 = v6 at bare ⊢
  subst bare
  cases v6 <;> rfl

theorem routedEv_preservesSix {ev : Whole.Ev} (ordinary : ¬ ev.Reconfig) (t : U64) (address : TakenAddress)
    (router : Option U128) : (routedEv ev t address router).PreservesSix := by
  unfold routedEv
  split
  · trivial
  · cases router <;> first | exact ordinary | trivial

/-- No step of a fragment's arrival writes the IPv6 table. -/
theorem _root_.IpLayerTop.Fragment6.preservesSix {hosted : Hosted} {now : U64} {p : List UInt8} {group : Bool}
    {a s'} {es : List IpNativeRoutedEv} {st' : IpEvolvedState}
    (post : Fragment6 (ipMem R MB) c₀ hosted now p group st a s' es st') : ∀ e ∈ es, e.PreservesSix := by
  have timed {e : IpNativeRoutedEv} (between : Between now.val e) : e.PreservesSix :=
    IpNativeRoutedEv.preservesSix_of_time_some (between.timed (c₀ := c₀))
  intro e member
  cases post with
  | dropped _ quiet kind =>
    rcases List.mem_append.mp member with early | last
    · exact timed (quiet e early)
    · rw [List.mem_singleton.mp last]
      rcases kind with rfl | rfl <;> exact routedEv_preservesSix id _ _ _
  | kept _ quiet _ rest =>
    obtain ⟨turns, after, _, rfl, _, each, last⟩ := rest
    rcases List.mem_append.mp member with early | later
    · exact timed (quiet e early)
    rcases List.mem_cons.mp later with rfl | later
    · exact routedEv_preservesSix id _ _ _
    rcases List.mem_append.mp later with turn | ending
    · rcases each e turn with between | ⟨_, _, _, _, _, rfl⟩
      · exact timed between
      · exact routedEv_preservesSix id _ _ _
    rcases last with ⟨_, rfl, _⟩ | ⟨_, _, room, _, ev, router, rfl, _, inside, ends, _⟩ | ⟨_, rfl, _⟩
    · cases ending
    · rcases List.mem_append.mp ending with early | last
      · exact timed (inside e early)
      · rw [List.mem_singleton.mp last]
        exact routedEv_preservesSix (by cases ev <;> first | exact id | exact ends.elim) _ _ _
    · cases ending

#print axioms IpNativeUnifiedAt.routedAt
#print axioms IpLayerTop.RoutedAt.takes
#print axioms IpLayerTop.Fragment6.preservesSix

end StackGlue.Poll
