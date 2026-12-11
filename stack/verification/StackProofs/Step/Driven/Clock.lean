import StackProofs.Lemmas.Driven.Bridges
import StackProofs.Lemmas.Clock
import StackProofs.Effect.Stack.AdvanceLinkNow

/-! # The driven step `clock`: `advance_time`

`net`'s `advance_time` (`net/src/iface.rs:322`) calls
`Stack::advance_clock` and then, on Ethernet, `Stack::advance_link_now`.
`advance_clock` clamps the stack's clock to `max(raw, last_now)` and ticks
IP's path-MTU clock (`TickKeeps`); `advance_link_now` advances the link's
clock (`AdvanceKeeps`, bridge L1). The step's events are at the clock each
part reads at the stack's new time.

Two things the statement says that `Call.clock` as typed in D-K does not:
* the events are stamped at the stack's time after the call
  (`s'.stack.last_now`), not before: the link's tick is at its new clock
  (D-L1's run, `LinkDriven.advance_keeps_*`). Every other call leaves
  `last_now` as it is, so the two agree there.
* the link is left behind only on the IP medium: on Ethernet,
  `advance_clock` alone leaves the link's clock behind the stack's and
  `Own.link_clock` false (`driven_step_tests.rs`,
  `clock_without_the_link_leaves_the_link_behind`); `net` always advances
  the link on Ethernet (`iface.rs:340`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
variable {E₁ E₂ E₃ E₄ Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop}
  {Rel₂ : IpState R MB → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop}

/-- `advance_clock`, then on Ethernet `advance_link_now`, return from any
state. -/
theorem clock_returns (st : Stack R MB) (raw : U64) :
    ∃ now st₁, Stack.advance_clock st raw = ok (now, st₁) ∧
      ∃ st', Stack.advance_link_now st₁ = ok st' := by
  obtain ⟨h1, run, -⟩ := StackClock.advance_clock_spec st raw
  refine ⟨_, _, run, ?_⟩
  rw [StackEffect.advance_link_now_eq, LinkEffect.advance_eq, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- What `advance_clock` does: the stack's clock to `now`, IP's host to the
answer of its path-MTU clock at `now`, which keeps IP's MTU and moves IP's
clock to no later than `now`. -/
private theorem advance_clock_parts {st st₁ : Stack R MB} {raw now : U64}
    (run : Stack.advance_clock st raw = ok (now, st₁)) :
    ∃ host', fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) st.ip.host now = ok host' ∧
      st₁ = { st with last_now := now, ip := { st.ip with host := host' } } ∧
      st.last_now.val ≤ now.val ∧ host'.config = st.ip.host.config ∧
      host'.now.val ≤ max st.ip.host.now.val (callTime now) := by
  obtain ⟨h1, hspec, hframe, hidle, hmoved⟩ := StackClock.advance_clock_spec st raw
  have run' := hspec
  rw [run] at hspec
  obtain ⟨enow, est⟩ := Library.ok_pair_inj hspec
  subst enow est
  rw [StackEffect.advance_clock_eq, StackClock.clamped_now_eq, Std.bind_ok] at run'
  obtain ⟨host', htick, run'⟩ := Library.bind_ok_inv run'
  obtain ⟨-, est⟩ := Library.ok_pair_inj run'
  have hh : host' = h1 := by simpa using congrArg (fun x : Stack R MB => x.ip.host) est
  subst hh
  obtain ⟨n, hn, hle, -⟩ := StackClock.clamped_now_bounds st raw
  rw [StackClock.clamped_now_eq] at hn
  cases Library.ok_inj hn
  refine ⟨host', htick, rfl, hle, by rw [hframe], ?_⟩
  cases hp : (st.ip.host.has_pmtu4 || st.ip.host.has_pmtu6) with
  | true =>
    have := hmoved hp
    unfold callTime
    omega
  | false =>
    rw [Bool.or_eq_false_iff] at hp
    rw [hidle hp.1 hp.2]
    exact Nat.le_max_left _ _

/-- **The step `clock`.** From a related state, `advance_clock` and then
`advance_link_now` (or, on the IP medium, nothing) keep the relation:
the link's and IP's logs grow by events at the clock each reads at the
stack's new time; nothing crosses the outer sides. -/
theorem clock_keeps (adv : AdvanceKeeps r₁ Rel₁) (tick : TickKeeps r₂ Rel₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {raw now : U64} {st₁ st' : Stack R MB} (run : Stack.advance_clock s.stack raw = ok (now, st₁))
    (link : (st' = st₁ ∧ s.stack.link.medium = .Ip) ∨ Stack.advance_link_now st₁ = ok st') :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g st'.last_now
      { s with stack := st' } H' ∧ Crossed .quiet H H' := by
  obtain ⟨host', htick, est₁, hle, hcfg, hnow⟩ := advance_clock_parts run
  subst est₁
  obtain ⟨h₁, h₂, hp, h₃, h₄, o₁, o₂, o₃, o₄, j, own⟩ := rel_holds (r₁ := r₁) (r₂ := r₂)
    (r₃ := r₃) (r₄ := r₄) hrel now
  -- IP: the path-MTU clock.
  obtain ⟨es₂, rel₂, at₂, on₂⟩ := tick now o₂.1 htick
  have o₂' := o₂.grow rel₂ at₂ on₂
  have hip_clock : host'.now.val ≤ now.val := by
    have := own.ip_clock
    have : callTime now ≤ now.val := by unfold callTime; omega
    omega
  rcases link with ⟨rfl, hip⟩ | hadv
  · -- The IP medium: the link as it was.
    refine ⟨H, within_of_holds o₁ o₂' o₃ o₄ j ?_, rfl, rfl⟩
    refine own_frame own [.lastNow, .ipNow] ?_ ?_
    · own_same
      all_goals simp [hcfg]
    · own_rest
      · intro he
        cases hip.symm.trans he
      · exact hip_clock
  · -- Ethernet: the link's clock too.
    rw [StackEffect.advance_link_now_eq, LinkEffect.advance_eq, Std.bind_ok] at hadv
    cases Library.ok_inj hadv
    obtain ⟨es₁, rel₁, at₁, on₁⟩ := adv now o₁.1
    have o₁' := o₁.grow rel₁ at₁ on₁
    refine ⟨H, within_of_holds o₁' o₂' o₃ o₄ j ?_, rfl, rfl⟩
    refine own_frame own [.lastNow, .ipNow, .linkNow] ?_ ?_
    · own_same
      all_goals first | rfl | simp [hcfg]
    · own_rest
      · intro heth
        have before := own.link_clock heth
        show (LinkEffect.advancedNow s.stack.link.now now).val = callTime now
        rw [LinkEffect.advancedNow_val, before]
        unfold callTime
        omega
      · exact hip_clock

end StackDriven
