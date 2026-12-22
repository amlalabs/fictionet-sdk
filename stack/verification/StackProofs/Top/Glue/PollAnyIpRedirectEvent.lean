import StackProofs.Top.Glue.PollEntryIpTaken
import StackProofs.Top.Glue.PollNativeRoutedRedirectInv
import IpLayer.Top.Form.Redirect4

/-! # What the event of an IPv4 Redirect says, with `any_ip` on or off

The host accepts the Redirect as the host that counts the address it came to, and reads the
path it quotes as the host that also counts the source of that path and the gateway it names.
Each address may be held, or only taken in; the first at the clock the host had stored when
the datagram came, the others at the clock of the event. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem redirectHost_none (cfg : HostConfig) : redirectHost cfg {} = cfg := by
  unfold redirectHost; rw [hostConfigTaking_none, hostConfigTaking_none, hostConfigTaking_none]

theorem _root_.IpLayerTop.RedirectAnswer4.held {c₀ : Config} {st : IpEvolvedState} {now : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {sg : Option U32} {paths' : HostPaths}
    (answer : RedirectAnswer4 c₀ st now p link act sg {} paths') :
    Answer4 (hostConfigWithStatic (st.hostConfig c₀) sg none) ipChoices now st.q.paths p link act [] paths' := by
  have same := answer.2
  rw [redirectHost_none] at same; exact same

theorem _root_.IpLayerTop.RedirectRerouted4.of_static {c₀ : Config} {st : IpEvolvedState} {now : Nat} {paths' : HostPaths}
    {owed owed' : List StackBoundary.Frame}
    (moved : ReroutedWithStatic (st.hostConfig c₀) st.routes4 st.routes6 paths' now owed owed') :
    RedirectRerouted4 c₀ st now paths' owed owed' :=
  moved.imp fun _ _ ⟨bytes, tos, hop⟩ => ⟨bytes, tos, hop.imp id .inl⟩

open IpLayerTop.IpEvolvedState in
theorem _root_.IpLayerTop.IpEvolvedState.takes4_no_routes {st : IpEvolvedState} (empty : st.routes4 = []) (clock : U64) (a : U32) :
    st.takes4 clock a = false := by
  unfold takes4; rw [empty]
  show (_ && Option.any _ none) = false
  exact Bool.and_false _

/-- With no static route nothing is taken in, and the rerouting is the one over the cache. -/
theorem _root_.IpLayerTop.RedirectRerouted4.no_routes {c₀ : Config} {st : IpEvolvedState} {now : Nat} {paths' : HostPaths}
    {owed owed' : List StackBoundary.Frame} (empty4 : st.routes4 = []) (empty6 : st.routes6 = [])
    (moved : RedirectRerouted4 c₀ st now paths' owed owed') :
    Whole.Rerouted (st.hostConfig c₀) paths' owed owed' := by
  refine (reroutedWithStatic_nil_iff _ paths' now _ _).mp (moved.imp fun f f' ⟨bytes, tos, hop⟩ => ⟨bytes, tos, ?_⟩)
  rcases hop with same_ | static | ⟨clock, source, destination, _, first⟩
  · exact .inl same_
  · rw [empty4, empty6] at static; exact .inr static
  · refine .inr ?_
    have nothing : st.takenFrom4 clock source destination = {} := by
      unfold IpEvolvedState.takenFrom4; rw [st.takes4_no_routes empty4]; rfl
    rw [nothing, hostConfigTaking_none, empty4] at first
    exact (firstHopWithStatic_nil_iff _ _ _ _ _).mpr first

section Six
variable {c₀ : Config} {st : IpEvolvedState} {six : Whole.Six}

/-- The rules of the event read nothing of IPv6 but the addresses held and the default router. -/
theorem _root_.IpLayerTop.RedirectAnswer4.withSix {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action}
    {sg : Option U32} {taken : RedirectTaking} {paths' : HostPaths} (held : six.held = st.q.six.held)
    (config : ({ st with q := { st.q with six } } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀)
    (answer : RedirectAnswer4 c₀ st now p link act sg taken paths') :
    RedirectAnswer4 c₀ { st with q := { st.q with six } } now p link act sg taken paths' := by
  unfold RedirectAnswer4 at answer ⊢
  rw [config]
  refine ⟨⟨answer.1.asked.imp id fun ⟨clock, v4, v6, source⟩ => ⟨clock, ?_, ?_, ?_⟩, answer.1.path⟩, answer.2⟩
  · rw [config]; exact v4
  · rw [config]; intro a is; unfold IpEvolvedState.takes6; dsimp only; rw [held]; exact v6 a is
  · rw [config]; exact source

theorem _root_.IpLayerTop.RedirectRerouted4.withSix {now : Nat} {paths' : HostPaths} {owed owed' : List StackBoundary.Frame}
    (config : ({ st with q := { st.q with six } } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀)
    (moved : RedirectRerouted4 c₀ st now paths' owed owed') :
    RedirectRerouted4 c₀ { st with q := { st.q with six } } now paths' owed owed' := by
  unfold RedirectRerouted4 at moved ⊢
  rw [config]; exact moved
end Six

#print axioms RedirectAnswer4.held
#print axioms RedirectRerouted4.no_routes
#print axioms RedirectAnswer4.withSix

end StackGlue.Poll
