import StackProofs.Top.Glue.PollNativeRoutedRedirectInv
import IpLayer.Top.Form.Redirect4
import IpLayer.Top.Runs.TakenState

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
    Answer4 (hostConfigWithStatic (st.hostConfig c₀) sg none) ipChoices now st.q.paths st.q.pmtu4 (emtu4Of (hostConfigWithStatic (st.hostConfig c₀) sg none) st.q.reassembly_data4 - 20) p link act [] paths' := by
  have same := answer.2
  rw [redirectHost_none] at same; exact same

theorem _root_.IpLayerTop.RedirectRerouted4.of_static {c₀ : Config} {st : IpEvolvedState} {now : Nat} {paths' : HostPaths}
    {owed owed' : List StackBoundary.Frame}
    (moved : ReroutedWithStatic (st.hostConfig c₀) st.tried4 st.tried6 paths' now owed owed') :
    RedirectRerouted4 c₀ st now paths' owed owed' :=
  moved.imp fun _ _ ⟨bytes, tos, hop⟩ => ⟨bytes, tos, hop.imp id fun first => .inl (firstHop_tried.mp first)⟩

open IpLayerTop.IpEvolvedState in
theorem _root_.IpLayerTop.IpEvolvedState.takes4_no_routes {st : IpEvolvedState} (empty : st.tried4 = []) (clock : U64) (a : U32) :
    st.takes4 clock a = false := by
  unfold takes4; rw [empty]
  show (_ && Option.any _ none) = false
  exact Bool.and_false _

#print axioms RedirectAnswer4.held
end StackGlue.Poll
