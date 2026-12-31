import StackProofs.Top.Control.Arrive4
import StackProofs.Top.Glue.PollInitialIfaceReadback

/-! # A silent IPv4 datagram: the step that lets it go, and one that hides a message

The datagram carries a source route, which the host drops (RFC 1122 3.2.1.8). The planted record
says that the same event made a message to a router the host does not know. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop StackAccept
open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

private def built : Config := initStackIpConfig 1500#usize false (Array.repeat 32#usize 0#u8)
private def host : IpEvolvedState := {
  anyIp := false, groups4 := [], groups6 := [], due := [], timeout4 := 30000#u64, gateway4 := 0#u32
  addrs4 := [⟨0x0a000001#u32, 24#u8⟩], routes4 := [], default4 := 0, routes6 := [], default6 := 0, places6 := 0, q := initialWholeState 4 4 }

/-- A header of 192.0.2.1 to 10.0.0.1 with a loose source route by 10.0.0.9. -/
private def sourceRouted : List UInt8 :=
  [0x47, 0, 0, 28, 0, 0, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 10, 0, 0, 1, 131, 7, 4, 10, 0, 0, 9, 0]

private def silence : IpNativeRoutedEv := .evolved (.normal (.recv4 sourceRouted .unicast .none))

private theorem dropped : IpNativeRoutedStep built host silence host :=
  ⟨IpEvolvedStep.normal (by not_sets_host) host.q (by simp [Whole.Ev.Reconfig])
    ⟨.inr ⟨by unfold SourceRouteAllowed4; decide, rfl⟩, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩

/-- The step that lets it go is explained. -/
theorem silent4_holds : Explained built [] host silence ∧ RoutedOwn built host host silence ∧ Arrived built host silence :=
  (answerRule4_explained [] dropped (answerRule4_normal trivial rfl) fun _ _ _ => List.not_mem_nil).text

/-- An answer of 10.0.0.1 to 192.0.2.1, by 10.0.0.9. -/
private def stray : StackBoundary.Frame :=
  { bytes := [0x45, 0, 0, 20, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 192, 0, 2, 1], nextHop := [10, 0, 0, 9], tos := 0 }

/-- A record in which it made a message to a router the host does not know is refused. -/
theorem silent4_hides_no_message :
    ¬ RoutedOwn built host { host with q := { host.q with owed := [stray] } } silence := by
  intro routed
  obtain ⟨now, -, first⟩ := routed (fun no => nomatch no) [stray] rfl stray (List.mem_singleton.mpr rfl)
  rw [ite_eq_right (by decide)] at first
  generalize there : stray.nextHop = hop at first
  obtain ⟨_, rfl | ⟨six, -⟩, first⟩ := first
  swap; · exact absurd six (by decide)
  cases first with
  | onLink here => exact absurd here (by decide)
  | cached e _ found => cases found
  | static4 router _ _ _ row => exact nomatch row
  | static6 _ six => cases six
  | byDefault _ _ _ _ listed => exact absurd listed (by subst there; decide)

end StackGlue.Poll
