import StackProofs.Top.Glue.PollNativeOwedHop6
import StackProofs.Top.Glue.PollEntryIpConfiguredPaths6
import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean
import IpLayer.Top.Form.FirstHop

/-! # An ICMPv6 message the host owes goes to a first hop of its own path

By the rules, over the routes and the cached paths of the host before the event. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The router the host picked is a first hop of the message by the rules. -/
theorem RoutedFrame6.firstHop {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {redirect : Option (U32 × U32 × U8 × U32)} {paths : HostPaths} {now : Nat}
    {selected : Option U128} {f : StackBoundary.Frame}
    (frame : RoutedFrame6 c e4 e6 r6 g4 g6 none now selected f)
    (kept : ConfiguredPaths c redirect paths) (clean : IpNativeStaticRoutes6Clean r6 paths)
    (address : Option U128) :
    OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 paths
      now (Whole.key6 f.bytes) f.nextHop := by
  have first : ∀ st, PathsInv { c with gateway6 := selected.getD c.gateway6 } none st →
      FirstHop (hostOf { c with gateway6 := selected.getD c.gateway6 } e4 e6 g4 g6) st
        (Whole.key6 f.bytes) f.nextHop := by
    intro st holds
    have hop := (frame.owed.2.2.2 st holds).1
    simpa only [frame.long, frame.version, ge_iff_le, and_self, decide_true, ↓reduceIte] using hop
  have longest := frame.longest
  generalize f.nextHop = hop at first ⊢
  cases selected with
  | none =>
    have old : PathsInv c none (only6 paths) :=
      ⟨kept.failed, kept.learned, fun e member =>
        ⟨kept.entries6 e (List.mem_filter.mp member).1, fun four => by
          have six := (List.mem_filter.mp member).2
          rw [four] at six
          cases six⟩, fun _ _ _ _ none => nomatch none⟩
    have route := only6_route paths (Whole.key6 f.bytes) rfl
    cases first _ old with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote (route.symm.trans found) usable legal
    | byDefault _ remote noEntry listed usable legal =>
      exact .byDefault _ remote (fun e found => noEntry e (route.trans found))
        ((ite_eq_left rfl).mpr longest) listed usable legal
  | some gw =>
    have nonempty : r6 ≠ [] := by
      rintro rfl
      obtain ⟨_, member, _⟩ := longest
      cases member
    have empty := clean.route_v6_none nonempty (k := Whole.key6 f.bytes) rfl
    have old : PathsInv { c with gateway6 := gw } none { paths with routes := [] } :=
      ⟨kept.failed, kept.learned, fun _ member => (List.not_mem_nil member).elim,
        fun _ _ _ _ none => nomatch none⟩
    cases first _ old with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => simp [HostPaths.route] at found
    | byDefault _ remote noEntry listed usable legal =>
      have router : hop = natBytes 16 gw.val := by
        simpa [defaultGateways, Whole.key6, hostOf, RfcFormIpReading.ipHostOf, frame.router gw rfl] using listed
      subst router
      exact .static6 gw.bv rfl remote (fun e found => by rw [empty] at found; cases found) longest legal

#print axioms RoutedFrame6.firstHop

end StackGlue.Poll
