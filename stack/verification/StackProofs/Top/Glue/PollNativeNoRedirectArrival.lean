import IpLayer.Top.Arrive.Redirect4
import IpLayer.Top.Held4
import IpLayer.Top.Runs.NoRedirect4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4HeldRead

/-! # A packet that brings no Redirect leaves none in force

A Redirect in force is a route of IP's log. A log that takes no Redirect and sends nothing has no
IPv4 route it had not before, and a host with no Redirect has none by another gateway than the
default one. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {s s' after : StackDriven.IpState R MB} {st : IpEvolvedState}
  {es : List IpNativeRoutedEv} {q q' : Whole.State}

theorem RoutedV4Obs.takes_nothing {above up} (obs : RoutedV4Obs c₀ es [] above up) :
    ∀ ev ∈ es, TakesNoRedirect c₀ ev := fun _ member _ _ shown =>
  absurd (obs.below ▸ List.mem_flatMap_of_mem member shown) List.not_mem_nil

theorem RoutedV4Obs.sends_nothing {below above up} (obs : RoutedV4Obs c₀ es below above up)
    (lets_go : ∀ call ∈ above, call = .releaseHeld) (six : ∀ ev ∈ es, ev.PreservesSix) :
    ∀ ev ∈ es, SendsNothing ev := fun e member ev _ rule sends => by
  have above := fun call shown => lets_go call (obs.above ▸ List.mem_flatMap_of_mem member shown)
  have down := List.flatMap_eq_nil_iff.mp obs.down e member
  have six := six e member
  unfold IpNativeRoutedEv.rule at rule
  split at rule <;> cases rule <;>
    first | exact six.elim | cases ev <;> first | exact sends | cases above _ (.head _) | cases down

/-- With no Redirect in force, and none stored, an IPv4 arrival whose events take none leaves none in force.
`after` is the state the arrival left, or the one it comes to when the datagram it holds is let go. -/
theorem RoutedV4Ready.no_redirect (ready : RoutedV4Ready c e4 e6 r4 r6 g4 g6 s q) {now : U64} {p : Slice U8} {link a}
    (run : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s')) (stored : ReasmNoRedirect4 q)
    (runs : Machines.Rfc.Runs (· = { st with q := q }) (IpNativeRoutedStep c₀) es { st with q := q' })
    (quiet : ∀ ev ∈ es, SendsNothing ev) (plain : ∀ ev ∈ es, TakesNoRedirect c₀ ev)
    (then_ : RoutedV4Ready c e4 e6 r4 r6 g4 g6 after q') (same : redirOf after.host = redirOf s'.host)
    (before : redirOf s.host = none) : redirOf s'.host = none := by
  refine Option.eq_none_iff_forall_ne_some.mpr fun ⟨rs, rd, rt, rg⟩ learned => ?_
  have entry := List.mem_of_find?_eq_some (then_.inv.paths.inForce rs rd rt rg (same.trans learned))
  have old := ipNativeRoutedRuns_route4 (st := { st with q := q }) stored runs plain quiet _ entry rfl
  rcases ready.noStale with empty | fresh
  · rcases ready.inv.paths.entries4 _ old rfl with ⟨_, _, _, _, held, _⟩ | ⟨_, gateway⟩
    · cases before.symm.trans held
    · have other := arrive_redirect4_gateway StackDriven.ipMem_laws run before
        (routes4_len_eq_zero_of_liveRoutes4_nil (ready.inv.routes4Take.trans empty)) learned
      rw [ready.inv.cfgEq] at other
      exact other (UScalar.eq_of_val_eq (natBytes4_inj _ _ rg.hBounds c.gateway4.hBounds gateway))
  · obtain ⟨_, _, _, _, held, _⟩ := fresh _ old rfl
    cases before.symm.trans held

end StackGlue.Poll
