import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV4
import IpLayer.Top.Arrive.Redirect4
import IpLayer.Top.Held4
import IpLayer.Top.Runs.NoRedirect4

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

variable {R MB : Usize}
variable {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s s' : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

/-- The events show no Redirect and no message sent. -/
private def Plain (c₀ : Config) (es : List IpNativeRoutedEv) : Prop :=
  ∀ ev ∈ es, TakesNoRedirect c₀ ev ∧ SendsNothing c₀ ev

private theorem RoutedV4Obs.takes_plain {es : List IpNativeRoutedEv} {below above up}
    (obs : RoutedV4Obs c₀ es below above up) (plain : ∀ p link, .input (.ipv4 p link) ∈ below → ¬ IsRedirect4 p)
    (asks : ∀ request, .send request ∉ above) : Plain c₀ es := fun _ member =>
  ⟨fun p link shown => plain p link (obs.below ▸ List.mem_flatMap_of_mem member shown),
    fun request shown => asks request (obs.above ▸ List.mem_flatMap_of_mem member shown),
    fun _ shown => List.not_mem_nil (obs.down ▸ List.mem_flatMap_of_mem member shown)⟩

/-- An arrival that brings no Redirect comes to a state that `RoutedV4Ready` reads, with the same
Redirect in force: after a held datagram, when it is let go. -/
private theorem RoutedV4Arrival.takes_plain {t : Nat} {now : U64} {p : Slice U8} {link a}
    (arrival : RoutedV4Arrival c₀ c e4 e6 r4 r6 g4 g6 s st t now p link a s') (plain : ¬ IsRedirect4 (wire p.val)) :
    ∃ es q, ∃ ready : StackDriven.IpState R MB, Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q } ∧ Plain c₀ es ∧
      RoutedV4Ready c e4 e6 r4 r6 g4 g6 ready q ∧ redirOf ready.host = redirOf s'.host := by
  have one : ∀ q link', Below.input (.ipv4 q link') ∈ [Below.input (.ipv4 (wire p.val) (castOf link))] →
      ¬ IsRedirect4 q := by
    intro q link' shown
    cases List.mem_singleton.mp shown
    exact plain
  cases arrival with
  | done suffix obs ready | up suffix obs ready =>
    exact ⟨_, _, _, suffix.runs, obs.takes_plain one (by simp), ready, rfl⟩
  | waiting _ _ suffix obs ready => exact ⟨_, _, _, suffix.runs, obs.takes_plain (by simp) (by simp), ready, rfl⟩
  | held suffix obs _ read =>
    obtain ⟨_, _, _, released, rest⟩ := read.drop
    refine ⟨_, _, _, (suffix.append rest.suffix).runs, fun ev member => ?_, rest.ready,
      congrArg Prod.snd (release_held4 (mem := StackEffect.Tx.ipMem R MB) (now := now) (why := none) released)⟩
    rcases List.mem_append.mp member with first | next
    · exact obs.takes_plain one (by simp) ev first
    · exact rest.obs.takes_plain (by simp) (by simp) ev next

/-- With no Redirect in force, and none stored, an IPv4 packet that is no Redirect leaves none in force. -/
theorem IpNativeUnifiedAt.arrive_v4_no_redirect
    (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (stored : ReasmNoRedirect4 st.q.reasm)
    {now : U64} {p : Slice U8} {link a} (plain : ¬ IsRedirect4 (wire p.val)) (before : redirOf s.host = none)
    (run : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s')) : redirOf s'.host = none := by
  obtain ⟨_, _, run', -, -, arrival⟩ := ipNativeUnifiedAt_v4_receipt at_ now p link
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run'.symm.trans run)
  obtain ⟨_, _, _, runs, shown, routed, same⟩ := arrival.takes_plain plain
  refine Option.eq_none_iff_forall_ne_some.mpr fun ⟨rs, rd, rt, rg⟩ learned => ?_
  have entry := List.mem_of_find?_eq_some (routed.inv.paths.inForce rs rd rt rg (same.trans learned))
  have old := ipNativeRoutedRuns_routes (st := { st with q := withShadowQSix st.q s.host.six e6 }) stored runs (fun ev member => (shown ev member).1)
    (fun ev member => (shown ev member).2) _ entry rfl
  rcases at_.noStale4 with empty | fresh
  · rcases at_.inv.shadowRouted.paths.entries4 _ old rfl with ⟨_, _, _, _, held, _⟩ | ⟨_, gateway⟩
    · cases before.symm.trans held
    · have other := ((arrive_redirect4 StackDriven.ipMem_laws run).resolve_left fun kept => by
        cases (learned.symm.trans kept).trans before).2 before
        (routes4_len_eq_zero_of_liveRoutes4_nil (at_.inv.shadowRouted.routes4Take.trans empty)) _ learned
      have config : s.host.config = c := at_.inv.shadowRouted.cfgEq
      rw [config] at other
      exact other (UScalar.eq_of_val_eq (natBytes4_inj _ _ rg.hBounds c.gateway4.hBounds gateway))
  · obtain ⟨_, _, _, _, held, _⟩ := fresh _ old rfl
    cases before.symm.trans held

end StackGlue.Poll
