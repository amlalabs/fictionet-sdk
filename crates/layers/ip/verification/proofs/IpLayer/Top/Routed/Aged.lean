import IpLayer.Lemmas.Id4.IdsOwe
import IpLayer.Lemmas.PmtuHeld
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Routed.Frame
import IpLayer.Top.Runs.Counted4

/-! # The learned path MTUs age, on a host with any static routes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- `q` is `q0` but for the learned path MTUs and the clock. -/
abbrev OnlyAged (q0 q : Whole.State) : Prop :=
  q = { q0 with pmtu4 := q.pmtu4, paths := { q0.paths with paths := q.paths.paths }, aged := q.aged }

/-- One silent `age` event at `t`, no later than the host's clock, forgets the estimates that have expired by then, and
changes nothing else. No configuration of the host has a part in it. -/
theorem RoutedInv.age {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {t : Nat} (after : q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 qa, (∀ cfg ch, Whole.Step cfg ch q (.age t keep4 keep6) qa) ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 s qa ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := t } := by
  obtain ⟨entries4, view4, cache4, floor4, times4⟩ := inv.pmtu4
  obtain ⟨entries6, view6, count6, paths6, table6⟩ := inv.pmtu
  let keep4 := IpLayerPmtu.keep4At entries4 t s.host.config.path_mtu_expiry_ms.1
  let keep6 := IpLayerPmtu.keep6At t s.host.config.path_mtu_expiry_ms.2
  let qa : Whole.State :=
    { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4
             paths := { q.paths with paths := q.paths.paths.filter keep6 }
             aged := t }
  have floor6 : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val := inv.cfgEq ▸ inv.expiry6Min
  refine ⟨keep4, keep6, qa, fun _ _ => ⟨fun i drop some_ => IpLayerPmtu.keep4At_dropped cache4 times4 i drop some_,
    fun e member drop => IpLayerPmtu.keep6At_dropped floor6 _ 0 e (paths6 ▸ member) drop, rfl⟩,
    routedInv_frame inv [] [.paths, .pmtu4, .aged] (by ip_frame_same) (by ip_frame_same) ?_, rfl⟩
  routed_frame_rest
  case agedLe => exact by_now
  case paths => exact { inv.paths with learned := fun e member => inv.paths.learned e (List.mem_of_mem_filter member) }
  case pmtu =>
    refine ⟨entries6, view6, count6, ?_, table6⟩
    change q.paths.paths.filter keep6 = _
    rw [paths6]
    exact (IpLayerPmtu.pmtuPaths_held6_age after _).symm
  case pmtu4 =>
    refine ⟨entries4, view4, ?_, floor4, IpLayerPmtu.times4_later after times4⟩
    change IpLayerPmtu.estimates4 (Whole.Pmtu4Cache.keep q.pmtu4 keep4) = _
    rw [IpLayerPmtu.estimates4_keep, cache4]
    exact (IpLayerPmtu.ipv4CacheAtN_age after _ _ _).symm

/-- That event, for IP's record. -/
theorem RoutedAt.age (at_ : RoutedAt mem c₀ h s st) {t : Nat} (after : st.q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 q, Whole.Step (st.hostConfig c₀) ipChoices st.q (.age t keep4 keep6) q ∧
      RoutedAt mem c₀ h s { st with q } ∧
      q = { st.q with pmtu4 := q.pmtu4, paths := { st.q.paths with paths := q.paths.paths }, aged := t } := by
  obtain ⟨keep4, keep6, q, step, inv, same⟩ := at_.inv.age after by_now
  generalize q.pmtu4 = estimates4, q.paths.paths = estimates6 at same
  subst same
  exact ⟨keep4, keep6, _, step _ _, { at_ with inv }, rfl⟩

/-- The event `age` at the host's own time, as a step of IP's record. It leaves the counters. -/
theorem RoutedAt.ages (at_ : RoutedAt mem c₀ h s st) :
    ∃ e q, ReasonedStep c₀ st e { st with q } ∧ (∀ i, RoutedIds c₀ st i e { st with q } i) ∧
      Between s.host.now.val e ∧ RoutedAt mem c₀ h s { st with q } ∧
      q = { st.q with pmtu4 := q.pmtu4, paths := { st.q.paths with paths := q.paths.paths }, aged := s.host.now.val } := by
  obtain ⟨keep4, keep6, q, aged, here, same⟩ := at_.age at_.inv.agedLe le_rfl
  exact ⟨.evolved (.normal (.age s.host.now.val keep4 keep6)), q, ⟨⟨IpEvolvedStep.normal (by not_sets_host) q id aged, IpEvolvedEv.noEnd4 rfl⟩, trivial,
    .of_no_more (by rw [same])⟩, fun _ => .still rfl, rfl, here, same⟩

end IpLayerTop
