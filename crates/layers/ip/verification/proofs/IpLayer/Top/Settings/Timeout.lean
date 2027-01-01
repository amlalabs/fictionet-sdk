import IpLayer.Step.Setters
import IpLayer.Top.Runs.Setting
import IpLayer.Top.Settings.CallsAt

/-! # `Ip::set_reassembly_timeout_ms`, by the rules -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- A change of `any_ip` and of the reassembly timeout, to one IP takes, keeps the invariant: nothing else reads them. -/
theorem RoutedInv.with_settings {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (on : Bool) {ms : U64} (positive : 0 < ms.val) (half : ms.val ≤ U64.max / 2) :
    RoutedInv mem { c with any_ip := on, reassembly_timeout_ms := ms } e4 e6 r4 r6 g4 g6
      { s with host := { s.host with config := { c with any_ip := on, reassembly_timeout_ms := ms } } }
      { q with timeout4 := ms.val } := by
  obtain rfl := inv.cfgEq
  exact { inv with
    cfgEq := rfl
    timeout4 := rfl
    timeoutHalf := half
    cfgOk := { inv.cfgOk with reassembly_timeout_pos := positive }
    pmax := { inv.pmax with }
    routeCache := { inv.routeCache with }
    redirGateway := fun set => { inv.redirGateway set with }
    paths := { inv.paths with }
    pmtu4 := by
      obtain ⟨entries, view, estimates, floor, stamps⟩ := inv.pmtu4
      exact ⟨entries, view, estimates, floor, stamps⟩
    six := { inv.six with } }

variable {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- **`Ip::set_reassembly_timeout_ms`** is the event `.timeout` with its answer. -/
theorem CallsAt.set_reassembly_timeout (here : CallsAt mem c₀ limits h k s st) (ms : U64) :
    ∃ s' answer st', Ip.set_reassembly_timeout_ms mem s ms = ok (answer, s') ∧
      IpSettingStep c₀ st (.timeout ms answer) st' ∧
      CallsAt mem c₀ limits { h with config := { h.config with reassembly_timeout_ms := st'.timeout4 } }
        { k with offered := none } s' st' := by
  have asked : fictionet_layer_ip.reassembly_timeout_valid ms = ok (RfcFormIpReading.reassemblyTimeoutOk ms.val) :=
    IpLayerConfigValid.reassembly_timeout_valid_eq ms
  unfold Ip.set_reassembly_timeout_ms
  rw [asked, bind_ok]
  cases taken : RfcFormIpReading.reassemblyTimeoutOk ms.val with
  | false =>
    refine ⟨s, false, st, rfl, IpSettingStep.timeout_iff.2 ⟨taken.symm, rfl⟩, ?_⟩
    have same : h.config.reassembly_timeout_ms = st.timeout4 := by rw [here.settings]
    rw [← same]; exact { here with offered := nofun }
  | true =>
    have bounds : 0 < ms.val ∧ ms.val ≤ U64.max / 2 := by simpa [RfcFormIpReading.reassemblyTimeoutOk] using taken
    let h' : Hosted := { h with config := { h.config with reassembly_timeout_ms := ms } }
    let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
      { s with host := { s.host with config := { h.config with reassembly_timeout_ms := ms } } }
    let st' : IpEvolvedState := { st with timeout4 := ms, q := { st.q with timeout4 := ms.val } }
    have inv : RoutedInv mem h'.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s' st'.q :=
      here.at_.inv.with_settings h.config.any_ip bounds.1 bounds.2
    have settings : h'.SettingsOf c₀ st' := by
      show { h.config with reassembly_timeout_ms := ms } = _
      rw [here.settings]
    exact ⟨s', true, st', by simp [s', here.at_.inv.cfgEq], IpSettingStep.timeout_iff.2 ⟨taken.symm, rfl⟩, { here with
      at_ := { here.at_ with
        inv, host := inv.hostConfig (h := h') (st := st') settings here.at_.addresses4 here.groups4 here.groups6 }
      settings, offered := nofun, reports := here.reports.kept (by simp [groupsRead, s', here.at_.inv.cfgEq]) }⟩

end IpLayerTop
