import IpLayer.Top.Settings.CallsAt

/-! # Joining and leaving a group, by the rules -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerMulticast IpLayerReports
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- A group call keeps the invariant, for the groups it leaves. -/
theorem RoutedInv.with_groups {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {call : MulticastCall} {answer : Bool}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (answers : GroupCallAnswers s.host call answer host)
    (carried : groups6Of host ≠ [] → 1280 ≤ c.mtu.val) :
    RoutedInv mem c e4 e6 r4 r6 (groups4Of host) (groups6Of host) { s with host } q := by
  rw [answers.others]
  exact { inv with
    cfgOk := { inv.cfgOk with
      groups4_ok := fun g inside =>
        have ok := answers.tables.reported4 g inside
        ⟨ok.1, fun same => ok.2 (by rw [same]; rfl)⟩
      groups6_ok := fun g inside =>
        have ok := answers.tables.reported6 g inside
        ⟨by simpa [FictionetSpec.Ip.MulticastWire.v6IsMulticast] using ok.1, ok.2.2,
          fun same => ok.2.1 (by rw [same]; exact mld_all_nodes_bv), carried (List.ne_nil_of_mem inside)⟩ }
    pmax := { inv.pmax with }
    groups4Len := answers.tables.room4, groups4Take := rfl, groups6Len := answers.tables.room6, groups6Take := rfl
    routeCache := { inv.routeCache with } }

/-- **Joining or leaving a group**, its report put behind those still due, is the event `.group` with the call and its
answer. -/
theorem CallsAt.group (here : CallsAt mem c₀ limits h k s st) (call : MulticastCall) :
    ∃ host' change st', call.onHost mem s.host = ok (change.answer, host') ∧ change.call = call ∧
      IpSettingStep c₀ st (.group change) st' ∧
      CallsAt mem c₀ limits { h with groups4 := st'.groups4, groups6 := st'.groups6 }
        { k with offered := none } { s with host := host' } st' := by
  obtain ⟨answer, host, run, answers⟩ := group_call_answers mem here.reports.tables call
  let change : IpGroupCall := ⟨call, answer, groups4Of host, groups6Of host⟩
  let h' : Hosted := { h with groups4 := groups4Of host, groups6 := groups6Of host }
  have reports := here.reports.called answers
  have inv := here.at_.inv.with_groups answers fun some_ => by
    have carried := reports.carried (.inl some_)
    rwa [answers.others, here.at_.inv.cfgEq] at carried
  have tables := answers.groups
  have mtu : h.config.mtu = c₀.mtu := by rw [here.settings]
  rw [here.at_.inv.cfgEq, mtu, here.reports.reports, show groups4Of s.host = st.groups4 from
    here.at_.inv.groups4Take.trans here.groups4.symm, show groups6Of s.host = st.groups6 from
    here.at_.inv.groups6Take.trans here.groups6.symm] at tables
  refine ⟨host, change, change.state st, run, rfl, ⟨tables, rfl⟩, ?_⟩
  have settled : (h' : Hosted).SettingsOf c₀ (change.state st) := here.settings
  have at_ : RoutedAt mem c₀ h' { s with host } (change.state st) := { here.at_ with
    inv
    host := RoutedInv.hostConfig (h := h') (st := change.state st) inv settled here.at_.addresses4 rfl rfl
    entries4 := by rw [answers.others]; exact here.at_.entries4 }
  rw [answers.others] at at_ reports ⊢
  exact { here with at_, settings := settled, groups4 := rfl, groups6 := rfl, reports, offered := nofun }

end IpLayerTop
