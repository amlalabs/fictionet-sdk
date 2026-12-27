import StackProofs.Top.Glue.PollAnyIpSender4Native
import IpLayer.Top.Runs.TakenStep
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! The event of a send, or of its refusal, under a static route, with `any_ip` on or off: the one
there was when the host holds the source, and `.taken` with the address when it only takes it in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams IpLayerWire IpLayerHost IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The event of the model step `ev` with the static routers `sg4` and `sg6` selected at `clock`
and `address` taken in. -/
def sendEv (ev : Whole.Ev) (clock : U64) (address : TakenAddress) (sg4 : Option U32) (sg6 : Option U128) :
    IpEvolvedEv :=
  if address.v4 = none ∧ address.v6 = none then .routed ev clock.val sg4 sg6
  else .taken ev clock address sg4 sg6

variable {c₀ : Config} {ev : Whole.Ev} {clock : U64} {address : TakenAddress} {sg4 : Option U32}
  {sg6 : Option U128}

theorem sendEv_none : sendEv ev clock {} sg4 sg6 = .routed ev clock.val sg4 sg6 := rfl

theorem sendEv_preservesSix : (sendEv ev clock address sg4 sg6).PreservesSix := by
  unfold sendEv; split <;> trivial

/-- The event shows what the model step shows, whatever was taken in. -/
theorem sendEv_reads :
    ipEvolvedBelow c₀ (sendEv ev clock address sg4 sg6) = ipEvolvedBelow c₀ (.normal ev) ∧
    ipEvolvedAbove c₀ (sendEv ev clock address sg4 sg6) = ipEvolvedAbove c₀ (.normal ev) ∧
    ipEvolvedUp c₀ (sendEv ev clock address sg4 sg6) = ipEvolvedUp c₀ (.normal ev) ∧
    ipEvolvedDown c₀ (sendEv ev clock address sg4 sg6) = ipEvolvedDown c₀ (.normal ev) ∧
    ipEvolvedTime c₀ (sendEv ev clock address sg4 sg6) = ipEvolvedTime c₀ (.normal ev) := by
  unfold sendEv; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A step of the host with the address among its own is this event of the relation. -/
theorem sendEv_step {st : IpEvolvedState} {q' : Whole.State}
    (steady : ¬ ev.Reconfig) (plain : sendsError6 ev = false) (aged : clock.val = st.q.aged)
    (taking : st.Taking c₀ clock address none) (datagram : arrivingDatagram ev = none)
    (lookup4 : ∀ gw, sg4 = some gw → ∃ dst,
      LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst clock.val (some gw.bv))
    (lookup6 : ∀ gw, sg6 = some gw → ∃ dst,
      LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst clock.val (some gw.bv))
    (step : CountedIds4 c₀ (Whole.Step (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) address)
      ipChoices) st.q ev q')
    (quiet : ¬ ev.SetsHost := by not_sets_host) (stays : st.after ev q' = { st with q := q' } := by rfl) :
    IpEvolvedStep c₀ st (sendEv ev clock address sg4 sg6) { st with q := q' } := by
  rw [← stays]
  unfold sendEv
  split
  · rename_i nothing
    have same : hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) address =
        hostConfigWithStatic (st.hostConfig c₀) sg4 sg6 := by
      simp [hostConfigTaking, TakenAddress.names4, TakenAddress.names6, nothing.1, nothing.2]
    rw [same] at step
    exact ⟨quiet, steady, .inl aged, lookup4, lookup6, q', step, rfl⟩
  · refine ⟨quiet, steady, .inl aged, by rw [datagram]; exact taking, lookup4, lookup6, q', ?_, rfl⟩
    obtain ⟨⟨q₁, one, same⟩, counted⟩ := step
    refine ⟨⟨q₁, ?_, same⟩, counted⟩
    cases ev <;> first | exact one | cases plain

/-- And the other way: the event is a step of the host with the address among its own. -/
theorem sendEv_step_inv {st st' : IpEvolvedState} (plain : sendsError6 ev = false)
    (step : IpEvolvedStep c₀ st (sendEv ev clock address sg4 sg6) st') :
    ∃ q', CountedIds4 c₀ (Whole.Step (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) address)
      ipChoices) st.q ev q' ∧ st' = st.after ev q' := by
  unfold sendEv at step
  split at step
  · rename_i nothing
    have same : hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) address =
        hostConfigWithStatic (st.hostConfig c₀) sg4 sg6 := by
      simp [hostConfigTaking, TakenAddress.names4, TakenAddress.names6, nothing.1, nothing.2]
    obtain ⟨_, _, _, _, _, q', step, rfl⟩ := step
    exact ⟨q', by rw [same]; exact step, rfl⟩
  · obtain ⟨_, _, _, _, _, _, q', step, rfl⟩ := step
    obtain ⟨⟨q₁, one, same⟩, counted⟩ := step
    exact ⟨q', ⟨⟨q₁, takenStep_plain plain one, same⟩, counted⟩, rfl⟩

/-- On the evolved relation the sender of the request `rq` is an address taken in at the clock. -/
theorem IpNativeEvolvedAt.sender_taking {R MB : Usize} {c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {rq : IpSend U32 Unit}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.Taking c₀ s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) none :=
  senderOf_taking (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq atSt.inv.six.held
    atSt.hostConfig_eq

/-- On the evolved relation: the event of the request `rq`, with the routers its longest live
routes name. -/
theorem IpNativeEvolvedAt.step_send {R MB : Usize} {c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {rq : IpSend U32 Unit}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (steady : ¬ ev.Reconfig) (plain : sendsError6 ev = false) (datagram : arrivingDatagram ev = none)
    (lookup4 : ∀ gw, sg4 = some gw → ∃ dst,
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst s.host.now.val (some gw.bv))
    (lookup6 : ∀ gw, sg6 = some gw → ∃ dst,
      LongestPrefixRoute6 (r6.map toSpecRoute6) dst s.host.now.val (some gw.bv))
    (step : CountedIds4 c (Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) sg4 sg6)
      (senderOf c e4 e6 r4 r6 s.host.now rq)) ipChoices) st.q ev q')
    (quiet : ¬ ev.SetsHost := by not_sets_host) (stays : st.after ev q' = { st with q := q' } := by rfl) :
    IpEvolvedStep c₀ st (sendEv ev s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) sg4 sg6)
      { st with q := q' } :=
  sendEv_step steady plain atSt.aged.symm
    atSt.sender_taking datagram (fun gw is => (lookup4 gw is).imp fun _ best => longest4_set (atSt.routes4Eq ▸ best))
    (fun gw is => (lookup6 gw is).imp fun _ best => longest6_set (atSt.routes6Eq ▸ best))
    (by rw [atSt.hostConfig_eq]; exact step.of_key (by rw [atSt.cfgBase])) quiet stays

#print axioms sendEv_reads
#print axioms sendEv_step_inv
#print axioms IpNativeEvolvedAt.step_send
#print axioms sendEv_step

end StackGlue.Poll
