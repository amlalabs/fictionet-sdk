import StackProofs.Top.Glue.PollAnyIpSender4Native
import IpLayer.Top.Runs.Counted4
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

/-- It takes the Identifications the model step takes. -/
theorem sendEv_ids {st st' : IpEvolvedState} {i i' : Whole.Ids4} (ids : IpLayerId4.IdsStep c₀ st.q i ev st'.q i') :
    RoutedIds c₀ st i (.evolved (sendEv ev clock address sg4 sg6)) st' i' := by
  unfold sendEv; split <;> exact ids

/-- A step of the host with the address among its own is this event of the relation. -/
theorem sendEv_step {st : IpEvolvedState} {q' : Whole.State}
    (steady : ¬ ev.Reconfig) (plain : sendsError6 ev = false) (aged : clock.val = st.q.aged)
    (taking : st.Taking c₀ clock address none) (datagram : arrivingDatagram ev = none)
    (lookup4 : ∀ gw, sg4 = some gw → ∃ dst,
      LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst clock.val (some gw.bv))
    (lookup6 : ∀ gw, sg6 = some gw → ∃ dst,
      LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst clock.val (some gw.bv))
    (step : Whole.StepAnyIds4 (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) address)
      ipChoices st.q ev q')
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
    exact ⟨quiet, steady, .inl aged, lookup4, lookup6, q', anyIds4_iff.2 step, rfl⟩
  · refine ⟨quiet, steady, .inl aged, by rw [datagram]; exact taking, lookup4, lookup6, q', ?_, rfl⟩
    obtain ⟨q₁, one, same⟩ := anyIds4_iff.2 step
    refine ⟨q₁, ?_, same⟩
    cases ev <;> first | exact one | cases plain

#print axioms sendEv_reads
#print axioms sendEv_step

end StackGlue.Poll
