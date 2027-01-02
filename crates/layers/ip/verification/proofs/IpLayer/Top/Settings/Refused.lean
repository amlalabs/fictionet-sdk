import Ip.Spec.Routing
import IpLayer.Top.HostReading
import IpLayer.Top.HostSettings
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Runs.Counted4
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.Runs.TakenStep

/-! # What the rules say of a datagram that is refused before it is sent -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st : IpEvolvedState} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
  {below : List Whole.Below} {asked : List Whole.Down} {why : StackBoundary.SendRefusal} {ev : IpEvolvedEv}

/-- The rules let `ev` happen, which changes nothing: a transport asks to send `request` and is refused for `why`. The layer
below was asked `asked` and said `below`. -/
structure RefusedRequest (c₀ : Config) (st : IpEvolvedState) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (below : List Whole.Below) (asked : List Whole.Down) (why : StackBoundary.SendRefusal) (ev : IpEvolvedEv) : Prop where
  step : IpEvolvedStep c₀ st ev st
  ids : ∀ ids, RoutedIds c₀ st ids (.evolved ev) st ids
  below : ipEvolvedBelow c₀ ev = below
  above : ipEvolvedAbove c₀ ev = [.request (RfcFormIpReading.ipRequestOf request)]
  up : ipEvolvedUp c₀ ev = [.refused why]
  down : ipEvolvedDown c₀ ev = asked
  untimed : ipEvolvedTime c₀ ev = none

/-- So the rules run that event. -/
theorem RefusedRequest.run (refused : RefusedRequest c₀ st request below asked why ev) (ids : Whole.Ids4) :
    RoutedIdsRun c₀ st ids [.evolved ev] st ids :=
  .one ⟨refused.step, IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above refused.above)⟩ (refused.ids ids)

/-- A refusal of the rules' host, under routers of the static routes and with an address counted among its own, is such an event. -/
theorem IpEvolvedState.Taking.refuses {clock : U64} {address : TakenAddress} {selected4 : Option U32} {selected6 : Option U128}
    {ev : Whole.Ev} {why : StackBoundary.SendRefusal} {below asked} (taking : st.Taking c₀ clock address none)
    (aged : clock.val = st.q.aged)
    (routed4 : ∀ gw, selected4 = some gw → ∃ to_, LongestPrefixRoute4 (st.routes4.map toSpecRoute4) to_ clock.val (some gw.bv))
    (routed6 : ∀ gw, selected6 = some gw → ∃ to_, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) to_ clock.val (some gw.bv))
    (step : Whole.StepAnyIds4 (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) selected4 selected6) address) ipChoices
      st.q ev st.q)
    (shows : ipEvolvedBelow c₀ (.normal ev) = below ∧
      ipEvolvedAbove c₀ (.normal ev) = [.request (RfcFormIpReading.ipRequestOf request)] ∧
      ipEvolvedUp c₀ (.normal ev) = [.refused why] ∧
      ipEvolvedDown c₀ (.normal ev) = asked ∧ ipEvolvedTime c₀ (.normal ev) = none)
    (plain : hasTakenRule ev = false := by rfl) (away : arrivingDatagram ev = none := by rfl)
    (steady : ¬ ev.Reconfig := by simp [Whole.Ev.Reconfig])
    (quiet : ev.OwnArm → st.LinkRefuses clock.val selected4 selected6 ev := by exact nofun)
    (stays : st.after ev st.q = st := by rfl)
    (ids : ∀ i, RoutedIds c₀ st i (.evolved (.normal ev)) st i := by exact fun _ => .still rfl) :
    RefusedRequest c₀ st request below asked why (.taken ev clock address selected4 selected6) where
  step := by
    obtain ⟨q₁, one, same⟩ := anyIds4_iff.2 step
    exact ⟨quiet, steady, .inl aged, by rw [away]; exact taking, routed4, routed6, st.q, ⟨q₁, takenStep_of_plain plain one, same⟩,
      stays.symm⟩
  ids := ids
  below := shows.1
  above := shows.2.1
  up := shows.2.2.1
  down := shows.2.2.2.1
  untimed := shows.2.2.2.2

/-- The longest packet that the path of `request` is counted to carry. -/
noncomputable def pathCarries (c₀ : Config) (st : IpEvolvedState) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Nat :=
  let host := st.q.cfg6 (st.hostConfig c₀)
  let path := sendKey (RfcFormIpReading.ipSendOf request [])
  if path.ipv6 then min host.mtu6 (st.q.paths.sendLimit host path)
  else st.q.pmtu4.limit (st.hostConfig c₀).mtu4 (addr4 path.destination)

end IpLayerTop
