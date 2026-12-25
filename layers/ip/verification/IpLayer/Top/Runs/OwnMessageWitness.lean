import IpLayer.Top.Runs.FinishWitness
import IpLayer.Top.Runs.OwnMessage

/-! A host with no packet that joins ff02::1:3: it owes an MLDv2 report of 76 octets, the longest message
`ipNativeRoutedRuns_owesOwn` allows. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop.OwnMessageWitness

open FinishWitness

def group : U128 := 0xff020000000000000000000000010003#u128

def join : IpGroupCall where
  call := .join6 group
  answer := true
  groups4 := []
  groups6 := [group]
  addrs6 := []
  born := some ((MulticastCall.join6 group).frameFrom addresses [])

def joining : IpNativeRoutedEv := .evolved (.setting (.group join))

theorem joined_reached : IpNativeRoutedRuns settings addresses [] [] noAddress6 [joining] (join.state start) :=
  .snoc start_reached
    ⟨⟨⟨.added ⟨by decide, by unfold mldReportableGroup; decide⟩ (by decide) (by decide), rfl⟩, rfl, rfl, rfl⟩,
    IpEvolvedEv.noEnd4 rfl⟩

theorem joined_noPacket : NoPacket True ([joining].flatMap (ipNativeRoutedBelow settings))
    ([joining].flatMap (ipNativeRoutedAbove settings)) where
  input := fun _ => List.not_mem_nil
  handBack := fun _ _ _ _ => List.not_mem_nil

theorem report_octets : (join.call.frameFrom start.addrs4 join.addrs6).bytes.length = 76 := by
  simp [join, MulticastCall.frameFrom, MulticastCall.octetsFrom, IpLayerMulticast.mldPacket_length]

/-- Wrong: that a message of 76 octets says a packet came. -/
theorem no_smaller_bound : ¬ ∀ (l : List IpNativeRoutedEv) (st : IpEvolvedState),
    IpNativeRoutedRuns settings addresses [] [] noAddress6 l st →
    NoPacket True (l.flatMap (ipNativeRoutedBelow settings)) (l.flatMap (ipNativeRoutedAbove settings)) →
      ∀ f ∈ st.q.owed, f.bytes.length ≤ 75 := fun all => by
  have short := all _ _ joined_reached joined_noPacket _ List.mem_cons_self
  exact absurd (report_octets ▸ short) (by decide)

#print axioms no_smaller_bound

end IpLayerTop.OwnMessageWitness
