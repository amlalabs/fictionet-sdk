import NetProofs.Acceptance.HeapProfile
import NetProofs.Acceptance.HeapWitness
import StackProofs.Acceptance.MessagesLost

/-! # On a heap a message is lost only for a request that the heap refused

`ProgramMeetsRfc` reads one record of the memory of the messages. Whatever record it is, over the requests and writes of a call it
gains what the heap's own record gains (`losses_are_refusals`). `recorded heap` keeps one for every heap that answers, so these wrong
stacks are refused, whatever the heap answers:

* `lost_without_refusal`: one that loses a message in a call in which the heap refused nothing;
* `lost_on_another_request`: one that loses a message with a request that the heap did not refuse. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage StackAccept StackGlue.Poll
open fictionet_net.iface.heap (Heap OnHeap)
open fictionet_net.iface.heap.OnHeapU8AH.Insts (Fictionet_layer_ipMemoryMessageOctets)

set_option autoImplicit false

namespace NetAccept

variable {A G D : Type} {acquire : Bool} {driver : device.Device D} {heap : Heap G A}

/-- From one state to another the octets of the messages went by requests and writes. -/
def OctetsReach (heap : Heap G A) (before after : OnHeap U8 A G) : Prop :=
  Reaches (OnHeap.Insts.CoreConvertAsRefSlice U8 A G) (OnHeap.Insts.CoreConvertAsMutSlice U8 A G)
    (Fictionet_layer_ipMemoryMessageOctets.more heap) before after

/-- The octets of IP's messages in a network on the heap. -/
abbrev octetsIn {grows : Grows heap} (state : (heapOf acquire driver grows).State) : OnHeap U8 A G :=
  state.ifaceState.stack.ip.host.icmp.bytes

section call

variable {grows : Grows heap} {before after : (heapOf acquire driver grows).State} {call : PublicCall _ before after}
  {step : Step} {o : Offsets} {s : Settings} {g told : Program} {r more : Records} {tcpNow : Nat}
  (gives : heap.LATER = ok true) (of : StepOf call step) (shown : CallShows o s g told r more step tcpNow)
  (reaches : OctetsReach heap (octetsIn before) (octetsIn after))
include gives of shown reaches

/-- The requests of the messages lost in a call are the ones that the heap's record gained in it. -/
theorem losses_are_refusals {record : G → List Refusal} (records : RecordsRefusals heap record) {no : List Refusal}
    (gained : record (octetsIn after).heap = record (octetsIn before).heap ++ no) : more.ipLog.filterMap refusalOf = no := by
  have grows_ : ok (heapOf acquire driver grows).ip.grows = ok true := grows.later.choose_spec.symm.trans gives
  have has : ∃ record, Records _ _ _ record := ⟨_, NetCalls.messages_records grows records⟩
  obtain ⟨_, one, two⟩ := reaches.same_gain (NetCalls.messages_records grows records) (refusals_records has)
  obtain rfl := List.append_cancel_left (gained.symm.trans one)
  rw [← grows_] at two
  exact List.append_cancel_left ((one_for_one of shown fun _ => has).symm.trans two)

end call

variable {grows : Grows heap} {before after : (heapOf acquire driver (recorded_grows grows)).State} {call : PublicCall _ before after}
  {step : Step} {o : Offsets} {s : Settings} {g told : Program} {r more : Records} {tcpNow : Nat}
  {e : IpLayerTop.IpNativeRoutedEv} {lost : Refusal}
  (gives : heap.LATER = ok true) (of : StepOf call step) (shown : CallShows o s g told r more step tcpNow)
  (reaches : OctetsReach (recorded heap) (octetsIn before) (octetsIn after)) (there : e ∈ more.ipLog) (loses : refusalOf e = some lost)
include gives of shown reaches there loses

theorem lost_on_another_request {no : List Refusal} (gained : (octetsIn after).heap.2 = (octetsIn before).heap.2 ++ no)
    (other : lost ∉ no) : False :=
  other (losses_are_refusals (grows := recorded_grows grows) gives of shown reaches (recorded_records heap) gained ▸ List.mem_filterMap.mpr ⟨e, there, loses⟩)

theorem lost_without_refusal (same : (octetsIn after).heap.2 = (octetsIn before).heap.2) : False :=
  lost_on_another_request (grows := grows) gives of shown reaches there loses (no := [])
    (same.trans (List.append_nil _).symm) List.not_mem_nil

end NetAccept
