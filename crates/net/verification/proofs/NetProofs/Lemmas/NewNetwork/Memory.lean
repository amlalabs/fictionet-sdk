import NetProofs.Acceptance.NewNetwork
import NetProofs.Lemmas.Calls.FreshMemory
import NetProofs.Lemmas.Calls.OwnedMemory
import NetProofs.Top.Calls.Build
import UdpLayer.Top.Limits
import UdpLayer.Top.QueueNew

/-! # The memory and the start of the statement are the ones `Builder::build` makes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open SameVec

set_option autoImplicit false

namespace NetAccept

variable {A G D : Type} {acquire : Bool} {driver : device.Device D}
  {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later}

theorem times_same {α : Type} (n : Usize) (x : α) : Times n x (same x n) :=
  same_val x n

theorem new_memory {cfg : sockets.layout.SocketConfig} {g : G} {memory : HeapMemory A G}
    (fresh : NetCalls.FreshMemory cfg g memory) : NewMemory cfg g memory := by
  obtain ⟨tcpRows, tcpOwed, tcpEntries, udpRows, udpAddresses, udpEntries⟩ := memory
  obtain ⟨⟨row, ⟨runs, count, made⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := fresh
  refine ⟨⟨_, _, _, _, _, row, times_same _ _, times_same _ _, times_same _ _, times_same _ _, ?_, made,
    times_same _ _⟩,
    times_same _ _, times_same _ _, ⟨_, _, _, _, _, _, times_same _ _, times_same _ _, times_same _ _,
      times_same _ _, UdpLayerTop.queue_new_eq _ _ _ _ _ _, UdpLayerTop.queue_new_eq _ _ _ _ _ _,
      times_same _ _, rfl⟩, rfl, rfl, times_same _ _, rfl⟩
  rw [← count]
  exact times_same _ _

theorem on_settings {B : Type} {b : Builder B acquire} {memory : HeapMemory A G} {dev : D}
    {now : time.Instant} {state : (heapOf acquire driver grows).State}
    {link : (heapOf acquire driver grows).link.Arenas} {ip : (heapOf acquire driver grows).ip.Arenas}
    {start : PublicNetStart (heapOf acquire driver grows) state}
    (asked : NetCalls.Asked (p := heapOf acquire driver grows) b link ip (sizesOf b.limits) memory dev now start) :
    OnSettings (p := heapOf acquire driver grows) b link ip memory dev now start where
  now := asked.now
  device := asked.device
  address := asked.address.trans (by cases b.hardware <;> rfl)
  receiveLimit := asked.receiveLimit
  linkSources := asked.linkSources
  ports := asked.ports
  ipv4Ids := asked.ipv4Ids
  isnKey := asked.tcpKey
  cookieKey := asked.cookieKey
  udpHost := asked.udpHost.trans (UdpLayerTop.zero_host _)
  id := asked.id
  linkArenas := asked.linkArenas
  ipArenas := asked.ipArenas
  packetBytes := asked.packetBytes
  tcpSizes := asked.tcpCfg
  udpSizes := asked.udpCfg
  tcpRows := asked.tcpArenas
  tcpEntries := asked.tcpEntries
  udpRows := asked.udpArenas
  udpEntries := asked.udpEntries
  capacities := asked.caps

end NetAccept
