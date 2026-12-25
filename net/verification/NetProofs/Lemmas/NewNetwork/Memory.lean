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

variable {D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D}

theorem times_same {α : Type} (n : Usize) (x : α) : Times n x (same x n) :=
  same_val x n

theorem new_memory {cfg : sockets.layout.SocketConfig} {memory : NetCalls.HeapMemory}
    (fresh : NetCalls.FreshMemory cfg memory) :
    NewMemory (acquire := acquire) (R := R) (MB := MB) (driver := driver) cfg memory := by
  obtain ⟨tcpRows, tcpOwed, tcpEntries, udpRows, udpAddresses, udpEntries⟩ := memory
  obtain ⟨⟨row, ⟨runs, count, made⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := fresh
  refine ⟨⟨_, _, _, _, _, row, times_same _ _, times_same _ _, times_same _ _, times_same _ _, ?_, made,
    times_same _ _⟩,
    times_same _ _, times_same _ _, ⟨_, _, _, _, _, _, _, times_same _ _, times_same _ _, times_same _ _,
      times_same _ _, UdpLayerTop.queue_new_eq _ _ _ _ _ _, UdpLayerTop.queue_new_eq _ _ _ _ _ _, ?_,
      times_same _ _⟩, rfl, times_same _ _⟩
  · rw [← count]
    exact times_same _ _
  · unfold fictionet_net.iface.build.unbound
    rfl

theorem on_settings {config : NetConfig} {cfg : sockets.layout.SocketConfig} {memory : NetCalls.HeapMemory} {dev : D}
    {now : time.Instant} {state : (NetCalls.heap acquire R MB driver).State}
    {start : PublicNetStart (NetCalls.heap acquire R MB driver) state}
    (asked : NetCalls.Asked (p := NetCalls.heap acquire R MB driver) config cfg memory dev now start) :
    OnSettings (p := heapOf acquire R MB driver) config cfg memory dev now start where
  now := asked.now
  device := asked.device
  address := asked.address.trans (by cases config.hardware <;> rfl)
  receiveLimit := asked.receiveLimit
  linkSources := asked.linkSources
  ports := asked.ports
  ipv4Ids := asked.ipv4Ids
  isnKey := asked.tcpKey
  cookieKey := asked.cookieKey
  udpHost := asked.udpHost.trans (UdpLayerTop.zero_host _)
  id := asked.id
  tcpSizes := asked.tcpCfg
  udpSizes := asked.udpCfg
  tcpRows := asked.tcpArenas
  tcpEntries := asked.tcpEntries
  udpRows := asked.udpArenas
  udpEntries := asked.udpEntries
  capacities := asked.caps

end NetAccept
