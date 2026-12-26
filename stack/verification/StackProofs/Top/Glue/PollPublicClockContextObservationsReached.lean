import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpRest
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollEntryAdmittedClockBundle
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollCachedGuardsCache
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import TcpLayer.Top.Calls.HalfOpenArmed
import TcpLayer.Top.Wake.ReachedRow

/-! # What a reached state gives the wake reads

`tcp_host_sound_of_open_resolution` reads the facts the TCP deadline needs from
the reached TCP relation. Link always answers its deadline (`link_wake_ok`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The reached TCP relation gives the facts the TCP deadline needs. -/
theorem tcp_host_sound_of_open_resolution
    {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws mem}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃) :
    TcpHostSound mem t := by
  have armed := fun count i row counted inside read =>
    TcpTop.half_open_armed (count := count) (at_ := i) (row := row) rel counted inside read
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  obtain ⟨_, _, hRowsPlus, _, _⟩ := top.witness
  obtain ⟨n, hCnt, _⟩ := hRowsPlus.1.count_ok
  refine ⟨⟨n, hCnt⟩, top.clock_inv.clock_lt_far, ?_, fun i row hRow => ?_, armed⟩
  · exact ⟨_, (TcpLayerTopInv.owedLaw tcpLaws).as_ref t.owed, top.clock_inv.owed_cap_pos⟩
  · have hLt : i.val < n.val := by
      by_contra hGe
      have hNone := tcpLaws.rows.2.2.1 t.rows n i hCnt (by omega)
      rw [hRow] at hNone
      cases Library.ok_inj hNone
    exact TcpTop.row_sound top.toRel ⟨n, hCnt, hLt, hRow⟩

/-- The same facts for a host whose rows read the same. -/
theorem TcpHostSound.of_rowsAgree {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {host : fictionet_layer_tcp.Tcp TM B G C O} {other : C}
    (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows other)
    (sound : TcpHostSound mem { host with rows := other }) : TcpHostSound mem host := by
  obtain ⟨⟨n, count⟩, clock, ring, rows, armed⟩ := sound
  exact ⟨⟨n, same.count.trans count⟩, clock, ring, fun i row read => rows i row ((same.row i).symm.trans read),
    fun n i row counted inside read => armed n i row (same.count.symm.trans counted) inside ((same.row i).symm.trans read)⟩

/-- Link always answers a deadline. -/
theorem link_wake_ok (link : StackDriven.LinkState) :
    ∃ wake, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      link = ok wake := by
  obtain ⟨far1, farRun, farVal⟩ := Library.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by decide))
  have settled : ∃ wake, fictionet_layer_link.Link.wake_deferred
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      link = ok wake := by
    unfold fictionet_layer_link.Link.wake_deferred
    repeat' split
    all_goals first | exact ⟨_, rfl⟩ | rw [farRun, Std.bind_ok]
    split
    · rename_i low
      have low : link.now.val < far1.val := low
      have top : far1.val ≤ U64.max := by scalar_tac
      have one : (1#u64 : U64).val = 1 := rfl
      obtain ⟨next, run, _⟩ := Library.ok_of_spec
        (U64.add_spec (x := link.now) (y := 1#u64) (by omega))
      exact ⟨next, run⟩
    · exact ⟨_, rfl⟩
  have now : ∃ b, fictionet_layer_link.Link.deferred_now
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      link = ok b := by
    unfold fictionet_layer_link.Link.deferred_now
    split <;> exact ⟨_, rfl⟩
  obtain ⟨b, now⟩ := now
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
  simp only [now, Std.bind_ok]
  repeat' split
  all_goals first | exact settled | exact ⟨_, rfl⟩ | (simp only [Std.bind_ok]; repeat' split)
  all_goals first | exact settled | exact ⟨_, rfl⟩

#print axioms tcp_host_sound_of_open_resolution

end StackGlue.Poll
