import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLift
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenance

/-! # Native UDP calls that write nothing the public source history reads

`unblocked` clears the deferral marks, `learned` takes the `TooBig` IP left, and
`prepare` while a report is owed only drops the sender selection. Each is stated
for any returned socket set whose UDP state is the one the call gave. The history
may hold any DF mode, named sources and lookups. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

local notation "UdpLayer" mem => Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
local notation "UdpLearns" mem => Udp.Insts.Fictionet_coreLayerLearnsTooBig mem

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem publicSource_unblocked_on_rows {history : PublicSourceHistory} {set set' : Sockets}
    (laws : RowsOk (udpRowsOf udp))
    (initial : history.OnRows udp c₀ facts₀ n set)
    (run : (UdpLayer (udpMemOf udp)).unblocked set.udp.udp = ok set'.udp.udp) :
    UdpUnblocked (udpMemOf udp) set.udp.udp set'.udp.udp ∧ history.OnRows udp c₀ facts₀ n set' := by
  have count := initial.native_checks.1
  obtain ⟨read, _⟩ := udp_unblocked_of_run laws count run
  refine ⟨read, initial.framed_same laws ⟨by rw [read.fields], read.count, fun i _ => ⟨fun none => ?_,
    fun sock some_ => ?_⟩⟩ (by rw [read.fields])⟩
  · rw [read.row i, none, Std.bind_ok]; rfl
  · exact ⟨_, by rw [read.row i, some_, Std.bind_ok]; rfl⟩

theorem publicSource_learned_on_rows {history : PublicSourceHistory} {set set' : Sockets}
    (laws : RowsOk (udpRowsOf udp))
    {lesson : Option fictionet_interface_datagrams.TooBig}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (run : (UdpLearns (udpMemOf udp)).learned set.udp.udp = ok (lesson, set'.udp.udp)) :
    lesson = set.udp.udp.too_big ∧ set'.udp.udp = { set.udp.udp with too_big := none } ∧
      history.OnRows udp c₀ facts₀ n set' := by
  change Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned (udpMemOf udp) set.udp.udp = ok (lesson, _) at run
  unfold Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
  obtain ⟨answer, next⟩ := Library.ok_pair_inj run
  refine ⟨answer.symm, next.symm, initial.framed_same laws ⟨?_, ?_, ?_⟩ ?_⟩ <;> rw [← next]
  exact fun i _ => ⟨id, fun sock read => ⟨sock.deferred, read⟩⟩

theorem publicSource_prepare_owed_on_rows {history : PublicSourceHistory} {set set' : Sockets}
    (laws : RowsOk (udpRowsOf udp)) {now : U64}
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (initial : history.OnRows udp c₀ facts₀ n set) (owed : set.udp.udp.send_error ≠ none)
    (run : udpPrepare (udpMemOf udp) set.udp.udp now = ok (header, set'.udp.udp)) :
    header = none ∧ set'.udp.udp = { set.udp.udp with chosen := core.num.Usize.MAX } ∧
      history.OnRows udp c₀ facts₀ n set' := by
  obtain ⟨none, next⟩ : header = none ∧ set'.udp.udp = { set.udp.udp with chosen := core.num.Usize.MAX } := by
    cases error : set.udp.udp.send_error with
    | none => exact (owed error).elim
    | some _ =>
      simp only [udpPrepare, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, error] at run
      obtain ⟨answer, next⟩ := Library.ok_pair_inj run
      exact ⟨answer.symm, by rw [← next]; simp only [error]⟩
  have frame : UdpSourceFrame (udpMemOf udp) n set.udp.udp set'.udp.udp := by
    rw [next]
    exact ⟨rfl, rfl, fun i _ => ⟨id, fun sock read => ⟨sock.deferred, read⟩⟩⟩
  exact ⟨none, next, initial.settled_of_owed owed ▸ initial.framed laws frame⟩

#print axioms publicSource_unblocked_on_rows
#print axioms publicSource_learned_on_rows
#print axioms publicSource_prepare_owed_on_rows

end StackGlue.Poll
