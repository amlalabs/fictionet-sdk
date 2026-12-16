import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

/-! # A native `udp_step` that asked IP for nothing

`prepare` had nothing to send, a SEND error owed included, or it took a head and
the device had no room. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

open private prepare_of_owed prepare_chose_none from StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- `prepare` answered nothing: every queue, lookup and owed report stays. -/
theorem PublicSourceState.prepare_none {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {now : U64}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (run : udpPrepare mem u now = ok (none, u')) :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups refusal := by
  have laws := udpRowsOkOfLawful storage.rows
  by_cases free : u.send_error = none
  · obtain ⟨s1, r, select⟩ := udp_select_run laws st.body.count now
    obtain rfl := prepare_chose_none free select run
    refine st.with_selection laws ?_ select.count select.rows
    have frame := select.frame
    unfold UdpPullFrame at frame ⊢
    conv_lhs => rw [frame]
  · obtain ⟨_, rfl⟩ := prepare_of_owed free run
    exact st.with_selection laws (by unfold UdpPullFrame; rfl) st.body.count fun i _ => .refl mem _ i

/-- Every native `udp_step` that asked IP for nothing. -/
theorem publicSource_unsent_of_run (storage : UdpStorageLaws (udpMemOf udp))
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {history : PublicSourceHistory} (kind : went = .Nothing ∨ went = .Full)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set = ok (went, s', dev', set'))
    (initial : history.OnRows udp c₀ facts₀ n set) :
    PublicSourceUnsent udp c₀ facts₀ n s.stack.last_now history set set' went ∧
      UdpNoSendLower driver tcp udp isIp s s' ts dev dev' set set' went := by
  obtain ⟨calls, _, lower⟩ := udp_step_no_send_of_run (by rcases kind with rfl | rfl <;> simp) step
  refine ⟨?_, lower⟩
  cases calls with
  | deferred | waits | refused => rcases kind with no | no <;> cases no
  | quiet prepare =>
    obtain ⟨logged, q, tagged, st⟩ := initial
    exact .quiet prepare (PublicSourceHistory.extended_quiet rfl rfl (logged.settled.more [])
      (st.prepare_none storage prepare))
  | full prepare =>
    obtain ⟨logged, _, _, _, q, tagged, st, ⟨e, taken, _, _⟩ | ⟨_, _, _, _, _, _, _, _, taken⟩⟩ :=
      initial.prepared storage prepare
    · refine .fullEntry taken (PublicSourceHistory.extended_quiet ?_ ?_ (logged.settled.more []) st) <;>
        cases e <;> rfl
    · exact .fullOrdinary taken (PublicSourceHistory.extended_quiet rfl rfl (logged.settled.more []) st)

#print axioms publicSource_unsent_of_run

end StackGlue.Poll
