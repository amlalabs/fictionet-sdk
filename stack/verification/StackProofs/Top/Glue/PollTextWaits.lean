import StackProofs.Top.Glue.PollReach
import TcpLayer.Lemmas.SameRows.HeldTextWaits
import TcpLayer.Top.Calls.RunTimersRows

/-! # The wait of held text on the joined TCP table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A history through `api` can go on with TCP's call that starts the wait of held text. -/
abbrev TextWaitsReaches (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) : Prop :=
  ∀ {joined : Layers} {written : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64},
    fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst joined.upper.first tick = ok written →
    PollReach tcp udp api joined { joined with upper := { joined.upper with first := written } }

/-- A history through `api` can go on with TCP's call that runs its timers. -/
abbrev RunTimersReaches (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) : Prop :=
  ∀ {joined : Layers} {written : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64},
    fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst joined.upper.first tick = ok written →
    PollReach tcp udp api joined { joined with upper := { joined.upper with first := written } }

/-- The call on the native host runs on the joined one, and the two views still match. -/
theorem text_waits_by_rows (rows : RowsLawful TcpRows) {s : iface.InterfaceOf R MB} {ss : Sockets}
    {control : Control} {joined : Layers} {host : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64}
    (related : RelatedByRows TcpRows s ss control joined)
    (run : fictionet_layer_tcp.Tcp.held_text_waits Tcp ss.tcp.host tick = ok host) :
    ∃ written, fictionet_layer_tcp.Tcp.held_text_waits Tcp joined.upper.first tick = ok written ∧
      RelatedByRows TcpRows s { ss with tcp := { ss.tcp with host } } control
        { joined with upper := { joined.upper with first := written } } := by
  obtain ⟨written, ran, same⟩ := TcpLayerSameRows.tcp_held_text_waits_rows rows related.1 run
  refine ⟨{ host with rows := written }, ?_, same, ?_⟩
  · rwa [show joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } from
      congrArg (·.upper.first) related.2]
  · dsimp only
    rw [related.2]
    rfl

/-- TCP's timers on the native host run on the joined one, and the two views still match. -/
theorem run_timers_by_rows (rows : RowsLawful TcpRows) {s : iface.InterfaceOf R MB} {ss : Sockets}
    {control : Control} {joined : Layers} {host : fictionet_layer_tcp.Tcp TM B G C O} {tick : U64}
    (related : RelatedByRows TcpRows s ss control joined)
    (run : fictionet_layer_tcp.Tcp.run_timers Tcp ss.tcp.host tick = ok host) :
    ∃ written, fictionet_layer_tcp.Tcp.run_timers Tcp joined.upper.first tick = ok written ∧
      RelatedByRows TcpRows s { ss with tcp := { ss.tcp with host, touched := true } } control
        { joined with upper := { joined.upper with first := written } } := by
  obtain ⟨written, ran, same⟩ := TcpTop.run_timers_rows rows related.1 run
  refine ⟨{ host with rows := written }, ?_, same, ?_⟩
  · rwa [show joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } from
      congrArg (·.upper.first) related.2]
  · dsimp only
    rw [related.2]
    rfl

end StackGlue.Poll
