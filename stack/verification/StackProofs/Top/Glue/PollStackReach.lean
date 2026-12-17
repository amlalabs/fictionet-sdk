import StackProofs.Top.Glue.PollEntryPrefixArrive
import TcpLayer.Effect.Tcp.TakesRefused

/-! The native socket boundary and the shipped stack's refusal relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- The interface history with the shipped stack's upper refusal policy. -/
abbrev PollReachNoTcpUpperRefusal
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial current : Layers) :=
  Reach (pollTakes tcp udp R MB) api
    (pairBackUp (fun _ _ => False) (fun _ _ => True)) initial
    (pairSized (fun _ _ => True) (fun _ _ => True)) current

private theorem tcp_upper_refusal_keeps_joined
    (state : Layers) (now : U64) (why : fictionet_interface_streams.tcp.TcpError) :
    (pollTakes tcp udp R MB).refused state now (.First why) = ok state := by
  simp only [layer.Chain.Insts.Fictionet_coreLayerTakes.refused,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused,
    TcpEffect.Tcp.takes_refused_eq, Std.bind_ok]

/-- An upper refusal of a TCP notice has the same successor as taking the
notice alone. UDP refusals retain their receipt. An outer arrival never holds. -/
theorem PollReach.without_tcp_upper_refusals {Q A : Type} {api : Api Layers Q A}
    {initial final : Layers} (run : PollReach tcp udp api initial final) :
    PollReachNoTcpUpperRefusal tcp udp api initial final := by
  refine Reach.oneCall run Reach.start ?_
  intro before after tick kind prior call
  cases call with
  | arrive ran released => exact .arrive prior ran released
  | refused arrived back refused =>
    rename_i notice why
    cases why <;> cases notice <;> simp only [pairBackUp] at back
    · rw [tcp_upper_refusal_keeps_joined] at refused
      cases Library.ok_inj refused
      exact .arrive prior arrived (by intro impossible; cases impossible)
    · refine .refused prior arrived ?_ refused
      exact back
  | release arrived _ =>
    exact (iface_arrive_ne_held tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst arrived rfl).elim
  | heldRefused arrived _ _ _ _ =>
    exact (iface_arrive_ne_held tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst arrived rfl).elim
  | call admitted ran => exact .call prior admitted ran
  | pull ran => exact .pull prior ran
  | pulledRefused pulled back refused =>
    rename_i notice why
    cases why <;> cases notice <;> simp only [pairBackUp] at back
    · rw [tcp_upper_refusal_keeps_joined] at refused
      cases Library.ok_inj refused
      exact .pull prior pulled
    · refine .pulledRefused prior pulled ?_ refused
      exact back
  | want ran => exact .want prior ran
  | prepare ran => exact .prepare prior ran
  | emit prepared size emitted => exact .emit prior prepared size emitted
  | unsent prepared refused => exact .unsent prior prepared refused
  | deferred prepared postponed => exact .deferred prior prepared postponed
  | wrap header size fits wrapped => exact .wrap prior header size fits wrapped

#print axioms PollReach.without_tcp_upper_refusals

end StackGlue.Poll
