import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinTurnLimit
import StackProofs.Top.Glue.PollDeviceGrantTrim

/-! # One native transport step

The step of the transport whose turn it is, read on the Link without the receive limit and with a device that lends what is asked.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes networkTakes transportsTakes)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The native state with no receive limit on its Link. -/
abbrev publicUnlimited (s : p.State) : p.State :=
  { s with ifaceState := { s.ifaceState with stack := unlimitedStack s.ifaceState.stack } }

/-- One step of the transport `turn`. -/
abbrev PublicTurnStep (turn : layer.Turn) (isIp : Bool) (driver : device.Device p.D) (now : fictionet_core.Time)
    (before after : p.State) (went : iface.Went) : Prop :=
  (match turn with
    | .First => iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem driver p.tcp p.udp before.ifaceState now before.dev before.sockets
    | .Second => iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem driver p.tcp p.udp before.ifaceState now before.dev
        before.sockets) = ok (went, after.toTuple)

section Step

variable {m : PublicModel p} {before after : p.State} {turn : layer.Turn} {isIp : Bool} {now : fictionet_core.Time}

/-- The step on the Link without the limit, with a device that lends what is asked. -/
theorem PublicTurnStep.unlimited {went : iface.Went} (step : PublicTurnStep turn isIp p.driver now before after went) :
    PublicTurnStep turn isIp (trimmedDriver p.driver) now (publicUnlimited before) (publicUnlimited after) went ∧
      after.ifaceState.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit ∧
      after.ifaceState.stack.config_gen = before.ifaceState.stack.config_gen := by
  cases turn with
  | First =>
    obtain ⟨ran, kept⟩ := TurnLimit.tcp_step_unlimited p.driver p.tcp p.udp step
    exact ⟨tcp_step_trimmed_of_native ran, kept⟩
  | Second =>
    obtain ⟨ran, kept⟩ := TurnLimit.udp_step_unlimited p.driver p.tcp p.udp step
    exact ⟨udp_step_trimmed_of_native ran, kept⟩

/-- IP's headers are as short as a packet can be. -/
theorem PublicPollAt.header_bound (spec : PublicIpSpec p) (at_ : PublicPollAt p before m) (request)
    (header : layer.Header (fictionet_interface_packets.Frame U32))
    (run : (ipLayer p.ip).header before.ifaceState.stack.ip request =
      ok (.Now header, before.ifaceState.stack.ip)) : header.len.val ≤ U32.max := by
  have ip : PublicIpRel m before.ifaceState.stack.ip m.ipLog m.ipEvents := by
    rcases at_.lower.lower with staged | aligned
    · exact ⟨staged.ip, .refl⟩
    · exact ⟨aligned.ip, .refl⟩
  obtain ⟨_, _, ran, _, _, bounded⟩ := (spec m).header_decision request ip
  refine ((bounded header (Library.ok_pair_inj (ran.symm.trans run)).1).1).trans ?_
  unfold RfcFormIpReading.ipMaxPacketLen
  scalar_tac

end Step

end StackGlue.Poll
