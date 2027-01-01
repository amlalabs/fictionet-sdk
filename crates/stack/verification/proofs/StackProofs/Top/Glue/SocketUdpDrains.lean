import StackProofs.Top.Glue.SocketUdpNotes
import StackProofs.Effect.Sockets.UdpPullAll

/-! # The loop that pulls UDP, with the reports it takes

The native loop is a run of UDP's own pulls. The set it leaves is the native `note_error` run on
the refusals those pulls handed up (`UdpSetAfter`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {UM UE U P Rows Addr : Type}
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "UdpMem" => fictionet_layer_udp.memory.Memory UM U P Rows Addr
local notation "UdpTakes" =>
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple

/-- Pulls of UDP at one clock, and the reports they hand up, in order. -/
inductive UdpPulls (mem : UdpMem) (now : U64) : UdpState → List UdpLayerSim.Ab → UdpState → Prop where
  | nil (u : UdpState) : UdpPulls mem now u [] u
  | cons {u mid out : UdpState} {p : layer.Pulled UdpLayerSim.Ab} {reports : List UdpLayerSim.Ab}
      (pull : (UdpTakes mem).pull u now = ok (p, mid)) (rest : UdpPulls mem now mid reports out) :
      UdpPulls mem now u (pulledReports p ++ reports) out

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "mem" => udp.fictionet_layer_udpmemoryMemoryInst

/-- A run of the set's own pulls, and what it did. -/
def UdpSetPulled (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : U64) (s s' : UdpSet) : Prop :=
  ∃ reports, UdpPulls udp.fictionet_layer_udpmemoryMemoryInst now s.udp reports s'.udp ∧
    UdpSetAfter udp s s' s'.udp reports

/-- `pull_all` is a run of UDP's own pulls. Their refusals are noted, in order, and nothing else in
the set's UDP part changes. It says so when one of them handed a report up. -/
theorem pull_all_pulled {s s' : UdpSet} {now : U64} {handed : Bool}
    (run : sockets.udp.UdpSockets.pull_all udp s now = ok (handed, s')) :
    ∃ reports, UdpPulls mem now s.udp reports s'.udp ∧ UdpSetAfter udp s s' s'.udp reports ∧
      (reports ≠ [] → handed = true) := by
  obtain ⟨_, -, taken⟩ := StackEffect.udpSockets_pull_all_taken run
  clear run
  generalize false = had at taken
  induction taken with
  | last once _ =>
    obtain ⟨p, pull, idle, after⟩ := pull_once_inv once
    cases p with
    | Nothing => exact ⟨[], .cons pull (.nil _), after, fun some_ => absurd rfl some_⟩
    | _ => cases idle
  | up once rest ih =>
    obtain ⟨p, pull, _, after⟩ := pull_once_inv once
    obtain ⟨reports, pulls, last, _⟩ := ih
    exact ⟨_, .cons pull pulls, after.trans last, fun _ => rest.kept⟩
  | passed once _ _ _ ih =>
    obtain ⟨p, pull, idle, after⟩ := pull_once_inv once
    obtain ⟨reports, pulls, last, told⟩ := ih
    cases p with
    | Nothing => exact ⟨_, .cons pull pulls, after.trans last, told⟩
    | _ => cases idle

#print axioms pull_all_pulled

end StackGlue
