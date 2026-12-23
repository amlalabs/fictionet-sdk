import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollPublicWakeReads
import StackProofs.Top.Glue.PollReturnsContextFrame
import StackProofs.Top.Glue.PollReturnsDrawPort
import StackProofs.Top.Glue.PollTcpTableRanConnect

/-! # A network can choose 2^68 ports

The stream of port numbers starts at its first octet. Only `connect` and `draw_port` read it, four octets a call and
once at most, and it has 2^70. So the next port can be drawn after any calls with fewer than 2^68 of those two
among them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open EntropyProofs

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State}

/-- One for a call that may draw a port: a connect, or the draw itself. -/
def PublicCall.portDraws (call : PublicCall p before after) : Nat :=
  match call with
  | .connect .. | .drawPort .. => 1
  | _ => 0

/-- How many calls of a trace may draw a port. -/
def PublicTrace.portDraws : {before after : p.State} → PublicTrace p before after → Nat
  | _, _, .nil _ => 0
  | _, _, .cons call rest => call.portDraws + rest.portDraws

/-- The stream is a true one, and at most `draws` ports were drawn from it. -/
private def Drawn (ports : entropy.Stream entropy.ChaCha20) (draws : Nat) : Prop :=
  Inv EntropySpec.Generator.chacha20 () ports ∧ (view ports).pos ≤ 4 * draws

private theorem Drawn.more {ports : entropy.Stream entropy.ChaCha20} {draws : Nat} (drawn : Drawn ports draws) :
    Drawn ports (draws + 1) := ⟨drawn.1, by have := drawn.2; omega⟩

private theorem Drawn.draw {cx cx' : iface.context.Context} {draws : Nat} {port : U16} (drawn : Drawn cx.ports draws)
    (run : iface.context.Context.draw_port cx = ok (port, cx')) : Drawn cx'.ports (draws + 1) := by
  unfold iface.context.Context.draw_port ephemeral_port at run
  obtain ⟨⟨_, _⟩, picked, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, word, picked⟩ := Library.bind_ok_inv picked
  obtain ⟨_, _, picked⟩ := Library.bind_ok_inv picked
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj picked
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  have moves := random_u32_spec _ _ () chacha20_computes cx.ports drawn.1
  unfold Advances at moves
  split at moves
  · obtain ⟨_, _, ran, _, good, moved⟩ := moves
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (word.symm.trans ran)
    refine ⟨good, ?_⟩
    have := drawn.2
    rw [moved]
    simp only [EntropySpec.Stream.skip]
    omega
  · exact absurd word (moves _)

private theorem configure_ports {R MB : Usize} {before after : iface.InterfaceOf R MB} {addressing answer}
    (run : iface.InterfaceOf.configure before addressing = ok (answer, after)) : after.cx.ports = before.cx.ports := by
  unfold iface.InterfaceOf.configure at run
  obtain ⟨⟨done, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases done <;> (cases (Library.ok_pair_inj run).2; rfl)

/-- A call that is counted draws one port at most, and any other leaves the stream. -/
private theorem PublicCall.drawn (call : PublicCall p before after) {draws : Nat}
    (drawn : Drawn before.ifaceState.cx.ports draws) :
    Drawn after.ifaceState.cx.ports (draws + call.portDraws) := by
  have left (same : after.ifaceState.cx.ports = before.ifaceState.cx.ports) :
      Drawn after.ifaceState.cx.ports (draws + 0) := by rw [same]; exact drawn
  cases call with
  | connect _ _ _ _ _ _ _ ran =>
    rcases tcp_connect_context ran with rfl | ⟨_, drew⟩
    · exact drawn.more
    · exact drawn.draw drew
  | drawPort _ _ ran => exact drawn.draw ran
  | pollAt _ _ _ ran => obtain ⟨_, rfl⟩ := PollAtRead.of_run ran; exact left rfl
  | pollDelay _ _ _ ran => obtain ⟨_, rfl⟩ := PollDelayRead.of_run ran; exact left rfl
  | poll _ _ _ ran => exact left (congrArg (·.ports) (public_poll_keeps_context ran))
  | pollIngressSingle _ _ _ ran => exact left (congrArg (·.ports) (poll_ingress_single_keeps_context ran))
  | pollEgress _ _ _ ran => exact left (congrArg (·.ports) (poll_egress_keeps_context ran))
  | pollMaintenance _ _ _ ran => exact left (congrArg (·.ports) (poll_maintenance_keeps_context ran))
  | setRoutes _ _ _ ran => exact left (set_routes_frame ran).2.2.2
  | setIpAddrs _ answer _ ran =>
    refine left ?_
    rcases set_ip_addrs_made ran with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, mid, _, _, _, _, configured, rfl⟩
    · rfl
    · exact Eq.trans (by cases answer <;> rfl) (configure_ports configured)
  | _ => exact left rfl

private theorem PublicTrace.drawn (calls : PublicTrace p before after) :
    ∀ {draws : Nat}, Drawn before.ifaceState.cx.ports draws →
      Drawn after.ifaceState.cx.ports (draws + calls.portDraws) := by
  induction calls with
  | nil _ => exact fun drawn => drawn
  | cons call rest ih =>
    intro draws drawn
    unfold PublicTrace.portDraws
    rw [← Nat.add_assoc]
    exact ih (call.drawn drawn)

/-- A new network has drawn no port. -/
private theorem PublicNetStart.drawn {state : p.State} (start : PublicNetStart p state) :
    Drawn state.ifaceState.cx.ports 0 := by
  have made := start.ifaceNew
  unfold iface.InterfaceOf.new at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨stack, _, made⟩ := Library.bind_ok_inv made
  cases stack with
  | none => cases (Library.ok_pair_inj made).1
  | some _ =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨ports, streams, made⟩ := Library.bind_ok_inv made
    have fresh := Option.some.inj (Library.ok_pair_inj made).1
    obtain ⟨first, news, good, zero⟩ := with_generator_spec _ _ () chacha20_computes start.ports.seed
    have same : first = ports := Library.ok_inj (news.symm.trans streams)
    rw [start.iface, ← fresh]
    change Drawn ports 0
    rw [← same]
    exact ⟨good, by rw [zero]; exact Nat.le_refl _⟩

/-- The next port can be drawn. -/
theorem public_net_ports_left {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) (few : calls.portDraws < 2 ^ 68) : PortsLeft final.ifaceState.cx := by
  have drawn := (calls.drawn start.drawn).2
  unfold PortsLeft
  rw [can_draw_spec]
  refine congrArg ok (decide_eq_true ?_)
  have four : (4#u64 : U64).val = 4 := rfl
  rw [four]
  unfold EntropySpec.keystreamLength
  omega

#print axioms public_net_ports_left

end StackGlue.Poll
