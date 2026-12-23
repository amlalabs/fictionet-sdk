import NetProofs.Lemmas.Calls.OwnedOn
import NetProofs.Top.Calls.Start

/-! # `Builder::build`: the interface and the socket set of a new network

The one place its body is opened.

What the allocator answers is the model in `NetModels/TryReserveExact.lean`,
which may refuse. It answers equal requests equally: a run in which the
allocator grants a request and refuses a later one for as many values of the
same type is under no theorem here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open StackTop.SocketLayout (Valid Fits)
open SameVec (thenOk)

set_option autoImplicit false

namespace NetCalls

/-- The sizes a builder's limits ask for. -/
def sizesOf (limits : fictionet_net.net.limits.Limits) : sockets.layout.SocketConfig :=
  { id := 0#u32, tcp := limits.tcp, udp := limits.udp }

variable {D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D} {dev : D}
  {b : fictionet_net.net.builder.Builder acquire R MB} {now : time.Instant}

/-- The layout's refusal is the user's `Layout`. -/
private theorem from_layout (why : sockets.layout.LayoutError) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromInitError.from (.Layout why) = ok (.Layout why) := by
  unfold fictionet_net.net.error.Error.Insts.CoreConvertFromInitError.from
  rfl

/-- No memory, or rows that cannot be numbered, is the user's `ArenasRefused`. -/
private theorem from_refused :
    fictionet_net.net.error.Error.Insts.CoreConvertFromInitError.from .Refused = ok .ArenasRefused := by
  unfold fictionet_net.net.error.Error.Insts.CoreConvertFromInitError.from
  rfl

/-- `build` leaves with the interface's refusal. -/
private theorem build_interface_refused {e : fictionet_net.net.error.Error}
    (refused : fictionet_net.net.interface R MB driver b.config b.limits dev now = ok (.Err e, dev)) :
    fictionet_net.net.builder.Builder.build driver b dev now = ok (.Err e, dev) := by
  unfold fictionet_net.net.builder.Builder.build
  refine thenOk refused ?_
  refine thenOk (a := .Break (core.result.Result.Err e)) rfl ?_
  exact thenOk (a := core.result.Result.Err e) (thenOk (a := e) rfl rfl) rfl

/-- Past the interface, `build` answers what `owned_on` does. -/
private theorem build_interface_made {on keys answer}
    (made : fictionet_net.net.interface R MB driver b.config b.limits dev now = ok (.Ok (on, keys), dev))
    (sockets : fictionet_net.iface.owned.owned_on acquire (sizesOf b.limits) keys = ok answer) {out}
    (rest : (match (generalizing := false) answer with
      | core.result.Result.Ok set =>
        ok (core.result.Result.Ok ({ iface := on, sockets := set } : NetOf (heap acquire R MB driver)), dev)
      | core.result.Result.Err e => do
        let e ← fictionet_net.net.error.Error.Insts.CoreConvertFromInitError.from e
        ok (core.result.Result.Err e, dev)) = ok out) :
    fictionet_net.net.builder.Builder.build driver b dev now = ok out := by
  unfold fictionet_net.net.builder.Builder.build
  refine thenOk made ?_
  refine thenOk (a := .Continue (on, keys)) rfl ?_
  refine thenOk (a := sizesOf b.limits) ?_ (thenOk sockets ?_)
  · unfold fictionet_net.net.limits.Limits.config
    rfl
  cases answer with
  | Ok set =>
    refine thenOk (a := .Continue set) rfl ?_
    exact rest
  | Err e =>
    obtain ⟨named, from_, rest⟩ := Counted.bind_ok_inv rest
    refine thenOk (a := .Break (core.result.Result.Err e)) rfl ?_
    exact thenOk (a := core.result.Result.Err named) (thenOk from_ rfl) rest

/-- **`Builder::build` always answers**, and leaves the device as it was. It checks the UDP ports, the device, the
limits and their layout in this order, then asks the allocator. The network it gives stands on new memory, and is a
start of the stack's theorem on the user's settings, at the user's time. -/
theorem build_cases {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder acquire R MB) (now : time.Instant) :
    (¬ HasPorts b.config b.limits ∧
        fictionet_net.net.builder.Builder.build driver b dev now = ok (.Err .NoUdpPorts, dev)) ∨
      (HasPorts b.config b.limits ∧ ¬ DeviceSuits R MB caps (macOf b.config.hardware) ∧
        fictionet_net.net.builder.Builder.build driver b dev now = ok (.Err .Device, dev)) ∨
      (HasPorts b.config b.limits ∧ DeviceSuits R MB caps (macOf b.config.hardware) ∧
        ((¬ Valid (sizesOf b.limits) ∧
            fictionet_net.net.builder.Builder.build driver b dev now = ok (.Err (.Layout .InvalidConfig), dev)) ∨
          (Valid (sizesOf b.limits) ∧ ¬ Fits (sizesOf b.limits) ∧
            fictionet_net.net.builder.Builder.build driver b dev now = ok (.Err (.Layout .Overflow), dev)) ∨
          (Valid (sizesOf b.limits) ∧ Fits (sizesOf b.limits) ∧
            ¬ (MemoryGiven (sizesOf b.limits) ∧ Numbered (sizesOf b.limits)) ∧
            fictionet_net.net.builder.Builder.build driver b dev now = ok (.Err .ArenasRefused, dev)) ∨
          (Valid (sizesOf b.limits) ∧ Fits (sizesOf b.limits) ∧ MemoryGiven (sizesOf b.limits) ∧
            Numbered (sizesOf b.limits) ∧ ∃ n : NetOf (heap acquire R MB driver),
              fictionet_net.net.builder.Builder.build driver b dev now = ok (.Ok n, dev) ∧
              ∃ memory, FreshMemory (sizesOf b.limits) memory ∧
                ∃ start : PublicNetStart (heap acquire R MB driver) (stateOf n dev),
                  Asked (p := heap acquire R MB driver) b.config (sizesOf b.limits) memory dev now start))) := by
  rcases interface_cases (R := R) (MB := MB) capable b.config b.limits now with
    ⟨no, run⟩ | ⟨has, refused, run⟩ | ⟨has, suits, on, keys, run⟩
  · exact .inl ⟨no, build_interface_refused run⟩
  · exact .inr (.inl ⟨has, refused, build_interface_refused run⟩)
  refine .inr (.inr ⟨has, suits, ?_⟩)
  rcases owned_on_cases acquire (sizesOf b.limits) keys with ⟨no, sockets⟩ | ⟨valid, no, sockets⟩ |
    ⟨valid, fits, no, sockets⟩ | ⟨valid, fits, given, numbered, memory, set, fresh, made, sockets⟩
  · exact .inl ⟨no, build_interface_made run sockets (thenOk (from_layout _) rfl)⟩
  · exact .inr (.inl ⟨valid, no, build_interface_made run sockets (thenOk (from_layout _) rfl)⟩)
  · exact .inr (.inr (.inl ⟨valid, fits, no, build_interface_made run sockets (thenOk from_refused rfl)⟩))
  · rw [← heap_tcp acquire R MB driver, ← heap_udp acquire R MB driver] at made
    obtain ⟨start, asked⟩ := made_is_start (p := heap acquire R MB driver) run made
    exact .inr (.inr (.inr ⟨valid, fits, given, numbered, _, build_interface_made run sockets rfl, memory, fresh,
      start, asked⟩))

end NetCalls
