import NetProofs.Lemmas.Calls.OwnedOn
import NetProofs.Top.Calls.Start

/-! # `Builder::build_on`: the interface and the socket set of a new network

The one place its body is opened.

`Builder::build` calls it with the heap of the builder's allocator, and
`Builder::build_in` with the heap on the program's memory and how many
octets that has. The heap here is any that keeps the promise of
`NetProofs/Acceptance/Heap.lean`, and may refuse any request. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (Event Keeps Owns)
open StackGlue.Poll
open StackTop.SocketLayout (Valid Fits)
open SameVec (thenOk)

set_option autoImplicit false

namespace NetCalls

universe u

/-- The sizes a builder's limits ask for. -/
def sizesOf (limits : fictionet_net.net.limits.Limits) : sockets.layout.SocketConfig :=
  { id := 0#u32, tcp := limits.tcp, udp := limits.udp }

variable {A B D : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H B} {log : H → List Event} {h : H}
  {acquire : Bool} {R MB : Usize} {driver : device.Device D} {dev : D}
  {b : fictionet_net.net.builder.Builder A acquire R MB} {now : time.Instant} {octets : Option Usize}

/-- The user's name for each refusal `owned_on` makes. -/
private theorem named (refused : fictionet_net.iface.arenas.InitError) :
    fictionet_net.error.BuildError.Insts.CoreConvertFromInitError.from refused = ok (match refused with
      | .Layout why => .Layout why
      | .Allocation => .Allocation
      | .Refused => .ArenasRefused) := by
  unfold fictionet_net.error.BuildError.Insts.CoreConvertFromInitError.from
  cases refused <;> rfl

/-- The sizes are the ones `build_on` hands on. -/
private theorem sizes_run (limits : fictionet_net.net.limits.Limits) :
    fictionet_net.net.limits.Limits.config limits = ok (sizesOf limits) := by
  unfold fictionet_net.net.limits.Limits.config
  rfl

/-- `build_on` leaves with the interface's refusal, and asks the heap nothing. -/
private theorem interface_refused {e : fictionet_net.error.BuildError}
    (refused : fictionet_net.net.builder.Builder.interface driver b dev now = ok (.Err e, dev)) :
    fictionet_net.net.builder.Builder.build_on driver heap b octets h dev now = ok (.Err e, h, dev) := by
  unfold fictionet_net.net.builder.Builder.build_on
  refine thenOk (sizes_run b.limits) (thenOk refused ?_)
  refine thenOk (a := .Break (core.result.Result.Err e)) rfl ?_
  exact thenOk (a := core.result.Result.Err e) (thenOk (a := e) rfl rfl) rfl

section
variable {on keys} {h' : H} (made : fictionet_net.net.builder.Builder.interface driver b dev now = ok (.Ok (on, keys), dev))
include made

/-- It leaves with what `owned_on` refused. -/
private theorem sockets_refused {refused}
    (sockets : fictionet_net.iface.owned.owned_on acquire heap h (sizesOf b.limits) keys = ok (.Err refused, h')) {e}
    (is : fictionet_net.error.BuildError.Insts.CoreConvertFromInitError.from refused = ok e) :
    fictionet_net.net.builder.Builder.build_on driver heap b none h dev now = ok (.Err e, h', dev) := by
  unfold fictionet_net.net.builder.Builder.build_on
  refine thenOk (sizes_run b.limits) (thenOk made ?_)
  refine thenOk (a := .Continue (on, keys)) rfl ?_
  refine thenOk sockets ?_
  refine thenOk (a := .Break (core.result.Result.Err refused)) rfl ?_
  exact thenOk (a := core.result.Result.Err e) (thenOk is rfl) rfl

/-- And joins the set `owned_on` made to the interface. -/
private theorem sockets_made {set}
    (sockets : fictionet_net.iface.owned.owned_on acquire heap h (sizesOf b.limits) keys = ok (.Ok set, h')) :
    fictionet_net.net.builder.Builder.build_on driver heap b none h dev now =
      ok (.Ok ({ iface := on, sockets := set } : NetOf (NetCalls.heap acquire R MB driver)), h', dev) := by
  unfold fictionet_net.net.builder.Builder.build_on
  refine thenOk (sizes_run b.limits) (thenOk made ?_)
  refine thenOk (a := .Continue (on, keys)) rfl ?_
  refine thenOk sockets ?_
  exact thenOk (a := .Continue set) rfl rfl
end

/-- With a number of octets it leaves when they are fewer than the limits need, and then too asks the heap nothing.
With enough it does as without a number. -/
theorem build_sized {caps : device.DeviceCapabilities} (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire R MB) (now : time.Instant) (h : H) (has : Usize) {sized}
    (size : fictionet_net.iface.borrowed.octets B (sizesOf b.limits) = ok sized) :
    let run := fictionet_net.net.builder.Builder.build_on driver heap b (some has) h dev now
    (¬ DeviceSuits R MB caps (macOf b.hardware) → run = ok (.Err .Device, h, dev)) ∧
      (DeviceSuits R MB caps (macOf b.hardware) → run = match sized with
        | .Err why => ok (.Err (.Layout why), h, dev)
        | .Ok needed => if has < needed then ok (.Err (.TooSmall needed), h, dev)
          else fictionet_net.net.builder.Builder.build_on driver heap b none h dev now) := by
  rcases interface_cases capable b now with ⟨refused, made⟩ | ⟨suits, on, made⟩
  · exact ⟨fun _ => interface_refused made, fun suits => absurd suits refused⟩
  refine ⟨fun refused => absurd suits refused, fun _ => ?_⟩
  unfold fictionet_net.net.builder.Builder.build_on
  refine thenOk (sizes_run b.limits) (thenOk made ?_)
  refine thenOk (a := .Continue (on, keysOf b)) rfl ?_
  refine thenOk size ?_
  cases sized with
  | Err why =>
    refine thenOk (a := .Break (core.result.Result.Err why)) rfl ?_
    exact thenOk (a := core.result.Result.Err (.Layout why)) (thenOk (a := .Layout why) rfl rfl) rfl
  | Ok needed =>
    refine thenOk (a := .Continue needed) rfl ?_
    by_cases few : has < needed
    · exact (ite_eq_left few).trans (ite_eq_left few).symm
    refine (ite_eq_right few).trans ((ite_eq_right few).trans ?_).symm
    refine thenOk (sizes_run b.limits) (thenOk made ?_)
    exact thenOk (a := .Continue (on, keysOf b)) rfl rfl

/-- **`Builder::build_on` always answers** when it is given no number of octets, and leaves the device as it was. It checks the device, the limits and
their layout in this order, and then asks the heap. When the heap refuses, it had less than the memory takes, and
all it gave goes back. The network stands
on new memory, which owns every block the heap gave, and is a start of the stack's theorem on the user's settings, at
the user's time. -/
theorem build_cases (keeps : Keeps heap log) {caps : device.DeviceCapabilities}
    (capable : driver.capabilities dev = ok caps) (b : fictionet_net.net.builder.Builder A acquire R MB)
    (now : time.Instant) (h : H) :
    let run := fictionet_net.net.builder.Builder.build_on driver heap b none h dev now
    let cfg := sizesOf b.limits
    (¬ DeviceSuits R MB caps (macOf b.hardware) ∧ run = ok (.Err .Device, h, dev)) ∨
      (DeviceSuits R MB caps (macOf b.hardware) ∧
        ((¬ Valid cfg ∧ run = ok (.Err (.Layout .InvalidConfig), h, dev)) ∨
          (Valid cfg ∧ ¬ Fits cfg ∧ run = ok (.Err (.Layout .Overflow), h, dev)) ∨
          (Valid cfg ∧ Fits cfg ∧ ∃ flights : Usize, flights.val = 2 * (cfg.tcp.send_bytes.val / 17 + 2) ∧ ∃ h',
            (GaveUp heap log h h' (memoryCost B cfg flights) ∧ run = ok (.Err .Allocation, h', dev)) ∨
            ∃ memory, FreshMemory cfg memory ∧ Holding heap log h h' (memoryCost B cfg flights) memory (Owns memory) ∧
              ((¬ Numbered cfg ∧ run = ok (.Err .ArenasRefused, h', dev)) ∨
                (Numbered cfg ∧ ∃ n : NetOf (NetCalls.heap acquire R MB driver), run = ok (.Ok n, h', dev) ∧
                  ∃ start : PublicNetStart (NetCalls.heap acquire R MB driver) (stateOf n dev),
                    Asked (p := NetCalls.heap acquire R MB driver) b cfg memory dev now start))))) := by
  intro run cfg
  rcases interface_cases capable b now with ⟨refused, made⟩ | ⟨suits, on, made⟩
  · exact .inl ⟨refused, interface_refused made⟩
  refine .inr ⟨suits, ?_⟩
  rcases owned_on_cases keeps acquire cfg (keysOf b) h with ⟨no, sockets⟩ | ⟨valid, no, sockets⟩ |
    ⟨valid, fits, flights, count, h', ⟨gaveUp, sockets⟩ | ⟨memory, fresh, held, rest⟩⟩
  · exact .inl ⟨no, sockets_refused made sockets (named _)⟩
  · exact .inr (.inl ⟨valid, no, sockets_refused made sockets (named _)⟩)
  · exact .inr (.inr ⟨valid, fits, flights, count, h', .inl ⟨gaveUp, sockets_refused made sockets (named _)⟩⟩)
  refine .inr (.inr ⟨valid, fits, flights, count, h', .inr ⟨memory, fresh, held, ?_⟩⟩)
  rcases rest with ⟨no, sockets⟩ | ⟨numbered, set, setMade, sockets⟩
  · exact .inl ⟨no, sockets_refused made sockets (named _)⟩
  rw [← heap_tcp B acquire R MB driver, ← heap_udp B acquire R MB driver] at setMade
  obtain ⟨start, asked⟩ := made_is_start (p := NetCalls.heap acquire R MB driver) made setMade
  exact .inr ⟨numbered, _, sockets_made made sockets, start, asked⟩

end NetCalls
