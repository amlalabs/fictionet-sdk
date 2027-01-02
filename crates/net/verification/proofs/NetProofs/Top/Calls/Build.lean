import NetProofs.Lemmas.Calls.OwnedOn
import NetProofs.Top.Calls.SetOf
import NetProofs.Top.Calls.Start

/-! # `Builder::build_on`: the interface and the socket set of a new network

The one place its body, and those of the steps it takes, are opened.

`Builder::build` calls it with the heap of the builder's allocator, and
`Builder::build_in` with the heap on the program's memory and how many
octets that has. The heap here is any that keeps the promise of
`NetProofs/Acceptance/Heap.lean`, and may refuse any request. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (Event Fits Grows HeapIp HeapLink HeapMemory Keeps NetLimits NewIpMemory NewLinkMemory NewMemory OnSettings Owns
  RowsNumbered Taken heapOf sizesOf)
open fictionet_block.region (Borrowed)
open _root_.Link.Calls (LinkMemory)
open StackGlue.Poll
open SameVec (thenOk)
open Library (result_branch_ok result_branch_err result_residual_same)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A B D G : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H B} {log : H → List Event}
  {later : fictionet_net.iface.heap.Heap G B} {g : G × G × G}
  {acquire : Bool} {driver : device.Device D} {dev : D} {caps : device.DeviceCapabilities}
  {b : fictionet_net.net.builder.Builder A acquire} {limits : NetLimits} {now : fictionet_core.Time}

/-- `Builder::layout` refuses the device first, then answers what the limits' layout does. -/
private theorem layout_cases (capable : driver.capabilities dev = ok caps) :
    (¬ DeviceSuits caps (macOf b.hardware) ∧
        fictionet_net.net.builder.Builder.layout driver b limits dev = ok (.Err .Device)) ∨
      (DeviceSuits caps (macOf b.hardware) ∧ ∃ answer, Laid limits answer ∧
        fictionet_net.net.limits.Limits.layout limits = ok answer ∧
        fictionet_net.net.builder.Builder.layout driver b limits dev = ok (match answer with
          | .Ok need => .Ok need
          | .Err why => .Err (.Layout why))) := by
  obtain ⟨takes, run, suits⟩ := takes_device_answers caps (macOf b.hardware)
  have station : fictionet_net.iface.station b.hardware = ok (macOf b.hardware) := by
    unfold fictionet_net.iface.station
    cases b.hardware <;> rfl
  obtain ⟨answer, laidRun, laid⟩ := limits_layout_answers limits
  unfold fictionet_net.net.builder.Builder.layout fictionet_net.iface.check_device
  simp only [capable, station, run, bind_ok]
  cases takes with
  | false => exact .inl ⟨by simpa using suits, by simp⟩
  | true =>
    refine .inr ⟨suits.mp rfl, answer, laid, laidRun, ?_⟩
    cases answer <;> simp [laidRun]

/-- `Builder::on` with new heap memory: a start of the stack's theorem on it, unless the rows cannot be numbered. -/
private theorem on_cases (grows : Grows later) (capable : driver.capabilities dev = ok caps)
    (suits : DeviceSuits caps (macOf b.hardware)) {need : fictionet_net.net.limits.Layout}
    (laid : Laid limits (.Ok need)) {link ip} {memory : HeapMemory B G}
    (newLink : NewLinkMemory limits link) (newIp : NewIpMemory later limits g.1 ip)
    (fresh : NewMemory later limits g.2 memory) :
    let run := fictionet_net.net.builder.Builder.on later driver b (limits, need) (link, ip) memory dev now
    (¬ RowsNumbered limits ∧ run = ok (.Err .ArenasRefused, dev)) ∨
      (RowsNumbered limits ∧ ∃ n : NetOf (heapOf acquire driver grows), run = ok (.Ok n, dev) ∧
        ∃ start : PublicNetStart (heapOf acquire driver grows) (stateOf n dev),
          OnSettings (p := heapOf acquire driver grows) b limits link ip memory dev now start) := by
  obtain ⟨taken, fits, tcp, udp, -⟩ := laid
  obtain ⟨valid, places, packets, messages⟩ := (taken_iff _).mp taken
  have octets : NetAccept.messageBytesFor limits < Usize.max := message_bytes_lt fits
  rcases interface_cases (lm := .owned) (im := (messagesOn grows).owned) (arenas := link) (ipArenas := ip) capable b limits.packet_bytes now with
    ⟨refused, _⟩ | ⟨_, on, interfaced⟩
  · refine absurd ⟨new_link_memory_room newLink places, suits, packets, ?_⟩ refused
    exact newIp.suits grows (by omega) octets (by unfold usedMtu StackDifftest.heldMtu; omega)
      (by unfold usedMtu StackDifftest.heldMtu; omega)
  obtain ⟨made, setRun, some_⟩ := set_of_answers acquire grows fresh valid tcp udp (keysOf b)
  unfold fictionet_net.net.builder.Builder.on
  rw [← LinkMemory.owned_is_translated B, ← heap_ip_is_translated grows]
  simp only [sizes_run, interfaced, result_branch_ok, bind_ok, uncurry_apply_pair]
  cases made with
  | none => exact .inl ⟨fun rows => by simpa using some_.mpr rows, thenOk setRun rfl⟩
  | some set =>
    exact .inr ⟨some_.mp rfl, _, thenOk setRun rfl, made_is_start (p := heapOf acquire driver grows) tcp udp
      interfaced (newIp.waiting grows ▸ Nat.add_le_add_right messages 4) setRun⟩

/-- With a number of octets it leaves when they are fewer than the limits need, and then too asks the heap nothing.
With enough it does as without a number. -/
theorem build_sized {heap : fictionet_net.iface.heap.Heap H Borrowed} {later : fictionet_net.iface.heap.Heap G Borrowed}
    (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire) (limits : NetLimits) (now : fictionet_core.Time) (h : H) (has : Usize) {sized}
    (size : fictionet_net.net.limits.Limits.try_memory_bytes limits = ok sized) :
    let run := fictionet_net.net.builder.Builder.build_on driver heap later b limits (some has) h g dev now
    (¬ DeviceSuits caps (macOf b.hardware) → run = ok (.Err .Device, h, dev)) ∧
      (DeviceSuits caps (macOf b.hardware) → run = match sized with
        | .Err why => ok (.Err (.Layout why), h, dev)
        | .Ok needed => if has < needed then ok (.Err (.TooSmall needed), h, dev)
          else fictionet_net.net.builder.Builder.build_on driver heap later b limits none h g dev now) := by
  unfold fictionet_net.net.builder.Builder.build_on
  rcases layout_cases (b := b) (limits := limits) capable with ⟨refused, run⟩ | ⟨suits, answer, _, laidRun, run⟩ <;> rw [run]
  · exact ⟨fun _ => by simp [result_branch_err, result_residual_same], fun suits => absurd suits refused⟩
  refine ⟨fun refused => absurd suits refused, fun _ => ?_⟩
  unfold fictionet_net.net.limits.Limits.try_memory_bytes at size
  rw [laidRun, bind_ok] at size
  cases answer with
  | Err why =>
    cases Library.ok_inj size
    simp [result_branch_err, result_residual_same]
  | Ok need =>
    simp only [sizes_run, bind_ok, result_branch_ok] at size ⊢
    rw [size, bind_ok]
    cases sized with
    | Ok needed => simp only [result_branch_ok, bind_ok]
    | Err why =>
      rw [result_branch_err, bind_ok]
      exact thenOk (a := core.result.Result.Err (.Layout why)) (thenOk (a := .Layout why) rfl rfl) rfl

/-- **`Builder::build_on` always answers** when it is given no number of octets, and leaves the device as it was. It
checks the device, the limits and their layout in this order, and then asks the heap. When the heap refuses, it had less
than the memory takes, and all it gave goes back. The network stands on new memory, its link's, its IP's and its sockets', which
owns every block the heap gave, and is a start of the stack's theorem on the user's settings, at the user's time. -/
theorem build_cases (keeps : Keeps heap log) (grows : Grows later) (g : G × G × G) (capable : driver.capabilities dev = ok caps)
    (b : fictionet_net.net.builder.Builder A acquire) (limits : NetLimits) (now : fictionet_core.Time) (h : H) :
    let run := fictionet_net.net.builder.Builder.build_on driver heap later b limits none h g dev now
    (¬ DeviceSuits caps (macOf b.hardware) ∧ run = ok (.Err .Device, h, dev)) ∨
      (DeviceSuits caps (macOf b.hardware) ∧
        ((¬ Taken limits ∧ run = ok (.Err (.Layout .InvalidConfig), h, dev)) ∨
          (¬ Fits limits ∧ run = ok (.Err (.Layout .Overflow), h, dev)) ∨
          (Taken limits ∧ Fits limits ∧ ∃ cost, NetworkCost later limits cost ∧ ∃ h',
            (GaveUp heap log h h' cost ∧ run = ok (.Err .Allocation, h', dev)) ∨
            ∃ (link : HeapLink) (ip : HeapIp B G) (memory : HeapMemory B G), NewLinkMemory limits link ∧
              NewIpMemory later limits g.1 ip ∧ NewMemory later limits g.2 memory ∧
              Holding heap log h h' cost ((link, ip), memory) (Owns ((link, ip), memory)) ∧
              ((¬ RowsNumbered limits ∧ run = ok (.Err .ArenasRefused, h', dev)) ∨
                (RowsNumbered limits ∧ ∃ n : NetOf (heapOf acquire driver grows), run = ok (.Ok n, h', dev) ∧
                  ∃ start : PublicNetStart (heapOf acquire driver grows) (stateOf n dev),
                    OnSettings (p := heapOf acquire driver grows) b limits link ip memory dev now start))))) := by
  intro run
  unfold run fictionet_net.net.builder.Builder.build_on
  rcases layout_cases (b := b) (limits := limits) capable with ⟨refused, laidRun⟩ | ⟨suits, answer, laid, -, laidRun⟩ <;> rw [laidRun, bind_ok]
  · exact .inl ⟨refused, by simp [result_branch_err, result_residual_same]⟩
  refine .inr ⟨suits, ?_⟩
  rcases answer with need | why
  swap
  · simp only [result_branch_err, result_residual_same, bind_ok]
    cases why with
    | InvalidConfig => exact .inl ⟨laid, rfl⟩
    | Overflow => exact .inr (.inl ⟨laid, rfl⟩)
  have ⟨taken, fits, _⟩ := laid
  obtain ⟨cost, is, gives⟩ := owned_on_gives keeps grows g acquire laid h
  refine .inr (.inr ⟨taken, fits, cost, is, ?_⟩)
  rcases gives with ⟨⟨⟨link, ip⟩, memory⟩, h', owned, ⟨⟨newLink, newIp⟩, fresh⟩, held⟩ | ⟨h', owned, gaveUp⟩ <;>
    simp only [sizes_run, result_branch_ok, bind_ok, owned]
  swap
  · exact ⟨h', .inl ⟨gaveUp, rfl⟩⟩
  refine ⟨h', .inr ⟨link, ip, memory, newLink, newIp, fresh, held, ?_⟩⟩
  rcases on_cases (now := now) grows capable suits laid newLink newIp fresh with ⟨many, ran⟩ | ⟨rows, n, ran, start⟩
  · exact .inl ⟨many, thenOk ran rfl⟩
  · exact .inr ⟨rows, n, thenOk ran rfl, start⟩

end NetCalls
