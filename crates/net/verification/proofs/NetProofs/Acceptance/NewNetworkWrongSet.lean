import NetProofs.Acceptance.NewNetworkWrong
import StackProofs.Top.SocketLayout

/-! # Wrong networks, answers and settings do not meet the statement

The builders here are `native` whose `build` changes what `Builder::build` answered, or looks at
the limits first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-! ## The network -/

/-- `native`, whose `build` changes the answer of `Builder::build`; `change` is told whether the
sockets may acquire an address. -/
def changed (change : ∀ {A G : Type}, Bool → Answer A G → Answer A G) : Makers.{1} :=
  { calls with build := fun {_ _ _ _ acquire} driver heap later b h g device now => do
      let (answer, h, dev) ← native.build driver heap later b h g device now
      ok (change acquire answer, h, dev) }

/-- A network is `ArenasRefused`. -/
def refused {A G : Type} : Answer A G → Answer A G
  | .Ok _ => .Err .ArenasRefused
  | .Err e => .Err e

/-- No network is ever made. -/
def refusesAll := changed fun _ => refused
/-- None whose UDP sockets may acquire an address. -/
def refusesAcquiring := changed fun acquire answer => if acquire then refused answer else answer
/-- Every socket set has the number 7. -/
def oneNumber := changed fun _ answer =>
  match answer with
  | .Ok net => .Ok { net with sockets := { net.sockets with tcp := { net.sockets.tcp with set := 7#u32 } } }
  | .Err e => .Err e
/-- Too many rows are told as a layout too large. -/
def blamesLayout := changed fun _ answer =>
  match answer with
  | .Err .ArenasRefused => .Err (.Layout .Overflow)
  | other => other

/-- Such a builder's answer is the change of one. -/
private theorem changed_ran {change : ∀ {A G : Type}, Bool → Answer A G → Answer A G} {acquire : Bool}
    {caps : device.DeviceCapabilities} {b : Builder (NetCapacity Unit) acquire} {now : fictionet_core.Time} {h dev}
    {answer : Answer Unit _}
    (ran : (changed change).build (quiet caps) generous (noHeap Unit) b nothing ((), (), ()) false now = ok (answer, h, dev)) :
    ∃ was, answer = change acquire was := by
  obtain ⟨⟨was, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  exact ⟨was, (Prod.mk.inj (Library.ok_inj ran)).1.symm⟩

/-- With nothing wrong, the builder gave a network, which is a start. -/
private theorem made {make : Makers.{1}} (meets : NewNetworkMeets make) (acquire : Bool) :
    ∃ (net : Network (sample acquire (bareCaps 1500#usize))) (h : Grants),
      make.build (quiet (bareCaps 1500#usize)) generous (noHeap Unit) (plain acquire) nothing ((), (), ()) false ⟨0#u64⟩ = ok (.Ok net, h, false) ∧
      ∃ (link : HeapLink) (ip : HeapIp Unit fictionet_net.iface.heap.NoHeap) (memory : MemoryOf (sample acquire (bareCaps 1500#usize)))
        (start : PublicNetStart (sample acquire (bareCaps 1500#usize)) (stateOf (p := sample acquire (bareCaps 1500#usize)) net false)),
        OnSettings (plain acquire) few link ip memory false ⟨0#u64⟩ start := by
  obtain ⟨net, h, run⟩ := network meets (caps := bareCaps 1500#usize) (b := plain acquire) serves_bare few_good ⟨0#u64⟩
  obtain ⟨link, ip, memory, -, -, -, start, on⟩ := started meets run
  exact ⟨net, h, run, link, ip, memory, start, on⟩

theorem refusesAll_refuted : ¬ NewNetworkMeets refusesAll := by
  intro meets
  obtain ⟨_, _, run, _⟩ := made meets false
  obtain ⟨was, is⟩ := changed_ran run
  cases was <;> cases is

theorem refusesAcquiring_refuted : ¬ NewNetworkMeets refusesAcquiring := by
  intro meets
  obtain ⟨_, _, run, _⟩ := made meets true
  obtain ⟨was, is⟩ := changed_ran run
  cases was <;> cases is

theorem oneNumber_refuted : ¬ NewNetworkMeets oneNumber := by
  intro meets
  obtain ⟨net, _, run, _, _, _, start, on⟩ := made meets false
  have told := (set_shown start).trans on.id
  obtain ⟨was, is⟩ := changed_ran run
  cases was with
  | Err _ => cases is
  | Ok was =>
    obtain rfl := core.result.Result.Ok.inj is
    have seven : (7#u32 : U32) = 0#u32 := told
    exact absurd (congrArg (·.val) seven) (by decide)

/-- `fewPlaces` with more resets owed than can be counted. -/
def owing : NetCapacity Unit := { fewPlaces with resets := core.num.Usize.MAX }

theorem blamesLayout_refuted : ¬ NewNetworkMeets blamesLayout := by
  intro meets
  have most : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  have taken : Taken (limitsOf owing) := ⟨by simp only [limitsOf, owing, most]; scalar_tac, few_good.taken.2⟩
  -- Only the resets are others, and no length counts them.
  have fits : Fits (limitsOf owing) := few_good.fits
  have many : ¬ RowsNumbered (limitsOf owing) := by
    intro numbered
    have half := numbered.2.2
    simp only [limitsOf, owing, most] at half
    scalar_tac
  obtain ⟨answer, _, _, run, logged, right, -⟩ := on_generous meets (bareCaps 1500#usize) (limited owing) ⟨0#u64⟩
  obtain ⟨was, told⟩ := changed_ran run
  match answer, right with
  | .Ok _, no => exact many no.2.2.2.1
  | .Err .Device, no => exact no.1 serves_bare
  | .Err (.Layout .InvalidConfig), no => exact no.2.1 taken
  | .Err (.Layout .Overflow), no => exact no.2.1 fits
  | .Err .Allocation, no => exact none_refused logged no.2.2.2.1
  | .Err .ArenasRefused, _ => split at told <;> simp_all

/-! ## The order -/

/-- The limits are looked at before the device. -/
def limitsFirst : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let cfg ← fictionet_net.net.limits.Limits.config (limitsOf b.memory)
      let laid ← sockets.layout.socket_layout cfg
      match laid with
      | .Err e => ok (.Err (.Layout e), h, device)
      | .Ok _ => native.build driver heap later b h g device now }

theorem limitsFirst_refuted : ¬ NewNetworkMeets limitsFirst := by
  intro meets
  let bad : NetCapacity Unit := { fewPlaces with resets := 0#usize }
  obtain ⟨answer, _, _, run, -, right, -⟩ := on_generous meets (bareCaps 60#usize) (limited bad) ⟨0#u64⟩
  obtain ⟨laid, layout, meaning⟩ := StackTop.SocketLayout.socket_layout_spec (sizesOf (limitsOf bad))
  obtain ⟨cfg, is, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj is
  obtain ⟨laid', layout', run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (layout'.symm.trans layout)
  cases laid with
  | Ok _ => exact absurd meaning.1.1 (by simp [bad, limitsOf])
  | Err e =>
    cases Library.ok_inj run
    cases e with
    | InvalidConfig => exact serves_no_short right.1
    | Overflow => exact serves_no_short right.1

/-! ## The settings -/

/-- The size of the receive buffer is taken for the send buffer's. -/
def swapsBuffers : Makers.{1} := { calls with tcpReceiveBytes := native.{1}.tcpSendBytes }
/-- `acquiring` starts again with no limit on a frame. -/
def acquiringForgets : Makers.{1} :=
  { calls with acquiring := fun b => ok ⟨b.hardware, b.secrets, b.cookie_key, core.num.Usize.MAX, b.memory⟩ }
/-- The places for UDP sockets are taken for those of TCP. -/
def swapsPlaces : Makers.{1} := { calls with udpCapacity := native.{1}.tcpCapacity }
/-- `build` makes room for others than it was asked for. -/
def relimited (places : ∀ {A}, NetCapacity A → NetCapacity A) : Makers.{1} :=
  { calls with build := fun {_ _ _ _ acquire} driver heap later b h g device now =>
      native.build (acquire := acquire) driver heap later { b with memory := places b.memory } h g device now }
/-- The places for neighbours always follow the sockets, whatever number was set. -/
def forgetsNeighbours := relimited fun places => { places with neighbors := .ForSockets }
/-- There are always 16 places for ICMP messages. -/
def forgetsMessages := relimited fun places => { places with icmp_messages := 16#usize }
/-- Packets always have up to 1500 octets. -/
def forgetsPackets := relimited fun places => { places with packet_bytes := 1500#usize }
/-- The key for cookies takes the place of the key of the sequence numbers. -/
def cookieForIsn : Makers.{1} :=
  { calls with synCookies := fun b key => ok { b with secrets := { b.secrets with tcp_sequence_numbers := key } } }

theorem swapsBuffers_refuted : ¬ NewNetworkMeets swapsBuffers := by
  intro meets
  have right := meets.settings.tcpReceiveBytes defaultTcp 2048#usize
  exact absurd (congrArg (·.receive_bytes.val) (Library.ok_inj right)) (by simp [defaultTcp])

theorem acquiringForgets_refuted : ¬ NewNetworkMeets acquiringForgets := by
  intro meets
  have most : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  have := congrArg (·.receive_limit.val) (Library.ok_inj (meets.settings.acquiring (plain false)))
  simp only [plain, most] at this
  scalar_tac

theorem swapsPlaces_refuted : ¬ NewNetworkMeets swapsPlaces := by
  intro meets
  have := congrArg (·.memory.tcp.val) (Library.ok_inj (meets.settings.udpCapacity (plain false) 7#usize))
  exact absurd this (by decide)

theorem cookieForIsn_refuted : ¬ NewNetworkMeets cookieForIsn := by
  intro meets
  have := congrArg (·.cookie_key.isSome) (Library.ok_inj (meets.settings.synCookies (plain false) (key 1#u8)))
  exact absurd this (by decide)

/-- Places that must be refused, and `fewPlaces`, which may not be, are the same places to such a builder. -/
private theorem relimited_refuted {places : ∀ {A}, NetCapacity A → NetCapacity A} (bad : NetCapacity Unit)
    (no : ¬ Taken (limitsOf bad)) (alike : places bad = places fewPlaces) : ¬ NewNetworkMeets (relimited places) := by
  intro meets
  obtain ⟨answer, _, _, run, -, right, -⟩ := on_generous meets (bareCaps 1500#usize) (limited bad) ⟨0#u64⟩
  obtain ⟨same, _, _, run', logged, right', -⟩ := on_generous meets (bareCaps 1500#usize) (limited fewPlaces) ⟨0#u64⟩
  simp only [relimited, alike] at run run'
  obtain rfl := (Prod.mk.inj (Library.ok_inj (run.symm.trans run'))).1
  obtain ⟨net, rfl⟩ := nothing_wrong right' serves_bare few_good (none_refused logged)
  exact no right.2.1

/-- No place for a neighbour. -/
theorem forgetsNeighbours_refuted : ¬ NewNetworkMeets forgetsNeighbours :=
  relimited_refuted { fewPlaces with neighbors := .Set 0#usize } (fun taken => absurd taken.2.2.2.1 (Nat.not_lt_zero _)) rfl

/-- Three places for messages. -/
theorem forgetsMessages_refuted : ¬ NewNetworkMeets forgetsMessages :=
  relimited_refuted { fewPlaces with icmp_messages := 3#usize } (fun taken => absurd taken.2.2.2.2.2 (by decide)) rfl

/-- Packets of 60 octets. -/
theorem forgetsPackets_refuted : ¬ NewNetworkMeets forgetsPackets :=
  relimited_refuted { fewPlaces with packet_bytes := 60#usize } (fun taken => absurd taken.2.2.2.2.1 (by decide)) rfl

#print axioms refusesAll_refuted
#print axioms refusesAcquiring_refuted
#print axioms oneNumber_refuted
#print axioms blamesLayout_refuted
#print axioms limitsFirst_refuted
#print axioms swapsBuffers_refuted
#print axioms acquiringForgets_refuted
#print axioms cookieForIsn_refuted
#print axioms forgetsNeighbours_refuted
#print axioms forgetsMessages_refuted
#print axioms forgetsPackets_refuted

end NetAccept
