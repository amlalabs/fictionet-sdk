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
sockets may acquire an address, and the limits. -/
def changed (change : ∀ {A G : Type}, Bool → NetLimits → Answer A G → Answer A G) : Makers.{1} :=
  { calls with build := fun {_ _ _ _ acquire} driver heap later b h g device now => do
      let (answer, h, dev) ← native.build driver heap later b h g device now
      ok (change acquire b.limits answer, h, dev) }

/-- A network is `ArenasRefused`. -/
def refused {A G : Type} : Answer A G → Answer A G
  | .Ok _ => .Err .ArenasRefused
  | .Err e => .Err e

/-- No network is ever made. -/
def refusesAll := changed fun _ _ => refused
/-- None whose UDP sockets may acquire an address. -/
def refusesAcquiring := changed fun acquire _ answer => if acquire then refused answer else answer
/-- Every socket set has the number 7. -/
def oneNumber := changed fun _ _ answer =>
  match answer with
  | .Ok net => .Ok { net with sockets := { net.sockets with tcp := { net.sockets.tcp with set := 7#u32 } } }
  | .Err e => .Err e
/-- A status tells the size of the send buffer for the receive buffer, and the other way round. -/
def swapsCapacities := changed fun _ limits answer =>
  match answer with
  | .Ok net => .Ok { net with sockets := { net.sockets with tcp := { net.sockets.tcp with
      receive_bytes := limits.tcp.send_bytes, send_bytes := limits.tcp.receive_bytes } } }
  | .Err e => .Err e
/-- Too many rows are told as a layout too large. -/
def blamesLayout := changed fun _ _ answer =>
  match answer with
  | .Err .ArenasRefused => .Err (.Layout .Overflow)
  | other => other

/-- Such a builder's answer is the change of one. -/
private theorem changed_ran {change : ∀ {A G : Type}, Bool → NetLimits → Answer A G → Answer A G} {acquire : Bool}
    {caps : device.DeviceCapabilities} {b : Builder Unit acquire} {now : time.Instant} {h dev}
    {answer : Answer Unit _}
    (ran : (changed change).build (quiet caps) generous (noHeap Unit) b nothing () false now = ok (answer, h, dev)) :
    ∃ was, answer = change acquire b.limits was := by
  obtain ⟨⟨was, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  exact ⟨was, (Prod.mk.inj (Library.ok_inj ran)).1.symm⟩

/-- With nothing wrong, the builder gave a network, which is a start. -/
private theorem made {make : Makers.{1}} (meets : NewNetworkMeets make) (acquire : Bool) :
    ∃ (net : Network (sample acquire (bareCaps 1500#usize))) (h : Grants),
      make.build (quiet (bareCaps 1500#usize)) generous (noHeap Unit) (plain acquire) nothing () false ⟨0#i64⟩ = ok (.Ok net, h, false) ∧
      ∃ (link : HeapLink) (ip : HeapIp) (memory : MemoryOf (sample acquire (bareCaps 1500#usize)))
        (start : PublicNetStart (sample acquire (bareCaps 1500#usize)) (stateOf (p := sample acquire (bareCaps 1500#usize)) net false)),
        OnSettings (plain acquire) link ip memory false ⟨0#i64⟩ start := by
  obtain ⟨net, h, run⟩ := network meets (caps := bareCaps 1500#usize) (b := plain acquire) serves_bare few_good ⟨0#i64⟩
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
  have told := (set_shown start).1.trans on.id
  obtain ⟨was, is⟩ := changed_ran run
  cases was with
  | Err _ => cases is
  | Ok was =>
    obtain rfl := core.result.Result.Ok.inj is
    have seven : (7#u32 : U32) = 0#u32 := told
    exact absurd (congrArg (·.val) seven) (by decide)

theorem swapsCapacities_refuted : ¬ NewNetworkMeets swapsCapacities := by
  intro meets
  obtain ⟨net, _, run, _, _, _, start, on⟩ := made meets false
  have told := (set_shown start).2.1.trans (congrArg (·.tcp_receive) on.capacities)
  obtain ⟨was, is⟩ := changed_ran run
  cases was with
  | Err _ => cases is
  | Ok was =>
    obtain rfl := core.result.Result.Ok.inj is
    have swapped : (512#usize : Usize) = 1024#usize := told
    exact absurd (congrArg (·.val) swapped) (by decide)

/-- `few` with more resets owed than can be counted. -/
def owing : NetLimits := { few with tcp := { few.tcp with resets := core.num.Usize.MAX } }

theorem blamesLayout_refuted : ¬ NewNetworkMeets blamesLayout := by
  intro meets
  have most : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  have taken : Taken owing := by
    unfold Taken neighboursFor owing few fictionet_layer_link.nd.ROUTERS6; simp only [UScalar.ofNatCore_val_eq, most]; scalar_tac
  -- Only the resets are others, and no length counts them.
  have fits : Fits owing := few_good.fits
  have many : ¬ RowsNumbered (sizesOf owing) := by
    intro numbered
    have half := numbered.2.2
    unfold sizesOf owing few at half; simp only [most] at half; scalar_tac
  obtain ⟨answer, _, _, run, logged, right, -⟩ := on_generous meets (bareCaps 1500#usize) (limited owing) ⟨0#i64⟩
  obtain ⟨was, told⟩ := changed_ran run
  match answer, right with
  | .Ok _, no => exact many no.2.2.2.1
  | .Err .Device, no => exact no.1 serves_bare
  | .Err (.Layout .InvalidConfig), no => exact no.2.1 taken
  | .Err (.Layout .Overflow), no => exact no.2.2.1 fits
  | .Err .Allocation, no => exact none_refused logged no.2.2.2.1
  | .Err .ArenasRefused, _ => split at told <;> simp_all

/-! ## The order -/

/-- The limits are looked at before the device. -/
def limitsFirst : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let cfg ← fictionet_net.net.limits.Limits.config b.limits
      let laid ← sockets.layout.socket_layout cfg
      match laid with
      | .Err e => ok (.Err (.Layout e), h, device)
      | .Ok _ => native.build driver heap later b h g device now }

theorem limitsFirst_refuted : ¬ NewNetworkMeets limitsFirst := by
  intro meets
  let bad : NetLimits := { few with tcp := { few.tcp with resets := 0#usize } }
  obtain ⟨answer, _, _, run, -, right, -⟩ := on_generous meets (bareCaps 60#usize) (limited bad) ⟨0#i64⟩
  obtain ⟨laid, layout, meaning⟩ := StackTop.SocketLayout.socket_layout_spec (sizesOf bad)
  obtain ⟨cfg, is, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj is
  obtain ⟨laid', layout', run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (layout'.symm.trans layout)
  cases laid with
  | Ok _ => exact absurd meaning.1.1 (by simp [bad])
  | Err e =>
    cases Library.ok_inj run
    cases e with
    | InvalidConfig => exact serves_no_short right.1
    | Overflow => exact serves_no_short right.1

/-! ## The settings -/

/-- The size of the receive buffer is taken for the send buffer's. -/
def swapsBuffers : Makers.{1} := { calls with tcpReceiveBytes := native.{1}.tcpSendBytes }
/-- The scoreboard stays as it was when the send buffer changes. -/
def forgetsRuns : Makers.{1} :=
  { calls with tcpSendBytes := fun limits octets => ok { limits with tcp := { limits.tcp with send_bytes := octets } } }
/-- `acquiring` starts again from no sockets. -/
def acquiringForgets : Makers.{1} :=
  { calls with acquiring := fun b => ok ⟨b.hardware, b.secrets,
      { b.limits with udp := { b.limits.udp with sockets := 0#usize } }, b.cookie_key, b.receive_limit, b.allocator⟩ }
/-- `build` makes other limits of the ones it was given. -/
def relimited (limits : NetLimits → NetLimits) : Makers.{1} :=
  { calls with build := fun {A _ _ _ acquire} driver heap later b h g device now =>
      let others : Builder A acquire := { b with limits := limits b.limits }
      native.build driver heap later others h g device now }
/-- The places for neighbours always follow the sockets, whatever number was set. -/
def forgetsNeighbours := relimited fun limits => { limits with neighbors := .ForSockets }
/-- There are always 16 places for ICMP messages. -/
def forgetsMessages := relimited fun limits => { limits with icmp_messages := 16#usize }
/-- Packets always have up to 1500 octets. -/
def forgetsPackets := relimited fun limits => { limits with packet_bytes := 1500#usize }
/-- The key for cookies takes the place of the key of the sequence numbers. -/
def cookieForIsn : Makers.{1} :=
  { calls with synCookies := fun b key => ok { b with secrets := { b.secrets with tcp_sequence_numbers := key } } }

theorem swapsBuffers_refuted : ¬ NewNetworkMeets swapsBuffers := by
  intro meets
  have right := meets.settings.tcpReceiveBytes few 2048#usize
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv right
  exact absurd (congrArg (·.tcp.receive_bytes.val) (Library.ok_inj run)) (by simp [few])

theorem forgetsRuns_refuted : ¬ NewNetworkMeets forgetsRuns := by
  intro meets
  obtain ⟨runs, counted, run⟩ := meets.settings.tcpSendBytes few 0#usize
  have := congrArg (·.tcp.runs.val) (Library.ok_inj run)
  simp [few, counted] at this

theorem acquiringForgets_refuted : ¬ NewNetworkMeets acquiringForgets := by
  intro meets
  have := congrArg (·.limits.udp.sockets.val) (Library.ok_inj (meets.settings.acquiring (plain false)))
  exact absurd this (by decide)

theorem cookieForIsn_refuted : ¬ NewNetworkMeets cookieForIsn := by
  intro meets
  have := congrArg (·.cookie_key.isSome) (Library.ok_inj (meets.settings.synCookies (plain false) (key 1#u8)))
  exact absurd this (by decide)

/-- Limits that must be refused, and `few`, which may not be, are the same limits to such a builder. -/
private theorem relimited_refuted {limits : NetLimits → NetLimits} (bad : NetLimits) (no : ¬ Taken bad)
    (alike : limits bad = limits few) : ¬ NewNetworkMeets (relimited limits) := by
  intro meets
  obtain ⟨answer, _, _, run, -, right, -⟩ := on_generous meets (bareCaps 1500#usize) (limited bad) ⟨0#i64⟩
  obtain ⟨same, _, _, run', logged, right', -⟩ := on_generous meets (bareCaps 1500#usize) (limited few) ⟨0#i64⟩
  simp only [relimited, alike] at run run'
  obtain rfl := (Prod.mk.inj (Library.ok_inj (run.symm.trans run'))).1
  obtain ⟨net, rfl⟩ := nothing_wrong right' serves_bare few_good (none_refused logged)
  exact no right.2.1

/-- No place for a neighbour. -/
theorem forgetsNeighbours_refuted : ¬ NewNetworkMeets forgetsNeighbours :=
  relimited_refuted { few with neighbors := .Set 0#usize } (fun taken => absurd taken.2.2.2.2.2.1 (Nat.not_lt_zero _)) rfl

/-- Three places for messages. -/
theorem forgetsMessages_refuted : ¬ NewNetworkMeets forgetsMessages :=
  relimited_refuted { few with icmp_messages := 3#usize } (fun taken => absurd taken.2.2.2.2.2.2.2 (by decide)) rfl

/-- Packets of 60 octets. -/
theorem forgetsPackets_refuted : ¬ NewNetworkMeets forgetsPackets :=
  relimited_refuted { few with packet_bytes := 60#usize } (fun taken => absurd taken.2.2.2.2.2.2.1 (by decide)) rfl

#print axioms refusesAll_refuted
#print axioms refusesAcquiring_refuted
#print axioms oneNumber_refuted
#print axioms swapsCapacities_refuted
#print axioms blamesLayout_refuted
#print axioms limitsFirst_refuted
#print axioms swapsBuffers_refuted
#print axioms forgetsRuns_refuted
#print axioms acquiringForgets_refuted
#print axioms cookieForIsn_refuted
#print axioms forgetsNeighbours_refuted
#print axioms forgetsMessages_refuted
#print axioms forgetsPackets_refuted

end NetAccept
