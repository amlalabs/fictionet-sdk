import NetProofs.Acceptance.NewNetworkWrong
import StackProofs.Top.SocketLayout

/-! # Wrong networks, answers and settings do not meet the statement

The builders here are `native` whose `build` changes what `Builder::build` answered, or looks at
the limits first. As in `NewNetworkWrong.lean`, one that is wrong only in the network it gives is
refused where the allocator gives the memory (`room`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-! ## The network -/

/-- `native`, whose `build` changes the answer of `Builder::build`; `change` is told whether the
sockets may acquire an address, and the limits. -/
def changed (change : ∀ (p : PublicProfile), Bool → NetLimits → Answer p → Answer p) : Makers :=
  { native with build := fun {_ acquire _ _} driver b device now => do
      let (answer, dev) ← native.build driver b device now
      ok (change _ acquire b.limits answer, dev) }

/-- A network is `ArenasRefused`. -/
def refused {p : PublicProfile} : Answer p → Answer p
  | .Ok _ => .Err .ArenasRefused
  | .Err e => .Err e

/-- No network is ever made. -/
def refusesAll := changed fun _ _ _ => refused
/-- None whose UDP sockets may acquire an address. -/
def refusesAcquiring := changed fun _ acquire _ answer => if acquire then refused answer else answer
/-- Every socket set has the number 7. -/
def oneNumber := changed fun _ _ _ answer =>
  match answer with
  | .Ok net => .Ok { net with sockets := { net.sockets with tcp := { net.sockets.tcp with set := 7#u32 } } }
  | .Err e => .Err e
/-- A status tells the size of the send buffer for the receive buffer, and the other way round. -/
def swapsCapacities := changed fun _ _ limits answer =>
  match answer with
  | .Ok net => .Ok { net with sockets := { net.sockets with tcp := { net.sockets.tcp with
      receive_bytes := limits.tcp.send_bytes, send_bytes := limits.tcp.receive_bytes } } }
  | .Err e => .Err e
/-- The allocator's refusal is told as a layout too large. -/
def blamesLayout := changed fun _ _ _ answer =>
  match answer with
  | .Err .ArenasRefused => .Err (.Layout .Overflow)
  | other => other

/-- Such a builder's answer is the change of one. -/
private theorem changed_ran {change : ∀ (p : PublicProfile), Bool → NetLimits → Answer p → Answer p} {D : Type}
    {acquire : Bool} {R MB : Usize} {driver : device.Device D} {b : Builder acquire R MB} {device dev : D}
    {now : time.Instant} {answer : Answer (heapOf acquire R MB driver)}
    (ran : (changed change).build driver b device now = ok (answer, dev)) :
    ∃ was, answer = change (heapOf acquire R MB driver) acquire b.limits was := by
  obtain ⟨⟨was, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  exact ⟨was, (Prod.mk.inj (Library.ok_inj ran)).1.symm⟩

/-- With nothing wrong and room, the builder gave a network, which is a start. -/
private theorem made {make : Makers} (meets : NewNetworkMeets make) (acquire : Bool) (room : Room sizes) :
    ∃ net : Network (heapOf acquire R0 M0 (quiet (bareCaps 1500#usize))),
      make.build (quiet (bareCaps 1500#usize)) (plain acquire) false ⟨0#i64⟩ = ok (.Ok net, false) ∧
      ∃ (memory : MemoryOf (heapOf acquire R0 M0 (quiet (bareCaps 1500#usize))))
        (start : PublicNetStart (heapOf acquire R0 M0 (quiet (bareCaps 1500#usize))) (stateOf net false)),
        OnSettings (plain acquire) memory false ⟨0#i64⟩ start := by
  obtain ⟨net, run⟩ := network meets (caps := bareCaps 1500#usize) (b := plain acquire) serves_bare
    few_good room ⟨0#i64⟩
  obtain ⟨memory, -, start, on⟩ := started meets run
  exact ⟨net, run, memory, start, on⟩

theorem refusesAll_refuted (room : Room sizes) : ¬ NewNetworkMeets refusesAll := by
  intro meets
  obtain ⟨_, run, _⟩ := made meets false room
  obtain ⟨was, is⟩ := changed_ran run
  cases was <;> cases is

theorem refusesAcquiring_refuted (room : Room sizes) : ¬ NewNetworkMeets refusesAcquiring := by
  intro meets
  obtain ⟨_, run, _⟩ := made meets true room
  obtain ⟨was, is⟩ := changed_ran run
  cases was <;> cases is

theorem oneNumber_refuted (room : Room sizes) : ¬ NewNetworkMeets oneNumber := by
  intro meets
  obtain ⟨net, run, _, start, on⟩ := made meets false room
  have told := (set_shown start).1.trans on.id
  obtain ⟨was, is⟩ := changed_ran run
  cases was with
  | Err _ => cases is
  | Ok was =>
    obtain rfl := core.result.Result.Ok.inj is
    have seven : (7#u32 : U32) = 0#u32 := told
    exact absurd (congrArg (·.val) seven) (by decide)

theorem swapsCapacities_refuted (room : Room sizes) : ¬ NewNetworkMeets swapsCapacities := by
  intro meets
  obtain ⟨net, run, _, start, on⟩ := made meets false room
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
  have taken : Taken (sizesOf owing) := by
    unfold Taken sizesOf owing few; simp only [UScalar.ofNatCore_val_eq, most]; scalar_tac
  have fits : Fits (sizesOf owing) := by
    unfold Fits sizesOf owing few; simp only [UScalar.ofNatCore_val_eq]; scalar_tac
  have many : ¬ RowsNumbered (sizesOf owing) := by
    intro numbered
    have half := numbered.2.2
    unfold sizesOf owing few at half; simp only [most] at half; scalar_tac
  obtain ⟨answer, run, right, -⟩ := meets.build R0 M0 (quiet (bareCaps 1500#usize)) (limited owing)
    false _ rfl ⟨0#i64⟩
  obtain ⟨was, told⟩ := changed_ran run
  match answer, right with
  | .Ok _, no => exact many no.2.2.2.2
  | .Err .Device, no => exact no serves_bare
  | .Err (.Layout .InvalidConfig), no => exact no.2 taken
  | .Err (.Layout .Overflow), no => exact no.2.2 fits
  | .Err .ArenasRefused, _ => split at told <;> simp_all

/-! ## The order -/

/-- The limits are looked at before the device. -/
def limitsFirst : Makers :=
  { native with build := fun driver b device now => do
      let cfg ← fictionet_net.net.limits.Limits.config b.limits
      let laid ← sockets.layout.socket_layout cfg
      match laid with
      | .Err e => ok (.Err (.Layout e), device)
      | .Ok _ => native.build driver b device now }

theorem limitsFirst_refuted : ¬ NewNetworkMeets limitsFirst := by
  intro meets
  let bad : NetLimits := { few with tcp := { few.tcp with resets := 0#usize } }
  obtain ⟨answer, run, right, -⟩ := meets.build R0 M0 (quiet (bareCaps 60#usize)) (limited bad) false
    _ rfl ⟨0#i64⟩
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
def swapsBuffers : Makers := { native with tcpReceiveBytes := native.tcpSendBytes }
/-- The scoreboard stays as it was when the send buffer changes. -/
def forgetsRuns : Makers :=
  { native with tcpSendBytes := fun limits octets => ok { limits with tcp := { limits.tcp with send_bytes := octets } } }
/-- `acquiring` starts again from no sockets. -/
def acquiringForgets : Makers :=
  { native with acquiring := fun b => ok ⟨b.hardware, b.secrets,
      { b.limits with udp := { b.limits.udp with sockets := 0#usize } }, b.cookie_key, b.receive_limit⟩ }
/-- The key for cookies takes the place of the key of the sequence numbers. -/
def cookieForIsn : Makers :=
  { native with synCookies := fun b key => ok { b with secrets := { b.secrets with tcp_sequence_numbers := key } } }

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

end NetAccept
