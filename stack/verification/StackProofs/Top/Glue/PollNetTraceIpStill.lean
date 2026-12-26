import StackProofs.Top.Glue.IpWrapReading
import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollNetTraceIpPoll
import StackProofs.Top.Glue.PollNetTraceIpLowerSent
import StackProofs.Top.Glue.PollNetTraceIpTransportAsk
import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedTable
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import LinkLayer.Effect.Pull

/-! # What the calls of each step ask of IP, and which send no owed message

An arriving packet asks that the reassemblies have names, and a `wrap` that IP's clock is not past
the clock it is given. Both are read where the step began. No other call of a poll asks
anything. Only `emit` sends an owed message, and only a lower step calls it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The calls that ask nothing of IP and send nothing. -/
def IpOp.plain : IpOp → Prop
  | .refused _ | .release _ | .header .. | .want _ | .prepare _ | .unsent _ | .deferredFor _ | .takeFailed6 _
  | .lowerProgress | .unblocked | .expire | .pathTooBig _ | .pathMtuClock | .acquiring _ | .configure .. => True
  | _ => False

/-- What the book asks at a call. No setter but `configure` is a call of a poll. -/
def IpCallAt.Fits (call : IpCallAt R MB) : Prop :=
  match call.op with
  | .arrive below _ => (∃ packet, below = .Packet packet) → ReasmNamed6 call.before
  | .wrap .. => call.before.host.now.val ≤ Machines.callTime call.now
  | .emit .. => True
  | op => op.plain

/-- It fits and sends nothing. -/
def IpCallAt.Still (call : IpCallAt R MB) : Prop := call.Fits ∧ ∀ room written, call.op ≠ .emit room written

theorem IpOp.plain.still {call : IpCallAt R MB} (plain : call.op.plain) : call.Still := by
  obtain ⟨op, _, _, _⟩ := call
  cases op <;> first | exact ⟨plain, by exact nofun⟩ | exact plain.elim

/-- Still, and it gives IP no unit. -/
def IpCallAt.Idle (call : IpCallAt R MB) : Prop := call.Still ∧ ipCallUnit call = none

theorem IpOp.plain.idle {call : IpCallAt R MB} (plain : call.op.plain) : call.Idle := by
  refine ⟨plain.still, ?_⟩
  obtain ⟨op, _, _, _⟩ := call
  cases op <;> first | rfl | exact plain.elim

theorem ipCallsUnits_none {calls : List (IpCallAt R MB)} (none_ : ∀ call ∈ calls, ipCallUnit call = none) :
    ipCallsUnits calls = [] := List.filterMap_eq_nil_iff.mpr none_

/-- Such calls send nothing. -/
theorem ipCallsSent_still {calls : List (IpCallAt R MB)} (still : ∀ call ∈ calls, call.Still) : ipCallsSent calls = [] := by
  induction calls with
  | nil => rfl
  | cons call rest ih =>
    have quiet := (still call (List.mem_cons_self ..)).2
    rw [← ih fun one here => still one (List.mem_cons_of_mem _ here)]
    obtain ⟨op, _, _, _⟩ := call
    cases op <;> first | rfl | exact (quiet _ _ rfl).elim

section Receive

variable {U : Type} {up : Upper U} {ip : StackEffect.StackIp R MB} {u : U} {now : U64} {calls : List (IpCallAt R MB)}

theorem errorTakenCalls_plain (made : errorTakenCalls up ip u now = ok calls) : ∀ call ∈ calls, call.op.plain := by
  unfold errorTakenCalls at made
  obtain ⟨⟨lesson, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases lesson with
  | none => obtain rfl := Library.ok_inj made; simp
  | some =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made; simp [IpOp.plain]

theorem heldCalls_plain (made : heldCalls up ip u now = ok calls) : ∀ call ∈ calls, call.op.plain := by
  unfold heldCalls at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨lesson, learned, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain rfl := Library.ok_inj made
  intro call here
  rcases List.mem_append.mp here with here | here
  · exact errorTakenCalls_plain learned call here
  · obtain rfl := List.mem_singleton.mp here; trivial

theorem packetCalls_still {packet : fictionet_interface_packets.ToIp (Slice U8)} (named : ReasmNamed6 ip)
    (made : packetCalls up ip u now packet = ok calls) : ∀ call ∈ calls, call.Idle := by
  unfold packetCalls at made
  obtain ⟨_, _, made⟩ := StackEffect.RouteTold.of_run made
  obtain ⟨⟨answer, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  have first (after : StackEffect.StackIp R MB) : (⟨.arrive packet answer, now, ip, after⟩ : IpCallAt R MB).Idle :=
    ⟨⟨fun _ => named, by exact nofun⟩, rfl⟩
  cases answer with
  | Done | Refused =>
    obtain rfl := Library.ok_inj made
    intro call here; obtain rfl := List.mem_singleton.mp here; exact first _
  | Held =>
    obtain ⟨_, held, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    intro call here
    rcases List.mem_cons.mp here with rfl | here
    · exact first _
    · exact (heldCalls_plain held call here).idle
  | Up =>
    obtain ⟨error, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨why, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨lesson, learned, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    have quiet : ∀ call ∈ lesson, call.op.plain := by
      cases error with
      | false => obtain rfl := Library.ok_inj learned; simp
      | true => exact errorTakenCalls_plain learned
    intro call here
    rcases List.mem_cons.mp here with rfl | here
    · exact first _
    rcases List.mem_append.mp here with here | here
    · cases why with
      | none => cases here
      | some => obtain rfl := List.mem_singleton.mp here; exact IpOp.plain.idle trivial
    · exact (quiet call here).idle

/-- The calls of a frame, where the reassemblies have names. -/
theorem frameCalls_still {s : Stack R MB} {frame : Slice U8} (named : ReasmNamed6 s.ip)
    (made : frameCalls up s u frame = ok calls) : ∀ call ∈ calls, call.Idle := by
  unfold frameCalls at made
  obtain ⟨⟨answer, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases answer with
  | Up => exact packetCalls_still named made
  | Done =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    intro call here; obtain rfl := List.mem_singleton.mp here; exact IpOp.plain.idle trivial
  | Held | Refused => obtain rfl := Library.ok_inj made; simp

/-- What Link hands up in a pull is no packet, so these arrivals ask nothing. -/
theorem DrainCalls.still {link : StackEffect.DrainLink} (made : DrainCalls up now link ip u calls) :
    ∀ call ∈ calls, call.Idle := by
  induction made with
  | stop => simp
  | taken _ _ _ ih => exact ih
  | notice pull _ _ _ _ _ ih =>
    have notice := LinkEffect.pull_up_notice _ _ _ pull
    intro call here
    rcases List.mem_cons.mp here with rfl | here
    · exact ⟨⟨fun ⟨_, packet⟩ => by rw [packet] at notice; exact notice.elim, by exact nofun⟩, rfl⟩
    rcases List.mem_cons.mp here with rfl | here
    · exact IpOp.plain.idle trivial
    · exact ih call here

theorem PullCalls.still {s : Stack R MB} (made : PullCalls up s u calls) : ∀ call ∈ calls, call.Idle := by
  unfold PullCalls at made
  split at made
  · exact DrainCalls.still made
  · rw [made]; simp

end Receive

section Lower

/-- **Every call of a lower step fits, and gives IP no unit.** -/
theorem lowerStepCalls_fit {D : Type} {driver : device.Device D} {now : time.Instant} {s : Stack R MB} {dev : D}
    {calls : List (IpCallAt R MB)} (made : lowerStepCalls driver now s dev = ok calls) : ∀ call ∈ calls, call.Fits ∧ ipCallUnit call = none := by
  have ipTurn {s : Stack R MB} {calls : List (IpCallAt R MB)} (made : lowerIpCalls s = ok calls) :
      ∀ call ∈ calls, call.Fits ∧ ipCallUnit call = none := by
    unfold lowerIpCalls at made
    obtain ⟨⟨offered, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    cases offered with
    | none => obtain rfl := Library.ok_inj made; simp [IpCallAt.Fits, IpOp.plain, ipCallUnit]
    | some =>
      obtain ⟨⟨sending, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      cases sending with
      | Now => obtain rfl := Library.ok_inj made; simp [IpCallAt.Fits, IpOp.plain, ipCallUnit]
      | Never =>
        obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        obtain rfl := Library.ok_inj made; simp [IpCallAt.Fits, IpOp.plain, ipCallUnit]
      | Later =>
        obtain ⟨⟨step, _⟩, _, made⟩ := Library.bind_ok_inv made
        simp only [uncurry_apply_pair] at made
        split at made
        · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
          simp only [uncurry_apply_pair] at made
          obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
          obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
          obtain rfl := Library.ok_inj made; simp [IpCallAt.Fits, IpOp.plain, ipCallUnit]
        · obtain rfl := Library.ok_inj made; simp [IpCallAt.Fits, IpOp.plain, ipCallUnit]
  have rest {s : Stack R MB} {calls : List (IpCallAt R MB)} (made : lowerRestCalls s = ok calls) :
      ∀ call ∈ calls, call.Fits ∧ ipCallUnit call = none := by
    unfold lowerRestCalls at made
    obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
    split at made
    · exact ipTurn made
    · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made; simp [IpCallAt.Fits, IpOp.plain, ipCallUnit]
  have prepare {s : Stack R MB} {calls : List (IpCallAt R MB)} (made : lowerPrepareCalls s = ok calls) :
      ∀ call ∈ calls, call.Fits ∧ ipCallUnit call = none := by
    unfold lowerPrepareCalls at made
    obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
    split at made
    · obtain ⟨⟨plan, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      cases plan with
      | none => exact rest made
      | some => obtain rfl := Library.ok_inj made; simp
    · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      exact rest made
  have emit {s : Stack R MB} {step : tx.LowerStep} {out : Slice U8} {calls : List (IpCallAt R MB)}
      (made : lowerEmitCalls s step out = ok calls) : ∀ call ∈ calls, call.Fits ∧ ipCallUnit call = none := by
    unfold lowerEmitCalls at made
    cases step <;> dsimp only at made <;> split at made
    · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made; simp [IpCallAt.Fits, IpOp.plain, ipCallUnit]
    · obtain rfl := Library.ok_inj made; simp
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain rfl := Library.ok_inj made; simp [IpCallAt.Fits, ipCallUnit]
    · obtain rfl := Library.ok_inj made; simp
  unfold lowerStepCalls at made
  obtain ⟨first, prepared, made⟩ := Library.bind_ok_inv made
  have firstFits := prepare prepared
  obtain ⟨⟨plan, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases plan with
  | none => obtain rfl := Library.ok_inj made; exact firstFits
  | some =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨room, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    cases room with
    | none => obtain rfl := Library.ok_inj made; exact firstFits
    | some =>
      obtain ⟨_, emitted, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      intro call here
      rcases List.mem_append.mp here with here | here
      · exact firstFits call here
      · exact emit emitted call here

end Lower

section Transport

/-- What a transport asks of IP, at the clock `tick` of the stack. -/
def IpCallAt.Asks (tick : U64) (call : IpCallAt R MB) : Prop :=
  call.now = tick ∧ match call.op with | .header .. | .want _ | .wrap .. => True | _ => False

/-- A run of such calls fits, and sends nothing, when IP's clock is not past the stack's. -/
theorem asks_still {tick : U64} (cap : tick.val < U64.max) {calls : List (IpCallAt R MB)} {ip after : StackEffect.StackIp R MB}
    (ran : IpCallsRan calls ip after) (asks : ∀ call ∈ calls, call.Asks tick) (clock : ip.host.now.val ≤ tick.val) :
    ∀ call ∈ calls, call.Still := by
  induction ran with
  | none => simp
  | @call op now ip middle _ rest one _ ih =>
    obtain ⟨same, kind⟩ := asks _ (List.mem_cons_self ..)
    dsimp only at same kind
    subst same
    have step : (⟨op, now, ip, middle⟩ : IpCallAt R MB).Still ∧ middle.host.now.val ≤ now.val := by
      cases one with
      | header run =>
        obtain rfl := ip_header_keeps_ip run
        exact ⟨IpOp.plain.still trivial, clock⟩
      | want run => exact ⟨IpOp.plain.still trivial, by rw [ip_want_keeps_now run]; exact clock⟩
      | wrap run =>
        exact ⟨⟨by change ip.host.now.val ≤ _; rw [callTime_eq_val_of_lt_max cap]; exact clock, by exact nofun⟩,
          ip_wrap_clock_le run clock le_rfl⟩
      | _ => exact kind.elim
    intro call here
    rcases List.mem_cons.mp here with rfl | here
    · exact step.1
    · exact ih (fun call here => asks call (List.mem_cons_of_mem _ here)) step.2 call here

private theorem asks_none {tick : U64} : ∀ call ∈ ([] : List (IpCallAt R MB)), call.Asks tick := by simp

theorem wantCalls_asks {now : U64} {ip : StackEffect.StackIp R MB}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {answer} {calls : List (IpCallAt R MB)}
    (made : wantCalls now ip request answer = ok calls) : ∀ call ∈ calls, call.Asks now := by
  unfold wantCalls at made
  cases answer with
  | Later =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    intro call here; obtain rfl := List.mem_singleton.mp here; exact ⟨rfl, trivial⟩
  | Now | Never => obtain rfl := Library.ok_inj made; exact asks_none

theorem readAskCalls_asks {s : Stack R MB} {offered} {calls : List (IpCallAt R MB)}
    (made : readAskCalls s offered = ok calls) : ∀ call ∈ calls, call.Asks s.last_now := by
  unfold readAskCalls at made
  cases offered with
  | none => obtain rfl := Library.ok_inj made; exact asks_none
  | some =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    exact wantCalls_asks made

theorem headerAskCalls_asks {s : Stack R MB} {offered} {calls : List (IpCallAt R MB)}
    (made : headerAskCalls s offered = ok calls) : ∀ call ∈ calls, call.Asks s.last_now := by
  unfold headerAskCalls at made
  cases offered with
  | none => obtain rfl := Library.ok_inj made; exact asks_none
  | some =>
    obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    obtain ⟨_, want, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    intro call here
    rcases List.mem_cons.mp here with rfl | here
    · exact ⟨rfl, trivial⟩
    · exact wantCalls_asks want call here

theorem wrapCalls_asks {s : Stack R MB} {write : UnitWriter} {request} {start header total : Usize} {out : Slice U8}
    {calls : List (IpCallAt R MB)} (made : wrapCalls s write request start header total out = ok calls) :
    ∀ call ∈ calls, call.Asks s.last_now := by
  unfold wrapCalls at made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain rfl := Library.ok_inj made
  intro call here; obtain rfl := List.mem_singleton.mp here; exact ⟨rfl, trivial⟩

theorem bareEmitCalls_asks {s : Stack R MB} {write : UnitWriter} {plan : tx.IpPlan} {room : Option (Slice U8)}
    {calls : List (IpCallAt R MB)} (made : bareEmitCalls s write plan room = ok calls) :
    ∀ call ∈ calls, call.Asks s.last_now := by
  unfold bareEmitCalls at made
  cases room with
  | none => obtain rfl := Library.ok_inj made; exact asks_none
  | some =>
    dsimp only at made
    split at made
    · exact wrapCalls_asks made
    · obtain rfl := Library.ok_inj made; exact asks_none

theorem etherEmitCalls_asks {s : Stack R MB} {write : UnitWriter} {plan : tx.EthPlan} {room : Option (Slice U8)}
    {calls : List (IpCallAt R MB)} (made : etherEmitCalls s write plan room = ok calls) :
    ∀ call ∈ calls, call.Asks s.last_now := by
  unfold etherEmitCalls at made
  cases room with
  | none => obtain rfl := Library.ok_inj made; exact asks_none
  | some =>
    dsimp only at made
    split at made
    · exact wrapCalls_asks made
    · obtain rfl := Library.ok_inj made; exact asks_none

private theorem asks_append {tick : U64} {a b : List (IpCallAt R MB)} (x : ∀ call ∈ a, call.Asks tick)
    (y : ∀ call ∈ b, call.Asks tick) : ∀ call ∈ a ++ b, call.Asks tick := fun call here =>
  (List.mem_append.mp here).elim (x call) (y call)

variable {D TM UM TE UE B G C O P Q Rows Addr : Type} {driver : device.Device D}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr}
  {isIp : Bool} {now : time.Instant} {s : Stack R MB} {dev : D} {calls : List (IpCallAt R MB)}

theorem tcpStepCalls_asks {host : fictionet_layer_tcp.Tcp TM B G C O}
    (made : tcpStepCalls driver tcp isIp now s dev host = ok calls) : ∀ call ∈ calls, call.Asks s.last_now := by
  unfold tcpStepCalls at made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨ask, asked, made⟩ := Library.bind_ok_inv made
  have asks := readAskCalls_asks asked
  split at made
  · obtain ⟨⟨step, ready, _⟩, prepared, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, _, _, native⟩ := prepare_tcp_ip_asked prepared
    simp only [uncurry_apply_pair] at made
    split at made
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, emitted, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact asks_append asks (native.clock ▸ bareEmitCalls_asks emitted)
    · obtain rfl := Library.ok_inj made; exact asks
  · obtain ⟨⟨step, ready, _⟩, prepared, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, _, _, native⟩ := prepare_tcp_eth_asked prepared
    simp only [uncurry_apply_pair] at made
    split at made
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, emitted, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact asks_append asks (native.clock ▸ etherEmitCalls_asks emitted)
    · obtain rfl := Library.ok_inj made; exact asks

theorem udpStepCalls_asks {host : fictionet_layer_udp.Udp UM P Q Rows Addr}
    (made : udpStepCalls driver udp isIp now s dev host = ok calls) : ∀ call ∈ calls, call.Asks s.last_now := by
  unfold udpStepCalls at made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  split at made
  · obtain ⟨ask, asked, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨step, ready, _⟩, prepared, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, _, _, native⟩ := prepare_udp_ip_asked prepared
    simp only [uncurry_apply_pair] at made
    split at made
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨_, emitted, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact asks_append (readAskCalls_asks asked) (native.clock ▸ bareEmitCalls_asks emitted)
    · obtain rfl := Library.ok_inj made; exact readAskCalls_asks asked
  · obtain ⟨ask, asked, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨step, ready, _⟩, prepared, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, _, _, native⟩ := prepare_udp_eth_asked prepared
    simp only [uncurry_apply_pair] at made
    split at made
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨_, emitted, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact asks_append (headerAskCalls_asks asked) (native.clock ▸ etherEmitCalls_asks emitted)
    · obtain rfl := Library.ok_inj made; exact headerAskCalls_asks asked

end Transport

#print axioms frameCalls_still
#print axioms PullCalls.still
#print axioms lowerStepCalls_fit
#print axioms tcpStepCalls_asks
#print axioms udpStepCalls_asks

end StackGlue.Poll
