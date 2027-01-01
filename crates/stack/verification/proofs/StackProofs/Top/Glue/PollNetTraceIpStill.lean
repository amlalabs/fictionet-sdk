import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollNetTraceIpPoll
import StackProofs.Top.Glue.PollNetTraceIpLowerSent
import StackProofs.Top.Glue.PollNetTraceIpOwnCalls
import StackProofs.Top.Glue.PollNetTraceIpTransportAsk

/-! # Which calls send an owed message, and which give IP a unit

Only `emit` sends an owed message, and only a lower step calls it. Only a transport's step gives IP a unit. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The calls that ask nothing of IP and send nothing. -/
def IpOp.plain : IpOp → Prop
  | .refused _ | .release _ | .header .. | .want _ | .prepare _ | .unsent _ | .deferredFor _ | .takeFailed6 _
  | .lowerProgress | .unblocked | .settles | .pathTooBig _ | .pathMtuClock | .acquiring _ | .configure .. => True
  | _ => False

/-- It sends no owed message. -/
def IpCallAt.Still (call : IpCallAt im) : Prop := ∀ room written, call.op ≠ .emit room written

/-- Still, and it gives IP no unit. -/
def IpCallAt.Idle (call : IpCallAt im) : Prop := call.Still ∧ ipCallUnit call = none

theorem IpOp.plain.idle {call : IpCallAt im} (plain : call.op.plain) : call.Idle := by
  obtain ⟨op, _, _, _⟩ := call
  cases op <;> first | exact plain.elim | exact ⟨nofun, rfl⟩

theorem ipCallsUnits_none {calls : List (IpCallAt im)} (none_ : ∀ call ∈ calls, ipCallUnit call = none) :
    ipCallsUnits calls = [] := List.filterMap_eq_nil_iff.mpr none_

/-- Such calls send nothing. -/
theorem ipCallsSent_still {calls : List (IpCallAt im)} (still : ∀ call ∈ calls, call.Still) : ipCallsSent calls = [] := by
  induction calls with
  | nil => rfl
  | cons call rest ih =>
    have quiet := still call (List.mem_cons_self ..)
    rw [← ih fun one here => still one (List.mem_cons_of_mem _ here)]
    obtain ⟨op, _, _, _⟩ := call
    cases op <;> first | rfl | exact (quiet _ _ rfl).elim

section Receive

variable {U : Type} {up : Upper U} {ip : StackEffect.StackIp im} {u : U} {now : U64} {calls : List (IpCallAt im)}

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
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, learned, made⟩ := Library.bind_ok_inv made
  obtain rfl := Library.ok_inj made
  exact List.forall_mem_cons.mpr ⟨trivial, errorTakenCalls_plain learned⟩

theorem packetCalls_still {packet : fictionet_interface_packets.ToIp (Slice U8)}
    (made : packetCalls up ip u now packet = ok calls) : ∀ call ∈ calls, call.Idle := by
  unfold packetCalls at made
  obtain ⟨_, _, made⟩ := StackEffect.RouteTold.of_run made
  obtain ⟨⟨answer, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  have first (after : StackEffect.StackIp im) : (⟨.arrive packet answer, now, ip, after⟩ : IpCallAt im).Idle :=
    ⟨nofun, rfl⟩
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

/-- The calls of a frame. -/
theorem frameCalls_still {s : stackOn! lm im} {frame : Slice U8}
    (made : frameCalls up s u frame = ok calls) : ∀ call ∈ calls, call.Idle := by
  unfold frameCalls at made
  obtain ⟨⟨answer, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases answer with
  | Up => exact packetCalls_still made
  | Done =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    intro call here; obtain rfl := List.mem_singleton.mp here; exact IpOp.plain.idle trivial
  | Held | Refused => obtain rfl := Library.ok_inj made; simp

theorem DrainCalls.still {link : lm.State} (made : DrainCalls up now link ip u calls) :
    ∀ call ∈ calls, call.Idle := by
  induction made with
  | stop => simp
  | taken _ _ _ ih => exact ih
  | notice _ _ _ _ _ _ ih =>
    intro call here
    rcases List.mem_cons.mp here with rfl | here
    · exact ⟨nofun, rfl⟩
    rcases List.mem_cons.mp here with rfl | here
    · exact IpOp.plain.idle trivial
    · exact ih call here

theorem PullCalls.still {s : stackOn! lm im} (made : PullCalls up s u calls) : ∀ call ∈ calls, call.Idle := by
  unfold PullCalls at made
  split at made
  · exact DrainCalls.still made
  · rw [made]; simp

end Receive

section Lower

/-- **A lower step gives IP no unit.** -/
theorem lowerStepCalls_no_unit {D : Type} {driver : device.Device D} {now : fictionet_core.Time} {s : stackOn! lm im} {dev : D}
    {calls : List (IpCallAt im)} (made : lowerStepCalls driver now s dev = ok calls) : ∀ call ∈ calls, ipCallUnit call = none := by
  intro call here
  have own := (lowerStepCalls_own made call here).2
  obtain ⟨op, _, _, _⟩ := call
  cases op <;> first | exact own.elim | rfl

end Lower

section Transport

/-- What a transport asks of IP, at the clock `tick` of the stack. -/
def IpCallAt.Asks (tick : U64) (call : IpCallAt im) : Prop :=
  call.now = tick ∧ match call.op with | .header .. | .want _ | .wrap .. | .crosses .. => True | _ => False

theorem IpCallAt.Asks.still {tick : U64} {call : IpCallAt im} (asks : call.Asks tick) : call.Still := by
  obtain ⟨op, _, _, _⟩ := call
  cases op <;> first | exact asks.2.elim | exact nofun

private theorem asks_none {tick : U64} : ∀ call ∈ ([] : List (IpCallAt im)), call.Asks tick := by simp

theorem wantCalls_asks {now : U64} {ip : StackEffect.StackIp im}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {answer} {calls : List (IpCallAt im)}
    (made : wantCalls now ip request answer = ok calls) : ∀ call ∈ calls, call.Asks now := by
  unfold wantCalls at made
  cases answer with
  | Later =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    intro call here; obtain rfl := List.mem_singleton.mp here; exact ⟨rfl, trivial⟩
  | Now | Never => obtain rfl := Library.ok_inj made; exact asks_none

theorem readAskCalls_asks {s : stackOn! lm im} {offered} {calls : List (IpCallAt im)}
    (made : readAskCalls s offered = ok calls) : ∀ call ∈ calls, call.Asks s.last_now := by
  unfold readAskCalls at made
  cases offered with
  | none => obtain rfl := Library.ok_inj made; exact asks_none
  | some =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    exact wantCalls_asks made

theorem headerAskCalls_asks {s : stackOn! lm im} {offered} {calls : List (IpCallAt im)}
    (made : headerAskCalls s offered = ok calls) : ∀ call ∈ calls, call.Asks s.last_now := by
  unfold headerAskCalls at made
  cases offered with
  | none => obtain rfl := Library.ok_inj made; exact asks_none
  | some =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    split at made
    · exact readAskCalls_asks made
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨_, want, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      intro call here
      rcases List.mem_cons.mp here with rfl | here
      · exact ⟨rfl, trivial⟩
      · exact wantCalls_asks want call here

theorem wrapCalls_asks {s : stackOn! lm im} {write : UnitWriter} {request} {start header total : Usize} {out : Slice U8}
    {calls : List (IpCallAt im)} (made : wrapCalls s write request start header total out = ok calls) :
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

theorem bareEmitCalls_asks {s : stackOn! lm im} {write : UnitWriter} {plan : tx.IpPlan} {room : Option (Slice U8)}
    {calls : List (IpCallAt im)} (made : bareEmitCalls s write plan room = ok calls) :
    ∀ call ∈ calls, call.Asks s.last_now := by
  unfold bareEmitCalls at made
  cases room with
  | none => obtain rfl := Library.ok_inj made; exact asks_none
  | some =>
    dsimp only at made
    split at made
    · exact wrapCalls_asks made
    · obtain rfl := Library.ok_inj made; exact asks_none

theorem etherEmitCalls_asks {s : stackOn! lm im} {write : UnitWriter} {plan : tx.EthPlan} {room : Option (Slice U8)}
    {calls : List (IpCallAt im)} (made : etherEmitCalls s write plan room = ok calls) :
    ∀ call ∈ calls, call.Asks s.last_now := by
  unfold etherEmitCalls at made
  cases room with
  | none => obtain rfl := Library.ok_inj made; exact asks_none
  | some =>
    dsimp only at made
    split at made
    · exact wrapCalls_asks made
    · obtain rfl := Library.ok_inj made; exact asks_none

theorem crossCalls_asks {Host Rest : Type} {ready : stackOn! lm im} {plan : tx.IpPlan}
    {emit : Result (Option Usize × stackOn! lm im × Host)}
    {turned : Result (iface.Went × ifaceOn! lm im × Rest)} {calls : List (IpCallAt im)}
    (made : crossCalls ready plan emit turned = ok calls) : ∀ call ∈ calls, call.Asks ready.last_now := by
  unfold crossCalls at made
  obtain ⟨⟨went, _, _⟩, _, made⟩ := Library.bind_ok_inv made
  cases went with
  | Sent =>
    obtain ⟨⟨place, _, _⟩, _, made⟩ := Library.bind_ok_inv made
    cases place with
    | none => obtain rfl := Library.ok_inj made; exact asks_none
    | some =>
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      intro call here; obtain rfl := List.mem_singleton.mp here; exact ⟨rfl, trivial⟩
  | _ => obtain rfl := Library.ok_inj made; exact asks_none

private theorem asks_append {tick : U64} {a b : List (IpCallAt im)} (x : ∀ call ∈ a, call.Asks tick)
    (y : ∀ call ∈ b, call.Asks tick) : ∀ call ∈ a ++ b, call.Asks tick := fun call here =>
  (List.mem_append.mp here).elim (x call) (y call)

variable {D TM UM TE UE B G C O P Q Rows Addr : Type} {driver : device.Device D}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr}
  {isIp : Bool} {now : fictionet_core.Time} {s : ifaceOn! lm im} {dev : D}
  {set : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr} {calls : List (IpCallAt im)}

theorem tcpStepCalls_asks
    (made : tcpStepCalls driver tcp udp isIp now s dev set = ok calls) : ∀ call ∈ calls, call.Asks s.stack.last_now := by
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
    · obtain ⟨_, crossed, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact asks_append asks (native.clock ▸ crossCalls_asks crossed)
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
    · obtain ⟨_, crossed, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact asks_append asks (native.clock ▸ crossCalls_asks crossed)
    · obtain rfl := Library.ok_inj made; exact asks

theorem udpStepCalls_asks
    (made : udpStepCalls driver tcp udp isIp now s dev set = ok calls) : ∀ call ∈ calls, call.Asks s.stack.last_now := by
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
    · obtain ⟨_, crossed, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact asks_append (readAskCalls_asks asked) (native.clock ▸ crossCalls_asks crossed)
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
    · obtain ⟨_, crossed, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact asks_append (headerAskCalls_asks asked) (native.clock ▸ crossCalls_asks crossed)
    · obtain rfl := Library.ok_inj made; exact headerAskCalls_asks asked

end Transport

end StackGlue.Poll
