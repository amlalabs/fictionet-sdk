import IpLayer.Top.Ready
import StackProofs.Acceptance.PublicProfile
import StackProofs.Effect.Tx.Memory
import CoreProofs.Lemmas.Loop.Admissible
import Library
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_drain_loop

/-! # The frames of the layers below, with the transports' turn between them

One step of the drain (`drainStep`) is the turn of the transports, where the last frame was one of the layers below, and one
such frame where the transports have nothing to give. `LowerDrain` lists the steps up to the first that sent nothing, but for
the messages that IP gives up while it is pressed.
`LowerDrain.keeps` is the one induction over them. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

section Pressed

variable {im : IpMemory}

/-- Every place of IP for a reply is taken, and IP has a message to send now. -/
def Pressed (s : stackOn! lm im) : Prop :=
  s.ip.host.icmp.most ≤ s.ip.host.icmp.len ∧ Ip.ready (ipMem im) s.ip s.last_now = ok true

/-- IP has a place for a reply, or no message to send now. -/
def Eased (s : stackOn! lm im) : Prop :=
  s.ip.host.icmp.len < s.ip.host.icmp.most ∨ Ip.ready (ipMem im) s.ip s.last_now = ok false

theorem Eased.not_pressed {s : stackOn! lm im} (eased : Eased s) : ¬ Pressed s
  | ⟨full, ready⟩ => eased.elim (Nat.not_lt.mpr full) fun not => Bool.noConfusion (Library.ok_inj (not.symm.trans ready))

theorem Eased.of_not_pressed {s : stackOn! lm im} (runs : ∃ ready, Ip.ready (ipMem im) s.ip s.last_now = ok ready) (not : ¬ Pressed s) :
    Eased s := by
  obtain ⟨ready, runs⟩ := runs
  cases ready with
  | false => exact .inr runs
  | true => exact .inl (Nat.lt_of_not_le fun full => not ⟨full, runs⟩)

/-- The drain goes on after a step that sent, and after one that sent nothing where IP is pressed. -/
def GoesOn (went : iface.Went) (after : stackOn! lm im) : Prop := went = .Sent ∨ went = .Nothing ∧ Pressed after

theorem pressed_ran {s : stackOn! lm im} {pressed : Bool} :
    tx.Stack.pressed lm.mem im.mem s = ok pressed ↔ if pressed then Pressed s else Eased s := by
  obtain ⟨full, asked, is⟩ := IpEffect.full_runs (mem := ipMem im) s.ip.host.icmp
  have not : full = false ↔ s.ip.host.icmp.len < s.ip.host.icmp.most := by
    rw [← Bool.not_eq_true, is]; exact Nat.not_le
  simp only [tx.Stack.pressed, asked, tx.Stack.ip_ready, Std.bind_ok, Pressed, Eased, ← is, ← not]
  cases full <;> cases pressed <;> simp

theorem pressed_runs {s : stackOn! lm im} {owed} (owes : IpLayerQueue.Owes (ipMem im) s.ip.host.icmp owed) :
    ∃ pressed, tx.Stack.pressed lm.mem im.mem s = ok pressed := by
  by_cases pressed : Pressed s
  · exact ⟨true, pressed_ran.mpr pressed⟩
  · exact ⟨false, pressed_ran.mpr (.of_not_pressed (IpEffect.ready_runs owes) pressed)⟩

/-- After a step that sent nothing the drain goes on where IP is pressed, and stops where it is eased. -/
private theorem goes_on_ran {R : Type} {s : stackOn! lm im} {stop go : Result R} {out : R} :
    (do
      let pressed ← tx.Stack.pressed lm.mem im.mem s
      if pressed then go else stop) = ok out ↔ Pressed s ∧ go = ok out ∨ Eased s ∧ stop = ok out := by
  constructor
  · intro ran
    obtain ⟨_ | _, asked, ran⟩ := Library.bind_ok_inv ran
    exacts [.inr ⟨pressed_ran.mp asked, ran⟩, .inl ⟨pressed_ran.mp asked, ran⟩]
  · rintro (⟨asked, ran⟩ | ⟨asked, ran⟩)
    · rw [pressed_ran (pressed := true) |>.mpr asked, Std.bind_ok]; exact ran
    · rw [pressed_ran (pressed := false) |>.mpr asked, Std.bind_ok]; exact ran

end Pressed

namespace Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

section Steps

variable (isIp : Bool) (driver : device.Device D) (now : fictionet_core.Time) (tcp : sockets.TcpMemory TM TE B G C O)
  (udp : sockets.UdpMemory UM UE U P Rows Addr)

/-- One frame of the layers below. -/
def lowerFrame (s : State) : Result (iface.Went × State) := do
  let (went, stack, dev) ← iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s.ifaceState.stack now s.dev
  ok (went, { s with ifaceState := { s.ifaceState with stack }, dev })

/-- The transports' turn after such a frame. -/
def betweenFrames (s : State) : Result (iface.Went × State) := do
  let (went, ifaceState, dev, sockets) ←
    iface.egress.InterfaceOf.between isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets
  ok (went, ⟨ifaceState, dev, sockets⟩)

/-- The transports' turn, where the last frame was one of the layers below. -/
def transportsFirst (s : State) : Result (iface.Went × State) :=
  if s.ifaceState.stack.own_last then betweenFrames isIp driver now tcp udp s else ok (.Nothing, s)

/-- One step of the drain. -/
def drainStep (s : State) : Result (iface.Went × State) := do
  let (went, s) ← transportsFirst isIp driver now tcp udp s
  match went with
  | .Nothing => lowerFrame driver now s
  | went => ok (went, s)

/-- The steps of the drain and its answer. It ends at the first step that sent nothing, unless IP is pressed after it. -/
inductive LowerDrain : State → Bool → iface.Went → State → Bool → Prop
  | idle {s out : State} {changed : Bool} (step : drainStep isIp driver now tcp udp s = ok (.Nothing, out))
      (eased : Eased out.ifaceState.stack) : LowerDrain s changed .Nothing out changed
  | stop {s out : State} {went : iface.Went} {changed : Bool} (step : drainStep isIp driver now tcp udp s = ok (went, out))
      (none_ : went ≠ .Sent) (some_ : went ≠ .Nothing) : LowerDrain s changed went out changed
  | dropped {s mid out : State} {went : iface.Went} {before changed : Bool}
      (step : drainStep isIp driver now tcp udp s = ok (.Nothing, mid)) (pressed : Pressed mid.ifaceState.stack)
      (rest : LowerDrain mid before went out changed) : LowerDrain s before went out changed
  | sent {s mid out : State} {went : iface.Went} {before changed : Bool}
      (step : drainStep isIp driver now tcp udp s = ok (.Sent, mid)) (rest : LowerDrain mid true went out changed) :
      LowerDrain s before went out changed

end Steps

variable {isIp : Bool} {driver : device.Device D} {now : fictionet_core.Time} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Where the transports are not first and the layers below have nothing to send, the drain ends at its first step. -/
theorem LowerDrain.none_left {s : ifaceOn! lm im} {stack : stackOn! lm im} {dev dev' : D}
    {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {changed : Bool} (own : s.stack.own_last = false)
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s.stack now dev = ok (.Nothing, stack, dev'))
    (eased : Eased stack) :
    LowerDrain isIp driver now tcp udp ⟨s, dev, set⟩ changed .Nothing ⟨{ s with stack }, dev', set⟩ changed :=
  .idle (by simp [drainStep, transportsFirst, lowerFrame, own, step]) eased

/-- What a frame of the layers below and the transports' turn keep, the drain keeps. -/
theorem LowerDrain.keeps {Rel : State → State → Prop} (trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (lower : ∀ {a b went}, lowerFrame driver now a = ok (went, b) → Rel a b)
    (between : ∀ {a b went}, betweenFrames isIp driver now tcp udp a = ok (went, b) → Rel a b)
    {s out : State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp driver now tcp udp s before went out changed) : Rel s out := by
  have step {a b : State} {went} (ran : drainStep isIp driver now tcp udp a = ok (went, b)) : Rel a b := by
    obtain ⟨⟨other, mid⟩, gave, ran⟩ := Library.bind_ok_inv ran
    unfold transportsFirst at gave
    split at gave
    · cases other with
      | Nothing => exact trans (between gave) (lower ran)
      | _ => cases Library.ok_inj ran; exact between gave
    · cases Library.ok_inj gave; exact lower ran
  induction run with
  | idle ran | stop ran => exact step ran
  | dropped ran _ _ ih | sent ran _ ih => exact trans (step ran) ih

/-- The drain does not answer that it sent. -/
theorem LowerDrain.not_sent {s out : State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp driver now tcp udp s before went out changed) : went ≠ .Sent := by
  induction run with
  | idle => exact nofun
  | stop _ none_ => exact none_
  | dropped _ _ _ ih | sent _ _ ih => exact ih

/-- One round of the translated loop is one step of the drain. -/
private def drainRound (isIp : Bool) (driver : device.Device D) (now : fictionet_core.Time) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (loop : ifaceOn! lm im → D → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Bool →
      Result (iface.Went × ifaceOn! lm im × D × sockets.SocketSet TM UM TE B G C O UE U P Rows Addr × Bool))
    (s : State) (changed : Bool) := do
  let (went, next) ← drainStep isIp driver now tcp udp s
  match went with
  | .Sent => loop next.ifaceState next.dev next.sockets true
  | .Nothing => do
    let pressed ← tx.Stack.pressed lm.mem im.mem next.ifaceState.stack
    if pressed then loop next.ifaceState next.dev next.sockets changed
    else ok (iface.Went.Nothing, next.ifaceState, next.dev, next.sockets, changed)
  | went => ok (went, next.ifaceState, next.dev, next.sockets, changed)

local macro "drain_round" : tactic => `(tactic| (
  dsimp only [drainRound, drainStep, transportsFirst, betweenFrames, lowerFrame]
  split
  · simp only [bind_tc_eq, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun ⟨other, _, _, _⟩ => ?_)
    cases other <;> simp only [uncurry_apply_pair, bind_tc_eq, Std.bind_assoc, Std.bind_ok]
    refine congrArg (Std.bind _) (funext fun ⟨went, _, _⟩ => ?_)
    cases went <;> simp only [uncurry_apply_pair, Std.bind_ok] <;> rfl
  · simp only [uncurry_apply_pair, bind_tc_eq, Std.bind_assoc, Std.bind_ok]
    refine congrArg (Std.bind _) (funext fun ⟨went, _, _⟩ => ?_)
    cases went <;> simp only [uncurry_apply_pair, Std.bind_ok] <;> rfl))

private theorem lower_drain_unroll (s : State) (changed : Bool) :
    iface.egress.InterfaceOf.lower_drain_loop isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets changed =
      drainRound isIp driver now tcp udp
        (fun face dev set => iface.egress.InterfaceOf.lower_drain_loop isIp lm.mem im.mem driver tcp udp face now dev set)
        s changed := by
  rw [iface.egress.InterfaceOf.lower_drain_loop.eq_def]
  drain_round

theorem lower_drain_of_run {s out : State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp driver now tcp udp s before went out changed) :
    iface.egress.InterfaceOf.lower_drain isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets before =
      ok (went, out.ifaceState, out.dev, out.sockets, changed) := by
  unfold iface.egress.InterfaceOf.lower_drain
  induction run with
  | idle step eased =>
    rw [lower_drain_unroll, drainRound, step, bind_tc_ok]
    exact goes_on_ran.mpr (.inr ⟨eased, rfl⟩)
  | @stop _ _ went _ step none_ some_ =>
    rw [lower_drain_unroll, drainRound, step, bind_tc_ok]
    cases went <;> first | rfl | exact absurd rfl none_ | exact absurd rfl some_
  | dropped step pressed _ ih =>
    rw [lower_drain_unroll, drainRound, step, bind_tc_ok]
    exact goes_on_ran.mpr (.inl ⟨pressed, ih⟩)
  | sent step _ ih => rw [lower_drain_unroll, drainRound, step, bind_tc_ok]; exact ih

theorem lower_drain_to_run {s : State} {before changed : Bool} {went : iface.Went} {face dev set}
    (returned : iface.egress.InterfaceOf.lower_drain isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets before =
      ok (went, face, dev, set, changed)) : LowerDrain isIp driver now tcp udp s before went ⟨face, dev, set⟩ changed := by
  unfold iface.egress.InterfaceOf.lower_drain at returned
  suffices ∀ face dev set changed out,
      iface.egress.InterfaceOf.lower_drain_loop isIp lm.mem im.mem driver tcp udp face now dev set changed = ok out →
      LowerDrain isIp driver now tcp udp ⟨face, dev, set⟩ changed out.1 ⟨out.2.1, out.2.2.1, out.2.2.2.1⟩ out.2.2.2.2 from
    this _ _ _ _ _ returned
  apply iface.egress.InterfaceOf.lower_drain_loop.fixpoint_induct isIp lm.mem im.mem driver tcp udp now
    (motive := fun loop => ∀ face dev set changed out, loop face dev set changed = ok out →
      LowerDrain isIp driver now tcp udp ⟨face, dev, set⟩ changed out.1 ⟨out.2.1, out.2.2.1, out.2.2.2.1⟩ out.2.2.2.2)
  · exact Loop.answers_admissible4 _
  · intro loop ih face dev set changed out ran
    have ran : drainRound isIp driver now tcp udp loop ⟨face, dev, set⟩ changed = ok out := by
      refine Eq.trans ?_ ran
      symm
      drain_round
    obtain ⟨⟨went, next⟩, step, ran⟩ := Library.bind_ok_inv ran
    cases went with
    | Sent => exact .sent step (ih _ _ _ _ _ ran)
    | Nothing =>
      obtain ⟨pressed, ran⟩ | ⟨eased, ran⟩ := goes_on_ran.mp ran
      · exact .dropped step pressed (ih _ _ _ _ _ ran)
      · cases Library.ok_inj ran; exact .idle step eased
    | _ => cases Library.ok_inj ran; exact .stop step nofun nofun

end Poll

end StackGlue
