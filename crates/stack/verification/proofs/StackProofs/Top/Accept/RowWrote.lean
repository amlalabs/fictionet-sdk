import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Accept.StepsWrote
import StackProofs.Top.Glue.PollNetTraceStepRowAt
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # The row of a call that wrote a frame

Each step of a call writes one frame at most. So a frame of the call is that of one row, and the rows before it wrote the frames
before it (`CallRan.row_wrote`). Such a call is a poll (`CallRan.is_poll`). At its steps
the interface has the program's routes (`CallRan.routes_kept`), and the stack has the time of the call (`CallRan.now_at`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

private theorem flat_split {α β γ : Type} {f : α → List β} {R : β → γ → Prop} {l : List α} (most : ∀ a ∈ l, (f a).length ≤ 1)
    {before after : List γ} {c : γ} (all : List.Forall₂ R (l.flatMap f) (before ++ c :: after)) :
    ∃ a x b y, l = a ++ x :: b ∧ f x = [y] ∧ R y c ∧ List.Forall₂ R (a.flatMap f) before := by
  induction l generalizing before with
  | nil => cases before <;> cases all
  | cons x rest ih =>
    rw [List.flatMap_cons] at all
    match is : f x with
    | [] =>
      rw [is, List.nil_append] at all
      obtain ⟨a, x', b, y, rfl, one, rel, first⟩ := ih (fun a inside => most a (.tail _ inside)) all
      exact ⟨x :: a, x', b, y, rfl, one, rel, by rwa [List.flatMap_cons, is, List.nil_append]⟩
    | [y] =>
      rw [is, List.singleton_append] at all
      cases before with
      | nil => cases all with | cons rel _ => exact ⟨[], x, rest, y, rfl, is, rel, .nil⟩
      | cons w before =>
        cases all with
        | cons one all =>
          obtain ⟨a, x', b, y', rfl, here, rel, first⟩ := ih (fun a inside => most a (.tail _ inside)) all
          exact ⟨x :: a, x', b, y', rfl, here, rel, by rw [List.flatMap_cons, is, List.singleton_append]; exact .cons one first⟩
    | _ :: _ :: _ => have := most x (.head _); rw [is] at this; simp at this

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- A call that writes a frame is a poll. -/
theorem CallRan.is_poll (c : CallRan o s n call m next seen entries calls items g r step) (writes : step.wrote ≠ []) :
    call.isPoll = true := by
  cases call <;> first
    | rfl
    | rw [(run_lists (rx := []) (tx := []) c.ordered c.ran c.ordered.valid.device).2] at writes; simp at writes

/-- At each step of a poll that can write, the interface keeps the routes of the program. -/
theorem CallRan.routes_kept (c : CallRan o s n call m next seen entries calls items g r step) (polls : call.isPoll = true)
    {turn : p.TransportTurn} (starts : TurnStarts after.ifaceState turn) : turn.iface.cx.given_routes.list = g.routes := by
  rw [show turn.iface.cx = after.ifaceState.cx from congrArg (·.1) starts.apart, (PublicCall.given_after call).2,
    ← c.stood.with_.settings.given.routes]
  cases call <;> first | rfl | cases polls

/-- At each step of a poll that can write, the stack has the time of the call. -/
theorem CallRan.now_at (c : CallRan o s n call m next seen entries calls items g r step) {turn : p.TransportTurn}
    (starts : TurnStarts after.ifaceState turn) {dev : p.D} {at_ : PublicModel p}
    (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ at_) :
    turn.iface.stack.last_now.val = step.now.toNat / 1000 ∧ step.now.toNat / 1000 < U64.max - 1 := by
  obtain ⟨_, clocked, now, -⟩ := c.ran.shown.device
  obtain rfl : after.ifaceState.now = _ := Library.ok_inj clocked
  have ticks := StackAcceptJoin.last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead
  rw [show turn.iface.now = after.ifaceState.now from congrArg (·.2.2) starts.apart, ← now] at ticks
  have soon : step.now.toNat / 1000 < U64.max - 1 := by rw [now]; scalar_tac
  rw [msOf, Nat.min_eq_left soon.le] at ticks
  exact ⟨ticks, soon⟩

/-- **The row that wrote a frame of a call**, with the rows before it and the frames `sent` that these wrote. -/
theorem CallRan.row_wrote (c : CallRan o s n call m next seen entries calls items g r step) {sent : List (List U8)}
    {frame : List U8} {later : List (List U8)} (wrote : step.wrote = sent ++ frame :: later) :
    ∃ (rows a : List (PublicStepRow p)) (row : PublicStepRow p) (b : List (PublicStepRow p)) (now : time.Instant)
      (by_ : IpCallAt p.ip) (write : DeviceTransmitFrame p.D), call.IpSteps (rows.map (·.step)) ∧
        PublicStepRows p rows m seen next ∧ rows = a ++ row :: b ∧ WroteBy p now (row.step.kind, by_) write ∧
        write.operation.emitted.val = frame ∧ List.Forall₂ (WroteFrame p) (stepsWriting (a.map (·.step))) sent := by
  obtain ⟨rows, listed, steps⟩ := c.ordered.valid.ipSteps
  obtain ⟨_, _, _, _, walk⟩ := PublicCall.walked call listed
  have went := steps_wrote listed c.ran
  rw [wrote, stepsWriting, List.flatMap_map] at went
  obtain ⟨a, row, b, by_, rfl, one, ⟨now, write, by_wrote, is⟩, first⟩ := flat_split (fun row inside => by
    simpa [ipCallsFraming] using (List.length_filter_le ..).trans (walk.1.single row.step (List.mem_map_of_mem inside))) went
  obtain ⟨by_, -, rfl⟩ := List.mem_map.mp (one ▸ List.mem_singleton.mpr rfl : by_ ∈ _)
  exact ⟨_, a, row, b, now, by_, write, listed, steps.models, rfl, by_wrote, is, by rwa [stepsWriting, List.flatMap_map]⟩

#print axioms CallRan.row_wrote

end StackAccept
