import FictionetStack.Groups.Stack_drain_link_up_loop
import CoreProofs.Lemmas.Loop.Admissible
import Library

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem drain_link_up_loop_eq
  (l : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize))
  (i : fictionet_layer_ip.Ip IpArena (Array fictionet_layer_ip.Cidr4 4#usize)
  (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 40940#usize) (Array
  fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 3000#usize) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize)) (b : Bool) (now : Std.U64) (done1 : Bool) :
    Stack.drain_link_up_loop l i b now done1 = (do
  if done1
  then ok (l, i, b)
  else
    let (p, l1) ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        l now
    match p with
    | fictionet_core.layer.Pulled.Up record =>
      let b1 ← link_notice_is_unreachable record
      let (is_done, i1) ← deliver_link_up_notice i now record
      massert is_done
      Stack.drain_link_up_loop l1 i1 (b || b1) now done1
    | fictionet_core.layer.Pulled.Taken =>
      Stack.drain_link_up_loop l1 i b now true
    | fictionet_core.layer.Pulled.Nothing =>
      Stack.drain_link_up_loop l1 i b now true
  ) := by
  exact Stack.drain_link_up_loop.eq_def l i b now done1

/-- The link as `drain_link_up`'s loop holds it. -/
abbrev DrainLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array Std.U32 4#usize)
    (Array fictionet_layer_link.Neighbour 8#usize) (Array fictionet_layer_link.nd.Own 4#usize)
    (Array fictionet_layer_link.nd.Neighbour6 8#usize) (Array fictionet_layer_link.nd.Router6 2#usize)
    (Array fictionet_layer_link.nd.Dest6 8#usize) (Array fictionet_layer_link.Owed 8#usize)
    (Array fictionet_layer_link.OwedUp 32#usize)

/-- IP as `drain_link_up`'s loop holds it. -/
abbrev DrainIp :=
  fictionet_layer_ip.Ip IpArena (Array fictionet_layer_ip.Cidr4 4#usize)
    (Array fictionet_layer_ip.Cidr6 4#usize) (Array fictionet_layer_ip.routes.Route4 8#usize)
    (Array fictionet_layer_ip.routes.Route6 8#usize) (Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Array Std.U8 40940#usize) (Array fictionet_layer_ip.icmp.Message 2#usize)
    (Array Std.U8 3000#usize) (Array fictionet_layer_ip.PathMtu4 61#usize)
    (Array fictionet_layer_ip.Pmtu6 61#usize)

/-- **A run of `drain_link_up`'s loop** at `now`, from the link `l`, IP `i`
and the link-failure flag `b`, to what it answers: a pull that hands
nothing up stops it; a pull that hands a notice up gives it to IP, which
answers `Done`, and the loop goes on. -/
inductive DrainRun (now : Std.U64) : DrainLink → DrainIp → Bool → DrainLink × DrainIp × Bool → Prop
  /-- The link handed nothing up (`Taken` or `Nothing`): the loop ends. -/
  | stop {l l₁ : DrainLink} {i : DrainIp} {b : Bool}
      {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice Std.U8))}
      (pull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        l now = ok (p, l₁))
      (none : ∀ x, p ≠ .Up x) :
      DrainRun now l i b (l₁, i, b)
  /-- The link handed a notice up and IP answered `Done`. -/
  | up {l l₁ : DrainLink} {i i₁ : DrainIp} {b b₁ : Bool} {r : DrainLink × DrainIp × Bool}
      {x : fictionet_interface_packets.ToIp (Slice Std.U8)}
      (pull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        l now = ok (.Up x, l₁))
      (unreachable : link_notice_is_unreachable x = ok b₁)
      (done : deliver_link_up_notice i now x = ok (true, i₁))
      (rest : DrainRun now l₁ i₁ (b || b₁) r) :
      DrainRun now l i b r

private theorem drain_link_up_loop_done (l : DrainLink) (i : DrainIp) (b : Bool) (now : Std.U64) :
    Stack.drain_link_up_loop l i b now true = ok (l, i, b) := by
  rw [drain_link_up_loop_eq]
  rfl

/-- **The loop's run, both ways.** -/
theorem drain_link_up_loop_iff (l : DrainLink) (i : DrainIp) (b : Bool) (now : Std.U64)
    (r : DrainLink × DrainIp × Bool) :
    Stack.drain_link_up_loop l i b now false = ok r ↔ DrainRun now l i b r := by
  constructor
  · suffices key : ∀ (l : DrainLink) (i : DrainIp) (b : Bool) (done : Bool)
        (r : DrainLink × DrainIp × Bool), Stack.drain_link_up_loop l i b now done = ok r →
        (done = true → r = (l, i, b)) ∧ (done = false → DrainRun now l i b r) from
      fun h => (key l i b false r h).2 rfl
    apply Stack.drain_link_up_loop.fixpoint_induct
      (motive := fun f => ∀ (l : DrainLink) (i : DrainIp) (b : Bool) (done : Bool)
        (r : DrainLink × DrainIp × Bool), f l i b done = ok r →
        (done = true → r = (l, i, b)) ∧ (done = false → DrainRun now l i b r))
    · exact Loop.answers_admissible4 (fun (l : DrainLink) (i : DrainIp) (b : Bool)
        (done : Bool) (r : DrainLink × DrainIp × Bool) =>
        (done = true → r = (l, i, b)) ∧ (done = false → DrainRun now l i b r))
    · intro f ih l i b done r h
      dsimp only at h
      cases done with
      | true =>
        simp only [↓reduceIte] at h
        exact ⟨fun _ => (Library.ok_inj h).symm, fun e => Bool.noConfusion e⟩
      | false =>
        refine ⟨fun e => Bool.noConfusion e, fun _ => ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨p, l1⟩, hpull, h⟩ := Library.bind_ok_inv h
        cases p with
        | Up x =>
          obtain ⟨b1, hb1, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨isDone, i1⟩, hdone, h⟩ := Library.bind_ok_inv h
          cases isDone with
          | false => simp [massert] at h
          | true =>
            have h' : f l1 i1 (b || b1) false = ok r := by simpa [massert] using h
            exact .up hpull hb1 hdone ((ih l1 i1 (b || b1) false r h').2 rfl)
        | Taken =>
          have e := (ih l1 i b true r h).1 rfl
          subst e
          exact .stop hpull (fun x hx => by cases hx)
        | Nothing =>
          have e := (ih l1 i b true r h).1 rfl
          subst e
          exact .stop hpull (fun x hx => by cases hx)
  · intro run
    induction run with
    | @stop l l₁ i b p pull none =>
      rw [drain_link_up_loop_eq]
      cases p with
      | Up x => exact absurd rfl (none x)
      | Taken => simp [pull, drain_link_up_loop_done]
      | Nothing => simp [pull, drain_link_up_loop_done]
    | @up l l₁ i i₁ b b₁ r x pull unreachable done rest ih =>
      rw [drain_link_up_loop_eq]
      simpa [pull, unreachable, done, massert] using ih

end StackEffect
