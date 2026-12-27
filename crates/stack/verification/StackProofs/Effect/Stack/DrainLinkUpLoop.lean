import FictionetStack.Groups.Upper
import FictionetStack.Groups.Stack_poll_maintenance_now
import FictionetStack.Groups.deliver_link_up_notice
import FictionetStack.Groups.next_config_gen
import CoreProofs.Lemmas.Loop.Admissible
import Library
import StackProofs.Lemmas.StackMemory
import FictionetStack.Groups.Stack_drain_link_up_loop
import FictionetStack.Groups.Stack_pull

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- The link as `drain_link_up`'s loop holds it. -/
abbrev DrainLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array Std.U32 4#usize)
    (Array fictionet_layer_link.Neighbour 8#usize) (Array fictionet_layer_link.nd.Own 4#usize)
    (Array fictionet_layer_link.nd.Neighbour6 8#usize) (Array fictionet_layer_link.nd.Router6 2#usize)
    (Array fictionet_layer_link.nd.Dest6 8#usize) (Array fictionet_layer_link.Owed 8#usize)
    (Array fictionet_layer_link.OwedUp 32#usize)

/-- IP as `drain_link_up`'s loop holds it. -/
abbrev DrainIp (R MB : Usize) := StackIp R MB

/-- The link's pull as the stack calls it. -/
abbrev linkPull :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

abbrev takeResolutionFailure :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
    (stackMem R MB)

theorem drain_link_up_loop_eq {U : Type} (UpperInst : Upper U)
    (l : DrainLink) (i : StackIp R MB) (upper : U) (now : Std.U64) (done1 : Bool) :
    Stack.drain_link_up_loop UpperInst l i upper now done1 = (do
  if done1
  then ok (l, i, upper)
  else
    let (p, l1) ← linkPull l now
    match p with
    | fictionet_core.layer.Pulled.Up record =>
      let (taken, i1) ← deliver_link_up_notice i now record
      massert taken
      let (failure, i2) ← takeResolutionFailure i1
      let upper1 ← match failure with
        | none => ok upper
        | some resolution => UpperInst.failed_v6 upper now resolution
      let upper2 ← UpperInst.unblocked upper1
      Stack.drain_link_up_loop UpperInst l1 i2 upper2 now done1
    | fictionet_core.layer.Pulled.Taken =>
      let upper1 ← UpperInst.unblocked upper
      Stack.drain_link_up_loop UpperInst l1 i upper1 now done1
    | fictionet_core.layer.Pulled.Nothing =>
      Stack.drain_link_up_loop UpperInst l1 i upper now true
  ) := by
  exact Stack.drain_link_up_loop.eq_def UpperInst l i upper now done1

/-- Once IP takes a notice, the drain reads its pending resolution failure,
delivers it, then unblocks the resulting transport state. -/
theorem drain_link_up_loop_after_notice {U : Type} (upperInst : Upper U)
    (l l' : DrainLink) (ip ip' : StackIp R MB) (upper : U) (now : U64)
    (record : fictionet_interface_packets.ToIp (Slice U8))
    (pulled : linkPull l now = ok (.Up record, l'))
    (accepted : deliver_link_up_notice ip now record = ok (true, ip')) :
    Stack.drain_link_up_loop upperInst l ip upper now false = (do
      let (failure, nextIp) ← takeResolutionFailure ip'
      let informed ← match failure with
        | none => ok upper
        | some hop => upperInst.failed_v6 upper now hop
      let ready ← upperInst.unblocked informed
      Stack.drain_link_up_loop upperInst l' nextIp ready now false) := by
  conv_lhs => rw [drain_link_up_loop_eq]
  simp [pulled, accepted, massert]

/-- A pull that hands a notice up, which IP takes, and the upper layer told
of any resolution failure before unblocking, is one step of the drain. -/
theorem drain_link_up_loop_step_up_notice {U : Type} (UpperInst : Upper U)
    (l l1 : DrainLink) (ip ip1 ip2 : StackIp R MB) (upper reported upper1 : U)
    (now : U64) (failure : Option U128) (rec : fictionet_interface_packets.ToIp (Slice U8))
    (hpull : linkPull l now = ok (.Up rec, l1))
    (receipt : deliver_link_up_notice ip now rec = ok (true, ip1))
    (read : takeResolutionFailure ip1 = ok (failure, ip2))
    (handed : (match (generalizing := false) failure with
      | none => ok upper
      | some resolution => UpperInst.failed_v6 upper now resolution) = ok reported)
    (told : UpperInst.unblocked reported = ok upper1) :
    Stack.drain_link_up_loop UpperInst l ip upper now false =
      Stack.drain_link_up_loop UpperInst l1 ip2 upper1 now false := by
  rw [drain_link_up_loop_after_notice UpperInst l l1 ip ip1 upper now rec hpull receipt]
  simp [read, handed, told]

/-- **A run of `drain_link_up`'s loop** at `now`, from the link `l`, IP `i`
and the upper layer `u`, to what it answers: a pull that hands nothing up
stops it; a pull that hands a notice up gives it to IP, which takes it,
and then tells the upper layer the lower one moved; a pull that took
nothing but made progress tells the upper layer too, and the loop goes on. -/
inductive DrainRun {U : Type} (UpperInst : Upper U) (now : Std.U64) :
    DrainLink → (DrainIp R MB) → U → DrainLink × (DrainIp R MB) × U → Prop
  /-- The link handed nothing up: the loop ends. -/
  | stop {l l₁ : DrainLink} {i : (DrainIp R MB)} {u : U}
      (pull : linkPull l now = ok (.Nothing, l₁)) :
      DrainRun UpperInst now l i u (l₁, i, u)
  /-- The link handed a notice up, IP took it, and the upper layer was told. -/
  | up {l l₁ : DrainLink} {i i₁ i₂ : DrainIp R MB} {u u₁ u₂ : U}
      {r : DrainLink × DrainIp R MB × U} {failure : Option U128}
      {x : fictionet_interface_packets.ToIp (Slice Std.U8)}
      (pull : linkPull l now = ok (.Up x, l₁))
      (done : deliver_link_up_notice i now x = ok (true, i₁))
      (read : takeResolutionFailure i₁ = ok (failure, i₂))
      (handed : (match (generalizing := false) failure with
        | none => ok u
        | some resolution => UpperInst.failed_v6 u now resolution) = ok u₁)
      (told : UpperInst.unblocked u₁ = ok u₂)
      (rest : DrainRun UpperInst now l₁ i₂ u₂ r) :
      DrainRun UpperInst now l i u r
  /-- The link took a step with nothing to hand up, and the upper layer was told. -/
  | taken {l l₁ : DrainLink} {i : (DrainIp R MB)} {u u₁ : U} {r : DrainLink × (DrainIp R MB) × U}
      (pull : linkPull l now = ok (.Taken, l₁))
      (told : UpperInst.unblocked u = ok u₁)
      (rest : DrainRun UpperInst now l₁ i u₁ r) :
      DrainRun UpperInst now l i u r

private theorem drain_link_up_loop_done {U : Type} (UpperInst : Upper U)
    (l : DrainLink) (i : (DrainIp R MB)) (u : U) (now : Std.U64) :
    Stack.drain_link_up_loop UpperInst l i u now true = ok (l, i, u) := by
  rw [drain_link_up_loop_eq]
  rfl

/-- **The loop's run, both ways.** -/
theorem drain_link_up_loop_iff {U : Type} (UpperInst : Upper U)
    (l : DrainLink) (i : (DrainIp R MB)) (u : U) (now : Std.U64)
    (r : DrainLink × (DrainIp R MB) × U) :
    Stack.drain_link_up_loop UpperInst l i u now false = ok r ↔ DrainRun UpperInst now l i u r := by
  constructor
  · suffices key : ∀ (l : DrainLink) (i : (DrainIp R MB)) (u : U) (done : Bool)
        (r : DrainLink × (DrainIp R MB) × U),
        Stack.drain_link_up_loop UpperInst l i u now done = ok r →
        (done = true → r = (l, i, u)) ∧ (done = false → DrainRun UpperInst now l i u r) from
      fun h => (key l i u false r h).2 rfl
    apply Stack.drain_link_up_loop.fixpoint_induct
      (motive := fun f => ∀ (l : DrainLink) (i : (DrainIp R MB)) (u : U) (done : Bool)
        (r : DrainLink × (DrainIp R MB) × U), f l i u done = ok r →
        (done = true → r = (l, i, u)) ∧ (done = false → DrainRun UpperInst now l i u r))
    · exact Loop.answers_admissible4 (fun (l : DrainLink) (i : (DrainIp R MB)) (u : U)
        (done : Bool) (r : DrainLink × (DrainIp R MB) × U) =>
        (done = true → r = (l, i, u)) ∧ (done = false → DrainRun UpperInst now l i u r))
    · intro f ih l i u done r h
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
          obtain ⟨⟨isDone, i1⟩, hdone, h⟩ := Library.bind_ok_inv h
          cases isDone with
          | false => simp [massert] at h
          | true =>
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨⟨failure, i2⟩, read, h⟩ := Library.bind_ok_inv h
            obtain ⟨u1, handed, h⟩ := Library.bind_ok_inv h
            obtain ⟨u2, told, h⟩ := Library.bind_ok_inv h
            exact .up hpull hdone read handed told ((ih l1 i2 u2 false r h).2 rfl)
        | Taken =>
          obtain ⟨u1, hu1, h⟩ := Library.bind_ok_inv h
          exact .taken hpull hu1 ((ih l1 i u1 false r h).2 rfl)
        | Nothing =>
          have e := (ih l1 i u true r h).1 rfl
          subst e
          exact .stop hpull
  · intro run
    induction run with
    | @stop l l₁ i u pull =>
      rw [drain_link_up_loop_eq]
      simp [pull, drain_link_up_loop_done]
    | @up l l₁ i i₁ i₂ u u₁ u₂ r failure x pull done read handed told rest ih =>
      rw [drain_link_up_loop_eq]
      cases failure <;> simpa [pull, done, read, handed, told, massert] using ih
    | @taken l l₁ i u u₁ r pull told rest ih =>
      rw [drain_link_up_loop_eq]
      simpa [pull, told] using ih

end StackEffect
