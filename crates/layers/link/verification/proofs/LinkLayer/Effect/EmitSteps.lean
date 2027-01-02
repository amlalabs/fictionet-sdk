import LinkLayer.Effect.Advance
import LinkLayer.Effect.FrameType

/-! # `Link::emit`, the steps it takes -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {out out' : Slice U8}

/-- No frame of Neighbor Discovery goes at the link's clock. -/
def NdIdle (s : Link M A N O N6 R6 D6 Ow OU) (out : Slice U8) : Prop :=
  s.now ≥ s.due → discovery.Link.write_nd_ready mem s s.now out = ok (false, s, out)

/-- No ARP request goes at the link's clock. -/
def ArpIdle (s : Link M A N O N6 R6 D6 Ow OU) (out : Slice U8) : Prop :=
  s.now ≥ s.arp_due → Link.write_request mem s out = ok (false, s, out)

/-- The frame owed `item`, written over `out` with the link's own address. -/
def OwedWritten (s : Link M A N O N6 R6 D6 Ow OU) (out : Slice U8) : Owed → Slice U8 → Prop
  | .Arp arp, out' => Link.write_arp mem s arp out = ok out'
  | .Nd message, out' => ∃ headed body back written, write_header out message.to s.address IPV6 = ok headed ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) headed { start := HEADER } =
        ok (body, back) ∧ ndwire.write message s.address body = ok written ∧ out' = back written

/-- What goes at the link's clock: the Neighbor Discovery frame that is ready, else an ARP request, else the first frame
owed. -/
inductive EmitSteps (s : Link M A N O N6 R6 D6 Ow OU) (out : Slice U8) :
    Link M A N O N6 R6 D6 Ow OU → Slice U8 → Prop
  | nd {s' : Link M A N O N6 R6 D6 Ow OU} {out' : Slice U8} (due : s.now ≥ s.due)
      (run : discovery.Link.write_nd_ready mem s s.now out = ok (true, s', out')) : EmitSteps s out s' out'
  | arp {s' : Link M A N O N6 R6 D6 Ow OU} {out' : Slice U8} (nd : NdIdle mem s out) (due : s.now ≥ s.arp_due)
      (run : Link.write_request mem s out = ok (true, s', out')) : EmitSteps s out s' out'
  | owed {item : Owed} {s' : Link M A N O N6 R6 D6 Ow OU} {out' : Slice U8}
      (nd : NdIdle mem s out) (arp : ArpIdle mem s out) (some_ : s.owed_len ≠ 0#usize)
      (run : Link.pop_owed mem s 0#usize = ok (item, s')) (written : OwedWritten mem s' out item out') :
      EmitSteps s out s' out'
  | nothing (nd : NdIdle mem s out) (arp : ArpIdle mem s out) (none_ : s.owed_len = 0#usize) : EmitSteps s out s out

/-- What `emit` does once the host asks nothing. -/
private def owedTail (s : Link M A N O N6 R6 D6 Ow OU) (out : Slice U8) :
    Result (Link M A N O N6 R6 D6 Ow OU × Slice U8) :=
  if s.owed_len = 0#usize then ok (s, out) else do
    let (owed, next) ← Link.pop_owed mem s 0#usize
    match owed with
    | Owed.Arp arp => do
      let written ← Link.write_arp mem next arp out
      ok (next, written)
    | Owed.Nd message => do
      let headed ← write_header out message.to next.address IPV6
      let (body, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) headed
        { start := HEADER }
      let written ← ndwire.write message next.address body
      let filled := back written
      ok (next, filled)

/-- What `emit` does once no frame of Neighbor Discovery goes. -/
private def askTail (s : Link M A N O N6 R6 D6 Ow OU) (out : Slice U8) :
    Result (Link M A N O N6 R6 D6 Ow OU × Slice U8) :=
  if s.now ≥ s.arp_due then do
    let (wrote, next, written) ← Link.write_request mem s out
    if wrote then ok (next, written) else owedTail mem next written
  else owedTail mem s out

private theorem owed_steps (nd : NdIdle mem s out) (arp : ArpIdle mem s out) (run : owedTail mem s out = ok (s', out')) :
    EmitSteps mem s out s' out' := by
  unfold owedTail at run
  split at run
  · next none_ => cases Library.ok_inj run; exact .nothing nd arp none_
  · next some_ =>
    obtain ⟨⟨item, _⟩, pop, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases item with
    | Arp _ =>
      obtain ⟨_, written, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .owed nd arp some_ pop written
    | Nd _ =>
      obtain ⟨_, headed, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, body, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, written, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .owed nd arp some_ pop ⟨_, _, _, _, headed, body, written, rfl⟩

private theorem ask_steps (nd : NdIdle mem s out) (run : askTail mem s out = ok (s', out')) : EmitSteps mem s out s' out' := by
  unfold askTail at run
  split at run
  · next due =>
    obtain ⟨⟨_, _, _⟩, write, rest⟩ := Library.bind_ok_inv run
    clear run
    obtain ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ := write_request_framed write
    · cases Library.ok_inj rest; exact .arp nd due write
    · exact owed_steps mem nd (fun _ => write) rest
  · next early => exact owed_steps mem nd (absurd · early) run

theorem emit_steps
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit mem s now out = ok (s', out')) :
    EmitSteps mem (advancedLink s now) out s' out' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at run
  rw [advance_eq, Std.bind_ok] at run
  split at run
  · next due =>
    obtain ⟨⟨_, _, _⟩, write, rest⟩ := Library.bind_ok_inv run
    clear run
    obtain ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ := write_nd_ready_discovery write
    · cases Library.ok_inj rest; exact .nd due write
    · exact ask_steps mem (fun _ => write) rest
  · next early => exact ask_steps mem (absurd · early) run

private theorem owedTail_of {item : Owed} (some_ : s.owed_len ≠ 0#usize)
    (pop : Link.pop_owed mem s 0#usize = ok (item, s')) (written : OwedWritten mem s' out item out') :
    owedTail mem s out = ok (s', out') := by
  unfold owedTail
  rw [ite_eq_right some_, pop, Std.bind_ok]
  cases item with
  | Arp => simp only [Std.uncurry_apply_pair]; rw [written, Std.bind_ok]
  | Nd =>
    obtain ⟨_, _, _, _, headed, body, written, rfl⟩ := written
    simp only [Std.uncurry_apply_pair]
    rw [headed, Std.bind_ok, body, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    rw [written, Std.bind_ok]

private theorem askTail_idle (arp : ArpIdle mem s out) : askTail mem s out = owedTail mem s out := by
  unfold askTail
  split
  · next due => rw [arp due, Std.bind_ok]; rfl
  · rfl

private theorem emit_idle (nd : NdIdle mem (advancedLink s now) out) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit mem s now out = askTail mem (advancedLink s now) out := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
  rw [advance_eq, Std.bind_ok]
  split
  · next due => rw [nd due, Std.bind_ok]; rfl
  · rfl

theorem emit_of_steps (steps : EmitSteps mem (advancedLink s now) out s' out') :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit mem s now out = ok (s', out') := by
  cases steps with
  | nd due run =>
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    rw [advance_eq, Std.bind_ok, ite_eq_left due, run, Std.bind_ok]
    rfl
  | arp nd due run => rw [emit_idle mem nd, askTail, ite_eq_left due, run, Std.bind_ok]; rfl
  | owed nd arp some_ run written => rw [emit_idle mem nd, askTail_idle mem arp, owedTail_of mem some_ run written]
  | nothing nd arp none_ => rw [emit_idle mem nd, askTail_idle mem arp, owedTail, ite_eq_left none_]

end LinkEffect
