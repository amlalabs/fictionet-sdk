import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Top.Glue.PollNetTraceReached
import LinkLayer.Effect.ReceiveLimit.EgressPrepare
import LinkLayer.Effect.ReceiveLimit.EgressEmit
import LinkLayer.Effect.ReceiveLimit.EgressHeader
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressWantRetry
import LinkLayer.Effect.ReceiveLimit.EgressWrap
import LinkLayer.Effect.ReceiveLimit.EgressWake
import LinkLayer.Effect.ReceiveLimit.TakesKnown

/-! # A lower step does not read the receive limit

Each native function under `lower_step` gives, with any receive limit, the result it
gives without it, and the stack it returns has the limit it came with. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkMarkFree LinkLayerState

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll.LowerLimit

open LinkReceiveLimit

variable {im : IpMemory}

/-- The stack `s` with the receive limit `d` on its link. -/
def limited (d : Usize) (s : stackOn! lm im) : stackOn! lm im := { s with link := withLimit d s.link }

def putFst {α : Type} (d : Usize) (r : stackOn! lm im × α) : stackOn! lm im × α := (limited d r.1, r.2)
def putSnd {α : Type} (d : Usize) (r : α × stackOn! lm im) : α × stackOn! lm im := (r.1, limited d r.2)
def putMid {α β : Type} (d : Usize) (r : α × stackOn! lm im × β) : α × stackOn! lm im × β := (r.1, limited d r.2.1, r.2.2)

local notation "Mem" => lm.mem

/-- A call that gives the same answer with any limit, compared with its own run. -/
private theorem same_run {β : Type} {put : Usize → β → β} {call callN : lm.State → Result β}
    (over : ∀ d e answer, put d (put e answer) = put d answer)
    (free : ∀ (s : lm.State) (d : Usize), call (withLimit d s) = (callN (withLimit 0#usize s) >>= fun r => ok (put d r)))
    (s : lm.State) (d : Usize) : call (withLimit d s) = (call s >>= fun r => ok (put d r)) := by
  have own := free s s.receive_limit
  rw [show withLimit s.receive_limit s = s from rfl] at own
  rw [free s d, own]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok, over]

section Link

open fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal

theorem prepare_free (s : lm.State) (d : Usize) (now : U64) :
    prepare Mem (withLimit d s) now = (prepare Mem s now >>= fun r => ok (limitSnd d r)) :=
  same_run (call := fun s => prepare Mem s now) (callN := fun s => prepareN Mem s now) (by intros; rfl)
    (by rintro ⟨⟩ d; exact prepare_limit ..) s d

theorem emit_free (s : lm.State) (d : Usize) (now : U64) (out : Slice U8) :
    emit Mem (withLimit d s) now out = (emit Mem s now out >>= fun r => ok (limitFst d r)) :=
  same_run (call := fun s => emit Mem s now out) (callN := fun s => emitN Mem s now out) (by intros; rfl)
    (by rintro ⟨⟩ d; exact emit_limit ..) s d

theorem header_free (s : lm.State) (d : Usize) (request : fictionet_interface_packets.Frame U32) :
    header Mem (withLimit d s) request = (header Mem s request >>= fun r => ok (limitSnd d r)) :=
  same_run (call := fun s => header Mem s request) (callN := fun s => headerN Mem s request) (by intros; rfl)
    (by rintro ⟨⟩ d; exact header_limit ..) s d

theorem want_retry_free (s : lm.State) (d : Usize) (now : U64) (request : fictionet_interface_packets.Frame U32) :
    want_retry Mem (withLimit d s) now request = (want_retry Mem s now request >>= fun r => ok (limitSnd d r)) :=
  same_run (call := fun s => want_retry Mem s now request) (callN := fun s => wantRetryN Mem s now request)
    (by intros; rfl) (by rintro ⟨⟩ d; exact wantRetry_limit ..) s d

theorem wrap_free (s : lm.State) (d : Usize) (now : U64) (request : fictionet_interface_packets.Frame U32)
    (out : Slice U8) :
    wrap Mem (withLimit d s) now request out = (wrap Mem s now request out >>= fun r => ok (limitFst d r)) :=
  same_run (call := fun s => wrap Mem s now request out) (callN := fun s => wrapN Mem s now request out)
    (by intros; rfl) (by rintro ⟨⟩ d; exact wrap_limit ..) s d

theorem wake_free (s : lm.State) (d : Usize) : wake Mem (withLimit d s) = wake Mem s := wake_same Mem s d

theorem takes_known_free (s : lm.State) (d : Usize) (hop : fictionet_core.addresses.Address) :
    fictionet_layer_link.Link.takes_known Mem (withLimit d s) hop = fictionet_layer_link.Link.takes_known Mem s hop :=
  takes_known_same Mem s d hop

theorem advance_free (s : lm.State) (d : Usize) (now : U64) :
    fictionet_layer_link.Link.advance Mem (withLimit d s) now =
      (fictionet_layer_link.Link.advance Mem s now >>= fun r => ok (withLimit d r)) := by
  rw [LinkEffect.advance_eq, LinkEffect.advance_eq, bind_tc_eq, Std.bind_ok]
  rfl

end Link

/-- Stated on the fields, so that each rewrites the call in any body. -/
theorem sync_link_due_free (a b c e : U64) (f : U32 × U128)
    (g : fictionet_layer_udp.memory.Addresses (Std.Array U32 4#usize) (Std.Array U128 4#usize)) (h : Usize × Usize)
    (link : lm.State) (ip : StackDriven.IpState im) (turn : layer.Turn) (lookups : Lookups)
    (d : Usize) :
    Stack.sync_link_due lm.mem im.mem (Stack.mk a b c e f g h (withLimit d link) ip turn lookups) =
      (Stack.sync_link_due lm.mem im.mem (Stack.mk a b c e f g h link ip turn lookups) >>= fun r => ok (limited d r)) := by
  unfold Stack.sync_link_due
  by_cases due : link.due < link.arp_due <;>
    simp only [due, ↓reduceIte, bind_tc_eq, Std.bind_ok, limited, withLimit]

theorem puts_off_free (a b c e : U64) (f : U32 × U128)
    (g : fictionet_layer_udp.memory.Addresses (Std.Array U32 4#usize) (Std.Array U128 4#usize)) (h : Usize × Usize)
    (link : lm.State) (ip : StackDriven.IpState im) (turn : layer.Turn) (lookups : Lookups)
    (request : fictionet_interface_packets.Frame U32) (d : Usize) :
    tx.Stack.puts_off lm.mem im.mem (Stack.mk a b c e f g h (withLimit d link) ip turn lookups) request =
      (tx.Stack.puts_off lm.mem im.mem (Stack.mk a b c e f g h link ip turn lookups) request >>= fun r => ok (putSnd d r)) := by
  rw [StackEffect.Tx.puts_off_eq, StackEffect.Tx.puts_off_eq, takes_known_free]
  split
  · simp only [bind_tc_eq, Std.bind_ok]; rfl
  · simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
    refine bind_congr' fun known => ?_
    cases known <;> rfl

local macro "limit_out" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [$ls,*, limited, putFst, putSnd, putMid, limitSnd, limitFst, prepare_free, emit_free, header_free,
    want_retry_free, wrap_free, wake_free, advance_free, sync_link_due_free, puts_off_free, bind_tc_eq, Std.bind_assoc,
    Std.bind_ok, uncurry_eta])

local macro "lower_free" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  limit_out [$ls,*]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_); try limit_out [$ls,*])
    | (split <;> (try simp only [*]) <;> try limit_out [$ls,*]))))

theorem prepare_link_free (s : stackOn! lm im) (d : Usize) :
    tx.Stack.prepare_link lm.mem im.mem (limited d s) = (tx.Stack.prepare_link lm.mem im.mem s >>= fun r => ok (putSnd d r)) := by
  unfold tx.Stack.prepare_link
  lower_free [Std.bind_ok]

theorem prepare_ip_free (s : stackOn! lm im) (d : Usize) :
    tx.Stack.prepare_ip lm.mem im.mem (limited d s) = (tx.Stack.prepare_ip lm.mem im.mem s >>= fun r => ok (putSnd d r)) := by
  unfold tx.Stack.prepare_ip
  lower_free [Std.bind_ok]

theorem emit_link_free (s : stackOn! lm im) (d : Usize) (plan : tx.LinkPlan) (out : Slice U8) :
    tx.Stack.emit_link lm.mem im.mem (limited d s) plan out = (tx.Stack.emit_link lm.mem im.mem s plan out >>= fun r => ok (putFst d r)) := by
  unfold tx.Stack.emit_link
  lower_free [Std.bind_ok]

theorem emit_ip_free (s : stackOn! lm im) (d : Usize) (plan : tx.IpOnlyPlan) (out : Slice U8) :
    tx.Stack.emit_ip lm.mem im.mem (limited d s) plan out = (tx.Stack.emit_ip lm.mem im.mem s plan out >>= fun r => ok (putFst d r)) := by
  unfold tx.Stack.emit_ip
  lower_free [Std.bind_ok]

local macro "leaf" : tactic => `(tactic| first
  | rfl
  | (dsimp only; rw [Std.bind_ok]; done)
  | (dsimp only; rw [Std.bind_ok]; rfl))

theorem prepare_lower_ip_free (s : stackOn! lm im) (d : Usize) :
    tx.Stack.prepare_lower_ip lm.mem im.mem (limited d s) = (tx.Stack.prepare_lower_ip lm.mem im.mem s >>= fun r => ok (putSnd d r)) := by
  unfold tx.Stack.prepare_lower_ip
  rw [prepare_ip_free]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun ⟨offer, s1⟩ => ?_
  simp only [putSnd, Std.uncurry_apply_pair]
  cases offer with
  | none => leaf
  | some step =>
    cases step with
    | Emit plan => leaf
    | DrainLink retry =>
      dsimp only
      rw [prepare_link_free]
      simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
      refine bind_congr' fun ⟨next, s2⟩ => ?_
      simp only [putSnd, Std.uncurry_apply_pair]
      cases retry with
      | none => cases next <;> simp only [Std.bind_ok]
      | some choice =>
        cases next <;> cases choice
        all_goals simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte, Bool.false_eq_true, Std.bind_ok,
          limited, wake_free, Std.bind_assoc, Std.uncurry_apply_pair]
        leaf

theorem prepare_lower_link_free (s : stackOn! lm im) (d : Usize) :
    tx.Stack.prepare_lower_link lm.mem im.mem (limited d s) = (tx.Stack.prepare_lower_link lm.mem im.mem s >>= fun r => ok (putSnd d r)) := by
  unfold tx.Stack.prepare_lower_link
  rw [prepare_link_free]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun ⟨next, s1⟩ => ?_
  simp only [putSnd, Std.uncurry_apply_pair]
  cases next with
  | some plan => leaf
  | none =>
    change (tx.Stack.needs_ip_drain lm.mem im.mem s1 >>= _) = _
    dsimp only
    simp only [bind_tc_eq, Std.bind_assoc]
    refine bind_congr' fun drain => ?_
    cases drain with
    | true => exact prepare_lower_ip_free s1 d
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, Std.bind_ok]
      exact bind_congr' fun _ => by leaf

theorem prepare_lower_free (s : stackOn! lm im) (d : Usize) :
    tx.Stack.prepare_lower lm.mem im.mem (limited d s) = (tx.Stack.prepare_lower lm.mem im.mem s >>= fun r => ok (putSnd d r)) := by
  unfold tx.Stack.prepare_lower
  change (tx.Stack.needs_link_drain lm.mem im.mem s >>= _) = _
  simp only [bind_tc_eq, Std.bind_assoc]
  refine bind_congr' fun drainLink => ?_
  cases drainLink with
  | true => exact prepare_lower_link_free s d
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, limited, advance_free, Std.bind_assoc, Std.bind_ok, bind_tc_eq]
    refine bind_congr' fun link => ?_
    change (tx.Stack.needs_ip_drain lm.mem im.mem { s with link } >>= _) = _
    simp only [bind_tc_eq]
    refine bind_congr' fun drainIp => ?_
    cases drainIp with
    | true => exact prepare_lower_ip_free { s with link } d
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, Std.bind_ok]
      exact bind_congr' fun _ => by leaf

theorem emit_lower_free (s : stackOn! lm im) (d : Usize) (step : tx.LowerStep) (out : Slice U8) :
    tx.Stack.emit_lower lm.mem im.mem (limited d s) step out = (tx.Stack.emit_lower lm.mem im.mem s step out >>= fun r => ok (putFst d r)) := by
  cases step with
  | Link plan => exact emit_link_free s d plan out
  | Ip plan => exact emit_ip_free s d plan out

theorem lower_step_free {D : Type} (driver : device.Device D) (s : stackOn! lm im) (d : Usize) (now : fictionet_core.Time) (dev : D) :
    iface.egress.InterfaceOf.lower_step lm.mem im.mem driver (limited d s) now dev =
      (iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev >>= fun r => ok (putMid d r)) := by
  unfold iface.egress.InterfaceOf.lower_step
  rw [prepare_lower_free]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun ⟨offer, s1⟩ => ?_
  simp only [putSnd, Std.uncurry_apply_pair]
  cases offer with
  | none => leaf
  | some step =>
    dsimp only
    unfold iface.egress.InterfaceOf.lower_send
    simp only [Std.bind_assoc]
    refine bind_congr' fun len => bind_congr' fun ⟨lent, back⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    cases lent with
    | none => leaf
    | some buffer =>
      dsimp only
      rw [emit_lower_free]
      simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
      refine bind_congr' fun ⟨s2, bytes⟩ => ?_
      simp only [putFst, Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
      exact bind_congr' fun _ => by leaf

end StackGlue.Poll.LowerLimit

namespace StackGlue.Poll

/-- A native lower step, on the stack with no receive limit. The limit stays. -/
theorem lower_step_unlimited {im : IpMemory} {D : Type} {driver : device.Device D} {s out : stackOn! lm im}
    {now : fictionet_core.Time} {dev dev' : D} {went : iface.Went}
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, out, dev')) :
    iface.egress.InterfaceOf.lower_step lm.mem im.mem driver (unlimitedStack s) now dev = ok (went, unlimitedStack out, dev') ∧
      out.link.receive_limit = s.link.receive_limit := by
  have free := LowerLimit.lower_step_free driver s
  constructor
  · have same := free core.num.Usize.MAX now dev
    rw [run, bind_tc_eq, Std.bind_ok] at same
    exact same
  · have same := free s.link.receive_limit now dev
    rw [show LowerLimit.limited s.link.receive_limit s = s from rfl, run, bind_tc_eq, Std.bind_ok] at same
    have stack : out = LowerLimit.limited s.link.receive_limit out := congrArg (fun r => r.2.1) (Library.ok_inj same)
    rw [stack]
    rfl

#print axioms lower_step_unlimited

end StackGlue.Poll
