import StackProofs.Effect.Tx.PrepareIp
import LinkLayer.Top.SendAnyLimit
import StackProofs.Top.Glue.PollNetTraceReached

/-! # A lower step does not read the receive limit

Each native function under `lower_step` gives, with any receive limit, the result it
gives without it, and the stack it returns has the limit it came with. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

open LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll.LowerLimit

variable {im : IpMemory}

/-- The stack `s` with the receive limit `d` on its link. -/
def limited (d : Usize) (s : stackOn! lm im) : stackOn! lm im := { s with link := LinkLayerTop.limited d s.link }

def putFst {α : Type} (d : Usize) (r : stackOn! lm im × α) : stackOn! lm im × α := (limited d r.1, r.2)
def putSnd {α : Type} (d : Usize) (r : α × stackOn! lm im) : α × stackOn! lm im := (r.1, limited d r.2)
def putMid {α β : Type} (d : Usize) (r : α × stackOn! lm im × β) : α × stackOn! lm im × β := (r.1, limited d r.2.1, r.2.2)

/-- Stated on the fields, so that each rewrites the call in any body. -/
theorem sync_link_due_free (a b c e : U64) (f : U32 × U128)
    (g : fictionet_layer_udp.memory.Addresses (Std.Array U32 4#usize) (Std.Array U128 4#usize)) (h : Usize × Usize)
    (link : lm.State) (ip : StackDriven.IpState im) (turn : layer.Turn) (own : Bool) (lookups : Lookups)
    (at_ : U64) (sent : Bool)
    (d : Usize) :
    Stack.sync_link_due lm.mem im.mem (Stack.mk a b c e f g h (LinkLayerTop.limited d link) ip turn own lookups at_ sent) =
      (Stack.sync_link_due lm.mem im.mem (Stack.mk a b c e f g h link ip turn own lookups at_ sent) >>= fun r => ok (limited d r)) := by
  unfold Stack.sync_link_due
  by_cases due : link.due < link.arp_due <;>
    simp only [due, ↓reduceIte, bind_tc_eq, Std.bind_ok, limited, limited_due, limited_arp_due]

theorem puts_off_free (a b c e : U64) (f : U32 × U128)
    (g : fictionet_layer_udp.memory.Addresses (Std.Array U32 4#usize) (Std.Array U128 4#usize)) (h : Usize × Usize)
    (link : lm.State) (ip : StackDriven.IpState im) (turn : layer.Turn) (own : Bool) (lookups : Lookups)
    (at_ : U64) (sent : Bool)
    (request : fictionet_interface_packets.Frame U32) (d : Usize) :
    tx.Stack.puts_off lm.mem im.mem (Stack.mk a b c e f g h (LinkLayerTop.limited d link) ip turn own lookups at_ sent) request =
      (tx.Stack.puts_off lm.mem im.mem (Stack.mk a b c e f g h link ip turn own lookups at_ sent) request >>= fun r => ok (putSnd d r)) := by
  rw [StackEffect.Tx.puts_off_eq, StackEffect.Tx.puts_off_eq, takes_known_any_limit]
  split
  · simp only [bind_tc_eq, Std.bind_ok]; rfl
  · simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
    refine Library.bind_congr_of_ok fun known _ => ?_
    cases known <;> rfl

local macro "limit_out" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [$ls,*, limited, putFst, putSnd, putMid, prepare_any_limit, emit_any_limit, header_any_limit,
    want_retry_any_limit, wrap_any_limit, wake_any_limit, advance_any_limit, sync_link_due_free, puts_off_free, bind_tc_eq,
    Std.bind_assoc,
    Std.bind_ok, Counted.uncurry_proj])

local macro "lower_free" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  limit_out [$ls,*]
  repeat' (first
    | rfl
    | (refine Library.bind_congr_of_ok (fun _ _ => ?_); try limit_out [$ls,*])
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
  refine Library.bind_congr_of_ok fun ⟨offer, s1⟩ _ => ?_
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
      refine Library.bind_congr_of_ok fun ⟨next, s2⟩ _ => ?_
      simp only [putSnd, Std.uncurry_apply_pair]
      cases retry with
      | none => cases next <;> simp only [Std.bind_ok]
      | some choice =>
        cases next <;> cases choice
        all_goals simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte, Bool.false_eq_true, Std.bind_ok,
          limited, wake_any_limit, Std.bind_assoc, Std.uncurry_apply_pair]
        leaf

theorem prepare_lower_link_free (s : stackOn! lm im) (d : Usize) :
    tx.Stack.prepare_lower_link lm.mem im.mem (limited d s) = (tx.Stack.prepare_lower_link lm.mem im.mem s >>= fun r => ok (putSnd d r)) := by
  unfold tx.Stack.prepare_lower_link
  rw [prepare_link_free]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine Library.bind_congr_of_ok fun ⟨next, s1⟩ _ => ?_
  simp only [putSnd, Std.uncurry_apply_pair]
  cases next with
  | some plan => leaf
  | none =>
    change (tx.Stack.needs_ip_drain lm.mem im.mem s1 >>= _) = _
    dsimp only
    simp only [bind_tc_eq, Std.bind_assoc]
    refine Library.bind_congr_of_ok fun drain _ => ?_
    cases drain with
    | true => exact prepare_lower_ip_free s1 d
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, Std.bind_ok]
      exact Library.bind_congr_of_ok fun _ _ => by leaf

theorem prepare_lower_free (s : stackOn! lm im) (d : Usize) :
    tx.Stack.prepare_lower lm.mem im.mem (limited d s) = (tx.Stack.prepare_lower lm.mem im.mem s >>= fun r => ok (putSnd d r)) := by
  unfold tx.Stack.prepare_lower
  rw [show tx.Stack.needs_link_drain lm.mem im.mem (limited d s) = tx.Stack.needs_link_drain lm.mem im.mem s by
    simp only [tx.Stack.needs_link_drain, limited, limited_owed_len]; rfl]
  simp only [bind_tc_eq, Std.bind_assoc]
  refine Library.bind_congr_of_ok fun drainLink _ => ?_
  cases drainLink with
  | true => exact prepare_lower_link_free s d
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, limited, advance_any_limit, Std.bind_assoc, Std.bind_ok, bind_tc_eq]
    refine Library.bind_congr_of_ok fun link _ => ?_
    change (tx.Stack.needs_ip_drain lm.mem im.mem { s with link } >>= _) = _
    simp only [bind_tc_eq]
    refine Library.bind_congr_of_ok fun drainIp _ => ?_
    cases drainIp with
    | true => exact prepare_lower_ip_free { s with link } d
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, Std.bind_ok]
      exact Library.bind_congr_of_ok fun _ _ => by leaf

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
  refine Library.bind_congr_of_ok fun ⟨offer, s1⟩ _ => ?_
  simp only [putSnd, Std.uncurry_apply_pair]
  cases offer with
  | none => leaf
  | some step =>
    dsimp only
    unfold iface.egress.InterfaceOf.lower_send
    simp only [Std.bind_assoc]
    refine Library.bind_congr_of_ok fun len _ => Library.bind_congr_of_ok fun ⟨lent, back⟩ _ => ?_
    simp only [Std.uncurry_apply_pair]
    cases lent with
    | none => leaf
    | some buffer =>
      dsimp only
      rw [emit_lower_free]
      simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
      refine Library.bind_congr_of_ok fun ⟨s2, bytes⟩ _ => ?_
      simp only [putFst, Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
      exact Library.bind_congr_of_ok fun _ _ => by leaf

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
    rw [show LowerLimit.limited s.link.receive_limit s = s by
      rw [LowerLimit.limited, limited_same (receive_limit_eq lm.mem s.link)], run, bind_tc_eq, Std.bind_ok] at same
    have stack : out = LowerLimit.limited s.link.receive_limit out := congrArg (fun r => r.2.1) (Library.ok_inj same)
    rw [stack]
    exact Library.ok_inj ((receive_limit_eq lm.mem _).symm.trans (limited_receive_limit _ _ lm.mem))

#print axioms lower_step_unlimited

end StackGlue.Poll
