import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # `noTimeout` and `noStation` at every call of every trace

`SettingsAsked.noTimeout`: a reassembly timeout is refused only when it is zero in whole milliseconds.
`SettingsAsked.noStation`: on Ethernet a hardware address is refused only when it is not one of a
station, and on bare IP only when an address was given.

`refused_run` says both for the running stack: for a network the public constructor made, at every
call of every trace of public calls, for every step the call shows (`StepOf`). The medium is the one
of the settings the network was made with. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clauses `noTimeout` and `noStation` of `SettingsAsked`, word for word. -/
structure RefusedRight (s : Settings) (step : Step) : Prop where
  noTimeout : ∀ asked, step.call = .reassemblyTimeout asked false → asked.micros.val / 1000 = 0
  noStation : ∀ asked, step.call = .hardware asked false → match s.medium with
    | .Ethernet => ∀ address, asked = some address → ¬ OneStation address
    | .Ip => asked ≠ none

/-- They are the ones of the text. -/
theorem _root_.StackAccept.SettingsAsked.refusedRight {s : Settings} {g : Program} {r more : Records} {step : Step}
    (asked : SettingsAsked s g r step more) : RefusedRight s step := ⟨asked.noTimeout, asked.noStation⟩

/-- A duration in whole milliseconds is never past half the clock's range, so only zero is refused. -/
theorem refused_timeout_zero {timeout : time.Duration}
    (refused : RfcFormIpReading.reassemblyTimeoutOk (StackEffect.millis timeout).val = false) :
    timeout.micros.val / 1000 = 0 := by
  rw [StackEffect.millis_val] at refused
  have most := timeout.micros.hBounds
  simp only [RfcFormIpReading.reassemblyTimeoutOk, decide_eq_false_iff_not, U64.max, U64.numBits,
    UScalarTy.numBits] at refused most
  omega

private theorem or_zero {u v : U8} (zero : u ||| v = 0#u8) : u = 0#u8 ∧ v = 0#u8 := by
  have bits := congrArg UScalar.val zero
  rw [UScalar.val_or, show (0#u8).val = 0 from rfl, Nat.or_eq_zero_iff] at bits
  exact ⟨UScalar.eq_of_val_eq bits.1, UScalar.eq_of_val_eq bits.2⟩

/-- Six octets, the first one even and one of them not zero, pass the two tests of Link's check. -/
private theorem six_octets : ∀ (octets : List U8) (six : octets.length = 6), octet octets 0 % 2 = 0 →
    (∃ b ∈ octets, b ≠ 0#u8) → ((octets[0] &&& 1#u8 != 0#u8) ||
      decide (((((octets[0] ||| octets[1]) ||| octets[2]) ||| octets[3]) ||| octets[4]) ||| octets[5] = 0#u8)) = false
  | [b0, b1, b2, b3, b4, b5], _, even, ⟨b, held, some_⟩ => by
    have low : b0 &&& 1#u8 = 0#u8 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod]
      exact even
    have all : ((((b0 ||| b1) ||| b2) ||| b3) ||| b4) ||| b5 ≠ 0#u8 := by
      intro zero
      obtain ⟨zero, z5⟩ := or_zero zero
      obtain ⟨zero, z4⟩ := or_zero zero
      obtain ⟨zero, z3⟩ := or_zero zero
      obtain ⟨zero, z2⟩ := or_zero zero
      obtain ⟨z0, z1⟩ := or_zero zero
      simp only [List.mem_cons, List.not_mem_nil, or_false] at held
      rcases held with rfl | rfl | rfl | rfl | rfl | rfl <;> exact some_ ‹_›
    change ((b0 &&& 1#u8 != 0#u8) || decide (((((b0 ||| b1) ||| b2) ||| b3) ||| b4) ||| b5 = 0#u8)) = false
    simp [low, all]

/-- Link's check flags no address of one station. -/
theorem valid_of_oneStation {address : Std.Array U8 6#usize} (one : OneStation address) :
    LinkEffect.isInvalidEthAddress .Ethernet address = false :=
  six_octets address.val address.property one.1 one.2

/-- Both clauses for one public call from a reached state. -/
theorem refusedRight {s : Settings} {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (medium : s.medium = m.base.medium) (call : PublicCall p before after) {step : Step} (shown : StepOf call step) :
    RefusedRight s step := by
  refine ⟨fun asked said => ?_, fun asked said => ?_⟩ <;> rw [shown.said] at said <;> cases call <;>
    simp only [shownBy, ProgramCall.reassemblyTimeout.injEq, ProgramCall.hardware.injEq, reduceCtorEq] at said
  · rename_i ran
    obtain ⟨rfl, rfl⟩ := said
    obtain ⟨_, took, -⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    rcases StackEffect.set_reassembly_timeout_cases took with ⟨no, -⟩ | ⟨-, refused, -⟩
    · cases no
    · exact refused_timeout_zero refused
  · rename_i ran
    obtain ⟨rfl, rfl⟩ := said
    rw [medium, ← reached.lower.medium]
    rcases PublicCall.setHardwareAddr_shows reached ran with ⟨_, _, _, _, no, -⟩ | ⟨answered, refused, -⟩
    · cases no
    · cases on : before.ifaceState.stack.link.medium with
      | Ethernet =>
        intro address given one
        have invalid := refused on address given
        rw [valid_of_oneStation one] at invalid
        cases invalid
      | Ip =>
        intro none_
        cases answered.2 ⟨on, none_⟩

/-- Both clauses at every call of the trace, for every step the call shows. -/
def RefusedRightAlong (s : Settings) : {before after : p.State} → PublicTrace p before after → Prop
  | _, _, .nil _ => True
  | _, _, @PublicTrace.cons _ _ _ _ call rest => (∀ step, StepOf call step → RefusedRight s step) ∧ RefusedRightAlong s rest

theorem refusedRight_along {s : Settings} {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → s.medium = m.base.medium → RefusedRightAlong s calls := by
  induction calls with
  | nil => intros; trivial
  | cons call rest ih =>
    intro m reached medium
    obtain ⟨next, seen, valid, there⟩ := public_call_steps call reached
    exact ⟨fun step shown => refusedRight reached medium call shown,
      ih there (medium.trans (congrArg (·.medium) valid.follows.base).symm)⟩

/-- **Row 47 for the running stack.** A network the public constructor made, and any trace of public
calls from it: `noTimeout` and `noStation` at every call. -/
theorem refused_run {initial final : p.State} (start : PublicNetStart p initial) {m : PublicModel p}
    (reached : PublicReached p initial m) (tcpPlaces udpPlaces : Nat)
    (queues : Nat → fictionet_layer_udp.memory.QueueSizes) (calls : PublicTrace p initial final) :
    RefusedRightAlong (startSettings start m tcpPlaces udpPlaces queues) calls :=
  refusedRight_along calls reached rfl

#print axioms refused_run

end StackAcceptJoin
