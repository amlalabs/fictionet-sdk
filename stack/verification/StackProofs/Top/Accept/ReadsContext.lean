import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext

/-! # Three reads of the interface at every call of every trace

`CallShows.reads` asks `ReadsTrue` of every call the text shows as a read. Here are the arms for the
medium (`readMedium`), the device's IP MTU (`deviceIpMtu`) and the broadcast address of a network the
interface is on (`directedBroadcast`). The other arms are NOT proved here.

`context_reads_run` says them for the running stack: for a network the public constructor made, at
every call of every trace of public calls, for every step the call shows (`StepOf`), and for any
records and any program. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- A mask of `length` leading ones: `or` with its complement sets the last `32 - length` bits. -/
private theorem last_bits (address host : Nat) : address ||| (2 ^ host - 1) = address / 2 ^ host * 2 ^ host + (2 ^ host - 1) := by
  have split := Nat.div_add_mod address (2 ^ host)
  have small : address % 2 ^ host < 2 ^ host := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ones : 2 ^ host - 1 < 2 ^ host := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ ones, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases low : i < host
  · simp [low]
  · simp only [low, decide_false, Bool.or_false, ↓reduceIte, Nat.testBit_div_two_pow]
    congr 1; omega

/-- The last address of the network that `address` is on. -/
theorem directed_toNat (address : U32) (length : U8) (some_ : length.val < 32) :
    (RfcFormIpReading.ipDirected address length).toNat =
      address.val / 2 ^ (32 - length.val) * 2 ^ (32 - length.val) + (2 ^ (32 - length.val) - 1) := by
  have ones : ∀ k : Fin 32, (~~~(RfcFormIpReading.ipMask4 k.val)).toNat = 2 ^ (32 - k.val) - 1 := by decide
  have whole : RfcFormIpReading.ipDirected address length = address.bv ||| ~~~(RfcFormIpReading.ipMask4 length.val) := by
    unfold RfcFormIpReading.ipDirected
    ext i
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
    cases address.bv[i] <;> cases (RfcFormIpReading.ipMask4 length.val)[i] <;> rfl
  rw [← last_bits, whole, BitVec.toNat_or, ones ⟨length.val, some_⟩]
  rfl

/-- `directed_broadcast` answers yes exactly for the broadcast address of a network it is on. -/
theorem readsTrue_broadcast (o : Offsets) (s : Settings) (r : Records) (g : Program) {before : p.State} {remote : U32}
    {answer : Bool} {ran : iface.context.Context.directed_broadcast before.ifaceState.cx remote = ok answer} {step : Step}
    (shown : StepOf (PublicCall.directedBroadcast (p := p) (before := before) remote answer ran) step) :
    ReadsTrue o s r g step (.broadcast remote answer) := by
  have held : step.addressing = before.ifaceState.cx.addressing :=
    (Library.ok_inj ((public_context_reads before.ifaceState).addressing.symm.trans shown.addressing)).symm
  cases Library.ok_inj ((directed_broadcast_eq before.ifaceState.cx remote).symm.trans ran)
  change _ = true ↔ ∃ c ∈ heldBy step.addressing false, _
  rw [held]
  simp only [heldBy, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_map, requested4, broadcastOf4,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, mem, short, same⟩
    refine ⟨_, ⟨c, mem, rfl⟩, short, ?_⟩
    have value := congrArg BitVec.toNat same
    rwa [IpLayerHost.directed, directed_toNat _ _ (by omega)] at value
  · rintro ⟨_, ⟨c, mem, rfl⟩, short, value⟩
    refine ⟨c, mem, short, BitVec.eq_of_toNat_eq ?_⟩
    rw [IpLayerHost.directed, directed_toNat _ _ (by simp only at short; omega)]
    exact value

/-- The three reads of a step, as `ReadsTrue` has them. -/
def ContextReadsTrue (o : Offsets) (s : Settings) (step : Step) : Prop :=
  ∀ (r : Records) (g : Program) (what : Reading), step.call = .reads what → match what with
    | .medium _ | .mtu _ | .broadcast .. => ReadsTrue o s r g step what
    | _ => True

/-- The three reads for one public call from a reached state. -/
theorem contextReadsTrue (o : Offsets) {s : Settings} {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (medium : s.medium = m.base.medium) (mtu : s.mtu = m.base.mtu)
    (call : PublicCall p before after) {step : Step} (shown : StepOf call step) : ContextReadsTrue o s step := by
  intro r g what said
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.reads.injEq, reduceCtorEq] at said <;> subst said <;> try trivial
  case readMedium ran =>
    change _ = s.medium
    rw [medium, ← reached.lower.medium]
    exact (Library.ok_inj ran).symm
  case deviceIpMtu ran =>
    change _ = s.mtu
    rw [mtu, ← reached.lower.deviceMtu]
    exact (Library.ok_inj ran).symm
  case directedBroadcast => exact readsTrue_broadcast o s r g shown

/-- The three reads at every call of the trace, for every step the call shows. -/
def ContextReadsAlong (o : Offsets) (s : Settings) : {before after : p.State} → PublicTrace p before after → Prop
  | _, _, .nil _ => True
  | _, _, @PublicTrace.cons _ _ _ _ call rest =>
    (∀ step, StepOf call step → ContextReadsTrue o s step) ∧ ContextReadsAlong o s rest

theorem contextReads_along (o : Offsets) {s : Settings} {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → s.medium = m.base.medium → s.mtu = m.base.mtu →
      ContextReadsAlong o s calls := by
  induction calls with
  | nil => intros; trivial
  | cons call rest ih =>
    intro m reached medium mtu
    obtain ⟨next, seen, valid, there⟩ := public_call_steps call reached
    have base := valid.follows.base
    exact ⟨fun step shown => contextReadsTrue o reached medium mtu call shown,
      ih there (medium.trans (congrArg (·.medium) base).symm) (mtu.trans (congrArg (·.mtu) base).symm)⟩

/-- **Three arms of row 50 for the running stack.** A network the public constructor made, and any trace
of public calls from it: the medium, the MTU and the broadcast addresses read are true at every call. -/
theorem context_reads_run (o : Offsets) {initial final : p.State} (start : PublicNetStart p initial) {m : PublicModel p}
    (reached : PublicReached p initial m) (tcpPlaces udpPlaces : Nat) (calls : PublicTrace p initial final) :
    ContextReadsAlong o (startSettings start m tcpPlaces udpPlaces) calls :=
  contextReads_along o calls reached rfl rfl

#print axioms context_reads_run

end StackAcceptJoin
