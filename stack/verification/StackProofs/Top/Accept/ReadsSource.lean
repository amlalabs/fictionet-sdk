import AddressOctets
import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollPublicAddressesHeld

/-! # The source read, at every call of every trace

`ReadsTrue` asks of `source_for remote` that an address it answers is one of the interface's, in the family of
`remote`, and for IPv4 one on the network of `remote` when there is one, and that it answers none only where
the interface has no address in that family (`SourceFor`). `source_run` says so for the running stack: for a
network the public constructor made, at every call of every trace of public calls, for every step the call
shows (`StepOf`), and for any records and any program. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- An IPv4 address is on the network of one held, as the text says it and as the code asks it. -/
private theorem on_network_iff {held : List Cidr4} {c : Cidr4} (may : ¬ IpLayerTop.NotForHosts4 held c) (remote : U32) :
    sourceOnNetwork4 remote c = true ↔ Shares false (c.address.val, c.prefix.val) remote.val :=
  (sourceOnNetwork4_iff remote c).trans
    ⟨fun h => h.2.symm, fun h => ⟨Nat.not_lt.mp fun over => may (.inl over), h.symm⟩⟩

/-- An address that `source_for` answers is a source for `remote`. -/
theorem sourceFor_some (s : Settings) (r : Records) {cx : iface.context.Context} (held : AddressesHeld cx)
    {remote a : fictionet_core.addresses.Address} (ran : iface.context.Context.source_for cx remote = ok (some a)) :
    SourceFor s r cx.addressing remote (some a) := by
  cases remote with
  | V4 octets =>
    have chosen := Library.ok_inj ((source_for_v4 cx octets).symm.trans ran)
    obtain ⟨u, choice, rfl⟩ := Option.map_eq_some_iff.mp chosen
    have value : valueOf (.V4 (core.num.U32.to_be_bytes u)) = u.val := congrArg UScalar.val (AddressOctets.u32_from_to u)
    have four (c : Cidr4) (mem : c ∈ requested4 cx.addressing) :
        (c.address.val, c.prefix.val) ∈ heldBy cx.addressing false := List.mem_map.mpr ⟨c, mem, rfl⟩
    obtain ⟨c, found, rfl⟩ := Option.map_eq_some_iff.mp choice
    have own : c ∈ requested4 cx.addressing := by
      rcases Option.or_eq_some_iff.mp found with near | ⟨-, first⟩
      · exact List.mem_of_find?_eq_some near
      · exact List.mem_of_head? first
    refine ⟨rfl, ⟨_, four c own, value.symm⟩, fun _ ⟨_, mem, shares⟩ => ?_⟩
    obtain ⟨d, there, rfl⟩ := List.mem_map.mp mem
    have near := (on_network_iff (held.valid d there) (core.num.U32.from_be_bytes octets)).mpr shares
    rcases Option.or_eq_some_iff.mp found with same | ⟨none, -⟩
    · exact ⟨_, four c own, value.symm,
        (on_network_iff (held.valid c own) _).mp (List.find?_some same)⟩
    · exact absurd near (List.find?_eq_none.mp none d there)
  | V6 octets =>
    have six (c : Cidr6) (mem : c ∈ requested6 cx.addressing) :
        ∃ h ∈ heldBy cx.addressing true, h.1 = valueOf (.V6 (core.num.U128.to_be_bytes c.address)) :=
      ⟨_, List.mem_map.mpr ⟨c, mem, rfl⟩, (congrArg UScalar.val (AddressOctets.u128_from_to c.address)).symm⟩
    by_cases zero : core.num.U128.from_be_bytes octets = 0#u128
    · have chosen := Library.ok_inj ((source_for_v6_unspecified cx octets zero).symm.trans ran)
      obtain ⟨c, first, rfl⟩ := Option.map_eq_some_iff.mp chosen
      exact ⟨rfl, six c (List.mem_of_head? first), fun v4 => by cases v4⟩
    · obtain ⟨choice, run, selected⟩ := source_for_v6 cx octets zero
      obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.mp (Library.ok_inj (run.symm.trans ran))
      obtain ⟨candidate, mem, -, same, -⟩ := selected
      obtain ⟨c, own, rfl⟩ := List.mem_map.mp mem
      obtain rfl : c.address = u := UScalar.eq_equiv_bv_eq _ _ |>.mpr same
      exact ⟨rfl, six c own, fun v4 => by cases v4⟩

/-- `source_for` answers no address only where the interface has none in the family of `remote`. -/
theorem sourceFor_none (s : Settings) (r : Records) {cx : iface.context.Context} (held : AddressesHeld cx)
    {remote : fictionet_core.addresses.Address} (ran : iface.context.Context.source_for cx remote = ok none) :
    SourceFor s r cx.addressing remote none := by
  suffices heldBy cx.addressing (isV6 remote) = [] by intro c mem; rw [this] at mem; cases mem
  cases remote with
  | V4 octets =>
    have none_ := Option.map_eq_none_iff.mp (Library.ok_inj ((source_for_v4 cx octets).symm.trans ran))
    have first := (Option.or_eq_none_iff.mp (Option.map_eq_none_iff.mp none_)).2
    exact List.map_eq_nil_iff.mpr (List.head?_eq_none_iff.mp first)
  | V6 octets =>
    refine List.map_eq_nil_iff.mpr ?_
    by_cases zero : core.num.U128.from_be_bytes octets = 0#u128
    · have first := Library.ok_inj ((source_for_v6_unspecified cx octets zero).symm.trans ran)
      exact List.head?_eq_none_iff.mp (Option.map_eq_none_iff.mp first)
    · obtain ⟨choice, run, selected⟩ := source_for_v6 cx octets zero
      obtain rfl := Option.map_eq_none_iff.mp (Library.ok_inj (run.symm.trans ran))
      refine List.eq_nil_iff_forall_not_mem.mpr fun c mem => selected _ (List.mem_map_of_mem mem)
        ⟨fun unspecified => ?_, ?_⟩
      · have value : c.address.val = 0 := congrArg BitVec.toNat unspecified
        exact held.valid6 c mem (.inr (.inl (by omega)))
      · exact fun group => held.valid6 c mem (.inr (.inr group))

/-- A source read of the step answers a source for the remote, or none where the interface has none. -/
def SourceReadTrue (o : Offsets) (s : Settings) (step : Step) : Prop :=
  ∀ (r : Records) (g : Program) (remote : fictionet_core.addresses.Address)
    (answer : Option fictionet_core.addresses.Address),
    step.call = .reads (.source remote answer) → ReadsTrue o s r g step (.source remote answer)

theorem sourceReadTrue (o : Offsets) (s : Settings) {before after : p.State}
    (held : AddressesHeld before.ifaceState.cx) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) : SourceReadTrue o s step := by
  intro r g remote answer said
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.source.injEq, reduceCtorEq] at said
  case sourceFor asked given ran =>
    obtain ⟨rfl, rfl⟩ := said
    have same : step.addressing = before.ifaceState.cx.addressing :=
      (Library.ok_inj ((public_context_reads before.ifaceState).addressing.symm.trans shown.addressing)).symm
    change SourceFor s r step.addressing asked given
    rw [same]
    cases given with
    | some _ => exact sourceFor_some s r held ran
    | none => exact sourceFor_none s r held ran

/-- The same at every call of the trace, for every step the call shows. -/
def SourceReadsAlong (o : Offsets) (s : Settings) : {before after : p.State} → PublicTrace p before after → Prop
  | _, _, .nil _ => True
  | _, _, @PublicTrace.cons _ _ _ _ call rest =>
    (∀ step, StepOf call step → SourceReadTrue o s step) ∧ SourceReadsAlong o s rest

theorem sourceReads_along (o : Offsets) (s : Settings) {before after : p.State} (calls : PublicTrace p before after)
    (held : AddressesHeld before.ifaceState.cx) : SourceReadsAlong o s calls := by
  induction calls with
  | nil => trivial
  | cons call _ ih => exact ⟨fun _ shown => sourceReadTrue o s held call shown, ih (held.step call)⟩

/-- **The source read, for the running stack.** A network the public constructor
made, and any trace of public calls from it. -/
theorem source_run (o : Offsets) (s : Settings) {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : SourceReadsAlong o s calls :=
  sourceReads_along o s calls (.start start)

#print axioms source_run

end StackAcceptJoin
