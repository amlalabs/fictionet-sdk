import AddressOctets
import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollPublicAddressesHeld

/-! # The source read (row 50 of #865), where it answers an address, at every call of every trace

`ReadsTrue` asks of `source_for remote` that an address it answers is one of the interface's, in the family of
`remote`, and for IPv4 one on the network of `remote` when there is one (`SourceFor`). `source_some_run`
says so for the running stack: for a network the public constructor made, at every call of every trace
of public calls, for every step the call shows (`StepOf`), and for any records and any program.

NOT proved here: the arm of `SourceFor` for a read that answers no address. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- Two addresses agree under a mask of `length` leading ones exactly when they agree in those bits. -/
private theorem masked_iff (a b : BitVec 32) (length : Nat) (fits : length ≤ 32) :
    a &&& IpLayerHost.maskOf length = b &&& IpLayerHost.maskOf length ↔
      a.toNat / 2 ^ (32 - length) = b.toNat / 2 ^ (32 - length) := by
  have shape : ∀ k : Fin 33, RfcFormIpReading.ipMask4 k.val = BitVec.allOnes 32 <<< (32 - k.val) := by decide
  have mask : IpLayerHost.maskOf length = BitVec.allOnes 32 <<< (32 - length) := shape ⟨length, by omega⟩
  have shifted (x : BitVec 32) : x &&& IpLayerHost.maskOf length = (x >>> (32 - length)) <<< (32 - length) := by
    rw [mask]; ext i h; simp [BitVec.getElem_shiftLeft]; grind
  have back (x : BitVec 32) : (x &&& IpLayerHost.maskOf length) >>> (32 - length) = x >>> (32 - length) := by
    rw [mask]; ext i h; simp [BitVec.getElem_ushiftRight]; grind
  have value (x : BitVec 32) : (x >>> (32 - length) : BitVec 32).toNat = x.toNat / 2 ^ (32 - length) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  constructor
  · intro same
    have := congrArg (fun x : BitVec 32 => (x >>> (32 - length) : BitVec 32).toNat) same
    simpa only [back, value] using this
  · intro same
    rw [shifted, shifted, BitVec.eq_of_toNat_eq ((value a).trans (same.trans (value b).symm))]

/-- An IPv4 address is on the network of one held, as the text says it and as the code asks it. -/
private theorem on_network_iff {c : Cidr4} (fits : c.prefix.val ≤ 32) (remote : U32) :
    sourceOnNetwork4 remote c = true ↔ Shares false (c.address.val, c.prefix.val) remote.val := by
  rw [sourceOnNetwork4, decide_eq_true_eq, masked_iff _ _ _ fits]
  exact ⟨fun h => h.2.symm, fun h => ⟨fits, h.symm⟩⟩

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
    have near := (on_network_iff (held.valid d there).prefix_le (core.num.U32.from_be_bytes octets)).mpr shares
    rcases Option.or_eq_some_iff.mp found with same | ⟨none, -⟩
    · exact ⟨_, four c own, value.symm,
        (on_network_iff (held.valid c own).prefix_le _).mp (List.find?_some same)⟩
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

/-- A source read of the step that answers an address answers a source for the remote. -/
def SourceReadTrue (o : Offsets) (s : Settings) (step : Step) : Prop :=
  ∀ (r : Records) (g : Program) (remote a : fictionet_core.addresses.Address),
    step.call = .reads (.source remote (some a)) → ReadsTrue o s r g step (.source remote (some a))

theorem sourceReadTrue (o : Offsets) (s : Settings) {before after : p.State}
    (held : AddressesHeld before.ifaceState.cx) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) : SourceReadTrue o s step := by
  intro r g remote a said
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.source.injEq, reduceCtorEq] at said
  case sourceFor asked answer ran =>
    obtain ⟨rfl, rfl⟩ := said
    have same : step.addressing = before.ifaceState.cx.addressing :=
      (Library.ok_inj ((public_context_reads before.ifaceState).addressing.symm.trans shown.addressing)).symm
    change SourceFor s r step.addressing asked (some a)
    rw [same]
    exact sourceFor_some s r held ran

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

/-- **The source read that answers an address, for the running stack.** A network the public constructor
made, and any trace of public calls from it. -/
theorem source_some_run (o : Offsets) (s : Settings) {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : SourceReadsAlong o s calls :=
  sourceReads_along o s calls (.start start)

#print axioms source_some_run

end StackAcceptJoin
