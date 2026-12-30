import DhcpEngine.Lemmas.Client.Steps.Input
import DhcpEngine.Top.Client.Built
import DhcpEngine.Top.Client.Rfc
import DhcpWireProofs

/-! # Runs that check the theorem of the DHCP client

`witness` is a run on the memory `Builder::build` takes. `refutes_drain` refuses
a client that hands out what it does not have, `one_address` and `other_address`
one whose builder copies another hardware address. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineCheck DhcpEngineRfc
open Machines.Storage (SliceLawful)

namespace DhcpClientCheck

/-- Clones of `sliceClone` hold the same octets. -/
theorem clone_law : ∀ b b', core.clone.Clone.clone sliceClone b = ok b' →
    core.convert.AsRef.as_ref sliceAsRef b' = core.convert.AsRef.as_ref sliceAsRef b := by
  intro b b' h
  rw [← Library.ok_inj h]

/-! ## A client that hands out what it does not have -/

/-- A `step` that answers every call `Consumed` and changes nothing: it
takes an output that is not there. -/
def mutStep {B M E O Q V W S : Type}
    (_asRef : core.convert.AsRef B (Slice U8)) (_cl : core.clone.Clone B)
    (_inst : Memory M B O Q V W S) (_EInst : Entropy E) (c : Client B M O Q V W S)
    (_entropy : E) (_a : Action B) : Result (Observation B × Client B M O Q V W S) :=
  ok (.Consumed, c)

/-- `clRunsRfc`, the text of `client_meets_rfc_rfc`, refuses a client whose
`step` is `mutStep`: in a run of one call from the client built, a drain
consumed with no output is no cut of the code's stages. -/
theorem refutes_drain : ¬ (clRunsRfc @mutStep) := by
  intro h
  obtain ⟨c0, made, -⟩ := build_ok 2#u8
  obtain ⟨-, stages, hst, -⟩ := h sliceAsRef sliceClone sampleMemory zeroEntropy
    (block_lawful _) (block_lawful _) (block_lawful _) (block_lawful _) (block_lawful _) clone_law
    _ _ c0 made () 1 (fun _ => c0) (fun _ => .Drain) (fun _ => .Consumed) rfl
    (fun _ _ => rfl) (fun _ _ => trivial) (fun _ _ _ received => by cases received)
  rcases hst 0 (by decide) with ⟨hu, -, -⟩ | ⟨c₁, e, rest, ⟨hown, -, -⟩⟩
  · simp at hu
  · obtain ⟨⟨x, hx⟩, -⟩ := hown
    cases hx

/-! ## A builder that copies another hardware address -/

/-- `Builder::build_in` with the address `02:02:02:02:02:02` in the place of the
program's. -/
def wrongCopy {A B M O Q V W S : Type} (inst : Memory M B O Q V W S) (b : builder.Builder A)
    (arenas : Arenas B M O Q V W S) :
    Result (core.result.Result (Client B M O Q V W S) builder.BuildError) :=
  builder.Builder.build_in inst
    { b with settings := { b.settings with hardware := .Ethernet (Array.repeat 6#usize 2#u8) } }
    arenas

/-- A client just made sends a DHCPINFORM when told to. -/
theorem inform_runs {c : Client (Slice U8) Own Offers Outputs Values Vendors Values}
    (made : builder.Builder.build_in sampleMemory (sampleBuilder 2#u8) builderArenas = ok (.Ok c))
    (queue : Queued sampleMemory 8 c.outputs []) :
    ∃ c', Client.step sliceAsRef sliceClone sampleMemory zeroEntropy c ()
      (.Command (.Inform 167772162#u32)) = ok (.Consumed, c') := by
  obtain ⟨N, vals, new⟩ := DhcpEffect.build_in_ok (block_lawful _) (block_lawful _) made
  obtain ⟨inv, -⟩ := DhcpClientView.made_ok sliceAsRef sliceClone sampleMemory zeroEntropy new ()
  obtain ⟨r⟩ := DhcpEngineClient.command_inform_spec sliceAsRef sliceClone sampleMemory zeroEntropy
    c () 167772162#u32 [] queue (by decide) (by decide) vals inv.known
    (by simp [new.now]) (by simp [new.entropy_index]) (by simp [new.tries]) new.phase new.lease
    new.candidate (by decide) _ rfl (fun _ _ => ⟨_, rfl⟩)
    (DhcpClientView.stateOf sliceAsRef sampleMemory c DhcpClientView.ghost0)
    { phase := rfl, htype := rfl, hw := rfl
      client_id := fun _ read => by
        rw [← DhcpClientView.valsOf_of sampleMemory c _ read]
        rfl
      xid := rfl, lease := rfl
      inform_addr := fun informing => by rw [new.phase] at informing; cases informing }
  exact ⟨r.client', (DhcpEffect.step_effect sliceAsRef sliceClone sampleMemory zeroEntropy c () _
    _).mpr (.commanded r.result)⟩

/-- A DHCPINFORM step sends one message. -/
theorem inform_sends {s s' : Dhcp.ClientState} {a : Dhcp.IPv4} {now : Nat}
    {out : List (Dhcp.ClientSend × Dhcp.Message)}
    (step : Dhcp.ClientStep s (.startInform a now) s' out) : out.length = 1 := by
  cases step
  rfl

/-- In a run the RFC allows whose one call is a DHCPINFORM, the message the
client encodes says what the builder `b` set. -/
theorem inform_said {A B M O Q V W S E : Type} {asRef : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {EInst : Entropy E} {entropy : E}
    {b : builder.Builder A} {c c' : Client B M O Q V W S} {address : U32}
    {src : Dhcp.RandomSource} {htype : UInt8} {hw : Dhcp.Bytes} {known : Option Dhcp.IPv4}
    {stages : Nat → List (Client B M O Q V W S × Option Dhcp.ClientEvent × Client B M O Q V W S)}
    (cut : clStagesOf (Client B M O Q V W S) asRef cl inst EInst entropy c
      (Action.Command (.Inform address) : Action B) (Observation.Consumed : Observation B) c' (stages 0))
    (allowed : Dhcp.ClientRunOk htype hw known src clPol id
      ((clTrace B (Client B M O Q V W S) asRef inst b stages 1).1.map (·.1))) :
    ∃ c₁ s, Client.apply asRef cl inst EInst c entropy (.Inform address) = ok (.Consumed, c₁) ∧
      clSends B inst c c₁ = [s] ∧ Dhcp.Conforms (clBytes inst c s) (clMsgOf b s) := by
  rcases cut with ⟨untaken, -⟩ | ⟨c₁, e, rest, ⟨⟨-, run, rfl⟩, -, parts⟩⟩
  · exact absurd rfl untaken
  · obtain ⟨step, -, -, -, said⟩ := allowed.2.2.1 _ (by
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, parts, List.foldr_cons,
        List.nil_append, List.map_cons]
      exact List.mem_cons_self)
    have one := inform_sends step
    simp only [List.length_map] at one
    obtain ⟨s, sent⟩ := List.length_eq_one_iff.mp one
    refine ⟨c₁, s, run, sent, ?_⟩
    exact (said _ (List.mem_map.mpr ⟨s, by rw [sent]; exact List.mem_cons_self, rfl⟩)).2.1

/-- A client made for the builder `b` runs as the RFC allows a program that set
`b'` only when both name the same hardware address. -/
theorem one_address {A B M O Q V W S E : Type} {asRef : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {EInst : Entropy E}
    (offers : SliceLawful inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOptionOfferInst)
    (outputs : SliceLawful inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
      inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst)
    (values : SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
      inst.coreconvertAsMutSelf_ValuesSliceU8Inst)
    (vendors : SliceLawful inst.coreconvertAsRefSelf_VendorsSliceSpanInst
      inst.coreconvertAsMutSelf_VendorsSliceSpanInst)
    (scratch : SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
      inst.coreconvertAsMutSelf_ScratchSliceU8Inst)
    (clone : clCloneLaw asRef cl)
    {b b' : builder.Builder A} {arenas : Arenas B M O Q V W S} {entropy : E} {address : U32}
    {src : Dhcp.RandomSource} {htype : UInt8} {hw : Dhcp.Bytes} {known : Option Dhcp.IPv4}
    {st : Nat → Client B M O Q V W S}
    {stages : Nat → List (Client B M O Q V W S × Option Dhcp.ClientEvent × Client B M O Q V W S)}
    (made : builder.Builder.build_in inst b arenas = ok (.Ok (st 0)))
    (run : Client.step asRef cl inst EInst (st 0) entropy (.Command (.Inform address)) =
      ok (.Consumed, st 1))
    (cut : clStagesOf (Client B M O Q V W S) asRef cl inst EInst entropy (st 0)
      (Action.Command (.Inform address) : Action B) (Observation.Consumed : Observation B) (st 1)
      (stages 0))
    (allowed : Dhcp.ClientRunOk htype hw known src clPol id
      ((clTrace B (Client B M O Q V W S) asRef inst b' stages 1).1.map (·.1))) :
    (clHw b').take 16 ++ List.replicate (16 - (clHw b').length) (0 : UInt8) =
      (clHw b).take 16 ++ List.replicate (16 - (clHw b).length) (0 : UInt8) := by
  obtain ⟨-, stages', cut', allowed', -⟩ := client_meets_rfc_rfc asRef cl inst EInst offers outputs
    values vendors scratch clone b arenas (st 0) made entropy 1 st
    (fun _ => .Command (.Inform address)) (fun _ => .Consumed) rfl
    (fun i first => by obtain rfl := Nat.lt_one_iff.mp first; exact run) (fun _ _ => trivial)
    (fun _ _ _ received => by cases received)
  obtain ⟨c₁, s, applied, sent, tells⟩ := inform_said cut allowed
  obtain ⟨c₂, s', applied', sent', tells'⟩ := inform_said (cut' 0 Nat.one_pos) allowed'
  obtain rfl : c₁ = c₂ := congrArg Prod.snd (Library.ok_inj (applied.symm.trans applied'))
  obtain rfl : s = s' := List.head_eq_of_cons_eq (sent.symm.trans sent')
  exact congrArg Dhcp.Message.chaddr (Dhcp.conforms_unique tells tells')

theorem other_address :
    (clHw (sampleBuilder 1#u8)).take 16 ++
        List.replicate (16 - (clHw (sampleBuilder 1#u8)).length) (0 : UInt8) ≠
      (clHw (sampleBuilder 2#u8)).take 16 ++
        List.replicate (16 - (clHw (sampleBuilder 2#u8)).length) (0 : UInt8) := by
  intro same
  simp [sampleBuilder] at same
  exact absurd same (by decide)

/-- The run of no calls from the client `Builder::build_in` makes: every
hypothesis of the statement holds. -/
theorem witness :
    ∃ (A B M O Q V W S E : Type)
      (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
      (inst : Memory M B O Q V W S) (EInst : Entropy E)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst
        inst.coreconvertAsMutSelf_OffersSliceOptionOfferInst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
        inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
        inst.coreconvertAsMutSelf_ValuesSliceU8Inst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_VendorsSliceSpanInst
        inst.coreconvertAsMutSelf_VendorsSliceSpanInst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
        inst.coreconvertAsMutSelf_ScratchSliceU8Inst)
      (_ : clCloneLaw asRef cl)
      (b : builder.Builder A) (arenas : Arenas B M O Q V W S) (c0 : Client B M O Q V W S)
      (_ : builder.Builder.build_in inst b arenas = ok (.Ok c0))
      (entropy : E) (n : Nat) (st : Nat → Client B M O Q V W S)
      (act : Nat → Action B) (obs : Nat → Observation B)
      (_ : st 0 = c0)
      (_ : ∀ i < n, Client.step asRef cl inst EInst (st i) entropy (act i) = ok (obs i, st (i + 1)))
      (_ : ∀ i < n, clTimely asRef cl inst (st i) (act i))
      (_ : ∀ i < n, ∀ m, act i = Action.Receive m → clBuilt asRef m), True := by
  obtain ⟨c0, made, -⟩ := build_ok 2#u8
  exact ⟨Unit, Slice U8, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, Unit, ⟨sliceAsRef,
    sliceClone, sampleMemory, ⟨zeroEntropy, block_lawful _, block_lawful _, ⟨block_lawful _,
    block_lawful _, block_lawful _, ⟨clone_law, sampleBuilder _, builderArenas, ⟨c0, made, (), ⟨0,
    fun _ => c0, fun _ => .Drain, ⟨fun _ => .Consumed, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end DhcpClientCheck
