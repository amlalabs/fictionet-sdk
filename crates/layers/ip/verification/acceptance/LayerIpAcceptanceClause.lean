import RfcAcceptance
import IpLayer.Top.Rfc.AcquisitionCompletionMeets
import LayerIpAcceptance.HostFixture

/-! # Clauses and laws of memory that `#stack_shape` refuses

`IpLayerTop.ip_meets_rfc_with_acquisition` says one thing more of its relation than `MeetsRfc`: `Ip.Calls.LossesRefused`. Alone
that clause holds of every host, with the relation that holds of the start state only. So it has to be on the relation of the
form, and a clause that is not on the check's list does not pass. The theorem also assumes `Machines.Storage.GrowsLawful` of its
memory. Of a call that fails this law is false, and then the theorem says nothing. All wrong statements below are true. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerBuild IpLayerSend
open FictionetSpec.Ip.Host Machines Machines.Calls RfcFormIpReading

set_option autoImplicit false

namespace IpLayerAcceptance

/-- What may stand beside the form: on the memory, the start state and the form's relation. -/
abbrev Beside : Type 1 := ∀ {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 H : Type}, memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 →
  Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List Whole.Ev → H → Prop) → Prop

/-- What is assumed of the memory of the messages that may grow. -/
abbrev Assumed : Type 1 := ∀ {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}, memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop

/-- The law in `ip_meets_rfc_with_acquisition`. -/
abbrev grows : Assumed := fun mem => Machines.Storage.GrowsLawful mem.MESSAGE_BYTES_GROW
  mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst mem.more_message_bytes

/-- The statement of `ip_meets_rfc_with_acquisition` on the memory `mem`, with `Grows` for its law of growth and `Clause` beside
the form. -/
def MeetsOn {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (Grows : Assumed)
    (Clause : Beside) : Prop := ∀
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
    mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
    mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
    mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
    mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
    mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
    mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessagesSliceMessageInst
    mem.coreconvertAsMutSelf_MessagesSliceMessageInst)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
    mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
  (_ : Grows mem)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
    mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
  (_ : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
    mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
  (config : Config) (limits : memory.Limits)
  (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
  (groups4 : Slice U32) (groups6 : Slice U128)
  (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (_ : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀)),
  ∃ Rel,
    Rel s₀ [] [] ∧ Clause mem s₀ Rel ∧
    Machines.Calls.MeetsRfc
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
        mem)
      { call := fun state now request =>
          match request with
          | .maxSizes q => do
            let sizes ← Ip.max_sizes4 mem state now q
            ok (.inl (.sizes sizes), state)
          | .pathTooBig report => do
            let next ← Ip.path_too_big mem state now report
            ok (.inl .taken, next)
          | .acquiring enabled => do
            let next ← Ip.set_acquiring4 mem state enabled
            ok (.inr (), next)
          | .loopback on => do
            let next ← Ip.set_loopback mem state on
            ok (.inr (), next)
          | .anyIp on => do
            let next ← Ip.set_any_ip mem state now on
            ok (.inr (), next)
          | .gateway4 g learned => do
            let next ← Ip.set_gateway4 mem state now g (learned.map fun (s, d, t, g, r) => (⟨s, d, t, g, r⟩ : Redirect4))
            ok (.inr (), next)
          | .reassemblyTimeout ms => do
            let (accepted, next) ← Ip.set_reassembly_timeout_ms mem state ms
            if accepted then ok (.inr (), next) else ok (.inl .refused, next) }
      (RfcFormIpReading.ipRfcWithCompletion (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
        (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
          (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
        (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
          config.reassembly_timeout_ms config.loopback
          (addrs4.val.map fun e => (e.address, e.«prefix»))
          (addrs6.val.map fun e => (e.address, e.«prefix»))
          groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true)) RfcFormIpReading.ipHostChoices))
      RfcFormIpReading.ipReadingWithCompletion
      RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack
      RfcFormIpReading.ipBackUp
      Rel
      (fun rq n => n = rq.payload.val)
      (fun rd n => n = rd.bytes.val) true (fills := some fun rq => rq.options.len.val)

/-- The same of every memory. -/
def MeetsWith (Grows : Assumed) (Clause : Beside) : Prop := ∀ (M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type)
  (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6), MeetsOn mem Grows Clause

/-- The theorem as it stands. Each law below that is assumed beside its own is one that it does not need. -/
theorem meets : MeetsWith grows Ip.Calls.LossesRefused := @IpLayerTop.ip_meets_rfc_with_acquisition

/-- A clause that holds of everything can always stand there. -/
theorem MeetsWith.always {Clause : Beside} (always : ∀ {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 H : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List Whole.Ev → H → Prop), Clause mem s₀ Rel) : MeetsWith grows Clause := by
  intro _ _ _ _ _ _ _ _ _ _ _ mem a4 a6 r4 r6 sl re ms mb grow p4 p6 config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  obtain ⟨Rel, first, -, meets⟩ := IpLayerTop.ip_meets_rfc_with_acquisition mem a4 a6 r4 r6 sl re ms mb grow p4 p6 config limits
    arenas addrs4 addrs6 groups4 groups6 s₀ start
  exact ⟨Rel, first, always mem s₀ Rel, meets⟩

/-- On a relation of its own, which holds of the start state and of nothing else. -/
theorem other_relation : MeetsWith grows fun mem s₀ _ => Ip.Calls.LossesRefused mem s₀ fun s l (_ : Unit) => s = s₀ ∧ l = [] :=
  .always fun _ _ _ _ _ _ _ at_ => by simp [at_.1, at_.2]

/--
error: #stack_shape IpLayerAcceptance.other_relation refused:
C1 (form): the clause beside the form is not on storage a layer takes, the start state and the form's relation: Ip.Calls.LossesRefused mem s₀ fun s l x => s = s₀ ∧ l = []
-/
#guard_msgs in
#stack_shape other_relation (starts := ip_starts_net_default)

/-- On a start state of its own: the clock is another. -/
theorem other_start : MeetsWith grows fun mem s₀ Rel =>
    Ip.Calls.LossesRefused mem { s₀ with host := { s₀.host with now := 7#u64 } } Rel := meets

/--
error: #stack_shape IpLayerAcceptance.other_start refused:
C1 (form): the clause beside the form is not on storage a layer takes, the start state and the form's relation: Ip.Calls.LossesRefused mem { host := { config := s₀.host.config, v4 := s₀.host.v4, v4_len := s₀.host.v4_len, v6 := s₀.ho …
-/
#guard_msgs in
#stack_shape other_start (starts := ip_starts_net_default)

/-- A clause that is not on the list. -/
theorem unnamed_clause : MeetsWith grows fun _ s₀ _ => s₀ = s₀ := .always fun _ _ _ => rfl

/--
error: #stack_shape IpLayerAcceptance.unnamed_clause refused:
C1 (form): the conclusion is not `∃ Rel, Rel s₀ [] [] ∧ F …` with F one of [Machines.Calls.MeetsRfc, Machines.Calls.StackMeetsRfc]: it is written by hand, with 0 antecedents of its own
-/
#guard_msgs in
#stack_shape unnamed_clause (starts := ip_starts_net_default)

/-- The law of a call that fails is false. -/
theorem false_growth : MeetsWith (fun mem => Machines.Storage.GrowsLawful (.fail .panic)
    mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst mem.more_message_bytes) Ip.Calls.LossesRefused := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, fails, _⟩
  simp at fails

/--
error: #stack_shape IpLayerAcceptance.false_growth refused:
B1 (hypotheses): x is a storage form, and not on the fields of a storage that it is for: Storage.GrowsLawful (fail Error.panic) mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst mem.more_message_bytes
-/
#guard_msgs in
#stack_shape false_growth (starts := ip_starts_net_default)

/-- The law on the octets of the datagrams that are put back together. -/
theorem other_field : ∀ (M A4 A6 R4 R6 Sl Ms Mb P4 P6 : Type) (mem : memory.Memory M A4 A6 R4 R6 Sl Mb Ms Mb P4 P6)
    (_ : Machines.Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_ReassemblySliceU8Inst mem.more_message_bytes),
    MeetsOn mem grows Ip.Calls.LossesRefused := fun _ _ _ _ _ _ _ _ _ _ mem _ => meets _ _ _ _ _ _ _ _ _ _ _ mem

/--
error: #stack_shape IpLayerAcceptance.other_field refused:
B1 (hypotheses): x is a storage form, and not on the fields of a storage that it is for: Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_ReassemblySliceU8Inst mem.more_message_bytes
-/
#guard_msgs in
#stack_shape other_field (starts := ip_starts_net_default)

/-- The law on fields of two memories. -/
theorem two_memories : ∀ (M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type) (mem mem' : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (_ : Machines.Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst mem'.more_message_bytes),
    MeetsOn mem grows Ip.Calls.LossesRefused := fun _ _ _ _ _ _ _ _ _ _ _ mem _ _ => meets _ _ _ _ _ _ _ _ _ _ _ mem

/--
error: #stack_shape IpLayerAcceptance.two_memories refused:
B1 (hypotheses): x is a storage form, and not on the fields of a storage that it is for: Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst mem'.more_message_bytes
-/
#guard_msgs in
#stack_shape two_memories (starts := ip_starts_net_default)

/-- The law on a memory that IP does not take. -/
theorem other_memory : ∀ (M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type) (mem mem' : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (_ : grows mem'), MeetsOn mem grows Ip.Calls.LossesRefused :=
  fun _ _ _ _ _ _ _ _ _ _ _ mem _ _ => meets _ _ _ _ _ _ _ _ _ _ _ mem

/--
error: #stack_shape IpLayerAcceptance.other_memory refused:
B1 (hypotheses): x is a storage form on [mem'], which is not storage the constructor or the layer takes: Storage.GrowsLawful mem'.MESSAGE_BYTES_GROW mem'.coreconvertAsRefSelf_MessageBytesSliceU8Inst mem'.more_message_bytes
-/
#guard_msgs in
#stack_shape other_memory (starts := ip_starts_net_default)

/-- The law of a request that is written in place, which gives nothing. -/
theorem written_request : ∀ (M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type) (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (_ : Machines.Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst fun x _ => ok x),
    MeetsOn mem grows Ip.Calls.LossesRefused := fun _ _ _ _ _ _ _ _ _ _ _ mem _ => meets _ _ _ _ _ _ _ _ _ _ _ mem

/--
error: #stack_shape IpLayerAcceptance.written_request refused:
B1 (hypotheses): x is a storage form, and not on the fields of a storage that it is for: Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst fun x x_1 => ok x
-/
#guard_msgs in
#stack_shape written_request (starts := ip_starts_net_default)

/-- A storage that no octet can be read from is not lawful. -/
theorem false_slices : MeetsWith (fun _ => Machines.Storage.SliceLawful (X := Unit) (T := U8) ⟨fun _ => .fail .panic⟩
    ⟨fun _ => .fail .panic⟩) Ip.Calls.LossesRefused := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ law
  obtain ⟨_, reads⟩ := law ()
  simp at reads

/--
error: #stack_shape IpLayerAcceptance.false_slices refused:
B1 (hypotheses): x is a storage form, and not on the fields of a storage that it is for: Storage.SliceLawful { as_ref := fun x => fail Error.panic } { as_mut := fun x => fail Error.panic }
-/
#guard_msgs in
#stack_shape false_slices (starts := ip_starts_net_default)

end IpLayerAcceptance
