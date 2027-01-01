import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.IpToldRecorded
import StackProofs.Lemmas.JoinParts
import StackProofs.Lemmas.HeadlineInnerJoin

/-! # IP's lessons below a join

Telling IP a `TooBig` is its `pathTooBig` call (`IpLayerTop.ip_told_as_call`),
so a join reads IP, or the chain of Link and IP, by its relation with the
lesson events taken out (`Unlessoned ipLessonCall ipLessonAnswer`). The join's
lessons hold for IP below the transports (`ip_lessons`) and for the chain of
Link and IP below them (`link_ip_lessons_below`), with any upper layer whose
lesson is quiet. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open Machines Machines.Calls
open StackIpTold StackJoinParts StackHeadlineJoin

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackIpLessons

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IP's lesson instance toward the transports: it is told `TooBig`. -/
abbrev ipTold (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  Ip.Insts.Fictionet_coreLayerToldTooBig mem

/-- IP's own API in a join: `GET_MAXSIZES` and a transport's report of a
path too big. -/
abbrev ipApi (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer :=
  IpLayerTop.ipTransportApi mem

section Rec

variable {E B U W D : Type}
  {rd : Machines.Reading B U W D
    (Machines.Calls.Took (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_datagrams.SendRefusal)
    (Machines.Calls.Told
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal)
    (Machines.Calls.Asked
      (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      (fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      RfcFormIpReading.IpCall)
    (Machines.Calls.Item (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken)}
  {bound : Nat} {back backUp sized sizedDown} {al : Bool} {ev fills}

/-- **Telling IP is its `pathTooBig` call**, recorded with the answer
`taken` in what crossed IP: the relation holds after it on the grown
history. -/
theorem ip_told_rec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r : Machines.Rfc E B U W D}
    {Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List E → List IpLayerTop.IpEv → Prop}
    (m : Machines.Calls.MeetsRfc (ipTakes mem) (ipApi mem) r rd bound back backUp Rel sized sizedDown al ev fills)
    {okT : U64 → Prop} {valid : fictionet_interface_datagrams.TooBig → Prop} :
    ∀ {s h now x}, okT now → (∃ l, Rel s l h) → valid x →
      ∃ s' q a, (ipTold mem).told s now x = ok s' ∧
        (∃ l, Rel s' l (h ++ [.above (.call q), .up (.answer a)])) ∧
        ipLessonCall q = true ∧ ipLessonAnswer a = true := by
  rintro s h now x - ⟨l, rel⟩ -
  obtain ⟨s', es, e, rel', -⟩ := IpLayerTop.ip_told_as_call m rel now x
  exact ⟨s', .pathTooBig x, .taken, e, ⟨_, rel'⟩, rfl, rfl⟩

/-- **Telling IP within the calls at `T`** is its `pathTooBig` call at `T`,
its events timed at the clock and keeping the log finishable. -/
theorem ip_told_rec_within {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : Machines.Rfc E B U W D}
    {Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List E → List IpLayerTop.IpEv → Prop}
    (m : Machines.Calls.MeetsRfc (ipTakes mem) (ipApi mem) r rd bound back backUp Rel sized sizedDown al ev fills)
    (G : List E) (T : U64) {valid : fictionet_interface_datagrams.TooBig → Prop} :
    ∀ {s h now x}, (fun now => now = T) now → Within Rel r G T s h → valid x →
      ∃ s' q a, (ipTold mem).told s now x = ok s' ∧
        Within Rel r G T s' (h ++ [.above (.call q), .up (.answer a)]) ∧
        ipLessonCall q = true ∧ ipLessonAnswer a = true := by
  rintro s h now x rfl ⟨l, rel, st⟩ -
  obtain ⟨s', es, e, rel', at', on⟩ := IpLayerTop.ip_told_as_call m rel now x
  exact ⟨s', .pathTooBig x, .taken, e, Within.grow st rel' at' on, rfl, rfl⟩

end Rec

/-- **IP's lessons below a quiet upper layer.** IP read by an invariant
`I` that telling grows by the `pathTooBig` call and its answer (`rec`),
with the lesson events taken out, below an upper layer whose lesson is
quiet. -/
theorem ip_lessons (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {U Ab' Ur' Rq' KU Q' A' : Type}
    {up : layer.Takes U
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab'
      (fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      Ur' Rq' (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      fictionet_interface_datagrams.SendRefusal KU}
    {learns : layer.Learns U fictionet_interface_datagrams.TooBig}
    {I : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List (Ev (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      (fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal) → Prop}
    {I₂ : U → List (Ev _ Ab' Rq' Ur' _ _ Q' A' _) → Prop}
    {backM backU} {okT : U64 → Prop} {valid : fictionet_interface_datagrams.TooBig → Prop}
    {lesson : U → Option fictionet_interface_datagrams.TooBig} {g : U → U}
    (q : LearnsQuiet up learns I₂ valid lesson g)
    (rec : ∀ {s h now x}, okT now → I s h → valid x → ∃ s' q a, (ipTold mem).told s now x = ok s' ∧
      I s' (h ++ [.above (.call q), .up (.answer a)]) ∧ ipLessonCall q = true ∧ ipLessonAnswer a = true) :
    JoinLessons (ipTakes mem) up (ipTold mem) learns (Unlessoned ipLessonCall ipLessonAnswer I) I₂
      backM backU okT valid :=
  JoinLessons.of_quiet q (told_recorded rec)

/-- The chain of Link and IP's lesson instance: telling it tells IP. -/
abbrev linkIpTold (lm : _root_.Link.Calls.LinkMemory) (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  layer.Chain.Insts.Fictionet_coreLayerTold linkTold (ipTakes mem) (ipTakes mem).LayerInst lm.takes
    (ipLearns mem) (ipTold mem)

/-- The chain of Link and IP. -/
abbrev linkIpTakes (lm : _root_.Link.Calls.LinkMemory) (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  chainT (ipTakes mem) lm.takes linkTold (ipLearns mem)

/-- **The Link-IP chain's lessons below a quiet upper layer**: the chain
read by `ChainInv` of Link's and IP's invariants with the lesson events
taken out, IP's invariant grown by telling as `rec` says. -/
theorem link_ip_lessons_below (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {U Ab' Ur' Rq' KU Q' A' Q₁ A₁ : Type}
    {up : layer.Takes U
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab'
      (fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      Ur' Rq' (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      fictionet_interface_datagrams.SendRefusal KU}
    {learns : layer.Learns U fictionet_interface_datagrams.TooBig}
    {I₁ : lm.State → List (Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8)) (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken fictionet_interface_frames.Device
      fictionet_interface_frames.Device Q₁ A₁ fictionet_interface_datagrams.SendRefusal) → Prop}
    {I : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List (Ev (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      (fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal) → Prop}
    {I₂ : U → List (Ev _ Ab' Rq' Ur' _ _ Q' A' _) → Prop}
    {backM backU} {okT : U64 → Prop} {valid : fictionet_interface_datagrams.TooBig → Prop}
    {lesson : U → Option fictionet_interface_datagrams.TooBig} {g : U → U}
    (q : LearnsQuiet up learns I₂ valid lesson g)
    (rec : ∀ {s h now x}, okT now → I s h → valid x → ∃ s' q a, (ipTold mem).told s now x = ok s' ∧
      I s' (h ++ [.above (.call q), .up (.answer a)]) ∧ ipLessonCall q = true ∧ ipLessonAnswer a = true) :
    JoinLessons (linkIpTakes lm mem) up (linkIpTold lm mem) learns
      (Unlessoned ipLessonCall ipLessonAnswer (ChainInv lm.takes (ipTakes mem) I₁ I)) I₂
      backM backU okT valid :=
  JoinLessons.of_quiet q (told_recorded (chain_told_recorded rec))

end StackIpLessons

#print axioms StackIpLessons.ip_told_rec
#print axioms StackIpLessons.ip_told_rec_within
#print axioms StackIpLessons.ip_lessons
#print axioms StackIpLessons.link_ip_lessons_below
