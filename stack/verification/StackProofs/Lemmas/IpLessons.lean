import StackProofs.Lemmas.IpToldRecorded
import StackProofs.Lemmas.JoinParts
import StackProofs.Lemmas.HeadlineInnerJoin
import IpLayer.Top.Join.ReleaseTold

/-! # IP's lessons below a join

Telling IP a `TooBig` is its `pathTooBig` call (`IpLayerTop.ip_told_as_call`),
so a join reads IP, or the chain of Link and IP, by its relation with the
lesson events taken out (`Unlessoned ipLessonCall ipLessonAnswer`). Telling
commutes with `release` (`IpLayerTop.ip_release_told_commute`), and telling
is total wherever a `release` with no refusal answers and telling after it
does: such a `release` keeps the host, and telling reads only the ticked
host (`IpLayerTop.release_host`, `IpLayerTop.told_ticked`). So the join's
lessons hold for IP below the transports (`ip_lessons`) and for the chain of
Link and IP below them (`link_ip_lessons_below`), with any upper layer whose
lesson is quiet. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open Machines Machines.Calls
open StackIpTold StackJoinParts StackHeadlineJoin

set_option autoImplicit false

namespace StackIpLessons

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IP's lesson instance toward the transports: it is told `TooBig`. -/
abbrev ipTold (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  Ip.Insts.Fictionet_coreLayerToldTooBig mem

/-- IP's own API in a join: `GET_MAXSIZES` and a transport's report of a
path too big. -/
abbrev ipApi (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer :=
  { call := fun s now qy => match qy with
      | .maxSizes q => do
          let x ← Ip.max_sizes4 mem s now q
          ok (RfcFormIpReading.IpAnswer.sizes x, s)
      | .pathTooBig t => do
          let s' ← Ip.path_too_big mem s now t
          ok (RfcFormIpReading.IpAnswer.taken, s')
    admits := fun _ _ => True }

/-- **Telling IP is total after a `release` that answers no refusal**: that
`release` keeps the host, and telling reads only the ticked host. -/
theorem ip_told_total (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {l s₁ t : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {x : fictionet_interface_datagrams.TooBig}
    (e₁ : (ipTakes mem).HoldsInst.release l now none = ok s₁)
    (et : (ipTold mem).told s₁ now x = ok t) : ∃ l₁, (ipTold mem).told l now x = ok l₁ := by
  change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem l now none = ok s₁ at e₁
  change Ip.path_too_big mem s₁ now x = ok t at et
  change ∃ l₁, Ip.path_too_big mem l now x = ok l₁
  have hr : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem l now none =
      Std.bind (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem l now none)
        (fun z => ok { z with host := l.host }) :=
    IpLayerTop.release_host mem l l.host now none (fun _ _ => by simp)
  rw [e₁, bind_ok] at hr
  have hs : s₁.host = l.host := by
    have := congrArg Ip.host (Library.ok_inj hr)
    simpa using this
  obtain ⟨n1, H1, ht⟩ := IpLayerTop.tick_ok mem l.host now
  have ht' : Host.tick mem s₁.host now = ok (n1, H1) := hs ▸ ht
  rw [IpLayerTop.told_ticked mem (x := s₁) (y := l) x ht' ht, et, bind_ok]
  exact ⟨_, rfl⟩

/-- Telling IP commutes with its `release`. -/
theorem ip_commute (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {l l₁ l' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {x : fictionet_interface_datagrams.TooBig} {k : Option (Option Refused)}
    (et : (ipTold mem).told l now x = ok l₁)
    (er : (ipTakes mem).HoldsInst.release l now k = ok l') :
    ∃ l₂, (ipTakes mem).HoldsInst.release l₁ now k = ok l₂ ∧ (ipTold mem).told l' now x = ok l₂ :=
  IpLayerTop.ip_release_told_commute mem et er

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
      (fictionet_interface_datagrams.IpSend U32 Unit)
      (fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      RfcFormIpReading.IpCall)
    (Machines.Calls.Item (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken)}
  {bound : Nat} {back backUp sized sizedDown} {al : Bool} {ev}

/-- **Telling IP is its `pathTooBig` call**, recorded with the answer
`taken` in what crossed IP: the relation holds after it on the grown
history. -/
theorem ip_told_rec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r : Machines.Rfc E B U W D}
    {Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List E → List IpLayerTop.IpEv → Prop}
    (m : Machines.Calls.MeetsRfc (ipTakes mem) (ipApi mem) r rd bound back backUp Rel sized sizedDown al ev)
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
    (m : Machines.Calls.MeetsRfc (ipTakes mem) (ipApi mem) r rd bound back backUp Rel sized sizedDown al ev)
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
      Ur' Rq' (fictionet_interface_datagrams.IpSend U32 Unit)
      fictionet_interface_datagrams.SendRefusal KU}
    {learns : layer.Learns U fictionet_interface_datagrams.TooBig}
    {I : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List (Ev (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.IpSend U32 Unit)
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
    (release_of_told_commute (lo := ipTakes mem) (tells := ipTold mem) (backM := backM)
      (I := Unlessoned ipLessonCall ipLessonAnswer I) (okT := okT) (valid := valid)
      (told_recorded rec) (ip_told_total mem) (ip_commute mem))

/-- The chain of Link and IP's lesson instance: telling it tells IP. -/
abbrev linkIpTold (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  layer.Chain.Insts.Fictionet_coreLayerTold linkTold (ipTakes mem) (ipTakes mem).LayerInst linkTakes
    (ipLearns mem) (ipTold mem)

/-- The chain of Link and IP. -/
abbrev linkIpTakes (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  chainT (ipTakes mem) linkTakes linkTold (ipLearns mem)

theorem linkIp_release_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (l : layer.Chain ArrayLink (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) _ _ _) (now : U64)
    (k : Option (Option Refused)) :
    (linkIpTakes mem).HoldsInst.release l now k =
      Std.bind ((ipTakes mem).HoldsInst.release l.upper now k) (fun t => ok { l with upper := t }) :=
  rfl

theorem linkIp_told_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (l : layer.Chain ArrayLink (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) _ _ _) (now : U64)
    (x : fictionet_interface_datagrams.TooBig) :
    (linkIpTold mem).told l now x =
      Std.bind ((ipTold mem).told l.upper now x) (fun t => ok { l with upper := t }) :=
  rfl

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
      Ur' Rq' (fictionet_interface_datagrams.IpSend U32 Unit)
      fictionet_interface_datagrams.SendRefusal KU}
    {learns : layer.Learns U fictionet_interface_datagrams.TooBig}
    {I₁ : ArrayLink → List (Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8)) (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken fictionet_interface_frames.Device
      fictionet_interface_frames.Device Q₁ A₁ fictionet_interface_datagrams.SendRefusal) → Prop}
    {I : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List (Ev (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.IpSend U32 Unit)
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
    JoinLessons (linkIpTakes mem) up (linkIpTold mem) learns
      (Unlessoned ipLessonCall ipLessonAnswer (ChainInv linkTakes (ipTakes mem) I₁ I)) I₂
      backM backU okT valid := by
  refine JoinLessons.of_quiet q (told_recorded (chain_told_recorded rec))
    (release_of_told_commute (lo := linkIpTakes mem) (tells := linkIpTold mem) (backM := backM)
      (I := Unlessoned ipLessonCall ipLessonAnswer (ChainInv linkTakes (ipTakes mem) I₁ I))
      (okT := okT) (valid := valid) (told_recorded (chain_told_recorded rec)) ?_ ?_)
  · intro l s₁ t now x e₁ et
    rw [linkIp_release_eq] at e₁
    obtain ⟨u₁, eu, e₁⟩ := Library.bind_ok_inv e₁
    obtain rfl := Library.ok_inj e₁
    rw [linkIp_told_eq] at et
    obtain ⟨u₂, eu₂, -⟩ := Library.bind_ok_inv et
    obtain ⟨u, e⟩ := ip_told_total mem eu eu₂
    exact ⟨_, by rw [linkIp_told_eq, e, bind_ok]⟩
  · intro l l₁ l' now x k et er
    rw [linkIp_told_eq] at et
    obtain ⟨u₁, eu₁, et⟩ := Library.bind_ok_inv et
    obtain rfl := Library.ok_inj et
    rw [linkIp_release_eq] at er
    obtain ⟨u', eu', er⟩ := Library.bind_ok_inv er
    obtain rfl := Library.ok_inj er
    obtain ⟨u₂, e₂, e₂'⟩ := ip_commute mem eu₁ eu'
    exact ⟨{ l with upper := u₂ }, by rw [linkIp_release_eq, e₂, bind_ok],
      by rw [linkIp_told_eq, e₂', bind_ok]⟩

end StackIpLessons

#print axioms StackIpLessons.ip_told_total
#print axioms StackIpLessons.ip_told_rec
#print axioms StackIpLessons.ip_told_rec_within
#print axioms StackIpLessons.ip_lessons
#print axioms StackIpLessons.link_ip_lessons_below
