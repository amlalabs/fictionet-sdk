import LayerTcpAcceptance.LessonTaught
import LayerTcpAcceptance.PlaceMemory
import TcpLayer.Top.Calls.NewHost

/-! # `Tcp::learned` tells each lesson once, and only one an ICMP error taught

`LessonRel` is `GivesOf` and `LessonKept`; `learned_answers` is what `BelowOk` says of `learned`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- The relation of `tcp_meets_settle_form`, and the lesson the host keeps was taught by an ICMP error. -/
def LessonRel (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (c : TcpInit M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  GivesOf mem laws c s l h ∧ LessonKept mem c s l h

theorem lesson_meets (laws : TcpStorageLaws mem) (c : TcpInit M Bf Rn Rw Ow) :
    MeetsRfc (tcpTakes mem) (tcpHostApiWithSettleOn mem c.deviceMtu.val) (formOf mem c) tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (LessonRel mem laws c)
      (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) :=
  (sized_meets laws c).restrict_log (lesson_keeps fun rel _ run => error_keeps_lesson rel.1.1 run)

/-- A started host has no lesson. -/
theorem lesson_starts (laws : TcpStorageLaws mem) (counts : Counts mem) :
    Starts (startTcp mem) (LessonRel mem laws) := by
  intro c
  obtain ⟨o, made, start⟩ := sized_starts laws counts c
  refine ⟨o, made, fun s given => ⟨start s given, lessonKept_none ?_⟩⟩
  obtain ⟨host, new, -, lesson⟩ := startTcp_new (made.trans (congrArg ok given))
  obtain ⟨_, answered, fits⟩ := new_answers laws counts c.config c.arenas c.key
  obtain rfl := Library.ok_inj (answered.symm.trans new)
  obtain ⟨_, again, fresh⟩ := new_host laws counts (fits.mp rfl) c.key
  obtain rfl := Option.some.inj (Library.ok_inj (again.symm.trans new))
  exact lesson.trans fresh.too_big

/-- Taking the lesson changes nothing else of the host. -/
theorem LessonRel.taken (given : LessonRel mem laws c s l h) :
    LessonRel mem laws c { s with too_big := none } l h :=
  let ⟨⟨⟨rel, gives⟩, start, made, same⟩, _⟩ := given
  ⟨⟨⟨rel.with_too_big none, gives.unheld, gives.gone, gives.seated, gives.listens⟩, start, made,
      same.of_frame (seat := default) (.refl _) rfl⟩,
    lessonKept_none rfl⟩

/-- What `BelowOk` says of `learned`: it keeps the relation and leaves no lesson, a lesson told was taught by
an ICMP error that arrived, and from a host with none an arrival's lesson is the one told next. -/
theorem learned_answers (given : LessonRel mem laws c s l h) :
    ∃ o s', (tcpLearns mem).learned s = ok (o, s') ∧ LessonRel mem laws c s' l h ∧
      (tcpLearns mem).learned s' = ok (none, s') ∧ (∀ t, o = some t → Taught c l h t) ∧
      (o = none → ∀ now b a s₁, tcpArrivalEvidence c.deviceMtu.val b →
        (tcpTakes mem).arrive s now b = ok (a, s₁) →
        ∃ told s₂, (tcpLearns mem).learned s₁ = ok (told, s₂) ∧
          ∀ cs, Reads c l cs → ∀ t, told = some t ↔ Lesson cs l b t) := by
  refine ⟨_, _, learned_eq mem s, given.taken, learned_eq mem _, given.2, fun none_ now b a s₁ _ run => ?_⟩
  refine ⟨_, _, learned_eq mem s₁, fun cs reads t => ?_⟩
  by_cases error : ∃ proto e, b = .Upward (.Error proto e)
  · obtain ⟨proto, e, rfl⟩ := error
    refine ⟨error_teaches given.1.1.1 run reads, ?_⟩
    rintro ⟨_, _, p, nm, last, same, tcp, big, pair, named, open_, isLast, flight⟩
    cases same
    exact lesson_is_kept given.1.1.1 run reads tcp big pair named open_ isLast flight
  · have quiet : ∀ proto e, b ≠ .Upward (.Error proto e) := fun proto e is => error ⟨proto, e, is⟩
    rw [quiet_arrive_keeps_lesson quiet run, none_]
    exact ⟨nofun, fun ⟨proto, e, _, _, _, is, _⟩ => absurd is (quiet proto e)⟩

end TcpLayerAcceptance
