import LayerRfc.Restrict
import LayerTcpAcceptance.StackCalls
import TcpLayer.Effect.Tcp.ArriveSlow
import TcpLayer.Effect.Tcp.CallLesson
import TcpLayer.Effect.Tcp.LowerLesson
import TcpLayer.Effect.Tcp.MarkKept
import TcpLayer.Lemmas.Queue.PrepareLesson
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Top.Join.SettleWith

/-! # The lesson the host keeps was taught by an ICMP error that arrived

Of all the calls of the layer and its API only the arrival of an ICMP error sets `too_big`
(`quiet_arrive_keeps_lesson`, `lesson_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpEffect.PathLesson
open fictionet_interface_datagrams (TooBig)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {now : U64}

/-- The lesson the host keeps was the lesson of an ICMP error that arrived. -/
def LessonKept (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  ∀ t, s.too_big = some t → Taught mem c l h t

theorem Taught.append {t : TooBig} (taught : Taught mem c l h t) (es : List TcpSettleEv)
    (xs : List LayerEvSettle) : Taught mem c (l ++ es) (h ++ xs) t := by
  obtain ⟨l₀, l₁, h₀, h₁, b, rfl, rfl, lesson⟩ := taught
  exact ⟨l₀, l₁ ++ es, h₀, h₁ ++ xs, b, by simp, by simp, lesson⟩

theorem LessonKept.append (kept : LessonKept mem c s l h) (es : List TcpSettleEv) (xs : List LayerEvSettle) :
    LessonKept mem c s (l ++ es) (h ++ xs) :=
  fun t is => (kept t is).append es xs

theorem LessonKept.of_same (kept : LessonKept mem c s l h) (same : s'.too_big = s.too_big) : LessonKept mem c s' l h :=
  fun t is => kept t (same.symm.trans is)

/-- What arrives and is no ICMP error keeps the lesson. -/
theorem quiet_arrive_keeps_lesson {b : Bl} {a : fictionet_core.layer.Arrival Ab Rf}
    (quiet : ∀ proto e, b ≠ .Upward (.Error proto e))
    (run : (tcpTakes mem).arrive s now b = ok (a, s')) : s'.too_big = s.too_big := by
  cases b with
  | Upward up =>
    cases up with
    | Error proto e => exact absurd rfl (quiet proto e)
    | Transport _ _ => exact arrives_transport_keeps_lesson mem run
  | ProbeDue from_ to_ =>
    replace run := (TcpEffect.Tcp.arrive_ready_eq mem s now (.ProbeDue from_ to_)).symm.trans run
    rw [TcpEffect.Tcp.arrive_slow_eq] at run
    obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact step_clock_keeps_lesson mem clock

/-- A call of the application in place keeps the lesson. -/
theorem in_place_keeps_lesson {q : HostQ} {x : HostA} (run : inPlaceCall mem s now q = ok (x, s')) :
    s'.too_big = s.too_big := by
  obtain ⟨call, data⟩ := q
  unfold inPlaceCall at run
  cases call
  case SendWritten =>
    obtain ⟨⟨room, back⟩, wrote, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    rw [host_call_keeps_lesson mem called]
    cases room <;> exact send_room_keeps_lesson mem wrote _
  case ReceiveRead =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact host_call_keeps_lesson mem called
  all_goals
    obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact host_call_keeps_lesson mem called

/-- Every call from a state `Rel` holds of keeps `LessonKept`, if the arrival of an ICMP error does. -/
theorem lesson_keeps (laws : TcpStorageLaws mem) {Rel : HostRel M Bf Rn Rw Ow}
    (taught : ∀ {s s' l h now proto e a}, Rel s l h → LessonKept mem c s l h →
      (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (a, s') →
        LessonKept mem c s' l (h ++ [.below (.Upward (.Error proto e))])) :
    KeepsLog (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf c.deviceMtu.val) (formOf mem c) tcpReadingWithSettle Rel
      (LessonKept mem c) where
  grows es xs _ _ _ kept := kept.append es xs
  arrive {s s' l h now b a} es xs rel kept run _ _ _ := by
    by_cases error : ∃ proto e, b = .Upward (.Error proto e)
    · obtain ⟨proto, e, rfl⟩ := error
      simpa using (taught rel kept run).append es xs
    · exact (kept.of_same (quiet_arrive_keeps_lesson (fun proto e is => error ⟨proto, e, is⟩) run)).append _ _
  offered {s s' l h now b} es rel kept run control _ _ := by
    refine (kept.of_same (quiet_arrive_keeps_lesson ?_ run)).append _ _
    rintro proto e rfl
    obtain control | ⟨_, _, -, -, -, control⟩ := control <;> exact control
  refused rel kept run := by
    obtain rfl := Library.ok_inj ((refused_eq mem _ _ _).symm.trans run)
    exact kept
  call {s s' l h now q x} rel kept run := by
    rcases q with q | ⟨at_, sizes⟩ | ⟨⟩ <;> dsimp only at run <;>
      obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run <;>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    · exact kept.of_same (in_place_keeps_lesson called)
    · rcases settleWith_cases laws called with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨-, ⟨_, rfl⟩, -⟩⟩ | ⟨-, -, -, ⟨_, rfl⟩, -⟩
      · exact kept
      · exact kept.of_same (settle_keeps_lesson mem settle)
      · exact kept.of_same (settle_keeps_lesson mem settle :)
      · exact kept.of_same rfl
    · exact kept.of_same (pull_keeps_lesson mem called)
  pull rel kept run := kept.of_same (pull_keeps_lesson mem run)
  header {_ _ _ _ rq _} := nomatch rq
  wrap {_ _ _ _ _ rq _ _} := nomatch rq
  returned {_ _ _ rq _ _ _} := nomatch rq
  want {_ _ _ _ _ rq} := nomatch rq
  prepare rel kept run := kept.of_same (prepare_keeps_lesson mem run)
  emit es xs _ _ _ _ kept run _ _ := (kept.of_same (emit_keeps_lesson mem run)).append es xs
  unsent es xs _ _ _ kept run _ _ := (kept.of_same (unsent_keeps_lesson mem run)).append es xs
  deferred _ _ _ kept run := kept.of_same (deferred_keeps_lesson mem run)
  unblocked rel kept run := kept.of_same (unblocked_keeps_lesson mem run)
  release kept run := by
    obtain rfl := Library.ok_inj ((release_eq mem _ _ _).symm.trans run)
    exact kept

/-- A lesson taken leaves none. -/
theorem lessonKept_none (none_ : s.too_big = none) : LessonKept mem c s l h :=
  fun t is => by rw [none_] at is; cases is

end TcpLayerAcceptance
