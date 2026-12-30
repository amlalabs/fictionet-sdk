import LayerTcpAcceptance.BelowCalls
import LayerTcpAcceptance.BelowReads
import LayerTcpAcceptance.LessonTold
import LayerTcpAcceptance.PlaceRoom
import TcpLayer.Lemmas.NoHangs.Fixed.HeldTextWaits
import TcpLayer.Lemmas.NoHangs.Fixed.Resolution
import TcpLayer.Top.Calls.HeldTextWaits

/-! # What the layers below say, and what changes nothing the log shows

`BelowOk` (`StackCalls`), of the functions that run and on `LessonRel`: each of these steps keeps the
relation of `sized_meets` and leaves the lesson the host holds as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerNoHangs

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A step that keeps `SizedRel` and the lesson keeps `LessonRel`. -/
theorem LessonRel.step (given : LessonRel mem laws c s l h) {es : List TcpSettleEv} {xs : List LayerEvSettle}
    (kept : SizedRel mem laws c s' (l ++ es) (h ++ xs)) (same : s'.too_big = s.too_big) :
    LessonRel mem laws c s' (l ++ es) (h ++ xs) :=
  ⟨kept, (given.2.of_same same).append es xs⟩

/-- A step that keeps `GivesRel` and the arenas keeps `SizedRel`. -/
theorem SizedRel.of_gives (given : SizedRel mem laws c s l h) {es : List TcpSettleEv} {xs : List LayerEvSettle}
    (gives : GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s' (l ++ es) (h ++ xs))
    (arenas : ∀ start, Fixed mem start s → Fixed mem start s') :
    SizedRel mem laws c s' (l ++ es) (h ++ xs) :=
  let ⟨_, start, made, kept⟩ := given
  ⟨gives, start, made, arenas start kept⟩

theorem below_ok (given : LessonRel mem laws c s l h) :
    BelowOk mem (stackFns mem) (tcpTakes mem) c (LessonRel mem laws c) s l h := by
  refine ⟨fun who => ?_, ?_, learned_answers given, fun now => ?_, fun now token hd s₁ nonzero prepared => ?_,
    fun now token nonzero => ?_⟩
  · obtain ⟨o, back, run, left⟩ := given.1.roomOk who
    have same := TcpEffect.PathLesson.send_room_keeps_lesson mem run
    refine ⟨o, back, run, ?_⟩
    cases o with
    | none => exact ⟨left, given.2.of_same (same _)⟩
    | some _ => exact fun first' second' first second => ⟨left first' second' first second, given.2.of_same (same _)⟩
  · obtain ⟨_, run, kept⟩ := given.1.setMtu
    rw [setDeviceMtu given.1.1.1] at run
    obtain rfl := Library.ok_inj run
    exact ⟨s, setDeviceMtu given.1.1.1, given⟩
  · obtain ⟨s', es, run, rows, rel, at_, onTime⟩ := held_text_waits_step given.1.1.1 now
    have gives := given.1.1.of_quiet (es := es) (xs := []) (by rwa [List.append_nil]) rows.holders nofun
    have kept := given.step (given.1.of_gives gives fun _ arenas => arenas.kept (held_text_waits_kept laws run (Nat.zero_le _) (.refl _)))
      ((TcpEffect.held_text_waits_effect mem).mp run).too_big
    rw [List.append_nil] at kept
    dsimp only [formOf]
    rw [settleForm_clock]
    exact ⟨s', es, run, kept, at_, onTime⟩
  · obtain ⟨row, marked, next, es, isRow, waited, deferred, kept, at_, onTime, named⟩ :=
      given.1.1.putOff nonzero prepared
    refine ⟨row, marked, next, es, isRow, waited, deferred, given.step (given.1.of_gives kept fun start arenas => ?_) ?_,
      at_, onTime, named⟩
    · obtain ⟨⟨⟨-, _, base⟩, -⟩, -⟩ := given.1
      have chosen := (keeps_fixed_settle (laws := laws) (deviceMtu := c.deviceMtu.val) start).prepare
        ⟨_, _, base.1⟩ arenas prepared
      exact deferred_fixed laws (chosen.kept (.of_waiting laws (.refl _) waited)) deferred
    · rw [TcpEffect.PathLesson.deferred_keeps_lesson mem deferred,
        ← TcpEffect.PathLesson.prepare_keeps_lesson mem prepared]
      rcases TcpEffect.waiting_v6_effect mem waited with rfl | ⟨_, _, _, _, rfl⟩ <;> rfl
  · obtain ⟨next, told, run, from_, kept⟩ := given.1.1.failed now nonzero
    refine ⟨next, told, run, given.step
      (given.1.of_gives kept fun _ arenas => arenas.kept (.of_failed laws (.refl _) run)) ?_,
      fun cs reads => toldOk given.1.1 reads from_⟩
    rw [Library.ok_inj (run.symm.trans (TcpEffect.failed_v6_reads mem (now := now) rfl rfl run))]

end TcpLayerAcceptance
