import TcpLayer.Top.Join.HoldersInPlace
import TcpLayer.Top.Ran.Walk

/-! # Who holds each row, step by step

Only a call of the host changes who holds a row. `RowStep.holders` says it of one step, and `TcpTop.CallsRan.each` carries
a relation over a run that every such step has. `TcpTop.CallsRan.split` takes a run apart at one of its calls. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls
open TcpRan (RowStep)

set_option autoImplicit false

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host next last : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {events : List LayerEvSettle}

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

namespace TcpRan

theorem RowStep.holders {one : Ran} (step : RowStep mem laws deviceMtu opens now host one next) :
    HoldersKept mem host next ∧ next.owed_len = host.owed_len ∨
      ∃ memoryOf c, one = [c] ∧ (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call host now c.1 = ok (c.2, next) := by
  cases step with
  | call _ _ ran => exact .inr ⟨_, _, rfl, ran⟩
  | room held => exact .inl ⟨(RowsKept.of_rowsHeld held).holders, rfl⟩
  | sent room place _ ran _ same =>
    exact .inl ⟨((RowsKept.of_rowsHeld room).holders.trans (RunsKept.of_send_written laws place ran rfl).holders).trans
      (RowsKept.of_rowsHeld same).holders, rfl⟩
  | received place _ _ _ consumed => exact .inl ⟨.of_consume laws place consumed rfl, rfl⟩
  | refused _ _ same =>
    have clock : RowsKept mem host { host with clock := TcpLayerStepClock.effNow host now } := .of_rows rfl
    exact .inl ⟨clock.holders.trans (RowsKept.of_rowsHeld same).holders, rfl⟩

theorem RowStep.one {one : Ran} (step : RowStep mem laws deviceMtu opens now host one next) : one = [] ∨ ∃ c, one = [c] := by
  cases step <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

end TcpRan

namespace TcpTop

/-- A relation that the calls of a run have, and every step that changes who holds no row, holds from the first host to the
last. -/
theorem CallsRan.each {R : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop} {calls : Ran}
    (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (kept : ∀ {a b}, HoldersKept mem a b → b.owed_len = a.owed_len → R a b)
    (asked : ∀ {a b log events memoryOf} {c : TcpSettleCall × TcpSettleAnswer}, c ∈ calls →
      TcpRel mem laws config key cookieKey deviceMtu a log events →
      (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call a now c.1 = ok (c.2, b) → R a b) : R host last := by
  refine ran.walk live (P := fun host _ _ rest => rest ⊆ calls → R host last) (fun _ _ => kept (.refl _) rfl)
    (fun live did _ _ _ ih here => ?_) (List.Subset.refl _)
  obtain ⟨first, later⟩ := List.append_subset.mp here
  refine trans ?_ (ih later)
  rcases did.holders with ⟨held, owed⟩ | ⟨_, _, rfl, called⟩
  · exact kept held owed
  · exact asked (first (List.mem_singleton_self _)) live called

/-- A run taken apart at one of its calls. -/
theorem CallsRan.split {pre post : Ran} {c : TcpSettleCall × TcpSettleAnswer}
    (ran : CallsRan mem deviceMtu opens now host (pre ++ c :: post) last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) :
    ∃ mid next before es, CallsRan mem deviceMtu opens now host pre mid ∧
      TcpRel mem laws config key cookieKey deviceMtu mid (log ++ before) (events ++ callEvents pre) ∧
      RowStep mem laws deviceMtu opens now mid [c] next ∧
      TcpRan.Onward mem laws config key cookieKey deviceMtu now mid (log ++ before) (events ++ callEvents pre) [c] es next ∧
      CallsRan mem deviceMtu opens now next post last := by
  refine ran.walk live (P := fun host log events calls => ∀ pre, calls = pre ++ c :: post →
    ∃ mid next before es, CallsRan mem deviceMtu opens now host pre mid ∧
      TcpRel mem laws config key cookieKey deviceMtu mid (log ++ before) (events ++ callEvents pre) ∧
      RowStep mem laws deviceMtu opens now mid [c] next ∧
      TcpRan.Onward mem laws config key cookieKey deviceMtu now mid (log ++ before) (events ++ callEvents pre) [c] es next ∧
      CallsRan mem deviceMtu opens now next post last)
    (fun _ pre is => by cases pre <;> cases is) (fun {host next log events one es more} live did made onward rest ih pre is => ?_)
    _ rfl
  have later {before : Ran} (is : more = before ++ c :: post) (whole : pre = one ++ before) :
      ∃ mid next before es, CallsRan mem deviceMtu opens now host pre mid ∧
        TcpRel mem laws config key cookieKey deviceMtu mid (log ++ before) (events ++ callEvents pre) ∧
        RowStep mem laws deviceMtu opens now mid [c] next ∧
        TcpRan.Onward mem laws config key cookieKey deviceMtu now mid (log ++ before) (events ++ callEvents pre) [c] es next ∧
        CallsRan mem deviceMtu opens now next post last := by
    obtain ⟨mid, last, steps, es', first, there, called, onward', rest⟩ := ih before is
    subst whole
    exact ⟨mid, last, es ++ steps, es', made.trans first, by simpa only [callEvents_append, List.append_assoc] using there,
      called, by simpa only [callEvents_append, List.append_assoc] using onward', rest⟩
  rcases did.one with rfl | ⟨_, rfl⟩
  · exact later is rfl
  cases pre with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj is
    exact ⟨host, next, [], es, .nil host, by simpa [callEvents] using live, did, by simpa [callEvents] using onward, rest⟩
  | cons _ _ =>
    obtain ⟨rfl, same⟩ := List.cons.inj is
    exact later same rfl

end TcpTop
