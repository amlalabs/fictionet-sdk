import LayerRfc.Restrict
import TcpLayer.Top.Calls.ListenersNumbered

/-! # The numbers of the connections of listeners through a run of calls

`ListenersStood start l₀ s l`: the host went from `start` at the log `l₀` to `s` at the log `l` while its clock showed the microseconds
that it shows at `s`, and `ListenersNumbered` goes on if the host sends no cookies. Every call keeps this (`listeners_stand_keeps`), so it
stands beside the relation of the host in a composition of layers. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {start s s' : Tcp M Bf Rn Rw Ow}
  {l₀ l es : List TcpSettleEv} {h xs : List LayerEvSettle}

/-- What `ListenersNumbered` says goes on from `start` at the log `l₀` to `s` at the log `l`. -/
def ListenersStood (mem : memory.Memory M Bf Rn Rw Ow) (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (start : Tcp M Bf Rn Rw Ow) (l₀ : List TcpSettleEv) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) : Prop :=
  cookieKey = none → ∀ micros, (∀ n, (toHostLog (project l₀)).length ≤ n → micros n = s.micros) →
    ListenersNumbered mem config key cookieKey deviceMtu micros start l₀ → ListenersNumbered mem config key cookieKey deviceMtu micros s l

private theorem length_mono : (toHostLog (project l)).length ≤ (toHostLog (project (l ++ es))).length := by
  rw [project_append, toHostLog_append, List.length_append]; exact Nat.le_add_right _ _

theorem ListenersStood.of_kept (kept : ListenersKept mem s s') :
    ListenersStood mem config key cookieKey deviceMtu s l s' (l ++ []) := by
  rw [List.append_nil]; exact fun _ _ _ numbered => numbered.kept kept

theorem ListenersStood.trans {mid : Tcp M Bf Rn Rw Ow} {es₁ es₂ : List TcpSettleEv}
    (first : ListenersStood mem config key cookieKey deviceMtu start l₀ mid (l₀ ++ es₁)) (same : s.micros = mid.micros)
    (next : ListenersStood mem config key cookieKey deviceMtu mid (l₀ ++ es₁) s (l₀ ++ es₁ ++ es₂)) :
    ListenersStood mem config key cookieKey deviceMtu start l₀ s (l₀ ++ es₁ ++ es₂) := fun plain micros shown numbered =>
  next plain micros (fun n late => shown n (length_mono.trans late)) (first plain micros (fun n late => (shown n late).trans same) numbered)

/-- `ListenersStood` while the clock shows the same microseconds. -/
structure ListenersStand (mem : memory.Memory M Bf Rn Rw Ow) (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (start : Tcp M Bf Rn Rw Ow) (l₀ : List TcpSettleEv) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop where
  logged : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h
  micros : s.micros = start.micros
  within : (toHostLog (project l₀)).length ≤ (toHostLog (project l)).length
  stood : ListenersStood mem config key cookieKey deviceMtu start l₀ s l

theorem ListenersStand.refl (logged : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h) :
    ListenersStand mem config key cookieKey deviceMtu s l s l h := ⟨logged, rfl, le_rfl, fun _ _ _ => id⟩

theorem ListenersStand.trans {mid : Tcp M Bf Rn Rw Ow} {es₁ es₂ : List TcpSettleEv} {h' : List LayerEvSettle}
    (first : ListenersStand mem config key cookieKey deviceMtu start l₀ mid (l₀ ++ es₁) h)
    (next : ListenersStand mem config key cookieKey deviceMtu mid (l₀ ++ es₁) s (l₀ ++ es₁ ++ es₂) h') :
    ListenersStand mem config key cookieKey deviceMtu start l₀ s (l₀ ++ es₁ ++ es₂) h' :=
  ⟨next.logged, next.micros.trans first.micros, first.within.trans next.within, first.stood.trans next.micros next.stood⟩

section Keeps

variable (stand : ListenersStand mem config key cookieKey deviceMtu start l₀ s l h)
include stand

theorem ListenersStand.kept (kept : ListenersKept mem s s') : ListenersStand mem config key cookieKey deviceMtu start l₀ s' l h :=
  ⟨stand.logged, kept.micros.trans stand.micros, stand.within, fun plain micros shown numbered =>
    (stand.stood plain micros (fun n late => (shown n late).trans kept.micros) numbered).kept kept⟩

theorem ListenersStand.grows (rel : TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) (h ++ xs))
    (deaf : NoneHeard xs) (quiet : NoneDown xs) :
    ListenersStand mem config key cookieKey deviceMtu start l₀ s (l ++ es) (h ++ xs) :=
  ⟨rel.1, stand.micros, stand.within.trans length_mono, fun plain micros shown numbered =>
    (stand.stood plain micros shown numbered).grows plain stand.logged rel deaf quiet⟩

theorem ListenersStand.arrive (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {b answer}
    (run : (tcpTakes mem).arrive s now b = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (one : (belows xs).length ≤ 1) (quiet : NoneDown xs)
    (at_ : (tcpForm config key cookieKey deviceMtu).At ((tcpForm config key cookieKey deviceMtu).clock l now) es) :
    ListenersStand mem config key cookieKey deviceMtu start l₀ s' (l ++ es) (h ++ xs) :=
  have same := (NumbersKept.of_arrive (scope := ⟨0, True, True, True⟩) laws (Nat.zero_le _) run).choice.micros
  ⟨rel'.1, same.trans stand.micros, stand.within.trans length_mono, fun plain micros shown numbered =>
    (stand.stood plain micros (fun n late => (shown n late).trans same) numbered).arrive plain
      (fun n late => (shown n (stand.within.trans late)).trans same) rel run rel' one quiet at_⟩

theorem ListenersStand.segment (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (deaf : NoneHeard xs)
    (step : RowsRel mem (SegmentStep s) s s') (held : HoldersKept mem s s') (numbers : NumbersKept mem Untaking s s') :
    ListenersStand mem config key cookieKey deviceMtu start l₀ s' (l ++ es) (h ++ xs) :=
  have kept := ListenersKept.of_numbers numbers held
  ⟨rel'.1, kept.micros.trans stand.micros, stand.within.trans length_mono, fun plain micros shown numbered =>
    (stand.stood plain micros (fun n late => (shown n late).trans kept.micros) numbered).segment plain rel rel' deaf step held kept⟩

end Keeps

/-- Every call keeps `ListenersStand`. -/
theorem listeners_stand_keeps {Rel : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop}
    (tcp : ∀ {s l h}, Rel s l h → TcpRel mem laws config key cookieKey deviceMtu s l h) :
    KeepsLog (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf deviceMtu) (tcpForm config key cookieKey deviceMtu)
      tcpReadingWithSettle Rel (ListenersStand mem config key cookieKey deviceMtu start l₀) where
  grows _ _ rel deaf quiet stand := stand.grows (tcp rel) deaf quiet
  arrive es xs rel stand run quiet none_ next := by
    obtain rfl := TcpEffect.takes_arrive_answer_done run
    obtain ⟨rel', at_⟩ := next nofun
    have nothing : belows xs = [] := List.filterMap_eq_nil_iff.mpr fun x inside => by cases x <;> first | rfl | exact (quiet _ inside).elim
    exact stand.arrive (tcp rel) run (tcp rel') (by simp [belows, Ev.asBelow] at nothing ⊢; simpa using nothing)
      (fun item inside => none_ item ((List.mem_cons.mp inside).resolve_left nofun)) at_
  offered es rel stand run _ rel' at_ :=
    stand.arrive (tcp rel) run (tcp rel') (Nat.zero_le _) (fun _ inside => by simp at inside) at_
  refused _ stand run := by
    obtain rfl := Library.ok_inj ((refused_eq mem _ _ _).symm.trans run)
    exact stand
  call rel stand run := stand.kept (.of_call (tcp rel) run)
  pull rel stand run := stand.kept (.of_numbers (.of_pull laws (rows_counted (tcp rel)) run) (RunsKept.of_pull laws run).holders)
  header {_ _ _ _ rq _} := nomatch rq
  wrap {_ _ _ _ _ rq _ _} := nomatch rq
  returned {_ _ _ rq _ _ _} := nomatch rq
  want {_ _ _ _ _ rq} := nomatch rq
  prepare rel stand run :=
    stand.kept (.of_numbers (.of_prepare laws (rows_counted (tcp rel)) (Nat.zero_le _) run) (RunsKept.of_prepare laws run).holders)
  emit _ _ rel₀ prep len rel stand run rel' deaf := by
    have ⟨_, _, base, _⟩ := tcp rel₀
    exact stand.segment (tcp rel) (tcp rel') deaf (SegmentStep.of_emit base prep len run) (RunsKept.of_emit laws run).holders
      (.of_emit laws run)
  unsent _ _ rel₀ prep rel stand run rel' deaf := by
    have ⟨_, _, base, _⟩ := tcp rel₀
    exact stand.segment (tcp rel) (tcp rel') deaf (SegmentStep.of_unsent base prep run) (RunsKept.of_unsent laws run).holders
      (.of_unsent laws (rows_counted (tcp rel)) run)
  deferred _ _ rel stand run :=
    stand.kept (.of_numbers (.of_deferred laws (rows_counted (tcp rel)) run) (RunsKept.of_deferred laws run).holders)
  unblocked rel stand run :=
    stand.kept (.of_numbers (.of_unblocked laws (rows_counted (tcp rel)) run) (RunsKept.of_unblocked laws run).holders)
  release stand run := by
    obtain rfl := Library.ok_inj ((release_eq mem _ _ _).symm.trans run)
    exact stand

#print axioms listeners_stand_keeps

end TcpTop
