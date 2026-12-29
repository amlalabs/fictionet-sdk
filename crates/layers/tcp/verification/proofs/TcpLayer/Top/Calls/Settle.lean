import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # A settlement: when it clears the row, what it leaves, and its place in the record

`Tcp::settle` is the only call that puts a settlement in TCP's log or history: `settle_calls` finds
each one of the log among the calls and answers of the history. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {at_ : Usize} {did : Bool}

/-- A settlement answers `true` exactly for a place that is over: its row is CLOSED, has no report to
pull, and owes no reset or the host has room for it. When it answers `false` nothing changed. -/
theorem settle_answer (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : Tcp.settle mem s at_ = ok (did, s')) :
    (did = true ↔ PlaceOver mem s at_) ∧ (did = false → s' = s) := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  rcases settle_rows laws (rows.rows.count_ok.imp fun _ => And.left) run with ⟨rfl, same, no⟩ | ⟨rfl, -, yes⟩
  · exact ⟨⟨nofun, fun yes => (no yes).elim⟩, fun _ => same⟩
  · exact ⟨⟨fun _ => yes, fun _ => rfl⟩, nofun⟩

/-- A settlement always returns, with one event in the log, which the row of the place decides
(`SettleEvent`), and the call and its answer in the history. -/
theorem settle_step (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (at_ : Usize) :
    ∃ did s' e, Tcp.settle mem s at_ = ok (did, s') ∧
      SettleEvent mem s at_ did e ∧
      TcpRel mem laws config key cookieKey deviceMtu s' (l ++ [e])
        (h ++ [.above (.call (.inr (.inl at_))), .up (.answer (.inr (.inl did)))]) := by
  obtain ⟨did, s', e, run, event, after, -⟩ := tcp_settle_keeps_open_resolution 0#u64 at_ rel
  exact ⟨did, s', e, run, event, after⟩

/-- The place a settlement of the log was asked for, and its answer. -/
def settlement : TcpSettleEv → Option (Nat × Bool)
  | .settleNoop slot => some (slot, false)
  | .settleClean slot | .settleFlush slot _ _ => some (slot, true)
  | _ => none

/-- The settlements of a log are those of its history: the same places asked for, and the same answers,
in order. So a history without a settlement has none in its log. -/
theorem settle_calls (kept : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h) :
    (l.filterMap settlement).map Prod.fst =
        (aboves h).filterMap (fun | .call (.inr (.inl at_)) => some at_.val | _ => none) ∧
      (l.filterMap settlement).map Prod.snd =
        (ups h).filterMap (fun | .answer (.inr (.inl did)) => some did | _ => none) := by
  constructor
  · have asked (done : List LayerEvSettle) (h : List LayerEvSettle) :
        (tookAbove tcpReadingWithSettle done h).filterMap (fun | .settle slot => some slot | _ => none) =
          (aboves h).filterMap (fun | .call (.inr (.inl at_)) => some at_.val | _ => none) := by
      induction h generalizing done with
      | nil => rfl
      | cons e h ih =>
        rcases e with _ | _ | _ | _ | (⟨⟨⟩, _⟩ | _ | (_ | _ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩) | _ | _ | _ | _ | _ | _ | _ | _ <;>
          (simp only [tookAbove, List.filterMap_append, ih]; rfl)
    rw [← asked [] h, ← kept.above, List.filterMap_flatMap, List.map_filterMap, List.filterMap_eq_flatMap_toList]
    refine List.flatMap_congr fun e _ => ?_
    cases e <;> simp [settlement, tcpForm, openResolutionFormWithSettle, formWithSettle]
  · have up := kept.up
    rw [Rfc.madeUp] at up
    have told : ∀ {ts : List _} {us : List TcpSettleUp}, List.Forall₂ tcpReadingWithSettle.up ts us →
        ts.filterMap (fun | .answer (.inr (.inl did)) => some did | _ => none) =
          us.filterMap (fun | .settled did => some did | _ => none) := by
      intro ts us each
      induction each with
      | nil => rfl
      | @cons t u _ _ one _ ih =>
        rw [List.filterMap_cons, List.filterMap_cons, ih]
        rcases t with _ | (_ | _ | (_ | _ | _)) | _ <;> cases u <;>
          simp_all [tcpReadingWithSettle]
    rw [told up, List.filterMap_flatMap, List.map_filterMap, List.filterMap_eq_flatMap_toList]
    refine List.flatMap_congr fun e _ => ?_
    cases e with
    | pullReport empty => cases empty <;> rfl
    | _ => simp [settlement, tcpForm, openResolutionFormWithSettle, formWithSettle]

end TcpTop

#print axioms TcpTop.settle_answer
#print axioms TcpTop.settle_step
#print axioms TcpTop.settle_calls
