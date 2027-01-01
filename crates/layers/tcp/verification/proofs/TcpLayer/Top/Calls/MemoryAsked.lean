import TcpLayer.Lemmas.RouteFree
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.PlacesAfter
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # Behind new memory of a place is a call that brought it

An entry of the log that gives a place memory is there because a settlement of the step came with that memory
(`fitted_asked`), and a settlement that was done and came with memory has one (`entry_fitted`). So a step without one leaves every connection and every place the memory it had (`after_unasked`).

The next connection of a place takes the memory of the row there, so the log has that size under the number 0, which no
connection has (`row_places_unnumbered`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

theorem fitted_asked (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    {e : TcpSettleEv} (member : e ∈ es) {slot : Nat} {memory : RowPlaces} (fitted : e.fitted slot = some memory) :
    ∃ at_ : Usize, at_.val = slot ∧ .above (.call (.inr (.inl (at_, some memory)))) ∈ xs := by
  have asked : .settle slot (some memory) ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above :=
    List.mem_flatMap.mpr ⟨e, member, by
      cases e <;> simp only [TcpSettleEv.fitted, reduceCtorEq, Option.ite_none_right_eq_some] at fitted <;>
        obtain ⟨rfl, same⟩ := fitted <;> cases same <;> exact List.mem_singleton_self _⟩
  obtain ⟨_, w, inside, reads⟩ | none_ :=
    TcpLayerTopRouteFree.mem_tookAbove _ _ _ ((rel.1.step rel'.1).2.1 ▸ asked)
  · match w with
    | .unit rq _ | .request rq => exact nomatch rq
    | .call (.inl _) | .call (.inr (.inr _)) | .refusal _ => cases reads
    | .call (.inr (.inl (at_, _))) => cases reads; exact ⟨at_, rfl, inside⟩
  · cases none_

/-- What a settlement on the log answered is what the one call of the step answered. -/
private theorem settled_answer {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call question), .up (.answer answer)]))
    {e : TcpSettleEv} (member : e ∈ es) {did : Bool}
    (settled : .settled did ∈ (tcpForm config key cookieKey deviceMtu).up e) : answer = .inr (.inl did) := by
  have done : .settled did ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).up := List.mem_flatMap.mpr ⟨e, member, settled⟩
  obtain ⟨_, _, one, none_, ups⟩ := List.forall₂_cons_left_iff.mp (rel.1.step rel'.1).2.2.1
  obtain rfl := List.forall₂_nil_left_iff.mp none_
  rw [show es.flatMap _ = _ from ups] at done
  cases List.mem_singleton.mp done
  match answer with
  | .inl _ | .inr (.inr .Nothing) | .inr (.inr .Taken) | .inr (.inr (.Up _)) => exact one.elim
  | .inr (.inl _) => exact congrArg _ (congrArg _ one)

/-- Behind the memory that one call gave a place is a settlement that came with it and was done. -/
theorem fitted_entry {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call question), .up (.answer answer)]))
    {e : TcpSettleEv} (member : e ∈ es) {slot : Nat} {memory : RowPlaces} (fitted : e.fitted slot = some memory) :
    ∃ at_ : Usize, at_.val = slot ∧ question = .inr (.inl (at_, some memory)) ∧ answer = .inr (.inl true) := by
  obtain ⟨at_, is, asked⟩ := fitted_asked rel rel' member fitted
  obtain rfl : _ = question := by simpa using asked
  exact ⟨at_, is, rfl, settled_answer rel rel' member (by
    cases e <;> first | exact List.mem_singleton_self _ | cases fitted)⟩

/-- A settlement that was done and came with memory puts it on the log. -/
theorem entry_fitted {at_ : Usize} {memory : RowPlaces} (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inr (.inl (at_, some memory)))), .up (.answer (.inr (.inl true)))])) :
    ∃ e ∈ es, e.fitted at_.val = some memory := by
  have asked : .settle at_.val (some memory) ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above :=
    (rel.1.step rel'.1).2.1 ▸ List.mem_singleton_self _
  obtain ⟨e, member, here⟩ := List.mem_flatMap.mp asked
  refine ⟨e, member, ?_⟩
  cases e with
  | settleNoop => cases settled_answer rel rel' member (List.mem_singleton_self _)
  | settleClean | settleFlush | settleWaits => cases List.mem_singleton.mp here; exact ite_eq_left rfl
  | base _ =>
    obtain ⟨_, -, no⟩ := List.mem_map.mp here
    cases no
  | pullReport _ => cases List.mem_singleton.mp here

theorem after_unasked (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ at_ memory, .above (.call (.inr (.inl (at_, some memory)))) ∉ xs) :
    config.after (l ++ es) = config.after l :=
  after_append_quiet config fun _ member _ => Option.eq_none_iff_forall_ne_some.mpr fun memory fitted =>
    have ⟨at_, _, asked⟩ := fitted_asked rel rel' member fitted
    none_ at_ memory asked

theorem row_places_unnumbered (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {slot : Usize}
    {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row)) :
    rowPlaces mem s.rows slot.val = (config.after l).places (tcpNameId ⟨slot, 0#u64⟩) := by
  have ⟨_, base, _⟩ := rel.2
  have ⟨_, _, rows, _⟩ := base.witness
  exact (TcpLayerTopStart.rowPlaces_of_read laws read).trans
    (rows.rows.ungiven_places slot row (slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read) _ (.inl rfl)).symm

end TcpTop
