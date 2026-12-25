import TcpLayer.Lemmas.RouteFree
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.NamesGiven
import TcpLayer.Top.Join.ProjectCrossed

/-! # The OPEN of a name

The name that a step answers with is the name of an OPEN that the step took: the record of the name has the sockets
of that call (`opened_entry`). -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

/-- The events of the step gave the name of an answer. -/
theorem nameGiven_of_answer (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    {nm : fictionet_interface_streams.tcp.TcpName} {out : List U8}
    (named : .answer (.inl (.Named nm, out)) ∈ ups xs) : NameGiven (project es) (tcpNameId nm) := by
  have told := (rel.1.step rel'.1).2.2.1
  obtain ⟨i, inside, at_⟩ := List.getElem_of_mem named
  obtain ⟨up, made, reads⟩ : ∃ up ∈ es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).up,
      tcpReadingWithSettle.up (.answer (.inl (.Named nm, out))) up :=
    ⟨_, List.getElem_mem (told.length_eq ▸ inside), at_ ▸ told.get inside (told.length_eq ▸ inside)⟩
  cases up <;> try exact reads.elim
  obtain rfl := reads
  exact nameGiven_of_named (base_up.mp made)

/-- What crossed from above is no OPEN, or it is an OPEN call with its sockets. -/
private theorem opens_or_not {told : List (Told _ TcpSettleAnswer _)} {w : Asked _ _ TcpSettleCall} {a : Above}
    (reads : .base a = tcpReadingWithSettle.above told w) :
    asksOpen a = false ∨ ∃ sockets ask, a = .opens sockets ask ∧ ∃ call, w = .call (.inl call) := by
  cases w with
  | unit rq _ | request rq => exact nomatch rq
  | refusal _ => obtain rfl := TcpSettleAbove.base.inj reads; exact .inl rfl
  | call asked =>
    rcases asked with ⟨call, data⟩ | _ | _ <;> try (cases reads; done)
    obtain rfl := TcpSettleAbove.base.inj reads
    cases call with
    | OpenActive | OpenPassive => exact .inr ⟨_, _, rfl, _, rfl⟩
    | Set _ setting =>
      left
      change asksOpen (.call _ (tcpSettingAsk setting)) = false
      unfold tcpSettingAsk
      (repeat' split) <;> rfl
    | _ => exact .inl rfl

/-- **The name that a step answers with** is on the entry of an OPEN that the step took, with the sockets that the
reading gives that call. -/
theorem opened_entry (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    {nm : fictionet_interface_streams.tcp.TcpName} {out : List U8}
    (named : .answer (.inl (.Named nm, out)) ∈ ups xs) :
    ∃ call pair opens user t, .above (.call (.inl call)) ∈ xs ∧
      tcpReading.above [] (.call call) = .opens opens user.toAsk ∧
      .conn (tcpNameId nm) ⟨pair, some opens, .entry (.user t user)⟩ ∈ toHostLog (project es) := by
  obtain ⟨⟨pair, opens, ev⟩, member, opened⟩ := nameGiven_of_answer rel rel' named
  obtain ⟨t, user, rfl⟩ : ∃ t user, ev = .entry (.user t user) := by
    unfold TcpProtoSpec.Ev.isOpen at opened
    split at opened <;> first | exact ⟨_, _, ‹_›⟩ | cases opened
  have crossed := (rel.1.step rel'.1).2.1 ▸ base_above.mpr
    (List.mem_flatMap.mpr ⟨_, host_of_open member opened, List.mem_singleton_self _⟩)
  obtain ⟨_, w, inside, reads⟩ | none_ := TcpLayerTopRouteFree.mem_tookAbove _ _ _ crossed
  · obtain none_ | ⟨_, _, is, call, rfl⟩ := opens_or_not reads
    · cases opens <;> cases user <;> first | (cases opened; done) | cases none_
    · cases opens with
      | some opens =>
        exact ⟨call, pair, opens, user, t, inside, (TcpSettleAbove.base.inj reads).symm, Uniq.mem_subLog member⟩
      | none => cases is
  · cases none_

#print axioms opened_entry

end TcpTop
