import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.RecordOpened

/-! # The record of an active OPEN has no segment rebuilt from a SYN cookie

A cookie opens a connection on a record in LISTEN alone (`CookieOpensOk`), so its passive OPEN is on the record. A
record has one OPEN (`Uniq.open_index_zero`): none is both (`not_rebuilt`). -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A record in LISTEN has the passive OPEN that awaits there. -/
theorem passive_of_holds {Message : Type} {cs : Nat → List (Inc Message)} {pre : List (HostEv Message)} {nm : Nat}
    {w : Lookup.Awaits Address} (holds : Holds cs pre nm (.listen w)) :
    ∃ x ∈ subLog nm pre, x.ev.isOpen = true ∧ x.opens = some (.passive w) := by
  have awaits : awaitsAt nm pre = some w := by
    unfold Holds recordAt stateOf at holds
    grind
  obtain ⟨x, member, reads⟩ := List.mem_filterMap.mp (List.mem_of_getLast? awaits)
  exact ⟨x, member, by grind⟩

theorem not_rebuilt (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Option Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive here b route))⟩ ∈
      toHostLog (project l))
    {x : Tagged Msg} (entry : .conn nm x ∈ toHostLog (project l)) (e : Entry Msg) : x.ev ≠ .rebuilt e := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, -, -⟩ := base.witness
  have record := reads.1 nm (mem_names_of_conn_mem entry)
  have first {y : Tagged Msg} (member : .conn nm y ∈ toHostLog (project l)) (isOpen : y.ev.isOpen = true) :
      (subLog nm (toHostLog (project l)))[0]? = some y := by
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp (TcpLayerCookie.mem_subLog_of_conn_mem' member)
    obtain rfl := Uniq.open_index_zero record (base.open_first.first nm)
      (Uniq.passiveFirst_of_hostRules reads.2 nm) place isOpen
    exact place
  have none_ {i : Nat} {y : Tagged Msg} {r : Rx} {m : RecvMore}
      (place : (toHostLog (project l))[i]? = some (.conn nm y)) : y.ev ≠ .rebuilt (.received r m) := fun is => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, w, -, -, -, -, -, -, -, -, -, holds, -⟩ :=
      reads.2.cookieOpensOk.1 i nm y r m place is
    obtain ⟨z, member, isOpen, passive⟩ := passive_of_holds holds
    cases (first opened rfl).symm.trans (first (List.mem_of_mem_take (Uniq.mem_subLog member)) isOpen)
    cases passive
  intro is
  obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp entry
  rcases reads.2.cookieOpensOk.2 i nm x e place is with ⟨_, _, rfl⟩ | ⟨_, _, rfl, -, _, _, _, before, was⟩
  · exact none_ place is
  · exact none_ before was

#print axioms not_rebuilt

end TcpTop
