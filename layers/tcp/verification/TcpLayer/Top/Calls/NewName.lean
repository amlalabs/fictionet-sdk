import TcpLayer.Top.Calls.OpenedEntry

/-! # An OPEN gives a new name

The name that an OPEN gives in a step is on no event of the log before it (`named_new`): the OPEN is the first event
of its record. -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

theorem named_new (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    {nm : fictionet_interface_streams.tcp.TcpName} {out : List U8}
    (named : .answer (.inl (.Named nm, out)) ∈ ups xs) :
    subLog (tcpNameId nm) (toHostLog (project l)) = [] := by
  obtain ⟨x, member, opened⟩ := nameGiven_of_answer rel rel' named
  obtain ⟨-, _, base, -⟩ := rel'
  obtain ⟨cs, reads, -⟩ := base.witness
  have openFirst := base.open_first.first (tcpNameId nm)
  have joined := subLog_hostLog_append (tcpNameId nm) (project l) (project es)
  rw [← project_append] at joined
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp member
  have at_ : (subLog (tcpNameId nm) (toHostLog (project (l ++ es))))[
      (subLog (tcpNameId nm) (toHostLog (project l))).length + j]? = some x := by
    rw [joined, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, at_]
  have inside := mem_names_of_conn_mem (Uniq.mem_subLog (List.mem_of_getElem? at_))
  have first := Uniq.open_index_zero (reads.1 _ inside) openFirst (Uniq.passiveFirst_of_hostRules reads.2 _) at_ opened
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_right first)

end TcpTop
