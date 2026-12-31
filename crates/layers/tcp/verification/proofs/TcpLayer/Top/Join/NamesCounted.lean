import TcpLayer.Top.Join.NamesOpened
import TcpLayer.Top.Join.RowNamed

/-! # The number of a name is at most the count of the names given

An OPEN numbers its name one above the last (RFC 9293 3.9.1.1, "local connection name"), so the host's generation is
at most the count of the OPENs that got a name (`Counted.generation_le`).

`Counted.step` is the frame: a step gives no name above the next, and gives up none that is new to the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

def isName : Up → Bool
  | .named _ => true
  | _ => false

variable {l es : List (CallsEv Msg)}

/-- How many OPENs of the log were answered with a name. -/
def namesGiven (l : List (CallsEv Msg)) : Nat :=
  (l.flatMap CallsEv.up).countP isName

/-- The number of each name in the log is at most the count of the names given. -/
def Counted (l : List (CallsEv Msg)) : Prop :=
  ∀ nm ∈ names (toHostLog l), nm % 2 ^ 64 ≤ namesGiven l

theorem Counted.nil : Counted [] := nofun

theorem Counted.step (counted : Counted l) (opened : Opened (l ++ es))
    (none_ : ∀ nm, nm % 2 ^ 64 ≠ 0 → nm ∉ names (toHostLog l) → NoneGiveUp es nm)
    (next : ∀ nm, NameGiven es nm → nm % 2 ^ 64 ≤ namesGiven l + 1) : Counted (l ++ es) := by
  intro nm inside
  have more : namesGiven (l ++ es) = namesGiven l + namesGiven es := by
    unfold namesGiven; rw [List.flatMap_append, List.countP_append]
  by_cases zero : nm % 2 ^ 64 = 0
  · exact zero ▸ Nat.zero_le _
  by_cases old : nm ∈ names (toHostLog l)
  · exact (counted nm old).trans (more ▸ Nat.le_add_right _ _)
  rcases opened nm inside with given | ⟨_, x, _, split, ⟨e, is, gives⟩, -⟩
  · have new := (nameGiven_append.mp given).resolve_left fun was => old (mem_names_of_nameGiven was)
    have : 0 < namesGiven es := List.countP_pos_iff.mpr ⟨_, named_of_nameGiven new, rfl⟩
    have := next nm new
    omega
  · rw [subLog_hostLog_append, subLog_nil_of_not_mem_names old, List.nil_append] at split
    exact nomatch gives.symm.trans (none_ nm zero old x (split ▸ by simp) e is)

theorem tcpNameId_mod (who : fictionet_interface_streams.tcp.TcpName) : tcpNameId who % 2 ^ 64 = who.generation.val := by
  have small : who.generation.val < 2 ^ 64 := who.generation.hBounds
  unfold tcpNameId
  omega

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv}

theorem Counted.generation_le (counted : Counted l) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    s.generation.val ≤ namesGiven l := by
  obtain ⟨_, _, rows, _⟩ := rel.witness
  by_cases none_ : s.generation = 0#u64
  · rw [none_]; exact Nat.zero_le _
  · obtain ⟨_, given⟩ := rows.gen_given none_
    exact (tcpNameId_mod _).ge.trans (counted _ given)

#print axioms Counted.step
#print axioms Counted.generation_le

end TcpLayerTopJoin
