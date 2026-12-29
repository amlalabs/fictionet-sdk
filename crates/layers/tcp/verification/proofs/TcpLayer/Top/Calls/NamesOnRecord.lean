import TcpLayer.Top.Calls.Relation

/-! # The host's generation is at most the count of the names it answered with

An OPEN "returns a local connection name to the user" (RFC 9293 3.9.1.1), and only that moves the host's generation. So
once the generation is the last, as many OPENs on record got a name (`TcpRel.generation_le`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

/-- An answer that names a connection. -/
def namedAnswer : LayerEvSettle → Bool
  | .up (.answer (.inl (.Named _, _))) => true
  | _ => false

private def isNameUp : TcpSettleUp → Bool
  | .base u => isName u
  | _ => false

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

private theorem namesGiven_project (l : List TcpSettleEv) :
    (l.flatMap (tcpForm config key cookieKey deviceMtu).up).countP isNameUp = namesGiven (project l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have more : namesGiven (project (e :: l)) = namesGiven e.toBase + namesGiven (project l) := by
      simp only [namesGiven, project, List.flatMap_cons, List.flatMap_append, List.countP_append]
    rw [List.flatMap_cons, List.countP_append, ih, more]
    congr 1
    cases e with
    | base e =>
      change ((CallsEv.up e).map TcpSettleUp.base).countP isNameUp =
        (([e] : List (CallsEv _)).flatMap CallsEv.up).countP isName
      rw [List.countP_map, List.flatMap_singleton]
      rfl
    | pullReport empty => cases empty <;> rfl
    | _ => rfl

private theorem names_le {ts us} (read : List.Forall₂ tcpReadingWithSettle.up ts us) :
    us.countP isNameUp ≤ ts.countP fun t => namedAnswer (.up t) := by
  induction read with
  | nil => exact Nat.le_refl _
  | @cons t u _ _ read _ ih =>
    have one : isNameUp u = true → namedAnswer (.up t) = true := by
      cases u with
      | base u =>
        cases u with
        | named _ => unfold tcpReadingWithSettle tcpReading at read; grind [namedAnswer]
        | _ => exact nofun
      | _ => exact nofun
    simp only [List.countP_cons]
    grind

private theorem ups_named (h : List LayerEvSettle) :
    ((ups h).countP fun t => namedAnswer (.up t)) = h.countP namedAnswer := by
  rw [ups, List.countP_filterMap]
  exact List.countP_congr fun e _ => by cases e <;> rfl

/-- The generation counts the OPENs that got a name: it is no more than the names the host answered with. -/
theorem TcpRel.generation_le (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    s.generation.val ≤ h.countP namedAnswer := by
  obtain ⟨kept, _, base, names, -⟩ := rel
  calc s.generation.val
    _ ≤ namesGiven (project l) := names.counted.generation_le base.toRel
    _ = _ := (namesGiven_project l).symm
    _ ≤ _ := names_le kept.up
    _ = _ := ups_named h

#print axioms TcpRel.generation_le

end TcpTop
