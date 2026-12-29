import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Join.WaitersHeld

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopArriveOver TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The records step and the explanation of any wait retired by that step. -/
abbrev WaitRecords (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (before : Tcp M Bf Rn Rw Ow) (cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)) (log : List (CallsEv Msg))
    (after : Tcp M Bf Rn Rw Ow) (grown : List (CallsEv Msg)) (crossed : List LayerEv) : Prop :=
  (TcpTopRel mem laws config key cookieKey deviceMtu after grown crossed ∧
    RecordsStep mem laws config key cookieKey deviceMtu before cs after grown) ∧
    RetiresWaits mem before after (grown.drop log.length)

/-- Bumping a row's clock keeps each slot's name and wait marker. -/
theorem rowMarkers_of_bump {before after : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {log : List (CallsEv Msg)} {h : List LayerEv}
    (bump : RowBumpAt mem laws config key cookieKey deviceMtu before cs after log h) :
    RowsRel mem (fun i old row => slotRecordId i row = slotRecordId i old ∧
      row.incarnation.wait_v6 = old.incarnation.wait_v6) before after := by
  obtain ⟨_, _, _, _, _, count, at_, row, clock, slot, _, other, read⟩ := bump
  exact RowsRel.of_reads (fun _ _ => ⟨rfl, rfl⟩) count fun j => by
    by_cases selected : j = at_
    · subst j
      obtain ⟨_, _, _, prior⟩ := slot
      exact .inr ⟨row, { row with now := clock }, prior, read, rfl, rfl⟩
    · exact .inl (other j selected)

theorem RetiresWaits.after_bump {before mid after : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {log es : List (CallsEv Msg)} {h : List LayerEv}
    (retired : RetiresWaits mem mid after es)
    (bump : RowBumpAt mem laws config key cookieKey deviceMtu before cs mid log h) :
    RetiresWaits mem before after es := by
  intro i old row early late id live changed
  obtain ⟨middle, slot, same, marker⟩ := (rowMarkers_of_bump bump).forth i old early
  exact retired i middle row slot late (id.trans same.symm) live (fun eq => changed (eq.trans marker))

end TcpLayerTopJoin
