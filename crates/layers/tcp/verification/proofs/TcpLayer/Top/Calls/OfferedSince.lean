import TcpLayer.Top.Calls.EmptyOwedSteps
import TcpLayer.Top.Wake.PutOffOnly

/-! # What TCP offers after the quiet point -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerNoHangs

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {mid s : Tcp M Bf Rn Rw Ow}
  {t : Nat} {P : fictionet_proto_tcp.segment.Network → U8 → Prop}

/-- **What TCP offers after the quiet point `mid` carries `P`, or is a reset that was put off at `mid`.** In the first case a reset
it offers stands behind all those that `mid` owed. -/
theorem OwedFromPutOff.offered (kept : OwedFromPutOff mem t P mid s) (idle : NotPreparedFrom mem P s)
    {l h} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (all : mid.owed_len.val ≤ (TcpEffect.chosenOwed mid).val) {now : U64} {who network tos}
        (offers : Offers mem now who network tos s) :
    ((s.prepared = .Reset → mid.owed_len.val ≤ (TcpEffect.chosenOwed s).val) ∧ ∃ tos, P network tos) ∨
      ∃ owed ∈ who, owed.ends.network = network ∧ PutOffReset mem mid owed := by
  have asks := offers.asks
  cases prepared : s.prepared with
  | Nothing => rw [prepared] at asks; exact asks.elim
  | Reset =>
    rw [prepared] at asks
    obtain ⟨_, ⟨lw, ring, owed, reply, rfl⟩, rfl, rfl, -⟩ := asks
    have since {k item} (below : k < s.owed_len.val) (at_ : owedAt lw s k = some item) : StandsSince mem P mid k item :=
      kept.ring.items _ (lw.as_ref s.owed) k below item at_
    by_cases old : (TcpEffect.chosenOwed s).val < mid.owed_len.val
    · have stood {k item} (before : k ≤ (TcpEffect.chosenOwed s).val) (at_ : owedAt lw s k = some item) :
          OwedNth mem mid k (TcpEffect.unmarked item) :=
        (ite_eq_left (before.trans_lt old)).mp (since (before.trans_lt reply.below) at_)
      refine .inr ⟨_, rfl, rfl, _, old.trans_le all, stood le_rfl reply.read, fun earlier before other there => ?_⟩
      obtain ⟨item, at_⟩ := ring.some earlier
      obtain rfl := Option.some.inj (((owedNth_iff lw).mp there).symm.trans ((owedNth_iff lw).mp (stood before.le at_)))
      exact reply.alone _ before item at_
    · exact .inl ⟨fun _ => not_lt.mp old, _, (ite_eq_right old).mp (since (item := owed) reply.below reply.read)⟩
  | Row i =>
    rw [prepared] at asks
    obtain ⟨row, read, connects, -, rfl, -⟩ := asks
    obtain ⟨_, -, rows, -⟩ := rel.witness
    have slot := TcpLayerLetGo.slot_of_read rows read
    refine (idle.rows i row slot connects).elim (fun holds => .inl ⟨nofun, _, holds⟩) fun not => ?_
    exact absurd prepared (not row slot rfl fun closed => (closed ▸ connects : HasFourTuple .Closed))

end TcpTop
