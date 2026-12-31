import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Calls.SameButReports

/-! # A reset that finds no room finds none later

While its row stays as it is and no reset leaves the queue, the reset of an ABORT still waits on the row, and the queue is
as full as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l l' : List TcpSettleEv} {h h' : List LayerEvSettle} {nm : TcpName}

theorem reset_stays (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' l' h') (same : SameButReports mem nm.row s s')
    (grows : s.owed_len.val ≤ s'.owed_len.val) {st : OwedState} (state : owedState (project l) = some st)
    (waits : ∃ reset, (tcpNameId nm, reset) ∈ st.aborts) {most : Nat} (full : most ≤ st.replies.length) :
    ∃ st', owedState (project l') = some st' ∧ (∃ reset, (tcpNameId nm, reset) ∈ st'.aborts) ∧
      most ≤ st'.replies.length := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨-, _, base', -⟩ := rel'
  obtain ⟨_, again, length, -, -, onRow, -⟩ := base.host_queue.owed_match
  obtain ⟨st', state', length', -, -, -, onRecord⟩ := base'.host_queue.owed_match
  cases state.symm.trans again
  obtain ⟨_, member⟩ := waits
  obtain ⟨i, row, _, _, _, _, _, _, _, ⟨_, counted, _, read⟩, named, owes, -⟩ := onRow _ _ member
  obtain rfl := tcpNameId_inj (a := ⟨i, row.generation⟩) named
  obtain ⟨_, reports, read', now⟩ := same.row counted
  cases Library.ok_inj (read.symm.trans read')
  obtain ⟨_, counted'⟩ := same.count counted
  obtain ⟨entry, there, -⟩ := onRecord i _ _ _ _ _ _ _ _ (slotSome_of_read laws ⟨_, counted'⟩ now) owes
  exact ⟨st', state', ⟨entry, there⟩, by rw [length']; rw [length] at full; exact full.trans grows⟩

end TcpTop
