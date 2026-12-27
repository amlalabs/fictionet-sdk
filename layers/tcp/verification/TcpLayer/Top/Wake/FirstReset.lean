import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Wake.PutOff
import TcpLayer.Top.Wake.PutOffOnly

/-! # The first reset a host owes, on its record

RFC 9293 3.10.7.1 and 3.5.2: the resets the host owes leave in order. The one the layers below put off is the first on
TCP's record, with its addresses and its type of service. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}

/-- The reset goes between the addresses `network`, this host's first, with the octet `tos`, which has no mark of ECN. -/
def GoesOver (network : fictionet_proto_tcp.segment.Network) (tos : U8) : QueuedReply → Prop
  | .reply a _ _ => a.destination = localAddrOf network ∧ a.source = remoteAddrOf network ∧ tos = 0#u8
  | .conn source destination _ more =>
    source = localAddrOf network ∧ destination = remoteAddrOf network ∧ tos.val = 4 * more.diffserv

/-- What holds of every segment put off at the host's clock holds of the first reset on the record, once it is put off. -/
theorem PutOffOnly.first_reset (all : PutOffOnly mem s.clock.val Q s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (put : ResetPutOff s) {st : OwedState}
    (state : owedState (project l) = some st) {q : QueuedReply} {rest : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) :
    ∃ owed, GoesOver owed.ends.network owed.tos q ∧ Q (some owed) owed.ends.network owed.tos := by
  obtain ⟨owed, owes, holds⟩ := all.reset put.2 ⟨mask_of_owed put.2, congrArg _ put.1.symm, le_rfl⟩
  have unmarked := (all.plain.owed _ owes.owes).1
  obtain ⟨some_, _, view, at_⟩ := owes
  refine ⟨_, ?_, holds⟩
  obtain ⟨-, _, inv, -⟩ := id rel
  obtain ⟨_, same, length, places, -⟩ := inv.toRel.host_queue.owed_match
  obtain rfl := Option.some.inj (state.symm.trans same)
  obtain ⟨item, _, there, head, matches_⟩ := places 0 some_
  obtain ⟨reply, _, replies⟩ := List.exists_cons_of_length_pos (length ▸ some_)
  rw [replies] at first head
  obtain rfl := (List.cons.inj first).1
  obtain rfl := Option.some.inj head
  obtain rfl := Library.ok_inj (((owedLaw laws).as_ref s.owed).symm.trans view)
  rw [Nat.add_zero, Nat.mod_eq_of_lt inv.toRel.clock_inv.owed_start_lt] at there
  obtain rfl := Option.some.inj (there.symm.trans at_)
  cases reply with
  | reply => exact ⟨matches_.destination, matches_.source, matches_.zero_tos⟩
  | conn =>
    have octet := matches_.diffserv
    exact ⟨matches_.source, matches_.destination, by omega⟩

end TcpTop
