import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Wake.PutOff
import TcpLayer.Top.Wake.PutOffOnly
import TcpLayer.Top.Wake.Rests

/-! # The first reset a host owes, on its record

RFC 9293 3.10.7.1 and 3.5.2: the resets the host owes leave in order. The one the layers below put off is the first on
TCP's record, with its addresses and its type of service. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop TcpLayerTopInv TcpLayerTopJoin
open TcpLayerNoHangs (FirstOwed)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}

/-- The reset goes between the addresses `network`, this host's first, with the octet `tos`, which has no mark of ECN. -/
def GoesOver (network : fictionet_proto_tcp.segment.Network) (tos : U8) : QueuedReply → Prop
  | .reply a _ _ => a.destination = localAddrOf network ∧ a.source = remoteAddrOf network ∧ tos = 0#u8
  | .conn source destination _ more =>
    source = localAddrOf network ∧ destination = remoteAddrOf network ∧ tos.val = 4 * more.diffserv

/-- A host at rest that owes a reset had the first one put off, at the time it rests. -/
theorem RestsAt.reset_put_off {t : Nat} (rests : RestsAt mem s t) (owes : 0 < s.owed_len.val) :
    s.clock.val = t ∧ ResetPutOff s :=
  have put := TcpEffect.owed_bit_of_chosen (owes.trans_le rests.owed)
  have at_ := rests.putOff (mask_of_owed put)
  ⟨at_.1, at_.2.symm, put⟩

/-- The first native reply and the first recorded reply have the same path. -/
theorem TcpRel.first_reply_path (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {owed : Owed} (native : FirstOwed mem s owed) (unmarked : owed.tos.val % 4 = 0) {st : OwedState}
    (state : owedState (project l) = some st) {q : QueuedReply} {rest : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) :
    GoesOver owed.ends.network owed.tos q := by
  obtain ⟨some_, _, view, at_⟩ := native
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

/-- A nonempty native reply ring has a first reply and a first entry on the record. -/
theorem TcpRel.first_reply_of_nonempty (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (nonempty : 0 < s.owed_len.val) :
    ∃ owed st q tail, FirstOwed mem s owed ∧ owedState (project l) = some st ∧
      st.replies ++ st.aborts.map Prod.snd = q :: tail := by
  obtain ⟨-, _, inv, -⟩ := id rel
  obtain ⟨st, state, length, places, -⟩ := inv.toRel.host_queue.owed_match
  obtain ⟨owed, _, physical, _, _⟩ := places 0 nonempty
  obtain ⟨q, tail, replies⟩ := List.exists_cons_of_length_pos (length ▸ nonempty)
  rw [Nat.add_zero, Nat.mod_eq_of_lt inv.toRel.clock_inv.owed_start_lt] at physical
  exact ⟨owed, st, q, tail ++ st.aborts.map Prod.snd, ⟨nonempty, _, (owedLaw laws).as_ref s.owed, physical⟩, state, by simp [replies]⟩

/-- What holds of every segment put off at the host's clock holds of the first reset on the record, once it is put off. -/
theorem PutOffOnly.first_reset (all : PutOffOnly mem s.clock.val Q s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (put : ResetPutOff s) {st : OwedState}
    (state : owedState (project l) = some st) {q : QueuedReply} {rest : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) :
    ∃ owed, GoesOver owed.ends.network owed.tos q ∧ Q (some owed) owed.ends.network owed.tos := by
  obtain ⟨owed, owes, holds⟩ := all.first laws put.2 ⟨mask_of_owed put.2, congrArg _ put.1.symm, le_rfl⟩
  exact ⟨_, rel.first_reply_path owes (all.plain.owed _ owes.owes).1 state first, holds⟩

end TcpTop
