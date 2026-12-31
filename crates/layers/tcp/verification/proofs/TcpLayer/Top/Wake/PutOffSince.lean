import TcpLayer.Top.Calls.EmptyOwedSteps
import TcpLayer.Top.Wake.FirstReset
import TcpLayer.Top.Wake.PutOffConnection

/-! # What was put off at the quiet point or since, on the record

What TCP owes after the quiet point `mid` was put off there or since (`OwedFromPutOff`). So the record gives a connection that is
put off the addresses of a segment of `P`, and the first reset those of a segment of `P` or of a reset that was put off at `mid`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop (localAddrOf remoteAddrOf)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAcceptance TcpLayerNoHangs

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {mid s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {t : Nat}
  {P : fictionet_proto_tcp.segment.Network → U8 → Prop} {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}

/-- A connection that is put off since `mid` carries `P`. -/
theorem OwedFromPutOff.connection (kept : OwedFromPutOff mem t P mid s) (all : PutOffOnly mem s.clock.val Q s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat} (put : PutOff mem s nm)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log)) :
    ∃ network tos, c.pair.localSocket.address = localAddrOf network ∧ c.pair.remoteSocket.address = remoteAddrOf network ∧
      tos.val = 4 * (servicesOf (subLog nm (toHostLog (project l)))).getLast?.getD 0 ∧ P network tos :=
  have ⟨i, row, slot, is, paired, local_, remote, octet, _⟩ := all.connection_row rel put reads now
  ⟨_, _, local_, remote, octet, (kept.openRows i row slot paired).resolve_right fun quiet =>
    quiet.not_put_off (is ▸ put : PutOff mem s (slotRecordId i row))⟩

/-- The first reset on the record carries `P`, or was put off at `mid`, if every reset that `mid` owed was. -/
theorem OwedFromPutOff.first_reset (kept : OwedFromPutOff mem t P mid s) (all : mid.owed_len.val ≤ (TcpEffect.chosenOwed mid).val)
    (plain : PlainHost mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {st : OwedState}
    (state : owedState (project l) = some st) {q : QueuedReply} {rest : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) :
    (∃ network tos, GoesOver network tos q ∧ P network tos) ∨
      ∃ owed, GoesOver owed.ends.network owed.tos q ∧ PutOffReset mem mid owed := by
  obtain empty | some_ := Nat.eq_zero_or_pos mid.owed_len.val
  · exact .inl (kept.first_reply empty rel state first)
  obtain ⟨owed, _, _, _, native, -, -⟩ := rel.first_reply_of_nonempty (some_.trans_le kept.ring.longer)
  have since := (ite_eq_left some_).mp (kept.ring.items _ ((owedLaw laws).as_ref s.owed) 0 native.1 owed
    ((owedNth_iff (owedLaw laws)).mp native.nth))
  exact .inr ⟨owed, rel.first_reply_path native (plain.owed _ native.owes).1 state first, 0, some_.trans_le all, since, nofun⟩

#print axioms OwedFromPutOff.connection
#print axioms OwedFromPutOff.first_reset

end TcpTop
