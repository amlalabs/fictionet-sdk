import TcpLayer.Lemmas.RowAsLog.UserCalls
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ListenerEnded

/-! # A listener stays until its user ends it

`ended_by_user` of every reading of the record of a TCP that is related to it. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

/-- **A listener stays until its user ends it.** In every reading of TCP's record, a connection that is over with no SYN of a
peer and no active OPEN was closed, aborted or released by its user. -/
theorem TcpRel.listener_ended_by_user {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (inside : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (over : ended (proj (entries log)) = true) (synless : peerSyn (proj (entries log)) = none)
    (passive : ∀ t la b r, Entry.user t (.openActive la b r) ∉ entries log) :
    ∃ t call, .user t call ∈ entries log ∧ (call = .close ∨ call = .abort ∨ call = .release) := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, own, rows, -⟩ := base.witness
  obtain ⟨member, rfl⟩ := TcpLayerRowAsLog.current_is_last (reads.1 nm inside) now
  exact ended_by_user reads inside (Uniq.listenClean_every_reading (own.1 nm inside) (reads.1 nm inside)
    (rows.rows.reopen_no_syn_data nm inside) (rows.rows.listen_start_clean nm inside)) base.only_logged base.opened member
    over synless passive

#print axioms TcpRel.listener_ended_by_user

end TcpTop
