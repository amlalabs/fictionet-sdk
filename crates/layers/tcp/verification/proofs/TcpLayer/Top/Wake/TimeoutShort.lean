import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Late.RtoCap
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation

/-! # A timeout after an entry of the log is over within a minute of the host's clock

Under every reading of the log: no entry is ahead of the host's clock, and the largest timeout is 60 seconds
(RFC 6298 2.5). So a wake that comes no later than such a timeout is a time. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem timeout_by_clock (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log)) {e : Entry Msg}
    (there : e ∈ entries log) (past : List (Entry Msg)) :
    (e.time : Rat) + wholeRto tcpEndpointConfig.rto c.agreed past ≤ s.clock.val + 60000 := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  have came : e.time ≤ s.clock.val :=
    TcpLayerTopCloseHelpers.entries_time_le_of_host reads named member inv.toRel.clock_inv.host_time_le e there
  exact add_le_add (by exact_mod_cast came)
    (wholeRto_le_cap rfl (by norm_num [tcpEndpointConfig]) (by norm_num) c.agreed past).2

end TcpTop
