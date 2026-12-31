import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.Recoverable

/-! # The part of the relation that does not speak of the form

A step may pass through a log the form does not allow by itself: a RELEASE is recorded before the
CLOSE it starts. `TcpHostInv` is what `TcpTopRel` says of such a log besides its witness. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- What `TcpTopRel` says of the host and its log, besides the form and the witness. -/
structure TcpHostInv (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop where
  clock_inv : ClockInv mem laws config key cookieKey deviceMtu s l
  host_queue : HostQueueInv mem laws s l
  only_logged : OnlyLogged (toHostLog l)
  opened : OpenedLog (toHostLog l)

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}

theorem TcpTopInv.hostInv (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    TcpHostInv mem laws config key cookieKey deviceMtu s l :=
  ⟨rel.clock_inv, rel.host_queue, rel.only_logged, rel.opened⟩

/-- The form allows the log when, besides, its rules on ICMP errors and its last three rules hold. -/
theorem TcpHostInv.allowed (host : TcpHostInv mem laws config key cookieKey deviceMtu s l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (icmp : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (last : LastRulesOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey)) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Allowed l :=
  let ⟨_, owed, _⟩ := host.host_queue.owed_match
  let ⟨_, reports, _⟩ := host.host_queue.pending_reports_match
  ⟨⟨cs, reads, rows.timers_kept⟩, ⟨_, owed⟩, ⟨_, reports⟩, host.clock_inv.non_decreasing, icmp,
    TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl, last⟩

theorem TcpHostInv.toRel (host : TcpHostInv mem laws config key cookieKey deviceMtu s l)
    (kept : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l) :
    TcpTopRel mem laws config key cookieKey deviceMtu s l h :=
  ⟨kept, host.clock_inv, host.host_queue, ⟨cs, reads, rows, notBefore, due⟩, host.only_logged, host.opened⟩

end TcpLayerTopInv
