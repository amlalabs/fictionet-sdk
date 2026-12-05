import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.EndNextStepListenCm
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvToListen TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextListenSlot

theorem runsInv_empty {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize } lo hi := by
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · show TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view r.rows) 0#usize)
    simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx
    simp [TcpLayerSackInv.boardOf] at hx

variable {M Bf Rn Rw Ow : Type}

/-- `endNextStep_listen_cm` with the cold mask `listen_again` leaves. -/
theorem endNextStep_listen {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hinc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hinc1_closed : ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries (endInc inc x m).log) inc.start.isReopened)
    (hinc1_syns : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hclk' : s'.clock.val = max (callTime now) s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (listenRow { row with now := n' } rs)))
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    -- `settle_listen`'s keep branch: no other row listens on an overlapping bound.
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    EndNextStep mem laws config key s s' cs l now at_ row (listenRow { row with now := n' } rs) init inc x m
      (listenNext inc x m) :=
  endNextStep_listen_cm rs hR hRows hslot hst hop htw hcs_nm hm hact hxt hfits hdispatch
    hinc1_ok hinc1_closed hinc1_syns hclk' howed hstart hlen hkey hturn hrep hadv hdm hda hcnt hother
    n' hn hn' (listenRow { row with now := n' } rs).cold_mask (listenRow { row with now := n' } rs).changed
    (listenRow_deferred _ rs)
    (listenRow_cold { row with now := n' } rs hrs.1 (hRows.cold_mask_sound at_ row hslot)) hat hrs hlisten

end TcpLayerTopHandshakeSynRecvEndNextListenSlot
