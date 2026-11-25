import TcpLayerTopHandshakeSynSentRecv
import TcpLayerTopDataArriveRfcCore

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: the segments the row drops

RFC 9293 section 3.10.7.3 drops, in SYN-SENT, a segment with an unacceptable
ACK that is itself a reset, a reset without an acceptable ACK, and a segment
with neither SYN nor RST. The Rust leaves the row as it was but for its clock
and the `owes` flag (`arrive_syn_sent_badAck_spec`, `arrive_syn_sent_rstDrop_spec`,
`arrive_syn_sent_noSyn_spec`).

`synSent_drop_step_rel`: such an arrival logs `.received x m` with action
`.dropSilent`, and `TcpTopRel`, `At` and `OnTime` hold after it. It is the
shared non-processing step (`TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel`)
with every row fact discharged for a SYN-SENT row: the phase is SYN-SENT, the
peer's SYN has not been processed, so no crossing SYN-ACK, no timestamp state
and no ECE change, and `RecvOk` comes from `recvOk_preSync_np`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynSentDropRow (tsState_none_of_peerSyn_none peerSyn_none_of_synSent)
open TcpLayerTopHandshakeSynSentDropSpec (crossingSynAck_false_of_peerSyn_none peerSyn_snoc_np
  eceOn_snoc_rx)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentDropStep

/-- The phase of a SYN-SENT row whose SYN was sent is SYN-SENT. -/
theorem phase_synSent_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hsent : row.send.iss.val < row.send.max.val) :
    phase inc.agreed inc.proto = .synSent := by
  rw [hm.phase_eq]; unfold rowPhase; rw [hst]; simp only [hsent, ↓reduceIte]

/-- A dropped segment on a SYN-SENT row whose SYN was sent: the row keeps
everything but its clock (stepped to `n'`) and `owes` (set); the log gains
`.received x m`, `x.d.action = .dropSilent`, with the decision fields of a
segment that is not processed before the peer's SYN. -/
theorem synSent_drop_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The decision `x`: dropped, with the fields of an unprocessed segment before the peer's SYN.
    (hdrop : x.d.action = .dropSilent)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n', owes := true }))
    (hnow' : n'.val ≤ s'.clock.val)
    (hnow_ge : row.now.val ≤ n'.val) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne : x.d.action ≠ .process := by rw [hdrop]; decide
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hst hmatch0
  have hwf := hRows.slot_wf at_ row hslot
  refine TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (row' := { row with now := n', owes := true })
    hrel hR hRows hNB hDue hslot hft (by rw [hst]; intro h0; cases h0)
    (by rw [phase_synSent_of_row hmatch0 hst hsent]; intro h0; cases h0)
    hcs_nm hmatch0 (Or.inr hdrop) (crossingSynAck_false_of_peerSyn_none hps x)
    (fun rs hrs => by rw [hqd, hrs]; rfl) hxt hb hfits hretRoute hdispatch
    (fun net hnet => TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np net _ inc.agreed inc.proto x
      hps hne (hrec net hnet) hecho hts hverd hinv hqd hrtt (hactok net hnet) hce hiw)
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt
    hs'_other hs'_at
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hwf.2.2.2.2.2.2.2.2.2.1 hnow' hnow_ge rfl (hRows.cold_mask_sound at_ row hslot)
    (fun _ => rfl) id (fun h0 => by rw [hdrop] at h0; cases h0)
    (fun h0 => by rw [hdrop] at h0; cases h0) ?_ ?_
  · intro _ tc htc
    rw [tsState_none_of_peerSyn_none inc.agreed _ (by rw [peerSyn_snoc_np hne]; exact hps)] at htc
    cases htc
  · rw [eceOn_snoc_rx hce hne]
    exact (hmatch0.ecn_sync hft).2.2.2.1

end TcpLayerTopHandshakeSynSentDropStep
