import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce.ArriveIcmpPathMtuNoReduceRecords
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopArriveOver
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowPathNative
open TcpLayerTopRowsInvPlus
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpNoReduce

variable {cookieKey : Option TcpCookieKey}

open TcpLayerScoreboard (ok_inj)

private theorem outstanding_una_of_snd_sync {a : Agreed} {p : List Event} {iss una max : U64}
    (hiss : (sndState a p).iss = some (UInt32.ofNat iss.val))
    (huna : (sndState a p).una = UInt32.ofNat una.val)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max.val)
    (hlt : una.val < max.val) (hdiff : max.val - una.val ≤ 1073741826) :
    outstanding (sndState a p) (UInt32.ofNat una.val) = true := by
  unfold outstanding inRange32
  rw [hiss, huna, hnxt]
  have hdist0 : SerialArithmetic.distance SerialArithmetic.tcpBits
      (UInt32.ofNat una.val).toNat (UInt32.ofNat una.val).toNat = some 0 := by
    unfold SerialArithmetic.distance
    have hv : SerialArithmetic.Valid SerialArithmetic.tcpBits (UInt32.ofNat una.val).toNat :=
      ⟨by decide, (UInt32.ofNat una.val).toNat_lt⟩
    rw [ite_eq_left ⟨hv, hv⟩]
    simp [SerialArithmetic.modulus, SerialArithmetic.tcpBits]
  rw [hdist0]
  simp only [Option.isSome_some, Bool.true_and, Option.any_some, decide_eq_true_eq]
  have hsub : (UInt32.ofNat max.val - UInt32.ofNat una.val).toNat = max.val - una.val := by
    rw [UInt32.toNat_sub]
    change (2 ^ 32 - una.val % 2 ^ 32 + max.val % 2 ^ 32) % 2 ^ 32 = max.val - una.val
    omega
  rw [hsub]; omega

variable {M Bf Rn Rw Ow : Type}

/-- Plain `ArriveObl` for a matched in-flight ICMP `TooBig` arrival on the PMTU
no-reduction branch (`noCut`), given `TcpTopRel` and the selected row's `RowPathCong`. -/
theorem arrive_icmp_path_mtu_no_reduce {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row reduced : conn.Conn Bf Rn)
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (mtu : U32) (quoted_seq : U32) (pos : U64) (total ihl : U16)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hpath : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowPathCong row inc)
    (heff : eff.val = max s.clock.val (callTime now))
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hv6_net : v6 = quotedNetworkIpv6 row.ends.network)
    (hmsg : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (hbounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (hlift : seq.lift_seq row.send.una quoted_seq = ok pos)
    (huna_le : row.send.una ≤ pos)
    (hpos_lt : pos < row.send.max)
    (htotal_read : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      total.val = be16At (tcpErroredOf e).originalHeader 2)
    (hihl_read : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      ihl.val = 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16))
    (hpmtu_run : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val
        (cfgPath config.receive_bytes key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (cfgPath config.receive_bytes key (rowIpVersion row) [] - fixedHeaderLen)))
    (noRetry : ¬ (reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una))
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Error p e)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  exact (arrive_icmp_path_mtu_no_reduce_records (hs'_ck := hs'_ck) (hs'_am := hs'_am) now eff p e at_ row reduced msg v6 mtu
    quoted_seq pos total ihl hRel.kept hRel.clock_inv hRel.host_queue hRel.no_wire_close hRel.no_rtt_cleared hRel.open_first
    hreads hrows hnb hdue
    (fun inc hlast => hpath inc (match_of_last hrows hslot hne_cl hlast))
    heff harr hslot hft hproto6 hqpair hqseq hv6_eq hv6_net hmsg hbounds reading
    hlift huna_le hpos_lt htotal_read hihl_read hpmtu_run noCut noRetry hrow').toArriveObl

/-- Carried `ArriveOblPlus` over `TcpTopInvPlus` for a matched in-flight ICMP `TooBig`
arrival on the PMTU no-reduction branch (`noCut`). -/
theorem arrive_icmp_path_mtu_no_reduce_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row reduced : conn.Conn Bf Rn)
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (mtu : U32) (quoted_seq : U32) (pos : U64) (total ihl : U16)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hv6_net : v6 = quotedNetworkIpv6 row.ends.network)
    (hmsg : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (hbounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (hlift : seq.lift_seq row.send.una quoted_seq = ok pos)
    (huna_le : row.send.una ≤ pos)
    (hpos_lt : pos < row.send.max)
    (htotal_read : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      total.val = be16At (tcpErroredOf e).originalHeader 2)
    (hihl_read : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      ihl.val = 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16))
    (hpmtu_run : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val
        (cfgPath config.receive_bytes key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (cfgPath config.receive_bytes key (rowIpVersion row) [] - fixedHeaderLen)))
    (noRetry : ¬ (reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una))
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption) :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Error p e)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue, hrec⟩ := H.witness_records
  exact ArriveOblOver.mono (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 hrec)
    (arrive_icmp_path_mtu_no_reduce_records (hs'_ck := hs'_ck) (hs'_am := hs'_am) now eff p e at_ row reduced msg v6 mtu
      quoted_seq pos total ihl H.kept H.clock_inv H.host_queue H.no_wire_close H.no_rtt_cleared H.open_first
      hreads hrows hnb hdue
      (fun inc hlast => ((hrec at_ row hslot).last inc hlast).2.2.1)
      heff harr hslot hft hproto6 hqpair hqseq hv6_eq hv6_net hmsg hbounds reading
      hlift huna_le hpos_lt htotal_read hihl_read hpmtu_run noCut noRetry hrow')

#print axioms arrive_icmp_path_mtu_no_reduce
#print axioms arrive_icmp_path_mtu_no_reduce_plus

end TcpLayerTopHandshakeArriveIcmpNoReduce
