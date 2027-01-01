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
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce.PmtuCmssPos
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Errored
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.Native.CapAfterWrite
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpNoReduce

open TcpLayerScoreboard (ok_inj)

/-- Under `noCut`, `icmp.Conn.path_mtu` preserves `RowPathCong` against any log with the
same protocol projection (`inc'.proto = inc.proto`), leaves `congestion.mss` unchanged
on established rows, and never triggers the RFC 3390 `una = iss + 1` cwnd rescale. -/
theorem pmtu_no_reduce_row_facts {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row reduced : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (path : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (mtu : U32) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen))) :
    (∀ inc' : Inc Msg, inc'.proto = inc.proto → RowPathCong deviceMtu reduced inc') ∧
    (established inc.agreed inc.proto = true → reduced.congestion.mss = row.congestion.mss) ∧
    ((row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss) →
      row.send.iss.val ≤ row.send.una.val →
      row.send.una.val < row.send.max.val →
      row.send.max.val < seq.LIMIT.val →
      ¬ (reduced.congestion.mss < row.congestion.mss ∧
        reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64)) ∧
    ∃ pmss smss cmss : U64, ∃ ow : Bool,
      smss.val ≤ row.agreed.send_mss.val ∧
      cmss.val ≤ row.congestion.mss.val ∧
      (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
      (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
      (row.owes = true ∨ smss.val < row.agreed.send_mss.val → ow = true) ∧
      (established inc.agreed inc.proto = true →
        cmss = row.congestion.mss ∧ reduced.congestion.cwnd = row.congestion.cwnd) ∧
      PathMtuWindow row cmss reduced.congestion.cwnd ∧
      reduced = { row with
        owes := ow,
        incarnation.agreed := { row.agreed with send_mss := smss },
        incarnation.congestion := { row.congestion with mss := cmss, cwnd := reduced.congestion.cwnd },
        incarnation.send_cold := { row.send_cold with path_mss := pmss } } := by
  rcases path_mtu_row_path bR bM eR eM mtu total ihl run path four with
      same | ⟨reported, _, big, write, nextPath⟩
  · subst reduced
    refine ⟨fun inc' hproto => ?_, fun _ => rfl, fun _ _ _ _ h => (Nat.lt_irrefl _ h.1).elim,
      row.send_cold.path_mss, row.agreed.send_mss, row.congestion.mss, row.owes,
      Nat.le_refl _, Nat.le_refl _, id, id, fun owed => owed.elim id fun less => absurd less (lt_irrefl _), fun _ => ⟨rfl, rfl⟩,
      ⟨fun _ lowered => absurd lowered (lt_irrefl _), fun _ lowered => absurd lowered (lt_irrefl _),
        fun _ lowered => absurd lowered (lt_irrefl _), fun _ => rfl⟩, rfl⟩
    exact path.of_same (fun f t => ⟨f, t⟩) rfl rfl rfl rfl (fun _ => by rw [hproto])
  · have legal : fixedHeaderLen ≤ reported.val - rowIpHeader row := by
      unfold fixedHeaderLen; omega
    have noDecrease : ∀ (rb' : Usize) (key' : Std.Array U8 32#usize),
        ¬ (flooredLimit (reported.val - rowIpHeader row) <
          cfgPath deviceMtu rb' key' (rowIpVersion row) inc.proto) := by
      intro rb' key'
      have hnil : cfgPath deviceMtu rb' key' (rowIpVersion row) [] = cfgPath deviceMtu rb key (rowIpVersion row) [] := by
        rw [cfgPath_nil, cfgPath_nil]
      have noCut' : ¬ (min reduced.send_cold.path_mss.val (cfgPath deviceMtu rb' key' (rowIpVersion row) [] - fixedHeaderLen) <
          min row.send_cold.path_mss.val (cfgPath deviceMtu rb' key' (rowIpVersion row) [] - fixedHeaderLen)) := by
        rwa [hnil]
      exact fun hlt => noCut' ((RowPathCong.path_cut_iff_after_write path four write legal rb' key').mpr hlt)
    have hpath' : ∀ inc' : Inc Msg, inc'.proto = inc.proto → RowPathCong deviceMtu reduced inc' := by
      intro inc' hproto
      apply nextPath inc'
      intro rb' key'
      rw [hproto, Nat.min_eq_left (Nat.le_of_not_gt (noDecrease rb' key'))]
    have ⟨pmss, smss, cmss, ow, _, _, _, hsm_le, hcm_le, hsm_cm, hsm_eq, how, window, hshape⟩ := write
    have hcm_eq : reduced.congestion.mss = cmss := by rw [hshape]
    have hsend_eq : reduced.send = row.send := by rw [hshape]
    have hest_cmss : established inc.agreed inc.proto = true → reduced.congestion.mss = row.congestion.mss := by
      intro hest
      have hnot_lt : ¬ (reduced.congestion.mss.val < row.congestion.mss.val) := fun hlt =>
        noDecrease rb key
          (RowPathCong.path_decreases_of_smss_cut matched path four liveRow hest write hlt rb key)
      have hle : reduced.congestion.mss.val ≤ row.congestion.mss.val := by rw [hcm_eq]; exact hcm_le
      exact UScalar.eq_of_val_eq (by omega)
    have hno_rescale :
        (row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss) →
        row.send.iss.val ≤ row.send.una.val →
        row.send.una.val < row.send.max.val →
        row.send.max.val < seq.LIMIT.val →
        ¬ (reduced.congestion.mss < row.congestion.mss ∧
          reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64) := by
      intro hsyn_una hiss_le huna_lt hmax_lim ⟨hlt_mss, huna_sat⟩
      rw [hsend_eq] at huna_sat
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have hsat_val : (core.num.U64.saturating_add row.send.iss 1#u64).val = row.send.iss.val + 1 := by
        rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far]
        rw [show (1#u64 : U64).val = 1 from rfl]
        apply Nat.min_eq_left
        rw [seq.FAR_val]
        omega
      have hiss_lt_una : row.send.iss.val < row.send.una.val := by
        have := congrArg UScalar.val huna_sat
        omega
      have hnot_ss : row.state ≠ .SynSent := fun hss => by
        have := congrArg UScalar.val (hsyn_una (Or.inl hss))
        omega
      have hnot_sr : row.state ≠ .SynReceived := fun hsr => by
        have := congrArg UScalar.val (hsyn_una (Or.inr hsr))
        omega
      have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
      have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
        have h0 := (matched.snd_sync four hiss_lt_max).2.2.2.1
        simpa [hiss_lt_una] using h0
      have hph := matched.phase_eq
      have hst_est : rowPhase row = .synchronized := by
        cases hst : row.state <;> rw [hst] at four hnot_ss hnot_sr
        · exact False.elim four
        · exact False.elim four
        · exact absurd rfl hnot_ss
        · exact absurd rfl hnot_sr
        all_goals (unfold rowPhase; rw [hst])
      have hest : established inc.agreed inc.proto = true := by
        rw [hst_est] at hph
        unfold phase at hph
        split at hph
        · rename_i hor
          rcases (Bool.or_eq_true _ _).mp hor with hest | hpf
          · exact hest
          · have hps : (peerSyn inc.proto).isSome = true := ((Bool.and_eq_true _ _).mp hpf).1
            unfold established; rw [hps, hsa_t]; rfl
        · split at hph
          · cases hph
          · split at hph <;> cases hph
      have heq := hest_cmss hest
      rw [heq] at hlt_mss
      exact Nat.lt_irrefl _ hlt_mss
    refine ⟨hpath', hest_cmss, hno_rescale, pmss, smss, cmss, ow, hsm_le, hcm_le, hsm_cm, hsm_eq,
      how, fun hest => ?_, window, hshape⟩
    have same := hcm_eq.symm.trans (hest_cmss hest)
    refine ⟨same, ?_⟩
    exact window.kept (fun h => absurd h.1 (by rw [same]; exact lt_irrefl _))

/-! ## `IcmpPathMtuOk` for explicit and legacy IPv4 zero-MTU no-reduction reports -/

/-- An explicit PMTU report (`v6 = true ∨ mtu ≠ 0#u32`) under `noCut` either falls
below the family floor (1280 for IPv6, 68 for IPv4) or reports a transport limit
at or above the live path limit, so `pathMtuFeedback = none` and `IcmpPathMtuOk`
is preserved by appending `[.icmp t (tcpErroredOf e)]` alone. -/
theorem explicit_no_reduce_pmtu_ok {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row reduced : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (_matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (path : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state)
    (old : IcmpPathMtuOk (tcpLocalConfigOf rb deviceMtu key) inc.agreed (entries inc.log))
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32) (total ihl : U16)
    (explicit : v6 = true ∨ mtu ≠ 0#u32)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen)))
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : 2 ≤ (tcpErroredOf e).messageLength)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (rowFamily : v6 = quotedNetworkIpv6 row.ends.network)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true) :
    (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto
      (pathLimit ((tcpLocalConfigOf rb deviceMtu key).pathVersion
        (if (tcpErroredOf e).ipv6 then .v6 else .v4)) inc.proto) = none ∧
    IcmpPathMtuOk (tcpLocalConfigOf rb deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t (tcpErroredOf e)]) := by
  have nonzero : v6 = false → mtu.val ≠ 0 := by
    intro hv4
    rcases explicit with hv6 | hne
    · rw [hv4] at hv6; cases hv6
    · exact fun h0 => hne (UScalar.eq_of_val_eq h0)
  have hver_eq : (if (tcpErroredOf e).ipv6 then IpVersion.v6 else .v4) = rowIpVersion row := by
    rw [← version, rowFamily]
    unfold quotedNetworkIpv6 rowIpVersion
    cases row.ends.network <;> rfl
  have hip_eq : rowIpHeader row = if v6 then 40 else 20 := by
    rw [rowFamily]
    unfold quotedNetworkIpv6 rowIpHeader
    cases row.ends.network <;> rfl
  let current := pathLimit ((tcpLocalConfigOf rb deviceMtu key).pathVersion
    (if (tcpErroredOf e).ipv6 then .v6 else .v4)) inc.proto
  have hcur_eq : current = cfgPath deviceMtu rb key (rowIpVersion row) inc.proto := by
    dsimp only [current, cfgPath]
    rw [hver_eq]
  have hfb : (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto current = none := by
    rw [icmp_reading_explicit_path_feedback e msg v6 mtu inc.agreed inc.proto current
      message bounds reading version protocol flight nonzero]
    by_cases hfl : (if v6 then 1280 else 68) ≤ mtu.val
    · have hfl' : (if quotedNetworkIpv6 row.ends.network then 1280 else 68) ≤ mtu.val := by
        rwa [← rowFamily]
      have write := path_mtu_explicit_write_of_ge_floor bR bM eR eM hfl' run
      have legal : fixedHeaderLen ≤ mtu.val - rowIpHeader row := by
        rw [hip_eq]; unfold fixedHeaderLen
        cases v6 <;> simp at hfl ⊢ <;> omega
      have hno_low : ¬ (flooredLimit (mtu.val - (if v6 then 40 else 20)) < current) := by
        rw [← hip_eq, hcur_eq]
        exact fun hlt => noCut ((RowPathCong.path_cut_iff_after_write path four write legal rb key).mpr hlt)
      exact ite_eq_right (fun h => hno_low h.2)
    · exact ite_eq_right (fun h => hfl h.1)
  refine ⟨hfb, ?_⟩
  apply icmpPathMtuOk_append_icmp old t (tcpErroredOf e) []
  · intro i _ _; cases i <;> simp
  · dsimp only
    change match (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto current with
      | some (.explicit limit) => _
      | some (.legacy current alreadyBelowQuote) => _
      | none => _
    rw [hfb]
    intro _ _ h; cases h

/-- A legacy IPv4 zero-MTU report (`v6 = false ∧ mtu = 0#u32`) under `noCut` either
gives `pathMtuFeedback = none` (when `quoted_total_len = 0`,
or `currentLimit ≤ 48`) or gives `pathMtuFeedback = some (.legacy currentLimit true)`
(`alreadyBelowQuote = true`, because the non-reducing plateau `reported` satisfies
`68 < currentLimit + 20 ≤ reported < legacyPathMtuInput ≤ quotedLength` or `1500 ≤ reported`
with `total > 2002`), preserving `IcmpPathMtuOk` with `[.icmp t (tcpErroredOf e)]` alone. -/
theorem legacy_no_reduce_pmtu_ok {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row reduced : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (_matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (path : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state)
    (old : IcmpPathMtuOk (tcpLocalConfigOf rb deviceMtu key) inc.agreed (entries inc.log))
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (total ihl : U16)
    (ipv4Row : quotedNetworkIpv6 row.ends.network = false)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen)))
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : 2 ≤ (tcpErroredOf e).messageLength)
    (reading : icmp.reading msg false = ok (.TooBig 0#u32))
    (ipv4 : (tcpErroredOf e).ipv6 = false)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true)
    (totalRead : total.val = (tcpErroredOf e).quotedTotalLength)
    (ihlRead : ihl.val = (tcpErroredOf e).quotedHeaderLength ∧
      (tcpErroredOf e).quotedHeaderLength ≤ 60) :
    IcmpPathMtuOk (tcpLocalConfigOf rb deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t (tcpErroredOf e)]) := by
  have wire0 : be16At (tcpErroredOf e).rest 2 = 0 :=
    (icmp_reading_mtu_wire e msg false 0#u32 message bounds reading).symm
  have rowFamily : rowIpVersion row = .v4 ∧ rowIpHeader row = 20 := by
    cases family : row.ends.network with
    | V4 _ _ => simp [rowIpVersion, rowIpHeader, family]
    | V6 _ _ => simp [quotedNetworkIpv6, family] at ipv4Row
  let current := pathLimit ((tcpLocalConfigOf rb deviceMtu key).pathVersion .v4) inc.proto
  have hcur_eq : current = cfgPath deviceMtu rb key (rowIpVersion row) inc.proto := by
    dsimp only [current, cfgPath]
    rw [rowFamily.1]
  apply icmpPathMtuOk_append_icmp old t (tcpErroredOf e) []
  · intro i _ _; cases i <;> simp
  · dsimp only
    rw [ipv4]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change match (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto current with
      | some (.explicit limit) => _
      | some (.legacy current alreadyBelowQuote) => _
      | none => _
    by_cases hguard : 0 < (tcpErroredOf e).quotedTotalLength ∧ minPathMtu4 - 20 < current
    · obtain ⟨htot_pos, hcur48⟩ := hguard
      unfold minPathMtu4 at hcur48
      have htot_val := totalRead
      have hihl_val := ihlRead.1
      have hihl_le_60 := ihlRead.2
      have htot_ne : total ≠ 0#u16 := fun h0 => by
        rw [← htot_val, h0] at htot_pos; simp at htot_pos
      obtain ⟨reported, hplat, hfl68, write⟩ :=
        path_mtu_legacy_write_of_nonzero bR bM eR eM ipv4Row htot_ne run
      have write' : PathMtuWrite row reduced reported.val (rowIpHeader row) (rowOptions row) := by
        rw [rowFamily.2]; exact write
      have legal : fixedHeaderLen ≤ reported.val - rowIpHeader row := by
        rw [rowFamily.2]; unfold fixedHeaderLen; omega
      have hno_low : ¬ (flooredLimit (reported.val - 20) < current) := by
        rw [← rowFamily.2, hcur_eq]
        exact fun hlt => noCut ((RowPathCong.path_cut_iff_after_write path four write' legal rb key).mpr hlt)
      have hcur_le_rep : current + 20 ≤ reported.val := by
        unfold flooredLimit minPathMtu4 at hno_low; omega
      have h68_lt_rep : 68 < reported.val := by omega
      obtain ⟨_, hrep_lt_x, h1500_x⟩ := plateau_below_facts hplat
      have hlt_x : reported.val < (legacyPathMtuInput row total ihl).val := hrep_lt_x h68_lt_rep
      have hsync := path.path_sync four rb key
      rw [rowFamily.1, cfgPath_nil] at hsync
      change min row.send_cold.path_mss.val (tcpDeviceMms .v4 deviceMtu.val - 20) = current - 20 at hsync
      have hdev : (TcpEffect.deviceMss row.ends.network deviceMtu).val =
          tcpDeviceMms .v4 deviceMtu.val - 20 := by
        rw [deviceMss_val_mms row deviceMtu, rowFamily.1]
      have hdev_le := tcpDeviceMms_v4_le deviceMtu.val
      have hcast_u16 (u : U16) : (core.convert.num.FromU64U16.from u).val = u.val := by
        change (BitVec.setWidth 64 u.bv).toNat = u.val
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hx_le_tot : (legacyPathMtuInput row total ihl).val ≤ total.val := by
        have bounded (raw : U64) :
            (if core.num.U64.saturating_add raw 40#u64 ≤ core.convert.num.FromU64U16.from total then
              core.num.U64.saturating_sub (core.convert.num.FromU64U16.from total)
                (core.convert.num.FromU64U16.from ihl)
            else core.convert.num.FromU64U16.from total).val ≤ total.val := by
          split
          · rw [u64_sat_sub_val, hcast_u16]
            exact Nat.sub_le _ _
          · exact (hcast_u16 total).le
        exact bounded _
      let options := if tsOkNow inc.agreed inc.proto then 12 else 0
      let currentMtu := min current (sendMssNow .v4 inc.agreed inc.proto + 20 + options) + 20
      let quotedLength :=
        if currentMtu ≤ (tcpErroredOf e).quotedTotalLength then
          (tcpErroredOf e).quotedTotalLength - (tcpErroredOf e).quotedHeaderLength
        else (tcpErroredOf e).quotedTotalLength
      have hqlen_ge : total.val - (tcpErroredOf e).quotedHeaderLength ≤ quotedLength := by
        dsimp only [quotedLength]
        rw [← htot_val]
        split <;> omega
      have hbelow_true : decide (current + 20 < quotedLength) = true := by
        rw [decide_eq_true_eq]
        · have hx_eq : (legacyPathMtuInput row total ihl).val =
              total.val - (tcpErroredOf e).quotedHeaderLength := by
            let opt64 := match row.agreed.stamps with | .Off => 0#u64 | .On => arrive.TIMESTAMPS_LEN
            let send64 := core.num.U64.saturating_add row.agreed.send_mss opt64
            let raw64 := if row.send_cold.path_mss < send64 then row.send_cold.path_mss else send64
            have hraw_le : raw64.val ≤ row.send_cold.path_mss.val := by
              dsimp only [raw64]
              split
              · exact Nat.le_refl _
              · rename_i hge; change ¬ (row.send_cold.path_mss.val < send64.val) at hge; omega
            have hraw_send : raw64.val ≤ send64.val := by
              dsimp only [raw64]
              split
              · rename_i hlt; change row.send_cold.path_mss.val < send64.val at hlt; omega
              · exact Nat.le_refl _
            have hsend_val : send64.val ≤ row.agreed.send_mss.val + opt64.val := by
              dsimp only [send64]
              rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far]
              exact Nat.min_le_left _ _
            -- the native current MSS is within the path limit less the header
            have hpmss_eq : raw64.val ≤ current - 20 := by
              by_cases hle : row.send_cold.path_mss.val ≤ tcpDeviceMms .v4 deviceMtu.val - 20
              · rw [Nat.min_eq_left hle] at hsync; omega
              · rw [Nat.min_eq_right (by omega)] at hsync
                by_cases hss : row.state = .SynSent
                · -- the send MSS and the Timestamps octets fit the device MSS
                  -- (`device_mss_sync`; OPEN sets min(default, device MSS))
                  have cap : row.agreed.send_mss.val +
                      (match row.agreed.stamps with | .On => 12 | .Off => 0) ≤
                      (TcpEffect.deviceMss row.ends.network deviceMtu).val :=
                    _matched.device_mss_sync four
                  cases hs : row.agreed.stamps
                  · have hopt : opt64.val = 0 := by
                      dsimp only [opt64]; rw [hs]; rfl
                    simp only [hs] at cap
                    omega
                  · have hopt : opt64.val = 12 := by
                      dsimp only [opt64]; rw [hs]; exact arrive.TIMESTAMPS_LEN_val
                    simp only [hs] at cap
                    omega
                · have cap := (_matched.agreed_sync four hss).1
                  cases hs : row.agreed.stamps
                  · have hopt : opt64.val = 0 := by
                      dsimp only [opt64]; rw [hs]; rfl
                    simp only [hs] at cap
                    omega
                  · have hopt : opt64.val = 12 := by
                      dsimp only [opt64]; rw [hs]; exact arrive.TIMESTAMPS_LEN_val
                    simp only [hs] at cap
                    omega
            have hcur64_val : (core.num.U64.saturating_add raw64 40#u64).val = raw64.val + 40 := by
              rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far]
              rw [show (40#u64 : U64).val = 40 from rfl]
              apply Nat.min_eq_left
              rw [seq.FAR_val]
              omega
            have hcur_le_quot : core.num.U64.saturating_add raw64 40#u64 ≤
                core.convert.num.FromU64U16.from total := by
              change (core.num.U64.saturating_add raw64 40#u64).val ≤
                (core.convert.num.FromU64U16.from total).val
              rw [hcur64_val, hcast_u16]
              omega
            have hinput_eq : legacyPathMtuInput row total ihl =
                core.num.U64.saturating_sub (core.convert.num.FromU64U16.from total)
                  (core.convert.num.FromU64U16.from ihl) := by
              unfold legacyPathMtuInput
              dsimp only
              exact ite_eq_left hcur_le_quot
            rw [hinput_eq, u64_sat_sub_val, hcast_u16, hcast_u16, hihl_val]
          omega
      have hlen_ctrl : 2 ≤ (tcpErroredOf e).messageLength := bounds
      obtain ⟨observed, observedRun, tags⟩ := errored_message_spec e
      have same := ok_inj (observedRun.symm.trans message)
      subst observed
      obtain ⟨nativeType, nativeCode⟩ := tags
      obtain ⟨said, nativeRead, _, _, isMtu⟩ := icmp_reading_spec msg false
      rcases isMtu _ (ok_inj (nativeRead.symm.trans reading)) with
          ⟨impossible, _⟩ | ⟨_, kind, code⟩
      · cases impossible
      have kindEq := nativeType.symm.trans kind
      have codeEq := nativeCode.symm.trans code
      have hfb : (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto current =
          some (.legacy current (decide (current + 20 < quotedLength))) := by
        simp [IcmpError.pathMtuFeedback, protocol, hlen_ctrl, flight, ipv4, kindEq, codeEq, wire0,
          htot_pos, hcur48, guard, Option.bind, quotedLength, currentMtu, options, minSendMss, minPathMtu4]
      rw [hfb]
      exact Or.inr ⟨hbelow_true, fun _ _ h => by cases h⟩
    · have hrej : (tcpErroredOf e).quotedTotalLength = 0 ∨ current ≤ minPathMtu4 - 20 := by
        by_cases h2 : (tcpErroredOf e).quotedTotalLength = 0
        · exact Or.inl h2
        · refine Or.inr ?_
          omega
      rw [icmpPathMtuFeedback_ipv4_legacy_none (tcpErroredOf e) inc.agreed inc.proto current ipv4 wire0 hrej]
      intro _ _ h; cases h

/-- Unified `IcmpPathMtuOk` preservation for any matched in-flight `TooBig` report
under `noCut` (both explicit PMTU reports and legacy IPv4 zero-MTU reports). -/
theorem pmtu_no_reduce_pmtu_ok {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row reduced : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (path : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state)
    (old : IcmpPathMtuOk (tcpLocalConfigOf rb deviceMtu key) inc.agreed (entries inc.log))
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen)))
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : 2 ≤ (tcpErroredOf e).messageLength)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (rowFamily : v6 = quotedNetworkIpv6 row.ends.network)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true)
    (totalRead : v6 = false → total.val = (tcpErroredOf e).quotedTotalLength)
    (ihlRead : v6 = false → ihl.val = (tcpErroredOf e).quotedHeaderLength ∧
      (tcpErroredOf e).quotedHeaderLength ≤ 60) :
    IcmpPathMtuOk (tcpLocalConfigOf rb deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t (tcpErroredOf e)]) := by
  by_cases hexp : v6 = true ∨ mtu ≠ 0#u32
  · exact (explicit_no_reduce_pmtu_ok bR bM eR eM rb key matched path four old t e msg v6 mtu
      total ihl hexp run noCut message bounds reading version rowFamily protocol flight).2
  · have hv4 : v6 = false := by cases v6; rfl; exact False.elim (hexp (Or.inl rfl))
    have hm0 : mtu = 0#u32 := by
      by_contra hne
      exact hexp (Or.inr hne)
    subst hv4; subst hm0
    exact legacy_no_reduce_pmtu_ok bR bM eR eM rb key matched path four old t e msg total ihl
      rowFamily.symm run noCut message bounds reading version.symm protocol flight
      (totalRead rfl) (ihlRead rfl)

/-- `RowRecords` across a PMTU no-reduction update that appends `[.icmp t ie]`
and updates `(owes, agreed.send_mss, congestion.mss, send_cold.path_mss)` while
preserving `RowPathCong`. -/
theorem rowRecords_of_pmtu_no_reduce {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {pmss smss cmss cwnd : U64} {ow : Bool} (t : Nat) (ie : IcmpError Msg)
    (h : RowRecords deviceMtu lwE row inc) (hpath' : RowPathCong deviceMtu row' inc')
    (hshape : row' = { row with
      owes := ow,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } })
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.icmp t ie])
    (hmss : row.agreed.send_mss = row.congestion.mss → smss = cmss)
    (hwin : PathMtuWindow row cmss cwnd) (hcmle : cmss.val ≤ row.congestion.mss.val)
    (hcpos : cmss.val < row.congestion.mss.val → 0 < cmss.val)
    (unaLeMax : row.send.una.val ≤ row.send.max.val)
    (unchanged : established inc.agreed inc.proto = true →
      cmss = row.congestion.mss ∧ cwnd = row.congestion.cwnd)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecords deviceMtu lwE row' inc' := by
  obtain ⟨recovery, reads, _, sack⟩ := h
  have hproto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hlog, proj_snoc_icmp]
  have quiet : ∀ e ∈ [Entry.icmp t ie], TcpLayerTopRowRecovery.Quiet e := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have htx : txs inc'.proto = txs inc.proto := by rw [hproto]
  have hrx : rxs inc'.proto = rxs inc.proto := by rw [hproto]
  have passive : passiveOpen inc'.proto = passiveOpen inc.proto := by rw [hproto]
  have keepIw : TcpLayerTopRowIwCount.IwCount row inc' → TcpLayerTopRowIwCount.IwCount row' inc' := by
    intro prior four live establishedNow dataAcked entered queued
    have establishedBefore : established inc.agreed inc.proto = true := by
      rwa [hag, hproto] at establishedNow
    obtain ⟨mssEq, cwndEq⟩ := unchanged establishedBefore
    rw [hshape] at four live queued ⊢
    obtain ⟨bit, una, count, lost⟩ := prior four live establishedNow dataAcked entered queued
    exact ⟨bit, una, count, fun hs => by
      change cwnd.val ≤ cmss.val ∧ row.congestion.recovery ≠ .Timeout
      rw [cwndEq, mssEq]
      exact lost hs⟩
  refine ⟨?_, ?_, hpath', ?_⟩
  · exact recovery.append_quiet (iwRow := keepIw) (holdStart := by rw [hshape]; hold_keep)
      (answered := by rw [hshape]; rfl) (by rw [hshape]; exact id) (by rw [hshape]) (by rw [hshape])
      (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
      (by rw [hshape]) (fun _ => by rw [hshape])
      (by rw [hshape]) hag hlog quiet (by rw [hshape]; exact id) (by rw [hshape])
      (fun old => TcpLayerTopRowRecovery.karnUnsampled_snoc (flag := flag) old (by rw [hshape]; exact id)
        (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) hag hlog
        (fun _ _ => nofun))
      (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old (by rw [hshape]; exact id)
        (by rw [hshape]) (by rw [hag, hlog, rtoAfter_snoc_icmp]))
      (fun old => TcpLayerTopRowRecovery.lastSendLe_of_same old (by rw [hshape]; exact id)
        (by rw [hshape]) (by rw [hlog]; exact TcpLayerTopRowRecovery.lastTextSendAt_append_quiet _ _ quiet))
      (fun old => old.append_quiet (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
        (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) hag hlog quiet)
      (fun old => old.of_same (by rw [hshape]; exact id) (by rw [hshape]) (by rw [hshape])
        (by rw [hshape]) (by rw [hshape]) (by rw [hshape]))
      (fun old => TcpLayerTopRowRecovery.flightCover_of_same old (by rw [hshape]; exact id)
        (by rw [hshape]) (by rw [hshape]) hag ⟨_, hlog⟩)
      (by rw [hshape])
      (fun old => TcpLayerTopRowRecovery.FastGate.append_quiet old (by rw [hshape]; exact id)
        (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
        (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
        (by rw [hshape]) (by rw [hshape]) hag hlog quiet (by rw [hshape]; exact id))
  · refine TcpLayerTopRowReads.RowReads.frame reads ([.agreed, .congestion] ++ TcpLayerTopRowReads.unreadParts)
      (by parts_by [hshape, TcpLayerUser.connSynTimestampOffer])
      []
      (by xparts_by [hshape])
      TcpLayerTopRowReads.RObs.all
      (TcpLayerTopRowReads.RObs.kept_of_quiet hag _ hlog hproto (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact True.intro))
      TcpLayerTopRowReads.allStates
      (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case ecn_off_quiet =>
      exact TcpLayerTopRowReads.ecnOffQuiet_of_same reads.ecn_off_quiet (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
    case ecn_may_mark =>
      exact TcpLayerTopRowReads.ecnMayMark_of_mono reads.ecn_may_mark (by rw [hshape]) (by rw [hshape]) (TcpLayerTopRowReads.ecnMayMarkReady_of_same (by rw [hshape]) (by rw [hshape]) (by rw [hshape])) (by rw [hproto]; exact id)
    case ecn_unrefused =>
      exact TcpLayerTopRowReads.ecnUnrefused_of_same reads.ecn_unrefused (by rw [hshape]) (by rw [hshape])
        (by rw [hproto]; exact id)
    case syn_sent =>
      have old := reads.syn_sent
      intro st
      exact TcpLayerTopRowReads.synSent_of_same old (fun h0 => by rw [hshape]; exact h0)
          (fun h0 => by rw [hshape]; exact h0) (by rw [hshape]) (by rw [hshape])
          (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
          (by rw [hag, hproto]; exact id) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
          (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hproto]; exact id)
          (by rw [hshape]) (by rw [hshape])
          (fun ourSyn => TcpLayerTopRowReads.ourSynIss_of_same ourSyn
            (by rw [hshape]) (by rw [hshape]) htx)
          (by rw [hshape]) (by rw [hshape])
          (fun h => by rw [hshape]; exact h) (fun h => by rw [hshape]; exact h) (fun h => by rw [hshape]; exact h)
          (fun _ h => by rw [hshape]; exact h) st
    case awaited_fresh =>
      have old := reads.awaited_fresh
      exact TcpLayerTopRowReads.awaitedFresh_of_same old (by rw [hshape]) (by rw [hshape])
          (by rw [hshape]) (by rw [hshape]; rfl) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
          (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) passive
          (fun t => by rw [hproto]) (by rw [hag, hproto]) (by rw [hproto])
    case awaited_open =>
      have old := reads.awaited_open
      exact TcpLayerTopRowReads.awaitedOpen_of_same old (by rw [hshape]) (by rw [hshape])
          (by rw [hshape]) (by rw [hshape]) (TcpLayerTopRowReads.awaitedLogOk_of_eq hrx htx)
    case shift_off =>
      have old := reads.shift_off
      exact TcpLayerTopRowReads.shiftOff_of_same old (by rw [hshape]) (by rw [hshape])
          (by rw [hshape])
    case syn_recv_fresh =>
      have old := reads.syn_recv_fresh
      intro st
      have st0 : row.state = .SynReceived := by rw [hshape] at st; exact st
      have h0 := old st0
      have cap := hwin.synRecv_cap hcmle (Or.inl st0) h0.iw_cap
      subst hshape
      exact ⟨(hmss h0.mss_eq.symm).symm, h0.not_fast, h0.prev_loss_zero, cap.1, h0.early_far,
        h0.recover_iss⟩
    case syn_recv_lost =>
      have old := reads.syn_recv_lost
      intro st
      -- RFC 5681 section 3.1: `lowered_before_data` keeps a one-SMSS window at one SMSS
      have st0 : row.state = .SynReceived := by rw [hshape] at st; exact st
      have h0 := old st0
      have cap := hwin.synRecv_cap hcmle (Or.inl st0) (reads.syn_recv_fresh st0).iw_cap
      rw [hproto]
      subst hshape
      exact ⟨h0.1, fun hl => cap.2 (h0.2 hl)⟩
    case fw1_syn_cong =>
      have old := reads.fw1_syn_cong
      intro st hu
      -- RFC 5681 section 3.1: at SND.UNA = ISS `lowered_before_data` lowers SMSS and the
      -- window together (`icmp.rs` `path_mtu`)
      have st0 : row.state = .FinWait1 ∨ row.state = .Closing := by rw [hshape] at st; exact st
      have hu0 : row.send.una = row.send.iss := by rw [hshape] at hu; exact hu
      obtain ⟨h0, hl0⟩ := old st0 hu0
      have cap := hwin.synRecv_cap hcmle (Or.inr hu0) h0.iw_cap
      rw [hproto]
      subst hshape
      exact ⟨⟨(hmss h0.mss_eq.symm).symm, h0.not_fast, h0.prev_loss_zero, cap.1⟩,
        fun hl => cap.2 (hl0 hl)⟩
    case fast_recover_lt_ru =>
      have o := reads.fast_recover_lt_ru
      rw [hshape]; exact TcpLayerTopRowReads.fastRecoverLtRu_of_kept o rfl rfl rfl rfl rfl
    case timer_resend_cursor =>
      have o := reads.timer_resend_cursor
      rw [hshape]; exact TcpLayerTopRowReads.timeoutResendCursor_of_kept o (fun f => f) rfl rfl rfl rfl rfl rfl
    case fast_una_le =>
      have o := reads.fast_una_le
      rw [hshape]; exact TcpLayerTopRowReads.fastUnaLe_of_kept o rfl rfl rfl rfl
    case cwnd_le_largest =>
      have o := reads.cwnd_le_largest
      rw [hshape]; exact TcpLayerTopRowReads.cwndLeLargest_of_lower o rfl hwin.cwnd_le rfl
    case cwnd_floor =>
      -- the update keeps ssthresh, SND.UNA and the probe and lowers SMSS; the window it leaves
      -- is the old one or capped at one new SMSS or the new initial window (`PathMtuWindow`)
      have o := reads.cwnd_floor
      rw [hshape]
      intro four'
      obtain ⟨ss0, cw0⟩ := o four'
      refine ⟨Nat.le_trans hcmle ss0, fun hp => ?_⟩
      have c0 : row.congestion.mss.val ≤ row.congestion.cwnd.val := cw0 hp
      show cmss.val ≤ cwnd.val
      exact hwin.mss_le_cwnd hcmle c0
    case iss_guard =>
      exact issGuard_of_pmtu_no_reduce reads.iss_guard hshape hwin hcmle hcpos
    case seat_reads =>
      -- an unseated row keeps a window above the (lowered) SMSS (`PathMtuWindow.wide_of_wide`)
      -- (on such a row SND.UNA is ISS, so the window is not rescaled at SND.UNA = ISS + 1)
      exact TcpLayerTopRowReads.seatReads_of_append_guarded reads.seat_reads (by rw [hshape])
        (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
        (fun _ atIss _ h => by
          rw [hshape]
          have unaLeIss : row.send.una.val ≤ row.send.iss.val := by rw [← atIss]; exact unaLeMax
          exact hwin.wide_of_wide hcmle hcpos (opening_of_una_le_iss unaLeIss) h)
        (by rw [hshape]) hag _
        hlog (fun _ _ _ => TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil)
    case mss_pos =>
      -- the SMSS is kept or cut to a positive value
      intro four
      have four0 : HasFourTuple row.state := by rw [hshape] at four; exact four
      have o := reads.mss_pos four0
      subst hshape
      show 0 < cmss.val
      by_cases hlt : cmss.val < row.congestion.mss.val
      · exact hcpos hlt
      · omega
    case syn_sent_timeout =>
      -- at SND.UNA = ISS a window of one SMSS stays at one (lowered) SMSS (`PathMtuWindow`)
      intro st hr hu
      have st0 : row.state = .SynSent := by rw [hshape] at st; exact st
      have hr0 : row.congestion.recovery = .Timeout := by rw [hshape] at hr; exact hr
      have hu0 : row.send.una = row.send.iss := by rw [hshape] at hu; exact hu
      have h0 := reads.syn_sent_timeout st0 hr0 hu0
      have cap := hwin.synRecv_cap hcmle (Or.inr hu0)
        (Nat.le_trans h0 (TcpLayerTopRowReads.le_initialWindow _))
      subst hshape
      exact cap.2 h0
  · exact sack.of_append (waits := by rw [hshape]; exact id) (by rw [hshape]; exact id) (by rw [hshape]) hag hlog
      (fun e he => (quiet e he).2.1)
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (by rw [hshape]) (by rw [hshape])
      (TcpLayerTopRowSack.FirstOwed.frame_cut sack.first_owed (by rw [hshape]; exact id)
        (by rw [hshape]; exact id) (by rw [hshape]) (by rw [hshape])
        (by rw [hshape]; exact id) (fun _ => by rw [hshape]) (by rw [hshape]) (by rw [hshape])
        (by rw [hshape]; exact hcmle) (by rw [hshape]; exact hcpos) hag hlog
        (fun e he => TcpLayerTopRowSackFirst.Calm.of_quiet (quiet e he))
        (congrArg (·.una) (TcpLayerTopRowRecovery.sndState_append_quiet _ _ _ quiet)))
      (by rw [hshape]) fun old => old.of_same (.of_state (by rw [hshape])) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])

#print axioms pmtu_no_reduce_row_facts
#print axioms explicit_no_reduce_pmtu_ok
#print axioms legacy_no_reduce_pmtu_ok
#print axioms pmtu_no_reduce_pmtu_ok
#print axioms rowRecords_of_pmtu_no_reduce
end TcpLayerTopHandshakeArriveIcmpNoReduce
