import TcpLayerTopStreamClosed
import TcpLayerTopHandshakeArriveIcmpHelpers
import TcpLayerTopRowSackFirst
import TcpLayerAckStay
import TcpLayerTopRowPathNative
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopFrameHostDue
import TcpLayerTopDataReclaim

/-! # Phase 1 (`Handshake`): Selected PMTU no-reduction return for matched ICMP `TooBig` arrivals

Proves the selected path-MTU no-reduction return (`TcpLayerTopHandshakeArriveIcmpNoReduce`)
for matched in-flight ICMP `TooBig` arrivals (`ArriveObl`, `ArriveOblRecords`, and
`ArriveOblPlus` over `TcpTopInvPlus`), carrying the selected record and its
live path limit (`RowPathCong` / `RowRecords` / `RowsInvPlus`):

1. **Explicit PMTU report at or above the current path limit** (or below the
   IPv4 68-octet / IPv6 1280-octet family floor), where the reported transport
   limit does not lower the live RFC path limit (`noCut`), so no
   `.pathMtuReduced` wire event is required in the endpoint log and
   `congestion.mss` is unchanged on established rows.
2. **Legacy IPv4 zero-MTU quiet floor / plateau decision** (`v6 = false ∧ mtu = 0#u32`),
   covering both the quiet floor (`originalHeader.length < 4`, `quoted_total_len = 0`,
   or `currentLimit ≤ 48`) and the non-reducing plateau (`48 < currentLimit` with
   `currentLimit ≤ reported - 20`, which forces `alreadyBelowQuote = true`, i.e.
   `currentLimit + 20 < quotedLength`), where no `.pathMtuReduced` event is logged
   and `RowPathCong` / `RowRecords` are preserved.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopArriveOver
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowPathNative
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows TcpLayerTopFrameHostDue
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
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

open TcpLayerScoreboard (ok_inj)

/-! ## Pure `icmp.plateau_below` and `icmp.Conn.path_mtu` no-reduction facts -/

/-- Every return value of `icmp.plateau_below` is at least the IPv4 68-octet floor,
strictly below the input when above 68, and forces an input above 2002 when at least 1500. -/
theorem plateau_below_facts {x : U64} {rep : U32}
    (h : icmp.plateau_below x = ok rep) :
    68 ≤ rep.val ∧ (68 < rep.val → rep.val < x.val) ∧ (1500 ≤ rep.val → 2002 < x.val) := by
  unfold icmp.plateau_below icmp.MTU_MIN_V4 at h
  split_ifs at h <;> simp only [ok.injEq] at h <;> subst h <;> scalar_tac

/-- A nonzero IPv4 quote supplies the actual plateau selected by the native writer. -/
theorem path_mtu_legacy_write_of_nonzero {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {total ihl : U16}
    (ipv4 : quotedNetworkIpv6 row.ends.network = false)
    (nonzero : total ≠ 0#u16)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after) :
    ∃ reported : U32,
      icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      68 ≤ reported.val ∧
      PathMtuWrite row after reported.val 20 (rowOptions row) := by
  cases stamps : row.agreed.stamps <;>
    simpa only [rowOptions, stamps] using
      (TcpLayerTopHandshakeIcmpSpecs.path_mtu_legacy_write_of_nonzero bR bM eR eM ipv4 nonzero run)

theorem path_mtu_explicit_write_of_ge_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (floor : (if quotedNetworkIpv6 row.ends.network then 1280 else 68) ≤ mtu.val)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok after) :
    PathMtuWrite row after mtu.val (rowIpHeader row) (rowOptions row) := by
  cases family : row.ends.network <;> cases stamps : row.agreed.stamps <;>
    simpa only [rowIpHeader, rowOptions, family, stamps] using
      (TcpLayerTopHandshakeIcmpSpecs.path_mtu_explicit_write_of_ge_floor bR bM eR eM floor run)

private theorem u64_sat_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  unfold core.num.U64.saturating_sub UScalar.saturating_sub
  have hlt : x.val - y.val < 2 ^ UScalarTy.U64.numBits := by
    have := x.hBounds; omega
  change (BitVec.ofNat _ (x.val - y.val)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- A lowered SMSS is positive: the report's room is above the IP and TCP headers and the
options (icmp.rs: `room > ip + 20 + options`), so `room - ip - 20 - options >= 1`. -/
theorem pmtu_cmss_pos {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {row reduced : conn.Conn Bf Rn} {inc : Inc Msg}
    (path : RowPathCong row inc) (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (mtu : U32) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced) :
    reduced.congestion.mss.val < row.congestion.mss.val → 0 < reduced.congestion.mss.val := by
  rcases path_mtu_row_path bR bM eR eM mtu total ihl run path four liveRow with
      same | ⟨reported, _, big, write, _⟩
  · subst reduced
    exact fun h => absurd h (Nat.lt_irrefl _)
  · obtain ⟨_, _, cmss, _, _, _, hcm_min, _, _, _, _, _, _, hshape⟩ := write
    have hcm : reduced.congestion.mss = cmss := by rw [hshape]
    rw [hcm]
    intro hlt
    omega

/-- Under `noCut`, `icmp.Conn.path_mtu` preserves `RowPathCong` against any log with the
same protocol projection (`inc'.proto = inc.proto`), leaves `congestion.mss` unchanged
on established rows, and never triggers the RFC 3390 `una = iss + 1` cwnd rescale. -/
theorem pmtu_no_reduce_row_facts {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row reduced : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (mtu : U32) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen))) :
    (∀ inc' : Inc Msg, inc'.proto = inc.proto → RowPathCong reduced inc') ∧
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
      (row.owes = true → ow = true) ∧
      (established inc.agreed inc.proto = true →
        cmss = row.congestion.mss ∧ reduced.congestion.cwnd = row.congestion.cwnd) ∧
      PathMtuWindow row cmss reduced.congestion.cwnd ∧
      reduced = { row with
        owes := ow,
        incarnation.agreed := { row.agreed with send_mss := smss },
        incarnation.congestion := { row.congestion with mss := cmss, cwnd := reduced.congestion.cwnd },
        incarnation.send_cold := { row.send_cold with path_mss := pmss } } := by
  rcases path_mtu_row_path bR bM eR eM mtu total ihl run path four liveRow with
      same | ⟨reported, _, big, write, nextPath⟩
  · subst reduced
    refine ⟨fun inc' hproto => ?_, fun _ => rfl, fun _ _ _ _ h => (Nat.lt_irrefl _ h.1).elim,
      row.send_cold.path_mss, row.agreed.send_mss, row.congestion.mss, row.owes,
      Nat.le_refl _, Nat.le_refl _, id, id, id, fun _ => ⟨rfl, rfl⟩,
      ⟨fun h => absurd h.2 (Nat.lt_irrefl _), fun _ => rfl⟩, rfl⟩
    exact {
      path_sync := fun f lv rb' key' => by rw [hproto]; exact path.path_sync f lv rb' key'
      mss_path := path.mss_path
      path_floor := path.path_floor }
  · have legal : fixedHeaderLen ≤ reported.val - rowIpHeader row := by
      unfold fixedHeaderLen; omega
    have noDecrease : ∀ (rb' : Usize) (key' : Std.Array U8 32#usize),
        ¬ (reported.val - rowIpHeader row < cfgPath rb' key' (rowIpVersion row) inc.proto) := by
      intro rb' key'
      have hnil : cfgPath rb' key' (rowIpVersion row) [] = cfgPath rb key (rowIpVersion row) [] := by
        rw [cfgPath_nil, cfgPath_nil]
      have noCut' : ¬ (min reduced.send_cold.path_mss.val (cfgPath rb' key' (rowIpVersion row) [] - fixedHeaderLen) <
          min row.send_cold.path_mss.val (cfgPath rb' key' (rowIpVersion row) [] - fixedHeaderLen)) := by
        rwa [hnil]
      exact fun hlt => noCut' ((RowPathCong.path_cut_iff_after_write path four liveRow write legal rb' key').mpr hlt)
    have hpath' : ∀ inc' : Inc Msg, inc'.proto = inc.proto → RowPathCong reduced inc' := by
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
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      have hsat_val : (core.num.U64.saturating_add row.send.iss 1#u64).val = row.send.iss.val + 1 := by
        rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far]
        rw [show (1#u64 : U64).val = 1 from rfl]
        apply Nat.min_eq_left
        rw [TcpLayerTopRowPath.far_val]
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
    simpa [PathMtuWindow, same] using window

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
    (_matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (old : IcmpPathMtuOk (tcpLocalConfigOf rb key) inc.agreed (entries inc.log))
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32) (total ihl : U16)
    (explicit : v6 = true ∨ mtu ≠ 0#u32)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen)))
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (rowFamily : v6 = quotedNetworkIpv6 row.ends.network)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true) :
    (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto
      (pathLimit ((tcpLocalConfigOf rb key).pathVersion
        (if (tcpErroredOf e).ipv6 then .v6 else .v4)) inc.proto) = none ∧
    IcmpPathMtuOk (tcpLocalConfigOf rb key) inc.agreed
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
  let current := pathLimit ((tcpLocalConfigOf rb key).pathVersion
    (if (tcpErroredOf e).ipv6 then .v6 else .v4)) inc.proto
  have hcur_eq : current = cfgPath rb key (rowIpVersion row) inc.proto := by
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
      have hno_low : ¬ (mtu.val - (if v6 then 40 else 20) < current) := by
        rw [← hip_eq, hcur_eq]
        exact fun hlt => noCut ((RowPathCong.path_cut_iff_after_write path four liveRow write legal rb key).mpr hlt)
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
gives `pathMtuFeedback = none` (when `originalHeader.length < 4`, `quoted_total_len = 0`,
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
    (_matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (old : IcmpPathMtuOk (tcpLocalConfigOf rb key) inc.agreed (entries inc.log))
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (total ihl : U16)
    (ipv4Row : quotedNetworkIpv6 row.ends.network = false)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen)))
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg false = ok (.TooBig 0#u32))
    (ipv4 : (tcpErroredOf e).ipv6 = false)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true)
    (totalRead : 4 ≤ (tcpErroredOf e).originalHeader.length →
      total.val = be16At (tcpErroredOf e).originalHeader 2)
    (ihlRead : 4 ≤ (tcpErroredOf e).originalHeader.length →
      ihl.val = 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16)) :
    IcmpPathMtuOk (tcpLocalConfigOf rb key) inc.agreed
      (entries inc.log ++ [.icmp t (tcpErroredOf e)]) := by
  have wire0 : be16At (tcpErroredOf e).control.bytes 6 = 0 :=
    (icmp_reading_mtu_wire e msg false 0#u32 message bounds reading).symm
  have rowFamily : rowIpVersion row = .v4 ∧ rowIpHeader row = 20 := by
    cases family : row.ends.network with
    | V4 _ _ => simp [rowIpVersion, rowIpHeader, family]
    | V6 _ _ => simp [quotedNetworkIpv6, family] at ipv4Row
  let current := pathLimit ((tcpLocalConfigOf rb key).pathVersion .v4) inc.proto
  have hcur_eq : current = cfgPath rb key (rowIpVersion row) inc.proto := by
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
    by_cases hguard : 4 ≤ (tcpErroredOf e).originalHeader.length ∧
        0 < be16At (tcpErroredOf e).originalHeader 2 ∧ 48 < current
    · obtain ⟨hlen4, htot_pos, hcur48⟩ := hguard
      have htot_val := totalRead hlen4
      have hihl_val := ihlRead hlen4
      have htot_ne : total ≠ 0#u16 := fun h0 => by
        rw [← htot_val, h0] at htot_pos; simp at htot_pos
      obtain ⟨reported, hplat, hfl68, write⟩ :=
        path_mtu_legacy_write_of_nonzero bR bM eR eM ipv4Row htot_ne run
      have write' : PathMtuWrite row reduced reported.val (rowIpHeader row) (rowOptions row) := by
        rw [rowFamily.2]; exact write
      have legal : fixedHeaderLen ≤ reported.val - rowIpHeader row := by
        rw [rowFamily.2]; unfold fixedHeaderLen; omega
      have hno_low : ¬ (reported.val - 20 < current) := by
        rw [← rowFamily.2, hcur_eq]
        exact fun hlt => noCut ((RowPathCong.path_cut_iff_after_write path four liveRow write' legal rb key).mpr hlt)
      have hcur_le_rep : current + 20 ≤ reported.val := by omega
      have h68_lt_rep : 68 < reported.val := by omega
      obtain ⟨_, hrep_lt_x, h1500_x⟩ := plateau_below_facts hplat
      have hlt_x : reported.val < (legacyPathMtuInput row total ihl).val := hrep_lt_x h68_lt_rep
      have hsync := path.path_sync four liveRow rb key
      rw [rowFamily.1, cfgPath_nil] at hsync
      change min row.send_cold.path_mss.val 1460 = current - 20 at hsync
      have hcur_le_1480 : current ≤ 1480 := by
        have := Nat.min_le_right row.send_cold.path_mss.val 1460
        omega
      have hihl_le_60 : 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16) ≤ 60 := by omega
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
        if currentMtu ≤ be16At (tcpErroredOf e).originalHeader 2 then
          be16At (tcpErroredOf e).originalHeader 2 - 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16)
        else be16At (tcpErroredOf e).originalHeader 2
      have hqlen_ge : total.val - 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16) ≤ quotedLength := by
        dsimp only [quotedLength]
        rw [← htot_val]
        split <;> omega
      have hbelow_true : decide (current + 20 < quotedLength) = true := by
        rw [decide_eq_true_eq]
        by_cases h1500 : 1500 ≤ reported.val
        · have h2002 : 2002 < (legacyPathMtuInput row total ihl).val := h1500_x h1500
          omega
        · have hcur_lt_1480 : current < 1480 := by omega
          have hpmss_eq : row.send_cold.path_mss.val = current - 20 := by
            have : min row.send_cold.path_mss.val 1460 < 1460 := by omega
            by_cases hle : row.send_cold.path_mss.val ≤ 1460
            · rw [Nat.min_eq_left hle] at hsync; exact hsync
            · rw [Nat.min_eq_right (by omega)] at this; omega
          have hx_eq : (legacyPathMtuInput row total ihl).val =
              total.val - 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16) := by
            let opt64 := match row.agreed.stamps with | .Off => 0#u64 | .On => arrive.TIMESTAMPS_LEN
            let send64 := core.num.U64.saturating_add row.agreed.send_mss opt64
            let raw64 := if row.send_cold.path_mss < send64 then row.send_cold.path_mss else send64
            have hraw_le : raw64.val ≤ row.send_cold.path_mss.val := by
              dsimp only [raw64]
              split
              · exact Nat.le_refl _
              · rename_i hge; change ¬ (row.send_cold.path_mss.val < send64.val) at hge; omega
            have hcur64_val : (core.num.U64.saturating_add raw64 40#u64).val = raw64.val + 40 := by
              rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far]
              rw [show (40#u64 : U64).val = 40 from rfl]
              apply Nat.min_eq_left
              rw [TcpLayerTopRowPath.far_val]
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
      have hlen_ctrl : 8 ≤ (tcpErroredOf e).control.bytes.length := by
        obtain ⟨header, packet⟩ := bounds
        have valid : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length :=
          ⟨by omega, by simpa [Slice.length] using packet⟩
        unfold tcpErroredOf
        dsimp only
        rw [ite_eq_left valid]
        simp only [tcpOcts, List.length_map, List.slice, List.length_take, List.length_drop]
        exact Nat.le_min.mpr ⟨by omega, by omega⟩
      obtain ⟨observed, observedRun, tags⟩ := errored_message_spec e
      have same := ok_inj (observedRun.symm.trans message)
      subst observed
      obtain ⟨nativeType, nativeCode⟩ := tags ⟨by have := bounds.1; omega, bounds.2⟩
      obtain ⟨said, nativeRead, _, _, isMtu⟩ := icmp_reading_spec msg false
      rcases isMtu _ (ok_inj (nativeRead.symm.trans reading)) with
          ⟨impossible, _⟩ | ⟨_, kind, code⟩
      · cases impossible
      have kindEq := nativeType.symm.trans kind
      have codeEq := nativeCode.symm.trans code
      have hfb : (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto current =
          some (.legacy current (decide (current + 20 < quotedLength))) := by
        simp [IcmpError.pathMtuFeedback, protocol, hlen_ctrl, flight, ipv4, kindEq, codeEq, wire0,
          hlen4, htot_pos, hcur48, guard, Option.bind, quotedLength, currentMtu, options]
      rw [hfb]
      exact Or.inr ⟨hbelow_true, fun _ _ h => by cases h⟩
    · have hrej : (tcpErroredOf e).originalHeader.length < 4 ∨
          be16At (tcpErroredOf e).originalHeader 2 = 0 ∨ current ≤ 48 := by
        by_cases h1 : (tcpErroredOf e).originalHeader.length < 4
        · exact Or.inl h1
        · by_cases h2 : be16At (tcpErroredOf e).originalHeader 2 = 0
          · exact Or.inr (Or.inl h2)
          · refine Or.inr (Or.inr ?_)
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
    (matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (old : IcmpPathMtuOk (tcpLocalConfigOf rb key) inc.agreed (entries inc.log))
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen)))
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (rowFamily : v6 = quotedNetworkIpv6 row.ends.network)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true)
    (totalRead : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      total.val = be16At (tcpErroredOf e).originalHeader 2)
    (ihlRead : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      ihl.val = 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16)) :
    IcmpPathMtuOk (tcpLocalConfigOf rb key) inc.agreed
      (entries inc.log ++ [.icmp t (tcpErroredOf e)]) := by
  by_cases hexp : v6 = true ∨ mtu ≠ 0#u32
  · exact (explicit_no_reduce_pmtu_ok bR bM eR eM rb key matched path four liveRow old t e msg v6 mtu
      total ihl hexp run noCut message bounds reading version rowFamily protocol flight).2
  · have hv4 : v6 = false := by cases v6; rfl; exact False.elim (hexp (Or.inl rfl))
    have hm0 : mtu = 0#u32 := by
      by_contra hne
      exact hexp (Or.inr hne)
    subst hv4; subst hm0
    exact legacy_no_reduce_pmtu_ok bR bM eR eM rb key matched path four liveRow old t e msg total ihl
      rowFamily.symm run noCut message bounds reading version.symm protocol flight
      (totalRead rfl) (ihlRead rfl)

/-! ## Single-entry `.icmp` trace observers, `EndpointTraceUntimed`, and `RowRecords` -/

private theorem proj_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    proj (tr ++ [Entry.icmp t err]) = proj tr := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

private theorem reactionEnd_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.icmp t err]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega : j + 1 ≤ tr.length)]
  rw [takeWhile_append_false Entry.isReaction (tr.drop (j + 1)) (.icmp t err) rfl]

private theorem rtoAtReaction_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.icmp t err]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_icmp tr t err hi, take_snoc_le tr _ (reactionEnd_le_length tr hi)]

private theorem icmpRangeFilterSnoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]
  simp [hlast]

private theorem maxSmssInRange_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [Entry.icmp t err]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_singleton]
  have hfilt :
      (List.range (tr.length + 1)).filter (fun k => decide (lo < k ∧ k ≤ hi)) =
        (List.range tr.length).filter (fun k => decide (lo < k ∧ k ≤ hi)) :=
    icmpRangeFilterSnoc (by simp; omega)
  rw [hfilt]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hmem := List.mem_filter.mp hk
  have hklt : k < tr.length := List.mem_range.mp hmem.1
  rw [getElem?_snoc_lt hklt]

private theorem icmpForallPrefixesSnoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

private theorem lastCall_snoc_icmp {M α : Type} (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) (f : UserCall → Option α) :
    lastCall (tr ++ [.icmp t err]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  simp

private theorem entries_snoc_icmp {M : Type} (l : List (Ev M)) (t : Nat) (err : IcmpError M) :
    entries (l ++ [.entry (.icmp t err)]) = entries l ++ [.icmp t err] := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

private theorem listening_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    listening (tr ++ [.icmp t err]) = listening tr := by
  unfold listening
  rw [lastCall_snoc_icmp, proj_snoc_icmp]

private theorem listens_snoc_icmp {M : Type} (l : List (Ev M)) (t : Nat) (err : IcmpError M) :
    HostForm.listens (l ++ [.entry (.icmp t err)]) = HostForm.listens l := by
  unfold HostForm.listens
  rw [entries_snoc_icmp, lastCall_snoc_icmp]

private theorem connectionLive_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (reopened : Bool) :
    connectionLive a (tr ++ [.icmp t err]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_snoc_icmp, List.any_append]
  simp [Entry.openCall]

private theorem any_closeCall_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    (tr ++ [Entry.icmp t err]).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]; simp [Entry.closeCall]

private theorem any_abortCall_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    (tr ++ [Entry.icmp t err]).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]; simp [Entry.abortCall]

private theorem congestionNow_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    congestionNow (tr ++ [.icmp t err]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append, List.filterMap_append]
  simp

private theorem dupAcks_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    dupAcks a (tr ++ [.icmp t err]) = dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_snoc, List.foldl_append]
  rfl

private theorem inRecovery_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    inRecovery a (tr ++ [.icmp t err]) = inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_snoc, List.foldl_append]
  rfl

private theorem lossEpisode_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    lossEpisode a (tr ++ [.icmp t err]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_snoc, List.foldl_append]
  rfl

private theorem sendStream_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    sendStream (tr ++ [.icmp t err]) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append]
  simp

private theorem receivedStream_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    receivedStream (tr ++ [.icmp t err]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  simp

private theorem written_snoc_icmp {M : Type} (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    written (tr ++ [.icmp t err]) = written tr := by
  unfold written
  rw [sendStream_snoc_icmp]

private theorem sentNew_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    sentNew a (tr ++ [.icmp t err]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc, List.map_append, List.sum_append]
  simp

private theorem lastReductionOffset_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    lastReductionOffset a (tr ++ [.icmp t err]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_snoc, List.foldl_append]
  rfl

private theorem reducedThisWindow_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) :
    reducedThisWindow a (tr ++ [.icmp t err]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_icmp, proj_snoc_icmp, sentNew_snoc_icmp]

private theorem sentOnce_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (err : IcmpError M) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.icmp t err]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    exact h j (by simp; omega) hne z m (by rwa [getElem?_snoc_lt hj])
      (by rwa [take_snoc_le tr _ (by omega)]) y hocc
      (fun l hl1 hl2 => by
        rw [take_snoc_le tr _ (by omega)]
        exact hout l hl1 hl2)
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_getElem?_snoc_ne hzj (by intro h; cases h)
    rw [getElem?_snoc_lt hjlt] at hzj
    rw [take_snoc_le tr _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_snoc_le tr _ (by omega)] at this)

private theorem rtoRecoveryPoint_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) :
    rtoRecoveryPoint a (tr ++ [.icmp t err]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint; rw [prefixes_snoc, List.foldl_append]; rfl

private theorem stalledSince_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.icmp t err]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl]
  rw [proj_snoc_icmp, hout]; rfl

private theorem probeTransmissions_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.icmp t err]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl]
  rw [proj_snoc_icmp, hout]; rfl

private theorem lastSend_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) (y : UInt32) :
    lastSend p a (tr ++ [.icmp t err]) y = lastSend p a tr y := by
  unfold lastSend; rw [prefixes_snoc, List.foldl_append]; rfl

private theorem sameStall_snoc_icmp {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) (y : UInt32) (k : Nat)
    (hs : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [.icmp t err]) y k (tr ++ [Entry.icmp t err]).length := by
  have hlen : (tr ++ [Entry.icmp t err]).length = tr.length + 1 := by simp
  have hp_ge : ∀ l, tr.length ≤ l → proj ((tr ++ [Entry.icmp t err]).take l) = proj tr := by
    intro l hl
    by_cases h1 : l = tr.length
    · subst h1; rw [take_snoc_le _ _ (Nat.le_refl _), List.take_length]
    · have htk : (tr ++ [Entry.icmp t err]).take l = tr ++ [.icmp t err] :=
        List.take_of_length_le (by simp; omega)
      rw [htk, proj_snoc_icmp]
  have htake_full : proj ((tr ++ [Entry.icmp t err]).take (tr.length + 1)) = proj tr :=
    hp_ge (tr.length + 1) (by omega)
  have htake_old : proj (tr.take tr.length) = proj tr := by rw [List.take_length]
  rcases hs with ⟨hklt, h1, h2⟩
  rw [hlen]
  refine ⟨by omega, fun l hkl hlj => ?_, fun l rx m hkl hlj hget hack hact => ?_⟩
  · rw [htake_full]
    by_cases hlt : l ≤ tr.length
    · rw [take_snoc_le _ _ hlt]
      simpa [htake_old] using h1 l hkl hlt
    · rw [hp_ge l (by omega)]
      simpa [htake_old] using h1 tr.length (by omega) (Nat.le_refl _)
  · have hlt : l < tr.length := lt_of_getElem?_snoc_ne hget (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hget
    rw [take_snoc_le _ _ (by omega), take_snoc_le _ _ (by omega)]
    exact h2 l rx m hkl hlt hget hack hact

private theorem rtoAfter_snoc_icmp {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M) :
    rtoAfter p a (tr ++ [.icmp t err]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append]
  dsimp only [List.foldl, rtoStep]
  simp [proj_snoc_icmp]

private theorem urgentEndOffset_snoc_icmp {M : Type} (tr : List (Entry M))
    (t : Nat) (err : IcmpError M) :
    urgentEndOffset (tr ++ [.icmp t err]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_snoc, List.foldl_append]; rfl

private theorem sum_range_snoc {M : Type}
    (tr : List (Entry M)) (e1 : Entry M) (i : Nat) (hi : i < tr.length)
    (g1 g2 : Nat → Nat)
    (h1 : g1 tr.length = 0)
    (hagree : ∀ k, k < tr.length → g1 k = g2 k) :
    (((List.range (tr ++ [e1]).length).filter
        (fun k => i < k ∧ k ≤ (tr ++ [e1]).length - 1)).map g1).sum =
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map g2).sum := by
  have hlen : (tr ++ [e1]).length = tr.length + 1 := by simp
  rw [hlen, List.range_succ, List.filter_append, List.map_append, List.sum_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) = true := by simp; omega
  have htail : (([tr.length].filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1))).map g1).sum = 0 := by
    simp only [List.filter_cons, hc1, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
      h1, List.sum_cons, List.sum_nil]
    rfl
  rw [htail, Nat.add_zero]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  congr 1
  apply List.map_congr_left; intro k hk
  exact hagree k (List.mem_range.mp (List.mem_filter.mp hk).1)

private theorem maxSmss_snoc_icmp {M : Type}
    (tr : List (Entry M)) (t : Nat) (err : IcmpError M)
    (i : Nat) (hi : i < tr.length) :
    let tr' := tr ++ [.icmp t err]
    maxSmssInRange tr' i (tr'.length - 1) = maxSmssInRange tr i (tr.length - 1) := by
  dsimp only
  have hlen : (tr ++ [Entry.icmp t err]).length = tr.length + 1 := by simp
  unfold maxSmssInRange
  rw [hlen, List.range_succ, List.filter_append, List.filterMap_append]
  have hc1 : decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) = true := by simp; omega
  simp only [List.filter_cons, hc1, ↓reduceIte, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, List.append_nil]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  congr 1
  apply List.filterMap_congr; intro k hk
  have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [getElem?_snoc_lt hklt]

private theorem listenCarried_snoc_icmp_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (err : IcmpError M)
    (hne : phase a (proj (entries xs)) ≠ .start) :
    listenCarried a (xs ++ [Ev.entry (Entry.icmp t err)]) = listenCarried a xs := by
  have hp1 : proj (entries (xs ++ [Ev.entry (Entry.icmp t err)])) = proj (entries xs) := by
    rw [entries_snoc_icmp, proj_snoc_icmp]
  have hsp : startPrefix a (xs ++ [Ev.entry (Entry.icmp t err)]) = startPrefix a xs := by
    unfold startPrefix
    have hlen : (xs ++ [Ev.entry (Entry.icmp t err)]).length + 1 = (xs.length + 1) + 1 := by simp
    rw [hlen, List.range_succ, List.filter_append]
    have hne_b : (phase a (proj (entries xs)) == .start) = false := beq_eq_false_iff_ne.mpr hne
    have hf1 : (phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t err)]).take (xs.length + 1)))) == .start) = false := by
      rw [List.take_of_length_le (by simp), hp1, hne_b]
    have hfc : (List.range (xs.length + 1)).filter
        (fun n => phase a (proj (entries ((xs ++ [Ev.entry (Entry.icmp t err)]).take n))) == .start) =
        (List.range (xs.length + 1)).filter
        (fun n => phase a (proj (entries (xs.take n))) == .start) := by
      apply List.filter_congr; intro n hn
      have hle : n ≤ xs.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
      rw [List.take_append_of_le_length hle]
    rw [hfc]
    simp only [List.filter_cons, hf1, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
    set flt := (List.range (xs.length + 1)).filter (fun n => phase a (proj (entries (xs.take n))) == .start)
    have hk_le : flt.getLast?.getD 0 ≤ xs.length := by
      cases hgl : flt.getLast? with
      | none => simp
      | some k => exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1)
    rw [List.take_append_of_le_length hk_le]
  unfold listenCarried; dsimp only; rw [hsp]
  have hpre_le : (startPrefix a xs).length ≤ xs.length := by unfold startPrefix; simp
  rw [List.drop_append_of_le_length hpre_le, List.filter_append]
  simp

private theorem incReopens_snoc_same_proto {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (inc : Inc M) (e1 : Ev M)
    (hproto : ({ inc with own := inc.own ++ [e1] } : Inc M).proto = inc.proto)
    (h : IncReopens cfgOf secret tolPpm (init ++ [inc])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [e1] }]) := by
  let inc' : Inc M := { inc with own := inc.own ++ [e1] }
  have hres_eq : ∀ rest : List (Conn M),
      proj (entries (resumedOwn (rest ++ [inc'.toConn]))) =
      proj (entries (resumedOwn (rest ++ [inc.toConn]))) := by
    intro rest
    cases rest with
    | nil =>
      cases hs : inc.start with
      | resumed _ =>
        simp only [List.nil_append, resumedOwn, inc', Inc.toConn, hs, Start.isResumed, ↓reduceIte]
        have heq1 : proj (entries (inc.carried ++ (inc.own ++ [e1]))) =
            proj (entries (inc.carried ++ inc.own)) := hproto
        have hcar : proj (entries (inc.carried ++ (inc.own ++ [e1]))) =
            proj (entries inc.carried) ++ proj (entries (inc.own ++ [e1])) := by
          rw [TcpLayerTopRecoverable.entries_append, proj, List.filterMap_append]; rfl
        have hcar2 : proj (entries (inc.carried ++ inc.own)) =
            proj (entries inc.carried) ++ proj (entries inc.own) := by
          rw [TcpLayerTopRecoverable.entries_append, proj, List.filterMap_append]; rfl
        rw [hcar, hcar2] at heq1
        exact List.append_cancel_left heq1
      | _ => simp [resumedOwn, inc', Inc.toConn, hs, Start.isResumed]
    | cons a ds => rfl
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, trivial⟩
      simpa [inc', hproto] using h.1 hre net hnet
    | cons b ds =>
      simp only [List.cons_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, ih h.2⟩
      have h0 := h.1 hre net hnet
      rw [List.map_append, List.map_singleton] at h0 ⊢
      simpa [inc', hres_eq (ds.map Inc.toConn)] using h0

/-- Appending only the matched `.icmp t err` entry preserves `EndpointTraceUntimed` and
`NoPendingEndpointObligations`, given `IcmpPathMtuOk` for the extended log and
that a soft in-flight error owes no report. -/
theorem endpointTraceUntimed_and_noPending_snoc_icmp_quiet
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (err : IcmpError M)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ e ∈ tr, e.time ≤ t)
    (hquiet : err.soft = true → err.seqInFlight a (proj tr) = true → reportsOn cfg tr = false)
    (pmtu : IcmpPathMtuOk (cfgOf secret) a (tr ++ [Entry.icmp t err])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.icmp t err]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [Entry.icmp t err]) reopened := by
  let e : Entry M := .icmp t err
  let tr' : List (Entry M) := tr ++ [e]
  have hproj' : proj tr' = proj tr := proj_snoc_icmp tr t err
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, hValidU,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, by rw [hproj']; exact hValidU,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hShape x h
      · trivial
    · intro i j hij x y hx hy
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hy' : y = e := Option.some.inj (by simpa [tr'] using hy.symm)
        subst hy'
        rw [getElem?_snoc_lt (by omega)] at hx
        exact ht x (List.mem_of_getElem? hx)
      · have hj' : j < tr.length := by omega
        rw [getElem?_snoc_lt (by omega)] at hx
        rw [getElem?_snoc_lt hj'] at hy
        exact hTimes i j hij x y hx hy
    · exact icmpForallPrefixesSnoc hRttClear trivial
    · exact icmpForallPrefixesSnoc hRetxTim trivial
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hne hsack
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hlt
      rw [take_snoc_le tr e (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], hocc⟩
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
      rw [getElem?_snoc_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · refine Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], hr, ?_⟩
        rwa [take_snoc_le tr e (by omega)]
      · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], hticks⟩
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega)] at honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_icmp tr t err hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · exact r1Ok_snoc_nonSend cfg a tr e (by intro x m; simp [e]) hR1
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
              by rwa [getElem?_snoc_lt hklt]⟩⟩
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)]
      rcases hTimClose i ti c hc hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        rw [take_snoc_le tr e (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · exact icmpForallPrefixesSnoc hKeepAlive trivial
    · exact hCongRec.snoc_nonSend_nonRecord (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append hjlt] at hout
      have hre_eq := reactionEnd_snoc_icmp tr t err hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_icmp tr t err hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [icmpRangeFilterSnoc (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr (Entry.icmp t err) (by omega)]
    · exact icmpForallPrefixesSnoc hCwndBnd trivial
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        rw [take_snoc_le tr e (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [rtoAtReaction_snoc_icmp cfg.rto a tr t err hilt]⟩
      · have hklt := ecnHoldExpiry_snoc_lt hk (by simp [e, Entry.ecnHoldExpiry?])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi
        rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        rw [rtoAtReaction_snoc_icmp cfg.rto a tr t err hilt]
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hcv hrec hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hect hflight hprobe
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hmay hect hcv hred
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)], hlt, by rwa [take_snoc_le tr e (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
            by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
          by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · exact icmpForallPrefixesSnoc hSendUrg trivial
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      have hjlt : j < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢
      rw [take_snoc_le tr e (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    · exact icmpForallPrefixesSnoc hUserState trivial
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hs x m h
            · cases h
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hr x m h
            · cases h
        · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
          rw [getElem?_snoc_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · intro hnf; exact icmpForallPrefixesSnoc (hPush hnf) trivial
    · obtain ⟨hIcmp, _⟩ := hIcmp
      refine ⟨?_, pmtu⟩
      refine ⟨fun i ti ci hi => ?_, fun i ti ie hi hlen => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        exact hIcmp.1 i ti ci hi
      · have hilt : i < tr.length := by simp only [List.length_append, List.length_singleton] at hlen; omega
        rw [getElem?_snoc_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr e (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_snoc_lt hklt] at hk
            rw [take_snoc_le tr e (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_snoc_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
    · exact icmpForallPrefixesSnoc hIpFields trivial
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr hlen7 => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (fun s n => by simp [e])
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hrep
        rw [take_snoc_le tr e (by omega)] at hcub hpc
        rw [reactionEnd_snoc_icmp tr t err hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hrej pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_icmp tr t err hilt]) pc' (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        have hi'lt : i' < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hi'lt] at hi'; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hrep
        rw [take_snoc_le tr e (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_eq := reactionEnd_snoc_icmp tr t err hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_icmp tr t err hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [icmpRangeFilterSnoc (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hrek pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_icmp tr t err hilt]) pc' (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt hklt, take_snoc_le tr (Entry.icmp t err) (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
          by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hss hep hr
        refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hilt ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr hlen7)
        intro s0 n0 h0
        simp [e] at h0
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt hilt] at hi)⟩
    · intro x m hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h
      · exact hRetRoute x m h
      · cases h
    · exact icmpForallPrefixesSnoc hSendData trivial
    · exact icmpForallPrefixesSnoc hSendAfter trivial
    · exact icmpForallPrefixesSnoc hFinAfter trivial
    · intro pe hpe hnf
      rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hAbortCall pe h hnf
      · trivial
    · exact icmpForallPrefixesSnoc hRecvData trivial
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
          by rwa [hproj'], by rwa [hproj']⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
          by rwa [take_snoc_le tr e (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append tr [e] j i (by omega)]; exact hji, xr, mr,
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))))
    · exact icmpForallPrefixesSnoc hRefused trivial
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · exact icmpForallPrefixesSnoc hLossDet trivial
    · exact icmpForallPrefixesSnoc hSynReq trivial
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
            fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, x, m, hji, by rwa [reactionEnd_snoc_icmp tr t err (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], h1, h2, h3, h4,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission =>
        rw [take_snoc_le tr e (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | abandoned n =>
        obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
    · exact timestampOfferOk_snoc (fun _ _ h => absurd h (by simp [e]))
        (fun _ _ h => absurd h (by simp [e])) hTsOffer
    · exact hChallenge.snoc_nonReceive (fun _ _ h => nomatch h)
    · exact hIsn.snoc_nonSend (fun _ _ h => nomatch h)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hinf hron
        have := hNoIcmp i ti ie hi hsoft hinf hron
        simp only [tr', List.length_append, List.length_singleton]; omega
      · exfalso
        have hlen : i < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        have hieq : i = tr.length := by omega
        subst hieq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
        obtain ⟨rfl, rfl⟩ := Entry.icmp.inj (Option.some.inj hi)
        rw [take_snoc_le tr e (Nat.le_refl _), List.take_length] at hinf hron
        rw [hquiet hsoft hinf] at hron
        cases hron
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_icmp tr t err hilt],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega)] at honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_icmp tr t err hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp only [tr', List.length_append, List.length_singleton]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩

/-- `RowReads.iss_guard` across the PMTU update. The state, SND.UNA, ISS, the data end, the
hold and the marker are kept. At SND.UNA = ISS a lowered SMSS follows `PathMtuWindow`: a window of
at most one SMSS stays at most the old one (the old guard), and a larger one becomes
`min cwnd (initialWindow cmss)`, above `cmss` since a cut SMSS is positive (icmp.rs:
`room > ip + 20 + options`); an unlowered SMSS keeps the window. -/
theorem issGuard_of_pmtu_no_reduce {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {pmss smss cmss cwnd : U64} {ow : Bool}
    (old : TcpLayerTopRowReads.IssGuard row)
    (hshape : row' = { row with
      owes := ow,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } })
    (hwin : PathMtuWindow row cmss cwnd) (hcmle : cmss.val ≤ row.congestion.mss.val)
    (hcpos : cmss.val < row.congestion.mss.val → 0 < cmss.val) :
    TcpLayerTopRowReads.IssGuard row' := by
  subst hshape
  intro st hu
  obtain ⟨hold, guard, wait⟩ := old st hu
  exact ⟨hold, fun hle => guard (hwin.small_of_small hcmle (Or.inr hu) hcpos hle),
    fun hm hle => wait hm (hwin.small_of_small hcmle (Or.inr hu) hcpos hle)⟩


/-- `RowRecords` across a PMTU no-reduction update that appends `[.icmp t ie]`
and updates `(owes, agreed.send_mss, congestion.mss, send_cold.path_mss)` while
preserving `RowPathCong`. -/
theorem rowRecords_of_pmtu_no_reduce {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {pmss smss cmss cwnd : U64} {ow : Bool} (t : Nat) (ie : IcmpError Msg)
    (h : RowRecords lwE row inc) (hpath' : RowPathCong row' inc')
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
    (unchanged : established inc.agreed inc.proto = true →
      cmss = row.congestion.mss ∧ cwnd = row.congestion.cwnd) :
    RowRecords lwE row' inc' := by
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
  · exact recovery.append_quiet (iwRow := keepIw) (by rw [hshape]; exact id) (by rw [hshape]) (by rw [hshape])
      (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
      (by rw [hshape]) (by rw [hshape])
      (by rw [hshape]) hag hlog quiet (by rw [hshape]; exact id) (by rw [hshape])
      (fun old => TcpLayerTopRowRecovery.karnUnsampled_snoc old (by rw [hshape]; exact id)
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
        h0.recover_unsent⟩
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
      obtain ⟨ss0, cw0, ord0⟩ := o four'
      refine ⟨Nat.le_trans hcmle ss0, fun hp => ?_, ord0⟩
      have c0 : row.congestion.mss.val ≤ row.congestion.cwnd.val := cw0 hp
      show cmss.val ≤ cwnd.val
      by_cases low : (row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧
          cmss < row.congestion.mss
      · by_cases one : row.congestion.cwnd.val ≤ row.congestion.mss.val
        · rw [(hwin.1 low).1 one]; omega
        · rw [(hwin.1 low).2 (Nat.lt_of_not_le one)]
          have := TcpLayerTopRowReads.le_initialWindow cmss.val
          omega
      · rw [hwin.2 low]; omega
    case iss_guard =>
      exact issGuard_of_pmtu_no_reduce reads.iss_guard hshape hwin hcmle hcpos
    case seat_reads =>
      -- an unseated row keeps a window above the (lowered) SMSS (`PathMtuWindow.wide_of_wide`)
      exact TcpLayerTopRowReads.seatReads_of_append reads.seat_reads (by rw [hshape])
        (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
        (fun h => by rw [hshape]; exact hwin.wide_of_wide hcmle hcpos h) (by rw [hshape]) hag _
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
  · exact sack.of_append (by rw [hshape]; exact id) (by rw [hshape]) hag hlog
      (fun e he => (quiet e he).2.1)
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (by rw [hshape]) (by rw [hshape]) (by rw [hshape])
      (TcpLayerTopRowSack.FirstOwed.frame_cut sack.first_owed (by rw [hshape]; exact id)
        (by rw [hshape]; exact id) (by rw [hshape]) (by rw [hshape])
        (by rw [hshape]; exact id) (fun _ => by rw [hshape]) (by rw [hshape]) (by rw [hshape])
        (by rw [hshape]; exact hcmle) (by rw [hshape]; exact hcpos) hag hlog
        (fun e he => TcpLayerTopRowSackFirst.Calm.of_quiet (quiet e he))
        (congrArg (·.una) (TcpLayerTopRowRecovery.sndState_append_quiet _ _ _ quiet)))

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

/-- One own event of an existing record's live incarnation, read against the
records before it (the single-event form of `hostReads_append2_existing_conn`). -/
private theorem hostReads_snoc_existing_conn {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (x1 : Tagged M) (init : List (Inc M)) (inc : Inc M)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hend_ns : ended (({ inc with own := inc.own ++ [x1.ev] } : Inc M).proto) = true →
      nextStart ({ inc with own := inc.own ++ [x1.ev] } : Inc M).toConn = .fresh)
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [x1.ev] }]))
    (htag1 : TagOk inc.pair x1)
    (hok : ({ inc with own := inc.own ++ [x1.ev] } : Inc M).Ok cfgOf secret tolPpm cfg)
    (hev1 : EvOk cs log (.conn nm x1))
    (hno1 : x1.ev.isOpen = false)
    (htime1 : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x1.ev.time = some tb → ta ≤ tb)
    (huniq_tcb1 : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x1.ev] }])
        ((subLog nm log).length + 1) (awaitsAt nm log)).tcbs →
      p ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x1])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x1.ev] }] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlis_all, hto_listen, hpw⟩ := hreads
  set inc' : Inc M := { inc with own := inc.own ++ [x1.ev] }
  set cs' : Nat → List (Inc M) := fun n => if n = nm then init ++ [inc'] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  obtain ⟨hfirst, hlink, hplink, _, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hstate_le : ∀ k, k ≤ totalOwn (init ++ [inc]) → ∀ aw,
      stateOf (init ++ [inc']) k aw = stateOf (init ++ [inc]) k aw := by
    intro k hk aw
    unfold stateOf
    by_cases hlt : k < totalOwn init
    · rw [current_append_left init [inc'] hlt, current_append_left init [inc] hlt]
    · have hge : totalOwn init ≤ k := by omega
      rw [current_append_right init [inc'] (by simp) hge,
          current_append_right init [inc] (by simp) hge]
      simp only [current]
      have hkle : k - totalOwn init ≤ inc.own.length := by
        rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
      simp [inc', List.take_append_of_le_length hkle]
  have hrec_pre : ∀ k, k ≤ log.length → ∀ n,
      recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k _ n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact hstate_le _ hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hheld_pre : ∀ k, k ≤ log.length → held cs' (log.take k) = held cs (log.take k) := by
    intro k hk
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k hk n]
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k hk n]
  have hkey_pre (pre : List (HostEv M)) (n : Nat)
      (hn : n = nm → (subLog n pre).length ≤ totalOwn (init ++ [inc])) :
      (current (cs' n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey =
        (current (cs n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey := by
    by_cases heq : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm, inc']
      exact TcpLayerTopHandshakeHostLog.hardIcmpKey_current_snoc_own_extend_le init inc x1.ev (hn rfl)
    · simp [cs', heq]
  have hts_pre (pre : List (HostEv M)) (n : Nat)
      (hn : n = nm → (subLog n pre).length ≤ totalOwn (init ++ [inc])) :
      tsForNewAt cs' pre n = tsForNewAt cs pre n := by
    have read (c : Nat → List (Inc M)) :
        tsForNewAt c pre n =
          (((current (c n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      cases current (c n) (subLog n pre).length <;> rfl
    rw [read cs', read cs, hkey_pre pre n hn]
  have hsub1 : subLog nm (log ++ [HostEv.conn nm x1]) = subLog nm log ++ [x1] :=
    subLog_snoc_eq nm log x1
  have haw1 : awaitsAt nm (log ++ [HostEv.conn nm x1]) = awaitsAt nm log :=
    awaitsAt_snoc_non_open nm log x1 hno1
  have blocked_old : ∀ n k, 1 ≤ k → k ≤ (subLog n log).length →
      ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [HostEv.conn nm x1]) k) = some aw ∧
        otherListenerAt cs' (hostPrefixAt n (log ++ [HostEv.conn nm x1]) k) n aw) ↔
       (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
        otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
    intro n k positive bounded
    rw [hostPrefixAt_append_left n log [HostEv.conn nm x1] k positive bounded]
    obtain ⟨m, hm, historyPrefix⟩ := hostPrefixAt_eq_take n log k
    rw [historyPrefix]
    constructor
    · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
      exact ⟨aw, awaited, other, named, different, otherAw,
        by rwa [← hrec_pre m hm other], overlap⟩
    · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
      exact ⟨aw, awaited, other, named, different, otherAw,
        by rwa [hrec_pre m hm other], overlap⟩
  have hgetNew : ∀ i e, (log ++ [HostEv.conn nm x1])[i]? = some e → ¬ i < log.length →
      i = log.length ∧ e = HostEv.conn nm x1 := by
    intro i e hi hilt
    have hlen : i < log.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
    have hieq : i = log.length := by omega
    subst hieq
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hi
    exact ⟨rfl, hi.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads
  · intro n hn
    rw [TcpLayerTopHandshakeHostLog.names_append] at hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hsub1]
      refine ⟨?_, ?_, ?_, hreop, ?_, ?_, ?_, ?_, ?_⟩
      · cases init with
        | nil =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨inc', [], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨a, ds ++ [inc'], rfl, hst, hcr⟩
      · rw [List.map_append] at hlink ⊢
        have hstep : ∀ before (xs : List (Conn M)) (c : Conn M) (es : List (Ev M)),
            Linked before (xs ++ [c]) → Linked before (xs ++ [{ c with own := c.own ++ es }]) := by
          intro before xs
          induction xs generalizing before with
          | nil => intro _ _ _; simp [Linked]
          | cons a rest ih =>
            intro c es hl
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, Linked] at hl ⊢
              exact ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2⟩, trivial⟩
            | cons b ds =>
              simp only [List.cons_append, Linked] at hl ⊢
              exact ⟨hl.1, ih (some a) c es hl.2⟩
        exact hstep none (init.map Inc.toConn) inc.toConn [x1.ev] hlink
      · have hpl : ∀ (xs : List (Inc M)) (c : Inc M) (es : List (Ev M)),
            PairsLinked (xs ++ [c]) → PairsLinked (xs ++ [{ c with own := c.own ++ es }]) := by
          intro xs
          induction xs with
          | nil => intro _ _ _; simp [PairsLinked]
          | cons a rest ih =>
            intro c es hl
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, PairsLinked] at hl ⊢
              refine ⟨?_, trivial⟩
              rcases hl.1 with hp | ⟨hst, hne_own⟩
              · exact Or.inl hp
              · exact Or.inr ⟨hst, fun hnil => hne_own (List.append_eq_nil_iff.mp hnil).1⟩
            | cons b ds =>
              simp only [List.cons_append, PairsLinked] at hl ⊢
              exact ⟨hl.1, ih c es hl.2⟩
        exact hpl init inc [x1.ev] hplink
      · intro c hlast hend
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at hlast
        subst hlast; exact Or.inl (hend_ns hend)
      · simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, inc'] at hflat ⊢
        rw [hflat, List.append_assoc]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hxlog := mem_conn_of_mem_subLog hx
        rw [List.mem_singleton] at hb
        subst hb
        exact htime1 (HostEv.conn nm x) hxlog ta tb hta htb
      · intro k y hk
        by_cases hklt : k < (subLog nm log).length
        · rw [List.getElem?_append_left hklt] at hk
          obtain ⟨c, hc, ht⟩ := htag_sub k y hk
          by_cases hki : k < totalOwn init
          · rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, by rw [incAt_append_left init [inc'] hki]; exact hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hklt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine ⟨inc', ?_, ht⟩
            rw [incAt_append_right init [inc'] hge]
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            simp [incAt, hlt_own']
        · have hlen : k < (subLog nm log).length + 1 := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simp at this; omega
          have hge : totalOwn init ≤ k := by rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hklt; omega
          have hlt' : k - totalOwn init < inc'.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlen; simp [inc']; omega
          have hinc' : incAt (init ++ [inc']) k = some inc' := by
            rw [incAt_append_right init [inc'] hge]; simp [incAt, hlt']
          have hk1 : k = (subLog nm log).length := by omega
          subst hk1; simp at hk; subst hk; exact ⟨inc', hinc', htag1⟩
      · intro c hc
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hi | rfl
        · exact hok_sub c (List.mem_append_left _ hi)
        · exact hok
    · simp only [cs', hne, ↓reduceIte]
      rw [subLog_snoc_ne (Ne.symm hne)]
      have hmem_n : n ∈ names log := by
        rw [List.mem_append] at hn
        rcases hn with h | h
        · exact h
        · simp [names] at h; exact absurd h hne
      exact hrecs n hmem_n
  -- 2. EvOk
  · intro i e hi
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      have bounded (n : Nat) (eq : n = nm) :
          (subLog n (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
        subst n
        rw [← htot]
        exact subLog_length_take_le nm log i
      exact TcpLayerTopHandshakeHostLog.evOk_congr (hheld_pre i (by omega)).symm
        (fun n _ => (hrec_pre i (by omega) n).symm)
        (fun n _ _ => (hrec_pre i (by omega) n).symm)
        (fun n _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hkey_pre _ n (bounded n)).symm)
        (hev_all i e hi)
    · obtain ⟨rfl, rfl⟩ := hgetNew i e hi hilt
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have hheld_full : held cs' log = held cs log := by
        simpa [List.take_length] using hheld_pre log.length (Nat.le_refl _)
      have hrec_full : ∀ n, recordAt cs' log n = recordAt cs log n := fun n => by
        simpa [List.take_length] using hrec_pre log.length (Nat.le_refl _) n
      have bounded (n : Nat) (eq : n = nm) :
          (subLog n log).length ≤ totalOwn (init ++ [inc]) := by
        subst n
        rw [htot]
      exact TcpLayerTopHandshakeHostLog.evOk_congr hheld_full.symm
        (fun n _ => (hrec_full n).symm) (fun n _ _ => (hrec_full n).symm)
        (fun n _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hkey_pre _ n (bounded n)).symm) hev1
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · exfalso
        obtain ⟨-, he⟩ := hgetNew i _ hi hilt
        simp only [HostEv.conn.injEq] at he
        obtain ⟨-, rfl⟩ := he
        rcases hpass with ⟨t0, la, hy⟩
        rw [hy] at hno1; simp [Ev.isOpen] at hno1
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        obtain ⟨-, he⟩ := hgetNew i _ hi hge
        cases he
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      by_cases hne : n = nm
      · subst n
        simp only [cs', ↓reduceIte]
        have hle : (subLog nm (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
          rw [← htot]; exact subLog_length_take_le nm log i
        rw [hcs_nm] at hcur
        by_cases hlt_init : (subLog nm (log.take i)).length < totalOwn init
        · rw [current_append_left init [inc] hlt_init] at hcur
          exact ⟨nm, hn, c, evs, by simp only [↓reduceIte]; rw [current_append_left init [inc'] hlt_init]; exact hcur, hend, hns, hnr, hdisj⟩
        · have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          have hkle : (subLog nm (log.take i)).length - totalOwn init ≤ inc.own.length := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hle; omega
          refine ⟨nm, hn, inc', _, ?_, hend, hns, hnr, hdisj⟩
          simp only [↓reduceIte]
          rw [current_append_right init [inc'] (by simp) hge_init]
          simp [current, inc', List.take_append_of_le_length hkle]
      · exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. TcbUnique
  · intro k n1 n2 p hne h1 h2
    by_cases hk : k ≤ log.length
    · rw [List.take_append_of_le_length hk] at h1 h2
      rw [hrec_pre k hk n1] at h1
      rw [hrec_pre k hk n2] at h2
      exact huniq_all k n1 n2 p hne h1 h2
    · have htk : (log ++ [HostEv.conn nm x1]).take k = log ++ [HostEv.conn nm x1] :=
        List.take_of_length_le (by simp; omega)
      have hrec_other : ∀ n, n ≠ nm →
          recordAt cs' ((log ++ [HostEv.conn nm x1]).take k) n = recordAt cs log n := by
        intro n hnn
        unfold recordAt; simp only [cs', hnn, ↓reduceIte]
        rw [htk, subLog_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
      have hrec_self :
          recordAt cs' ((log ++ [HostEv.conn nm x1]).take k) nm =
            stateOf (init ++ [inc']) ((subLog nm log).length + 1) (awaitsAt nm log) := by
        unfold recordAt; simp only [cs', ↓reduceIte]
        rw [htk, hsub1, haw1]; simp
      by_cases hn1 : n1 = nm
      · subst hn1
        rw [hrec_self] at h1
        rw [hrec_other n2 (Ne.symm hne)] at h2
        exact huniq_tcb1 n2 p (Ne.symm hne) h1 h2
      · by_cases hn2 : n2 = nm
        · subst hn2
          rw [hrec_other n1 hn1] at h1
          rw [hrec_self] at h2
          exact huniq_tcb1 n1 p hn1 h2 h1
        · rw [hrec_other n1 hn1] at h1
          rw [hrec_other n2 hn2] at h2
          have := huniq_all log.length n1 n2 p hne
          rw [List.take_length] at this
          exact this h1 h2
  -- 5. ActiveOpenUnique
  · intro i n x t l b r p hi hx hp n' hne'
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega), hrec_pre i (by omega) n']
      rw [List.take_append_of_le_length (by omega)] at hp
      have hp' : x.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        rcases hp with h | ⟨c, hc, hcp⟩
        · exact Or.inl h
        · right
          by_cases hnn : n = nm
          · subst hnn
            simp only [cs', ↓reduceIte] at hc
            rw [hcs_nm]
            have hlt_tot : (subLog n (log.take i)).length < totalOwn (init ++ [inc]) := by
              rw [← htot]
              have hsplit : log = log.take i ++ HostEv.conn n x :: log.drop (i + 1) := by
                have hget : log[i] = HostEv.conn n x := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hi)
                conv_lhs => rw [← List.take_append_drop i log, List.drop_eq_getElem_cons hilt, hget]
              conv_rhs => rw [hsplit, TcpLayerTopHandshakeHostLog.subLog_append]
              simp [subLog]
            by_cases hki : (subLog n (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              exact ⟨c, by rw [incAt_append_left init [inc] hki]; exact hc, hcp⟩
            · have hge : totalOwn init ≤ (subLog n (log.take i)).length := by omega
              rw [incAt_append_right init [inc'] hge] at hc
              have hlt_own : (subLog n (log.take i)).length - totalOwn init < inc.own.length := by
                rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt_tot; omega
              have hlt_own' : (subLog n (log.take i)).length - totalOwn init < inc'.own.length := by
                simp [inc']; omega
              simp only [incAt, hlt_own', ↓reduceIte, Option.some.injEq] at hc
              subst hc
              exact ⟨inc, by rw [incAt_append_right init [inc] hge]; simp [incAt, hlt_own], hcp⟩
          · simp only [cs', hnn, ↓reduceIte] at hc
            exact ⟨c, hc, hcp⟩
      exact hact_all i n x t l b r p hi hx hp' n' hne'
    · exfalso
      obtain ⟨-, he⟩ := hgetNew i _ hi hilt
      simp only [HostEv.conn.injEq] at he
      obtain ⟨-, rfl⟩ := he
      rw [hx] at hno1; simp [Ev.isOpen] at hno1
  -- 6. ListenUnique
  · intro k n1 n2 aw1 aw2 different member1 member2
    by_cases before : k ≤ log.length
    · rw [List.take_append_of_le_length before, hrec_pre k before n1] at member1
      rw [List.take_append_of_le_length before, hrec_pre k before n2] at member2
      exact hlis_all k n1 n2 aw1 aw2 different member1 member2
    · have noPassive1 : ∀ t la, x1.ev ≠ .entry (.user t (.openPassive la)) := by
        intro t la same
        rw [same] at hno1
        cases hno1
      have historyPrefix : (log ++ [HostEv.conn nm x1]).take k = log ++ [HostEv.conn nm x1] :=
        List.take_of_length_le (by simp; omega)
      have oldMember : ∀ n w,
          w ∈ (recordAt cs' ((log ++ [HostEv.conn nm x1]).take k) n).listening →
          w ∈ (recordAt cs (log.take log.length) n).listening := by
        intro n w member
        rw [List.take_length]
        rw [historyPrefix] at member
        by_cases same : n = nm
        · subst n
          have oldRecord : recordAt cs log nm =
              stateOf (init ++ [inc]) (totalOwn (init ++ [inc])) (awaitsAt nm log) := by
            simp only [recordAt, hcs_nm, htot]
          rw [oldRecord]
          simp only [recordAt, cs', ↓reduceIte] at member
          rw [hsub1, List.length_append, List.length_singleton, htot, haw1] at member
          exact listening_snoc_extend_sub init inc x1.ev (awaitsAt nm log) (awaitsAt nm log)
            noPassive1 (fun _ => rfl) w member
        · have otherRecord : recordAt cs' (log ++ [HostEv.conn nm x1]) n = recordAt cs log n := by
            unfold recordAt
            simp only [cs', same, ↓reduceIte]
            rw [subLog_snoc_ne (Ne.symm same), awaitsAt_snoc_ne (Ne.symm same)]
          rw [otherRecord] at member
          exact member
      exact hlis_all log.length n1 n2 aw1 aw2 different
        (oldMember n1 aw1 member1) (oldMember n2 aw2 member2)
  -- 7. ToListen
  · intro n named idx current member ended next
    have oldNamed : n ∈ names log := by
      rw [TcpLayerTopHandshakeHostLog.names_append] at named
      rcases List.mem_append.mp named with named | named
      · exact named
      · simp only [names, List.mem_cons, List.not_mem_nil, or_false] at named
        subst named; exact hmem
    have oldReads := hrecs n oldNamed
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at member ⊢
      by_cases previous : idx < init.length
      · have oldMember : (init ++ [inc])[idx]? = some current := by
          rw [List.getElem?_append_left previous]
          rwa [List.getElem?_append_left previous] at member
        have takeSame : (init ++ [inc']).take (idx + 1) = (init ++ [inc]).take (idx + 1) := by
          rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog nm log) (init ++ [inc])
          idx current hfirst hlink hflat oldMember ended
        have blocked := blocked_old nm _ positive bounded
        have original := hto_listen nm hmem idx current (by rw [hcs_nm]; exact oldMember) ended next
        rw [hcs_nm] at original
        rw [takeSame]
        dsimp only at original ⊢
        by_cases successor : idx + 1 < init.length
        · rw [List.getElem?_append_left successor] at original ⊢
          cases following : init[idx + 1]? with
          | none => rw [following] at original; exact blocked.mpr original
          | some followingInc =>
            rw [following] at original
            exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
        · have boundary : idx + 1 = init.length := by omega
          have oldLast : (init ++ [inc])[idx + 1]? = some inc := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have newLast : (init ++ [inc'])[idx + 1]? = some inc' := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          rw [oldLast] at original
          rw [newLast]
          exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
      · have boundary : idx = init.length := by
          have shorter := (List.getElem?_eq_some_iff.mp member).1
          simp only [List.length_append, List.length_singleton] at shorter
          omega
        subst idx
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at member
        simp only [List.getElem?_cons_zero, Option.some.injEq] at member
        subst current
        cases (hend_ns ended).symm.trans next
    · have sameRows : cs' n = cs n := by simp [cs', same]
      rw [sameRows] at member ⊢
      obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog n log) (cs n) idx current
        oldReads.1 oldReads.2.1 oldReads.2.2.2.2.2.1 member ended
      have blocked := blocked_old n _ positive bounded
      have original := hto_listen n oldNamed idx current member ended next
      dsimp only at original ⊢
      cases following : (cs n)[idx + 1]? with
      | none => rw [following] at original; exact blocked.mpr original
      | some followingInc =>
        rw [following] at original
        exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
  -- 8. Pairwise times
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact htime1 a ha ta tb hta htb

/-! ## Selected PMTU no-reduction return (`ArriveOblRecords`, `ArriveObl`, `ArriveOblPlus`) -/

/-- Named-witness `ArriveOblRecords` for a matched in-flight ICMP `TooBig` arrival
on the PMTU no-reduction branch (`noCut`: explicit PMTU report at/above the current
path limit or below the 68/1280 floor, or legacy IPv4 zero-MTU quiet floor / non-reducing
plateau), carrying the selected row's `RowPathCong` and preserving `RecordsInv`. -/
theorem arrive_icmp_path_mtu_no_reduce_records
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row reduced : conn.Conn Bf Rn)
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (mtu : U32) (quoted_seq : U32) (pos : U64) (total ihl : U16)
    (hKept : Kept (tcpHostForm config.receive_bytes key) tcpReading l h)
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hQ : HostQueueInv mem laws s l)
    (hNWC : NoWireClose (toHostLog l))
    (hNWC_nrc : NoRttClearLog (toHostLog l))
    (hOF : OpenFirstLog (toHostLog l))
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hpath : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc → RowPathCong row inc)
    (heff : eff.val = max s.clock.val now.val)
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
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Error p e)) := by
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hClk.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hrep_owed_imp : s'.reports_owed = false → s.reports_owed = false := fun hf => by
    rcases hf_ro with ht | heq
    · rw [ht] at hf; cases hf
    · rwa [← heq]
  have hrep_owed_true : s.reports_owed = true → s'.reports_owed = true := fun ht => by
    rcases hf_ro with h | heq
    · exact h
    · rw [heq]; exact ht
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.connected hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ :=
    (hrows.connected hslot hft).matched
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  have huna_lt_max : row.send.una.val < row.send.max.val := by
    have h1 : row.send.una.val ≤ pos.val := huna_le
    have h2 : pos.val < row.send.max.val := hpos_lt
    omega
  have hlive_tw : row.state ≠ .TimeWait := fun htw => by
    have heq := congrArg UScalar.val (hrm.tw_una_max htw)
    omega
  have hpath_row : RowPathCong row inc := hpath inc hinc_last
  obtain ⟨hpath_next, hest_cmss, _, pmss, smss, cmss, ow, hsm, hcm, hsm_cm, hsm_eq, how, hcm_est,
    hwindow, hshape⟩ :=
    pmtu_no_reduce_row_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key hrm hpath_row hft hlive_tw mtu total ihl hpmtu_run noCut
  let row' : conn.Conn Bf Rn :=
    { row with
      owes := ow,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := reduced.congestion.cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }
  have hred_eq : reduced = row' := hshape
  have hcm_pos : cmss.val < row.congestion.mss.val → 0 < cmss.val := by
    have pos := pmtu_cmss_pos
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      hpath_row hft hlive_tw mtu total ihl hpmtu_run
    rw [hshape] at pos
    exact pos
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hgl : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last; exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hgl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let x1 : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let es : List (CallsEv Msg) := [ev1]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie)])) = _
    rw [← List.append_assoc, entries_snoc_icmp]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_snoc_icmp]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hClk.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by
    have := hf_i.iss_le_una; omega
  obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hiss_lt_max
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have hinf : ie.seqInFlight inc.agreed inc.proto = true :=
    seqInFlight_of_lift_seq (by rw [hiss_eq]; rfl) huna_eq hnxt_eq hqseq
      (by have := hf_i.iss_min; have := hf_i.iss_le_una; omega)
      (by have := hf_i.una_le_next; have := hf_i.next_le_max; have := hf_i.max_lt_limit; omega)
      (span_of_room hf_i.send_room) hlift huna_le hpos_lt
  have hsoft_false : ie.soft = false := by
    obtain ⟨checked, checkedRun, checkedTags⟩ := errored_message_spec e
    have checkedEq : checked = msg := ok_inj (checkedRun.symm.trans hmsg)
    subst checked
    obtain ⟨nativeType, nativeCode⟩ := checkedTags ⟨by have := hbounds.1; omega, hbounds.2⟩
    obtain ⟨said, native, _, _, isMtu⟩ := icmp_reading_spec msg v6
    have kind := isMtu mtu (ok_inj (native.symm.trans reading))
    unfold IcmpError.soft
    dsimp only [ie]
    rw [← hv6_eq, ← nativeType, ← nativeCode]
    rcases kind with ⟨rfl, hk⟩ | ⟨rfl, hk, hc⟩
    · simp [hk]
    · simp [hk, hc]
  have hquiet : ie.soft = true → ie.seqInFlight inc.agreed (proj (entries inc.log)) = true →
      reportsOn tcpEndpointConfig (entries inc.log) = false := by
    intro hs _; rw [hsoft_false] at hs; cases hs
  have oldPmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log) :=
    htrace.icmp_path_mtu
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie]) :=
    pmtu_no_reduce_pmtu_ok
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key hrm hpath_row hft hlive_tw oldPmtu t e msg v6 mtu total ihl
      hpmtu_run noCut hmsg hbounds reading hv6_eq hv6_net hproto6 hinf htotal_read hihl_read
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_icmp_quiet
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t ie htrace hrm.no_pending_obl hent_le hquiet pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun z hz => ?_, by rw [hinc'_ent]; exact htrace'⟩
    rw [List.mem_append, List.mem_singleton] at hz
    rcases hz with h0 | rfl
    · exact hev_ok z h0
    · trivial
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    exact incReopens_snoc_same_proto init inc x1.ev hinc'_proto h0
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hrec_tcb : recordAt cs (toHostLog l) nm = ⟨[inc.pair], []⟩ := by
    rw [← hpair_eq]; exact recordAt_tcb hreads hrows hslot hft
  have hev1 : EvOk cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rw [← hpair_eq]; exact hqpair, ?_, fun _ hq => Option.some.inj hq.symm⟩
    unfold Holds; rw [hrec_tcb]
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl; simpa [totalOwn] using hfl
  have hstate_same :
      stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1) (awaitsAt nm (toHostLog l)) =
        recordAt cs (toHostLog l) nm := by
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub_d : (subLog nm (toHostLog l)).length + 1 - totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub, hsub_d, inc', List.take_length]
    have htk : (inc.own ++ [x1.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
      rw [List.take_append]; simp
    rw [htk]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, proj, x1, Entry.event?]
    have hl1 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
      unfold HostForm.listens
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, x1, lastCall]
    have ha1 : HostForm.activeOpen (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.activeOpen (inc.carried ++ inc.own) := by
      unfold HostForm.activeOpen
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, x1, lastCall]
    simp [hp1, hl1, ha1]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [hthl]
    exact hostReads_snoc_existing_conn hreads nm x1 init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto, hrm.not_ended] at hend; cases hend)
      hreop'
      (by unfold TagOk Fits; refine ⟨fun _ hq => Option.some.inj hq.symm, fun _ => rfl,
            fun _ _ _ h => by simp [x1, Ev.ends] at h, by simp [x1, OpensOk, Ev.openCall]⟩)
      hinc'_ok hev1 rfl
      (fun a ha ta tb hta htb => by
        simp only [x1, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun nm' p' hne hp => by
        rw [hstate_same] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_singleton] at he0
    subst he0; rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_snoc_ev hClk.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ es) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  obtain ⟨prs, hprs_eq, hprs_nd, hprs_pend, hprs_mem⟩ := hQ.pending_reports_match
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hKept.allowed.2.1,
      by rw [hrep_eq]; exact hKept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hKept.allowed.2.2.2.2.1 (by simp [es, ev1]),
      hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hKept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, x1, xs, ie, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
    · rw [List.flatMap_append, hKept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, x1, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hKept.up (by
        simp [es, ev1, x1, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hKept.down (by
        simp [es, ev1, x1, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte, hred_eq] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, ha, _⟩ := hslot; exact ⟨n, hcnt_eq.trans hn, ha, by rw [hrow_eq at_]; simp [hred_eq]⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ es)) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hnames_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (· ▸ hrm.in_names), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    rw [hthl]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn)]
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' :=
    { hrm with
      crossing_offers := by rw [hinc'_proto]; exact hrm.crossing_offers
      syn_sent_edge := hrm.syn_sent_edge
      syn_ack_ts_stamps := by rw [hinc'_proto]; exact hrm.syn_ack_ts_stamps
      syn_ack_ts_offer := syn_ack_ts_offer_of_append hrm rfl rfl rfl rfl (by rw [hinc'_proto]) (by rw [hinc'_proto]) ⟨_, hinc'_ent⟩
      stream_closed := hrm.stream_closed.append_eq rfl hinc'_ent
        (by intro e he; rw [List.mem_singleton] at he; subst he; trivial)
      unacked_rx_le := unackedRxLe_congr hrm.unacked_rx_le rfl rfl rfl rfl hinc'_proto
      syn_recv_crossing_offer := by rw [hinc'_proto]; exact hrm.syn_recv_crossing_offer
      in_names := (hnames_iff nm).mpr hrm.in_names
      settings_reads := by
        rw [hinc'_ent]
        exact settingsReads_of_append (by simp [Entry.setting]) rfl hrm.settings_reads
      not_ended := by rw [hinc'_proto]; exact hrm.not_ended
      path_room := by rw [hinc'_proto]; exact hrm.path_room
      not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hinc'_proto]; exact hrm.not_pending_abort
      no_abort_call := by rw [hinc'_ent, any_abortCall_snoc_icmp]; exact hrm.no_abort_call
      no_owed_rst := by rw [hinc'_proto]; exact hrm.no_owed_rst
      no_pending_obl := by rw [hinc'_ent]; exact hno'
      sent_le_now := by rw [hinc'_proto]; exact hrm.sent_le_now
      phase_eq := by rw [hinc'_proto]; exact hrm.phase_eq
      listening_eq := by rw [hinc'_ent, listening_snoc_icmp]; exact hrm.listening_eq
      listen_sync := fun hlis => by rw [hlis] at hft; exact False.elim hft
      syn_sent_syns := fun hss => by rw [hinc'_proto]; exact hrm.syn_sent_syns hss
      syn_recv_passive := fun hsr => by rw [hinc'_proto]; exact hrm.syn_recv_passive hsr
      syn_recv_listen_carried := fun hsr hop hftw => by
        have hph_ne : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
          show phase inc.agreed inc.proto ≠ .start
          have hsr0 : row.state = .SynReceived := hsr
          rw [hrm.phase_eq, rowPhase, hsr0]; intro h; cases h
        have hlc_eq : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
          show listenCarried inc.agreed (inc.carried ++ (inc.own ++ [x1.ev])) = _
          rw [← List.append_assoc]
          exact listenCarried_snoc_icmp_of_ne_start inc.agreed inc.log t ie hph_ne
        dsimp only; rw [hlc_eq, haw_eq]
        exact hrm.syn_recv_listen_carried hsr hop hftw
      agreed_scaling_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_scaling_sync hft0 hns
      syn_unacked_syn_acks := fun hft0 hu0 hns0 => by rw [hinc'_proto]; exact hrm.syn_unacked_syn_acks hft0 hu0 hns0
      agreed_sack_sync := fun hft0 hns htw => by rw [hinc'_proto]; exact hrm.agreed_sack_sync hft0 hns htw
      repair_sack_sync := hrm.repair_sack_sync
      live_sync := fun hft0 => by
        obtain ⟨a1, a2⟩ := hrm.live_sync hft0
        exact ⟨by rw [hinc'_ent, connectionLive_snoc_icmp]; exact a1,
               fun hss => by
                 show HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = false
                 rw [← List.append_assoc]; exact (listens_snoc_icmp _ t ie).trans (a2 hss)⟩
      state_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.state_sync hft0
      fin_called_iff := fun hft0 => by rw [hinc'_ent, any_closeCall_snoc_icmp]; exact hrm.fin_called_iff hft0
      fin_sent_iff := fun hft0 => by rw [hinc'_proto]; exact hrm.fin_sent_iff hft0
      snd_sync := fun hft0 hlt => by rw [hinc'_proto]; exact hrm.snd_sync hft0 hlt
      unsent_syn_no_syns := fun hft0 heq => by rw [hinc'_proto]; exact hrm.unsent_syn_no_syns hft0 heq
      rcv_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.rcv_sync hft0 hns
      rx_ack_window_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.rx_ack_window_sync hft0
      early_above_next := fun hft0 => hrm.early_above_next hft0
      rx_urgent_sync := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_snoc_icmp]; exact hrm.rx_urgent_sync hft0 hns hnf
      rx_urgent_floor := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_snoc_icmp]; exact hrm.rx_urgent_floor hft0 hns hnf
      agreed_sync := fun hft0 hns => by
        rw [hinc'_proto]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm.agreed_sync hft0 hns
        exact ⟨Nat.le_trans hsm a1, a2, a3, a4, a5, a6⟩
      our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
      ts_sync := fun hft0 hon => by rw [hinc'_proto]; exact hrm.ts_sync hft0 hon
      settings_sync := by
        rw [hinc'_ent]
        have hlc : ∀ {α : Type} (p : UserCall → Option α),
            lastCall (entries inc.log ++ [.icmp t ie]) p = lastCall (entries inc.log) p :=
          fun p => lastCall_snoc_icmp (entries inc.log) t ie p
        simpa [row', nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
          ttlNow, openedPassively, hlc] using hrm.settings_sync
      cubic_sync := fun four notTimeWait active => by
        have prior := hrm.cubic_sync four notTimeWait active
        have cwnd : row'.congestion.cwnd = row.congestion.cwnd := (hcm_est prior.1).2
        rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_ent, cwnd, cubicCaBounds_snoc_quiet _ _ (.icmp t ie)
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
        exact prior
      cong_sync := fun hft0 hest => by
        rw [hinc'_proto] at hest
        obtain ⟨hcm_eq, hcwnd_eq⟩ := hcm_est hest
        have previous := hrm.cong_sync hft0 hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := previous
        have hrep := rowRepairHistory_append (c' := row') (inc' := inc') [.icmp t ie]
          c14 hinc'_ent rfl (Nat.le_refl _) (by rw [hcwnd_eq]) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
          (fun j x m hj => by
            match j with
            | 0 => simp at hj
            | _ + 1 => simp at hj)
          (fun j t' cv' pc' hj => by
            match j with
            | 0 => simp at hj
            | _ + 1 => simp at hj)
        refine ⟨by dsimp only [row']; rw [hcm_eq, hcwnd_eq, hinc'_ent, congestionNow_snoc_icmp]; exact c1,
          hsm_cm c2,
          Nat.le_trans hcm c3,
          by rw [hinc'_ent, dupAcks_snoc_icmp]; exact c4,
          by rw [hinc'_ent, dupAcks_snoc_icmp]; exact c5,
          by rw [hinc'_ent, inRecovery_snoc_icmp, lossEpisode_snoc_icmp]; exact c6,
          by rw [hinc'_ent, inRecovery_snoc_icmp, lossEpisode_snoc_icmp]; exact c7,
          fun ep hep => by
            rw [hinc'_ent, lossEpisode_snoc_icmp] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hinc'_ent]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.icmp t ie])
              (fun e he s n h => by subst h; simp at he)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩,
          by rw [hinc'_ent, rtoRecoveryPoint_snoc_icmp]; exact c9,
          by rw [hinc'_proto]; exact c10,
          by rw [hinc'_proto]; exact c11,
          by rw [hinc'_ent, lossEpisode_snoc_icmp]; exact c12,
          fun i0 s0 n0 hi0 hget hss y hy1 hy2 hocc hstay => ?_, hrep⟩
        rw [hinc'_ent] at hi0 hget hss hstay ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_snoc_ne hget (by intro h0; cases h0)
        rw [getElem?_snoc_lt hi0_lt] at hget
        rw [take_snoc_le _ _ (by omega)] at hss
        have hres := c13 i0 s0 n0 hi0_lt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
        dsimp only [inc', row'] at hres ⊢
        refine ⟨fun h => Eq.trans ?_ (hres.1 h), fun h => ?_⟩
        · apply sum_range_snoc (entries inc.log) (.icmp t ie) i0 hi0_lt
          · simp [List.getElem?_append_right (Nat.le_refl _)]
          · intro k hk; rw [getElem?_snoc_lt hk, take_snoc_le _ _ (by omega)]
        · rw [maxSmss_snoc_icmp (entries inc.log) t ie i0 hi0_lt]
          refine Nat.le_trans (Nat.le_of_eq ?_) (hres.2 h)
          apply sum_range_snoc (entries inc.log) (.icmp t ie) i0 hi0_lt
          · simp [List.getElem?_append_right (Nat.le_refl _)]
          · intro k hk; rw [getElem?_snoc_lt hk, take_snoc_le _ _ (by omega)]
      ecn_sync := fun hft0 => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, window, bound⟩ := hrm.ecn_sync hft0
        refine ⟨by rw [hinc'_proto]; exact e1, by rw [hinc'_proto]; exact e2,
          by rw [hinc'_proto]; exact e3, by rw [hinc'_proto]; exact e4,
          by rw [hinc'_proto]; exact e5, by rw [hinc'_proto]; exact e6,
          by rw [hinc'_ent, reducedThisWindow_snoc_icmp]; exact e7,
          ?_, reductionWindow_keep ⟨window, bound⟩ ?_ ?_ ?_ rfl rfl rfl rfl id rfl⟩
        · intro hntw
          dsimp only
          intro i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle hnt
          rw [hinc'_ent] at hi0 hmay hnr hc0 hnt ⊢
          have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_snoc_ne hi0 (by intro h0; cases h0)
          rw [getElem?_snoc_lt hi0_lt] at hi0
          rw [take_snoc_le _ _ (by omega)] at hmay hnr hc0
          rw [rtoAtReaction_snoc_icmp _ _ _ _ _ hi0_lt]
          exact e9 hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle
            (fun j hij hj e' he' => hnt j hij (by simp; omega) e' (by rwa [getElem?_snoc_lt hj]))
        · rw [hinc'_ent]; exact lastReductionOffset_snoc_icmp _ _ _ _
        · rw [hinc'_ent]; exact sentNew_snoc_icmp _ _ _ _
        · rw [hinc'_proto]
      owed_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.owed_sync hft0
      syn_ack_peer_sync := fun hft0 hsr huna => by rw [hinc'_proto]; exact hrm.syn_ack_peer_sync hft0 hsr huna
      ecn_setup_syn_ack := fun hft0 hecn huna => by rw [hinc'_proto]; exact hrm.ecn_setup_syn_ack hft0 hecn huna
      urgent_sync := fun hft0 => by
        rw [hinc'_proto, hinc'_ent, urgentEndOffset_snoc_icmp]; exact hrm.urgent_sync hft0
      alive_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.alive_sync hft0
      ack_owed_read := fun hft0 hns hao h0 hno => by
        rw [hinc'_proto] at h0 hno
        rw [hinc'_ent]
        exact readSinceAck_append (by simp [AckSend]) (hrm.ack_owed_read hft0 hns hao h0 hno)
      ack_allowance_sync := fun hft0 hns => by
        rw [hinc'_proto]
        obtain ⟨h1, h2, h3⟩ := hrm.ack_allowance_sync hft0 hns
        refine ⟨h1, h2, fun ho => ?_⟩
        rcases h3 ho with h | h | hopen
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ?_)
          unfold OfferOpens at hopen ⊢
          exact wndOf_scaled_step_mono (min_le_min (le_refl _) hsm) hopen
      probe_at_sync := by rw [hinc'_proto]; exact hrm.probe_at_sync
      retrans_sync := fun hft0 hlt => by
        obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft (by have := hf_i.iss_le_una; have h0 : row.send.una.val < row.send.max.val := hlt; omega)
        have hout := outstanding_una_of_snd_sync hiss_eq huna_eq hnxt_eq hlt (span_of_room hf_i.send_room)
        obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync hft0 hlt
        refine ⟨by rw [hinc'_ent, stalledSince_snoc_icmp _ _ _ _ _ hout]; exact r1,
          r2,
          fun hw0 => by
            rw [hinc'_ent, TcpLayerTopInv.rtoProbeSince_snoc_keep _ _ _ _ (by intro _ _ h; cases h) (by intro _ _ _ h; cases h) (by intro _ _ h; cases h)
              (probeTransmissions_snoc_icmp _ _ _ _ _ hout)]
            exact r3 hw0,
          fun hr1 hron => by
            rw [hinc'_ent] at hron ⊢
            have hron0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
              unfold reportsOn settingsNow at hron ⊢
              rwa [Settings.read_append] at hron
            obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hr1 hron0
            have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
            exact ⟨k, tk, TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_] _ _
                (fun _ he => by rw [List.mem_singleton] at he; subst he; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩) hss,
              by rw [take_snoc_le _ _ (by omega)]; exact hreach,
              by rwa [getElem?_snoc_lt hklt]⟩⟩
      rto_sync := fun hft0 => by
        rw [hinc'_ent, rtoAfter_snoc_icmp]; exact hrm.rto_sync hft0
      retrans_timer_ge_lastSend := fun hft0 hne hlt => by
        rw [hinc'_ent, lastSend_snoc_icmp]; exact hrm.retrans_timer_ge_lastSend hft0 hne hlt
      last_send_rto := fun hft0 he y t0 r0 hout hls => by
        rw [hinc'_ent, lastSend_snoc_icmp] at hls
        rw [hinc'_ent, rtoAfter_snoc_icmp]
        rw [hinc'_proto] at he hout
        exact hrm.last_send_rto hft0 he y t0 r0 hout hls
      karn_sync := fun hft0 => by
        obtain ⟨k1, k2, k3⟩ := hrm.karn_sync hft0
        rw [hinc'_ent]
        refine ⟨fun ha => ?_, fun hoff hnf i0 s0 n0 hi0 hget hss honce y hy1 hy2 hocc => ?_,
          fun hk3a => k3 hk3a⟩
        · obtain ⟨h1, h2, i0, s0, n0, hi0, hget, hs_at, hss, honce, hocc⟩ := k1 ha
          exact ⟨h1, h2, i0, s0, n0, by simp; omega, by rwa [getElem?_snoc_lt hi0], hs_at,
            by rwa [take_snoc_le _ _ (by omega)],
            (sentOnce_snoc_icmp inc.agreed (entries inc.log) t ie hi0 s0).mpr honce, hocc⟩
        · have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_snoc_ne hget (by intro h0; cases h0)
          rw [getElem?_snoc_lt hi0_lt] at hget
          rw [take_snoc_le _ _ (by omega)] at hss
          have honce' := (sentOnce_snoc_icmp inc.agreed (entries inc.log) t ie hi0_lt s0).mp honce
          rcases k2 hoff hnf i0 s0 n0 hi0_lt hget hss honce' y hy1 hy2 hocc with
            ⟨k0, tk, rk, hik, hklt, hgetk⟩ | ⟨k0, ek, hik, hklt, hgetk, hm⟩
          · exact Or.inl ⟨k0, tk, rk, hik, by simp; omega, by rwa [getElem?_snoc_lt hklt]⟩
          · refine Or.inr ⟨k0, ek, hik, by simp; omega, by rwa [getElem?_snoc_lt hklt], ?_⟩
            cases ek with
            | lossDetected _ _ | timerExpired _ => exact hm
            | sent z m =>
              rw [take_snoc_le _ _ (by omega)]; exact hm
            | _ => exact hm
      sent_before := fun hft0 => by rw [hinc'_proto]; exact hrm.sent_before hft0
      written_eq := fun hft0 => by rw [hinc'_ent, written_snoc_icmp, sentNew_snoc_icmp]; exact hrm.written_eq hft0
      send_buf_bytes := fun hft0 => by rw [hinc'_ent, sendStream_snoc_icmp]; exact hrm.send_buf_bytes hft0
      recv_buf_bytes := fun hft0 hns => by rw [hinc'_ent, hinc'_proto, receivedStream_snoc_icmp]; exact hrm.recv_buf_bytes hft0 hns
      recv_early_bytes := fun hft0 hns => by rw [hinc'_proto]; exact hrm.recv_early_bytes hft0 hns }
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩
      syn_recv_listen_carried := fun received passive restored => by
        rw [haw_eq]
        exact hm.syn_recv_listen_carried received passive restored }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩
      syn_recv_listen_carried := fun received passive restored => by
        have carried := hm.syn_recv_listen_carried received passive restored
        rw [haw_eq] at carried
        exact carried }
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) :=
    { key_eq := hf_k.trans hClk.key_eq, non_decreasing := hnd',
      clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff],
      host_time_le := fun e0 he0 ta hta => by
        rw [hf_clk]
        rw [hthl, List.mem_append, List.mem_singleton] at he0
        rcases he0 with hm | rfl
        · exact Nat.le_trans (hClk.host_time_le e0 hm ta hta) hclk_le
        · simp only [x1, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
      owed_cap_pos := by rw [hf_o]; exact hClk.owed_cap_pos
      owed_cap_ok := by rw [hf_o]; exact hClk.owed_cap_ok
      owed_len_le := by rw [hf_o, hf_ol]; exact hClk.owed_len_le
      owed_start_lt := by rw [hf_o, hf_os]; exact hClk.owed_start_lt
      turn_bound := fun n hn hp => by rw [hf_t]; exact hClk.turn_bound n (hcnt_eq.symm.trans hn) hp
      deferred_clock := fun hne => by
        rw [hf_da, hf_clk]; exact Nat.le_trans (hClk.deferred_clock (by rwa [← hf_dm])) hclk_le
      row_now_le := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact Nat.le_trans (hClk.row_now_le at_ row hslot) hclk_le
        · exact Nat.le_trans (hClk.row_now_le j rj hsj) hclk_le
      row_ecn_hold_clock := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨hindex, hrow⟩ | ⟨_, previous⟩
        · subst j; subst rj
          exact (hClk.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl hclk_le
        · exact (hClk.row_ecn_hold_clock j rj previous).clock_mono hclk_le
      row_fresh_isn := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨hindex, hrow⟩ | ⟨_, previous⟩
        · subst j; subst rj
          exact (hClk.row_fresh_isn at_ row hslot).of_frame id rfl rfl rfl rfl rfl hclk_le
        · exact (hClk.row_fresh_isn j rj previous).clock_mono hclk_le }
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        rw [howed_eq]
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hQ.owed_match
        refine ⟨ost, h1, by rw [hf_ol]; exact h2,
          fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            exact ⟨at_, row', ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrst, hm⟩
          · exact ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst, hm⟩
        · intro j rj ends0 sq tos hop tsp tsv tse hsj hrst
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact h6 at_ row ends0 sq tos hop tsp tsv tse hslot hrst
          · exact h6 j rj ends0 sq tos hop tsp tsv tse hsj hrst
      deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hQ.deferred_rows_sync ⟨at_, row, hslot, hst, hcd⟩
        · exact hQ.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact List.mem_append_left _ (hQ.deferred_row_logged at_ row hslot hne hcd)
        · exact List.mem_append_left _ (hQ.deferred_row_logged j rj hsj hne hcd)
      deferred_tw_live := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · deferred_tw (hQ.deferred_tw_live at_ row hslot hne hcd)
        · deferred_tw (hQ.deferred_tw_live j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol]; exact hQ.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hQ.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hQ.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf j rj hsj => by
        have hf0 := hrep_owed_imp hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hQ.reports_owed_sound hf0 at_ row hslot
        · exact hQ.reports_owed_sound hf0 j rj hsj
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hQ.advice_owed_sound hf at_ row hslot
        · exact hQ.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        rw [hrep_eq]
        refine ⟨prs, hprs_eq, hprs_nd, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hprs_pend at_ row hslot
          · exact hprs_pend j rj hsj
        · intro n r0; rw [hprs_mem n r0]; constructor
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            by_cases hja : j = at_
            · subst j
              obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrp⟩
            · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨at_, row, hslot, hid, hrp⟩
            · exact ⟨j, rj, hsj, hid, hrp⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hlistenClean : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c0 ∈ cs' n,
      nextStart c0.toConn = .listen → proj (entries (startPrefix c0.agreed c0.log)) = [] := by
    intro n named c0 member next
    have oldNamed := (hnames_iff n).mp named
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hrows.listen_start_clean nm oldNamed c0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) next
      · have nextSame : nextStart inc'.toConn = nextStart inc.toConn := by
          unfold nextStart
          rw [show inc'.toConn.proto = inc.toConn.proto from hinc'_proto]
        rw [Uniq.startPrefix_proj_protoRel (a₁ := inc'.agreed) (a₂ := inc.agreed)
          (l₁ := inc'.log) (l₂ := inc.log) (Or.inl hinc'_proto)]
        exact hrows.listen_start_clean nm oldNamed inc hinc_mem (nextSame ▸ next)
    · simp only [cs', same, ↓reduceIte] at member
      exact hrows.listen_start_clean n oldNamed c0 member next
  have hRows' : RowsInv mem laws config key s' cs' (l ++ es) :=
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
      listen_start_clean := hlistenClean
      gen_mono := fun j rj g hsj hmem => by
        rw [hnames_iff] at hmem
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.gen_mono at_ row g hslot hmem
        · exact hrows.gen_mono j rj g hsj hmem
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.cold_mask_sound at_ row hslot
        · exact hrows.cold_mask_sound j rj hsj
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_reset at_ row hslot hne
        · exact hrows.live_no_reset j rj hsj hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_close_report at_ row hslot hne
        · exact hrows.live_no_close_report j rj hsj hne
      est_fin_none := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_fin_none at_ row hslot
        · exact hrows.est_fin_none j rj hsj
      est_recv_fin := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_recv_fin at_ row hslot
        · exact hrows.est_recv_fin j rj hsj
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq j rj hsj
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.retrans_limits_wf at_ row hslot
        · exact hrows.retrans_limits_wf j rj hsj
      syn_una_iss_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.syn_una_iss_sync at_ row hslot hft0
        · exact hrows.syn_una_iss_sync j rj hsj hft0
      ts_offset_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.ts_offset_sync at_ row hslot hft0
        · exact hrows.ts_offset_sync j rj hsj hft0
      receive_shift_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.receive_shift_sync at_ row hslot hft0
        · exact hrows.receive_shift_sync j rj hsj hft0
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.pre_sync_clean at_ row hslot
        · exact hrows.pre_sync_clean j rj hsj
      send_max_le_buf := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.send_max_le_buf at_ row hslot hft0
        · exact hrows.send_max_le_buf j rj hsj hft0
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
          · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
          · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n hn c0 hc0 hnc
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · refine { hwf_i with
            closed := fun hcl => absurd hcl hne_cl
            listener := fun hl => by rw [hl] at hft; exact False.elim hft
            connected := fun _ => by
                have f1 := hf_i.iss_min
                have f2 := hf_i.iss_le_una
                have f3 := hf_i.una_le_next
                have f4 := hf_i.next_le_max
                have f5 := hf_i.max_lt_limit
                have f6 := hf_i.send_room
                have f7 := hf_i.send_window_limit
                have f8 := hf_i.max_window_limit
                have f9 := hf_i.send_shift_le
                have f10 := hf_i.receive_shift_le
                have f11 := hf_i.irs_min
                have f12 := hf_i.irs_le_next
                have f13 := hf_i.next_le_edge
                have f14 := hf_i.window_limit
                have f15 := hf_i.window_fits_shift
                have f16 := hf_i.edge_lt_limit
                have f17 := hf_i.config_valid
                have f18 := hf_i.estimate_bounded
                have f19 := hf_i.rto_min
                have f20 := hf_i.rto_max
                have f21 := hf_i.keep_alive_from
                have f22 := hf_i.una_since
                have f23 := hf_i.outstanding_since
                have f24 := hf_i.last_heard
                have f25 := hf_i.tx_checksum_mtu
                have f26 := hf_i.congestion_wf
                have f27 := hf_i.fin_sent
                have f28 := hf_i.window_storage
                have f29 := hf_i.probe_since
                exact { hf_i with
                    congestion_wf := ⟨Nat.le_trans hcm f26.1, f26.2.1, f26.2.2⟩
                    matched := ⟨inc', by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm', hgen_pos⟩ } }
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine { hwf with
              listener := ?_
              connected := ?_ }
          · intro hl; obtain ⟨hw, c0, hgl, hm, hgp⟩ := hwf.listener hl
            exact ⟨hw, c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft0
            obtain ⟨c0, hgl, hm, hgp⟩ := (hwf.connected hft0).matched
            exact { hwf.connected hft0 with
                matched := ⟨c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩ }
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        rw [hnames_iff] at hn
        have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hi
            · exact False.elim (hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩)
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            subst hid
            simp only [cs', show slotRecordId at_ row = nm from rfl, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · have hlink := hrec_nm.2.1; rw [hcs_nm, List.map_append, List.map_singleton] at hlink
              have hend_init : ∀ (bef : Option (Conn Msg)) (xs0 : List (Conn Msg)) (z : Conn Msg),
                  Linked bef (xs0 ++ [z]) → ∀ a ∈ xs0, ended a.proto = true := by
                intro bef xs0 z hl
                induction xs0 generalizing bef with
                | nil => intro _ ha; cases ha
                | cons u us ih =>
                  cases us with
                  | nil => simp only [List.cons_append, List.nil_append, Linked] at hl; intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                  | cons v vs => simp only [List.cons_append, Linked] at hl; intro a ha; rcases List.mem_cons.mp ha with rfl | hr; exact hl.1.1; exact ih (some u) hl.2 a hr
              have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn (List.mem_map.mpr ⟨c0, hi, rfl⟩)
              exact absurd he (by simp [Inc.toConn, hm_j.not_ended])
            · exact hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩
          · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
              hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hja hsj) hm_j⟩
        obtain ⟨hend, hrest, _⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
        refine ⟨hend, hrest, fun hrec' => ?_⟩
        rw [hlat_eq] at hrec'
        have hht' : ∀ e0 ∈ toHostLog (l ++ es), ∀ ta, e0.time = some ta → ta ≤ t := fun e0 he0 ta hta => by
          have := hClk'.host_time_le e0 he0 ta hta; rwa [hf_clk, ← ht_eq_eff] at this
        have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff n).mpr hn)
          (fun c1 hc1 y m hcar => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc1
              rcases hc1 with hi | rfl
              · exact hrows.reopen_no_syn_data nm hn c1 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
              · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
            · simp only [cs', hnn, ↓reduceIte] at hc1; exact hrows.reopen_no_syn_data n hn c1 hc1 y m hcar)
          (hlistenClean n ((hnames_iff n).mpr hn)) hc0
          (fun hnc => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
              · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hrows.all_syns_ws n hn c0 hc0 hnc)
        obtain ⟨net0, _, htr0, _⟩ := hrest
        exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact absurd rfl hne
          · exact hrows.unique_tcb at_ i2 row r2 hne hslot hs2 hft1 hft2
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact hrows.unique_tcb i1 at_ r1 row hne hs1 hslot hft1 hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rw [hl1] at hft; exact False.elim hft
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · rw [hl2] at hft; exact False.elim hft
          · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hftw
          have hinit_eq : init = pre ++ [prev] := by
            have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
              rw [← hcs_nm, hcs_eq]; simp [List.append_assoc]
            exact List.append_cancel_right h1
          refine ⟨state, reopened, sv, pre, prev, saved, ?_, ?_, by reopen_seat bodySeat⟩
          · simp [cs', show slotRecordId at_ row' = nm from rfl, hinit_eq, List.append_assoc]
          · change TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev sv row.settings
              row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length
              row.now.val
            unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
            rw [show inc'.pair = inc.pair from rfl, hinc'_ent]
            have foldSame : ∀ initial : Settings,
                Settings.read initial (entries inc.log ++ [.icmp t ie]) =
                  Settings.read initial (entries inc.log) := by
              intro initial
              rw [Settings.read_append]
              rfl
            have observers :
                nagleOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    nagleOn tcpEndpointConfig (entries inc.log) ∧
                cubicOn (entries inc.log ++ [.icmp t ie]) =
                    cubicOn (entries inc.log) ∧
                r2Now tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    r2Now tcpEndpointConfig (entries inc.log) ∧
                userTimeoutNow (entries inc.log ++ [.icmp t ie]) =
                    userTimeoutNow (entries inc.log) ∧
                keepAliveNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    keepAliveNow tcpEndpointConfig (entries inc.log) ∧
                reportsOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    reportsOn tcpEndpointConfig (entries inc.log) ∧
                diffservNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    diffservNow tcpEndpointConfig (entries inc.log) ∧
                ttlNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    ttlNow tcpEndpointConfig (entries inc.log) := by
              simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
                diffservNow, ttlNow, settingsNow, foldSame, lastCall_snoc_icmp, and_self]
            obtain ⟨nagle, cubic, r2, ut, ka, reports, diffserv, ttl⟩ := observers
            rw [nagle, cubic, r2, ut, ka, reports, diffserv, ttl]
            exact body
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync j rj c0 ha0 hftw
          exact ⟨state, reopened, sv, pre, prev, saved,
            by simp [cs', hslot_ne_nm j rj hja ha0.1, hcs_eq], body, bodySeat⟩ }
  have hNb' : NotBeforeInv mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.rto_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.rto_floor j rj c0 ha0 hne
      persist_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.persist_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.persist_floor j rj c0 ha0 hne
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hnb.persist_at_una at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono
            (by rw [hf_clk]; exact hclk_le)
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono (by rw [hf_clk]; exact hclk_le)
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto]; exact hnb.time_wait_exact at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hntw => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.time_wait_only at_ row hslot hntw
        · exact hnb.time_wait_only j rj hsj hntw
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.user_timeout_valid at_ row hslot hne
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_positive_and_eligible at_ row hslot hne
        · exact hnb.idle_positive_and_eligible j rj hsj hne
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_deadlines_exact at_ row hslot
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.timers_wake_eq at_ row hslot
        · exact hnb.timers_wake_eq j rj hsj }
  have hDue' : DueInv mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hne
          rcases hdue.owed_conn_replies at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with h1 | h2
          · exact Or.inl (how h1)
          · exact Or.inr h2
        · exact hdue.owed_conn_replies j rj c0 ha0 hne
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · dsimp only [row']
          exact (hdue.active_open_syn_due at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hss hnx).imp
            (fun ready => ready.imp how id)
            (fun arm => ⟨arm.1, arm.2.imp id (fun far => far.trans (Nat.add_le_add_right hclk_le _))⟩)
        · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun arm => ⟨arm.1, arm.2.imp id (fun far => far.trans (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hidx hna hno
          obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed at_ row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with ⟨ha1, ho1⟩ | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl ⟨ha1, how ho1⟩
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at heo
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed at_ row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
          dsimp only [row']
          exact ⟨hlt, hdisj.imp (fun h1 => h1.imp how id) (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · have h0 := hdue.unacked_retransmit_armed at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hlt
          dsimp only [row']
          exact h0.imp id (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hdue.zwp_armed at_ row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw hlen
          dsimp only [row']
          exact ⟨fun heq => (h1 heq).imp (fun h => h.imp how id) (fun h => h.imp id (fun arm =>
                    arm.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp (fun h => h.imp how id) (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun arm =>
                    arm.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq with (ho | hcd) | d2 | d3 | d4
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (d4.trans (Nat.add_le_add_right hclk_le _))))
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      fin_queued_ready := fun j rj c0 ha hq huna hbuf hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_ready at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq huna hbuf hfree with ho | hc
          · exact Or.inl (how ho)
          · exact Or.inr hc
        · exact hdue.fin_queued_ready j rj c0 ha0 hq huna hbuf hfree
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.unsent_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hft0 hns hlen huna with (ho | hcd) | d2 | d3
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.trans (Nat.add_le_add_right hclk_le _)))
        · rcases hdue.unsent_progress j rj c0 ha0 hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact how (hdue.pending_reset_tracked at_ row hslot hnr)
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd (show NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
              inc'.start.isReopened by rw [hinc'_ent]; exact hno') hnp
        · obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 ha0 hnp
          exact ⟨hp1, hrep_owed_true hp2⟩ }
  have hRel' : TcpTopRel mem laws config key s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hthl]
        exact hNWC.append (NoWireClose.conn (by intro _ equal; cases equal))
      no_rtt_cleared := by
        rw [hthl]
        exact hNWC_nrc.append (NoRttClearLog.conn (by intro _ equal; cases equal))
      open_first := by
        rw [hthl]
        exact hOF.append (NoActiveOpen.conn (by intro _ _ _ _ impossible; cases impossible)) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_singleton] at he0
    subst he0
    (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, x1,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hClk hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (by rw [hf_clk, ht_eq_eff])
      ?_ ?_ ?_ hKept'.allowed.2.2.2.2.1
    · intro n hn c0 hc0
      rw [hnames_iff] at hn
      by_cases hnn : n = nm
      · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hi | rfl
        · exact ackDeadlinesOkCalls_append_right (hack_l nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi))
        · rw [hinc'_proto]; exact ackDeadlinesOkCalls_append_right (hack_l nm hn inc hinc_mem)
      · simp only [cs', hnn, ↓reduceIte] at hc0
        exact ackDeadlinesOkCalls_append_right (hack_l n hn c0 hc0)
    · intro n hn c0 hc0 hna'
      have hend := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
      rw [hnames_iff] at hn
      have hc0_old : c0 ∈ cs n := by
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hi
          · rw [hinc'_proto, hrm.not_ended] at hend; cases hend
        · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
      have hna_old : ¬ ActiveRowOwns mem laws s l n c0 := by
        rintro ⟨_, _, _, _, _, hm⟩; rw [hm.not_ended] at hend; cases hend
      exact finishedAckOkCalls_append_right (hfin_l n hn c0 hc0_old hna_old)
    · intro j rj c0 ha idx rx hidx hna
      rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
      · rw [hinc'_proto] at hidx hna
        rcases hlive_l at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ idx rx hidx hna with
          ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, by rwa [hinc'_proto], htm.imp id ackDeferredBelow_append_right, by rwa [hinc'_proto]⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
      · rcases hlive_l j rj c0 ha0 idx rx hidx hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, hk, htm.imp id ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  have hStep : RecordsStep mem laws config key s cs s' (l ++ es) := by
    refine ⟨cs', hreads', hRows', hNb', hDue', fun hrec => ?_⟩
    intro j rj hsj
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · have old := hrec at_ row hslot
      rw [hcs_nm] at old
      simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte]
      have hpath'_inc' : RowPathCong row' inc' := by
        rw [← hred_eq]
        exact hpath_next inc' hinc'_proto
      have hrec_new : RowRecords (runsLaw laws) row' inc' :=
        rowRecords_of_pmtu_no_reduce t ie old.snoc_last hpath'_inc' rfl rfl hinc'_ent hsm_eq
          hwindow hcm hcm_pos hcm_est
      exact LastRecords.snoc hrec_new (old.saved.of_snoc (ReopenKept.of_same rfl rfl))
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte]
      exact hrec j rj hsj
  exact arriveOblRecords_of_done harr hRel' hStep hAt hOT

/-- Plain `ArriveObl` for a matched in-flight ICMP `TooBig` arrival on the PMTU
no-reduction branch (`noCut`), given `TcpTopRel` and the selected row's `RowPathCong`. -/
theorem arrive_icmp_path_mtu_no_reduce
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row reduced : conn.Conn Bf Rn)
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (mtu : U32) (quoted_seq : U32) (pos : U64) (total ihl : U16)
    (hRel : TcpTopRel mem laws config key s l h)
    (hpath : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowPathCong row inc)
    (heff : eff.val = max s.clock.val now.val)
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
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    ArriveObl mem laws config key s l h now (.Upward (.Error p e)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  exact (arrive_icmp_path_mtu_no_reduce_records now eff p e at_ row reduced msg v6 mtu
    quoted_seq pos total ihl hRel.kept hRel.clock_inv hRel.host_queue hRel.no_wire_close hRel.no_rtt_cleared hRel.open_first
    hreads hrows hnb hdue
    (fun inc hlast => hpath inc (match_of_last hrows hslot hne_cl hlast))
    heff harr hslot hft hproto6 hqpair hqseq hv6_eq hv6_net hmsg hbounds reading
    hlift huna_le hpos_lt htotal_read hihl_read hpmtu_run noCut hrow').toArriveObl

/-- Carried `ArriveOblPlus` over `TcpTopInvPlus` for a matched in-flight ICMP `TooBig`
arrival on the PMTU no-reduction branch (`noCut`). -/
theorem arrive_icmp_path_mtu_no_reduce_plus
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row reduced : conn.Conn Bf Rn)
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (mtu : U32) (quoted_seq : U32) (pos : U64) (total ihl : U16)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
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
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Error p e)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue, hrec⟩ := H.witness_records
  exact ArriveOblOver.mono (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 hrec)
    (arrive_icmp_path_mtu_no_reduce_records now eff p e at_ row reduced msg v6 mtu
      quoted_seq pos total ihl H.kept H.clock_inv H.host_queue H.no_wire_close H.no_rtt_cleared H.open_first
      hreads hrows hnb hdue
      (fun inc hlast => ((hrec at_ row hslot).last inc hlast).2.2.1)
      heff harr hslot hft hproto6 hqpair hqseq hv6_eq hv6_net hmsg hbounds reading
      hlift huna_le hpos_lt htotal_read hihl_read hpmtu_run noCut hrow')

#print axioms plateau_below_facts
#print axioms path_mtu_legacy_write_of_nonzero
#print axioms path_mtu_explicit_write_of_ge_floor
#print axioms pmtu_no_reduce_row_facts
#print axioms explicit_no_reduce_pmtu_ok
#print axioms legacy_no_reduce_pmtu_ok
#print axioms pmtu_no_reduce_pmtu_ok
#print axioms rowRecords_of_pmtu_no_reduce
#print axioms arrive_icmp_path_mtu_no_reduce_records
#print axioms arrive_icmp_path_mtu_no_reduce
#print axioms arrive_icmp_path_mtu_no_reduce_plus

end TcpLayerTopHandshakeArriveIcmpNoReduce
