import TcpLayerTopRowPath
import TcpLayerTopHandshakeIcmpSpecsReading
import TcpLayerTopHandshakeConnOps

/-! # The path facts across the native writes of the learned path and SMSS (`TcpLayerTopRowPathNative`)

`icmp.Conn.path_mtu` either leaves the row as it is or makes the write
`PathMtuWrite row row' reported ip options` (`path_mtu_exact_spec`): the
learned path MSS becomes `min path_mss (reported - ip - 20)`, the agreed send
MSS and SMSS become their minimum with `reported - ip - 20 - options`, for the
family's IP header (`ip`, 20 or 40) and the row's option octets; an explicit
report is the reported MTU itself, a zero IPv4 report the plateau below the
quoted length. Native keeps `cwnd`, `ssthresh` and the recovery state.

`RowPathCong.of_write` carries the path facts across that write when the log's
path limit for the row's family becomes `min limit (reported - ip)`: a
validated reduction to `reported - ip` (RFC 1191, RFC 8201), or no path event
when `reported - ip` is at or above the limit. `path_mtu_row_path` reads the
whole native run for the ICMP dispatcher.

The agreement (`arrive.Conn.agree`, on the SYN or SYN,ACK that synchronizes)
sets SMSS to `send_mss_for`: `min (min peer own) path_mss` less the
Timestamps option when both sides use it, which is the row's option use
after the agreement (`agree_cmss`); with the floor, SMSS plus options fits the
learned path (`RowPathCong.of_agreed`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowPath TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerTopRowPathNative

/-- The family's IP header length the native writer uses. -/
def rowIpHeader {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.ends.network with
  | .V4 _ _ => 20
  | .V6 _ _ => 40

/-- The path facts across a native path MTU write whose reduction the log
records for the row's family (or leaves unrecorded because it does not lower
the log's limit), given the learned path stays above the option floor
(`path_mtu_preserves_floor`). -/
theorem RowPathCong.of_write {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {room : Nat} (h : RowPathCong row inc)
    (w : PathMtuWrite row row' room (rowIpHeader row) (rowOptions row)) (hroom : room < 2 ^ 32)
    (floor : HasFourTuple row'.state → row'.state ≠ .TimeWait → 12 < row'.send_cold.path_mss.val)
    (pl : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      cfgPath rb key (rowIpVersion row) inc'.proto =
        min (cfgPath rb key (rowIpVersion row) inc.proto) (room - rowIpHeader row)) :
    RowPathCong row' inc' := by
  obtain ⟨pmss, smss, cmss, owes, hp, -, hc, -, -, -, -, -, _, shape⟩ := w
  have hst : row'.state = row.state := by rw [shape]
  have hen : row'.ends.network = row.ends.network := by rw [shape]
  have hag : row'.agreed.stamps = row.agreed.stamps := by rw [shape]
  have hpm : row'.send_cold.path_mss = pmss := by rw [shape]
  have hcm : row'.congestion.mss = cmss := by rw [shape]
  have hip : rowIpHeader row ≤ 40 := by unfold rowIpHeader; split <;> decide
  have core : HasFourTuple row'.state → row'.state ≠ .TimeWait → RowPathCong row' inc' := by
    intro four live
    have fl := floor four live
    rw [hpm, hp] at fl
    have hbig : rowIpHeader row + 20 ≤ room := by omega
    exact h.of_cut (room - rowIpHeader row - 20) (by omega) (RowPathCong.same_state hst) hen hag
      (by rw [hpm, hp]) (by rw [hcm, hc]) floor (fun rb key => by
        rw [pl rb key]; unfold fixedHeaderLen; congr 1; omega)
  exact {
    path_sync := fun four live => (core four live).path_sync four live
    mss_path := fun four live => (core four live).mss_path four live
    path_floor := floor }

/-- The native path MTU run on a live row, for the ICMP dispatcher: either
the row is unchanged, or it is the write for a report `reported` (the MTU
itself when it is not zero) above the family's IP and TCP headers plus the
row's options, and the path facts carry over to any log
whose path limit for the row's family becomes `min limit (reported - ip)`. -/
theorem path_mtu_row_path {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row')
    (h : RowPathCong row inc) (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait) :
    row' = row ∨ ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
      rowIpHeader row + 20 + rowOptions row < reported.val ∧
      PathMtuWrite row row' reported.val (rowIpHeader row) (rowOptions row) ∧
      ∀ inc' : Inc Msg, (∀ (rb : Usize) (key : Std.Array U8 32#usize),
        cfgPath rb key (rowIpVersion row) inc'.proto =
          min (cfgPath rb key (rowIpVersion row) inc.proto) (reported.val - rowIpHeader row)) →
        RowPathCong row' inc' := by
  have fl1 := path_mtu_preserves_floor bR bM eR eM mtu quoted_total_len quoted_ihl_bytes run
    (h.path_floor four live)
  obtain ⟨after, run', outcome⟩ :=
    path_mtu_exact_spec bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  rcases outcome with same | ⟨reported, chosen, w⟩
  · exact Or.inl same
  · have w' : PathMtuWrite row row' reported.val (rowIpHeader row) (rowOptions row) := by
      unfold rowIpHeader rowOptions
      cases hn : row.ends.network <;> cases hs : row.agreed.stamps <;>
        simp only [hn, hs] at w ⊢ <;> exact w
    have big : rowIpHeader row + 20 + rowOptions row < reported.val := by
      obtain ⟨pmss, smss, cmss, owes, hp, -, -, -, -, -, -, -, _, shape⟩ := w'
      have : row'.send_cold.path_mss = pmss := by rw [shape]
      rw [this, hp] at fl1
      have ho : rowOptions row ≤ 12 := by unfold rowOptions; split <;> decide
      omega
    refine Or.inr ⟨reported, chosen, big, w', fun inc' pl => ?_⟩
    exact RowPathCong.of_write h w' (by scalar_tac) (fun _ _ => fl1) pl

/-- SMSS set by the agreement: a send MSS cut by the learned path, less 12
when the row uses Timestamps afterwards and 0 otherwise. -/
theorem agree_cmss {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {c c' : conn.Conn Bf Rn} (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (hof : offered_shift.val ≤ 14)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack_perm offered_shift = ok c') :
    ∃ x o : Nat, c'.congestion.mss.val = min x c.send_cold.path_mss.val - o ∧
      rowOptions c' ≤ o ∧ o ≤ 12 := by
  obtain ⟨c'', run, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    cmss, -⟩ := TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM c mss ws stamps sack_perm
      offered_shift hof
  rw [h] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain ⟨send, off, on⟩ := TcpLayerTier1.agree_parts bR bM eR eM c mss ws stamps sack_perm
    offered_shift c' h
  have hv := TcpLayerTier1.send_mss_for_val bR bM eR eM c mss stamps.isSome _ send
  refine ⟨min (TcpLayerTier1.peerSendMss c.incarnation.ends.network mss)
      (TcpLayerTier1.ownMss c.incarnation.ends.network),
    if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0, ?_, ?_, ?_⟩
  · rw [cmss]; exact hv
  · unfold rowOptions
    cases hoff : TcpLayerUser.connSynTimestampOffer c
    · rw [(off hoff).1]; simp
    · cases hst : stamps with
      | none => rw [(on hoff).1 hst]; simp
      | some p =>
        obtain ⟨tv, te⟩ := p
        rw [((on hoff).2 tv te hst).1]; simp
  · split <;> decide

/-- The path facts across the agreement: SMSS set anew from the learned path
(`agree_cmss`), the learned path and the log's path limit kept. -/
theorem RowPathCong.of_agreed {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong row inc)
    (st : HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait)
    (en : row'.ends.network = row.ends.network)
    (pm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (x o : Nat) (hcm : row'.congestion.mss.val = min x row.send_cold.path_mss.val - o)
    (ho : rowOptions row' ≤ o) (h12 : o ≤ 12)
    (pl : ∀ cfg, pathLimit cfg inc'.proto = pathLimit cfg inc.proto) : RowPathCong row' inc' :=
  h.of_mss st en pm (fun four live _ => by
    have fl := h.path_floor (st four live).1 (st four live).2
    rw [pm]
    exact fits_of_cut x _ o _ _ hcm ho h12 fl) pl

/-- The Timestamps octets the cap charges are at most the row's option use:
the agreement clause ties `tsOk` to the row's Timestamps. -/
theorem ts_le_options {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rmi : RowMatchesInc lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (hss : row.state ≠ .SynSent) :
    (if tsOkNow inc.agreed (proj (entries inc.log)) then 12 else 0) ≤ rowOptions row := by
  have hts : inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) :=
    (rmi.agreed_sync four hss).2.2.2.1
  unfold rowOptions
  by_cases hon : row.agreed.stamps = .On
  · simp only [hon]; split <;> omega
  · have hoff : row.agreed.stamps = .Off := by
      cases hh : row.agreed.stamps
      · rfl
      · exact absurd hh hon
    simp only [hoff] at hts ⊢
    have : tsOkNow inc.agreed (proj (entries inc.log)) = false := by
      unfold tsOkNow; rw [hts]; simp only [Bool.and_false, Bool.false_and]
    simp [this]

/-- The cap-changing PMTU branch: after the native path MTU write of a report
`room` and the log's validated reduction to `room - ip` (the matched ICMP
entry, then `pathMtuReduced`), SMSS is at most the new `smssCap`. The old
SMSS is within the old cap (`RowPathCong.smss_le_smssCap`), and the native
SMSS is cut to `room - ip - 20 - options`, which the reduced cap allows. -/
theorem RowPathCong.cap_after_write {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {room : Nat}
    (rmi : RowMatchesInc lwB lwE l nm row inc) (hp : RowPathCong row inc)
    (hroute : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait) (hss : row.state ≠ .SynSent)
    (hest : established inc.agreed inc.proto = true)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (hnet : network inc.pair = some net)
    (w : PathMtuWrite row row' room (rowIpHeader row) (rowOptions row))
    (t : Nat) (ie : IcmpError Msg) :
    row'.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb key) net inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.pathMtuReduced t (room - rowIpHeader row))]) := by
  have old := hp.smss_le_smssCap rmi hroute four live hss hest rb key net hnet
  have hts := ts_le_options rmi four hss
  have hroute0 : routeOptionFloor net (entries inc.log) = 0 := by
    simp [routeOptionFloor, hroute.1, hroute.2]
  rw [smssCap_append_icmp_path_reduction, hroute0]
  obtain ⟨pmss, smss, cmss, owes, -, -, hc, -, -, -, -, -, _, shape⟩ := w
  have hcm : row'.congestion.mss = cmss := by rw [shape]
  rw [hcm, hc]
  generalize (if tsOkNow inc.agreed (proj (entries inc.log)) then 12 else 0) = ts at hts ⊢
  generalize smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) = cap at old ⊢
  generalize rowOptions row = o at hts ⊢
  unfold fixedHeaderLen
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- A strict native SMSS cut places the reported transport limit below the live path limit. -/
theorem RowPathCong.path_decreases_of_smss_cut {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn Bf Rn}
    {inc : Inc Msg} {room : Nat}
    (matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (establishedRow : established inc.agreed inc.proto = true)
    (write : PathMtuWrite row after room (rowIpHeader row) (rowOptions row))
    (cut : after.congestion.mss.val < row.congestion.mss.val)
    (rb : Usize) (key : Std.Array U8 32#usize) :
    room - rowIpHeader row < cfgPath rb key (rowIpVersion row) inc.proto := by
  have positive : 0 < row.congestion.mss.val := Nat.lt_of_le_of_lt (Nat.zero_le _) cut
  have beforeBound := (matched.cong_sync four establishedRow).2.2.1
  change row.congestion.mss.val ≤
    min inc.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      rowOptions row at beforeBound
  have opening : (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) =
      cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen := by
    rw [cfgPath_nil]
    unfold rowIpVersion
    cases row.ends.network <;> rfl
  have initialFit : row.congestion.mss.val + rowOptions row ≤
      cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen := by
    have before := Nat.le_trans beforeBound (Nat.sub_le_sub_right (Nat.min_le_right _ _) _)
    rw [opening] at before
    omega
  have learnedFit : row.congestion.mss.val + rowOptions row ≤ row.send_cold.path_mss.val := by
    by_cases far : row.send_cold.path_mss = seq.FAR
    · rw [far, far_val]
      apply initialFit.trans
      rw [cfgPath_nil]
      cases rowIpVersion row <;> decide
    · exact path.mss_path four live far
  have currentFit : row.congestion.mss.val + rowOptions row ≤
      cfgPath rb key (rowIpVersion row) inc.proto - fixedHeaderLen := by
    rw [← path.path_sync four live rb key]
    exact Nat.le_min.mpr ⟨learnedFit, initialFit⟩
  obtain ⟨_, _, mss, _, _, _, mssRead, _, _, _, _, _, _, shape⟩ := write
  have afterRead : after.congestion.mss = mss := by rw [shape]
  rw [afterRead, mssRead] at cut
  have lower : room - rowIpHeader row - 20 - rowOptions row < row.congestion.mss.val := by
    by_contra outside
    rw [Nat.min_eq_left (Nat.le_of_not_gt outside)] at cut
    exact (Nat.lt_irrefl _ cut).elim
  unfold fixedHeaderLen at currentFit
  omega

/-- The native learned path write, clamped at the opening limit, represents the RFC path minimum. -/
theorem RowPathCong.path_min_after_write {Bf Rn : Type}
    {row after : conn.Conn Bf Rn} {inc : Inc Msg} {room : Nat}
    (path : RowPathCong row inc) (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (write : PathMtuWrite row after room (rowIpHeader row) (rowOptions row))
    (rb : Usize) (key : Std.Array U8 32#usize) :
    min after.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) =
      min (cfgPath rb key (rowIpVersion row) inc.proto) (room - rowIpHeader row) - fixedHeaderLen := by
  obtain ⟨mss, _, _, _, mssRead, _, _, _, _, _, _, _, _, shape⟩ := write
  have written : after.send_cold.path_mss = mss := by rw [shape]
  rw [written, mssRead]
  have sync := path.path_sync four live rb key
  unfold fixedHeaderLen at sync ⊢
  simp only [Nat.min_def] at sync ⊢
  split_ifs at sync ⊢ <;> omega

/-- A reported limit above the transport header cuts the clamped native path exactly when it cuts the RFC path. -/
theorem RowPathCong.path_cut_iff_after_write {Bf Rn : Type}
    {row after : conn.Conn Bf Rn} {inc : Inc Msg} {room : Nat}
    (path : RowPathCong row inc) (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (write : PathMtuWrite row after room (rowIpHeader row) (rowOptions row))
    (legal : fixedHeaderLen ≤ room - rowIpHeader row)
    (rb : Usize) (key : Std.Array U8 32#usize) :
    min after.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) ↔
    room - rowIpHeader row < cfgPath rb key (rowIpVersion row) inc.proto := by
  rw [RowPathCong.path_min_after_write path four live write rb key, path.path_sync four live rb key]
  simp only [Nat.min_def]
  split_ifs <;> omega

private theorem legacy_feedback_of_reading
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (a : Agreed) (pre : List Event) (current : Nat)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg false = ok (.TooBig 0#u32))
    (ipv4 : (tcpErroredOf e).ipv6 = false)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight a pre = true)
    (header : 4 ≤ (tcpErroredOf e).originalHeader.length)
    (lengthPositive : 0 < be16At (tcpErroredOf e).originalHeader 2)
    (canReduce : 48 < current) :
    (∃ below, (tcpErroredOf e).pathMtuFeedback a pre current = some (.legacy current below)) ∧
      (tcpErroredOf e).soft = false := by
  have length : 8 ≤ (tcpErroredOf e).control.bytes.length := by
    obtain ⟨header, packet⟩ := bounds
    have valid : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length :=
      ⟨by omega, by simpa [Slice.length] using packet⟩
    unfold tcpErroredOf
    dsimp only
    rw [ite_eq_left valid]
    simp only [tcpOcts, List.length_map, List.slice, List.length_take, List.length_drop]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have wire : be16At (tcpErroredOf e).control.bytes 6 = 0 :=
    (icmp_reading_mtu_wire e msg false 0#u32 message bounds reading).symm
  obtain ⟨observed, observedRun, tags⟩ := errored_message_spec e
  have same := TcpLayerScoreboard.ok_inj (observedRun.symm.trans message)
  subst observed
  obtain ⟨nativeType, nativeCode⟩ := tags ⟨by have := bounds.1; omega, bounds.2⟩
  obtain ⟨said, nativeRead, _, _, isMtu⟩ := icmp_reading_spec msg false
  rcases isMtu _ (TcpLayerScoreboard.ok_inj (nativeRead.symm.trans reading)) with
      ⟨impossible, _⟩ | ⟨_, kind, code⟩
  · cases impossible
  have kindEq := nativeType.symm.trans kind
  have codeEq := nativeCode.symm.trans code
  constructor
  · simp [IcmpError.pathMtuFeedback, protocol, length, flight, ipv4, kindEq, codeEq, wire,
      header, lengthPositive, canReduce, guard, Option.bind]
  · simp [IcmpError.soft, ipv4, kindEq, codeEq]

/-- Append the selected IPv4 zero-MTU reduction using the actual quote and native plateau write. -/
theorem legacy_reduction_trace_of_path_update {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn Bf Rn}
    {inc : Inc Msg} {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (networkRead : network inc.pair = some net)
    (ipv4Row : quotedNetworkIpv6 row.ends.network = false)
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after)
    (cut : (established inc.agreed inc.proto = true ∧ after.congestion.mss.val < row.congestion.mss.val) ∨
      min after.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) <
        min row.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen))
    (before : EndpointTraceUntimed (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (pending : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) reopened)
    (time : ∀ entry ∈ entries inc.log, entry.time ≤ t)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg false = ok (.TooBig 0#u32))
    (ipv4 : (tcpErroredOf e).ipv6 = false)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true)
    (header : 4 ≤ (tcpErroredOf e).originalHeader.length)
    (totalRead : total.val = be16At (tcpErroredOf e).originalHeader 2)
    (live : ended inc.proto = false)
    (reset : awaitingRstClose inc.proto = false)
    (abort : pendingAbort inc.agreed inc.proto = false)
    (fin : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (tw : timeWait inc.agreed inc.proto = true → t < twAnchor inc.agreed inc.proto + 2 * mslMs) :
    ∃ reported : U32,
      icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      PathMtuWrite row after reported.val 20 (rowOptions row) ∧
      let appended := entries inc.log ++ [.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t (reported.val - 20))]
      EndpointTraceUntimed (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed appended reopened ∧
      NoPendingEndpointObligations cfg inc.agreed appended reopened := by
  rcases path_mtu_legacy_plateau bR bM eR eM ipv4Row run with same | ⟨reported, positive, plateau, floor, write⟩
  · rcases cut with ⟨_, strict⟩ | strict <;> rw [same] at strict <;> exact (Nat.lt_irrefl _ strict).elim
  have pair := matched.pair_eq four
  have family : rowIpVersion row = .v4 ∧ rowIpHeader row = 20 ∧ net.version = .v4 := by
    rw [← pair] at networkRead
    unfold endsToPair at networkRead
    cases localFamily : row.ends.network with
    | V4 _ _ =>
      simp only [localFamily, network, Option.some.injEq] at networkRead
      subst net
      simp [rowIpVersion, rowIpHeader, localFamily, Network.version]
    | V6 _ _ => simp [quotedNetworkIpv6, localFamily] at ipv4Row
  have ⟨rowVersion, rowHeader, netVersion⟩ := family
  have selectedWrite : PathMtuWrite row after reported.val 20 (rowOptions row) := by
    cases stamps : row.agreed.stamps <;> simpa [rowOptions, stamps] using write
  have familyWrite : PathMtuWrite row after reported.val (rowIpHeader row) (rowOptions row) := by
    rw [rowHeader]
    exact selectedWrite
  have decrease : reported.val - rowIpHeader row < cfgPath rb key (rowIpVersion row) inc.proto := by
    rcases cut with ⟨establishedRow, strict⟩ | strict
    · exact RowPathCong.path_decreases_of_smss_cut matched path four liveRow establishedRow
        familyWrite strict rb key
    · have legal : fixedHeaderLen ≤ reported.val - rowIpHeader row := by
        rw [rowHeader]
        unfold fixedHeaderLen
        omega
      exact (RowPathCong.path_cut_iff_after_write path four liveRow familyWrite legal rb key).mp strict
  rw [rowVersion, rowHeader] at decrease
  let current := cfgPath rb key .v4 inc.proto
  have minLimit : 48 ≤ reported.val - 20 := by omega
  have canReduce : 48 < current := by omega
  have lengthPositive : 0 < be16At (tcpErroredOf e).originalHeader 2 := by
    rw [← totalRead]
    exact Nat.pos_of_ne_zero (fun h => positive (UScalar.eq_of_val_eq h))
  have ⟨⟨below, feedback⟩, nonsoft⟩ := legacy_feedback_of_reading e msg inc.agreed inc.proto current
    message bounds reading ipv4 protocol flight header lengthPositive canReduce
  have valid := before.2.2.2.2.1
  have openingLimit : current ≤ 1480 := by
    have sync := path.path_sync four liveRow rb key
    rw [rowVersion, cfgPath_nil] at sync
    have clamped := Nat.min_le_right row.send_cold.path_mss.val (1480 - fixedHeaderLen)
    rw [sync] at clamped
    unfold fixedHeaderLen at clamped
    omega
  have maxLimit := valid.2.2.2.2.2.1
  change cfgPath rb key net.version [] ≤ maxSegmentLen net at maxLimit
  rw [netVersion, cfgPath_nil] at maxLimit
  change 1480 ≤ maxSegmentLen net at maxLimit
  have limitBound : reported.val - 20 ≤ maxSegmentLen net := by omega
  have next := pathMtuReduced_eventOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto t
    (reported.val - 20) (TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed valid)
    live reset abort fin tw ⟨by unfold fixedHeaderLen; omega, limitBound⟩
  have wire := validTraceUntimed_append_icmp_path_reduction t (reported.val - 20) (tcpErroredOf e) valid
    (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj time) next
  have oldPath := before.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  have appendedPath : IcmpPathMtuOk (tcpLocalConfigOf rb key) inc.agreed
      (entries inc.log ++ [.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t (reported.val - 20))]) := by
    apply TcpLayerTopHandshakeIcmpTrace.icmpPathMtuOk_append_icmp oldPath
    · intro i stamp error found
      cases i <;> cases found
    · dsimp only
      rw [ipv4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (tcpErroredOf e).pathMtuFeedback inc.agreed (proj (entries inc.log))
        (pathLimit ((tcpLocalConfigOf rb key).pathVersion .v4) (proj (entries inc.log))) =
        some (.legacy current below) at feedback
      rw [feedback]
      exact Or.inl ⟨reported.val - 20, minLimit, decrease, rfl⟩
  exact ⟨reported, plateau, selectedWrite,
    TcpLayerTopHandshakeIcmpTrace.endpointTraceUntimed_and_noPending_snoc_icmp_path_reduction
      (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed (entries inc.log)
      reopened t (reported.val - 20) (tcpErroredOf e) before pending time nonsoft wire appendedPath⟩

/-- A strict native SMSS cut is sufficient to log the selected IPv4 legacy path reduction. -/
theorem legacy_reduction_trace_of_cut {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn Bf Rn}
    {inc : Inc Msg} {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (establishedRow : established inc.agreed inc.proto = true)
    (networkRead : network inc.pair = some net)
    (ipv4Row : quotedNetworkIpv6 row.ends.network = false)
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after)
    (cut : after.congestion.mss.val < row.congestion.mss.val)
    (before : EndpointTraceUntimed (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (pending : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) reopened)
    (time : ∀ entry ∈ entries inc.log, entry.time ≤ t)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg false = ok (.TooBig 0#u32))
    (ipv4 : (tcpErroredOf e).ipv6 = false)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true)
    (header : 4 ≤ (tcpErroredOf e).originalHeader.length)
    (totalRead : total.val = be16At (tcpErroredOf e).originalHeader 2)
    (live : ended inc.proto = false)
    (reset : awaitingRstClose inc.proto = false)
    (abort : pendingAbort inc.agreed inc.proto = false)
    (fin : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (tw : timeWait inc.agreed inc.proto = true → t < twAnchor inc.agreed inc.proto + 2 * mslMs) :
    ∃ reported : U32,
      icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      PathMtuWrite row after reported.val 20 (rowOptions row) ∧
      let appended := entries inc.log ++ [.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t (reported.val - 20))]
      EndpointTraceUntimed (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed appended reopened ∧
      NoPendingEndpointObligations cfg inc.agreed appended reopened :=
  legacy_reduction_trace_of_path_update rb key matched path four liveRow networkRead ipv4Row t e msg
    total ihl run (Or.inl ⟨establishedRow, cut⟩) before pending time message bounds reading ipv4 protocol
    flight header totalRead live reset abort fin tw

/-- The native explicit branch can change the row only when the advertised MTU clears the family floor. -/
theorem explicit_pmtu_floor_of_native_change {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {row after : conn.Conn Bf Rn} {mtu : U32} {total ihl : U16}
    (nonzero : mtu ≠ 0#u32)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok after)
    (changed : after ≠ row) :
    (if rowIpVersion row = .v6 then 1280 else 68) ≤ mtu.val := by
  by_contra unsupported
  have normalize : ∀ (net : fictionet_proto_tcp.segment.Network) (stamps : conn.Stamps),
      row.ends.network = net → row.agreed.stamps = stamps →
      ({ row with
          incarnation.ends := { row.ends with network := net }
          incarnation.agreed := { row.agreed with stamps := stamps } } : conn.Conn Bf Rn) = row := by
    intro net stamps networkEq stampsEq
    subst net
    subst stamps
    rfl
  have same : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok row := by
    unfold icmp.Conn.path_mtu
    cases family : row.ends.network with
    | V4 localAddr remoteAddr =>
      have small : mtu < icmp.MTU_MIN_V4 := by
        have arithmetic : ¬ 68 ≤ mtu.val := by simpa [rowIpVersion, family] using unsupported
        change mtu.val < icmp.MTU_MIN_V4.val
        rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide]
        omega
      cases stamps : row.agreed.stamps <;>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true,
          ↓reduceIte, nonzero, small, normalize _ _ family stamps]
    | V6 localAddr remoteAddr =>
      have small : mtu < icmp.MTU_MIN_V6 := by
        have arithmetic : ¬ 1280 ≤ mtu.val := by simpa [rowIpVersion, family] using unsupported
        change mtu.val < icmp.MTU_MIN_V6.val
        rw [show icmp.MTU_MIN_V6.val = 1280 by unfold icmp.MTU_MIN_V6; decide]
        omega
      cases stamps : row.agreed.stamps <;>
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte,
          small, normalize _ _ family stamps]
  exact changed (TcpLayerScoreboard.ok_inj (run.symm.trans same))

/-- A positive explicit report appends the RFC reduction when the native learned path cuts the live limit. -/
theorem explicit_reduction_trace_of_path_cut {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (matched : RowMatchesInc lwB lwE l nm row inc) (path : RowPathCong row inc)
    (four : HasFourTuple row.state) (liveRow : row.state ≠ .TimeWait)
    (networkRead : network inc.pair = some net)
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32) (total ihl : U16)
    (nonzero : mtu ≠ 0#u32)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok after)
    (cut : min after.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath rb key (rowIpVersion row) [] - fixedHeaderLen))
    (before : EndpointTraceUntimed (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (pending : NoPendingEndpointObligations cfg inc.agreed (entries inc.log) reopened)
    (time : ∀ entry ∈ entries inc.log, entry.time ≤ t)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (family : net.version = if v6 then .v6 else .v4)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight inc.agreed inc.proto = true)
    (live : ended inc.proto = false)
    (reset : awaitingRstClose inc.proto = false)
    (abort : pendingAbort inc.agreed inc.proto = false)
    (fin : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false)
    (tw : timeWait inc.agreed inc.proto = true → t < twAnchor inc.agreed inc.proto + 2 * mslMs) :
    PathMtuWrite row after mtu.val (rowIpHeader row) (rowOptions row) ∧
    let appended := entries inc.log ++ [.icmp t (tcpErroredOf e),
      .wire (.pathMtuReduced t (mtu.val - (if v6 then 40 else 20)))]
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net tolPpm cfg inc.agreed appended reopened ∧
    NoPendingEndpointObligations cfg inc.agreed appended reopened := by
  have changed : after ≠ row := fun same => by rw [same] at cut; exact (Nat.lt_irrefl _ cut).elim
  rcases path_mtu_row_path bR bM eR eM mtu total ihl run path four liveRow with
      same | ⟨reported, selected, _, write, _⟩
  · exact (changed same).elim
  have selectedMtu := selected nonzero
  subst reported
  have versionRead : net.version = rowIpVersion row := by
    rw [← matched.pair_eq four] at networkRead
    unfold endsToPair at networkRead
    cases kind : row.ends.network <;>
      simp only [kind, network, Option.some.injEq] at networkRead <;>
      subst net <;> simp [rowIpVersion, kind, Network.version]
  have rowFamily := versionRead.symm.trans family
  have ipHeader : rowIpHeader row = if v6 then 40 else 20 := by
    cases kind : row.ends.network <;> cases v6 <;>
      simp [rowIpHeader, rowIpVersion, kind] at rowFamily ⊢
  have supported := explicit_pmtu_floor_of_native_change bR bM eR eM nonzero run changed
  rw [rowFamily] at supported
  have floor : (if v6 then 1280 else 68) ≤ mtu.val := by cases v6 <;> simpa using supported
  have legal : fixedHeaderLen ≤ mtu.val - rowIpHeader row := by
    rw [ipHeader]
    unfold fixedHeaderLen
    cases v6 <;> simp at floor ⊢ <;> omega
  have lowering := (RowPathCong.path_cut_iff_after_write path four liveRow write legal rb key).mp cut
  rw [ipHeader, ← versionRead] at lowering
  refine ⟨write, ?_⟩
  exact icmp_reading_explicit_reduction_trace t e msg v6 mtu before pending time message bounds
    reading version family protocol flight floor lowering live reset abort fin tw

#print axioms RowPathCong.of_write
#print axioms path_mtu_row_path
#print axioms agree_cmss
#print axioms RowPathCong.of_agreed
#print axioms ts_le_options
#print axioms RowPathCong.cap_after_write

end TcpLayerTopRowPathNative
