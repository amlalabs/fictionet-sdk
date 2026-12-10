import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce.PmtuCmssPos
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.Native.CapAfterWrite
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # A path-MTU reduction that arms the retry

`icmp.rs` arms the flight retry when the reduction lowers the send MSS after
our SYN is acknowledged. The row is then synchronized, so its send MSS with
its options fits both the learned path and the configured path: the lowered
MSS is a cut of the path the log records, the wire budget of the retry is the
reduced limit, and a sent FIN lies below SND.MAX. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath TcpLayerTopRowPathNative
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The facts of a synchronized row that a reduction arming the retry reads:
the path budget is above the headers, the send MSS with its options fits the
learned path, the options are those the log agreed, a sent FIN lies below
SND.MAX, and the learned path is cut below the configured path. -/
theorem armed_path_facts {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row reduced : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {room : Nat} {mtu : U32} {total ihl : U16}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l) (hslot : SlotSome mem s at_ row)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (pathCong : RowPathCong row inc) (four : HasFourTuple row.state)
    (live : row.state ≠ .TimeWait)
    (path : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu total ihl = ok reduced)
    (written : PathMtuWrite row reduced room (rowIpHeader row) (rowOptions row))
    (arms : reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una) :
    (rowIpHeader row + 20 + rowOptions row ≤ room ∧
      row.agreed.send_mss.val + rowOptions row ≤ row.send_cold.path_mss.val ∧
      rowOptions row = (if inc.agreed.tsOk then 12 else 0) ∧
      ∀ at' : U64, row.send.fin = .Sent at' → at'.val < row.send.max.val) ∧
    (∀ (rb : Usize) (key' : Std.Array U8 32#usize),
      min reduced.send_cold.path_mss.val (cfgPath rb key' (rowIpVersion row) [] - fixedHeaderLen) <
        min row.send_cold.path_mss.val (cfgPath rb key' (rowIpVersion row) [] - fixedHeaderLen)) := by
  have cmssPos := TcpLayerTopHandshakeArriveIcmpNoReduce.pmtu_cmss_pos _ _ _ _ pathCong four live
    mtu total ihl path
  obtain ⟨pmss, smss, cmss, owes, pathRead, sendRead, congRead, _, _, _, _, _, _, shape⟩ :=
    written
  have lowered : smss.val < row.agreed.send_mss.val := by
    have lower := arms.1
    rw [shape] at lower
    exact lower
  have synced : row.send.iss.val < row.send.una.val := by
    have sync := arms.2
    rw [shape] at sync
    exact sync
  have reducedMss : reduced.congestion.mss = cmss := by rw [shape]
  have wf := (hRows.slot_wf at_ row hslot).connected four
  have unaMax : row.send.una.val ≤ row.send.max.val :=
    Nat.le_trans wf.una_le_next wf.next_le_max
  have opening := (hRows.syn_una_iss_sync at_ row hslot four).1
  have notSynSent : row.state ≠ .SynSent := by
    intro state
    have same := opening (Or.inl state)
    rw [same] at synced
    exact Nat.lt_irrefl _ synced
  have notSynReceived : row.state ≠ .SynReceived := by
    intro state
    have same := opening (Or.inr state)
    rw [same] at synced
    exact Nat.lt_irrefl _ synced
  have synchronized : rowPhase row = .synchronized := by
    unfold rowPhase
    cases state : row.state
    all_goals first
      | rfl
      | exact absurd state notSynSent
      | exact absurd state notSynReceived
      | (rw [state] at four; exact four.elim)
  have peer : (peerSyn inc.proto).isSome = true := by
    have read := matched.phase_eq
    rw [synchronized] at read
    unfold phase at read
    by_cases settled : (established inc.agreed inc.proto ||
        ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true
    · rcases Bool.or_eq_true _ _ |>.mp settled with est | both
      · unfold established at est
        exact (Bool.and_eq_true _ _ |>.mp est).1
      · exact (Bool.and_eq_true _ _ |>.mp both).1
    · simp only [settled, Bool.false_eq_true, ↓reduceIte] at read
      split at read <;> first | cases read | (split at read <;> cases read)
  have sent : row.send.iss.val < row.send.max.val := Nat.lt_of_lt_of_le synced unaMax
  have acked := (matched.snd_sync four sent).2.2.2.1
  have establishedRow : established inc.agreed inc.proto = true := by
    unfold established
    rw [peer, acked]
    simpa using synced
  have sendCong := (matched.cong_sync four establishedRow).2.1
  obtain ⟨sendCap, _, _, tsRead, _, _⟩ := matched.agreed_sync four notSynSent
  have mssPath := pathCong.mss_path four live
  have optionsRead : rowOptions row = (if inc.agreed.tsOk then 12 else 0) := by
    rw [tsRead]
    unfold rowOptions
    cases row.agreed.stamps <;> rfl
  have optionsLe : rowOptions row ≤ 12 := by
    unfold rowOptions
    cases row.agreed.stamps <;> decide
  have oldFit : row.agreed.send_mss.val + rowOptions row ≤ row.send_cold.path_mss.val := by
    by_cases far : row.send_cold.path_mss = seq.FAR
    · rw [far, seq.FAR_val]
      have small : row.agreed.send_mss.val ≤ 1460 := by
        cases network : row.ends.network <;> simp only [network] at sendCap <;> omega
      omega
    · have fit := mssPath far
      omega
  have budget : room - rowIpHeader row - 20 - rowOptions row < row.agreed.send_mss.val := by
    rw [sendRead] at lowered
    omega
  have cmssCut : cmss.val < row.congestion.mss.val := by
    rw [congRead]
    omega
  have positive : 0 < cmss.val := by
    have pos := cmssPos (by rw [reducedMss]; exact cmssCut)
    rw [reducedMss] at pos
    exact pos
  have fits : rowIpHeader row + 20 + rowOptions row ≤ room := by
    rw [congRead] at positive
    omega
  refine ⟨⟨fits, oldFit, optionsRead, ?_⟩, ?_⟩
  · intro at' finSent
    by_cases acknowledged : at'.val < row.send.una.val
    · omega
    · cases finAcked : ourFinAcked inc.agreed inc.proto
      · have member : inc ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
        obtain ⟨_, -, -, trace⟩ :=
          (hR.1 (slotRecordId at_ row) matched.in_names).2.2.2.2.2.2.2.2 inc member
        obtain ⟨_, maxRead, _⟩ := TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position_of_log
          matched four finAcked at' finSent trace wf.iss_le_una unaMax wf.fin_sent
          (hRows.send_max_le_buf at_ row hslot four)
        omega
      · have stateRead := (matched.state_sync four).2.2.2
        rw [finAcked] at stateRead
        have state : row.state = .FinWait2 := by
          cases state : row.state <;> rw [state] at stateRead live <;>
            first | exact (live rfl).elim | cases stateRead
        obtain ⟨_, _, other, otherSent, below⟩ :=
          TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs matched state
        rw [finSent] at otherSent
        cases otherSent
        exact (acknowledged below).elim
  · intro rb key'
    have smssPos : 0 < row.agreed.send_mss.val := by omega
    have capFit : row.agreed.send_mss.val + rowOptions row ≤
        cfgPath rb key' (rowIpVersion row) [] - fixedHeaderLen := by
      rw [cfgPath_nil]
      unfold rowIpVersion rowOptions fixedHeaderLen
      cases network : row.ends.network <;> cases stamps : row.agreed.stamps <;>
        simp only [network, stamps] at sendCap ⊢ <;> omega
    generalize cfgPath rb key' (rowIpVersion row) [] - fixedHeaderLen = cap at capFit ⊢
    rw [shape]
    change min pmss.val cap < min row.send_cold.path_mss.val cap
    rw [pathRead]
    omega

#print axioms armed_path_facts

/-- A reduction that arms the retry cuts the configured path: the log records
it (`armed_path_facts`). -/
theorem armed_path_cut {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row reduced : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {mtu : U32} {total ihl : U16}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l) (hslot : SlotSome mem s at_ row)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (pathCong : RowPathCong row inc) (four : HasFourTuple row.state)
    (live : row.state ≠ .TimeWait)
    (path : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu total ihl = ok reduced)
    (arms : reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una)
    (rb : Usize) (key' : Std.Array U8 32#usize) :
    min reduced.send_cold.path_mss.val (cfgPath rb key' (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val (cfgPath rb key' (rowIpVersion row) [] - fixedHeaderLen) := by
  obtain ⟨computed, run, observed⟩ := path_mtu_exact_spec _ _ _ _ row mtu total ihl
  cases TcpLayerScoreboard.ok_inj (run.symm.trans path)
  rcases observed with same | ⟨reported, _, written⟩
  · have lowered := arms.1
    rw [same] at lowered
    exact absurd lowered (lt_irrefl _)
  · have written : PathMtuWrite row reduced reported.val (rowIpHeader row) (rowOptions row) := by
      unfold rowIpHeader rowOptions
      cases network : row.ends.network <;> cases stamps : row.agreed.stamps <;>
        simp only [network, stamps] at written ⊢ <;> exact written
    exact (armed_path_facts hR hRows hslot hcs matched pathCong four live path written
      arms).2 rb key'

#print axioms armed_path_cut

end TcpLayerTopHandshakeArriveIcmpEnd
