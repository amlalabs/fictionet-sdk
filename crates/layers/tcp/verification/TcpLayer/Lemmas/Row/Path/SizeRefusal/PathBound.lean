import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.SizeRefusal.LimitSegment

/-! # A size refusal against the connection's path limit

For a live row whose path facts hold (`RowPathCong`), these lemmas read a
size refusal `TooLarge(cap)` (RFC 9293 section 3.7.1: IP's MMS_S) against
the path limit of the row's log, `cfgPath`:

* `send_mss_options_le_path`: in every state with a four-tuple, the send MSS and the
  options every segment carries fit the path limit less the TCP header.
* `lowers_of_send_lowered`: a limit that lowers the send MSS lowers the
  path limit.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowPath

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

/-- The opening MMS_S less the TCP header, as the congestion clause bounds the SMSS. -/
theorem opening_room {Bf Rn : Type} (row : conn.Conn Bf Rn) (rb : Usize) (key : Std.Array U8 32#usize) :
    openingMss deviceMtu row = cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen := by
  rw [cfgPath_nil]
  rfl

/-- A row with a four-tuple has its send MSS and options inside the path limit of its
log less the TCP header (RFC 9293 section 3.7.1: Eff.snd.MSS =
min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize): in SYN-SENT the send
MSS fits the opening MMS_S (`syn_sent_open`), past it the agreement keeps it
there (`agreed_sync`), and a learned path MSS holds it (`send_path`). -/
theorem send_mss_options_le_path {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rmi : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hp : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535))
    (rb : Usize) (key : Std.Array U8 32#usize) :
    row.agreed.send_mss.val + rowOptions row ≤
      cfgPath deviceMtu rb key (rowIpVersion row) inc.proto - fixedHeaderLen := by
  have hsync := hp.path_sync four rb key
  have hopen : row.agreed.send_mss.val + rowOptions row ≤
      cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen := by
    by_cases synced : row.state = .SynSent
    · have h := hp.syn_sent_open synced
      rw [← opening_room row rb key]
      exact h
    -- past SYN-SENT the send MSS with its options is within the device MSS
    -- (`agreed_sync`), the opening MMS_S less the TCP header (`deviceMss_val_mms`)
    obtain ⟨hsm, -⟩ := rmi.agreed_sync four synced
    rw [cfgPath_nil]
    have dm := deviceMss_val_mms row deviceMtu
    have floor := hp.path_floor four
    unfold rowOptions fixedHeaderLen
    cases hs : row.agreed.stamps <;> simp only [hs] at hsm ⊢
    · omega
    · -- with Timestamps on the device MSS holds the 12 option octets: the device MMS
      -- is at least 32 at every device MTU in the range (`ClockInv.device_mtu_range`)
      have mtuNat : deviceMtu.val = 0 ∨ 68 ≤ deviceMtu.val := by
        rcases range with zero | ⟨low, _⟩
        · left; rw [zero]; rfl
        · exact Or.inr low
      have big : 32 ≤ tcpDeviceMms (rowIpVersion row) deviceMtu.val := by
        cases hv : rowIpVersion row
        · simp only [tcpDeviceMms]; split <;> omega
        · by_cases small : deviceMtu.val ≠ 0 ∧ deviceMtu.val < 72
          · -- the send MSS and the 12 option octets fit the device MSS (`device_mss_sync`)
            have dms := rmi.device_mss_sync four
            simp only [hs] at dms
            rw [hv] at dm
            omega
          · simp only [tcpDeviceMms]; split <;> omega
      omega
  have hlimFar : cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen < 2 ^ 64 - 1 := by
    rw [cfgPath_nil]; unfold fixedHeaderLen
    have := tcpDeviceMms_le (rowIpVersion row) deviceMtu.val
    omega
  by_cases far : row.send_cold.path_mss = seq.FAR
  · rw [far, seq.FAR_val] at hsync
    omega
  · have hpath := hp.send_path four far
    omega

/-- A limit `cap` that lowers the send MSS (`cap - 20` less the options is
below it) lowers the path limit of the log of a row with a four-tuple. -/
theorem lowers_of_send_lowered {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rmi : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hp : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535))
    (rb : Usize) (key : Std.Array U8 32#usize) (cap : Nat)
    (atLeast : 28 ≤ cap - 20)
    (lowered : cap - 20 - rowOptions row < row.agreed.send_mss.val) :
    fixedHeaderLen + leastDeviceMss ≤ cap ∧ cap < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto := by
  have bound := send_mss_options_le_path rmi hp four range rb key
  unfold fixedHeaderLen leastDeviceMss at *
  constructor <;> omega

end TcpLayerSizeRefusal
