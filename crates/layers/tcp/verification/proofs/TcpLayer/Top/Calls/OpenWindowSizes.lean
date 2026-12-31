import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Tick.Bridges.TimerExpiryLogKept

/-! # Under an open window the largest window and the send MSS are not zero

Rules (1) and (3) of RFC 9293 3.8.6.2.1 compare what may go with the send MSS and with the largest window the peer
offered. Neither lets text go into a window of zero. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {a : Agreed} {p : List Event}

/-- SendMSS is the peer's MSS, at least 48, or the default. -/
theorem sendMssNow_pos {v : IpVersion} {r : Nat} (ok : AgreedOk v r p a) : 0 < sendMssNow v a p := by
  have default : 0 < defaultSendMss v := by cases v <;> decide
  unfold sendMssNow
  cases first : peerSyn p with
  | none => exact default
  | some syn =>
    have mss := (ok.1 syn first).2
    change 0 < a.sendMss
    cases values : syn.seg.mssValues with
    | nil => rw [values] at mss; exact mss ▸ default
    | cons m ms =>
      rw [values] at mss
      obtain ⟨n, -, is⟩ := List.mem_map.mp mss
      exact is ▸ lt_of_lt_of_le (by decide) (le_max_right n minSendMss)

/-- In every reading of the host's log, once the peer's window is open its largest window and the send MSS are not
zero. -/
theorem open_window_sizes {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} (named : nm ∈ names log) {inc : Inc Message}
    (member : inc ∈ cs nm) {net : Network} (on : network inc.pair = some net) {base : UInt32} {window : Nat}
    (offered : peerAckWindow inc.agreed inc.proto = some (base, window)) (room : 0 < window) :
    0 < (sndState inc.agreed inc.proto).maxWnd ∧ 0 < sendMssNow net.version inc.agreed inc.proto := by
  obtain ⟨net', on', _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  obtain rfl : net' = net := Option.some.inj (on'.symm.trans on)
  obtain ⟨⟨_, _, wide⟩, last, is⟩ := Option.map_eq_some_iff.mp offered
  obtain rfl : wide = window := congrArg Prod.snd is
  exact ⟨room.trans_le (TcpLayerTopTimersTickBridges.sndState_wnd_le_maxWnd _ _ _ _ _ last),
    sendMssNow_pos (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace.valid_trace)⟩

end TcpTop
