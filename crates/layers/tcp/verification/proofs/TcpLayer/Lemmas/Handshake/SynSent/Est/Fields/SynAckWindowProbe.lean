import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Lemmas.Frame.WindowProbesNonTxRx
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst.Defs
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base

/-! # The probes of a closed window after a `<SYN,ACK>` in SYN-SENT

Before the `<SYN,ACK>` our SYN was unacknowledged, so no window was probed. The `<SYN,ACK>` starts the count of the
probes anew and the entries after it move no probe. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail estBurst_eq_cons)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstFields

variable {M : Type}

theorem estTail_silent (t : Nat) (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    ∀ e ∈ estTail M t rtt cg urg, TcpLayerTopFrame.WindowSilent e := by
  cases rtt <;> cases urg <;> simp [estTail, TcpLayerTopFrame.WindowSilent, TcpLayerTopTimersUserTimeout.IsNonWireTxRx]

/-- `RowMatchesInc.window_probe_sync` after the `<SYN,ACK>`. The row had no probe and owed none. -/
theorem synAck_window_probe_sync {Bf Rn : Type} {before row : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat} {now : U64}
    (noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc (proj log))
    (ack : x.seg.header.flags.ack = true) (taken : x.d.action = .process)
    (retrans : row.retrans = { before.retrans with
      una_since := now, probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false })
    (none_ : ¬ Probes before) :
    WindowProbeSync row a (log ++ estBurst M x m rtt cg urg) := by
  have asks : Asks row := by
    constructor
    · rw [Probes, retrans]; exact fun probes => absurd probes none_
    · rw [retrans]; exact fun running => absurd (.inl running) none_
  have waits := TcpLayerTopHandshakeSynSentAgreedBase.synAcked_noProc a _ noProc
  rw [estBurst_eq_cons, List.append_cons]
  exact TcpLayerTopFrame.windowProbes_append_silent _ (estTail_silent x.t rtt cg urg)
    (.acked ack taken (fun _ _ => asks) (fun _ _ probed => absurd (.inl (by rwa [retrans] at probed)) none_)
      (fun _ _ next => by rw [retrans] at next; cases (no_probe none_).2.symm.trans next)
      fun _ _ => by rw [retrans]; exact ⟨rfl, rfl, rfl⟩)

end TcpLayerTopHandshakeSynSentEstFields

#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_window_probe_sync
