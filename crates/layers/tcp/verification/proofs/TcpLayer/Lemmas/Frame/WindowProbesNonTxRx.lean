import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

/-! # The probes of a closed window across entries that move none

An entry that is no segment, no call and no expiry of the probes' timer (`WindowSilent`) keeps
`WindowProbeSync`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx proj_snoc_nonTxRx_sndState)

set_option autoImplicit false

namespace TcpLayerTopFrame

variable {M : Type}

/-- An entry that is no segment, that moves no probe and that leaves the reports on or off, keeps `WindowProbeSync`. -/
theorem windowProbes_snoc_nonTxRx {Bf Rn : Type} {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry M)}
    {e : Entry M} (none : IsNonWireTxRx e) (quiet : ProbeQuiet a tr e)
    (reports : reportsOn tcpEndpointConfig (tr ++ [e]) = reportsOn tcpEndpointConfig tr)
    (kept : WindowProbeSync row a tr) : WindowProbeSync row a (tr ++ [e]) := by
  have send := proj_snoc_nonTxRx_sndState a tr e none
  refine kept.quiet quiet (fun shut => ?_) (fun _ on => reports ▸ on) (fun four up => ⟨four, up⟩)
    (fun _ probing => probing)
  simpa only [Shut, zeroWindowRegime, adoptedZero, effectiveWindow, earliestOutstanding, send] using shut

/-- An entry that is no segment, no call, no expiry of the retransmission timer or of the probes' timer, and nothing
that the layer below put off. -/
def WindowSilent : Entry M → Prop
  | .user .. | .probeExpired _ | .timerExpired _ | .lowerDeferred .. => False
  | e => IsNonWireTxRx e

theorem windowProbes_append_silent {Bf Rn : Type} {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry M)}
    (es : List (Entry M)) (silent : ∀ e ∈ es, WindowSilent e) (kept : WindowProbeSync row a tr) :
    WindowProbeSync row a (tr ++ es) := by
  induction es using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton init e ih =>
    have last := silent e (List.mem_append_right _ List.mem_cons_self)
    have none : IsNonWireTxRx e := by cases e <;> first | exact last | exact last.elim
    rw [← List.append_assoc]
    refine windowProbes_snoc_nonTxRx none ?_ ?_ (ih fun u found => silent u (List.mem_append_left _ found))
    · cases e with
      | sent x m => exact (none.1 x m rfl).elim
      | received r m => exact (none.2.1 r m rfl).elim
      | probeExpired _ | timerExpired _ | lowerDeferred _ _ _ => exact last.elim
      | _ => trivial
    · unfold reportsOn
      rw [settingsNow_append_noSettings _ [e] fun u found => by
        obtain rfl := List.mem_singleton.mp found
        cases u with
        | user t c => exact last.elim
        | _ => rfl]

end TcpLayerTopFrame
