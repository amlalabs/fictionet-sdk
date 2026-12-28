import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.WindowProbesNonTxRx

/-! # The closed window's probe fields across a step that moves no probe -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrame

variable {deviceMtu : Aeneas.Std.U32}

/-- An entry that moves no probe, no send variable and no report setting keeps the closed window's probes. -/
theorem windowProbes_kept_snoc {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {e : Entry Msg}
    (quiet : ProbeQuiet inc.agreed (entries inc.log) e)
    (snd : sndState inc.agreed (proj (entries inc.log ++ [e])) = sndState inc.agreed inc.proto)
    (reports : reportsOn tcpEndpointConfig (entries inc.log ++ [e]) = reportsOn tcpEndpointConfig (entries inc.log)) :
    Obs.windowProbes.Kept deviceMtu nm l inc l' [.entry e] := by
  intro Bf Rn bR bM eR eM lwB lwE row kept
  simp only [Fld.holds, appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry] at kept ⊢
  exact kept.quiet quiet
    (by simp only [Shut, zeroWindowRegime, adoptedZero, effectiveWindow, earliestOutstanding, snd]; exact id)
    (fun _ on => reports ▸ on) (fun four up => ⟨four, up⟩) (fun _ => id)

/-- A step whose new entries are no segment, no call and no expiry of the probes' timer keeps
the closed window's probe fields. -/
theorem windowProbes_keptTo_of_silent {nm : Nat}
    {l l' : List (CallsEv Msg)} {inc inc' : Inc Msg} (es : List (Entry Msg))
    (agreed : inc'.agreed = inc.agreed) (appended : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, WindowSilent e) :
    Obs.windowProbes.KeptTo deviceMtu nm l inc l' inc' := by
  intro Bf Rn bR bM eR eM lwB lwE row old
  simp only [Fld.holds, agreed, appended] at old ⊢
  exact windowProbes_append_silent es silent old

end TcpLayerTopFrame
