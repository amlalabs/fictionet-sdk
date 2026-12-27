import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry

/-! # TcpLayerTopHandshakeArriveIcmpEnd: withPrefix after a snoc and IncReopens after appended quiet entries -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

theorem withPrefix_snoc (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  have hgo : ∀ (pre ys : List Event),
      withPrefixAux pre (ys ++ [e]) = withPrefixAux pre ys ++ [(pre ++ ys, e)] := by
    intro pre ys
    induction ys generalizing pre with
    | nil => simp [withPrefixAux]
    | cons y rest ih =>
      simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.cons_eq_cons, true_and]
      rfl
  simpa [withPrefix] using hgo [] xs

theorem incReopens_append_quiet {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (inc : Inc M) (entry : Entry M) (quiet : entry.event? = none)
    (old : IncReopens cfgOf secret tolPpm (init ++ [inc])) :
    IncReopens cfgOf secret tolPpm (init ++ [extendLast inc (.entry entry)]) := by
  let after := extendLast inc (.entry entry)
  have protocol : after.proto = inc.proto := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry entry]))) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    simp [entries, proj, List.filterMap_append, quiet]
    rfl
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at old ⊢
      refine ⟨fun reopened net atNet => ?_, trivial⟩
      have prior := old.1 reopened net atNet
      change ReopenOkUntimed cfgOf secret net tolPpm a.agreed a.proto after.agreed after.proto _
      rwa [protocol]
    | cons b tail =>
      simp only [List.cons_append, IncReopens] at old ⊢
      refine ⟨fun reopened net atNet => ?_, ih old.2⟩
      have prior := old.1 reopened net atNet
      rw [List.map_append, List.map_singleton] at prior ⊢
      have resumed : proj (entries (resumedOwn (tail.map Inc.toConn ++ [after.toConn]))) =
          proj (entries (resumedOwn (tail.map Inc.toConn ++ [inc.toConn]))) := by
        cases tail with
        | nil =>
          cases begins : inc.start with
          | resumed _ =>
            simp only [List.map_nil, List.nil_append, resumedOwn, after, extendLast, Inc.toConn,
              begins, Start.isResumed, ↓reduceIte]
            rw [TcpLayerTopRecoverable.entries_append]
            simp [entries, proj, List.filterMap_append, quiet]
          | _ => simp [resumedOwn, after, extendLast, Inc.toConn, begins, Start.isResumed]
        | cons _ _ => rfl
      rwa [resumed]

end TcpLayerTopHandshakeArriveIcmpEnd
