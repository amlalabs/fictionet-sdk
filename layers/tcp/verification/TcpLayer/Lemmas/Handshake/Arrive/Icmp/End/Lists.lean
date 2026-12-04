import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Quoted
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.MatchedQuiet
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.ReportOn
import TcpLayer.Step.Handshake.ArriveIcmp.PathMtu
import TcpLayer.Lemmas.Close.Pull.Step
import TcpLayer.Lemmas.Data.Reclaim
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Blocked
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Step
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Handshake.Icmp.NoMatch
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Data.HostBurst
import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry.Step
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Shared
/-! # TcpLayerTopHandshakeArriveIcmpEnd: withPrefix after a snoc and IncReopens after appended quiet entries -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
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

namespace TcpLayerTopHandshakeArriveIcmpEnd
open TcpLayerScoreboard (ok_inj)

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
