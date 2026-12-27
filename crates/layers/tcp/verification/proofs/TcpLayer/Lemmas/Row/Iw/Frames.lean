import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Scoreboard

/-! # Log steps for `IwCount` and `LtCredit` (`TcpLayerTopRowIwFrames`)

Before ESTABLISHED both row clauses hold of any row (`IwCount.of_not_est`,
`LtCredit.of_not_est`). The lemmas here carry "not established" across the entries a step
appends, and give both clauses at once.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowIwFrames

/-- Silent entries do not establish the connection. -/
theorem notEst_append_silent {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (h : established inc.agreed inc.proto = false)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, TcpLayerTopRowRecovery.Silent e) :
    established inc'.agreed inc'.proto = false := by
  change established inc'.agreed (proj (entries inc'.log)) = false
  rw [agreed, log, TcpLayerTopRowRecovery.append_of_snoc _
    (fun tr => established inc.agreed (proj tr))
    (fun tr e q => TcpLayerTopRowRecovery.established_snoc_silent _ tr e q) _ es silent]
  exact h

/-- An arrival that is not processed does not establish the connection. -/
theorem notEst_snoc_np {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (h : established inc.agreed inc.proto = false) (hne : x.d.action ≠ .process)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.received x m]) :
    established inc'.agreed inc'.proto = false := by
  change established inc'.agreed (proj (entries inc'.log)) = false
  rw [agreed, log, TcpLayerTopRowRecovery.proj_snoc_received,
    TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
  exact h

/-- Both row clauses before ESTABLISHED. -/
theorem of_not_est {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : established inc.agreed inc.proto = false) :
    TcpLayerTopRowIwCount.IwCount row inc ∧ TcpLayerTopRowIwCount.LtCredit row inc :=
  ⟨TcpLayerTopRowIwCount.IwCount.of_not_est h, TcpLayerTopRowIwCount.LtCredit.of_not_est h⟩

/-! ## An arrival that is not processed -/

/-- The log side of `IwCount` across an arrival that is not processed. -/
theorem iwLogKept_snoc_np {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (hne : x.d.action ≠ .process) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.received x m]) :
    TcpLayerTopRowIwCount.IwLogKept inc inc' := by
  intro e d r
  change established inc'.agreed (proj (entries inc'.log)) = true at e
  change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at d
  rw [agreed, log] at e d r
  rw [TcpLayerTopRowRecovery.proj_snoc_received,
    TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at e
  refine ⟨e, TcpLayerTopRowRecovery.firstDataAcked_snoc_false _ _ _ d,
    TcpLayerTopRowRecovery.recoveryEntered_false_of_append _ _ _ r, ?_, ?_⟩
  · rw [agreed, log, TcpLayerTopRowIwCount.iwSends_snoc_not_sent _ _ _ (fun _ _ h => by cases h)]
  · intro hs
    change synLost (proj (entries inc'.log)) = true at hs
    change synLost (proj (entries inc.log)) = true
    rw [log, TcpLayerTopRowRecovery.proj_snoc_received] at hs
    unfold synLost at hs ⊢
    rw [TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx,
      TcpLayerTopHandshakeSynSentDropSpec.rxs_process_filter_snoc_np hne,
      TcpLayerTopHandshakeSynSentDropSpec.rxs_process_filter_snoc_np hne] at hs
    exact hs

/-- An arrival that is not processed acknowledges nothing and is no duplicate ACK. -/
theorem not_ack_of_np {a : Agreed} {tr : List (Entry Msg)} {x : Rx} (hne : x.d.action ≠ .process) :
    acksNew a (proj tr) x = false ∧ isDuplicateAck a (proj tr) x = false ∧
      isSackDupAck a tr x = false := by
  refine ⟨?_, ?_, ?_⟩
  · unfold acksNew
    rw [TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne,
      TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  · simp [isDuplicateAck, TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  · simp [isSackDupAck, TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]

/-- An arrival that is not processed keeps the log free of counted duplicates. -/
theorem noDups_snoc_np {a : Agreed} {tr : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (hne : x.d.action ≠ .process) (h : TcpLayerTopRowRecovery.NoDups a tr) :
    TcpLayerTopRowRecovery.NoDups a (tr ++ [.received x m]) :=
  TcpLayerTopRowRecovery.noDups_snoc_received (fun _ => ⟨h, (not_ack_of_np hne).2.1⟩)
    (not_ack_of_np hne).2.2

/-- An arrival that is not processed keeps Limited Transmit open. -/
theorem ltOpen_snoc_np {a : Agreed} {tr : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (hne : x.d.action ≠ .process) (h : TcpLayerTopRowRecovery.LtOpen a tr) :
    TcpLayerTopRowRecovery.LtOpen a (tr ++ [.received x m]) := by
  obtain ⟨noAck, noDup, noSack⟩ := not_ack_of_np (a := a) (tr := tr) hne
  have recovery : inRecovery a (tr ++ [.received x m]) = inRecovery a tr := by
    unfold inRecovery
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    simp [noAck]
  have sack : sackAgreed (proj (tr ++ [.received x m])) = sackAgreed (proj tr) := by
    rw [TcpLayerTopRowRecovery.proj_snoc_received]
    unfold sackAgreed
    rw [TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx,
      TcpLayerTopHandshakeSynSentDropSpec.peerSyn_snoc_np hne]
  refine ⟨(TcpLayerTopRowRecovery.limitedTransmitAllowed_congr recovery
    (by simp [dupAcks_snoc_received, noAck, noDup])
    (TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process a tr x m hne) sack
    (by simp [TcpLayerTopRowRecovery.newSackInfo_snoc_received, noDup, noSack])).trans h.1, ?_⟩
  rw [fastRetransmitRecord_snoc_received]
  simp [entersFastRecovery, noDup]

/-- The log side of `LtCredit` across an arrival that is not processed. -/
theorem ltLogKept_snoc_np {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (hne : x.d.action ≠ .process) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.received x m]) :
    TcpLayerTopRowIwCount.LtLogKept inc inc' := by
  intro e
  change established inc'.agreed (proj (entries inc'.log)) = true at e
  rw [agreed, log, TcpLayerTopRowRecovery.proj_snoc_received,
    TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at e
  refine ⟨e, fun h => ?_⟩
  rw [agreed, log]
  exact ltOpen_snoc_np hne h

/-! ## A row with nothing outstanding -/

/-- Established after silent entries was established before them. -/
theorem est_of_append_silent {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, TcpLayerTopRowRecovery.Silent e)
    (h : established inc'.agreed inc'.proto = true) : established inc.agreed inc.proto = true := by
  change established inc'.agreed (proj (entries inc'.log)) = true at h
  rw [agreed, log, TcpLayerTopRowRecovery.append_of_snoc _
    (fun tr => established inc.agreed (proj tr))
    (fun tr e q => TcpLayerTopRowRecovery.established_snoc_silent _ tr e q) _ es silent] at h
  exact h

/-- With nothing outstanding no duplicate ACK is counted (`DupIdle`), so the log allows no
Limited Transmit send and the row holds no credit. -/
theorem credit_zero_of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (lt : TcpLayerTopRowIwCount.LtCredit row inc) (dup : TcpLayerTopRowRecovery.DupIdle row inc)
    (four : HasFourTuple row.state) (ntw : row.state ≠ .TimeWait) (idle : row.send.una = row.send.max)
    (est : established inc.agreed inc.proto = true) :
    row.send_cold.limited_credit = 0#u8 := by
  by_contra c
  have allowed := (lt four ntw est c).1
  rw [(dup four idle).not_allowed] at allowed
  cases allowed

/-- `LtCredit` after a step from a row with nothing outstanding that keeps the credit. -/
theorem ltCredit_of_idle {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (lt : TcpLayerTopRowIwCount.LtCredit row inc) (dup : TcpLayerTopRowRecovery.DupIdle row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (idle : row.send.una = row.send.max)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (est : established inc'.agreed inc'.proto = true → established inc.agreed inc.proto = true)
    (ntw : row'.state ≠ .TimeWait → row.state ≠ .TimeWait := by iw_ntw) :
    TcpLayerTopRowIwCount.LtCredit row' inc' := fun f t e c =>
  absurd (credit.trans (credit_zero_of_idle lt dup (four f) (ntw t) idle (est e))) c

theorem silent_timer (t : Nat) : TcpLayerTopRowRecovery.Silent (Entry.timerExpired (Message := Msg) t) :=
  Or.inl rfl

theorem silent_singleton {e : Entry Msg} (s : TcpLayerTopRowRecovery.Silent e) :
    ∀ x ∈ [e], TcpLayerTopRowRecovery.Silent x := fun x hx => by
  rw [List.mem_singleton] at hx; subst hx; exact s

/-! ## Row parts kept, from a step's equations -/

/-- A row part `IwCount` reads is kept: by the equations given. -/
syntax "iw_eq" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| iw_eq [$hs,*]) =>
    `(tactic| first
      | rfl
      | assumption
      | (simp only [$hs,*]; done)
      | (simp only [conn.Conn.send, conn.Conn.state, conn.Conn.congestion, conn.Conn.send_cold,
          conn.Conn.cold_mask, $hs,*]; done))

/-- `HasFourTuple row'.state → HasFourTuple row.state`, by the equations given. -/
syntax "iw_four_by" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| iw_four_by [$hs,*]) =>
    `(tactic| first
      | exact id
      | assumption
      | (intro f; simp only [$hs,*] at f; exact f)
      | (intro f; simp only [conn.Conn.state, $hs,*] at f ⊢; exact f)
      | (intro _; simp only [$hs,*]; trivial))

/-- `row'.state ≠ .TimeWait → row.state ≠ .TimeWait`, by the equations given. -/
syntax "iw_ntw_by" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| iw_ntw_by [$hs,*]) =>
    `(tactic| first
      | exact id
      | assumption
      | (intro t e; apply t; simp only [$hs,*]; exact e)
      | (intro t e; apply t; simp only [conn.Conn.state, $hs,*] at e ⊢; exact e)
      | (intro t e; simp only [conn.Conn.state, $hs,*] at t; exact t e))

/-- `IwCount` of the new row from the old row's, every part it reads kept by the equations
given, and the log side. -/
syntax "iw_same " term:max " [" Lean.Parser.Tactic.simpLemma,* "] " term:max : tactic
macro_rules
  | `(tactic| iw_same $old [$hs,*] $log) =>
    `(tactic| exact TcpLayerTopRowIwCount.IwCount.of_same $old (by iw_four_by [$hs,*])
      (by iw_eq [$hs,*]) (by iw_eq [$hs,*]) (by iw_eq [$hs,*]) (by iw_eq [$hs,*])
      (by iw_eq [$hs,*]) (by iw_eq [$hs,*]) (by iw_eq [$hs,*]) (by iw_eq [$hs,*])
      (by iw_eq [$hs,*]) (by iw_eq [$hs,*]) $log (by iw_ntw_by [$hs,*]))

/-- `LtCredit` of the new row from the old row's: the credit kept by the equations given, and
the log side. -/
syntax "lt_same " term:max " [" Lean.Parser.Tactic.simpLemma,* "] " term:max : tactic
macro_rules
  | `(tactic| lt_same $old [$hs,*] $log) =>
    `(tactic| exact TcpLayerTopRowIwCount.LtCredit.of_same $old (by iw_four_by [$hs,*])
      (by iw_eq [$hs,*]) $log (by iw_ntw_by [$hs,*]))

end TcpLayerTopRowIwFrames
