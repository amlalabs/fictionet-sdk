import TcpLayer.Lemmas.Advice.LogKept
import TcpLayer.Lemmas.Advice.Advised
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished

/-! # A row's match across a negative-advice entry

`advised row` is the row with its negative advice owed (`negative_advice_owed`), which no field
of `RowMatchesInc` reads. `rmi_snoc_advice`: a row of a log not yet synchronized
(`established = false`), outside LISTEN and past its start, that matches its log, matches it
with the advice entry appended, its advice owed. The frame (`rowMatchesInc_frame_extendLast`)
keeps every field but the congestion, CUBIC, ECN and LISTEN-log ones, proved here.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Obs Part)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAdviceEntry

/-- The advice flag is the only field `advised` changes, and no part read by the match. -/
theorem advised_parts {B E : Type} (row : conn.Conn B E) (p : Part) : p.Same row (advised row) := by
  cases p <;> simp [TcpLayerTopFrame.Part.Same, advised, TcpLayerUser.connSynTimestampOffer]

/-- The same parts, read from the advised row back to the row. -/
theorem advised_parts_symm {B E : Type} (row : conn.Conn B E) (p : Part) :
    p.Same (advised row) row := by
  cases p <;> simp [TcpLayerTopFrame.Part.Same, advised, TcpLayerUser.connSynTimestampOffer]

theorem reducedThisWindow_snoc (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    reducedThisWindow a (tr ++ [.negativeAdvice t]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [TcpLayerTopDataRfcTick.lastReductionOffset_snoc_negativeAdvice,
    TcpLayerTopDataRfcTick.sentNew_snoc_timerOrAdvice a tr _ (isTimerOrAdvice t), proj_snoc]

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- **The match across a negative-advice entry**, the row's advice owed. -/
theorem rmi_snoc_advice {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat}
    {pair : Lookup.Pair AddressesRoutes.Address}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (bounds : HasFourTuple row.state → TcpLayerTopFrame.RowBounds row)
    (notListen : row.state ≠ .Listen)
    (started : phase inc.agreed inc.proto ≠ .start)
    (hnest : established inc.agreed inc.proto = false)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.negativeAdvice t]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    RowMatchesInc deviceMtu lwB lwE (l ++ [.negativeAdvice nm pair t]) nm (advised row)
      { inc with own := inc.own ++ [.entry (.negativeAdvice t)] } := by
  set inc' := TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.negativeAdvice t)] with hinc'_def
  have htr' : entries inc'.log = entries inc.log ++ [.negativeAdvice t] := by
    rw [hinc'_def, TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproto' : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = inc.proto
    rw [htr', proj_snoc]; rfl
  have kept := advice_log_kept (deviceMtu := deviceMtu) nm l inc t pair started obligations
  refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hrm bounds []
    (fun p _ => advised_parts row p) adviceKept kept ?_
  frame_rest
  case listen_sync => exact fun hlis => absurd hlis notListen
  case cong_sync =>
    intro _ hest
    change established inc.agreed inc'.proto = true at hest
    rw [hproto', hnest] at hest
    cases hest
  case cubic_sync =>
    intro four notTimeWait active
    have old := (hrm.cubic_sync four notTimeWait active).1
    rw [hnest] at old
    cases old
  case ecn_sync =>
    intro four
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hrm.ecn_sync four
    have hlro : lastReductionOffset inc'.agreed (entries inc'.log) =
        lastReductionOffset inc.agreed (entries inc.log) := by
      rw [htr', TcpLayerTopDataRfcTick.lastReductionOffset_snoc_negativeAdvice]; rfl
    have hsn : sentNew inc'.agreed (entries inc'.log) = sentNew inc.agreed (entries inc.log) := by
      rw [htr', TcpLayerTopDataRfcTick.sentNew_snoc_timerOrAdvice _ _ _ (isTimerOrAdvice t)]; rfl
    have hred : reducedThisWindow inc'.agreed (entries inc'.log) =
        reducedThisWindow inc.agreed (entries inc.log) := by
      rw [htr', reducedThisWindow_snoc]; rfl
    refine ⟨by rw [hproto']; exact e1, by rw [hproto']; exact e2, by rw [hproto']; exact e3,
      by rw [hproto']; exact e4, by rw [hproto']; exact e5, by rw [hproto']; exact e6,
      fun hr => by rw [hred]; exact e7 hr, ?_,
      fun hr => by rw [hlro, hsn, hproto']; exact e9 hr, e10,
      fun hg off hoff => by rw [hsn]; exact e11 hg off (by rw [← hlro]; exact hoff)⟩
    intro notTimeWait
    dsimp only
    intro i x m hi hproc hece hmay hredi c hc hcw hno
    have hi' : (entries inc.log ++ [Entry.negativeAdvice t])[i]? = some (.received x m) := by
      rw [← htr']; exact hi
    have hlt := lt_of_snoc_ne hi' (by intro h0; cases h0)
    have hi0 : (entries inc.log)[i]? = some (.received x m) := by
      rw [List.getElem?_append_left hlt] at hi'; exact hi'
    have htake : (entries inc'.log).take i = (entries inc.log).take i := by
      rw [htr', List.take_append_of_le_length (Nat.le_of_lt hlt)]
    rw [htake] at hmay hredi hc
    have hrto : rtoAtReaction tcpEndpointConfig.rto inc'.agreed (entries inc'.log) i =
        rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i := by
      rw [htr']
      exact TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ inc.agreed _ _ [] rfl hlt
    rw [hrto]
    refine e8 notTimeWait i x m hi0 hproc hece hmay hredi c hc hcw ?_
    intro j hij hjl e' hj
    exact hno j hij (by rw [htr']; simp; omega) e'
      (by rw [htr', List.getElem?_append_left hjl]; exact hj)

#print axioms rmi_snoc_advice

end TcpLayerTopAdviceEntry
