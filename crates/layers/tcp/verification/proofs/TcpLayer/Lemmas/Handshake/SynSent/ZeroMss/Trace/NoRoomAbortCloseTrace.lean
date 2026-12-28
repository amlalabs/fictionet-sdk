import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Data.General.Go.React.Cong.NoPending
import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Trace.EndpointTraceUntimedAndNoPendingSnocReclaimOrNoRoomAbort

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentZeroMssTrace

/-- After `.received x m` (a SYN,ACK `synSentNoRoomAbort` names) and the reset
`.sent tx more`, the abort close `.wire (.closed t .abort)` and its `.aborted`
report end the incarnation with every untimed fact a closed record keeps. -/
theorem noRoomAbort_close_trace {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr0 : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore)
    (t : Nat)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr0 ++ [.received x m, .sent tx more]) reopened offer handed cookie)
    (hno : NoPendingEndpointObligations cfg a (tr0 ++ [.received x m, .sent tx more]) reopened (cookie := cookie))
    (ht : ∀ y ∈ tr0 ++ [.received x m, .sent tx more], y.time ≤ t)
    (hab : synSentNoRoomAbort net (cfgOf secret) a (proj tr0) x)
    (hne : ended (proj (tr0 ++ [.received x m, .sent tx more])) = false)
    (hnrst : awaitingRstClose (proj (tr0 ++ [.received x m, .sent tx more])) = false)
    (hphase : phase a (proj (tr0 ++ [.received x m, .sent tx more])) = .synSent)
    (hnla : lastAck a (proj (tr0 ++ [.received x m, .sent tx more])) = false)
    (hntw : timeWait a (proj (tr0 ++ [.received x m, .sent tx more])) = false) :
    let tr : List (Entry M) :=
      tr0 ++ [.received x m, .sent tx more, .wire (.closed t .abort), .report t .aborted]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie ∧
    NoPendingEndpointObligations cfg a tr reopened (cookie := cookie) ∧
    ended (proj tr) = true ∧
    owedReplies a (proj tr) = [] ∧
    pendingAbort a (proj tr) = false ∧
    RetransmittedOnExpiry a tr ∧
    ActiveOpenSentOk net a tr := by
  intro tr
  let trB : List (Entry M) := tr0 ++ [.received x m, .sent tx more]
  let trC : List (Entry M) := trB ++ [.wire (.closed t .abort)]
  have hshape : tr = trC ++ [.report t .aborted] := by simp [tr, trC, trB]
  have hlenB : trB.length = tr0.length + 2 := by simp [trB]
  have habort_false : abortMayRst a (proj trB) = false := by
    show abortMayRst a (proj (tr0 ++ [.received x m, .sent tx more])) = false
    unfold abortMayRst synced
    simp [hphase]
  have hvalidC : ValidTraceUntimed cfgOf secret net tolPpm a (proj trC) := by
    rw [proj_snoc_closed]
    exact TcpLayerTopHandshakeIcmpTrace.validTraceUntimed_snoc_closed_abort cfgOf secret net tolPpm
      a (proj trB) t htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst
      (fun h => by rw [habort_false] at h; cases h)
      (fun ⟨h, _⟩ => by rw [hnla] at h; cases h)
      (fun ⟨h, _⟩ => by rw [hntw] at h; cases h)
  have hjB : trB[tr0.length]? = some (.received x m) := by simp [trB]
  have hresp : inResponse trC tr0.length trB.length = true := by
    rw [hlenB]
    unfold inResponse
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true]
    refine ⟨by omega, fun j hj => ?_⟩
    by_cases hle : j ≤ tr0.length
    · exact Or.inl hle
    · have hjeq : j = tr0.length + 1 := by omega
      subst hjeq
      right
      simp [trC, trB, Entry.input]
  obtain ⟨htrC, hnoC⟩ := endpointTraceUntimed_and_noPending_snoc_reclaim_or_noRoomAbort cfgOf
    secret net tolPpm cfg a trB reopened t (.wire (.closed t .abort)) (Or.inr rfl) htr hno ht
    hvalidC (fun _ => ⟨tr0.length, by omega, ⟨x, m, hjB, hresp, by
        simpa [trB] using hab⟩,
      fun i t0 ie hi hget => by
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        have hcases : i = tr0.length + 1 := by simp [trB] at hlt; omega
        subst hcases
        simp [trB] at hget⟩)
  have hendC : ended (proj trC) = true := by rw [proj_snoc_closed]; exact ended_snoc_closed _ _ _
  have hprojTr : proj tr = proj trC := by
    rw [hshape]; exact TcpLayerTopCloseUserRfc.proj_snoc_report trC t .aborted
  have hlenC : trC.length = tr0.length + 3 := by simp [trC, trB]
  have hidx : ∀ (e : Entry M) i, trC[i]? = some e →
      (∀ y m', e ≠ .received y m') → (∀ y m', e ≠ .sent y m') → (∀ t' c, e ≠ .wire (.closed t' c)) →
      i < tr0.length := by
    intro e i hget hr hs hc
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    by_contra hge
    have hcases : i = tr0.length ∨ i = tr0.length + 1 ∨ i = tr0.length + 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [trC, trB] at hget <;> subst hget
    · exact hr _ _ rfl
    · exact hs _ _ rfl
    · exact hc _ _ rfl
  have htrTr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie := by
    rw [hshape]
    refine TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
      (Or.inr (Or.inr ⟨t, .aborted, rfl⟩)) htrC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [trC, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact ht y hy
      · exact Nat.le_refl _
    · intro i hi
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      refine ⟨fun y m' hget => by simp [trC, trB] at hget, fun t' c hget hc => ?_⟩
      simp [trC, trB] at hget
      obtain ⟨-, rfl⟩ := hget
      rcases hc with hc | hc | hc <;> cases hc
    · intro i t' ic hi hget
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      simp [trC, trB] at hget
    · intro i t' hi hget
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      simp [trC, trB] at hget
    · intro i t' hi hget
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      rcases hget with ⟨hget, -⟩ | ⟨hget, -⟩ <;> simp [trC, trB] at hget
    · intro i t' hget _ _
      have := hidx _ i hget (by intro _ _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ h; cases h)
      rw [hlenC]; omega
    · intro i t' hget _
      have : i < tr0.length := by
        rcases hget with hget | hget <;>
          exact hidx _ i hget (by intro _ _ h; cases h) (by intro _ _ h; cases h)
            (by intro _ _ h; cases h)
      rw [hlenC]; omega
    · intro i t' hi hget
      rw [hlenC] at hi
      have hieq : i = tr0.length + 2 := by omega
      subst hieq
      simp [trC, trB] at hget
    · intro t' r h; cases h
    · intro t' c h; cases h
    · intro t' c h; cases h
    · intro t' c h; cases h
    · intro t' c h; cases h
    · intro t' v6 typ code h; cases h
    · intro t' r h
      obtain ⟨-, rfl⟩ := Entry.report.inj h
      refine Or.inr (Or.inl ⟨trB.length, t, ?_, by simp [trC, trB]⟩)
      rw [show trC.length = trB.length + 1 by simp [trC]]
      exact inResponse_next _ _
  have hnoTr : NoPendingEndpointObligations cfg a tr reopened cookie := by
    rw [hshape]
    exact TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction hnoC rfl
  have hend : ended (proj tr) = true := by rw [hprojTr]; exact hendC
  refine ⟨htrTr, hnoTr, hend, ?_, ?_, fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩
  · rw [hprojTr, proj_snoc_closed]; exact owedReplies_snoc_closed _ _ _ _
  · rw [hprojTr, proj_snoc_closed]; exact pendingAbort_snoc_closed _ _ _ _

#print axioms noRoomAbort_close_trace

end TcpLayerTopHandshakeSynSentZeroMssTrace
