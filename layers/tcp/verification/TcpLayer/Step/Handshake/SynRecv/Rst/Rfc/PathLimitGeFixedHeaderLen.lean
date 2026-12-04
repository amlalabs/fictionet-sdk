import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstRfc

theorem rstLen_none (tsval : UInt32 := 0) : rstLen none (tsval := tsval) = fixedHeaderLen := by
  simp [rstLen, rstOpts, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, fixedHeaderLen]

theorem replyRstTx_bytes_length (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) :
    (replyRstTx net sIn t stamp held (tsval := tsval)).bytes.length = rstLen stamp (tsval := tsval) := by
  simp [replyRstTx, WireRoundTrip.encode, WireRoundTrip.headerBytes_length, replyRstBase, rstLen]

/-- The reset's option lists: no MSS, Window Scale, SACK or SACK-Permitted,
and at most the one Timestamps option `<tsval, e>`. -/
theorem replyRstTx_opts (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (tsval : UInt32 := 0) :
    let s := (replyRstTx net sIn t stamp held (tsval := tsval)).seg
    s.mssValues = [] ∧ s.wsValues = [] ∧ s.sackValues = [] ∧ s.hasSackPermitted = false ∧
    (∀ q ∈ s.tsValues, q.1 = tsval) := by
  cases stamp <;>
    simp [replyRstTx, WireRoundTrip.sent, replyRstBase, rstOpts, Segment.mssValues,
      Segment.wsValues, Segment.sackValues, Segment.hasSackPermitted, Segment.tsValues]

section snoc

variable (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool)

/-! ## What the reset changes in the protocol log -/

theorem sndState_snoc_replyRst (a : Agreed) (p : List Event) (tsval : UInt32 := 0) :
    sndState a (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = sndState a p := by
  have hrst := (replyRstTx_flags net sIn t stamp held (tsval := tsval)).1
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, sndStep, hrst, Bool.true_or, ↓reduceIte]

theorem owedStep_sent_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (hpre : ∀ o, Reply.rst o ∉ pre) (hack : sIn.header.flags.ack = true) (tsval : UInt32 := 0) :
    owedStep a (pre ++ .rst sIn :: rest) (p, .sent (replyRstTx net sIn t stamp held (tsval := tsval))) =
      pre ++ rest := by
  rw [← rstTx_of_ack net sIn t stamp held (tsval := tsval) hack]
  exact owedStep_sent_rstTx net sIn t stamp held (tsval := tsval) a p pre rest hpre

theorem owedReplies_snoc_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (howed : owedReplies a p = pre ++ .rst sIn :: rest) (hpre : ∀ o, Reply.rst o ∉ pre)
    (hack : sIn.header.flags.ack = true) (tsval : UInt32 := 0) :
    owedReplies a (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = pre ++ rest := by
  rw [← rstTx_of_ack net sIn t stamp held (tsval := tsval) hack]
  exact owedReplies_snoc_rstTx net sIn t stamp held (tsval := tsval) a p pre rest howed hpre

theorem pendingAbort_snoc_replyRst (a : Agreed) (p : List Event) (pre rest : List Reply)
    (howed : owedReplies a p = pre ++ .rst sIn :: rest) (hack : sIn.header.flags.ack = true) (tsval : UInt32 := 0) :
    pendingAbort a (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = false := by
  rw [← rstTx_of_ack net sIn t stamp held (tsval := tsval) hack]
  exact pendingAbort_snoc_rstTx net sIn t stamp held (tsval := tsval) a p pre rest howed

theorem ended_snoc_replyRst (p : List Event) (hne : ended p = false)
    (hnrst : awaitingRstClose p = false) (tsval : UInt32 := 0) :
    ended (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = false := by
  have h : ended (p ++ [.sent (replyRstTx net sIn t stamp held (tsval := tsval))]) = (ended p || awaitingRstClose p) := by
    unfold ended
    rw [withPrefix_snoc, List.any_append]
    simp
  rw [h, hne, hnrst]; rfl

end snoc

/-! ## `ValidTraceUntimed` across the reset -/

private theorem mem_withPrefixAux_of_mem (e : Event) :
    ∀ (xs acc : List Event), e ∈ xs → ∃ pre, (pre, e) ∈ withPrefixAux acc xs
  | [], _, h => by cases h
  | x :: xs, acc, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | hxs
    · exact ⟨acc, List.mem_cons_self ..⟩
    · obtain ⟨pre, hpre⟩ := mem_withPrefixAux_of_mem e xs (acc ++ [x]) hxs
      exact ⟨pre, List.mem_cons_of_mem _ hpre⟩

theorem pathLimit_ge_fixedHeaderLen (net : Network) (cfg : LocalConfig) (a : Agreed)
    (p : List Event) (hPl1 : fixedHeaderLen ≤ cfg.initialPathLimit)
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) :
    fixedHeaderLen ≤ pathLimit cfg p := by
  unfold pathLimit
  suffices ∀ (xs : List Event) (acc : Nat), fixedHeaderLen ≤ acc →
      (∀ e ∈ xs, (∀ t n, e = .pathMtuReduced t n → fixedHeaderLen ≤ n) ∧
                 (∀ t n, e = .pathMtuConfirmed t n → fixedHeaderLen ≤ n)) →
      fixedHeaderLen ≤ xs.foldl (fun limit e =>
        match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min cfg.initialPathLimit n
        | _ => limit) acc by
    refine this p cfg.initialPathLimit hPl1 (fun e he => ?_)
    obtain ⟨pre, hmem⟩ := mem_withPrefixAux_of_mem e p [] he
    have hok := (hEvs (pre, e) hmem).2.2.2.2.2.2
    exact ⟨fun t n h => by rw [h] at hok; exact hok.1,
      fun t n h => by rw [h] at hok; exact hok.1⟩
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons e rest ih =>
    intro acc hacc hmem
    simp only [List.foldl_cons]
    have he := hmem e (List.mem_cons_self ..)
    have hr : ∀ e' ∈ rest, (∀ t n, e' = .pathMtuReduced t n → fixedHeaderLen ≤ n) ∧
        (∀ t n, e' = .pathMtuConfirmed t n → fixedHeaderLen ≤ n) :=
      fun e' h => hmem e' (List.mem_cons_of_mem _ h)
    cases e with
    | pathMtuReduced t n => exact ih (min acc n) (Nat.le_min.mpr ⟨hacc, he.1 t n rfl⟩) hr
    | pathMtuConfirmed t n =>
      exact ih (min cfg.initialPathLimit n) (Nat.le_min.mpr ⟨hPl1, he.2 t n rfl⟩) hr
    | _ => exact ih acc hacc hr

end TcpLayerTopHandshakeSynRecvRstRfc
