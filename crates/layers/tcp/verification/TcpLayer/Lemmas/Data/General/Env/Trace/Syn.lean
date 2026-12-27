import TcpProtoSpec.Replies
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard

/-! # A synchronized log has our SYN in it (`TcpLayerTopDataGeneralEnvTraceSyn`)

`ourSyns_ne_nil_of_synchronized`: in a log that meets `ValidTraceUntimed` and
has not ended, phase SYNCHRONIZED means this side has sent a SYN.

ESTABLISHED needs our SYN acknowledged, so the case to rule out is the other
way into SYNCHRONIZED: the peer's SYN processed and our FIN sent, with no SYN
of ours. In such a log every reply owed before the peer's SYN is a reset
(LISTEN answers only with resets, §3.10.7.2), and from the peer's SYN on the
first owed reply that is not a reset is the <SYN,ACK> (`owed_inv`). A segment
that is not a reset must be the oldest owed reply (`SendRules`), so it can be
neither while any reply is owed (`nonRst_send_absurd`); and with none owed,
before the peer's SYN, a segment without SYN needs a synchronized state.

`agreedOk_of_valid`: a nonempty valid log allows its agreed values.

`agreed_shifts_and_tsOk_of_settled`: when `handshakeSeen = true` and
`crossingSyns = true → crossingOptionsSettled = true`, `rcvShiftNow = a.rcvShift`,
`sndShiftNow = a.sndShift`, and `tsOkNow = a.tsOk`.
-/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralEnvTraceSyn

private theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  suffices ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] from
    by simpa [withPrefix] using this [] p
  intro acc xs
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons u v ih => simp only [List.cons_append, withPrefixAux]; rw [ih (acc ++ [u])]; simp [List.append_assoc]

private theorem withPrefix_take_snoc_ev (p : List Event) (k : Nat) (e : Event)
    (hk : p[k]? = some e) : (p.take k, e) ∈ withPrefix p := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ withPrefixAux acc xs from
    this [] p k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [withPrefixAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [a]) j' hj

private theorem owedReplies_snoc (a : Agreed) (p : List Event) (e : Event) :
    owedReplies a (p ++ [e]) = owedStep a (owedReplies a p) (p, e) := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem peerSyn_snoc_nonRx (p : List Event) (e : Event) (h : ∀ r, e ≠ .received r) :
    peerSyn (p ++ [e]) = peerSyn p := by
  cases e with
  | received r => exact absurd rfl (h r)
  | _ => unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]

private theorem ourSyns_take_nil {p : List Event} (h : ourSyns p = []) (k : Nat) :
    ourSyns (p.take k) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro s hs
  have : s ∈ ourSyns p := by
    rw [← List.take_append_drop k p]
    unfold ourSyns txs
    rw [List.filterMap_append, List.map_append, List.filter_append]
    exact List.mem_append_left _ hs
  rw [h] at this; cases this

private theorem sndState_init_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : sndState a p = SndState.init := by
  have hno_syn : ∀ pe ∈ withPrefix p, ∀ t, pe.2 = Event.sent t → t.seg.isSyn = false := by
    intro pe hpe t hsent
    have hmem_p : pe.2 ∈ p := by
      suffices ∀ acc xs, ∀ q ∈ withPrefixAux acc xs, q.2 ∈ xs from this [] p pe hpe
      intro acc xs
      induction xs generalizing acc with
      | nil => intro _ h0; cases h0
      | cons z zs ih =>
        intro q hq
        simp only [withPrefixAux, List.mem_cons] at hq
        rcases hq with rfl | hr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih (acc ++ [z]) q hr)
    rw [hsent] at hmem_p
    cases hsyn : t.seg.isSyn with
    | false => rfl
    | true =>
      have htx : t ∈ txs p := List.mem_filterMap.mpr ⟨.sent t, hmem_p, rfl⟩
      have hmem_syn : t.seg ∈ ourSyns p :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, htx, rfl⟩, hsyn⟩
      rw [h] at hmem_syn; cases hmem_syn
  unfold sndState
  suffices ∀ qs : List (List Event × Event),
      (∀ pe ∈ qs, ∀ t, pe.2 = Event.sent t → t.seg.isSyn = false) →
      qs.foldl (sndStep a) SndState.init = SndState.init from this (withPrefix p) hno_syn
  intro qs hqs
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.foldl_cons]
    have hstep : sndStep a SndState.init q = SndState.init := by
      unfold sndStep
      cases hq2 : q.2 with
      | sent t =>
        have hns := hqs q (List.mem_cons_self ..) t hq2
        by_cases hguard : (t.seg.header.flags.rst || keepAliveForm SndState.init t.seg) = true
        · simp [hguard]
        · simp [hguard, SndState.init, hns]
      | received r => simp [SndState.init]
      | _ => rfl
    rw [hstep]
    exact ih (fun pe hpe => hqs pe (List.mem_cons_of_mem _ hpe))

/-! ## The first owed reply that is not a reset -/

private def headNonRst : List Reply → Option Reply
  | [] => none
  | .rst _ :: rest => headNonRst rest
  | r :: _ => some r

private theorem headNonRst_append_none {o : List Reply} (l : List Reply) (h : headNonRst o = none) :
    headNonRst (o ++ l) = headNonRst l := by
  induction o with
  | nil => rfl
  | cons r rest ih =>
    cases r with
    | rst x => simp only [headNonRst, List.cons_append] at h ⊢; exact ih h
    | _ => simp [headNonRst] at h

private theorem headNonRst_append_some {o : List Reply} {x : Reply} (l : List Reply)
    (h : headNonRst o = some x) : headNonRst (o ++ l) = some x := by
  induction o with
  | nil => simp [headNonRst] at h
  | cons r rest ih =>
    cases r with
    | rst y => simp only [headNonRst, List.cons_append] at h ⊢; exact ih h
    | _ => simpa [headNonRst] using h

/-- Answering an owed reset leaves the first owed reply that is not a reset. -/
private theorem headNonRst_removeAnsweredRst (s : Segment) :
    ∀ (o o' : List Reply), removeAnsweredRst s o = some o' → headNonRst o' = headNonRst o
  | [], _, h => by simp [removeAnsweredRst] at h
  | .rst orig :: rest, o', h => by
    unfold removeAnsweredRst at h
    split at h
    · cases h; rfl
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      exact headNonRst_removeAnsweredRst s rest r' hr'
  | .ack _ :: rest, _, h => by
    simp only [removeAnsweredRst] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .ackData :: rest, _, h => by
    simp only [removeAnsweredRst] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .synAck :: rest, _, h => by
    simp only [removeAnsweredRst] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

/-- An owed reset that a segment answers is found. -/
private theorem removeAnsweredRst_isSome (s : Segment) : ∀ o : List Reply,
    (o.any fun q => match q with
      | .rst orig => decide (RstFormOk orig s)
      | _ => false) = true →
    (removeAnsweredRst s o).isSome = true
  | [], h => by simp at h
  | .rst orig :: rest, h => by
    unfold removeAnsweredRst
    by_cases hf : RstFormOk orig s
    · simp [hf]
    · simp only [hf, ↓reduceIte, Option.isSome_map]
      exact removeAnsweredRst_isSome s rest (by simpa [hf] using h)
  | .ack _ :: rest, h => by
    simp only [removeAnsweredRst, Option.isSome_map]
    exact removeAnsweredRst_isSome s rest (by simpa using h)
  | .ackData :: rest, h => by
    simp only [removeAnsweredRst, Option.isSome_map]
    exact removeAnsweredRst_isSome s rest (by simpa using h)
  | .synAck :: rest, h => by
    simp only [removeAnsweredRst, Option.isSome_map]
    exact removeAnsweredRst_isSome s rest (by simpa using h)

/-- A segment that is neither a reset nor a SYN cannot be sent while replies
are owed whose first non-reset one, if any, is the <SYN,ACK>. -/
private theorem nonRst_send_absurd {net : Network} {cfg : LocalConfig} {a : Agreed}
    {q : List Event} {tx : Tx}
    (noSyn : ourSyns q = []) (hrules : SendRules net cfg a q tx) (hrst : tx.seg.header.flags.rst = false)
    (hsyn : tx.seg.header.flags.syn = false)
    (hh : headNonRst (owedReplies a q) = some .synAck ∨ headNonRst (owedReplies a q) = none)
    (hne : owedReplies a q ≠ []) : False := by
  have howed := hrules.2.2.1
  cases ho : owedReplies a q with
  | nil => exact hne ho
  | cons r0 rest =>
    rw [ho] at howed hh
    rcases howed with hrep | ⟨hr, -⟩ | ⟨hr, -⟩ | retry
    · cases r0 with
      | rst o =>
        unfold ReplyOk RstFormOk at hrep
        have := hrep.2.2.2.1; rw [hrst] at this; cases this
      | synAck =>
        unfold ReplyOk at hrep
        have := hrep.1; rw [hsyn] at this; cases this
      | ack m => simp [headNonRst] at hh
      | ackData => simp [headNonRst] at hh
    · simp [hrst] at hr
    · simp [hrst] at hr
    · have prior := (Replies.retryAckForm_cons.mp retry).2.2.1
      simp [noSyn] at prior

/-- In a valid log without a SYN of ours that has not ended, every reply
owed before the peer's SYN is a reset, and after it the first one that is
not a reset is the <SYN,ACK>. -/
private theorem owed_inv {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hne : ended p = false) (hnil : ourSyns p = []) :
    ∀ n < p.length, headNonRst (owedReplies a (p.take n)) =
      if (peerSyn (p.take n)).isSome then some .synAck else none := by
  have hEvs := hvu.2.2.2.2.2.2.2.2.2.2
  have hnosyn : ∀ tx, Event.sent tx ∈ p → tx.seg.header.flags.syn = false := by
    intro tx htx
    cases h : tx.seg.header.flags.syn with
    | false => rfl
    | true =>
      have : tx.seg ∈ ourSyns p :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tx, List.mem_filterMap.mpr ⟨_, htx, rfl⟩, rfl⟩, h⟩
      rw [hnil] at this; cases this
  intro n
  induction n with
  | zero => intro _; simp [owedReplies, withPrefix, withPrefixAux, peerSyn, rxs, headNonRst]
  | succ n ih =>
    intro hnlt
    have hlt_n : n < p.length := by omega
    obtain ⟨en, hen⟩ : ∃ en, p[n]? = some en := ⟨p[n]'hlt_n, List.getElem?_eq_getElem hlt_n⟩
    have htk : p.take (n + 1) = p.take n ++ [en] := by
      rw [List.take_add_one, hen, Option.toList_some]
    have hevOk := hEvs (p.take n, en) (withPrefix_take_snoc_ev p n en hen)
    obtain ⟨e_next, hnext⟩ : ∃ e_next, p[n + 1]? = some e_next :=
      ⟨p[n + 1]'hnlt, List.getElem?_eq_getElem hnlt⟩
    have hevNext := hEvs (p.take (n + 1), e_next) (withPrefix_take_snoc_ev p (n + 1) e_next hnext)
    -- The next entry exists, so this prefix is not ended, awaits no reset and owes no deletion.
    have hne_succ : ended (p.take (n + 1)) = false := hevNext.2.1
    have hno_aw_succ : awaitingRstClose (p.take (n + 1)) = false := by
      cases haw : awaitingRstClose (p.take (n + 1)) with
      | false => rfl
      | true =>
        exfalso
        have h1 := hevNext.2.2.1 haw
        have hend_t : ended p = true := by
          unfold ended
          apply List.any_eq_true.mpr
          refine ⟨(p.take (n + 1), e_next), withPrefix_take_snoc_ev p (n + 1) e_next hnext, ?_⟩
          cases e_next with
          | sent _ => exact haw
          | _ => simp at h1
        rw [hne] at hend_t; cases hend_t
    have hno_pab_succ : pendingAbort a (p.take (n + 1)) = false := by
      cases hpab : pendingAbort a (p.take (n + 1)) with
      | false => rfl
      | true =>
        exfalso
        have h1 := hevNext.2.2.2.1 hpab
        have hend_t : ended p = true := by
          unfold ended
          apply List.any_eq_true.mpr
          refine ⟨(p.take (n + 1), e_next), withPrefix_take_snoc_ev p (n + 1) e_next hnext, ?_⟩
          cases e_next with
          | closed _ _ => rfl
          | _ => simp at h1
        rw [hne] at hend_t; cases hend_t
    have hih := ih hlt_n
    rw [htk] at hne_succ hno_aw_succ hno_pab_succ ⊢
    rw [owedReplies_snoc]
    cases en with
    | received r =>
      have hact_ne_end : r.d.action ≠ .reset ∧ r.d.action ≠ .toListen ∧ r.d.action ≠ .reopen := by
        have h0 := hne_succ
        unfold ended at h0
        rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil] at h0
        simp only [Bool.or_eq_false_iff, Bool.or_false, beq_iff_eq] at h0
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [h] at h0
      have hact_ne_rstc : r.d.action ≠ .rstClose := by
        intro h
        have h0 := hno_aw_succ
        unfold awaitingRstClose lastRxTx at h0
        rw [List.filter_append] at h0
        simp [List.getLast?_append_of_ne_nil, h] at h0
      have hnot_clear :
          (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = false := by
        simp [hact_ne_end.1, hact_ne_end.2.1, hact_ne_end.2.2]
      have hnot_rc_b : (r.d.action == .rstClose) = false := beq_eq_false_iff_ne.mpr hact_ne_rstc
      have hrx : rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] := by
        simp [rxs, List.filterMap_append, Event.rx?]
      unfold owedStep
      simp only [hnot_clear, Bool.false_eq_true, ↓reduceIte]
      rw [settleOwed_of_ourSyns_nil r _ (ourSyns_take_nil hnil n)]
      cases hps : (peerSyn (p.take n)).isSome
      · -- Before the peer's SYN the phase is `start`: drop, reset, or process a SYN.
        rw [hps] at hih
        simp only [Bool.false_eq_true, ↓reduceIte] at hih
        have hps0 : peerSyn (p.take n) = none := by
          cases h : peerSyn (p.take n) with
          | none => rfl
          | some _ => rw [h] at hps; cases hps
        have hph : phase a (p.take n) = .start := by
          unfold phase established
          simp [hps0, ourSyns_take_nil hnil n]
        have hA := hevOk.recv_ok.action
        have hact3 : r.d.action = .dropSilent ∨ r.d.action = .replyRst ∨
            (r.d.action = .process ∧ r.seg.header.flags.syn = true) := by
          by_cases hdis : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
          · simp only [hdis, ↓reduceIte] at hA; exact Or.inl hA
          · simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hA
            unfold ActionOk at hA
            rw [hph] at hA
            simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hA
            split_ifs at hA <;>
              first
              | exact Or.inl hA
              | exact Or.inr (Or.inl hA)
              | rcases hA with process | ⟨_, reset⟩
                · exact Or.inr (Or.inr ⟨process, by assumption⟩)
                · exact Or.inr (Or.inl reset)
        unfold peerSyn at hps0
        rcases hact3 with h | h | ⟨h, hsyn⟩
        · have hdr : demandedReply a (p.take n) r = none := by unfold demandedReply; rw [h]
          have hq : peerSyn (p.take n ++ [.received r]) = none := by
            unfold peerSyn; rw [hrx, List.find?_append, hps0]; simp [h]
          rw [hdr, hq]
          exact hih
        · have hdr : demandedReply a (p.take n) r = some (.rst r.seg) := by
            unfold demandedReply; rw [h]
          have hq : peerSyn (p.take n ++ [.received r]) = none := by
            unfold peerSyn; rw [hrx, List.find?_append, hps0]; simp [h]
          rw [hdr, hq]
          simp only [hnot_rc_b, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
          rw [queueDemand_ordinary (by simp [h]), headNonRst_append_none _ hih]; rfl
        · have hdr : demandedReply a (p.take n) r = some .synAck := by
            unfold demandedReply; rw [h, hph]
          have hq : peerSyn (p.take n ++ [.received r]) = some r := by
            unfold peerSyn; rw [hrx, List.find?_append, hps0]; simp [h, hsyn, Segment.isSyn]
          rw [hdr, hq]
          simp only [hnot_rc_b, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
          rw [queueDemand_ordinary (by simp [h]), headNonRst_append_none _ hih]; rfl
      · -- After the peer's SYN, new owed replies go to the back.
        rw [hps] at hih
        simp only [↓reduceIte] at hih
        have hq : (peerSyn (p.take n ++ [.received r])).isSome = true := by
          obtain ⟨ps, h⟩ := Option.isSome_iff_exists.mp hps
          unfold peerSyn at h ⊢
          rw [hrx, List.find?_append, h]; rfl
        rw [hq]
        simp only [↓reduceIte]
        cases demandedReply a (p.take n) r with
        | none => exact hih
        | some dr =>
          simp only [hnot_rc_b, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨suffix, queue⟩ := queueDemand_append _ dr (r.d.action == .replyAck)
          rw [queue]
          exact headNonRst_append_some suffix hih
    | sent tx =>
      have hsyn : tx.seg.header.flags.syn = false := hnosyn tx (List.mem_of_getElem? hen)
      rw [peerSyn_snoc_nonRx _ _ (by intro r h; cases h)]
      have hrules := (hevOk.2.2.2.2.2.2).2.1
      unfold owedStep
      dsimp only
      cases hr : tx.seg.header.flags.rst
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases ho : owedReplies a (p.take n) with
        | nil => rw [ho] at hih; exact hih
        | cons r0 rest =>
          exfalso
          refine nonRst_send_absurd (ourSyns_take_nil hnil n) hrules hr hsyn ?_ (by rw [ho]; simp)
          rw [hih]; split <;> simp
      · simp only [eq_self_iff_true, ↓reduceIte]
        cases hrm : removeAnsweredRst tx.seg (owedReplies a (p.take n)) with
        | some o' => exact (headNonRst_removeAnsweredRst _ _ _ hrm).trans hih
        | none =>
          -- A reset that answers no owed reset is this side's own: an abort.
          exfalso
          have hpab : pendingAbort a (p.take n ++ [.sent tx]) = true := by
            unfold pendingAbort
            simp only [List.getLast?_concat, List.dropLast_concat, hr, Bool.true_and,
              Bool.not_eq_true']
            exact Bool.eq_false_iff.mpr fun h => by
              have := removeAnsweredRst_isSome tx.seg _ h
              rw [hrm] at this; cases this
          rw [hno_pab_succ] at hpab; cases hpab
    | closed t c =>
      exfalso
      unfold ended at hne_succ
      rw [withPrefix_snoc, List.any_append] at hne_succ
      simp at hne_succ
    | _ =>
      rw [peerSyn_snoc_nonRx _ _ (by intro r h; cases h)]
      exact hih

/-- A log in phase SYNCHRONIZED that meets `ValidTraceUntimed` and has not
ended has a SYN of this side in it. -/
theorem ourSyns_ne_nil_of_synchronized {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hne : ended p = false) (hph : phase a p = .synchronized) :
    ourSyns p ≠ [] := by
  intro hnil
  have hest : established a p = false := by
    unfold established
    rw [sndState_init_of_ourSyns_nil a p hnil]
    simp [SndState.init]
  -- Not established, so the peer's SYN was processed and our FIN sent.
  have hfs : (ourFinSeq p).isSome = true := by
    unfold phase at hph
    rw [hest, Bool.false_or] at hph
    by_contra hc
    rw [Bool.eq_false_iff.mpr hc, Bool.and_false] at hph
    simp only [Bool.false_eq_true, ↓reduceIte] at hph
    split at hph
    · cases hph
    · split at hph <;> cases hph
  obtain ⟨tx, hfind⟩ : ∃ tx, (txs p).find?
      (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) = some tx := by
    unfold ourFinSeq at hfs
    cases h : (txs p).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
    | none => rw [h] at hfs; cases hfs
    | some tx => exact ⟨tx, rfl⟩
  have hpr := List.find?_some hfind
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpr
  obtain ⟨hfin, hrst⟩ := hpr
  obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hfind)
  cases ev with
  | sent tx0 =>
    simp only [Event.tx?, Option.some.injEq] at heq
    subst heq
    have hsyn : tx0.seg.header.flags.syn = false := by
      cases h : tx0.seg.header.flags.syn with
      | false => rfl
      | true =>
        have : tx0.seg ∈ ourSyns p :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tx0, List.mem_filterMap.mpr ⟨_, hev, rfl⟩, rfl⟩, h⟩
        rw [hnil] at this; cases this
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hev
    have hk_lt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
    have hrules := (hvu.2.2.2.2.2.2.2.2.2.2 (p.take k, .sent tx0)
      (withPrefix_take_snoc_ev p k (.sent tx0) hk)).2.2.2.2.2.2.2.1
    have hinv := owed_inv hvu hne hnil k hk_lt
    by_cases hps0 : (peerSyn (p.take k)).isSome = true
    · -- The owed <SYN,ACK> comes first.
      simp only [hps0, ↓reduceIte] at hinv
      refine nonRst_send_absurd (ourSyns_take_nil hnil k) hrules hrst hsyn (Or.inl hinv) ?_
      intro ho; rw [ho] at hinv; simp [headNonRst] at hinv
    · -- Before the peer's SYN, a segment without SYN needs a synchronized state.
      obtain ⟨-, -, -, -, -, -, hnsyn, -⟩ := hrules
      have hsy := (hnsyn hsyn hrst).1
      have hps0' : peerSyn (p.take k) = none := by
        cases h : peerSyn (p.take k) with
        | none => rfl
        | some _ => rw [h] at hps0; exact absurd rfl hps0
      unfold synced phase established at hsy
      simp [hps0', ourSyns_take_nil hnil k] at hsy
  | _ => simp [Event.tx?] at heq

/-- A nonempty log that meets `ValidTraceUntimed` allows the agreed values:
`AgreedOk` of its last entry's `EventOk`. -/
theorem agreedOk_of_valid {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p) (hp : p ≠ []) :
    AgreedOk net.version (cfgOf secret).rcvShiftWanted p a := by
  induction p using List.reverseRecOn with
  | nil => exact absurd rfl hp
  | append_singleton pre last _ =>
    exact (hvu.2.2.2.2.2.2.2.2.2.2 (pre, last)
      (by rw [withPrefix_snoc]; exact List.mem_append_right _ (List.mem_singleton_self _))).1

/-- When `handshakeSeen = true` and any crossed handshake has settled its options,
`rcvShiftNow`, `sndShiftNow`, and `tsOkNow` equal the agreed `a.rcvShift`, `a.sndShift`, `a.tsOk`. -/
theorem agreed_shifts_and_tsOk_of_settled {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (hAg : AgreedOk v r p a) (hhs : handshakeSeen p = true)
    (hSet : crossingSyns p = true → crossingOptionsSettled p = true) :
    rcvShiftNow a p = a.rcvShift ∧ sndShiftNow a p = a.sndShift ∧ tsOkNow a p = a.tsOk := by
  have ⟨hws, hts⟩ := hAg.2 hhs
  cases hcs : crossingSyns p
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hws hts
    refine ⟨?_, ?_, ?_⟩
    · unfold rcvShiftNow
      rcases hws with ⟨⟨hr0, _⟩, _⟩ | ⟨_, ⟨ps, hps, sc, hsc, _⟩, hours⟩
      · rw [hr0]; split <;> rfl
      · have hws_seen : windowScaleSeen p = true := by
          unfold windowScaleSeen
          rw [Bool.and_eq_true]
          exact ⟨hours, List.any_eq_true.mpr ⟨ps, hps, by cases h : ps.wsValues <;> simp_all⟩⟩
        simp [hhs, hws_seen]
    · unfold sndShiftNow
      rcases hws with ⟨⟨_, hs0⟩, _⟩ | ⟨_, ⟨ps, hps, sc, hsc, _⟩, hours⟩
      · rw [hs0]; split <;> rfl
      · have hws_seen : windowScaleSeen p = true := by
          unfold windowScaleSeen
          rw [Bool.and_eq_true]
          exact ⟨hours, List.any_eq_true.mpr ⟨ps, hps, by cases h : ps.wsValues <;> simp_all⟩⟩
        simp [hhs, hws_seen]
    · unfold tsOkNow
      rcases hts with ⟨hf, _⟩ | ⟨ht, hth, hou⟩
      · simp [hf]
      · simp [hhs, ht, hth, hou]
  · have hcos := hSet hcs
    simp only [hcs, ↓reduceIte] at hws hts
    refine ⟨?_, ?_, ?_⟩
    · unfold rcvShiftNow
      cases hws_seen : windowScaleSeen p
      · simp only [hws_seen, Bool.false_eq_true, ↓reduceIte, hcos] at hws
        simp [hhs, hws_seen, hws.1]
      · simp [hhs, hws_seen]
    · unfold sndShiftNow
      cases hws_seen : windowScaleSeen p
      · simp only [hws_seen, Bool.false_eq_true, ↓reduceIte, hcos] at hws
        simp [hhs, hws_seen, hws.2]
      · simp [hhs, hws_seen]
    · unfold tsOkNow
      cases htb : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
          (ourSyns p).any (fun o => !o.tsValues.isEmpty))
      · simp only [htb, Bool.false_eq_true, ↓reduceIte, hcos] at hts
        simp [hts]
      · simp only [htb, ↓reduceIte] at hts
        obtain ⟨ht1, ht2⟩ := Bool.and_eq_true _ _ |>.mp htb
        simp [hhs, hts, ht1, ht2]

#print axioms ourSyns_ne_nil_of_synchronized
#print axioms agreedOk_of_valid

end TcpLayerTopDataGeneralEnvTraceSyn

namespace TcpLayerTopDataGeneralEnvTrace

open fictionet_layer_tcp

/-- The case `RowMatchesInc.agreed_sync` leaves open: not established, crossed
initial SYNs, options not settled. There our SYN offered window scaling, and
with Timestamps on both sides offered them. -/
def CrossingOffers {B E : Type} (row : conn.Conn B E) (a : Agreed) (p : List Event) : Prop :=
  established a p = false → crossingSyns p = true → crossingOptionsSettled p = false →
    (ourSyns p).any (fun s => !s.wsValues.isEmpty) = true ∧
    (row.agreed.stamps = .On →
      (peerSyns p).any (fun s => !s.tsValues.isEmpty) = true ∧
      (ourSyns p).any (fun s => !s.tsValues.isEmpty) = true)

end TcpLayerTopDataGeneralEnvTrace
