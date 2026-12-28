import TcpProtoSpec.SendStream.Part1

namespace TcpProtoSpec.SendStream

open TcpProtoSpec

section Log

variable {a : Agreed} {net : Network} {cfg : LocalConfig}

/-- `NoIss` holds until this side picks its ISS. -/
theorem noIss_inv : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
    (sndState a p).iss = none → NoIss a p := by
  refine snoc_induct (fun _ _ => ⟨by simp [sentOctets, withPrefix, withPrefixAux],
    by simp [sndState, withPrefix, withPrefixAux, SndState.init], by simp [ourFinSeq, txs], by simp [ourSyns, txs],
    by simp [sndState, withPrefix, withPrefixAux, SndState.init],
    by simp [owedReplies, withPrefix, withPrefixAux],
    by simp [peerSyn, rxs]⟩) ?_
  intro p e ih hall hiss
  obtain ⟨hpre, hev⟩ := allOk_snoc hall
  have hiss0 := iss_none_before hiss
  have hn := ih hpre hiss0
  have hsa' : (sndState a (p ++ [e])).synAcked = false := by
    rw [ZeroWindow.sndState_append]
    unfold sndStep
    cases e with
    | sent x =>
      simp only
      split
      · exact hn.synAcked
      · rw [hiss0]; simp only
        split
        · rename_i hsyn
          rw [ZeroWindow.sndState_append] at hiss
          unfold sndStep at hiss
          simp only [hiss0] at hiss
          split at hiss
          · rename_i h; simp_all
          · simp at hiss
        · exact hn.synAcked
    | received r => simp only [hiss0, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hn.synAcked
    | _ => exact hn.synAcked
  have hwnd' : (sndState a (p ++ [e])).wnd = none := by
    rw [ZeroWindow.sndState_append]
    unfold sndStep
    cases e with
    | sent x =>
      simp only
      split
      · exact hn.wnd
      · rw [hiss0]; simp only
        split
        · exact hn.wnd
        · exact hn.wnd
    | received r => simp only [hiss0, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hn.wnd
    | _ => exact hn.wnd
  have hend := hev.2.1
  have haw := hev.2.2.1
  have hpa := hev.2.2.2.1
  cases e with
  | sent x =>
    have hka : keepAliveForm (sndState a p) x.seg = false := by
      simp [keepAliveForm, hn.synAcked]
    -- the first SYN would have chosen the ISS
    have hcases := noIss_send hn hev
    have hnotsyn : x.seg.header.flags.rst = true ∨ x.seg.header.flags.syn = false := by
      rcases hcases with h | ⟨hs, hr⟩ | ⟨hs, -⟩
      · left; exact h
      · exfalso
        rw [ZeroWindow.sndState_append] at hiss
        unfold sndStep at hiss
        simp [hr, hka, hiss0, Segment.isSyn, hs] at hiss
      · right; exact hs
    have hrules := hev.2.2.2.2.2.2.2.1
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_sent]
      rcases hcases with h | ⟨hs, hr⟩ | ⟨-, -, -, hd, -⟩
      · simp [h, hn.octets]
      · rcases hnotsyn with h' | h'
        · rw [h'] at hr; cases hr
        · rw [h'] at hs; cases hs
      · split
        · exact hn.octets
        · rw [hd]; simp [hn.octets]
    · rw [ourFinSeq_append, hn.fin]
      simp only
      rcases hcases with h | ⟨hs, hr⟩ | ⟨-, -, hf, -⟩
      · simp [h]
      · rcases hnotsyn with h' | h'
        · rw [h'] at hr; cases hr
        · rw [h'] at hs; cases hs
      · simp [hf]
    · rw [Handshake.ourSyns_sent, hn.syns]
      have : x.seg.isSyn = false := by
        rcases hnotsyn with h | h
        · exact rst_no_syn hrules h
        · exact h
      simp [this]
    · rw [ResetProgress.owedReplies_append]
      intro hm
      apply hn.noAckData
      exact (Replies.owedStep_sent_sublist _).subset hm
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      have hj := hn.synAck hps
      rcases hj with h | h | h | h
      · rw [hend] at h; cases h
      · left; rw [ResetProgress.ended_append]; simp [h]
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · cases ho : owedReplies a p with
        | nil => rw [ho] at h; cases h
        | cons q rest =>
          rw [ho] at h
          have hin : q ≠ .synAck → Reply.synAck ∈ rest := fun hq => by
            rcases List.mem_cons.1 h with h | h
            · exact absurd h.symm hq
            · exact h
          by_cases hrst : x.seg.header.flags.rst = true
          · by_cases hform : ∃ o, Reply.rst o ∈ owedReplies a p ∧ RstFormOk o x.seg
            · obtain ⟨o, hom, hf⟩ := hform
              right; right; right
              have hrm_syn : ∀ (l : List Reply),
                  Reply.synAck ∈ l →
                  (∃ o, Reply.rst o ∈ l ∧ RstFormOk o x.seg) →
                  ∃ o', removeAnsweredRst x.seg l = some o' ∧ Reply.synAck ∈ o' := by
                intro l
                induction l with
                | nil => intro hs _; cases hs
                | cons u v ihv =>
                  intro hs ⟨o0, ho0, hrf0⟩
                  cases u with
                  | rst orig =>
                    by_cases h1 : RstFormOk orig x.seg
                    · refine ⟨v, by simp [removeAnsweredRst, h1], ?_⟩
                      rcases List.mem_cons.mp hs with h2 | h2
                      · cases h2
                      · exact h2
                    · rcases List.mem_cons.mp ho0 with h2 | h2
                      · cases h2; exact absurd hrf0 h1
                      · rcases List.mem_cons.mp hs with h3 | h3
                        · cases h3
                        · obtain ⟨v', hv', hsyn'⟩ := ihv h3 ⟨o0, h2, hrf0⟩
                          exact ⟨.rst orig :: v', by simp [removeAnsweredRst, h1, hv'],
                            List.mem_cons_of_mem _ hsyn'⟩
                  | synAck =>
                    rcases List.mem_cons.mp ho0 with h2 | h2
                    · cases h2
                    · have hex_v : ∃ o', removeAnsweredRst x.seg v = some o' := by
                        clear ihv hs ho0
                        revert h2
                        induction v with
                        | nil => intro h2; cases h2
                        | cons u1 v1 ih1 =>
                          intro h2
                          cases u1 with
                          | rst o1 =>
                            by_cases h1 : RstFormOk o1 x.seg
                            · exact ⟨v1, by simp [removeAnsweredRst, h1]⟩
                            · rcases List.mem_cons.mp h2 with h3 | h3
                              · cases h3; exact absurd hrf0 h1
                              · obtain ⟨w, hw⟩ := ih1 h3; exact ⟨.rst o1 :: w, by simp [removeAnsweredRst, h1, hw]⟩
                          | ack n1 =>
                            rcases List.mem_cons.mp h2 with h3 | h3
                            · cases h3
                            · obtain ⟨w, hw⟩ := ih1 h3; exact ⟨.ack n1 :: w, by simp [removeAnsweredRst, hw]⟩
                          | ackData =>
                            rcases List.mem_cons.mp h2 with h3 | h3
                            · cases h3
                            · obtain ⟨w, hw⟩ := ih1 h3; exact ⟨.ackData :: w, by simp [removeAnsweredRst, hw]⟩
                          | synAck =>
                            rcases List.mem_cons.mp h2 with h3 | h3
                            · cases h3
                            · obtain ⟨w, hw⟩ := ih1 h3; exact ⟨.synAck :: w, by simp [removeAnsweredRst, hw]⟩
                      obtain ⟨v', hv'⟩ := hex_v
                      exact ⟨.synAck :: v', by simp [removeAnsweredRst, hv'], List.mem_cons_self⟩
                  | ack n0 =>
                    rcases List.mem_cons.mp ho0 with h2 | h2
                    · cases h2
                    · rcases List.mem_cons.mp hs with h3 | h3
                      · cases h3
                      · obtain ⟨v', hv', hsyn'⟩ := ihv h3 ⟨o0, h2, hrf0⟩
                        exact ⟨.ack n0 :: v', by simp [removeAnsweredRst, hv'], List.mem_cons_of_mem _ hsyn'⟩
                  | ackData =>
                    rcases List.mem_cons.mp ho0 with h2 | h2
                    · cases h2
                    · rcases List.mem_cons.mp hs with h3 | h3
                      · cases h3
                      · obtain ⟨v', hv', hsyn'⟩ := ihv h3 ⟨o0, h2, hrf0⟩
                        exact ⟨.ackData :: v', by simp [removeAnsweredRst, hv'], List.mem_cons_of_mem _ hsyn'⟩
              obtain ⟨o', ho'_eq, hsyn'⟩ := hrm_syn (owedReplies a p) (by rw [ho]; exact h) ⟨o, hom, hf⟩
              rw [ResetProgress.owedReplies_append]
              simp only [owedStep, hrst, ↓reduceIte, ho'_eq]
              exact hsyn'
            · right; right; left
              exact pendingAbort_sent_own p x hrst (fun o hom hf => hform ⟨o, hom, hf⟩)
          · rcases hcases with h3 | ⟨h3, h4⟩ | ⟨_, _, _, _, rc, rest', ho'⟩
            · exact absurd h3 hrst
            · rcases hnotsyn with h5 | h5
              · exact absurd h5 hrst
              · exact Bool.noConfusion (h5.symm.trans h3)
            · have e := ho.symm.trans ho'
              have hq : q = Reply.ack rc := (List.cons.inj e).1
              right; right; right
              have h2 := owed_sent (a := a) p x ho (Bool.eq_false_iff.mpr hrst)
                (Replies.retryAckForm_of_no_syn hn.syns _)
              rw [h2, hq]
              refine List.mem_filter.2 ⟨hin (by rw [hq]; exact Reply.noConfusion), ?_⟩
              have noSyn := hnotsyn.resolve_left hrst
              change (!(false || (true && x.seg.isSynAck && !x.seg.header.flags.rst &&
                !x.seg.header.flags.fin))) = true
              rw [show x.seg.isSynAck = false from by simp only [Segment.isSynAck, noSyn, Bool.false_and]]
              rfl
  | received r =>
    have hend' : ended p = false := hend
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_received, hn.octets]; simp
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [ourSyns_received]; exact hn.syns
    · have hph : phase a p ≠ .synSent := by
        unfold phase established
        rw [hn.synAcked, hn.syns, hn.fin]
        simp only [Option.isSome_none, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          List.isEmpty_nil]
        split <;> simp
      rw [ResetProgress.owedReplies_append]
      unfold owedStep
      simp only
      rw [settleOwed_of_ourSyns_nil r _ hn.syns]
      intro hm
      split at hm
      · cases hm
      apply hn.noAckData
      split at hm
      · rename_i q hd
        unfold demandedReply at hd
        split at hm
        · simp only [List.mem_singleton] at hm
          subst hm
          split at hd <;> (try split at hd) <;> (try split at hd) <;> simp_all
        · rcases mem_queueDemand.mp hm with h | h
          · exact h
          · subst q
            split at hd <;> (try split at hd) <;> (try split at hd) <;> simp_all
      · exact hm
    · intro hps
      by_cases haw' : awaitingRstClose p = true
      · obtain ⟨t, ht⟩ := haw haw'; cases ht
      by_cases hpa' : pendingAbort a p = true
      · obtain ⟨t, ht⟩ := hpa hpa'; cases ht
      by_cases hclr : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = true
      · left
        rw [ResetProgress.ended_append]
        simp only [Bool.or_eq_true, beq_iff_eq] at hclr
        rcases hclr with (h | h) | h <;> simp [ended, h]
      have hclrf : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = false :=
        Bool.eq_false_iff.mpr hclr
      rw [ResetProgress.owedReplies_append]
      unfold owedStep
      simp only [hclrf, Bool.false_eq_true, ↓reduceIte]
      rw [settleOwed_of_ourSyns_nil r _ hn.syns]
      cases hd : demandedReply a p r with
      | none =>
        simp only
        rw [peerSyn_received] at hps
        cases hps0 : peerSyn p with
        | some ps =>
          rcases hn.synAck (by rw [hps0]; rfl) with h | h | h | h
          · rw [hend'] at h; cases h
          · exact absurd h haw'
          · exact absurd h hpa'
          · right; right; right; exact h
        | none =>
          rw [hps0] at hps
          simp only at hps
          split at hps
          · rename_i hsp
            simp only [Bool.and_eq_true, beq_iff_eq] at hsp
            have hph : phase a p = .start := by
              unfold phase established
              rw [hps0, hn.syns]; simp
            simp [demandedReply, hsp.2, hph] at hd
          · cases hps
      | some q =>
        simp only
        split
        · right; left
          unfold awaitingRstClose
          rw [ResetProgress.lastRxTx_append]
          simp_all
        · right; right; right
          apply mem_queueDemand.mpr
          rw [peerSyn_received] at hps
          cases hps0 : peerSyn p with
          | some ps =>
            rcases hn.synAck (by rw [hps0]; rfl) with h | h | h | h
            · rw [hend'] at h; cases h
            · exact absurd h haw'
            · exact absurd h hpa'
            · left; exact h
          | none =>
            rw [hps0] at hps
            simp only at hps
            split at hps
            · rename_i hsp
              simp only [Bool.and_eq_true, beq_iff_eq] at hsp
              have hph : phase a p = .start := by
                unfold phase established
                rw [hps0, hn.syns]; simp
              simp [demandedReply, hsp.2, hph] at hd
              subst hd
              right; simp
            · cases hps
  | closed t c =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; simp [owedStep]
    · intro _; left; rw [ResetProgress.ended_append]; simp
  | cwndReduced t =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h
  | pathMtuReduced t n =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h
  | pathMtuConfirmed t n =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h
  | pathProbeRequested t y n =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h
  | closeRequested t =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · simp only [ourSyns, txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        Event.tx?, List.append_nil]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h

/-! ## After this side picks its ISS -/

/-- Where SND.NXT, SND.UNA, this side's FIN and the retransmission queue
sit, as offsets from the ISS `s`, once `N` new data octets have gone out,
with SND.UNA at offset `U`; `V m v` holds of new data octet `m`, `v`. -/
structure HasIss (V : Nat → UInt8 → Prop) (a : Agreed) (p : List Event) (s : UInt32) (N U : Nat) : Prop where
  nxt : (sndState a p).nxt = s + UInt32.ofNat (1 + N + (ourFinSeq p).isSome.toNat)
  fin : ∀ f, ourFinSeq p = some f → f = s + UInt32.ofNat (1 + N)
  una : (sndState a p).una = s + UInt32.ofNat U
  uLe : U ≤ 1 + N + (ourFinSeq p).isSome.toNat
  span : 1 + N ≤ U + 65535 * 2 ^ 14
  uZero : (sndState a p).synAcked = false → U = 0
  octets : ∀ h ∈ sentOctets a p, ∃ m kU, h.seq = s + UInt32.ofNat (1 + m) ∧ m < N ∧
    h.keepUntil = s + UInt32.ofNat kU ∧ 1 + m < kU ∧ kU ≤ 1 + N ∧ U < kU ∧ kU ≤ 1 + m + 65535 ∧
    V m h.value
  wnd : ∀ w, (sndState a p).wnd = some w → w.2.2 ≤ 65535 * 2 ^ 14

theorem any_false_find {O : List SentOctet} {y : UInt32} (h : O.any (fun h => h.seq == y) = false) :
    O.find? (fun h => h.seq == y) = none := by
  rw [List.find?_eq_none]
  intro x hx
  exact List.any_eq_false.1 h x hx

theorem find_some_any {O : List SentOctet} {y : UInt32} {g : SentOctet}
    (h : O.find? (fun h => h.seq == y) = some g) : O.any (fun h => h.seq == y) = true :=
  List.any_eq_true.2 ⟨g, List.mem_of_find?_eq_some h, by have := List.find?_some h; simpa using this⟩

/-- A segment that is not of the stream (an <RST>, a keep-alive) changes
none of the send variables, the queue or the FIN. -/
theorem hasIss_skip {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat} {x : Tx}
    (hi : HasIss V a p s N U)
    (hskip : (x.seg.header.flags.rst || keepAliveForm (sndState a p) x.seg) = true) :
    HasIss V a (p ++ [.sent x]) s (N + newOctets a p x.seg) U := by
  have hst : sndState a (p ++ [.sent x]) = sndState a p := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hskip]
  have hO : sentOctets a (p ++ [.sent x]) = sentOctets a p := by
    rw [sentOctets_sent]; simp [hskip]
  have hnew : newOctets a p x.seg = 0 := by
    have : streamSend a p x.seg = false := by
      unfold streamSend
      cases hr : x.seg.header.flags.rst <;> cases hk : keepAliveForm (sndState a p) x.seg <;> simp_all
    unfold newOctets
    simp [this]
  have hfin : ourFinSeq (p ++ [.sent x]) = ourFinSeq p := by
    rw [ourFinSeq_append]
    cases hf : ourFinSeq p with
    | some f => rfl
    | none =>
      simp only
      have : (x.seg.header.flags.fin && !x.seg.header.flags.rst) = false := by
        cases hr : x.seg.header.flags.rst
        · simp only [hr, Bool.false_or] at hskip
          simp only [keepAliveForm, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hskip
          simp [hskip.1.1.1.1.2]
        · simp
      simp [this]
  rw [hnew, Nat.add_zero]
  exact ⟨by rw [hst, hfin]; exact hi.nxt, by rw [hfin]; exact hi.fin, by rw [hst]; exact hi.una,
    by rw [hfin]; exact hi.uLe, hi.span, by rw [hst]; exact hi.uZero, by rw [hO]; exact hi.octets,
    by rw [hst]; exact hi.wnd⟩

/-- A segment of the stream, sent once ISS is `s`: SND.NXT moves past its
new data and its FIN, its new octets join the retransmission queue at the
offsets after the ones already sent, and retransmitted octets stay where
they were. -/
theorem hasIss_stream {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat} {x : Tx}
    (hi : HasIss V a p s N U) (hiss : (sndState a p).iss = some s)
    (hsa : (sndState a p).synAcked = true → (peerSyn p).isSome = true)
    (hok : SendOk net cfg a p x)
    (hrst : x.seg.header.flags.rst = false) (hka : keepAliveForm (sndState a p) x.seg = false)
    (hV : ∀ i < x.seg.data.length, sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
      V (N + newIndex a p x.seg i) (x.seg.data.getD i 0)) :
    HasIss V a (p ++ [.sent x]) s (N + newOctets a p x.seg) U := by
  have hrules := hok.2.1
  have hlen := data_le hok
  have hrules' := hrules
  unfold SendRules at hrules'
  obtain ⟨hseqok, -, -, hsyniss, -, -, hnonsyn, -, -, -, -, -, -, -, -, -, -, -, hdw, -⟩ := hrules'
  unfold SendSequenceOk at hseqok
  simp only [hka, Bool.false_eq_true, ↓reduceIte] at hseqok
  obtain ⟨hsynfin, hdata, hfinr⟩ := hseqok hrst
  have hskip : (x.seg.header.flags.rst || keepAliveForm (sndState a p) x.seg) = false := by simp [hrst, hka]
  have hss : streamSend a p x.seg = true := by simp [streamSend, hrst, hka]
  -- the send variables after the segment
  have hstnxt : (sndState a (p ++ [.sent x])).nxt =
      if lt32 (sndState a p).nxt (x.seg.firstDataSeq + UInt32.ofNat (x.seg.data.length + x.seg.header.flags.fin.toNat))
      then x.seg.firstDataSeq + UInt32.ofNat (x.seg.data.length + x.seg.header.flags.fin.toNat)
      else (sndState a p).nxt := by
    rw [ZeroWindow.sndState_append, ← seq_segLen]; unfold sndStep; simp [hrst, hka, hiss]
  have hstuna : (sndState a (p ++ [.sent x])).una = (sndState a p).una := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hka, hiss]
  have hstsa : (sndState a (p ++ [.sent x])).synAcked = (sndState a p).synAcked := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hka, hiss]
  have hstwnd : (sndState a (p ++ [.sent x])).wnd = (sndState a p).wnd := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hka, hiss]
  have hO' : sentOctets a (p ++ [.sent x]) = (List.range x.seg.data.length).foldl (octetStep x (match peerAckWindow a p with
        | none => false
        | some (ak, w) => (List.range x.seg.data.length).all
            (fun i => inRange32 ak w (x.seg.firstDataSeq + UInt32.ofNat i)))) (sentOctets a p) := by
    rw [sentOctets_sent, hskip]; rfl
  have hF : (ourFinSeq p).isSome.toNat ≤ 1 := by cases (ourFinSeq p).isSome <;> decide
  have hspan := hi.span
  have huLe := hi.uLe
  have hO : ∀ h ∈ sentOctets a p, ∃ m kU, h.seq = s + UInt32.ofNat (1 + m) ∧ m < N ∧ U < kU ∧
      kU ≤ 1 + m + 65535 := by
    intro h hh
    obtain ⟨m, kU, h1, h2, -, -, -, h3, h4, -⟩ := hi.octets h hh
    exact ⟨m, kU, h1, h2, h3, h4⟩
  generalize hlenv : x.seg.data.length = len at *
  generalize hbase : x.seg.firstDataSeq = base at *
  generalize hFv : (ourFinSeq p).isSome.toNat = F at *
  by_cases hl0 : len = 0
  · -- no data: only a FIN moves SND.NXT
    subst hl0
    have hnew0 : newOctets a p x.seg = 0 := by unfold newOctets; simp [hlenv]
    rw [hnew0, Nat.add_zero]
    have hO0 : sentOctets a (p ++ [.sent x]) = sentOctets a p := by rw [hO']; simp
    have hfb : x.seg.header.flags.fin.toNat ≤ 1 := by cases x.seg.header.flags.fin <;> decide
    have hrest : ∀ fs : Option UInt32, ourFinSeq (p ++ [.sent x]) = fs →
        (sndState a (p ++ [.sent x])).nxt = s + UInt32.ofNat (1 + N + fs.isSome.toNat) →
        (∀ f, fs = some f → f = s + UInt32.ofNat (1 + N)) → F ≤ fs.isSome.toNat →
        HasIss V a (p ++ [.sent x]) s N U := by
      intro fs hfs hn hf hF'
      refine ⟨by rw [hfs]; exact hn, by rw [hfs]; exact hf, by rw [hstuna]; exact hi.una, ?_, hspan,
        by rw [hstsa]; exact hi.uZero, by rw [hO0]; exact hi.octets, by rw [hstwnd]; exact hi.wnd⟩
      rw [hfs]
      omega
    cases hsyn : x.seg.header.flags.syn
    · -- not a SYN: SEG.SEQ is at most SND.NXT
      have hle := (hnonsyn hsyn hrst).2.2.1
      have hb : base = x.seg.header.seq := by rw [← hbase]; simp [Segment.firstDataSeq, hsyn]
      cases hfin : x.seg.header.flags.fin
      · refine hrest (ourFinSeq p) ?_ ?_ (fun f hf => hi.fin f hf) (by omega)
        · rw [ourFinSeq_append]; cases ourFinSeq p <;> simp [hfin]
        · rw [hstnxt, hfin, hb]
          simp only [Bool.toNat_false, Nat.add_zero]
          rw [show x.seg.header.seq + UInt32.ofNat 0 = x.seg.header.seq by simp, lt32_of_le32 hle, hi.nxt, hFv]
          rfl
      · have hfe := hfinr hfin
        have hfseq : finSeqOf x.seg = x.seg.header.seq := by
          rw [finSeqOf_eq _ hfin, hbase, hlenv, hb]; simp
        cases hfs : ourFinSeq p with
        | some f =>
          rw [hfs] at hfe
          simp only at hfe
          have hF1 : F = 1 := by rw [hfs] at hFv; simpa using hFv.symm
          refine hrest (some f) (by rw [ourFinSeq_append, hfs]) ?_ (fun f' hf' => by cases hf'; exact hi.fin f hfs)
            (by simp; omega)
          rw [hstnxt, hfin, hb, ← hfseq, hfe, hi.fin f hfs, hi.nxt, hFv, hF1, pos_add]
          simp only [Bool.toNat_true, Nat.zero_add, Option.isSome_some]
          rw [lt32_self]
          rfl
        | none =>
          rw [hfs] at hfe
          simp only at hfe
          have hF0 : F = 0 := by rw [hfs] at hFv; simpa using hFv.symm
          rw [hfseq] at hfe
          have heq : x.seg.header.seq = (sndState a p).nxt := le32_antisymm hle hfe
          refine hrest (some x.seg.header.seq) ?_ ?_ ?_ (by simp; omega)
          · rw [ourFinSeq_append, hfs]
            simp [hfin, hrst, hfseq]
          · rw [hstnxt, hfin, hb, heq, hi.nxt, hFv, hF0, pos_add]
            simp only [Bool.toNat_true, Nat.zero_add, Option.isSome_some, Nat.add_zero]
            rw [lt32_pos s (by omega) (by omega)]
            simp
          · intro f hf
            cases hf
            rw [heq, hi.nxt, hFv, hF0]; rfl
    · -- a SYN carries ISS and no FIN, and comes before this side's SYN is acknowledged
      have hfin := hsynfin hsyn
      have hseq := hsyniss hsyn s hiss
      have hU0 : U = 0 := hi.uZero (syn_not_synAcked hrules hsa hsyn)
      have hb : base = s + UInt32.ofNat 1 := by
        rw [← hbase]; simp [Segment.firstDataSeq, hsyn, hseq]
      refine hrest (ourFinSeq p) ?_ ?_ (fun f hf => hi.fin f hf) (by omega)
      · rw [ourFinSeq_append]; cases ourFinSeq p <;> simp [hfin]
      · rw [hstnxt, hfin, hb, hi.nxt, hFv]
        simp only [Bool.toNat_false, Nat.add_zero]
        rw [show s + UInt32.ofNat 1 + UInt32.ofNat 0 = s + UInt32.ofNat 1 by simp,
          lt32_pos_rev s (by omega) (by omega)]
        rfl
  · obtain ⟨k0, hb, hUk0, hk0K, hcl⟩ := classify (s := s) (base := base) hO (K := 1 + N + F)
      (by omega) huLe (by omega) hlen (by omega) (fun i hi' hany => by
        have h1 := (hdata i (by omega)).1
        rw [any_false_find hany] at h1
        simp only at h1
        rcases h1 with h1 | h1
        · rw [hiss] at h1; cases h1
        · rw [hi.nxt, hFv] at h1; exact h1)
    have hlpos : 0 < len := by omega
    have hfb : x.seg.header.flags.fin.toNat ≤ 1 := by cases x.seg.header.flags.fin <;> decide
    -- the octets of the segment before offset 1 + N + F were sent before; the rest are new
    have hP : ∀ i < len, (!sentBefore a p (base + UInt32.ofNat i)) = decide (1 + N + F - k0 ≤ i) := by
      intro i hi'
      unfold sentBefore
      rcases hcl i hi' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; simp only [Bool.not_true, false_eq_decide_iff, Nat.not_le]; omega
      · rw [h1]; simp only [Bool.not_false, true_eq_decide_iff]; omega
    have hnewc : newOctets a p x.seg = len - (1 + N + F - k0) := by
      unfold newOctets
      simp only [hss, ↓reduceIte]
      rw [hlenv, hbase]
      exact count_new hP len (Nat.le_refl _)
    have hidx : ∀ i ≤ len, newIndex a p x.seg i = i - (1 + N + F - k0) := by
      intro i hi'
      unfold newIndex
      rw [hbase]
      exact count_new hP i hi'
    rw [hnewc]
    -- after this side's FIN, no new data
    have hfinOld : F = 1 → k0 + len ≤ 1 + N := by
      intro hF1
      cases hfs : ourFinSeq p with
      | none => rw [hfs] at hFv; simp at hFv; omega
      | some f =>
        have hfeq := hi.fin f hfs
        by_contra hc
        have hi' : len - 1 < len := by omega
        rcases hcl (len - 1) hi' with ⟨_, h2⟩ | ⟨_, h2⟩
        · omega
        · have hl := (hdata (len - 1) hi').2 f hfs
          rw [hb, pos_add, hfeq, lt32_pos_rev s (by omega) (by omega)] at hl
          cases hl
    -- SND.NXT after the segment
    have hnxt' : (sndState a (p ++ [.sent x])).nxt =
        s + UInt32.ofNat (max (1 + N + F) (k0 + len + x.seg.header.flags.fin.toNat)) := by
      rw [hstnxt, hi.nxt, hFv, hb, pos_add]
      by_cases hc : 1 + N + F < k0 + len + x.seg.header.flags.fin.toNat
      · rw [lt32_pos s (by omega) (by omega)]
        split
        · congr 2; omega
        · rename_i hn; simp only [decide_eq_true_eq] at hn; omega
      · rw [lt32_pos_rev s (by omega) (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 2; omega
    -- the retransmission queue after the segment
    have hoct : ∀ h ∈ sentOctets a (p ++ [.sent x]), ∃ m kU, h.seq = s + UInt32.ofNat (1 + m) ∧
        m < N + (len - (1 + N + F - k0)) ∧ h.keepUntil = s + UInt32.ofNat kU ∧ 1 + m < kU ∧
        kU ≤ 1 + (N + (len - (1 + N + F - k0))) ∧ U < kU ∧ kU ≤ 1 + m + 65535 ∧ V m h.value := by
      intro h' hh'
      rw [hO'] at hh'
      rcases (octetStep_fold x _ (sentOctets a p) len).2 h' hh' with
        ⟨h, hO1, hs, hv, hk⟩ | ⟨i, hi', hs, hv, hk, hfresh⟩
      · obtain ⟨m, kU, hms, hmN, hkU, h1, h2, h3, h4, hV'⟩ := hi.octets h hO1
        rcases hk with hk | ⟨hk, hlt, i, hi', hiy⟩
        · exact ⟨m, kU, by rw [hs, hms], by omega, by rw [hk, hkU], h1, by omega, h3, h4, by rw [hv]; exact hV'⟩
        · rw [hbase, hlenv] at hk hlt
          rw [hbase] at hiy
          have hiy' : 1 + m = k0 + i := by
            rw [hms, hb, pos_add] at hiy
            rcases Nat.le_total (1 + m) (k0 + i) with h | h
            · exact pos_inj s hiy h (by omega)
            · exact (pos_inj s hiy.symm h (by omega)).symm
          have hlt' : kU < k0 + len := by
            rw [hkU, hb, pos_add] at hlt
            by_contra hc
            rw [lt32_pos_rev s (by omega) (by omega)] at hlt
            cases hlt
          refine ⟨m, k0 + len, by rw [hs, hms], by omega, by rw [hk, hb, pos_add], by omega, ?_, by omega,
            by omega, by rw [hv]; exact hV'⟩
          by_cases hF1 : F = 1
          · have := hfinOld hF1; omega
          · omega
      · rw [hbase, hlenv] at hk
        rw [hbase] at hs hfresh
        have hnew_i : 1 + N + F ≤ k0 + i := by
          rcases hcl i hi' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd hfresh (by rw [h1]; simp)
          · exact h2
        have hF0 : F = 0 := by
          by_contra hF1
          have := hfinOld (by omega)
          omega
        subst hF0
        have hVi := hV i hi' hfresh
        rw [hidx i (by omega)] at hVi
        refine ⟨N + (i - (1 + N + 0 - k0)), k0 + len, ?_, by omega, by rw [hk, hb, pos_add], by omega,
          by omega, by omega, by omega, by rw [hv]; exact hVi⟩
        rw [hs, hb, pos_add]
        congr 2; omega
    -- the new data lies in the peer's window
    have hspan' : 1 + (N + (len - (1 + N + F - k0))) ≤ U + 65535 * 2 ^ 14 := by
      by_cases hz : len - (1 + N + F - k0) = 0
      · rw [hz]; omega
      · have hF0 : F = 0 := by
          by_contra hF1
          have := hfinOld (by omega)
          omega
        subst hF0
        have hlast : len - 1 < len := by omega
        have hnew_l : sentBefore a p (base + UInt32.ofNat (len - 1)) = false := by
          have := hP (len - 1) hlast
          rw [decide_eq_true (by omega)] at this
          simpa using this
        unfold DataWindowOk at hdw
        simp only [hka, Bool.false_eq_true, ↓reduceIte] at hdw
        have hw := (hdw hrst).1 (len - 1) (by rw [hlenv]; exact hlast)
        rw [hbase] at hw
        unfold peerAckWindow at hw
        cases hwnd : (sndState a p).wnd with
        | none =>
          rw [hwnd] at hw
          simp only [Option.map_none] at hw
          have hU0 : U = 0 := hi.uZero (syn_not_synAcked hrules hsa hw)
          have hseq := hsyniss hw s hiss
          have hk1 : k0 = 1 := by
            have : base = s + UInt32.ofNat 1 := by
              rw [← hbase]; unfold Segment.firstDataSeq; simp [hw, hseq]
            rw [hb] at this
            rcases Nat.le_total k0 1 with h | h
            · exact pos_inj s this h (by omega)
            · exact (pos_inj s this.symm h (by omega)).symm
          omega
        | some w =>
          rw [hwnd] at hw
          simp only [Option.map_some] at hw
          have hwlt := hi.wnd w hwnd
          rw [hi.una, hb, pos_add, sub_pos_le s (by omega) (by omega)] at hw
          rcases hw with hw | ⟨_, hw⟩ | ⟨hw, _⟩
          · omega
          · omega
          · rw [hb, pos_add] at hnew_l; rw [hnew_l] at hw; cases hw
    have huLe' : U ≤ 1 + (N + (len - (1 + N + F - k0))) + (ourFinSeq (p ++ [.sent x])).isSome.toNat := by
      rw [ourFinSeq_append]
      cases hfs : ourFinSeq p with
      | none => rw [hfs] at hFv; simp at hFv; omega
      | some f => rw [hfs] at hFv; simp at hFv; simp; omega
    -- SND.NXT and the FIN, by whether this side's FIN was already sent and whether this segment carries one
    cases hfs : ourFinSeq p with
    | none =>
      have hF0 : F = 0 := by rw [hfs] at hFv; simpa using hFv.symm
      subst hF0
      cases hfin : x.seg.header.flags.fin
      · have hfs' : ourFinSeq (p ++ [.sent x]) = none := by rw [ourFinSeq_append, hfs]; simp [hfin]
        refine ⟨?_, by rw [hfs']; simp, by rw [hstuna]; exact hi.una, huLe', hspan',
          by rw [hstsa]; exact hi.uZero, hoct, by rw [hstwnd]; exact hi.wnd⟩
        rw [hnxt', hfs', hfin]
        congr 2; simp; omega
      · have hle := hfinr hfin
        rw [hfs] at hle
        simp only at hle
        rw [finSeqOf_eq _ hfin, hbase, hlenv, hi.nxt, hFv, hb, pos_add] at hle
        have hge : 1 + N + 0 ≤ k0 + len := by
          by_contra hc
          rw [le32_pos_rev s (by omega) (by omega)] at hle
          cases hle
        have hfs' : ourFinSeq (p ++ [.sent x]) = some (s + UInt32.ofNat (k0 + len)) := by
          rw [ourFinSeq_append, hfs]
          simp only [hfin, hrst, Bool.not_false, Bool.and_self, ↓reduceIte]
          rw [finSeqOf_eq _ hfin, hbase, hlenv, hb, pos_add]
        refine ⟨?_, ?_, by rw [hstuna]; exact hi.una, huLe', hspan',
          by rw [hstsa]; exact hi.uZero, hoct, by rw [hstwnd]; exact hi.wnd⟩
        · rw [hnxt', hfs', hfin]
          congr 2; simp; omega
        · intro f hf
          rw [hfs'] at hf
          cases hf
          congr 2; omega
    | some f =>
      have hF1 : F = 1 := by rw [hfs] at hFv; simpa using hFv.symm
      subst hF1
      have hold := hfinOld rfl
      have hfs' : ourFinSeq (p ++ [.sent x]) = some f := by rw [ourFinSeq_append, hfs]
      have hfeq := hi.fin f hfs
      have hz : len - (1 + N + 1 - k0) = 0 := by omega
      rw [hz, Nat.add_zero]
      rw [hz, Nat.add_zero] at hoct hspan' huLe'
      refine ⟨?_, by rw [hfs']; intro f' hf'; cases hf'; exact hfeq, by rw [hstuna]; exact hi.una,
        huLe', hspan', by rw [hstsa]; exact hi.uZero, hoct, by rw [hstwnd]; exact hi.wnd⟩
      rw [hnxt', hfs']
      cases hfin : x.seg.header.flags.fin
      · simp only [Option.isSome_some, Bool.toNat_true, Bool.toNat_false]
        congr 2; omega
      · have hfe := hfinr hfin
        rw [hfs] at hfe
        simp only at hfe
        rw [finSeqOf_eq _ hfin, hbase, hlenv, hfeq, hb, pos_add] at hfe
        have : k0 + len = 1 + N := by
          rcases Nat.le_total (k0 + len) (1 + N) with h | h
          · exact pos_inj s hfe h (by omega)
          · exact (pos_inj s hfe.symm h (by omega)).symm
        simp only [Option.isSome_some, Bool.toNat_true]
        congr 2; omega

end Log

end TcpProtoSpec.SendStream
