import RfcFormTcpR3RecReadsInv

/-! # Witnesses: 4-tuple uniqueness and `.openActive` collision -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## 4-tuple uniqueness & `.openActive` collision (including `x.pair = none`) -/

/-- Positive witness log: record `1` opens and sends `<SYN>` for `p1`,
then record `2` opens and sends `<SYN>` for `p2 ≠ p1`. Both records have valid
endpoint traces starting with `.openActive`. -/
def r3c9PosLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActive p2 2)
  , .conn 2 evSyn2 ]

def r3c9PosCs : Nat → List (Inc Unit)
  | 1 => [⟨⟨.fresh, exWireAgreed, [], [(evOpenActive p1 1).ev, evSyn1.ev]⟩, p1⟩]
  | 2 => [⟨⟨.fresh, exWireAgreed, [], [(evOpenActive p2 2).ev, evSyn2.ev]⟩, p2⟩]
  | _ => []

theorem r3c9Pos_recordAt_1_after_2 :
    (recordAt r3c9PosCs (r3c9PosLog.take 2) 1).tcbs = [p1] := by
  have hproj : proj (entries [(evOpenActive p1 1).ev, evSyn1.ev]) = [.sent syn1Tx] := rfl
  have hp : phase exWireAgreed [.sent syn1Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
  have hsub : (subLog 1 (r3c9PosLog.take 2)).length = 2 := rfl
  simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append, List.take_succ_cons,
    List.take_nil, hproj, ended_sent_syn, hp]
  rfl

private theorem r3c9Pos_recordAt_1_after_4 :
    (recordAt r3c9PosCs r3c9PosLog 1).tcbs = [p1] := by
  have hproj : proj (entries [(evOpenActive p1 1).ev, evSyn1.ev]) = [.sent syn1Tx] := rfl
  have hp : phase exWireAgreed [.sent syn1Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
  have hsub : (subLog 1 r3c9PosLog).length = 2 := rfl
  simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append, List.take_succ_cons,
    List.take_nil, hproj, ended_sent_syn, hp]
  rfl

private theorem r3c9Pos_recordAt_2_after_4 :
    (recordAt r3c9PosCs r3c9PosLog 2).tcbs = [p2] := by
  have hproj : proj (entries [(evOpenActive p2 2).ev, evSyn2.ev]) = [.sent syn2Tx] := rfl
  have hp : phase exWireAgreed [.sent syn2Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
  have hsub : (subLog 2 r3c9PosLog).length = 2 := rfl
  simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append, List.take_succ_cons,
    List.take_nil, hproj, ended_sent_syn, hp]
  rfl

private theorem r3c9Pos_recReads_1 :
    RecReads exWireCfgOf 0 0 ecfg (subLog 1 r3c9PosLog) (r3c9PosCs 1) := by
  have hsub : subLog 1 r3c9PosLog = [evOpenActive p1 1, evSyn1] := rfl
  rw [hsub]
  refine ⟨⟨_, [], rfl, rfl, rfl⟩, trivial, trivial, trivial, ?_, rfl, ?_, ?_, ?_⟩
  · intro c hc hend
    simp only [r3c9PosCs, List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hpr : (⟨.fresh, exWireAgreed, [], [(evOpenActive p1 1).ev, evSyn1.ev]⟩ : Conn Unit).proto =
        [.sent syn1Tx] := rfl
    rw [hpr, ended_sent_syn] at hend; cases hend
  · refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_)
      (List.Pairwise.cons (fun _ hb => by cases hb) List.Pairwise.nil)
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
    simp [Ev.time, Entry.time, evOpenActive, evSyn1, syn1Tx, exWireSend] at hta htb
    omega
  · intro k x hx
    match k with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, rfl, fun _ h => (Option.some.inj h).symm, fun _ => rfl, ?_, rfl, rfl⟩
      intro _ _ _ h; simp [evOpenActive, Ev.ends] at h
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, rfl, fun _ h => (Option.some.inj h).symm, fun _ => rfl, ?_, trivial⟩
      intro lp rp la h
      simp only [evSyn1, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide +kernel, by decide +kernel, rfl⟩
    | k + 2 => simp at hx
  · intro c hc
    simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
    refine ⟨net12, network_p1, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial
    · exact ((endpointTrace_iff_untimed_and_ackDeadlines exWireCfgOf 0 net12 0 ecfg exWireAgreed
        _ false).mp (endpointTrace_openActive_syn 1 syn1Tx (Nat.le_refl 1) wireSynTrace
        (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
        (IsnShownAt.shown (chosen := 1000) (by decide +kernel)))).1

private theorem r3c9Pos_recReads_2 :
    RecReads exWireCfgOf 0 0 ecfg (subLog 2 r3c9PosLog) (r3c9PosCs 2) := by
  have hsub : subLog 2 r3c9PosLog = [evOpenActive p2 2, evSyn2] := rfl
  rw [hsub]
  refine ⟨⟨_, [], rfl, rfl, rfl⟩, trivial, trivial, trivial, ?_, rfl, ?_, ?_, ?_⟩
  · intro c hc hend
    simp only [r3c9PosCs, List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hpr : (⟨.fresh, exWireAgreed, [], [(evOpenActive p2 2).ev, evSyn2.ev]⟩ : Conn Unit).proto =
        [.sent syn2Tx] := rfl
    rw [hpr, ended_sent_syn] at hend; cases hend
  · refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_)
      (List.Pairwise.cons (fun _ hb => by cases hb) List.Pairwise.nil)
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
    simp [Ev.time, Entry.time, evOpenActive, evSyn2, syn2Tx] at hta htb
    omega
  · intro k x hx
    match k with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, rfl, fun _ h => (Option.some.inj h).symm, fun _ => rfl, ?_, rfl, rfl⟩
      intro _ _ _ h; simp [evOpenActive, Ev.ends] at h
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, rfl, fun _ h => (Option.some.inj h).symm, fun _ => rfl, ?_, trivial⟩
      intro lp rp la h
      simp only [evSyn2, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide +kernel, by decide +kernel, rfl⟩
    | k + 2 => simp at hx
  · intro c hc
    simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
    refine ⟨net12, network_p2, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial
    · exact ((endpointTrace_iff_untimed_and_ackDeadlines exWireCfgOf 0 net12 0 ecfg exWireAgreed
        _ false).mp (endpointTrace_openActive_syn 2 syn2Tx (Nat.le_refl 2) syn2_validTrace
        (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
        (IsnShownAt.shown (chosen := 2000) (by decide +kernel)))).1

/-- The two records read `r3c9PosLog`. -/
theorem r3c9Pos_reads : HostReads (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg r3c9PosLog r3c9PosCs := by
  refine ⟨?recs, ?rules⟩
  · intro nm hnm
    simp only [r3c9PosLog, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl)
        ((recReads_iff_of_all_none (s := hostStaleOffer r3c9PosLog r3c9PosCs 1)
          fun c hc i x m hget _ => ?_).mpr r3c9Pos_recReads_1)
      simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
      match i with | 0 | 1 | i + 2 => cases hget
    · refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl)
        ((recReads_iff_of_all_none (s := hostStaleOffer r3c9PosLog r3c9PosCs 1)
          fun c hc i x m hget _ => ?_).mpr r3c9Pos_recReads_1)
      simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
      match i with | 0 | 1 | i + 2 => cases hget
    · refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl)
        ((recReads_iff_of_all_none (s := hostStaleOffer r3c9PosLog r3c9PosCs 2)
          fun c hc i x m hget _ => ?_).mpr r3c9Pos_recReads_2)
      simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
      match i with | 0 | 1 | i + 2 => cases hget
    · refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl)
        ((recReads_iff_of_all_none (s := hostStaleOffer r3c9PosLog r3c9PosCs 2)
          fun c hc i x m hget _ => ?_).mpr r3c9Pos_recReads_2)
      simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
      match i with | 0 | 1 | i + 2 => cases hget
  · -- HostRules
    refine ⟨?evok, ⟨?passive, ?refused⟩, ?uniq, ?openActive, ?toListen, ?times, ?handOff,
      ?cookieOpens⟩
    · intro i e hi
      match i with
      | 0 | 1 | 2 | 3 => simp [r3c9PosLog] at hi; subst hi; trivial
      | i + 4 => simp [r3c9PosLog] at hi
    · intro i nm x hi hpass
      match i with
      | 0 | 1 | 2 | 3 =>
        simp [r3c9PosLog] at hi; rcases hi with ⟨-, rfl⟩
        rcases hpass with ⟨_, _, h⟩
        simp [evOpenActive, evSyn1, evSyn2] at h
      | i + 4 => simp [r3c9PosLog] at hi
    · intro i _ _ _ hi
      match i with
      | 0 | 1 | 2 | 3 | i + 4 => simp [r3c9PosLog] at hi
    · intro i nm₁ nm₂ p hne h1 h2
      have hrec : ∀ nm, (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs ≠ [] →
          (nm = 1 ∧ (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs = [p1]) ∨
          (nm = 2 ∧ (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs = [p2]) := by
        intro nm hnonempty
        cases nm with
        | zero => simp [recordAt, stateOf, current, r3c9PosCs] at hnonempty
        | succ n =>
          cases n with
          | zero =>
            left; refine ⟨rfl, ?_⟩
            match i with
            | 0 =>
              have h0 : (recordAt r3c9PosCs (r3c9PosLog.take 0) 1).tcbs = [] := rfl
              rw [h0] at hnonempty; exact absurd rfl hnonempty
            | 1 => rfl
            | i + 2 =>
              have hsub : (subLog 1 (r3c9PosLog.take (i + 2))).length = 2 := by
                match i with
                | 0 => rfl
                | 1 => rfl
                | n + 2 =>
                  rw [List.take_of_length_le (show r3c9PosLog.length ≤ n + 2 + 2 by
                    simp [r3c9PosLog])]
                  rfl
              have hproj : proj (entries [(evOpenActive p1 1).ev, evSyn1.ev]) = [.sent syn1Tx] := rfl
              have hp : phase exWireAgreed [.sent syn1Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
              simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append,
                List.take_succ_cons, List.take_nil, hproj, ended_sent_syn, hp]
              rfl
          | succ m =>
            cases m with
            | zero =>
              right; refine ⟨rfl, ?_⟩
              match i with
              | 0 =>
                have h0 : (recordAt r3c9PosCs (r3c9PosLog.take 0) 2).tcbs = [] := rfl
                rw [h0] at hnonempty; exact absurd rfl hnonempty
              | 1 =>
                have h1 : (recordAt r3c9PosCs (r3c9PosLog.take 1) 2).tcbs = [] := rfl
                rw [h1] at hnonempty; exact absurd rfl hnonempty
              | 2 =>
                have h2 : (recordAt r3c9PosCs (r3c9PosLog.take 2) 2).tcbs = [] := rfl
                rw [h2] at hnonempty; exact absurd rfl hnonempty
              | 3 => rfl
              | i + 4 =>
                have hsub : (subLog 2 (r3c9PosLog.take (i + 4))).length = 2 := by
                  rw [List.take_of_length_le (show r3c9PosLog.length ≤ i + 4 by
                    simp [r3c9PosLog])]
                  rfl
                have hproj : proj (entries [(evOpenActive p2 2).ev, evSyn2.ev]) = [.sent syn2Tx] := rfl
                have hp : phase exWireAgreed [.sent syn2Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
                simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append,
                  List.take_succ_cons, List.take_nil, hproj, ended_sent_syn, hp]
                rfl
            | succ _ => simp [recordAt, stateOf, current, r3c9PosCs] at hnonempty
      rcases hrec nm₁ (List.ne_nil_of_mem h1) with ⟨rfl, ht1⟩ | ⟨rfl, ht1⟩ <;>
      rcases hrec nm₂ (List.ne_nil_of_mem h2) with ⟨rfl, ht2⟩ | ⟨rfl, ht2⟩
      · exact hne rfl
      · rw [ht1, List.mem_singleton] at h1; rw [ht2, List.mem_singleton] at h2
        exact p1_ne_p2 (h1.symm.trans h2)
      · rw [ht1, List.mem_singleton] at h1; rw [ht2, List.mem_singleton] at h2
        exact p1_ne_p2 (h2.symm.trans h1)
      · exact hne rfl
    · intro i nm x _ _ _ _ p hi hev hpair nm' hne' hmem
      match i with
      | 0 =>
        simp only [r3c9PosLog, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at hi
        rcases hi with ⟨rfl, rfl⟩
        cases nm' with
        | zero => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
        | succ n =>
          cases n with
          | zero => exact hne' rfl
          | succ m =>
            cases m with
            | zero =>
              have h0 : (recordAt r3c9PosCs (r3c9PosLog.take 0) 2).tcbs = [] := rfl
              rw [h0] at hmem; cases hmem
            | succ _ => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
      | 1 =>
        simp only [r3c9PosLog, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, HostEv.conn.injEq] at hi
        rcases hi with ⟨-, rfl⟩; simp [evSyn1] at hev
      | 2 =>
        simp only [r3c9PosLog, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, HostEv.conn.injEq] at hi
        rcases hi with ⟨rfl, rfl⟩
        have hp2 : p = p2 := by
          rcases hpair with h | ⟨c, hinc, rfl⟩
          · simp [evOpenActive] at h; exact h.symm
          · simp [subLog, r3c9PosLog, r3c9PosCs, incAt] at hinc; subst hinc; rfl
        subst hp2
        cases nm' with
        | zero => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
        | succ n =>
          cases n with
          | zero =>
            rw [r3c9Pos_recordAt_1_after_2, List.mem_singleton] at hmem
            exact p1_ne_p2 hmem.symm
          | succ m =>
            cases m with
            | zero => exact hne' rfl
            | succ _ => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
      | 3 =>
        simp only [r3c9PosLog, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, HostEv.conn.injEq] at hi
        rcases hi with ⟨-, rfl⟩; simp [evSyn2] at hev
      | i + 4 => simp [r3c9PosLog] at hi
    · -- ToListenOk (neither incarnation is ended)
      intro nm hnm idx c hget hend
      simp only [r3c9PosLog, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl <;>
      · simp only [r3c9PosCs] at hget
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          rw [← hget] at hend
          exact absurd hend (by decide +kernel)
        | succ _ => simp at hget
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ List.Pairwise.nil)))
      · intro b hb ta tb hta htb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;>
        · simp [HostEv.time, Ev.time, Entry.time, evOpenActive, evSyn1, evSyn2,
            syn1Tx, exWireSend, syn2Tx] at hta htb
          omega
      · intro b hb ta tb hta htb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;>
        · simp [HostEv.time, Ev.time, Entry.time, evOpenActive, evSyn1, evSyn2,
            syn1Tx, exWireSend, syn2Tx] at hta htb
          omega
      · intro b hb ta tb hta htb
        simp only [List.mem_singleton] at hb; subst hb
        simp [HostEv.time, Ev.time, Entry.time, evOpenActive, evSyn2, syn2Tx] at hta htb
        omega
      · intro _ hb; cases hb
    · intro i nm x t hi hev
      match i with
      | 0 | 1 | 2 | 3 =>
        simp [r3c9PosLog] at hi; rcases hi with ⟨-, rfl⟩
        simp [evOpenActive, evSyn1, evSyn2] at hev
      | i + 4 => simp [r3c9PosLog] at hi
    · refine (cookieOpensOk_none_iff _ _).mpr ?_
      intro i nm x e hi hev
      match i with
      | 0 | 1 | 2 | 3 =>
        simp [r3c9PosLog] at hi; rcases hi with ⟨-, rfl⟩
        simp [evOpenActive, evSyn1, evSyn2] at hev
      | i + 4 => simp [r3c9PosLog] at hi

/-- Positive witness: two distinct live records (`nm = 1`
and `nm = 2`) owning different 4-tuples (`p1 ≠ p2`) with genuine `.openActive` +
wire `<SYN>` endpoint logs satisfy FULL `(HostForm.form ...).Allowed`. -/
theorem r3c9_pos_two_connections_allowed :
    (HostForm.form Unit (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg).Allowed r3c9PosLog ∧
    p1 ∈ (recordAt r3c9PosCs (r3c9PosLog.take 2) 1).tcbs ∧
    p1 ∈ (recordAt r3c9PosCs r3c9PosLog 1).tcbs ∧
    p2 ∈ (recordAt r3c9PosCs r3c9PosLog 2).tcbs ∧
    p1 ≠ p2 := by
  refine ⟨⟨r3c9PosCs, r3c9Pos_reads⟩, ?live1, ?live1End, ?live2End, p1_ne_p2⟩
  · rw [r3c9Pos_recordAt_1_after_2]; exact List.mem_singleton.mpr rfl
  · rw [r3c9Pos_recordAt_1_after_4]; exact List.mem_singleton.mpr rfl
  · rw [r3c9Pos_recordAt_2_after_4]; exact List.mem_singleton.mpr rfl

/-- Negative witness (1): two distinct records (`nm = 1` and `nm = 2`)
each starting with `.openActive` and sending `<SYN>` for the identical 4-tuple `p1`. -/
private def r3c9NegDupLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActive p1 2)
  , .conn 2 evSyn1At2 ]

/-- Negative witness 1: two distinct records (`1 ≠ 2`)
simultaneously holding live TCBs for `p1` are NOT `Allowed` for ANY `cs`. -/
theorem r3c9_neg_duplicate_four_tuple_not_allowed :
    ¬ (HostForm.form Unit (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg).Allowed r3c9NegDupLog := by
  rintro ⟨cs, hrecs, hrules⟩
  have hrr1 := hrecs 1 (by simp [r3c9NegDupLog, names])
  have hrr2 := hrecs 2 (by simp [r3c9NegDupLog, names])
  simp only [r3c9NegDupLog, subLog, ↓reduceIte, show ¬ ((2 : Nat) = 1) by decide,
    show ¬ ((1 : Nat) = 2) by decide] at hrr1 hrr2
  have ht1 : (recordAt cs (r3c9NegDupLog.take 4) 1).tcbs = [p1] := by
    unfold recordAt
    have hlen : (subLog 1 (r3c9NegDupLog.take 4)).length = 2 := rfl
    rw [hlen]
    exact recReads_openActive_syn_tcbs rfl rfl rfl (by decide +kernel) hrr1 _
  have ht2 : (recordAt cs (r3c9NegDupLog.take 4) 2).tcbs = [p1] := by
    unfold recordAt
    have hlen : (subLog 2 (r3c9NegDupLog.take 4)).length = 2 := rfl
    rw [hlen]
    exact recReads_openActive_syn_tcbs rfl rfl rfl (by decide +kernel) hrr2 _
  have huniq := hrules.2.2.1 4 1 2 p1 (by decide) (by rw [ht1]; exact List.mem_singleton.mpr rfl)
  exact huniq (by rw [ht2]; exact List.mem_singleton.mpr rfl)

/-- Negative witness (2): record `2` issues `.openActive` for `p1`
(with `x.pair = some p1`) while record `1` already holds a live TCB for `p1`. -/
private def r3c9NegOpenLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActive p1 2) ]

/-- Negative witness 2: record `2` issuing `.openActive`
for `p1` while record `1` holds a live TCB for `p1` is NOT `Allowed` for ANY `cs`. -/
theorem r3c9_neg_openActive_collision_not_allowed :
    ¬ (HostForm.form Unit (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg).Allowed r3c9NegOpenLog := by
  rintro ⟨cs, hrecs, hrules⟩
  have hrr1 := hrecs 1 (by simp [r3c9NegOpenLog, names])
  simp only [r3c9NegOpenLog, subLog, ↓reduceIte, show ¬ ((2 : Nat) = 1) by decide] at hrr1
  have ht1 : (recordAt cs (r3c9NegOpenLog.take 2) 1).tcbs = [p1] := by
    unfold recordAt
    have hlen : (subLog 1 (r3c9NegOpenLog.take 2)).length = 2 := rfl
    rw [hlen]
    exact recReads_openActive_syn_tcbs rfl rfl rfl (by decide +kernel) hrr1 _
  have hno := hrules.2.2.2.1 2 2 (evOpenActive p1 2) 2 (some addr1) false none p1
    rfl rfl (Or.inl rfl) 1 (by decide)
  exact hno (by rw [ht1]; exact List.mem_singleton.mpr rfl)

/-- Negative witness (3, `m1`): record `2` issues `.openActive` for `p1` with
`x.pair = none` while record `1` already holds a live TCB for `p1`. -/
private def r3c9NegOpenNoneLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActiveNone p1 2) ]

private def r3c9NegOpenNoneCs : Nat → List (Inc Unit)
  | 1 => [⟨⟨.fresh, exWireAgreed, [], [(evOpenActive p1 1).ev, evSyn1.ev]⟩, p1⟩]
  | 2 => [⟨⟨.fresh, exWireAgreed, [], [(evOpenActiveNone p1 2).ev]⟩, p1⟩]
  | _ => []

/-- `m1` negative witness (1): tagging record `2`'s `.openActive` with `x.pair = none`
no longer bypasses `HostForm.HostRules` when `cs 2` is for `p1`. -/
theorem r3c9_m1_neg_openActive_pair_none_violates_hostRules {mmsS : TcpProtoSpec.IpVersion → Nat} :
    ¬ HostRules mmsS r3c9NegOpenNoneLog r3c9NegOpenNoneCs := by
  intro h
  have hlive : p1 ∈ (recordAt r3c9NegOpenNoneCs (r3c9NegOpenNoneLog.take 2) 1).tcbs := by
    have hsub : (subLog 1 (r3c9NegOpenNoneLog.take 2)).length = 2 := rfl
    have hproj : proj (entries [(evOpenActive p1 1).ev, evSyn1.ev]) = [.sent syn1Tx] := rfl
    have hp : phase exWireAgreed [.sent syn1Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
    simp only [recordAt, hsub, stateOf, current, r3c9NegOpenNoneCs, List.nil_append,
      List.take_succ_cons, List.take_nil, hproj, ended_sent_syn, hp]
    exact List.mem_singleton.mpr rfl
  have hinc : incAt (r3c9NegOpenNoneCs 2) (subLog 2 (r3c9NegOpenNoneLog.take 2)).length =
      some ⟨⟨.fresh, exWireAgreed, [], [(evOpenActiveNone p1 2).ev]⟩, p1⟩ := rfl
  have hno := h.2.2.2.1 2 2 (evOpenActiveNone p1 2) 2 (some addr1) false none p1
    rfl rfl (Or.inr ⟨_, hinc, rfl⟩) 1 (by decide)
  exact hno hlive

/-- `m1` negative witness (2, full `Allowed` over ALL `cs`): record `2` issuing
`.openActive` for `p1` with `x.pair = none` while record `1` holds a live TCB for
`p1` is NOT `Allowed` for ANY `cs`. -/
theorem r3c9_m1_neg_openActive_pair_none_not_allowed :
    ¬ (HostForm.form Unit (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg).Allowed r3c9NegOpenNoneLog := by
  rintro ⟨cs, hrecs, hrules⟩
  have hrr1 := hrecs 1 (by simp [r3c9NegOpenNoneLog, names])
  have hrr2 := hrecs 2 (by simp [r3c9NegOpenNoneLog, names])
  simp only [r3c9NegOpenNoneLog, subLog, ↓reduceIte, show ¬ ((2 : Nat) = 1) by decide,
    show ¬ ((1 : Nat) = 2) by decide] at hrr1 hrr2
  have ht1 : (recordAt cs (r3c9NegOpenNoneLog.take 2) 1).tcbs = [p1] := by
    unfold recordAt
    have hlen : (subLog 1 (r3c9NegOpenNoneLog.take 2)).length = 2 := rfl
    rw [hlen]
    exact recReads_openActive_syn_tcbs rfl rfl rfl (by decide +kernel) hrr1 _
  obtain ⟨c2, hinc2, hpair2⟩ := recReads_openActiveNone_pair hrr2
  have hsub2len : (subLog 2 (r3c9NegOpenNoneLog.take 2)).length = 0 := rfl
  have hno := hrules.2.2.2.1 2 2 (evOpenActiveNone p1 2) 2 (some addr1) false none p1
    rfl rfl (Or.inr ⟨c2, by rw [hsub2len]; exact hinc2, hpair2⟩) 1 (by decide)
  exact hno (by rw [ht1]; exact List.mem_singleton.mpr rfl)

end R3Witnesses
end TcpProtoSpec
