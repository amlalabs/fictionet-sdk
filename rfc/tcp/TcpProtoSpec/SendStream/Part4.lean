import TcpProtoSpec.SendStream.Part3

namespace TcpProtoSpec.SendStream

open TcpProtoSpec
open PrivateHelpers

section Outstanding

namespace PrivateHelpers

theorem sndOctetsInv_step_sent {net : Network} {cfg : LocalConfig} {a : Agreed}
    {pre : List Event} (t : Tx)
    (hev_ok : EventOk net cfg a (pre, .sent t))
    (hih : SndOctetsInv a pre) :
    SndOctetsInv a (pre ++ [.sent t]) := by
  obtain ⟨hnone, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩ := hih
  set st := sndState a pre
  set st' := sndState a (pre ++ [.sent t])
  have hst'_eq : st' = sndStep a st (pre, .sent t) := ZeroWindow.sndState_append a pre (.sent t)
  have hfin'_eq := ourFinSeq_append pre (.sent t)
  have hps_id : peerSyn (pre ++ [.sent t]) = peerSyn pre := by
    unfold peerSyn rxs; rw [List.filterMap_append]; simp [Event.rx?]
  have hso_eq := sentOctets_snoc a pre (.sent t)
  have hsok := hev_ok.2.2.2.2.2.2
  have hsr := hsok.2.1
  have hdlen : t.seg.data.length ≤ 65535 := data_le hsok
  by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
  · have hst_id : st' = st := by rw [hst'_eq]; simp [sndStep, hskip]
    have hso_id : sentOctets a (pre ++ [.sent t]) = sentOctets a pre := by
      rw [hso_eq]; simp [show sndState a pre = st from rfl, hskip]
    have hfin_id : ourFinSeq (pre ++ [.sent t]) = ourFinSeq pre := by
      rw [hfin'_eq]
      cases hof : ourFinSeq pre with
      | some f => rfl
      | none =>
        rcases Bool.or_eq_true _ _ |>.mp hskip with hrst | hka
        · simp [hrst]
        · unfold keepAliveForm at hka
          have hnf : t.seg.header.flags.fin = false := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hka
            exact hka.1.1.1.1.2
          simp [hnf]
    unfold SndOctetsInv; dsimp only
    rw [show sndState a (pre ++ [.sent t]) = st from hst_id, hso_id, hps_id, hfin_id]
    refine ⟨fun hni => ?_, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnone hni
    have hrst_t : t.seg.header.flags.rst = true := by
      rcases Bool.or_eq_true _ _ |>.mp hskip with hr | hka
      · exact hr
      · unfold keepAliveForm at hka; rw [a2] at hka; simp at hka
    have hsyn_f := rst_no_syn hsr hrst_t
    have hos_id : ourSyns (pre ++ [.sent t]) = [] := by
      unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
      have : ourSyns pre = [] := a5
      unfold ourSyns txs at this
      rw [this]; simp [Event.tx?, Segment.isSyn, hsyn_f]
    refine ⟨a1, a2, a3, a4, hos_id, fun hend' hpa' => ?_⟩
    have hpa_pre : pendingAbort a pre = false := by
      by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
    have hany_rst : (owedReplies a pre).any (fun q =>
        match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
      unfold pendingAbort at hpa'
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hpa'
      simp only [List.dropLast_singleton, List.append_nil, hrst_t, Bool.true_and,
        Bool.not_eq_false'] at hpa'
      exact hpa'
    have hrem_mem : ∀ (xs : List Reply),
        xs.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true →
        ∃ o', removeAnsweredRst t.seg xs = some o' ∧ ∀ q ∈ o', q ∈ xs := by
      intro xs
      induction xs with
      | nil => intro h; simp at h
      | cons hd tl ih_r =>
        intro h
        cases hd with
        | rst orig =>
          unfold removeAnsweredRst
          by_cases hok : RstFormOk orig t.seg
          · exact ⟨tl, by simp [hok], fun q hq => List.mem_cons_of_mem _ hq⟩
          · simp only [hok, ↓reduceIte]
            have htl : tl.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
              simp only [List.any_cons, decide_eq_false hok, Bool.false_or] at h; exact h
            obtain ⟨o', ho', hsub⟩ := ih_r htl
            exact ⟨.rst orig :: o', by rw [ho']; rfl, fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub q hq')⟩
        | ack _ | ackData | synAck =>
          unfold removeAnsweredRst
          have htl : tl.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
            simp only [List.any_cons, Bool.false_or] at h; exact h
          obtain ⟨o', ho', hsub⟩ := ih_r htl
          exact ⟨_ :: o', by rw [ho']; rfl, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub q hq')⟩
    obtain ⟨o', ho', hsub⟩ := hrem_mem (owedReplies a pre) hany_rst
    have how'_eq : owedReplies a (pre ++ [.sent t]) = o' := by
      rw [owedReplies_snoc]; unfold TcpProtoSpec.owedStep
      cases h0 : owedReplies a pre with
      | nil => rw [h0] at hany_rst; simp at hany_rst
      | cons r rest =>
        rw [h0] at ho'
        cases hr_ack : r.isAck <;> simp [hrst_t, ho']
    rcases a6 hev_ok.2.1 hpa_pre with ⟨hps0, hall_rst⟩ | ⟨hrc0, o, how0⟩ | ⟨rsts, tail, hall_rst, how0⟩
    · left; exact ⟨hps0, fun q hq => hall_rst q (hsub q (how'_eq ▸ hq))⟩
    · rw [ended_snoc, hrc0] at hend'; simp at hend'
    · right; right
      have hrem_split : ∀ (rs : List Reply),
          (∀ q ∈ rs, ∃ o, q = .rst o) →
          ∀ o0, removeAnsweredRst t.seg (rs ++ .synAck :: tail) = some o0 →
          ∃ rs' tail', (∀ q ∈ rs', ∃ o, q = .rst o) ∧ o0 = rs' ++ .synAck :: tail' := by
        intro rs
        induction rs with
        | nil =>
          intro _ o0 h0
          simp only [List.nil_append, removeAnsweredRst] at h0
          cases h1 : removeAnsweredRst t.seg tail with
          | none => rw [h1] at h0; cases h0
          | some tl' =>
            rw [h1] at h0; cases h0
            exact ⟨[], tl', (fun _ h => by cases h), rfl⟩
        | cons hd tl ih_rs =>
          intro hall o0 h0
          obtain ⟨orig, rfl⟩ := hall hd List.mem_cons_self
          have hall_tl : ∀ q ∈ tl, ∃ o, q = .rst o := fun q hq => hall q (List.mem_cons_of_mem _ hq)
          simp only [List.cons_append, removeAnsweredRst] at h0
          by_cases hok : RstFormOk orig t.seg
          · simp only [hok, ↓reduceIte, Option.some.injEq] at h0
            exact ⟨tl, tail, hall_tl, h0.symm⟩
          · simp only [hok, ↓reduceIte] at h0
            cases h1 : removeAnsweredRst t.seg (tl ++ .synAck :: tail) with
            | none => rw [h1] at h0; cases h0
            | some o1 =>
              rw [h1] at h0; cases h0
              obtain ⟨rs', tail', hall', heq'⟩ := ih_rs hall_tl o1 h1
              refine ⟨.rst orig :: rs', tail', ?_, by simp [heq']⟩
              intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨orig, rfl⟩
              · exact hall' q hq'
      rw [how0] at ho'
      obtain ⟨rs', tail', hall', heq'⟩ := hrem_split rsts hall_rst o' ho'
      exact ⟨rs', tail', hall', how'_eq.trans heq'⟩
  · have hskip_f : (t.seg.header.flags.rst || keepAliveForm st t.seg) = false :=
      Bool.eq_false_iff.mpr hskip
    have hrst_f : t.seg.header.flags.rst = false := (Bool.or_eq_false_iff.mp hskip_f).1
    have hka_f : keepAliveForm st t.seg = false := (Bool.or_eq_false_iff.mp hskip_f).2
    have hseq_ok := hsr.1
    unfold SendSequenceOk at hseq_ok
    simp only [show sndState a pre = st from rfl, hka_f, Bool.false_eq_true, ↓reduceIte] at hseq_ok
    obtain ⟨hsyn_nofin, hdata_ok, hfin_ok⟩ := hseq_ok hrst_f
    have hdw := send_rules_data_window hsr
    unfold DataWindowOk at hdw
    simp only [show sndState a pre = st from rfl, hka_f, Bool.false_eq_true, ↓reduceIte] at hdw
    have hdw' := (hdw hrst_f).1
    have hseg_len_eq : t.seg.segLen =
        t.seg.data.length + (if t.seg.header.flags.syn then 1 else 0) +
          (if t.seg.header.flags.fin then 1 else 0) := by
      unfold Segment.segLen; omega
    have hseg_len_le : t.seg.segLen ≤ 65537 := by
      rw [hseg_len_eq]; cases t.seg.header.flags.syn <;> cases t.seg.header.flags.fin <;> simp <;> omega
    set e_seg : UInt32 := t.seg.header.seq + UInt32.ofNat t.seg.segLen
    set e_data : UInt32 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
    have he_seg_data : e_seg = e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0) := by
      dsimp only [e_seg, e_data]
      unfold Segment.firstDataSeq
      rw [hseg_len_eq]
      have h1nat : (1 : UInt32).toNat = 1 := rfl
      cases t.seg.header.flags.syn <;> cases t.seg.header.flags.fin <;>
        (apply u32_eq_of_toNat_eq; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          u32_add_toNat, u32_ofNat_toNat, h1nat]; omega)
    -- Helper: folding `sentOctets` preserves the per-octet bound whenever `e_data` is in range
    have hfold_ok : ∀ (una' nxt' : UInt32) (inside : Bool) (hs0 : List SentOctet),
        (nxt' - una').toNat ≤ 1073725442 →
        (∀ h ∈ hs0, 1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
          1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat) →
        (0 < t.seg.data.length →
          (∀ i < t.seg.data.length,
            let y := t.seg.firstDataSeq + UInt32.ofNat i
            hs0.any (fun h => h.seq == y) = true ∨
            (1 ≤ (e_data - una').toNat ∧ (e_data - una').toNat ≤ (nxt' - una').toNat))) →
        (0 < t.seg.data.length → le32 e_data nxt' = true) →
        ∀ h ∈ (List.range t.seg.data.length).foldl (fun hs i =>
          let y := t.seg.firstDataSeq + UInt32.ofNat i
          if hs.any (fun h => h.seq == y) then
            hs.map (fun h => if h.seq == y then
              { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e_data then e_data else h.keepUntil }
              else h)
          else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                        count := 1, originalInWindow := inside, keepUntil := e_data }]) hs0,
          1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
          1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat := by
      intro una' nxt' inside hs0 hnxt'_b hhs0 hmem_or hed_le
      have hstep : ∀ (xs : List Nat), (∀ i ∈ xs, i < t.seg.data.length) →
          ∀ (hs : List SentOctet), (∀ h ∈ hs, 1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
            1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat) →
          (∀ i < t.seg.data.length,
            let y := t.seg.firstDataSeq + UInt32.ofNat i
            hs.any (fun h => h.seq == y) = true ∨
            (1 ≤ (e_data - una').toNat ∧ (e_data - una').toNat ≤ (nxt' - una').toNat)) →
          ∀ h ∈ xs.foldl (fun hs i =>
            let y := t.seg.firstDataSeq + UInt32.ofNat i
            if hs.any (fun h => h.seq == y) then
              hs.map (fun h => if h.seq == y then
                { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e_data then e_data else h.keepUntil }
                else h)
            else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                          count := 1, originalInWindow := inside, keepUntil := e_data }]) hs,
            1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
            1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat := by
        intro xs
        induction xs with
        | nil => intro _ hs hinv _ h hh; exact hinv h hh
        | cons i rest ihx =>
          intro hxs hs hinv hor
          have hi : i < t.seg.data.length := hxs i List.mem_cons_self
          have hpos : 0 < t.seg.data.length := by omega
          simp only [List.foldl_cons]
          apply ihx (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
          · intro h hh
            by_cases hany : hs.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
            · simp only [hany, ↓reduceIte, List.mem_map] at hh
              obtain ⟨h0, hh0, rfl⟩ := hh
              obtain ⟨a1, a2, a3, a4⟩ := hinv h0 hh0
              by_cases heq : (h0.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
              · simp only [heq, ↓reduceIte]
                have hseq_eq : h0.seq = t.seg.firstDataSeq + UInt32.ofNat i := beq_iff_eq.mp heq
                by_cases hlt : lt32 h0.keepUntil e_data = true
                · simp only [hlt, ↓reduceIte]
                  have hed_seq : (e_data - h0.seq).toNat = t.seg.data.length - i := by
                    rw [hseq_eq]
                    have hsub : e_data - (t.seg.firstDataSeq + UInt32.ofNat i) =
                        UInt32.ofNat (t.seg.data.length - i) := by
                      dsimp only [e_data]
                      have hadd : t.seg.data.length = i + (t.seg.data.length - i) := by omega
                      have h1 : UInt32.ofNat t.seg.data.length =
                          UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                        apply u32_eq_of_toNat_eq
                        rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                        omega
                      rw [h1, ← u32_add_assoc]
                      exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                    rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                  have hlt_k := (lt32_iff h0.keepUntil e_data).mp hlt
                  have hle_ed := (le32_iff e_data nxt').mp (hed_le hpos)
                  have hsp1 := u32_sub_add_split una' h0.keepUntil e_data
                  have hsp2 := u32_sub_add_split una' e_data nxt'
                  have hsp3 := u32_sub_add_split h0.keepUntil e_data nxt'
                  have hsp4 := u32_sub_add_split una' h0.keepUntil nxt'
                  have hlt_kn : (nxt' - h0.keepUntil).toNat < 4294967296 := (nxt' - h0.keepUntil).toBitVec.isLt
                  have hlt_eu : (e_data - una').toNat < 4294967296 := (e_data - una').toBitVec.isLt
                  have hkn_eq : (nxt' - h0.keepUntil).toNat = (nxt' - una').toNat - (h0.keepUntil - una').toNat := by omega
                  have heu_le : (e_data - h0.keepUntil).toNat ≤ (nxt' - h0.keepUntil).toNat := by omega
                  have heu_eq : (e_data - una').toNat = (e_data - h0.keepUntil).toNat + (h0.keepUntil - una').toNat := by omega
                  exact ⟨by omega, by omega, by omega, by omega⟩
                · simp only [hlt]
                  exact ⟨a1, a2, a3, a4⟩
              · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                exact ⟨a1, a2, a3, a4⟩
            · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hh
              rcases hh with hh0 | rfl
              · exact hinv h hh0
              · have hed_b := (hor i hi).resolve_left hany
                have hed_seq : (e_data - (t.seg.firstDataSeq + UInt32.ofNat i)).toNat = t.seg.data.length - i := by
                  have hsub : e_data - (t.seg.firstDataSeq + UInt32.ofNat i) =
                      UInt32.ofNat (t.seg.data.length - i) := by
                    dsimp only [e_data]
                    have h1 : UInt32.ofNat t.seg.data.length =
                        UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                      omega
                    rw [h1, ← u32_add_assoc]
                    exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                  rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                dsimp only; rw [hed_seq]
                exact ⟨by omega, by omega, hed_b.1, hed_b.2⟩
          · intro j hj
            rcases hor j hj with hpre_any | hed_b
            · left
              obtain ⟨h0, hh0, hseq0⟩ := List.any_eq_true.mp hpre_any
              by_cases hany : hs.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
              · simp only [hany, ↓reduceIte, List.any_eq_true, List.mem_map]
                refine ⟨_, ⟨h0, hh0, rfl⟩, ?_⟩
                split <;> exact hseq0
              · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_append]
                exact ⟨h0, Or.inl hh0, hseq0⟩
            · exact Or.inr hed_b
      exact hstep (List.range t.seg.data.length) (fun i hi => List.mem_range.mp hi) hs0 hhs0
        (fun i hi => by
          have hpos : 0 < t.seg.data.length := by omega
          exact hmem_or hpos i hi)
    cases hiss : st.iss with
    | none =>
      obtain ⟨hso0, hsa0, hwnd0, hfin0, hos0, how_st⟩ := hnone hiss
      -- Since `st.iss = none` and `rst = false`, `t.seg.header.flags.syn` MUST be true!
      have hsyn_t : t.seg.header.flags.syn = true := by
        by_cases hsy : t.seg.header.flags.syn = true
        · exact hsy
        · exfalso
          have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
          have hsync := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).1
          have hps_t : (peerSyn pre).isSome = true := by
            unfold synced phase established at hsync
            rw [show sndState a pre = st from rfl, hsa0, hfin0, hos0] at hsync
            cases hps1 : (peerSyn pre).isSome <;> simp [hps1] at hsync ⊢
          have hpa_pre : pendingAbort a pre = false := by
            by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
          rcases how_st hev_ok.2.1 hpa_pre with ⟨hps_f, _⟩ | ⟨_, o, how0⟩ | ⟨rsts, tail, hall_rst, how0⟩
          · rw [hps_t] at hps_f; cases hps_f
          · have hor := hsr.2.2.1; rw [how0] at hor
            simp only [Replies.retryAckForm_of_no_syn hos0, Bool.false_eq_true, or_false] at hor
            rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
            · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; rw [hrst_f] at hrep; cases hrep.2.2.2.1
            · rw [hrst_f] at h1; cases h1
            · rw [hrst_f] at h1; cases h1
          · have hor := hsr.2.2.1; rw [how0] at hor
            cases rsts with
            | nil =>
              simp only [List.nil_append] at hor
              simp only [Replies.retryAckForm_of_no_syn hos0, Bool.false_eq_true, or_false] at hor
              rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
              · unfold TcpProtoSpec.ReplyOk at hrep; rw [hsy_f] at hrep; cases hrep.1
              · rw [hrst_f] at h1; cases h1
              · rw [hrst_f] at h1; cases h1
            | cons hd tl =>
              obtain ⟨orig, rfl⟩ := hall_rst hd List.mem_cons_self
              simp only [List.cons_append] at hor
              simp only [Replies.retryAckForm_of_no_syn hos0, Bool.false_eq_true, or_false] at hor
              rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
              · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; rw [hrst_f] at hrep; cases hrep.2.2.2.1
              · rw [hrst_f] at h1; cases h1
              · rw [hrst_f] at h1; cases h1
      have hnofin : t.seg.header.flags.fin = false := hsyn_nofin hsyn_t
      have hfin'_none : ourFinSeq (pre ++ [.sent t]) = none := by
        rw [hfin'_eq, hfin0]; simp [hnofin]
      have hst'_val : st' =
          { st with
            iss := some t.seg.header.seq
            nxt := e_seg
            una := t.seg.header.seq
            maxWnd := st'.maxWnd } := by
        rw [hst'_eq]; simp [sndStep, hskip_f, hiss, Segment.isSyn, hsyn_t, e_seg]
      have hnxt_sub : (e_seg - t.seg.header.seq).toNat = t.seg.segLen := by
        dsimp only [e_seg]
        rw [u32_add_sub_cancel_left, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
      have he_data_eq : e_data = e_seg := by
        rw [he_seg_data, hnofin]; simp only [Bool.false_eq_true, ↓reduceIte, show UInt32.ofNat 0 = 0 from rfl]
        exact (u32_add_zero e_data).symm
      unfold SndOctetsInv; dsimp only
      rw [show sndState a (pre ++ [.sent t]) = st' from rfl, hst'_val, hps_id, hfin'_none]
      refine ⟨(fun h => by cases h),
        (fun iss' h => ⟨(fun _ => ⟨(by obtain rfl := Option.some.inj h; rfl), (by rw [hnxt_sub, hseg_len_eq, hsyn_t]; simp; omega)⟩),
          (fun _ => by obtain rfl := Option.some.inj h; rfl)⟩),
        (fun h => by rw [hsa0] at h; cases h),
        (fun _ h => by cases h),
        (fun _ _ _ h => by rw [hwnd0] at h; cases h),
        (fun _ => ⟨(by rw [hnxt_sub]; omega), ?_⟩)⟩
      dsimp only at hso_eq
      rw [hso_eq, show sndState a pre = st from rfl, hskip_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply hfold_ok t.seg.header.seq e_seg _ (sentOctets a pre) (by rw [hnxt_sub]; omega)
        (fun h hh => by rw [hso0] at hh; cases hh)
      · intro hpos _ _
        right
        rw [he_data_eq, hnxt_sub]
        exact ⟨by rw [hseg_len_eq]; omega, le_rfl⟩
      · intro _
        rw [he_data_eq]
        exact (le32_iff _ _).mpr (by simp)
    | some iss =>
      have hiss_some : st.iss.isSome = true := by rw [hiss]; rfl
      obtain ⟨hnxt_le, hheld⟩ := hsome hiss_some
      have hst'_val : st' = { st with nxt := if lt32 st.nxt e_seg then e_seg else st.nxt } := by
        rw [hst'_eq]; simp [sndStep, hskip_f, hiss, e_seg]
      have hst'_iss : st'.iss = some iss := by rw [hst'_val, hiss]
      have hst'_una : st'.una = st.una := by rw [hst'_val]
      have hst'_wnd : st'.wnd = st.wnd := by rw [hst'_val]
      have hst'_sa : st'.synAcked = st.synAcked := by rw [hst'_val]
      have hst'_nxt : st'.nxt = if lt32 st.nxt e_seg then e_seg else st.nxt := by rw [hst'_val]
      -- Helper: bound on `(st'.nxt - st.una).toNat` and `ourFinSeq` preservation
      have hmain_nxt :
          (∀ f, ourFinSeq (pre ++ [.sent t]) = some f → st'.nxt = f + 1) ∧
          (st'.nxt - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) ∧
          (st.nxt - st.una).toNat ≤ (st'.nxt - st.una).toNat ∧
          (0 < t.seg.data.length →
            le32 e_data st'.nxt = true ∧
            (∀ i < t.seg.data.length,
              let y := t.seg.firstDataSeq + UInt32.ofNat i
              (sentOctets a pre).any (fun h => h.seq == y) = true ∨
              (1 ≤ (e_data - st.una).toNat ∧ (e_data - st.una).toNat ≤ (st'.nxt - st.una).toNat))) := by
        -- First bound `(e_data - st.una)` when `0 < t.seg.data.length`
        have he_data_bound : 0 < t.seg.data.length →
            (e_data - st.una).toNat ≤ max (st.nxt - st.una).toNat 1073725441 ∨
            (∃ h ∈ sentOctets a pre, h.seq = t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) := by
          intro hpos
          have hlast_ok := hdw' (t.seg.data.length - 1) (by omega)
          set y_last := t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)
          have hed_last : e_data = y_last + 1 := by
            dsimp only [e_data, y_last]
            have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
              apply u32_eq_of_toNat_eq
              rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
            rw [h1, u32_add_assoc]
          cases hpw : peerAckWindow a pre with
          | none =>
            rw [hpw] at hlast_ok
            have hsyn_t : t.seg.header.flags.syn = true := hlast_ok
            have hwnd_none : st.wnd = none := by
              unfold peerAckWindow at hpw
              rw [show sndState a pre = st from rfl] at hpw
              cases hw0 : st.wnd with
              | none => rfl
              | some _ => rw [hw0] at hpw; cases hpw
            have huna_iss : st.una = iss := (hiss_eq iss hiss).2 hwnd_none
            have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsyn_t iss hiss
            have hed_val : (e_data - st.una).toNat = 1 + t.seg.data.length := by
              dsimp only [e_data]; unfold Segment.firstDataSeq
              simp only [hsyn_t, ↓reduceIte, hseq_iss, huna_iss]
              have h1 : iss + 1 + UInt32.ofNat t.seg.data.length - iss =
                  UInt32.ofNat (1 + t.seg.data.length) := by
                have h2 : UInt32.ofNat (1 + t.seg.data.length) = 1 + UInt32.ofNat t.seg.data.length := by
                  apply u32_eq_of_toNat_eq
                  rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (1 + _) % _; omega
                rw [h2, u32_add_assoc]; exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
              rw [h1, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
            left; omega
          | some pw =>
            rw [hpw] at hlast_ok
            unfold peerAckWindow at hpw
            rw [show sndState a pre = st from rfl] at hpw
            cases hw0 : st.wnd with
            | none => rw [hw0] at hpw; cases hpw
            | some w3 =>
              rw [hw0] at hpw
              simp only [Option.map_some, Option.some.injEq] at hpw
              subst hpw
              have hw_le := hwnd_le w3.1 w3.2.1 w3.2.2 hw0
              rcases hlast_ok with h1 | ⟨h1, h2, _⟩ | ⟨hsb, _, _⟩
              · left
                have : (e_data - st.una).toNat = (y_last - st.una).toNat + 1 := by
                  rw [hed_last]
                  have hsp : (y_last + 1 - st.una).toNat = ((y_last - st.una).toNat + 1) % 4294967296 := by
                    rw [u32_add_sub_assoc, u32_add_toNat]; rfl
                  rw [hsp, Nat.mod_eq_of_lt (by omega)]
                omega
              · left
                have : (e_data - st.una).toNat = 1 := by
                  rw [hed_last, u32_add_sub_assoc, u32_add_toNat, h2]; rfl
                omega
              · right
                unfold sentBefore at hsb
                obtain ⟨h, hh, heq⟩ := List.any_eq_true.mp hsb
                exact ⟨h, hh, beq_iff_eq.mp heq⟩
        -- Notice `y_last = h.seq` also implies `(e_data - st.una)` is either `≤ st.nxt - st.una` or wrapped near `2^32`!
        have he_seg_ok : (st'.nxt - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) ∧
            (st.nxt - st.una).toNat ≤ (st'.nxt - st.una).toNat ∧
            (∀ f, ourFinSeq (pre ++ [.sent t]) = some f → st'.nxt = f + 1) := by
          -- Split on whether `ourFinSeq pre` was already `some f`
          cases hof : ourFinSeq pre with
          | some f =>
            have hfin'_same : ourFinSeq (pre ++ [.sent t]) = some f := by rw [hfin'_eq, hof]
            have hnxt_f : st.nxt = f + 1 := (hfin_nxt f hof).2.1
            have hps_f : (peerSyn pre).isSome = true := (hfin_nxt f hof).2.2
            -- `st.nxt` CANNOT advance when `ourFinSeq pre = some f`!
            have hnot_lt : lt32 st.nxt e_seg = false := by
              by_cases hft : t.seg.header.flags.fin = true
              · have hfeq : finSeqOf t.seg = f := by
                  have := hfin_ok hft; rw [hof] at this; exact this
                have he_eq : e_seg = f + 1 := by
                  dsimp only [e_seg]; rw [← hfeq]; unfold finSeqOf
                  have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                  apply u32_eq_of_toNat_eq
                  rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                  show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                  omega
                rw [hnxt_f, he_eq]; exact lt32_self _
              · have hft_f : t.seg.header.flags.fin = false := Bool.eq_false_iff.mpr hft
                by_cases hpos : 0 < t.seg.data.length
                · have hlast := (hdata_ok (t.seg.data.length - 1) (by omega)).2 f hof
                  have he_eq : e_seg = (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) + 1 := by
                    rw [he_seg_data, hft_f]
                    simp only [Bool.false_eq_true, ↓reduceIte, e_data, show UInt32.ofNat 0 = 0 from rfl, u32_add_zero]
                    have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                    rw [h1, u32_add_assoc]
                  rw [hnxt_f, he_eq]
                  have hlt_f := (lt32_iff _ _).mp hlast
                  have hdiff : (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1) + 1 - (f + 1)).toNat =
                      (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1) - f).toNat := by
                    rw [u32_add_sub_add_right]
                  rw [Bool.eq_false_iff]; intro hc
                  have hlt_c := (lt32_iff _ _).mp hc
                  rw [hdiff] at hlt_c
                  have hsum := u32_sub_add_split f (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) f
                  have h0 : (f - f).toNat = 0 := by simp
                  rw [h0] at hsum; omega
                · have hd0 : t.seg.data.length = 0 := by omega
                  by_cases hsy : t.seg.header.flags.syn = true
                  · by_cases hack : t.seg.header.flags.ack = true
                    · have hnsa : st.synAcked = false := (hsr.2.2.2.2.2.1 hsy hack).2.1
                      have huna_iss : st.una = iss := ((hiss_eq iss hiss).1 hnsa).1
                      have hnxt_pos : 1 ≤ (st.nxt - iss).toNat := by
                        rw [← huna_iss]; exact ((hiss_eq iss hiss).1 hnsa).2
                      have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsy iss hiss
                      have he_eq : e_seg = iss + 1 := by
                        dsimp only [e_seg]; rw [hseq_iss, hseg_len_eq, hd0, hsy, hft_f]; simp
                      rw [he_eq, Bool.eq_false_iff]; intro hc
                      have hlt_c := (lt32_iff _ _).mp hc
                      have hsp := u32_sub_add_split iss st.nxt (iss + 1)
                      have h1 : (iss + 1 - iss).toNat = 1 := by
                        rw [u32_add_sub_cancel_left]; rfl
                      have hnxt_b : (st.nxt - iss).toNat ≤ 1073725442 := by
                        rw [← huna_iss]; cases hof0 : (ourFinSeq pre).isSome <;> simp [hof0] at hnxt_le <;> omega
                      rw [h1] at hsp; omega
                    · exfalso
                      have hph := hsr.2.2.2.2.1 hsy (Bool.eq_false_iff.mpr hack)
                      unfold phase at hph
                      rcases hph with hph | hph <;>
                        (cases h1 : established a pre <;> cases hof1 : (ourFinSeq pre).isSome <;> simp [h1, hps_f, hof1] at hph)
                  · have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
                    have hle_seq := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                    have he_eq : e_seg = t.seg.header.seq := by
                      dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft_f]; simp
                    rw [he_eq, Bool.eq_false_iff]; intro hc
                    have h1 := (lt32_iff st.nxt t.seg.header.seq).mp hc
                    have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                    have hsp := u32_sub_add_split st.nxt t.seg.header.seq st.nxt
                    have h0 : (st.nxt - st.nxt).toNat = 0 := by simp
                    rw [h0] at hsp; omega
            have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, hnot_lt]; rfl
            rw [hnxt_eq, hfin'_same]
            exact ⟨by simpa [hof] using hnxt_le, le_rfl, fun f' hf' => by obtain rfl := Option.some.inj hf'; exact hnxt_f⟩
          | none =>
            have hnxt_le0 : (st.nxt - st.una).toNat ≤ 1073725441 := by simpa [hof] using hnxt_le
            by_cases hlt : lt32 st.nxt e_seg = true
            · have hnxt_eq : st'.nxt = e_seg := by rw [hst'_nxt, hlt]; rfl
              have hlt_v := (lt32_iff st.nxt e_seg).mp hlt
              -- Bound `(e_seg - st.una).toNat`
              have he_seg_b : (e_seg - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) := by
                by_cases hpos : 0 < t.seg.data.length
                · rcases he_data_bound hpos with hle_ed | ⟨h0, hh0, hseq0⟩
                  · have hfin_add : (e_seg - st.una).toNat ≤ (e_data - st.una).toNat + (if t.seg.header.flags.fin then 1 else 0) := by
                      rw [he_seg_data]
                      have hsp : (e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0) - st.una).toNat =
                          ((e_data - st.una).toNat + (if t.seg.header.flags.fin then 1 else 0)) % 4294967296 := by
                        rw [u32_add_sub_assoc, u32_add_toNat, u32_ofNat_toNat]
                        cases t.seg.header.flags.fin <;> simp
                      rw [hsp, Nat.mod_eq_of_lt (by cases t.seg.header.flags.fin <;> simp <;> omega)]
                    cases hft : t.seg.header.flags.fin
                    · simp only [hft, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfin_add
                      omega
                    · have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                        rw [hfin'_eq, hof]; simp [hft, hrst_f]
                      simp only [hof', ↓reduceIte]
                      simp only [hft, ↓reduceIte] at hfin_add
                      omega
                  · -- `y_last = h0.seq` for `h0 ∈ sentOctets a pre`
                    obtain ⟨b1, b2, b3, b4⟩ := hheld h0 hh0
                    have hed_last : e_data = h0.seq + 1 := by
                      rw [hseq0]; dsimp only [e_data]
                      have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                        apply u32_eq_of_toNat_eq
                        rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                      rw [h1, u32_add_assoc]
                    -- `(h0.keepUntil - h0.seq) ≥ 1`, so `e_data = h0.seq + 1` satisfies `le32 e_data h0.keepUntil`!
                    have hle_ed_nxt : le32 e_data st.nxt = true := by
                      rw [le32_iff, hed_last]
                      have hsp1 := u32_sub_add_split (h0.seq + 1) h0.keepUntil st.nxt
                      have hsp2 := u32_sub_add_split st.una h0.keepUntil st.nxt
                      have hsp3 := u32_sub_add_split h0.seq (h0.seq + 1) h0.keepUntil
                      have h1 : (h0.seq + 1 - h0.seq).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
                      have hlt1 : (st.nxt - h0.keepUntil).toNat < 4294967296 := (st.nxt - h0.keepUntil).toBitVec.isLt
                      have hlt2 : (h0.keepUntil - (h0.seq + 1)).toNat < 4294967296 := (h0.keepUntil - (h0.seq + 1)).toBitVec.isLt
                      rw [h1] at hsp3
                      have hku_nxt : (st.nxt - h0.keepUntil).toNat = (st.nxt - st.una).toNat - (h0.keepUntil - st.una).toNat := by omega
                      have h1_ku : (h0.keepUntil - (h0.seq + 1)).toNat = (h0.keepUntil - h0.seq).toNat - 1 := by omega
                      omega
                    cases hft : t.seg.header.flags.fin with
                    | false =>
                      exfalso
                      have he_eq : e_seg = e_data := by
                        rw [he_seg_data, hft]; simp only [Bool.false_eq_true, ↓reduceIte, show UInt32.ofNat 0 = 0 from rfl]; exact u32_add_zero _
                      rw [he_eq] at hlt_v
                      have h2 := (le32_iff e_data st.nxt).mp hle_ed_nxt
                      have hsp := u32_sub_add_split st.nxt e_data st.nxt
                      have h0' : (st.nxt - st.nxt).toNat = 0 := by simp
                      rw [h0'] at hsp; omega
                    | true =>
                      have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                        rw [hfin'_eq, hof]; simp [hft, hrst_f]
                      simp only [hof', ↓reduceIte]
                      have he_eq : e_seg = e_data + 1 := by rw [he_seg_data, hft]; simp
                      have h2 := (le32_iff e_data st.nxt).mp hle_ed_nxt
                      have hsp := u32_sub_add_split st.nxt e_data (e_data + 1)
                      have h1 : (e_data + 1 - e_data).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
                      rw [he_eq] at hlt_v ⊢
                      have hsp2 := u32_sub_add_split st.una st.nxt (e_data + 1)
                      have hstep1 : (e_data + 1 - st.nxt).toNat = 1 := by
                        have hsp3 := u32_sub_add_split e_data st.nxt (e_data + 1)
                        rw [h1] at hsp3; omega
                      omega
                · -- `t.seg.data.length = 0`
                  have hd0 : t.seg.data.length = 0 := by omega
                  by_cases hsy : t.seg.header.flags.syn = true
                  · have hnf : t.seg.header.flags.fin = false := hsyn_nofin hsy
                    have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsy iss hiss
                    have hnsa : st.synAcked = false := by
                      by_cases hack : t.seg.header.flags.ack = true
                      · exact (hsr.2.2.2.2.2.1 hsy hack).2.1
                      · have hph := hsr.2.2.2.2.1 hsy (Bool.eq_false_iff.mpr hack)
                        by_contra hsa
                        have hps := hsyn_ps (Bool.eq_true_of_not_eq_false hsa)
                        unfold phase at hph
                        rcases hph with hph | hph <;>
                          (cases h1 : established a pre <;> cases hof1 : (ourFinSeq pre).isSome <;> simp [h1, hps, hof1] at hph)
                    have huna_iss : st.una = iss := ((hiss_eq iss hiss).1 hnsa).1
                    have he_val : (e_seg - st.una).toNat = 1 := by
                      dsimp only [e_seg]; rw [hseq_iss, huna_iss, hseg_len_eq, hd0, hsy, hnf]
                      simp [u32_add_sub_cancel_left]
                    omega
                  · have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
                    have hle_seq := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                    cases hft : t.seg.header.flags.fin with
                    | false =>
                      exfalso
                      have he_eq : e_seg = t.seg.header.seq := by
                        dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft]; simp
                      rw [he_eq] at hlt_v
                      have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                      have hsp := u32_sub_add_split st.nxt t.seg.header.seq st.nxt
                      have h0' : (st.nxt - st.nxt).toNat = 0 := by simp
                      rw [h0'] at hsp; omega
                    | true =>
                      have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                        rw [hfin'_eq, hof]; simp [hft, hrst_f]
                      simp only [hof', ↓reduceIte]
                      have he_eq : e_seg = t.seg.header.seq + 1 := by
                        dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft]; simp
                      have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                      rw [he_eq] at hlt_v ⊢
                      have hsp2 := u32_sub_add_split st.una st.nxt (t.seg.header.seq + 1)
                      have hsp3 := u32_sub_add_split t.seg.header.seq st.nxt (t.seg.header.seq + 1)
                      have h1 : (t.seg.header.seq + 1 - t.seg.header.seq).toNat = 1 := by
                        rw [u32_add_sub_cancel_left]; rfl
                      rw [h1] at hsp3
                      omega
              have hgrow : (st.nxt - st.una).toNat ≤ (e_seg - st.una).toNat := by
                have hsp := u32_sub_add_split st.una st.nxt e_seg
                omega
              refine ⟨by rw [hnxt_eq]; exact he_seg_b, by rw [hnxt_eq]; exact hgrow, ?_⟩
              intro f hf
              rw [hfin'_eq, hof] at hf
              cases hft : t.seg.header.flags.fin with
              | false => simp [hft] at hf
              | true =>
                simp only [hft, hrst_f, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at hf
                rw [hnxt_eq, ← hf]
                dsimp only [e_seg]; unfold finSeqOf
                have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                apply u32_eq_of_toNat_eq
                rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                omega
            · have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, Bool.eq_false_iff.mpr hlt]; rfl
              refine ⟨by rw [hnxt_eq]; omega, by rw [hnxt_eq], ?_⟩
              intro f hf
              rw [hfin'_eq, hof] at hf
              cases hft : t.seg.header.flags.fin with
              | false => simp [hft] at hf
              | true =>
                exfalso
                have hle_f := hfin_ok hft
                rw [hof] at hle_f
                have he_eq : e_seg = finSeqOf t.seg + 1 := by
                  dsimp only [e_seg]; unfold finSeqOf
                  have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                  apply u32_eq_of_toNat_eq
                  rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                  show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                  omega
                have h1 := (le32_iff st.nxt (finSeqOf t.seg)).mp hle_f
                have hlt_e : lt32 st.nxt e_seg = true := by
                  rw [lt32_iff, he_eq, u32_add_sub_assoc, u32_add_toNat]
                  have hlt_b : (finSeqOf t.seg - st.nxt).toNat < 2147483647 := by
                    have hsy_f : t.seg.header.flags.syn = false := by
                      cases h : t.seg.header.flags.syn
                      · rfl
                      · have := hsyn_nofin h; rw [hft] at this; cases this
                    have hle_s := (le32_iff t.seg.header.seq st.nxt).mp (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                    have hfseq : finSeqOf t.seg = t.seg.header.seq + UInt32.ofNat t.seg.data.length := by
                      unfold finSeqOf; rw [hseg_len_eq, hsy_f, hft]; simp
                    rw [hfseq]
                    have hsp := u32_sub_add_split t.seg.header.seq st.nxt (t.seg.header.seq + UInt32.ofNat t.seg.data.length)
                    rw [u32_add_sub_cancel_left, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at hsp
                    have hlt_sub : (t.seg.header.seq + UInt32.ofNat t.seg.data.length - st.nxt).toNat < 4294967296 :=
                      (t.seg.header.seq + UInt32.ofNat t.seg.data.length - st.nxt).toBitVec.isLt
                    rw [hfseq] at h1
                    omega
                  have h1nat : (1 : UInt32).toNat = 1 := rfl
                  rw [h1nat, Nat.mod_eq_of_lt (by omega)]; omega
                exact hlt hlt_e
        refine ⟨he_seg_ok.2.2, he_seg_ok.1, he_seg_ok.2.1, fun hpos => ?_⟩
        have hle_ed_eseg : le32 e_data e_seg = true := by
          rw [le32_iff, he_seg_data, u32_add_sub_cancel_left, u32_ofNat_toNat]
          cases t.seg.header.flags.fin <;> decide
        have hle_ed_nxt' : le32 e_data st'.nxt = true := by
          by_cases hlt : lt32 st.nxt e_seg = true
          · have : st'.nxt = e_seg := by rw [hst'_nxt, hlt]; rfl
            rw [this]; exact hle_ed_eseg
          · have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, Bool.eq_false_iff.mpr hlt]; rfl
            rw [hnxt_eq]
            rcases he_data_bound hpos with hle_ed | ⟨h0, hh0, hseq0⟩
            · have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
                cases h0 : (ourFinSeq pre).isSome <;> simp [h0] at hnxt_le <;> omega
              have hed_b : (e_data - st.una).toNat ≤ 1073725442 := by omega
              rw [le32_iff]
              have hsp1 := u32_sub_add_split st.una e_data st.nxt
              have hsp2 := u32_sub_add_split st.una st.nxt e_data
              have hlt_a : (st.nxt - e_data).toNat < 4294967296 := (st.nxt - e_data).toBitVec.isLt
              have hlt_b : (e_data - st.nxt).toNat < 4294967296 := (e_data - st.nxt).toBitVec.isLt
              by_cases hle_u : (e_data - st.una).toNat ≤ (st.nxt - st.una).toNat
              · omega
              · exfalso
                have hlt_ed : lt32 st.nxt e_data = true := (lt32_iff _ _).mpr ⟨by omega, by omega⟩
                have hlt_eseg : lt32 st.nxt e_seg = true := by
                  rw [lt32_iff, he_seg_data]
                  have hsp3 := u32_sub_add_split st.nxt e_data (e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0))
                  rw [u32_add_sub_cancel_left, u32_ofNat_toNat] at hsp3
                  have h1 := (lt32_iff _ _).mp hlt_ed
                  cases hft : t.seg.header.flags.fin <;> simp [hft] at hsp3 ⊢ <;> omega
                exact hlt hlt_eseg
            · obtain ⟨b1, b2, b3, b4⟩ := hheld h0 hh0
              have hed_last : e_data = h0.seq + 1 := by
                rw [hseq0]; dsimp only [e_data]
                have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                  apply u32_eq_of_toNat_eq
                  rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                rw [h1, u32_add_assoc]
              rw [le32_iff, hed_last]
              have hsp1 := u32_sub_add_split (h0.seq + 1) h0.keepUntil st.nxt
              have hsp2 := u32_sub_add_split st.una h0.keepUntil st.nxt
              have hsp3 := u32_sub_add_split h0.seq (h0.seq + 1) h0.keepUntil
              have h1 : (h0.seq + 1 - h0.seq).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
              have hlt1 : (st.nxt - h0.keepUntil).toNat < 4294967296 := (st.nxt - h0.keepUntil).toBitVec.isLt
              have hlt2 : (h0.keepUntil - (h0.seq + 1)).toNat < 4294967296 := (h0.keepUntil - (h0.seq + 1)).toBitVec.isLt
              have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
                cases h0' : (ourFinSeq pre).isSome <;> simp [h0'] at hnxt_le <;> omega
              rw [h1] at hsp3
              have hku_nxt : (st.nxt - h0.keepUntil).toNat = (st.nxt - st.una).toNat - (h0.keepUntil - st.una).toNat := by omega
              have h1_ku : (h0.keepUntil - (h0.seq + 1)).toNat = (h0.keepUntil - h0.seq).toNat - 1 := by omega
              omega
        refine ⟨hle_ed_nxt', fun i hi => ?_⟩
        by_cases hany : (sentOctets a pre).any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
        · exact Or.inl hany
        · right
          have hdw_i := hdw' i hi
          set yi := t.seg.firstDataSeq + UInt32.ofNat i
          have hed_yi : (e_data - yi).toNat = t.seg.data.length - i := by
            dsimp only [e_data, yi]
            have hsub : t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length - (t.seg.firstDataSeq + UInt32.ofNat i) =
                UInt32.ofNat (t.seg.data.length - i) := by
              have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                apply u32_eq_of_toNat_eq
                rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; omega
              rw [h1, ← u32_add_assoc]
              exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
            rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
          have hed_range : 1 ≤ (e_data - st.una).toNat ∧ (e_data - st.una).toNat ≤ 1073790977 := by
            cases hpw : peerAckWindow a pre with
            | none =>
              rw [hpw] at hdw_i
              have hsyn_t : t.seg.header.flags.syn = true := hdw_i
              have hwnd_none : st.wnd = none := by
                unfold peerAckWindow at hpw; rw [show sndState a pre = st from rfl] at hpw
                cases hw0 : st.wnd with
                | none => rfl
                | some _ => rw [hw0] at hpw; cases hpw
              have huna_iss : st.una = iss := (hiss_eq iss hiss).2 hwnd_none
              have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsyn_t iss hiss
              have hed_val : (e_data - st.una).toNat = 1 + t.seg.data.length := by
                dsimp only [e_data]; unfold Segment.firstDataSeq
                simp only [hsyn_t, ↓reduceIte, hseq_iss, huna_iss]
                have h1 : iss + 1 + UInt32.ofNat t.seg.data.length - iss = UInt32.ofNat (1 + t.seg.data.length) := by
                  have h2 : UInt32.ofNat (1 + t.seg.data.length) = 1 + UInt32.ofNat t.seg.data.length := by
                    apply u32_eq_of_toNat_eq
                    rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (1 + _) % _; omega
                  rw [h2, u32_add_assoc]; exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                rw [h1, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
              omega
            | some pw =>
              rw [hpw] at hdw_i
              unfold peerAckWindow at hpw; rw [show sndState a pre = st from rfl] at hpw
              cases hw0 : st.wnd with
              | none => rw [hw0] at hpw; cases hpw
              | some w3 =>
                rw [hw0] at hpw; simp only [Option.map_some, Option.some.injEq] at hpw; subst hpw
                have hw_le := hwnd_le w3.1 w3.2.1 w3.2.2 hw0
                have hsp := u32_sub_add_split st.una yi e_data
                rcases hdw_i with h1 | ⟨_, h2, _⟩ | ⟨hsb, _, _⟩
                · omega
                · rw [h2] at hsp; omega
                · exact absurd hsb hany
          have hle_ed := (le32_iff _ _).mp hle_ed_nxt'
          have hnxt'_b : (st'.nxt - st.una).toNat ≤ 1073725442 := by
            have := he_seg_ok.1
            cases hof' : (ourFinSeq (pre ++ [.sent t])).isSome <;> simp [hof'] at this <;> omega
          have hsp := u32_sub_add_split st.una e_data st'.nxt
          exact ⟨hed_range.1, by omega⟩
      unfold SndOctetsInv; dsimp only
      rw [show sndState a (pre ++ [.sent t]) = st' from rfl, hps_id, hst'_iss, hst'_una, hst'_wnd, hst'_sa]
      refine ⟨(fun h => by cases h),
        (fun iss' h => by
          obtain rfl := Option.some.inj h
          exact ⟨fun hnsa => ⟨((hiss_eq iss hiss).1 hnsa).1,
            Nat.le_trans ((hiss_eq iss hiss).1 hnsa).2 hmain_nxt.2.2.1⟩,
            (hiss_eq iss hiss).2⟩),
        hsyn_ps,
        (fun f hf => ⟨rfl, hmain_nxt.1 f hf, ?_⟩),
        hwnd_le,
        (fun _ => ⟨hmain_nxt.2.1, ?_⟩)⟩
      · rw [hfin'_eq] at hf
        cases hof0 : ourFinSeq pre with
        | some f0 => exact (hfin_nxt f0 hof0).2.2
        | none =>
          rw [hof0] at hf
          cases hft : t.seg.header.flags.fin with
          | false => simp [hft] at hf
          | true =>
            have hsy_f : t.seg.header.flags.syn = false := by
              cases hsy : t.seg.header.flags.syn
              · rfl
              · have := hsyn_nofin hsy; rw [hft] at this; cases this
            have hsync := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).1
            unfold synced phase established at hsync
            cases hps0 : (peerSyn pre).isSome with
            | true => rfl
            | false =>
              rw [hps0] at hsync
              simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsync
              cases h0 : (ourSyns pre).isEmpty <;> simp [h0] at hsync
      dsimp only at hso_eq
      rw [hso_eq, show sndState a pre = st from rfl, hskip_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply hfold_ok st.una st'.nxt _ (sentOctets a pre) (by have := hmain_nxt.2.1; split at this <;> omega)
        (fun h hh => by obtain ⟨a1, a2, a3, a4⟩ := hheld h hh; exact ⟨a1, a2, a3, le_trans a4 hmain_nxt.2.2.1⟩)
        (fun hpos => (hmain_nxt.2.2.2 hpos).2)
        (fun hpos => (hmain_nxt.2.2.2 hpos).1)

end PrivateHelpers

end Outstanding

end TcpProtoSpec.SendStream
