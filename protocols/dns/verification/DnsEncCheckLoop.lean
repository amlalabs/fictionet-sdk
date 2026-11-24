import DnsEncCheckRec

/-! # The loops of `Message::emitter`'s checks

`check_questions_loop` expands each question name, which always passes on
names the encoder's walk accepts. `check_records_loop` runs `check_record`
on each record of a section and, by induction on the records left, folds
`recCheck` over them: it returns `Ok` exactly when the fold is `some`,
with the state the fold ends in. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncCheck

open DnsEncWalk DnsEncAccept DnsEncSender

theorem next_some_l {α : Type} (sl : Slice α) (i : Nat) (hi : i < sl.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨sl, i⟩ = ok (some (sl.val[i]'hi), ⟨sl, i + 1⟩) := by
  have : i < sl.len.val := by simpa [Slice.len] using hi
  simp only [core.slice.iter.IteratorSliceIter.next, this, ↓reduceDIte]
  rfl

theorem next_none_l {α : Type} (sl : Slice α) (i : Nat) (hi : ¬ i < sl.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨sl, i⟩ = ok (none, ⟨sl, i⟩) := by
  have : ¬ i < sl.len.val := by simpa [Slice.len] using hi
  simp only [core.slice.iter.IteratorSliceIter.next, this, ↓reduceDIte]

theorem into_iter_l {α : Type} (s : Slice α) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok ⟨s, 0⟩ := rfl

/-! ## One step of each loop -/

theorem q_step_ok (qs : Slice dns_message.Question) (i : Nat) (hi : i < qs.val.length)
    (bytes : Slice U8) (ch : dns_message.Chains) :
    dns_message.check_questions_loop ⟨qs, i⟩ bytes ch (core.result.Result.Ok ()) =
      (do let (r, c1) ← dns_message.expand_field (qs.val[i]'hi).name bytes ch
          let v1 ← core.result.Result.map
            dns_message.check_questions.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeTuple r ()
          dns_message.check_questions_loop ⟨qs, i + 1⟩ bytes c1 v1) := by
  conv_lhs => rw [dns_message.check_questions_loop, next_some_l qs i hi]
  simp only [bind_ok, core.result.Result.is_ok]
  rfl

theorem q_step_none (qs : Slice dns_message.Question) (i : Nat) (hi : ¬ i < qs.val.length)
    (bytes : Slice U8) (ch : dns_message.Chains) :
    dns_message.check_questions_loop ⟨qs, i⟩ bytes ch (core.result.Result.Ok ()) =
      ok (core.result.Result.Ok (), ch) := by
  conv_lhs => rw [dns_message.check_questions_loop, next_none_l qs i hi]
  simp only [bind_ok]
  rfl

theorem r_step_ok (rs : Slice dns_message.Record) (i : Nat) (hi : i < rs.val.length)
    (sct : dns_message.Section) (seen : dns_message.Seen) (bytes : Slice U8)
    (ch : dns_message.Chains) :
    dns_message.check_records_loop ⟨rs, i⟩ sct seen bytes ch (core.result.Result.Ok ()) =
      (do let (v1, s1, c1) ← dns_message.check_record (rs.val[i]'hi) sct seen bytes ch
          dns_message.check_records_loop ⟨rs, i + 1⟩ sct s1 bytes c1 v1) := by
  conv_lhs => rw [dns_message.check_records_loop, next_some_l rs i hi]
  simp only [bind_ok, core.result.Result.is_ok, ↓reduceIte]
  rfl

/-- An `Ok` record step whose check returns `res` and state `seen1`. -/
theorem r_step_res (rs : Slice dns_message.Record) (i : Nat) (hi : i < rs.val.length)
    (sct : dns_message.Section) (seen seen1 : dns_message.Seen) (bytes : Slice U8)
    (ch c1 : dns_message.Chains) (res : core.result.Result Unit dns_message.Error)
    (hcr : dns_message.check_record (rs.val[i]'hi) sct seen bytes ch = ok (res, seen1, c1)) :
    dns_message.check_records_loop ⟨rs, i⟩ sct seen bytes ch (core.result.Result.Ok ()) =
      dns_message.check_records_loop ⟨rs, i + 1⟩ sct seen1 bytes c1 res := by
  rw [r_step_ok rs i hi sct seen bytes ch, hcr]
  simp only [bind_ok]
  rfl

theorem r_step_err (rs : Slice dns_message.Record) (i : Nat) (hi : i < rs.val.length)
    (sct : dns_message.Section) (seen : dns_message.Seen) (bytes : Slice U8)
    (ch : dns_message.Chains) (e : dns_message.Error) :
    dns_message.check_records_loop ⟨rs, i⟩ sct seen bytes ch (core.result.Result.Err e) =
      dns_message.check_records_loop ⟨rs, i + 1⟩ sct seen bytes ch (core.result.Result.Err e) := by
  conv_lhs => rw [dns_message.check_records_loop, next_some_l rs i hi]
  simp only [bind_ok, core.result.Result.is_ok]
  rfl

theorem r_step_none (rs : Slice dns_message.Record) (i : Nat) (hi : ¬ i < rs.val.length)
    (sct : dns_message.Section) (seen : dns_message.Seen) (bytes : Slice U8)
    (ch : dns_message.Chains) (valid : core.result.Result Unit dns_message.Error) :
    dns_message.check_records_loop ⟨rs, i⟩ sct seen bytes ch valid = ok (valid, seen, ch) := by
  conv_lhs => rw [dns_message.check_records_loop, next_none_l rs i hi]
  simp only [bind_ok]
  rfl

/-! ## Questions -/

theorem questions_loop_spec (qs : Slice dns_message.Question) (bytes : Slice U8) :
    ∀ (n i : Nat) (ch : dns_message.Chains), qs.val.length - i = n →
      (∀ q ∈ qs.val.drop i, q.name.wire.end.val ≤ bytes.length ∧
        ∃ n' t, Dns.decodeName (spec bytes) [] q.name.wire.end.val q.name.wire.start.val =
          .ok (n', q.name.wire.end.val, t)) →
      dns_message.check_questions_loop ⟨qs, i⟩ bytes ch (core.result.Result.Ok ()) =
        ok (core.result.Result.Ok (), ch) := by
  intro n
  induction n with
  | zero =>
    intro i ch hn _
    have hi : ¬ i < qs.val.length := by omega
    exact q_step_none qs i hi bytes ch
  | succ n ih =>
    intro i ch hn hq
    have hi : i < qs.val.length := by omega
    have hmem : qs.val[i]'hi ∈ qs.val.drop i := by
      rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self
    obtain ⟨hend, n', t, hd⟩ := hq _ hmem
    obtain ⟨sz, -, hexp⟩ := DnsEncName.expand_field_flat (qs.val[i]'hi).name bytes ch hd hend
    have hmem2 : ∀ q ∈ qs.val.drop (i + 1), q ∈ qs.val.drop i := fun q hq' => by
      rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_of_mem _ hq'
    rw [q_step_ok qs i hi bytes ch, hexp]
    refine Eq.trans ?_ (ih (i + 1) ch (by omega) (fun q hq' => hq q (hmem2 q hq')))
    simp [bind_ok, core.result.Result.map,
      dns_message.check_questions.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeTuple.call_once]

theorem check_questions_spec (qs : Slice dns_message.Question) (bytes : Slice U8)
    (ch : dns_message.Chains)
    (hq : ∀ q ∈ qs.val, q.name.wire.end.val ≤ bytes.length ∧
      ∃ n' t, Dns.decodeName (spec bytes) [] q.name.wire.end.val q.name.wire.start.val =
        .ok (n', q.name.wire.end.val, t)) :
    dns_message.check_questions qs bytes ch = ok (core.result.Result.Ok (), ch) := by
  unfold dns_message.check_questions
  rw [into_iter_l, bind_ok]
  exact questions_loop_spec qs bytes qs.val.length 0 ch (by simp) (by simpa using hq)

/-! ## Records -/

theorem records_loop_spec (sct : dns_message.Section) (sec : Nat) (hs : SecOf sct sec)
    (rs : Slice dns_message.Record) (bytes : Slice U8)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hall : ∀ r ∈ rs.val, RecHyp bytes sec r) :
    ∀ (n i : Nat) (seen : dns_message.Seen) (st : St) (ch : dns_message.Chains)
      (valid : core.result.Result Unit dns_message.Error),
      rs.val.length - i = n → (valid = .Ok () → Mirror seen st) →
      ∃ valid' seen', dns_message.check_records_loop ⟨rs, i⟩ sct seen bytes ch valid =
          ok (valid', seen', ch) ∧
        (∀ e, valid = .Err e → valid' = .Err e) ∧
        (valid = .Ok () → ∀ st', (rs.val.drop i).foldlM (recCheck bytes sec) st = some st' →
          valid' = .Ok () ∧ Mirror seen' st') ∧
        (valid = .Ok () → (rs.val.drop i).foldlM (recCheck bytes sec) st = none →
          ∃ e, valid' = .Err e) := by
  intro n
  induction n with
  | zero =>
    intro i seen st ch valid hn hm
    have hi : ¬ i < rs.val.length := by omega
    have hdrop : rs.val.drop i = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨valid, seen, r_step_none rs i hi sct seen bytes ch valid, fun e he => he,
      fun hv st' hf => ?_, fun hv hf => ?_⟩
    · rw [hdrop] at hf
      simp only [List.foldlM_nil] at hf
      cases hf
      exact ⟨hv, hm hv⟩
    · rw [hdrop] at hf
      simp at hf
  | succ n ih =>
    intro i seen st ch valid hn hm
    have hi : i < rs.val.length := by omega
    have hdrop : rs.val.drop i = rs.val[i] :: rs.val.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hyp := hall _ (List.getElem_mem hi)
    have hdrop' : ∀ q ∈ rs.val.drop (i + 1), q ∈ rs.val.drop i := fun q hq' => by
      rw [hdrop]; exact List.mem_cons_of_mem _ hq'
    rcases valid with u | e
    · cases u
      have hm' : Mirror seen st := hm rfl
      obtain ⟨res, seen1, hcr, hnone, hsome⟩ :=
        check_record_spec _ sct sec hs seen st hm' bytes ch hmax hyp
      cases hrc : recCheck bytes sec st (rs.val[i]'hi) with
      | none =>
        obtain ⟨e, rfl⟩ := hnone hrc
        obtain ⟨v', s', hl, h1, -, -⟩ := ih (i + 1) seen1 st ch (.Err e) (by omega)
          (fun h => by cases h)
        refine ⟨v', s', (r_step_res rs i hi sct seen seen1 bytes ch ch _ hcr).trans hl,
          (fun e' he' => by cases he'),
          ⟨fun _ st' hf => ?_, fun _ _ => ⟨e, h1 e rfl⟩⟩⟩
        rw [hdrop, List.foldlM_cons, hrc] at hf
        simp at hf
      | some st1 =>
        obtain ⟨rfl, hmir⟩ := hsome st1 hrc
        obtain ⟨v', s', hl, -, h2, h3⟩ := ih (i + 1) seen1 st1 ch (.Ok ()) (by omega)
          (fun _ => hmir)
        refine ⟨v', s', (r_step_res rs i hi sct seen seen1 bytes ch ch _ hcr).trans hl,
          (fun e' he' => by cases he'), ⟨fun _ st' hf => ?_, fun _ hf => ?_⟩⟩
        · rw [hdrop, List.foldlM_cons, hrc] at hf
          exact h2 rfl st' hf
        · rw [hdrop, List.foldlM_cons, hrc] at hf
          exact h3 rfl hf
    · obtain ⟨v', s', hl, h1, -, -⟩ := ih (i + 1) seen st ch (.Err e) (by omega)
        (fun h => by cases h)
      refine ⟨v', s', ?_, fun e' he' => ?_, ⟨(fun hv => by cases hv), (fun hv => by cases hv)⟩⟩
      · rw [r_step_err rs i hi sct seen bytes ch e]
        exact hl
      · cases he'
        exact h1 _ rfl

theorem check_records_spec (sct : dns_message.Section) (sec : Nat) (hs : SecOf sct sec)
    (rs : Slice dns_message.Record) (seen : dns_message.Seen) (st : St)
    (hm : Mirror seen st) (bytes : Slice U8) (ch : dns_message.Chains)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hall : ∀ r ∈ rs.val, RecHyp bytes sec r) :
    ∃ valid' seen', dns_message.check_records rs sct seen bytes ch = ok (valid', seen', ch) ∧
      (∀ st', (rs.val).foldlM (recCheck bytes sec) st = some st' →
        valid' = .Ok () ∧ Mirror seen' st') ∧
      ((rs.val).foldlM (recCheck bytes sec) st = none → ∃ e, valid' = .Err e) := by
  unfold dns_message.check_records
  rw [into_iter_l, bind_ok]
  obtain ⟨v', s', hl, -, h2, h3⟩ := records_loop_spec sct sec hs rs bytes hmax hall
    rs.val.length 0 seen st ch (.Ok ()) (by simp) (fun _ => hm)
  refine ⟨v', s', ?_, ?_, ?_⟩
  · simpa using hl
  · intro st' hf
    simp only [List.drop_zero] at h2
    exact h2 (by simp) st' hf
  · intro hf
    simp only [List.drop_zero] at h3
    exact h3 (by simp) hf

end DnsEncCheck
