import Http1Engine.Lemmas.Runs.Common

/-! # Server step preservation for HTTP/1.1 engine runs

Lifts the server rule-state proofs in `Http1EngineRules.Server` and the
head-decoder proofs in `Http1DecoderHeadStep` / `Http1EngineRuns.HeadReport` to
every step of the translated `Http1` engine (`time`, `take_below`, `advance`,
`command`, `pull`, `give_down`). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen octets_len octets_bytes tail_len room_spec
  emit_spec madeOf madeOf_pushed uadd_ok usub_ok Benign)
open Http1EngineRules (finalCount recvCount)

namespace Http1EngineRuns

set_option autoImplicit false

/-! ## Limits and helper lemmas -/

/-- The RFC `Limits` matching a translated decoder configuration. -/
def serverLim (l : fictionet_proto_http1.http1.head.Limits) : Limits :=
  { maxMethod := l.max_method.val
    maxTarget := l.max_target.val
    maxHeader := l.max_header.val
    maxFieldLine := l.max_field_line.val
    maxTrailer := l.max_trailer.val
    maxChunkExt := 0
    maxStatusLine := l.max_status_line.val }

theorem error_status_not_info (r : fictionet_engine_http1.Error) (st : U16)
    (h : rules.error_status r = ok st) : isInformational st.val = false := by
  cases r <;> (unfold rules.error_status at h; simp only [ok_eq_ok] at h; subst h; decide)

theorem oldest_of_rowAt {P : Usize} (r : connection.Rules P) (info : connection.Info)
    (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (hrow0 : Http1EngineRules.rowAt r 0 = some info) :
    connection.Rules.oldest r = ok (some info) := by
  unfold connection.Rules.oldest
  have hne : ¬ r.pending = 0#usize := fun e => hpn (by simp [e])
  have hge : ¬ (r.start ≥ P) := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  simp only [hne, ↓reduceIte, hge]
  unfold Http1EngineRules.rowAt at hrow0
  rw [Nat.add_zero, Nat.mod_eq_of_lt hst] at hrow0
  simp [Array.index_usize, hrow0]

theorem interim_allowed_false {P : Usize} (r : connection.Rules P) (closes : Bool)
    (h : connection.Rules.interim_allowed r closes = ok true) :
    connection.Rules.interim_allowed r false = ok true := by
  obtain ⟨info, ⟨hsp, hrow0, hpn, hst, herr0⟩, hmod0, -⟩ :=
    Http1EngineRules.interim_allowed_ok r closes h
  unfold connection.Rules.interim_allowed
  rw [hsp]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [oldest_of_rowAt r info hpn hst hrow0]
  simp [herr0, core.option.Option.is_some, hmod0, connection.Rules.may_close]

theorem interim_allowed_of_continue {P : Usize} (ch : Choices) (r : connection.Rules P)
    (log : List ServerEvent) (hI : Http1EngineRules.RulesInv ch r log)
    (hsp : r.stop_processing = false) (hpn : 0 < r.pending.val)
    (info : connection.Info) (hrow0 : Http1EngineRules.rowAt r 0 = some info)
    (herr : info.error = none) (hdue : info.expect.continue_due = true) :
    connection.Rules.interim_allowed r false = ok true := by
  obtain ⟨-, -, L⟩ := hI.opened hsp
  obtain ⟨info0, h0, hok⟩ := L.rows 0 hpn
  rw [hrow0] at h0; cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨m0, v0, fs0, hm0, hf0⟩ := hok.recv
  have hleft := hf0.left_of_none herr
  have hsd := (hok.due herr).mp hdue
  obtain ⟨⟨m1, v1, fs1, k1, hm1, hv1, -⟩, -⟩ := hsd
  obtain ⟨-, rfl, -⟩ := hI.unique _ _ _ _ _ _ _ hm1 hm0
  have hmod : info.traits.modern = true := by rw [hleft.2.2.1]; exact hv1
  unfold connection.Rules.interim_allowed
  rw [hsp]
  simp only [Bool.false_eq_true, ↓reduceIte, oldest_of_rowAt r info (by omega) hI.start hrow0,
    bind_ok, herr, core.option.Option.is_some, hmod]
  simp [connection.Rules.may_close]

theorem interim_sent_100_next {P : Usize} (r r' : connection.Rules P) (closes : Bool)
    (hpP : r.pending.val ≤ P.val)
    (hallow : connection.Rules.interim_allowed r closes = ok true)
    (h100 : connection.Rules.interim_sent r 100#u16 false = ok r') :
    connection.Rules.interim_allowed r' closes = ok true ∧
    (∀ info, Http1EngineRules.rowAt r' 0 = some info → info.expect.continue_due = false) ∧
    r'.first = r.first ∧ r'.pending = r.pending ∧ r'.start = r.start ∧
    r'.stop_processing = r.stop_processing ∧ r'.stop_requests = r.stop_requests ∧
    (∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
      info.error = some (reason, st) →
      ∃ info0, Http1EngineRules.rowAt r k = some info0 ∧ info0.error = some (reason, st)) := by
  obtain ⟨info0, ⟨hsp, hrow0, hpn, hst, herr0⟩, hmod0, hmc0⟩ :=
    Http1EngineRules.interim_allowed_ok r closes hallow
  rcases Http1EngineRules.interim_sent_ok r 100#u16 false r' hst hpn h100 with ⟨hne, -⟩ |
    ⟨-, info1, rows', hrow1, rfl, hrows'⟩
  · exact absurd rfl hne
  · rw [hrow0] at hrow1; cases hrow1
    let sr1 := r.stop_requests || false
    let sp1 := r.stop_processing || false
    let r1 : connection.Rules P := { r with rows := rows', stop_requests := sr1, stop_processing := sp1 }
    have hrow0' : Http1EngineRules.rowAt r1 0 =
        some { info0 with expect := { info0.expect with sent100 := true, continue_due := false } } := by
      simpa [r1, sr1, sp1] using hrows' 0 (by omega)
    refine ⟨?_, ?_, rfl, rfl, rfl, by simp, by simp, ?_⟩
    · unfold connection.Rules.interim_allowed
      change (if (r.stop_processing || false) = true then ok false else _) = ok true
      rw [Bool.or_false, hsp]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hold : connection.Rules.oldest r1 =
          ok (some { info0 with expect := { info0.expect with sent100 := true, continue_due := false } }) :=
        oldest_of_rowAt r1 _ hpn hst hrow0'
      change (do let o ← connection.Rules.oldest r1; _) = ok true
      rw [hold]; simp only [bind_ok, herr0, core.option.Option.is_some, hmod0]
      cases closes with
      | false => simp [connection.Rules.may_close]
      | true =>
        have hmc := hmc0 rfl
        have herr_z : r.errors = 0#usize := UScalar.eq_of_val_eq hmc
        simp [connection.Rules.may_close, herr_z]
    · intro info hi; rw [hrow0'] at hi; cases hi; rfl
    · intro k hk info reason st hrow he
      dsimp only at hk
      have := hrows' k (by omega)
      rw [hrow] at this
      split at this
      · cases this; rw [herr0] at he; cases he
      · exact ⟨info, this.symm, he⟩

theorem specDue_of_noDue_snoc_quiet {ch : Choices} {log : List ServerEvent} {e : ServerEvent}
    (hnot : ∀ i m v fs, e ≠ .recvRequest i m v fs)
    (hfin : finalCount (log ++ [e]) = finalCount log)
    {n : Nat} (hnd : ∀ k < n, ¬ Http1EngineRules.specDue ch log (finalCount log + k)) :
    ∀ k < n, ¬ Http1EngineRules.specDue ch (log ++ [e]) (finalCount (log ++ [e]) + k) := by
  intro k hk hsd
  rw [hfin] at hsd
  exact hnd k hk (Http1EngineRules.specDue_snoc_mono (fun m v fs => hnot _ m v fs) hsd)

theorem specDue_of_noDue_snoc_final {ch : Choices} {log : List ServerEvent}
    {i s : Nat} {c : Bool} (hf : isInformational s = false)
    {n : Nat} (hnd : ∀ k < n, ¬ Http1EngineRules.specDue ch log (finalCount log + k)) :
    ∀ k < n - 1, ¬ Http1EngineRules.specDue ch (log ++ [.sendResponse i s c])
      (finalCount (log ++ [.sendResponse i s c]) + k) := by
  intro k hk hsd
  have hfc : finalCount (log ++ [.sendResponse i s c]) = finalCount log + 1 := by
    rw [Http1EngineRules.finalCount_append, Http1EngineRules.finalCount_final hf]
  rw [hfc] at hsd
  have hpre : Http1EngineRules.specDue ch log (finalCount log + (k + 1)) :=
    Http1EngineRules.specDue_snoc_mono (e := .sendResponse i s c) (fun _ _ _ he => by cases he)
      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsd)
  exact hnd (k + 1) (by omega) hpre

theorem recv_empty_noDue {P : Usize} {ch : Choices} {r : connection.Rules P}
    (_hS : StrictServer ch) {log : List ServerEvent}
    {m : Bytes} {v : Version} {fs : List Field} {kind : BodyKind}
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (hemp : ¬ contentFollows kind)
    (hI : Http1EngineRules.RulesInv ch r log)
    (hnd : ∀ k < r.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k))
    (hc : ServerEvent.close ∉ log) :
    ∀ k < r.pending.val + 1,
      ¬ Http1EngineRules.specDue ch (log ++ [.recvRequest (recvCount log) m v fs])
        (finalCount (log ++ [.recvRequest (recvCount log) m v fs]) + k) := by
  have L := hI.live hc
  have hfc : finalCount (log ++ [.recvRequest (recvCount log) m v fs]) = finalCount log := by
    rw [Http1EngineRules.finalCount_append]; rfl
  intro k hk hsd
  rw [hfc] at hsd
  by_cases hlt : k < r.pending.val
  · have hne : ∀ m' v' fs', ServerEvent.recvRequest (recvCount log) m v fs ≠
        ServerEvent.recvRequest (finalCount log + k) m' v' fs' := by
      intro _ _ _ he; injection he with h0; have := L.count; omega
    exact hnd k hlt (Http1EngineRules.specDue_snoc_mono hne hsd)
  · have keq : finalCount log + k = recvCount log := by have := L.count; omega
    obtain ⟨⟨m1, v1, fs1, k1, hm1, -, -, hfr, hcf⟩, -⟩ := hsd
    rw [keq] at hm1
    rcases Http1EngineRules.mem_snoc.mp hm1 with hm1 | hm1
    · have := hI.recvLt _ _ _ _ hm1; omega
    · simp only [ServerEvent.recvRequest.injEq] at hm1
      obtain ⟨-, -, -, hfs⟩ := hm1
      rw [hfs] at hfr
      have hfr' := (framingF_iff ch ⟨true, [], 0, fs⟩ (.ok k1)).mp hfr
      rw [hf] at hfr'; cases hfr'
      exact hemp hcf

theorem content_end_clears_specDue {P : Usize} {ch : Choices} {r : connection.Rules P}
    {log : List ServerEvent} (hI : Http1EngineRules.RulesInv ch r log)
    (hc : ServerEvent.close ∉ log) (hpos : 0 < recvCount log) :
    ∀ k < r.pending.val,
      ¬ Http1EngineRules.specDue ch (log ++ [.recvContent (recvCount log - 1)])
        (finalCount (log ++ [.recvContent (recvCount log - 1)]) + k) := by
  have L := hI.live hc
  have hfc : finalCount (log ++ [.recvContent (recvCount log - 1)]) = finalCount log := by
    rw [Http1EngineRules.finalCount_append]; rfl
  intro k hk hsd
  rw [hfc] at hsd
  have hpre : Http1EngineRules.specDue ch log (finalCount log + k) :=
    Http1EngineRules.specDue_snoc_mono (e := .recvContent (recvCount log - 1)) (fun _ _ _ he => by cases he) hsd
  have hlast := L.lastDue k hk hpre
  have heq : finalCount log + k = recvCount log - 1 := by have := L.count; omega
  exact hsd.2.1 (by rw [heq]; simp)

theorem rowAt_error_of_content_end {P : Usize} (r r' : connection.Rules P) (n : U64)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.content_end r n = ok r') :
    r'.pending = r.pending ∧ r'.start = r.start ∧ r'.stop_processing = r.stop_processing ∧
    r'.stop_requests = r.stop_requests ∧ r'.first = r.first ∧
    ∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
      info.error = some (reason, st) →
      ∃ info0, Http1EngineRules.rowAt r k = some info0 ∧ info0.error = some (reason, st) := by
  rcases Http1EngineRules.content_end_ok r n r' hst hpP h with ⟨rfl, -⟩ |
    ⟨-, info0, rows', hrow0, rfl, hrows'⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ info _ _ hk he => ⟨info, hk, he⟩⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, fun k hk info reason st hrow he => ?_⟩
    dsimp only at hk
    have := hrows' k (by omega)
    rw [hrow] at this
    split at this
    · rename_i heq; subst heq; cases this; exact ⟨info0, hrow0, he⟩
    · exact ⟨info, this.symm, he⟩

theorem rowAt_error_of_content {P : Usize} (r r' : connection.Rules P) (n : U64)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.content r n = ok r') :
    r'.pending = r.pending ∧ r'.start = r.start ∧ r'.stop_processing = r.stop_processing ∧
    r'.stop_requests = r.stop_requests ∧ r'.first = r.first ∧
    ∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
      info.error = some (reason, st) →
      ∃ info0, Http1EngineRules.rowAt r k = some info0 ∧ info0.error = some (reason, st) := by
  rcases Http1EngineRules.content_ok r n r' hst hpP h with ⟨rfl, -⟩ |
    ⟨-, info0, rows', hrow0, rfl, hrows'⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ info _ _ hk he => ⟨info, hk, he⟩⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, fun k hk info reason st hrow he => ?_⟩
    dsimp only at hk
    have := hrows' k (by omega)
    rw [hrow] at this
    split at this
    · rename_i heq; subst heq; cases this; exact ⟨info0, hrow0, he⟩
    · exact ⟨info, this.symm, he⟩

theorem rowAt_error_of_content_failed {P : Usize} (r r' : connection.Rules P) (n : U64)
    (reason0 : fictionet_engine_http1.Error) (st0 : U16) (hst0 : isInformational st0.val = false)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.content_failed r n reason0 st0 = ok r')
    (herr : ∀ k < r.pending.val, ∀ info reason st, Http1EngineRules.rowAt r k = some info →
      info.error = some (reason, st) → isInformational st.val = false) :
    r'.stop_requests = true ∧ r'.stop_processing = r.stop_processing ∧
    r'.pending = r.pending ∧ r'.first = r.first ∧
    ∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
      info.error = some (reason, st) → isInformational st.val = false := by
  rcases Http1EngineRules.content_failed_ok r n reason0 st0 r' hst hpP h with ⟨rfl, -⟩ |
    ⟨hoff, info0, rows', e', hrow0, rfl, -, hrows'⟩
  · exact ⟨rfl, rfl, rfl, rfl, herr⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun k hk info reason st hrow he => ?_⟩
    dsimp only at hk
    have := hrows' k (by omega)
    rw [hrow] at this
    split at this
    · cases this
      unfold Http1EngineRules.failedInfo at he
      cases e0 : info0.error with
      | some p =>
        rw [e0] at he; dsimp only at he
        exact herr _ hoff info0 reason st hrow0 (by rw [e0]; exact he)
      | none =>
        rw [e0] at he; cases he; exact hst0
    · exact herr k hk info reason st this.symm he

theorem rowAt_error_of_process {P : Usize} (r r' : connection.Rules P) (n : U64) (b : Bool)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.process r n = ok (b, r'))
    (herr : ∀ k < r.pending.val, ∀ info reason st, Http1EngineRules.rowAt r k = some info →
      info.error = some (reason, st) → isInformational st.val = false) :
    r'.stop_requests = r.stop_requests ∧ r'.stop_processing = r.stop_processing ∧
    r'.pending = r.pending ∧ r'.first = r.first ∧
    ∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
      info.error = some (reason, st) → isInformational st.val = false := by
  rcases Http1EngineRules.process_ok r n (b, r') hst hpP h with ⟨-, h2⟩ |
    ⟨-, -, hoff, info0, rows', hrow0, -, -, -, h2, hrows'⟩
  · dsimp only at h2; subst h2; exact ⟨rfl, rfl, rfl, rfl, herr⟩
  · dsimp only at h2 hrows'; subst h2
    refine ⟨rfl, rfl, rfl, rfl, fun k hk info reason st hrow he => ?_⟩
    dsimp only at hk
    have := hrows' k (by omega)
    rw [hrow] at this
    split at this
    · cases this; exact herr _ hoff info0 reason st hrow0 he
    · exact herr k hk info reason st this.symm he

theorem rowAt_error_of_processed {P : Usize} (r r' : connection.Rules P) (n : U64) (b : Bool)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.processed r n = ok (b, r'))
    (herr : ∀ k < r.pending.val, ∀ info reason st, Http1EngineRules.rowAt r k = some info →
      info.error = some (reason, st) → isInformational st.val = false) :
    r'.stop_requests = r.stop_requests ∧ r'.stop_processing = r.stop_processing ∧
    r'.pending = r.pending ∧ r'.first = r.first ∧
    ∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
      info.error = some (reason, st) → isInformational st.val = false := by
  rcases Http1EngineRules.processed_ok r n (b, r') hst hpP h with ⟨-, h2⟩ |
    ⟨-, -, hoff, info0, rows', hrow0, -, h2, hrows'⟩
  · dsimp only at h2; subst h2; exact ⟨rfl, rfl, rfl, rfl, herr⟩
  · dsimp only at h2 hrows'; subst h2
    refine ⟨rfl, rfl, rfl, rfl, fun k hk info reason st hrow he => ?_⟩
    dsimp only at hk
    have := hrows' k (by omega)
    rw [hrow] at this
    split at this
    · cases this; exact herr _ hoff info0 reason st hrow0 he
    · exact herr k hk info reason st this.symm he

theorem rowAt_error_of_final_sent {P : Usize} (r r' : connection.Rules P) (cl : Bool)
    (_hpos : 0 < P.val) (hst : r.start.val < P.val) (hpn : 0 < r.pending.val)
    (h : connection.Rules.final_sent r cl = ok r')
    (herr : ∀ k < r.pending.val, ∀ info reason st, Http1EngineRules.rowAt r k = some info →
      info.error = some (reason, st) → isInformational st.val = false) :
    r'.pending.val = r.pending.val - 1 ∧
    r'.first.val = (r.first.val + 1) % 2 ^ 64 ∧
    (cl = true → r'.stop_processing = true ∧ r'.stop_requests = true) ∧
    (cl = false → r'.stop_processing = r.stop_processing ∧ r'.stop_requests = r.stop_requests) ∧
    ∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
      info.error = some (reason, st) → isInformational st.val = false := by
  obtain ⟨r1, hrm, rfl⟩ := Http1EngineRules.final_sent_ok r cl r' h
  rcases Http1EngineRules.remove_oldest_ok r r1 hrm with ⟨-, h0 | h0⟩ | ⟨info1, hR⟩
  · omega
  · omega
  · refine ⟨hR.pending, hR.first,
      fun hc => by subst hc; simp, fun hc => by subst hc; simp [hR.stopProc, hR.stopReq],
      fun k hk info reason st hrow he => ?_⟩
    have hrow' : Http1EngineRules.rowAt r (k + 1) = some info := by
      unfold Http1EngineRules.rowAt at hrow ⊢
      dsimp only at hrow
      rw [hR.rows, hR.start] at hrow
      have hmod : ((r.start.val + 1) % P.val + k) % P.val = (r.start.val + (k + 1)) % P.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rwa [hmod] at hrow
    exact herr (k + 1) (by rw [hR.pending] at hk; omega) info reason st hrow' he

theorem rowAt_error_of_receive_request {P : Usize} (r r' : connection.Rules P)
    (info0 : connection.Info) (o : Option U64)
    (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (h : connection.Rules.receive_request r info0 = ok (o, r'))
    (hinfo0 : ∀ reason st, info0.error = some (reason, st) → isInformational st.val = false)
    (herr : ∀ k < r.pending.val, ∀ info reason st, Http1EngineRules.rowAt r k = some info →
      info.error = some (reason, st) → isInformational st.val = false) :
    ∀ k < r'.pending.val, ∀ info reason st, Http1EngineRules.rowAt r' k = some info →
      info.error = some (reason, st) → isInformational st.val = false := by
  rcases Http1EngineRules.receive_request_ok r info0 (o, r') hst hpP h with ⟨-, h2⟩ |
    ⟨-, -, r1, hins, hrows, hstart, hpend, -, -, -, -, -, -⟩
  · dsimp only at h2; subst h2; exact herr
  · intro k hk info reason st hrow he
    have hrow1 : Http1EngineRules.rowAt r1 k = some info := by
      unfold Http1EngineRules.rowAt at hrow ⊢; rw [← hrows, ← hstart]; exact hrow
    have hk' : k ≤ r.pending.val := by
      have hp1 : r'.pending.val = r.pending.val + 1 := by rw [hpend, hins.pending]
      omega
    have hr1 := hins.rows k (by have := hins.room; omega)
    rw [hrow1] at hr1
    split at hr1
    · cases hr1; exact hinfo0 reason st he
    · rename_i hne
      exact herr k (by omega) info reason st hr1.symm he

theorem read_room_spec {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.read_room aR aM cB hH kK cC s = ok true) :
    s.user.len.val + 6 ≤ USER.val := by
  unfold rules.Http1.read_room at h
  split at h
  · simp at h
  · ok_simp h
    obtain ⟨i, -, ends, -, ev, hev, hroom⟩ := h
    have hr := room_spec aR aM cB hH kK cC s ev rules.READ_WRITES true hroom rfl
    have hev6 : 6 ≤ ev.val := by
      split at hev
      · ok_simp hev; subst hev; rename_i hgt
        simp [gt_iff_lt, UScalar.lt_equiv, rules.HEAD_EVENTS] at hgt; omega
      · ok_simp hev; subst hev; simp [rules.HEAD_EVENTS]
    omega

/-! ## The server engine invariant -/

section Server

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Fixed server configuration and decoder scan specification for one run. -/
structure ServerCtx (ch : Choices) (config : Config) (HEAD LINES : Usize) where
  strict : StrictServer ch
  invTe : ch.invalidTeUntilClose = false
  honorKA : ch.honorKeepAlive = true
  maxContent : config.decoder.max_content.val = ch.maxContent
  headLt : HEAD.val < Usize.max
  segLt : config.stream_segment.val < Usize.max
  hb : fictionet_proto_http1.http1.lines.Bounds
  scan : Http1Rfc.ScanSpec LINES (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits)) hb
  headBound : ∀ w n, n ≤ w.length →
    Http1BridgeLinesFacts.NoDec (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits)) w n → n < HEAD.val
  fit32 : (serverLim config.decoder.limits).maxMethod +
    (serverLim config.decoder.limits).maxTarget +
    (serverLim config.decoder.limits).maxHeader + 15 < 4294967296

/-- Full server state invariant coupled with a valid RFC 9112 event log `log`. -/
structure ServerInv {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent) : Prop where
  is_server : s.server = true
  cfg : s.config = config
  dec_server : s.decoder.server = true
  dec_config : s.decoder.config = config.decoder
  dec_hb : s.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.RulesInv ch s.rules log
  trace_ok : ServerTraceOk ch true (fun _ => false) log
  exch : s.connection.live = true → ExchangesOk s.exchanges s.oldest s.rules
  no_handoff : s.connection.live = true → s.pending_handoff = none
  seg_bound : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val
  again_started : s.connection.live = true → s.reading.again = true → s.reading.started = true
  again_seg : s.connection.live = true → s.reading.again = true → s.segment ≠ none
  stop_shape : s.connection.live = true → s.rules.stop_processing = true →
    (s.write = .Ended ∨ ∃ w, s.write = .Body w ∧ w.close.closing = true) ∧
    (s.read = .Discard ∨ s.read = .Ended)
  closed_log : (s.connection.live = false ∨ s.write = .Ended) → ServerEvent.close ∈ log
  head_ok : s.connection.live = true → s.read = .Head →
    s.rules.stop_requests = false ∧ s.reading.again = false ∧
    (∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k)) ∧
    (s.reading.started = true → s.rules.pending.val < PENDING.val ∧
      ∃ q, Http1Rfc.HeadAt ctx.scan s.decoder q)
  paused_ok : s.connection.live = true → s.read = .Paused →
    s.reading.started = false ∧ s.reading.again = false ∧
    (∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k))
  body_ok : ∀ rd, s.connection.live = true → s.read = .Body rd →
    s.rules.stop_processing = false ∧ 0 < Http1EngineRules.recvCount log ∧
    rd.number.val = (Http1EngineRules.recvCount log - 1) % 2 ^ 64 ∧
    rd.to_close = false ∧ (rd.close = true → s.rules.stop_requests = true) ∧
    s.reading.started = true ∧ s.decoder.state ≠ .Head ∧ ∀ a, s.decoder.state ≠ .Stopped a
  discard_ok : s.connection.live = true → (s.read = .Discard ∨ s.read = .Ended) → s.rules.stop_requests = true
  errors_final : ∀ k < s.rules.pending.val, ∀ info reason st,
    Http1EngineRules.rowAt s.rules k = some info →
    info.error = some (reason, st) → isInformational st.val = false

theorem ServerInv.of_sameCore {ch : Choices} {config : Config} {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hsc : SameCore s s') : ServerInv ctx s' log :=
  ⟨hsc.server.trans hI.is_server, hsc.config.trans hI.cfg,
   by rw [hsc.decoder]; exact hI.dec_server,
   by rw [hsc.decoder]; exact hI.dec_config,
   by rw [hsc.decoder]; exact hI.dec_hb,
   by rw [hsc.rules]; exact hI.rules_inv, hI.trace_ok,
   by rw [hsc.connection, hsc.exchanges, hsc.oldest, hsc.rules]; exact hI.exch,
   by rw [hsc.connection, hsc.handoff]; exact hI.no_handoff,
   by rw [hsc.segment]; exact hI.seg_bound,
   by rw [hsc.connection, hsc.reading]; exact hI.again_started,
   by rw [hsc.connection, hsc.reading, hsc.segment]; exact hI.again_seg,
   by rw [hsc.connection, hsc.rules, hsc.write, hsc.read]; exact hI.stop_shape,
   by rw [hsc.connection, hsc.write]; exact hI.closed_log,
   by rw [hsc.connection, hsc.read, hsc.rules, hsc.reading, hsc.decoder]; exact hI.head_ok,
   by rw [hsc.connection, hsc.read, hsc.reading, hsc.rules]; exact hI.paused_ok,
   by intro rd; rw [hsc.connection, hsc.read, hsc.rules, hsc.reading, hsc.decoder]; exact hI.body_ok rd,
   by rw [hsc.connection, hsc.read, hsc.rules]; exact hI.discard_ok,
   by rw [hsc.rules]; exact hI.errors_final⟩

/-- Whether a queued engine event is not `Event.RequestHead`. -/
def NoReqHead (e : Event B) : Prop :=
  match e with | Event.RequestHead _ => False | _ => True

theorem noReqHead_of_benign {e : Event B} (h : Benign e) : NoReqHead e := by
  cases e <;> simp [Benign, NoReqHead] at h ⊢

/-! ## Initial state -/

theorem server_new_inv (ch : Choices) (config : Config) (knowledge : K) (clock : C)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true) (hmc : config.decoder.max_content.val = ch.maxContent)
    (hHu : HEAD.val < Usize.max) (hsegMax : config.stream_segment.val < Usize.max)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnew : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config true knowledge clock =
      ok (some s0)) :
    ∃ ctx : ServerCtx ch config HEAD LINES, ServerInv ctx s0 [] := by
  unfold Http1.new at hnew
  ok_simp hnew
  obtain ⟨fit, hfit, hnew⟩ := hnew
  split at hnew
  · rename_i hfit_t
    have hPpos : 0 < PENDING.val := by
      unfold Http1.fits at hfit
      split at hfit
      · simp at hfit; rw [hfit] at hfit_t; cases hfit_t
      · rename_i hge; simp [UScalar.lt_equiv] at hge; omega
    simp only [↓reduceIte] at hnew
    ok_simp hnew
    obtain ⟨odec, hdec, hnew⟩ := hnew
    cases odec with
    | none => simp at hnew
    | some d0 =>
      ok_simp hnew
      obtain ⟨e, -, r, hr, t, ht, q, -, q1, -, hnew⟩ := hnew
      simp only [Option.some.injEq] at hnew
      subst hnew
      obtain ⟨hsrv, hcfg, hhb, -, hfits⟩ := Http1DecoderRequest.server_made config.decoder d0 hdec
      have hB := Http1BridgeLines.bounds_shape config.decoder.limits true true d0.head_bounds hhb
      have hL := Http1BridgeLines.bounds_capacity config.decoder.limits true true d0.head_bounds
        HEAD.val LINES.val hfits hhb
      have heq := Http1Rfc.lbOf_server config.decoder.limits d0.head_bounds
        (serverLim config.decoder.limits) hhb rfl rfl rfl rfl
      have S := Http1Rfc.scanSpec_tracks true d0.head_bounds hB hL
      rw [heq] at S
      obtain ⟨h1, -, -, h3, -, -, -⟩ := hfits
      have hHEAD : ∀ w n, n ≤ w.length →
          Http1BridgeLinesFacts.NoDec (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits)) w n → n < HEAD.val := by
        intro w n hn hnd
        have := Http1Rfc.Lines.unsettled_le (serverLim config.decoder.limits) w n hn hnd
        dsimp [serverLim] at this
        omega
      let ctx : ServerCtx ch config HEAD LINES :=
        ⟨hS, hinv, hka, hmc, hHu, hsegMax, d0.head_bounds, S, hHEAD, by dsimp [serverLim]; omega⟩
      have hri := server_new_inv_any ch config.failed_pipeline hPpos r hr
      have htr : t.rows.val = List.replicate PENDING.val none := by
        obtain ⟨t', ht', hrep⟩ := TableProofs.new_spec U64 (Exchange H) PENDING
        rw [ht'] at ht; simp only [ok_eq_ok] at ht; subst ht; exact hrep
      have hrp : r.pending.val = 0 := by
        unfold connection.Rules.new at hr; simp only [ok_eq_ok] at hr; subst hr; rfl
      have hrsp : r.stop_processing = false := by
        unfold connection.Rules.new at hr; simp only [ok_eq_ok] at hr; subst hr; rfl
      have hrsr : r.stop_requests = false := by
        unfold connection.Rules.new at hr; simp only [ok_eq_ok] at hr; subst hr; rfl
      refine ⟨ctx, ⟨rfl, rfl, hsrv, hcfg, rfl, hri, serverTraceOk_nil ch true (fun _ => false),
        fun _ => exchanges_new t htr r hrp, fun _ => rfl, fun _ hc => (by cases hc),
        fun _ h => (by cases h), fun _ h => (by cases h),
        fun _ h => (by simp [hrsp] at h), fun h => (by simp at h),
        fun _ _ => ⟨hrsr, rfl, fun k hk => (by rw [hrp] at hk; omega), fun hs => (by cases hs)⟩,
        fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h),
        fun k hk => (by rw [hrp] at hk; omega)⟩⟩
  · simp at hnew

/-! ## Helper transition lemmas -/

/-- Raw transition for `half_close` followed by `finish_closure` (does not need `stop_shape`). -/
theorem server_half_close_finish_raw {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hex : s.connection.live = true → ExchangesOk s.exchanges s.oldest s.rules)
    (hph : s.connection.live = true → s.pending_handoff = none)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hags : s.connection.live = true → s.reading.again = true → s.reading.started = true)
    (hagseg : s.connection.live = true → s.reading.again = true → s.segment ≠ none)
    (herr : ∀ k < s.rules.pending.val, ∀ info reason st,
      Http1EngineRules.rowAt s.rules k = some info →
      info.error = some (reason, st) → isInformational st.val = false)
    (h1 : rules.Http1.half_close aR aM cB hH kK cC s = ok s1)
    (h2 : rules.Http1.finish_closure aR aM cB hH kK cC s1 = ok s') :
    ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
      ServerEvent.close ∈ log ++ evs ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  obtain ⟨c1, c2, hhc, hre, hwe, hconn, hdec, hrng, hseg1, hex1, hold1, hu1, hph1⟩ :=
    half_close_core aR aM cB hH kK cC s s1 h1
  have hri1 : Http1EngineRules.RulesInv ch s1.rules log :=
    Http1EngineRules.half_close_spec ch hri s1.rules hhc
  have hsp1 : s1.rules.stop_processing = true := by
    unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc; rw [← hhc]
  have hsr1 : s1.rules.stop_requests = true := by
    unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc; rw [← hhc]
  have hrows1 : s1.rules.rows = s.rules.rows ∧ s1.rules.start = s.rules.start ∧
      s1.rules.pending = s.rules.pending ∧ s1.rules.first = s.rules.first := by
    unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc; rw [← hhc]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hclose_evs : ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
      ServerEvent.close ∈ log ++ evs ∧
      ServerTraceOk ch true (fun _ => false) (log ++ evs) ∧
      Http1EngineRules.RulesInv ch s1.rules (log ++ evs) := by
    by_cases hc : ServerEvent.close ∈ log
    · exact ⟨[], Or.inl rfl, by simpa using hc, by simpa using htr, by simpa using hri1⟩
    · obtain ⟨hst, hri'⟩ := Http1EngineRules.close_event ch hri1 hsp1 hc
      exact ⟨[.close], Or.inr rfl, by simp, serverTraceOk_snoc_of htr hst, hri'⟩
  obtain ⟨evs, hevs, hcin, htr', hri1'⟩ := hclose_evs
  rcases finish_closure_core aR aM cB hH kK cC s1 s' h2 with rfl | hfc
  · refine ⟨evs, hevs, hcin, ⟨c1.trans hsrv, c2.trans hcfg,
      by rw [hdec]; exact hds, by rw [hdec]; exact hdc,
      by rw [hdec]; exact hdhb, hri1', htr',
      fun hl => by
        rw [hex1, hold1]; have := hex (hconn ▸ hl)
        exact ⟨this.distinct, fun k => by
            unfold Http1EngineRules.offOf; rw [hrows1.2.2.2, hrows1.2.2.1]; exact this.keys k,
          fun hp => by rw [hrows1.2.2.2]; exact this.oldest_hit (hrows1.2.2.1 ▸ hp)⟩,
      fun hl => hph1.trans (hph (hconn ▸ hl)),
      by rw [hseg1]; exact hseg,
      fun hl => by rw [hrng]; exact hags (hconn ▸ hl),
      fun hl => by rw [hrng, hseg1]; exact hagseg (hconn ▸ hl),
      fun _ _ => ⟨Or.inl hwe, hre⟩, fun _ => hcin,
      fun _ hr => by rcases hre with h | h <;> (rw [h] at hr; cases hr),
      fun _ hr => by rcases hre with h | h <;> (rw [h] at hr; cases hr),
      fun _ _ hr => by rcases hre with h | h <;> (rw [h] at hr; cases hr),
      fun _ _ => hsr1,
      fun k hk info reason st hrow he => by
        unfold Http1EngineRules.rowAt at hrow
        rw [hrows1.1, hrows1.2.1] at hrow
        exact herr k (hrows1.2.2.1 ▸ hk) info reason st hrow he⟩,
      [], hu1 ▸ Pushed.refl _, by simp⟩
  · obtain ⟨f1, f2, hcl, fre, fwe, flive, fdec, frng, fseg, es, hp, hb⟩ := hfc
    have hri2 := Http1EngineRules.close_spec ch hri1' s'.rules hcl
    have hrows2 : s'.rules.rows = s1.rules.rows ∧ s'.rules.start = s1.rules.start ∧
        s'.rules.pending = s1.rules.pending := by
      unfold connection.Rules.close at hcl; simp only [ok_eq_ok] at hcl; rw [← hcl]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨evs, hevs, hcin, ⟨f1.trans (c1.trans hsrv), f2.trans (c2.trans hcfg),
      by rw [fdec, hdec]; exact hds, by rw [fdec, hdec]; exact hdc,
      by rw [fdec, hdec]; exact hdhb, hri2, htr',
      fun hl => (by rw [flive] at hl; cases hl),
      fun hl => (by rw [flive] at hl; cases hl),
      by rw [fseg, hseg1]; exact hseg,
      fun hl => (by rw [flive] at hl; cases hl),
      fun hl => (by rw [flive] at hl; cases hl),
      fun hl _ => (by rw [flive] at hl; cases hl),
      fun _ => hcin,
      fun hl _ => (by rw [flive] at hl; cases hl),
      fun hl _ => (by rw [flive] at hl; cases hl),
      fun _ hl _ => (by rw [flive] at hl; cases hl),
      fun hl _ => (by rw [flive] at hl; cases hl),
      fun k hk info reason st hrow he => by
        unfold Http1EngineRules.rowAt at hrow
        rw [hrows2.1, hrows2.2.1, hrows1.1, hrows1.2.1] at hrow
        exact herr k (by rw [← hrows1.2.2.1, ← hrows2.2.2]; exact hk) info reason st hrow he⟩,
      es, hu1 ▸ hp, fun e he => (hb e he).1⟩

/-- Transition for `half_close` followed by `finish_closure` on a server state. -/
theorem server_half_close_finish {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log)
    (h1 : rules.Http1.half_close aR aM cB hH kK cC s = ok s1)
    (h2 : rules.Http1.finish_closure aR aM cB hH kK cC s1 = ok s') :
    ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
      ServerEvent.close ∈ log ++ evs ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e :=
  server_half_close_finish_raw aR aM cB hH kK cC hI.is_server hI.cfg hI.dec_server hI.dec_config
    hI.dec_hb hI.rules_inv hI.trace_ok hI.exch hI.no_handoff hI.seg_bound hI.again_started
    hI.again_seg hI.errors_final h1 h2

theorem server_close_raw {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (herr : ∀ k < s.rules.pending.val, ∀ info reason st,
      Http1EngineRules.rowAt s.rules k = some info →
      info.error = some (reason, st) → isInformational st.val = false)
    (h : rules.Http1.close aR aM cB hH kK cC s = ok s') :
    ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
      ServerEvent.close ∈ log ++ evs ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  obtain ⟨c1, c2, hcl, cre, cwe, clive, cdec, crng, cseg, es, hp, hb⟩ :=
    close_core aR aM cB hH kK cC s s' h
  have hri1 := Http1EngineRules.close_spec ch hri s'.rules hcl
  have hsp1 : s'.rules.stop_processing = true := by
    unfold connection.Rules.close at hcl; simp only [ok_eq_ok] at hcl; rw [← hcl]
  have hrows1 : s'.rules.rows = s.rules.rows ∧ s'.rules.start = s.rules.start ∧
      s'.rules.pending = s.rules.pending := by
    unfold connection.Rules.close at hcl; simp only [ok_eq_ok] at hcl; rw [← hcl]; exact ⟨rfl, rfl, rfl⟩
  have hclose_evs : ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
      ServerEvent.close ∈ log ++ evs ∧
      ServerTraceOk ch true (fun _ => false) (log ++ evs) ∧
      Http1EngineRules.RulesInv ch s'.rules (log ++ evs) := by
    by_cases hc : ServerEvent.close ∈ log
    · exact ⟨[], Or.inl rfl, by simpa using hc, by simpa using htr, by simpa using hri1⟩
    · obtain ⟨hst, hri'⟩ := Http1EngineRules.close_event ch hri1 hsp1 hc
      exact ⟨[.close], Or.inr rfl, by simp, serverTraceOk_snoc_of htr hst, hri'⟩
  obtain ⟨evs, hevs, hcin, htr', hri'⟩ := hclose_evs
  exact ⟨evs, hevs, hcin, ⟨c1.trans hsrv, c2.trans hcfg,
    by rw [cdec]; exact hds, by rw [cdec]; exact hdc,
    by rw [cdec]; exact hdhb, hri', htr',
    fun hl => (by rw [clive] at hl; cases hl),
    fun hl => (by rw [clive] at hl; cases hl),
    by rw [cseg]; exact hseg,
    fun hl => (by rw [clive] at hl; cases hl),
    fun hl => (by rw [clive] at hl; cases hl),
    fun hl _ => (by rw [clive] at hl; cases hl),
    fun _ => hcin,
    fun hl _ => (by rw [clive] at hl; cases hl),
    fun hl _ => (by rw [clive] at hl; cases hl),
    fun _ hl _ => (by rw [clive] at hl; cases hl),
    fun hl _ => (by rw [clive] at hl; cases hl),
    fun k hk info reason st hrow he => by
      unfold Http1EngineRules.rowAt at hrow; rw [hrows1.1, hrows1.2.1] at hrow
      exact herr k (hrows1.2.2 ▸ hk) info reason st hrow he⟩,
    es, hp, fun e he => (hb e he).1⟩

theorem server_close_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log)
    (h : rules.Http1.close aR aM cB hH kK cC s = ok s') :
    ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
      ServerEvent.close ∈ log ++ evs ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e :=
  server_close_raw aR aM cB hH kK cC hI.is_server hI.cfg hI.dec_server hI.dec_config hI.dec_hb
    hI.rules_inv hI.trace_ok hI.seg_bound hI.errors_final h

theorem server_finish_sending_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true) (w : Sending)
    (hw : s.write = .Body w)
    (h : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok s') :
    ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  obtain ⟨m1, m2, m3, m4, m5, r1, hr1, hbr⟩ := finish_sending_core aR aM cB hH kK cC s w s' h
  rw [hI.is_server] at hr1
  simp only [↓reduceIte, ok_eq_ok] at hr1
  subst hr1
  rcases hbr with ⟨hcl, hstay | hclosed⟩ | ⟨hcl, hstay | hhand⟩
  · obtain ⟨hhc, hre, hwe, hconn, hex, hold, hu, hph⟩ := hstay
    have hri1 := Http1EngineRules.half_close_spec ch hI.rules_inv s'.rules hhc
    have hsp1 : s'.rules.stop_processing = true := by
      unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc; rw [← hhc]
    have hsr1 : s'.rules.stop_requests = true := by
      unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc; rw [← hhc]
    have hrows1 : s'.rules.rows = s.rules.rows ∧ s'.rules.start = s.rules.start ∧
        s'.rules.pending = s.rules.pending ∧ s'.rules.first = s.rules.first := by
      unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc; rw [← hhc]; exact ⟨rfl, rfl, rfl, rfl⟩
    have hclose_evs : ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
        ServerEvent.close ∈ log ++ evs ∧
        ServerTraceOk ch true (fun _ => false) (log ++ evs) ∧
        Http1EngineRules.RulesInv ch s'.rules (log ++ evs) := by
      by_cases hc : ServerEvent.close ∈ log
      · exact ⟨[], Or.inl rfl, by simpa using hc, by simpa using hI.trace_ok, by simpa using hri1⟩
      · obtain ⟨hst, hri'⟩ := Http1EngineRules.close_event ch hri1 hsp1 hc
        exact ⟨[.close], Or.inr rfl, by simp, serverTraceOk_snoc_of hI.trace_ok hst, hri'⟩
    obtain ⟨evs, hevs, hcin, htr', hri'⟩ := hclose_evs
    refine ⟨evs, hevs, ⟨m1.trans hI.is_server, m2.trans hI.cfg,
      by rw [m3]; exact hI.dec_server, by rw [m3]; exact hI.dec_config,
      by rw [m3]; exact hI.dec_hb, hri', htr',
      fun hl => by
        rw [hex, hold]; have := hI.exch (hconn ▸ hl)
        exact ⟨this.distinct, fun k => by
            unfold Http1EngineRules.offOf; rw [hrows1.2.2.2, hrows1.2.2.1]; exact this.keys k,
          fun hp => by rw [hrows1.2.2.2]; exact this.oldest_hit (hrows1.2.2.1 ▸ hp)⟩,
      fun hl => hph.trans (hI.no_handoff (hconn ▸ hl)),
      by rw [m5]; exact hI.seg_bound,
      fun hl => by rw [m4]; exact hI.again_started (hconn ▸ hl),
      fun hl => by rw [m4, m5]; exact hI.again_seg (hconn ▸ hl),
      fun _ _ => ⟨Or.inl hwe, hre⟩, fun _ => hcin,
      fun _ hr => by rcases hre with h | h <;> (rw [h] at hr; cases hr),
      fun _ hr => by rcases hre with h | h <;> (rw [h] at hr; cases hr),
      fun _ _ hr => by rcases hre with h | h <;> (rw [h] at hr; cases hr),
      fun _ _ => hsr1,
      fun k hk info reason st hrow he => by
        unfold Http1EngineRules.rowAt at hrow; rw [hrows1.1, hrows1.2.1] at hrow
        exact hI.errors_final k (hrows1.2.2.1 ▸ hk) info reason st hrow he⟩,
      [], hu ▸ Pushed.refl _, by simp⟩
  · obtain ⟨r2, hhc, hcl2, hre, hwe, hlive', es, hp, hb⟩ := hclosed
    have hri1 := Http1EngineRules.half_close_spec ch hI.rules_inv r2 hhc
    have hri2 := Http1EngineRules.close_spec ch hri1 s'.rules hcl2
    have hsp2 : s'.rules.stop_processing = true := by
      unfold connection.Rules.close at hcl2; simp only [ok_eq_ok] at hcl2; rw [← hcl2]
    have hrows2 : s'.rules.rows = s.rules.rows ∧ s'.rules.start = s.rules.start ∧
        s'.rules.pending = s.rules.pending := by
      unfold connection.Rules.half_close at hhc; simp only [ok_eq_ok] at hhc
      unfold connection.Rules.close at hcl2; simp only [ok_eq_ok] at hcl2
      rw [← hcl2, ← hhc]; exact ⟨rfl, rfl, rfl⟩
    have hclose_evs : ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
        ServerEvent.close ∈ log ++ evs ∧
        ServerTraceOk ch true (fun _ => false) (log ++ evs) ∧
        Http1EngineRules.RulesInv ch s'.rules (log ++ evs) := by
      by_cases hc : ServerEvent.close ∈ log
      · exact ⟨[], Or.inl rfl, by simpa using hc, by simpa using hI.trace_ok, by simpa using hri2⟩
      · obtain ⟨hst, hri'⟩ := Http1EngineRules.close_event ch hri2 hsp2 hc
        exact ⟨[.close], Or.inr rfl, by simp, serverTraceOk_snoc_of hI.trace_ok hst, hri'⟩
    obtain ⟨evs, hevs, hcin, htr', hri'⟩ := hclose_evs
    exact ⟨evs, hevs, ⟨m1.trans hI.is_server, m2.trans hI.cfg,
      by rw [m3]; exact hI.dec_server, by rw [m3]; exact hI.dec_config,
      by rw [m3]; exact hI.dec_hb, hri', htr',
      fun hl => (by rw [hlive'] at hl; cases hl),
      fun hl => (by rw [hlive'] at hl; cases hl),
      by rw [m5]; exact hI.seg_bound,
      fun hl => (by rw [hlive'] at hl; cases hl),
      fun hl => (by rw [hlive'] at hl; cases hl),
      fun hl _ => (by rw [hlive'] at hl; cases hl), fun _ => hcin,
      fun hl _ => (by rw [hlive'] at hl; cases hl),
      fun hl _ => (by rw [hlive'] at hl; cases hl),
      fun _ hl _ => (by rw [hlive'] at hl; cases hl),
      fun hl _ => (by rw [hlive'] at hl; cases hl),
      fun k hk info reason st hrow he => by
        unfold Http1EngineRules.rowAt at hrow; rw [hrows2.1, hrows2.2.1] at hrow
        exact hI.errors_final k (hrows2.2.2 ▸ hk) info reason st hrow he⟩,
      es, hp, fun e he => (hb e he).1⟩
  · obtain ⟨hr, hre, hwe, hconn, hex, hold, hu, hph⟩ := hstay
    refine ⟨[], Or.inl rfl, ?_, [], hu ▸ Pushed.refl _, by simp⟩
    simp only [List.append_nil]
    exact ⟨m1.trans hI.is_server, m2.trans hI.cfg,
      by rw [m3]; exact hI.dec_server, by rw [m3]; exact hI.dec_config,
      by rw [m3]; exact hI.dec_hb, hr ▸ hI.rules_inv, hI.trace_ok,
      by rw [hconn, hex, hold, hr]; exact hI.exch,
      fun _ => hph,
      by rw [m5]; exact hI.seg_bound,
      fun hl => by rw [m4]; exact hI.again_started (hconn ▸ hl),
      fun hl => by rw [m4, m5]; exact hI.again_seg (hconn ▸ hl),
      (fun hl hsp => by
        have := (hI.stop_shape (hconn ▸ hl) (hr ▸ hsp)).1
        rcases this with h1 | ⟨w', h1, h2⟩
        · rw [hw] at h1; cases h1
        · rw [hw] at h1; cases h1; rw [hcl] at h2; cases h2),
      (fun h => by
        rcases h with hl | hwe'
        · exact hI.closed_log (Or.inl (hconn ▸ hl))
        · rw [hwe] at hwe'; cases hwe'),
      by rw [hconn, hre, hr, m4, m3]; exact hI.head_ok,
      by rw [hconn, hre, m4, hr]; exact hI.paused_ok,
      by intro rd; rw [hconn, hre, hr, m4, m3]; exact hI.body_ok rd,
      by rw [hconn, hre, hr]; exact hI.discard_ok,
      by rw [hr]; exact hI.errors_final⟩
  · exact absurd (hI.no_handoff hlive) hhand.1

/-- Shared transition for `start_response` right after `final_sent`, `resume_after_connect`,
and `drop_oldest` on a server state. -/
theorem server_start_response_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hex : s.connection.live = true → ExchangesOk s.exchanges s.oldest s.rules)
    (hph : s.connection.live = true → s.pending_handoff = none)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hags : s.connection.live = true → s.reading.again = true → s.reading.started = true)
    (hagseg : s.connection.live = true → s.reading.again = true → s.segment ≠ none)
    {cl : Bool}
    (hcl_sp : cl = true → s.rules.stop_processing = true ∧ s.rules.stop_requests = true)
    (hncl_sp : cl = false → s.rules.stop_processing = false)
    (hclosed : s.connection.live = false → ServerEvent.close ∈ log)
    (hhead : cl = false → s.connection.live = true → s.read = .Head →
      s.rules.stop_requests = false ∧ s.reading.again = false ∧
      (∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k)) ∧
      (s.reading.started = true → s.rules.pending.val < PENDING.val ∧
        ∃ q, Http1Rfc.HeadAt ctx.scan s.decoder q))
    (hpaused : cl = false → s.connection.live = true → s.read = .Paused →
      s.reading.started = false ∧ s.reading.again = false ∧
      (∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k)))
    (hbody : cl = false → ∀ rd, s.connection.live = true → s.read = .Body rd →
      s.rules.stop_processing = false ∧ 0 < Http1EngineRules.recvCount log ∧
      rd.number.val = (Http1EngineRules.recvCount log - 1) % 2 ^ 64 ∧
      rd.to_close = false ∧ (rd.close = true → s.rules.stop_requests = true) ∧
      s.reading.started = true ∧ s.decoder.state ≠ .Head ∧ ∀ a, s.decoder.state ≠ .Stopped a)
    (hdisc : cl = false → s.connection.live = true → (s.read = .Discard ∨ s.read = .Ended) → s.rules.stop_requests = true)
    (herr : ∀ k < s.rules.pending.val, ∀ info reason st,
      Http1EngineRules.rowAt s.rules k = some info →
      info.error = some (reason, st) → isInformational st.val = false)
    (hw_not_ended : s.write ≠ .Ended)
    (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (ca : Bool) (bytes : fictionet_core.byte_stream.octets.Octets B)
    (h : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok s') :
    ∃ evs : List ServerEvent, (evs = [] ∨ evs = [.close]) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  unfold rules.Http1.start_response at h
  ok_simp h
  obtain ⟨s1, h1, s2, h2, s3, h3, b, hb, h⟩ := h
  obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC s s1 h1
  obtain ⟨sc3, hu3⟩ := send_core aR aM cB hH kK cC s2 _ s3 h3
  have hs2 : s2.server = s.server ∧ s2.config = s.config ∧ s2.rules = s.rules ∧
      s2.write = s.write ∧ s2.connection = s.connection ∧ s2.decoder = s.decoder ∧
      s2.reading = s.reading ∧ s2.segment = s.segment ∧ s2.exchanges = s.exchanges ∧
      s2.oldest = s.oldest ∧ s2.user = s.user ∧ s2.pending_handoff = s.pending_handoff ∧
      (cl = true → s2.read = .Discard) ∧ (cl = false → s2.read = s.read) := by
    split at h2 <;>
      (ok_simp h2; subst h2;
       refine ⟨sc1.server, sc1.config, sc1.rules, sc1.write, sc1.connection, sc1.decoder,
         sc1.reading, sc1.segment, sc1.exchanges, sc1.oldest, hu1, sc1.handoff, ?_, ?_⟩ <;>
       simp [sc1.read, *])
  obtain ⟨hs2_srv, hs2_cfg, hs2_rul, hs2_wr, hs2_conn, hs2_dec, hs2_rng, hs2_seg,
    hs2_ex, hs2_old, hs2_u, hs2_ph, hs2_clt, hs2_clf⟩ := hs2
  have hinv3 : ∀ (hsp3 : s3.connection.live = true → s3.rules.stop_processing = true →
      (s3.write = .Ended ∨ ∃ w, s3.write = .Body w ∧ w.close.closing = true) ∧
      (s3.read = .Discard ∨ s3.read = .Ended)),
      ServerInv ctx s3 log := by
    intro hsp3
    refine ⟨sc3.server.trans (hs2_srv.trans hsrv), sc3.config.trans (hs2_cfg.trans hcfg),
      by rw [sc3.decoder, hs2_dec]; exact hds,
      by rw [sc3.decoder, hs2_dec]; exact hdc,
      by rw [sc3.decoder, hs2_dec]; exact hdhb,
      by rw [sc3.rules, hs2_rul]; exact hri, htr,
      by rw [sc3.connection, sc3.exchanges, sc3.oldest, sc3.rules,
          hs2_conn, hs2_ex, hs2_old, hs2_rul]; exact hex,
      by rw [sc3.connection, sc3.handoff, hs2_conn, hs2_ph]; exact hph,
      by rw [sc3.segment, hs2_seg]; exact hseg,
      by rw [sc3.connection, sc3.reading, hs2_conn, hs2_rng]; exact hags,
      by rw [sc3.connection, sc3.reading, sc3.segment, hs2_conn, hs2_rng, hs2_seg]; exact hagseg,
      hsp3,
      (fun hor => by
        rcases hor with hl | hw
        · exact hclosed (by rw [← hs2_conn, ← sc3.connection]; exact hl)
        · exact absurd (hw.symm.trans (sc3.write.trans hs2_wr)).symm hw_not_ended),
      ?_, ?_, ?_, ?_,
      by rw [sc3.rules, hs2_rul]; exact herr⟩
    · intro hl hr
      cases cl with
      | true => rw [sc3.read, hs2_clt rfl] at hr; cases hr
      | false =>
        rw [sc3.read, hs2_clf rfl] at hr
        rw [sc3.rules, hs2_rul, sc3.reading, hs2_rng, sc3.decoder, hs2_dec]
        exact hhead rfl (by rw [← hs2_conn, ← sc3.connection]; exact hl) hr
    · intro hl hr
      cases cl with
      | true => rw [sc3.read, hs2_clt rfl] at hr; cases hr
      | false =>
        rw [sc3.read, hs2_clf rfl] at hr
        rw [sc3.reading, hs2_rng, sc3.rules, hs2_rul]
        exact hpaused rfl (by rw [← hs2_conn, ← sc3.connection]; exact hl) hr
    · intro rd hl hr
      cases cl with
      | true => rw [sc3.read, hs2_clt rfl] at hr; cases hr
      | false =>
        rw [sc3.read, hs2_clf rfl] at hr
        rw [sc3.rules, hs2_rul, sc3.reading, hs2_rng, sc3.decoder, hs2_dec]
        exact hbody rfl rd (by rw [← hs2_conn, ← sc3.connection]; exact hl) hr
    · intro hl hr
      cases cl with
      | true => rw [sc3.rules, hs2_rul]; exact (hcl_sp rfl).2
      | false =>
        rw [sc3.read, hs2_clf rfl] at hr
        rw [sc3.rules, hs2_rul]
        exact hdisc rfl (by rw [← hs2_conn, ← sc3.connection]; exact hl) hr
  split at h
  · split at h
    · rename_i hclt
      ok_simp h
      obtain ⟨s4, h4, h5⟩ := h
      obtain ⟨evs, hevs, -, hI', es, hp, hb⟩ :=
        server_half_close_finish_raw aR aM cB hH kK cC
          (sc3.server.trans (hs2_srv.trans hsrv)) (sc3.config.trans (hs2_cfg.trans hcfg))
          (by rw [sc3.decoder, hs2_dec]; exact hds)
          (by rw [sc3.decoder, hs2_dec]; exact hdc)
          (by rw [sc3.decoder, hs2_dec]; exact hdhb)
          (by rw [sc3.rules, hs2_rul]; exact hri) htr
          (by rw [sc3.connection, sc3.exchanges, sc3.oldest, sc3.rules,
              hs2_conn, hs2_ex, hs2_old, hs2_rul]; exact hex)
          (by rw [sc3.connection, sc3.handoff, hs2_conn, hs2_ph]; exact hph)
          (by rw [sc3.segment, hs2_seg]; exact hseg)
          (by rw [sc3.connection, sc3.reading, hs2_conn, hs2_rng]; exact hags)
          (by rw [sc3.connection, sc3.reading, sc3.segment, hs2_conn, hs2_rng, hs2_seg]; exact hagseg)
          (by rw [sc3.rules, hs2_rul]; exact herr) h4 h5
      exact ⟨evs, hevs, hI', es, by rw [hu3, hs2_u] at hp; exact hp, hb⟩
    · rename_i hclf
      ok_simp h; subst h
      have hclf' : cl = false := by simpa using hclf
      refine ⟨[], Or.inl rfl, by simpa using hinv3 (fun _ hsp => by
        rw [sc3.rules, hs2_rul, hncl_sp hclf'] at hsp; cases hsp),
        [], by rw [hu3, hs2_u]; exact Pushed.refl _, by simp⟩
  · ok_simp h
    obtain ⟨o, -, h⟩ := h
    cases kind <;> (
      ok_simp h; subst h
      refine ⟨[], Or.inl rfl, ?_, [], by rw [hu3, hs2_u]; exact Pushed.refl _, by simp⟩
      simp only [List.append_nil]
      refine ⟨sc3.server.trans (hs2_srv.trans hsrv), sc3.config.trans (hs2_cfg.trans hcfg),
        by rw [sc3.decoder, hs2_dec]; exact hds,
        by rw [sc3.decoder, hs2_dec]; exact hdc,
        by rw [sc3.decoder, hs2_dec]; exact hdhb,
        by rw [sc3.rules, hs2_rul]; exact hri, htr,
        by rw [sc3.connection, sc3.exchanges, sc3.oldest, sc3.rules,
            hs2_conn, hs2_ex, hs2_old, hs2_rul]; exact hex,
        by rw [sc3.connection, sc3.handoff, hs2_conn, hs2_ph]; exact hph,
        by rw [sc3.segment, hs2_seg]; exact hseg,
        by rw [sc3.connection, sc3.reading, hs2_conn, hs2_rng]; exact hags,
        by rw [sc3.connection, sc3.reading, sc3.segment, hs2_conn, hs2_rng, hs2_seg]; exact hagseg,
        (fun hl hsp => by
          cases hcl : cl with
          | false => rw [sc3.rules, hs2_rul, hncl_sp hcl] at hsp; cases hsp
          | true => exact ⟨Or.inr ⟨_, rfl, rfl⟩, Or.inl (sc3.read.trans (hs2_clt hcl))⟩),
        (fun hor => by
          rcases hor with hl | hw
          · exact hclosed (by rw [← hs2_conn, ← sc3.connection]; exact hl)
          · cases hw),
        ?_, ?_, ?_, ?_,
        by rw [sc3.rules, hs2_rul]; exact herr⟩
      · intro hl hr
        cases cl with
        | true => rw [sc3.read, hs2_clt rfl] at hr; cases hr
        | false =>
          rw [sc3.read, hs2_clf rfl] at hr
          rw [sc3.rules, hs2_rul, sc3.reading, hs2_rng, sc3.decoder, hs2_dec]
          exact hhead rfl (by rw [← hs2_conn, ← sc3.connection]; exact hl) hr
      · intro hl hr
        cases cl with
        | true => rw [sc3.read, hs2_clt rfl] at hr; cases hr
        | false =>
          rw [sc3.read, hs2_clf rfl] at hr
          rw [sc3.reading, hs2_rng, sc3.rules, hs2_rul]
          exact hpaused rfl (by rw [← hs2_conn, ← sc3.connection]; exact hl) hr
      · intro rd hl hr
        cases cl with
        | true => rw [sc3.read, hs2_clt rfl] at hr; cases hr
        | false =>
          rw [sc3.read, hs2_clf rfl] at hr
          rw [sc3.rules, hs2_rul, sc3.reading, hs2_rng, sc3.decoder, hs2_dec]
          exact hbody rfl rd (by rw [← hs2_conn, ← sc3.connection]; exact hl) hr
      · intro hl hr
        cases cl with
        | true => rw [sc3.rules, hs2_rul]; exact (hcl_sp rfl).2
        | false =>
          rw [sc3.read, hs2_clf rfl] at hr
          rw [sc3.rules, hs2_rul]
          exact hdisc rfl (by rw [← hs2_conn, ← sc3.connection]; exact hl) hr)

/-- Shared commit tail for `send_error` and `server_final`:
`final_sent`, `resume_after_connect`, `drop_oldest`, `start_response`. -/
theorem server_final_commit {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s2 s3 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hw_ready : s.write = .Ready)
    {cl : Bool} {st : Nat} (hst_fin : isInformational st = false)
    {r : connection.Rules PENDING}
    (hfs : connection.Rules.final_sent s.rules cl = ok r)
    (hstep : ServerStepOk ch true (fun _ => false) log (.sendResponse (finalCount log) st cl))
    (hri' : Http1EngineRules.RulesInv ch r (log ++ [.sendResponse (finalCount log) st cl]))
    (hpn : 0 < s.rules.pending.val)
    {connect : Bool}
    (hres : rules.Http1.resume_after_connect aR aM cB hH kK cC { s with rules := r } connect = ok s2)
    (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC s2 = ok s3)
    {number : U64} {kind : fictionet_proto_http1.http1.head.BodyKind} {ca : Bool}
    {bytes : fictionet_core.byte_stream.octets.Octets B}
    (hsr : rules.Http1.start_response aR aM cB hH kK cC s3 number cl kind ca bytes = ok s') :
    ∃ evs2 : List ServerEvent, (evs2 = [] ∨ evs2 = [.close]) ∧
      ServerInv ctx s' (log ++ [.sendResponse (finalCount log) st cl] ++ evs2) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  have hsp0 : s.rules.stop_processing = false := by
    cases e : s.rules.stop_processing
    · rfl
    · have := (hI.stop_shape hlive e).1
      rcases this with h | ⟨_, h, -⟩ <;> (rw [hw_ready] at h; cases h)
  obtain ⟨hrp, hrf, hcl_t, hcl_f, herr'⟩ :=
    rowAt_error_of_final_sent s.rules r cl hI.rules_inv.pos hI.rules_inv.start hpn hfs hI.errors_final
  have htr1 : ServerTraceOk ch true (fun _ => false) (log ++ [.sendResponse (finalCount log) st cl]) :=
    serverTraceOk_snoc_of hI.trace_ok hstep
  have hs2 : s2.server = s.server ∧ s2.config = s.config ∧ s2.rules = r ∧
      s2.write = s.write ∧ s2.connection = s.connection ∧ s2.decoder = s.decoder ∧
      s2.reading = s.reading ∧ s2.segment = s.segment ∧ s2.exchanges = s.exchanges ∧
      s2.oldest = s.oldest ∧ s2.user = s.user ∧ s2.pending_handoff = s.pending_handoff ∧
      (s2.read = s.read ∨
        (s.read = .Paused ∧ ((s2.read = .Discard ∧ r.stop_requests = true) ∨
          (s2.read = .Head ∧ r.stop_requests = false)))) := by
    unfold rules.Http1.resume_after_connect at hres
    ok_simp hres
    obtain ⟨r0, b0, hr0, hres⟩ := hres
    have hr0e : r0 = s.read ∧ (b0 = true ↔ s.read = .Paused) := by
      split at hr0 <;> (ok_simp hr0; obtain ⟨rfl, rfl⟩ := hr0; simp [*])
    split at hres
    · rename_i hcond
      have hpa : s.read = .Paused := hr0e.2.mp (Bool.and_eq_true _ _ |>.mp hcond).2
      ok_simp hres
      obtain ⟨bsr, hbsr, hres⟩ := hres
      have hbsre : bsr = r.stop_requests := by
        unfold connection.Rules.impl.stop_requests at hbsr; ok_simp hbsr; exact hbsr.symm
      subst hbsre
      split at hres <;> (
        ok_simp hres; subst hres
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hpa, by simp [*]⟩⟩)
    · ok_simp hres; subst hres
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl hr0e.1⟩
  obtain ⟨hs2_srv, hs2_cfg, hs2_rul, hs2_wr, hs2_conn, hs2_dec, hs2_rng, hs2_seg,
    hs2_ex, hs2_old, hs2_u, hs2_ph, hs2_rd⟩ := hs2
  have hex3 : ExchangesOk s3.exchanges s3.oldest r ∧
      s3.server = s.server ∧ s3.config = s.config ∧ s3.rules = r ∧
      s3.read = s2.read ∧ s3.write = s.write ∧ s3.connection = s.connection ∧
      s3.decoder = s.decoder ∧ s3.reading = s.reading ∧ s3.segment = s.segment ∧
      s3.user = s.user ∧ s3.pending_handoff = s.pending_handoff := by
    have hex2 : ExchangesOk s2.exchanges s2.oldest s.rules := by
      rw [hs2_ex, hs2_old]; exact hI.exch hlive
    obtain ⟨he, c_rul, c_rd, c_wr, c_conn, c_dec, c_rng, c_seg, c_u, c_srv, c_cfg, c_ph⟩ :=
      exchanges_drop_oldest aR aM cB hH kK cC s2 s.rules hex2 hpn (hs2_rul ▸ hrp) (hs2_rul ▸ hrf) s3 hdrop
    exact ⟨hs2_rul ▸ he, c_srv.trans hs2_srv, c_cfg.trans hs2_cfg, c_rul.trans hs2_rul, c_rd,
      c_wr.trans hs2_wr, c_conn.trans hs2_conn, c_dec.trans hs2_dec,
      c_rng.trans hs2_rng, c_seg.trans hs2_seg,
      c_u.trans hs2_u, c_ph.trans hs2_ph⟩
  have hrc1 : Http1EngineRules.recvCount (log ++ [.sendResponse (finalCount log) st cl]) =
      Http1EngineRules.recvCount log := by
    rw [Http1EngineRules.recvCount_append]; rfl
  obtain ⟨evs2, hevs2, hI', es, hp, hb⟩ := server_start_response_step aR aM cB hH kK cC
    (hex3.2.1.trans hI.is_server) (hex3.2.2.1.trans hI.cfg)
    (by rw [hex3.2.2.2.2.2.2.2.1]; exact hI.dec_server)
    (by rw [hex3.2.2.2.2.2.2.2.1]; exact hI.dec_config)
    (by rw [hex3.2.2.2.2.2.2.2.1]; exact hI.dec_hb)
    (by rw [hex3.2.2.2.1]; exact hri') htr1
    (fun _ => by rw [hex3.2.2.2.1]; exact hex3.1)
    (fun hl => hex3.2.2.2.2.2.2.2.2.2.2.2.trans (hI.no_handoff (hex3.2.2.2.2.2.2.1 ▸ hl)))
    (by rw [hex3.2.2.2.2.2.2.2.2.2.1]; exact hI.seg_bound)
    (fun hl => by rw [hex3.2.2.2.2.2.2.2.2.1]; exact hI.again_started (hex3.2.2.2.2.2.2.1 ▸ hl))
    (fun hl => by rw [hex3.2.2.2.2.2.2.2.2.1, hex3.2.2.2.2.2.2.2.2.2.1]; exact hI.again_seg (hex3.2.2.2.2.2.2.1 ▸ hl))
    (fun h => by rw [hex3.2.2.2.1]; exact hcl_t h)
    (fun h => by rw [hex3.2.2.2.1, (hcl_f h).1, hsp0])
    (fun hl => by rw [hex3.2.2.2.2.2.2.1, hlive] at hl; cases hl)
    (fun hclf hl hr => by
      rw [hex3.2.2.2.2.1] at hr
      rw [hex3.2.2.2.1, hex3.2.2.2.2.2.2.2.2.1, hex3.2.2.2.2.2.2.2.1]
      rcases hs2_rd with heq | ⟨hpa, ⟨hd, -⟩ | ⟨hh, hsr0⟩⟩
      · rw [heq] at hr
        obtain ⟨hsr0, hag0, hnd0, hst0⟩ := hI.head_ok hlive hr
        exact ⟨by rw [(hcl_f hclf).2, hsr0], hag0,
          by rw [hrp]; exact specDue_of_noDue_snoc_final hst_fin hnd0,
          fun hs => by obtain ⟨hlt, hq⟩ := hst0 hs; exact ⟨by omega, hq⟩⟩
      · rw [hd] at hr; cases hr
      · obtain ⟨hs0, hag0, hnd0⟩ := hI.paused_ok hlive hpa
        exact ⟨hsr0, hag0, by rw [hrp]; exact specDue_of_noDue_snoc_final hst_fin hnd0,
          fun hs => by rw [hs0] at hs; cases hs⟩)
    (fun _ hl hr => by
      rw [hex3.2.2.2.2.1] at hr
      rw [hex3.2.2.2.1, hex3.2.2.2.2.2.2.2.2.1]
      rcases hs2_rd with heq | ⟨hpa, ⟨hd, -⟩ | ⟨hh, -⟩⟩
      · rw [heq] at hr
        obtain ⟨hs0, hag0, hnd0⟩ := hI.paused_ok hlive hr
        exact ⟨hs0, hag0, by rw [hrp]; exact specDue_of_noDue_snoc_final hst_fin hnd0⟩
      · rw [hd] at hr; cases hr
      · rw [hh] at hr; cases hr)
    (fun hclf rd hl hr => by
      rw [hex3.2.2.2.2.1] at hr
      rw [hex3.2.2.2.1, hex3.2.2.2.2.2.2.2.2.1, hex3.2.2.2.2.2.2.2.1, hrc1]
      rcases hs2_rd with heq | ⟨_, ⟨hd, -⟩ | ⟨hh, -⟩⟩
      · rw [heq] at hr
        obtain ⟨-, hrc0, hnum, htc, hrc_cl, hst0, hnh, hnst⟩ := hI.body_ok rd hlive hr
        exact ⟨by rw [(hcl_f hclf).1, hsp0], hrc0, hnum, htc,
          fun h => by rw [(hcl_f hclf).2, hrc_cl h], hst0, hnh, hnst⟩
      · rw [hd] at hr; cases hr
      · rw [hh] at hr; cases hr)
    (fun hclf hl hr => by
      rw [hex3.2.2.2.2.1] at hr
      rw [hex3.2.2.2.1]
      rcases hs2_rd with heq | ⟨_, ⟨_, hsr0⟩ | ⟨hh, -⟩⟩
      · rw [heq] at hr
        rw [(hcl_f hclf).2, hI.discard_ok hlive hr]
      · exact hsr0
      · rcases hr with hr | hr <;> (rw [hh] at hr; cases hr))
    (by rw [hex3.2.2.2.1]; exact herr')
    (by rw [hex3.2.2.2.2.2.1, hw_ready]; simp)
    number kind ca bytes hsr
  exact ⟨evs2, hevs2, hI', es, by rw [hex3.2.2.2.2.2.2.2.2.2.2.1] at hp; exact hp, hb⟩

theorem server_continue_now_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (exchange : connection.Info)
    (hallow : connection.Rules.interim_allowed s.rules false = ok true)
    (h : rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok s') :
    ∃ r, connection.Rules.interim_sent s.rules 100#u16 false = ok r ∧
      SameCore { s with rules := r } s' ∧ s'.user = s.user ∧
      ServerInv ctx s' (log ++ [.sendResponse (finalCount log) 100 false]) := by
  unfold rules.Http1.continue_now at h
  ok_simp h
  obtain ⟨r, hr, o, -, h⟩ := h
  have hsc : SameCore { s with rules := r } s' ∧ s'.user = s.user := by
    cases o with
    | none =>
      ok_simp h; subst h; exact ⟨SameCore.refl _, rfl⟩
    | some req =>
      ok_simp h
      obtain ⟨date, -, sl, -, rc, -, ctx', -, head, -, out, rback, -, s1, -, r1, e, out1, -, h⟩ := h
      cases r1 with
      | Err _ => ok_simp h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      | Ok _ =>
        ok_simp h
        obtain ⟨r2, e1, out2, -, h⟩ := h
        cases r2 with
        | Err _ => ok_simp h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        | Ok len =>
          dsimp only at h
          split at h
          · ok_simp h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · ok_simp h
            obtain ⟨head2, -, s2, h2, h3⟩ := h
            obtain ⟨sc2, hu2⟩ := active_core aR aM cB hH kK cC { s with encoder := e1, rules := r } s2 h2
            obtain ⟨sc3, hu3⟩ := send_core aR aM cB hH kK cC s2 _ s' h3
            have sc12 : SameCore { s with rules := r } s2 :=
              ⟨sc2.server, sc2.config, sc2.rules, sc2.read, sc2.write, sc2.connection,
               sc2.decoder, sc2.reading, sc2.segment, sc2.exchanges, sc2.oldest, sc2.handoff⟩
            exact ⟨sc12.trans sc3, hu3.trans hu2⟩
  obtain ⟨hstep, hri'⟩ := Http1EngineRules.interim_spec ch hI.rules_inv false hallow 100#u16
    (by decide) (by decide) (fun h => absurd rfl h) r hr
  obtain ⟨-, -, hrf, hrp, hrst, hrsp, hrsr, herr'⟩ := interim_sent_100_next s.rules r false hI.rules_inv.pend hallow hr
  have htr' := serverTraceOk_snoc_of hI.trace_ok hstep
  have hrc' : Http1EngineRules.recvCount (log ++ [.sendResponse (finalCount log) 100 false]) =
      Http1EngineRules.recvCount log := by rw [Http1EngineRules.recvCount_append]; rfl
  have hfc' : finalCount (log ++ [.sendResponse (finalCount log) 100 false]) = finalCount log := by
    rw [Http1EngineRules.finalCount_append, Http1EngineRules.finalCount_interim (by decide), Nat.add_zero]
  have hI_mid : ServerInv ctx { s with rules := r } (log ++ [.sendResponse (finalCount log) 100 false]) :=
    ⟨hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb, hri', htr',
     fun hl => by
       have := hI.exch hl
       exact ⟨this.distinct, fun k => by
           unfold Http1EngineRules.offOf; rw [hrf, hrp]; exact this.keys k,
         fun hp => by rw [hrf]; exact this.oldest_hit (hrp ▸ hp)⟩,
     hI.no_handoff, hI.seg_bound, hI.again_started, hI.again_seg,
     fun hl hsp => hI.stop_shape hl (hrsp ▸ hsp),
     fun hor => List.mem_append_left _ (hI.closed_log hor),
     fun hl hhd => by
       obtain ⟨h1, h2, h3, h4⟩ := hI.head_ok hl hhd
       exact ⟨hrsr.trans h1, h2, hrp ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h3,
         fun hs => by rw [hrp]; exact h4 hs⟩,
     fun hl hpa => by
       obtain ⟨h1, h2, h3⟩ := hI.paused_ok hl hpa
       exact ⟨h1, h2, hrp ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h3⟩,
     fun rd hl hbd => by
       obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI.body_ok rd hl hbd
       exact ⟨hrsp.trans h1, hrc' ▸ h2, hrc' ▸ h3, h4, fun hc => hrsr.trans (h5 hc), h6, h7, h8⟩,
     fun hl hdi => hrsr.trans (hI.discard_ok hl hdi),
     fun k hk info reason st hrow he => by
       obtain ⟨info0, h0, he0⟩ := herr' k hk info reason st hrow he
       exact hI.errors_final k (hrp ▸ hk) info0 reason st h0 he0⟩
  exact ⟨r, hr, hsc.1, hsc.2, hI_mid.of_sameCore hsc.1⟩

theorem server_send_error_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true) (hw_ready : s.write = .Ready)
    (exchange : connection.Info)
    (hrow0 : Http1EngineRules.rowAt s.rules 0 = some exchange)
    (hpn : 0 < s.rules.pending.val)
    (h : rules.Http1.send_error aR aM cB hH kK cC s exchange = ok s') :
    ∃ evs : List ServerEvent,
      (∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  unfold rules.Http1.send_error at h
  cases herr : exchange.error with
  | none =>
    rw [herr] at h; ok_simp h; subst h
    exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp⟩
  | some p =>
    rcases p with ⟨reason, status⟩
    rw [herr] at h
    dsimp only at h
    ok_simp h
    obtain ⟨a, b, -, kind, -, o, -, h⟩ := h
    cases o with
    | none =>
      ok_simp h; subst h
      exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp⟩
    | some req =>
      ok_simp h
      obtain ⟨date, -, o1, e, -, h⟩ := h
      cases o1 with
      | none =>
        ok_simp h; subst h
        have hsc0 : SameCore s { s with encoder := e, overrun := true } :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨[], by simp, by simpa using hI.of_sameCore hsc0, [], Pushed.refl _, by simp⟩
      | some p1 =>
        rcases p1 with ⟨pfx, head⟩
        dsimp only at h
        ok_simp h
        obtain ⟨b1, -, s1, h1, number, -, r, hfs, h⟩ := h
        have hs1 : SameCore s s1 ∧ s1.user = s.user := by
          split at h1
          · ok_simp h1; subst h1; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := e } _ s1 h1
            exact ⟨⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
              sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩, hu⟩
        have hI1 := hI.of_sameCore hs1.1
        have hsp1 : s1.rules.stop_processing = false := by
          cases e0 : s1.rules.stop_processing
          · rfl
          · have := (hI1.stop_shape (hs1.1.connection ▸ hlive) e0).1
            rcases this with h0 | ⟨_, h0, -⟩ <;> (rw [hs1.1.write, hw_ready] at h0; cases h0)
        have hst_fin : isInformational status.val = false :=
          hI.errors_final 0 hpn exchange reason status hrow0 herr
        obtain ⟨hstep, hri'⟩ := Http1EngineRules.error_spec ch hI1.rules_inv hsp1 reason status
          ⟨exchange, hs1.1.rules ▸ hrow0, herr⟩ (hs1.1.rules ▸ hpn) hst_fin r hfs
        cases a <;> (
          ok_simp h
          obtain ⟨s2, hres, s3, hdrop, hsr⟩ := h
          obtain ⟨evs2, hevs2, hI', es, hp, hb⟩ :=
            server_final_commit aR aM cB hH kK cC hI1 (hs1.1.connection ▸ hlive)
              (hs1.1.write ▸ hw_ready) hst_fin hfs hstep hri' (hs1.1.rules ▸ hpn) hres hdrop hsr
          refine ⟨[.sendResponse (finalCount log) status.val true] ++ evs2, ?_, by simpa [List.append_assoc] using hI',
            es, hs1.2 ▸ hp, hb⟩
          intro ev hev
          rcases List.mem_append.mp hev with h' | h'
          · simp at h'; subst h'; trivial
          · rcases hevs2 with rfl | rfl <;> simp at h'
            subst h'; trivial)

theorem server_fail_body_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (rd : Receiving) (hrd : s.read = .Body rd)
    (reason : fictionet_engine_http1.Error) (status : U16)
    (hst : isInformational status.val = false)
    (h : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s') :
    ServerInv ctx s' log ∧
    ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoReqHead e := by
  unfold rules.Http1.fail_body at h
  rw [hI.is_server] at h
  simp only [↓reduceIte] at h
  ok_simp h
  obtain ⟨r, hcf, h⟩ := h
  obtain ⟨hsp, hrc, hnum, -, -, -, -, -⟩ := hI.body_ok rd hlive hrd
  have hri' := Http1EngineRules.content_failed_spec ch hI.rules_inv hsp hrc rd.number hnum reason status r hcf
  obtain ⟨hsr', hsp', hrp', hrf', herr'⟩ :=
    rowAt_error_of_content_failed s.rules r rd.number reason status hst hI.rules_inv.start hI.rules_inv.pend hcf hI.errors_final
  obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC { s with server := true, read := .Discard, rules := r }
    (Event.Error rd.number reason) s' h
  have hI1 : ServerInv ctx { s with server := true, read := .Discard, rules := r } log :=
    ⟨rfl, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb, hri', hI.trace_ok,
     fun hl => by
       have := hI.exch hl
       exact ⟨this.distinct, fun k => by
           unfold Http1EngineRules.offOf; rw [hrf', hrp']; exact this.keys k,
         fun hp0 => by rw [hrf']; exact this.oldest_hit (hrp' ▸ hp0)⟩,
     hI.no_handoff, hI.seg_bound, hI.again_started, hI.again_seg,
     fun hl hsp0 => (by rw [hsp', hsp] at hsp0; cases hsp0),
     hI.closed_log,
     fun _ hr => (by cases hr), fun _ hr => (by cases hr), fun _ _ hr => (by cases hr),
     fun _ _ => hsr', herr'⟩
  refine ⟨hI1.of_sameCore sc, ?_⟩
  rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
  · exact ⟨[Event.Error rd.number reason], hp, by simp [NoReqHead]⟩
  · exact ⟨[], hp, by simp⟩

theorem server_finish_receive_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hex : s.connection.live = true → ExchangesOk s.exchanges s.oldest s.rules)
    (hph : s.connection.live = true → s.pending_handoff = none)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hst0 : s.reading.started = false) (hag0 : s.reading.again = false)
    (hlive : s.connection.live = true)
    (rd : Receiving)
    (hsp : s.rules.stop_processing = false) (hrc : 0 < Http1EngineRules.recvCount log)
    (hnum : rd.number.val = (Http1EngineRules.recvCount log - 1) % 2 ^ 64)
    (hrd_cl : rd.close = true → s.rules.stop_requests = true)
    (hwe : s.write ≠ .Ended)
    (herr : ∀ k < s.rules.pending.val, ∀ info reason st,
      Http1EngineRules.rowAt s.rules k = some info →
      info.error = some (reason, st) → isInformational st.val = false)
    (trailers : Usize)
    (h : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok s') :
    ServerInv ctx s' (log ++ [.recvContent (Http1EngineRules.recvCount log - 1)]) ∧
    s'.connection = s.connection ∧ s'.reading = s.reading ∧
    ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoReqHead e := by
  unfold rules.Http1.finish_receive at h
  ok_simp h
  obtain ⟨pend, -, rread, rrules, rhist, rb, hbr, s1, hs1, h⟩ := h
  rw [hsrv] at hbr
  simp only [↓reduceIte] at hbr
  ok_simp hbr
  obtain ⟨r2, hce, bsr, hbsr, r3, rb1, hr3, heq_br⟩ := hbr
  simp only [Prod.mk.injEq] at heq_br
  obtain ⟨hre_eq, hrr_eq, hrh_eq, hrb_eq⟩ := heq_br
  subst hre_eq; subst hrr_eq; subst hrh_eq; subst hrb_eq
  have hbsre : bsr = r2.stop_requests := by
    unfold connection.Rules.impl.stop_requests at hbsr; ok_simp hbsr; exact hbsr.symm
  subst hbsre
  obtain ⟨hrp, hrst, hrsp, hsr2, hrf, herr2⟩ := rowAt_error_of_content_end s.rules r2 rd.number hri.start hri.pend hce
  obtain ⟨hstep, hri'⟩ := Http1EngineRules.content_end_spec ch hri hsp hrc rd.number hnum r2 hce
  have htr' := serverTraceOk_snoc_of htr hstep
  have hc_not : ServerEvent.close ∉ log := (hri.opened hsp).1
  have hnd' := content_end_clears_specDue hri hc_not hrc
  have hread_cases : (r3 = .Discard ∧ r2.stop_requests = true) ∨
      (r3 = .Head ∧ r2.stop_requests = false) ∨
      (r3 = .Paused) := by
    split at hr3
    · rename_i hsrt; ok_simp hr3; obtain ⟨rfl, rfl⟩ := hr3; exact Or.inl ⟨rfl, hsrt⟩
    · rename_i hsrf
      have hsrf' : r2.stop_requests = false := by simpa using hsrf
      ok_simp hr3
      obtain ⟨r4, hr4, heq4⟩ := hr3
      simp only [Prod.mk.injEq] at heq4
      obtain ⟨h4eq, -⟩ := heq4
      subst h4eq
      have hafter : ∀ h' : rules.after_request rd.close rd.after.connect = ok r4,
          (r4 = .Discard ∧ r2.stop_requests = true) ∨ (r4 = .Head ∧ r2.stop_requests = false) ∨ r4 = .Paused := by
        intro h'
        unfold rules.after_request at h'
        split at h'
        · rename_i hcl; ok_simp h'; subst h'
          exact Or.inl ⟨rfl, hsr2.trans (hrd_cl hcl)⟩
        · split at h' <;> (ok_simp h'; subst h'; simp [hsrf'])
      split at hr4
      · split at hr4
        · exact hafter hr4
        · ok_simp hr4; subst hr4; exact Or.inr (Or.inl ⟨rfl, hsrf'⟩)
      · exact hafter hr4
  have hs1' : SameCore { s with read := r3, rules := r2 } s1 ∧
      ∃ es, Pushed s.user s1.user es ∧ ∀ e ∈ es, NoReqHead e := by
    split at hs1
    · ok_simp hs1; subst hs1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
    · obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC { s with read := r3, rules := r2 } _ s1 hs1
      refine ⟨sc, ?_⟩
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact ⟨[Event.EndMessage rd.number trailers], hp, by simp [NoReqHead]⟩
      · exact ⟨[], hp, by simp⟩
  simp [hs1'.1.server, hsrv] at h
  subst h
  have hI0 : ServerInv ctx { s with read := r3, rules := r2 }
      (log ++ [.recvContent (Http1EngineRules.recvCount log - 1)]) :=
    ⟨hsrv, hcfg, hds, hdc, hdhb, hri', htr',
     fun hl => by
       have := hex hl
       exact ⟨this.distinct, fun k => by
           unfold Http1EngineRules.offOf; rw [hrf, hrp]; exact this.keys k,
         fun hp => by rw [hrf]; exact this.oldest_hit (hrp ▸ hp)⟩,
     hph, hseg,
     fun _ h => (by rw [hag0] at h; cases h),
     fun _ h => (by rw [hag0] at h; cases h),
     fun _ h => (by rw [hrsp, hsp] at h; cases h),
     (fun hor => by
       rcases hor with hl | hw
       · rw [hlive] at hl; cases hl
       · exact absurd hw hwe),
     (fun _ hhd => by
       rcases hread_cases with ⟨h1, -⟩ | ⟨-, hsr'⟩ | h1
       · rw [h1] at hhd; cases hhd
       · exact ⟨hsr', hag0, hrp ▸ hnd', fun hs => by rw [hst0] at hs; cases hs⟩
       · rw [h1] at hhd; cases hhd),
     fun _ hpa => ⟨hst0, hag0, hrp ▸ hnd'⟩,
     (fun _ _ hbd => by
       rcases hread_cases with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 <;> (rw [h1] at hbd; cases hbd)),
     (fun _ hdi => by
       rcases hread_cases with ⟨-, hsr'⟩ | ⟨h1, -⟩ | h1
       · exact hsr'
       · rcases hdi with hdi | hdi <;> (rw [h1] at hdi; cases hdi)
       · rcases hdi with hdi | hdi <;> (rw [h1] at hdi; cases hdi)),
     fun k hk info reason st hrow he => by
       obtain ⟨info0, h0, he0⟩ := herr2 k hk info reason st hrow he
       exact herr k (hrp ▸ hk) info0 reason st h0 he0⟩
  exact ⟨hI0.of_sameCore hs1'.1, hs1'.1.connection, hs1'.1.reading, hs1'.2⟩

theorem http1_insert_ok {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {r_old : connection.Rules PENDING} {o : Option Usize} {head : Option H}
    (hE : ExchangesOk s.exchanges s.oldest r_old)
    (hroom : r_old.pending.val < PENDING.val)
    (hfirst : s.rules.first = r_old.first)
    (hpend : s.rules.pending.val = r_old.pending.val + 1)
    (hnext : r_old.next_number.val = (r_old.first.val + r_old.pending.val) % 2 ^ 64)
    (hins : rules.Http1.insert aR aM cB hH kK cC s r_old.next_number head = ok (o, s')) :
    o ≠ none ∧ ExchangesOk s'.exchanges s'.oldest s.rules ∧
    s'.server = s.server ∧ s'.config = s.config ∧ s'.rules = s.rules ∧
    s'.read = s.read ∧ s'.write = s.write ∧ s'.connection = s.connection ∧
    s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
    s'.user = s.user ∧ s'.pending_handoff = s.pending_handoff := by
  unfold rules.Http1.insert at hins
  ok_simp hins
  obtain ⟨res, t', ht', hins⟩ := hins
  obtain ⟨row, rfl, -, hex'⟩ := exchanges_insert_ok hE hroom hfirst hpend hnext ht' rfl
  ok_simp hins
  obtain ⟨p, hp, hins⟩ := hins
  have hpe : p = s.rules.pending := by unfold connection.Rules.impl.pending at hp; ok_simp hp; exact hp.symm
  subst hpe
  split at hins
  · rename_i hp1
    ok_simp hins; obtain ⟨rfl, rfl⟩ := hins
    simp only [hp1, ↓reduceIte] at hex'
    exact ⟨by simp, hex', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i hnp1
    ok_simp hins; obtain ⟨rfl, rfl⟩ := hins
    simp only [hnp1, ↓reduceIte] at hex'
    exact ⟨by simp, hex', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem server_head_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hex : ExchangesOk s.exchanges s.oldest s.rules)
    (hph : s.pending_handoff = none)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hags : s.reading.again = true → s.reading.started = true)
    (hagseg : s.reading.again = true → s.segment ≠ none)
    (hlive : s.connection.live = true)
    (hsr0 : s.rules.stop_requests = false)
    (hpend_lt : s.rules.pending.val < PENDING.val)
    (hnd0 : ∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k))
    (hwe : s.write ≠ .Ended)
    (herr : ∀ k < s.rules.pending.val, ∀ info reason st,
      Http1EngineRules.rowAt s.rules k = some info →
      info.error = some (reason, st) → isInformational st.val = false)
    {bytes : Slice U8} {rows : Slice fictionet_proto_http1.http1.lines.Row}
    {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hbytes : Http1.octets aR aM cB hH kK cC s = ok bytes)
    (hR : Http1Rfc.RequestHeadReads ch bytes s.decoder.request rows rl fs kind)
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (hstop_emp : (s.decoder.request.kind = .None ∨ s.decoder.request.kind = .Length 0#u64) →
      s.reading.started = false ∧ s.reading.again = false)
    (hstop_body : (s.decoder.request.kind = .Chunked ∨ ∃ n, s.decoder.request.kind = .Length n ∧ n ≠ 0#u64) →
      s.reading.started = true ∧ s.decoder.state ≠ .Head ∧ ∀ a, s.decoder.state ≠ .Stopped a)
    (h : rules.Http1.server_head aR aM cB hH kK cC s = ok s') :
    ∃ evs : List ServerEvent,
      (evs = [] ∨ evs = [.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs]) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        ∀ num, Event.RequestHead num ∈ es →
          ∃ k m v fs', ServerEvent.recvRequest k m v fs' ∈ evs ∧ k % 2 ^ 64 = num.val := by
  have hsp0 : s.rules.stop_processing = false := by
    cases e : s.rules.stop_processing
    · rfl
    · rw [hri.procReq e] at hsr0; cases hsr0
  unfold rules.Http1.server_head at h
  ok_simp h
  obtain ⟨head, hhead, oc, hoc, s1, hs1, asked, safe, idem, hmf, modern, hmod, empty, hempty,
    connect, hconn_eq, b, hb, o, rr, hrr, h⟩ := h
  have hk : head = s.decoder.request := by
    unfold fictionet_proto_http1.http1.decoder.Decoder.request_head at hhead
    ok_simp hhead; exact hhead.symm
  subst hk
  rw [hoc] at hbytes; simp only [ok_eq_ok] at hbytes; subst hbytes
  obtain ⟨m, hm, hsb⟩ := method_sb hR
  rw [hm] at hs1; simp only [ok_eq_ok] at hs1; subst hs1
  obtain ⟨asked', safe', idem', hmf', ha', hs'⟩ := method_facts_spec m
  rw [hmf'] at hmf; simp only [ok_eq_ok, Prod.mk.injEq] at hmf
  obtain ⟨rfl, rfl, rfl⟩ := hmf
  rw [at_least_11_spec] at hmod; simp only [ok_eq_ok] at hmod; subst hmod
  obtain ⟨e_emp, he_emp, hee⟩ := empty_body_iff ctx.strict hf _ hR.body
  rw [he_emp] at hempty; simp only [ok_eq_ok] at hempty; subst hempty
  have hAcc : Http1EngineRules.Accepted ch rl.method rl.version fs
      { asked := asked', close := s.decoder.request.close, received := e_emp,
        work := connection.Work.Waiting, upgrade := s.decoder.request.connection_upgrade, error := none,
        traits := { modern := (Http1Bridge.Head.specVersion s.decoder.request.version).atLeast11, safe := safe', idempotent := idem' },
        expect := { continue_due := b, sent100 := false, expects := s.decoder.request.expect_continue } } := by
    refine accepted_of_reads hR hf hsb hee _ ha' hs' rfl rfl rfl rfl rfl rfl rfl ?_
    simp only
    split at hb
    · split at hb <;> (simp only [ok_eq_ok] at hb; subst hb; simp [*])
    · simp only [ok_eq_ok] at hb; subst hb; simp [*]
  have hspec := Http1EngineRules.receive_request_spec ch hri (Or.inl hAcc) hnd0 (o, rr) hrr
  have herr' := rowAt_error_of_receive_request s.rules rr _ o hri.start hri.pend hrr
    (fun _ _ he => by cases he) herr
  have hrr_flags : rr.stop_processing = s.rules.stop_processing ∧
      (o ≠ none → rr.pending.val = s.rules.pending.val + 1 ∧
        rr.first = s.rules.first ∧
        rr.stop_requests = (s.rules.stop_requests || s.decoder.request.close)) := by
    rcases Http1EngineRules.receive_request_ok s.rules _ (o, rr) hri.start hri.pend hrr with
      ⟨h1, h2⟩ | ⟨hsrf, -, r1, hIns, -, -, hp_r, hf_r, -, -, -, hsr_r, hsp_r⟩
    · dsimp only at h1 h2; exact ⟨by rw [h2], fun hne => absurd h1 hne⟩
    · dsimp only at hp_r hf_r hsr_r hsp_r
      exact ⟨hsp_r, fun _ => ⟨by rw [hp_r, hIns.pending], hf_r.trans hIns.first, by rw [hsr_r, hsrf]; rfl⟩⟩
  cases o with
  | none =>
    exfalso
    unfold connection.Rules.receive_request at hrr
    simp only [hsr0, Bool.false_eq_true, ↓reduceIte] at hrr
    ok_simp hrr
    obtain ⟨o0, r0, hi0, hrr⟩ := hrr
    have ho0 : o0 = none := by
      cases o0 with
      | none => rfl
      | some _ => dsimp only at hrr; split at hrr <;> (try split at hrr) <;> simp at hrr
    subst ho0
    unfold connection.Rules.insert at hi0
    have hnotge : ¬ (s.rules.pending ≥ PENDING) := by simp [ge_iff_le, UScalar.le_equiv]; omega
    split at hi0
    · exact absurd ‹_› hnotge
    · ok_simp hi0
      obtain ⟨idx, hidx, hi0⟩ := hi0
      have hsl := Http1EngineRules.slot_ok s.rules s.rules.pending idx hri.start hri.pend hidx
      split at hi0
      · rename_i hge
        simp [ge_iff_le, UScalar.le_equiv] at hge; omega
      · ok_simp hi0
        obtain ⟨_, _, _, _, _, _, _, _, _, hi0⟩ := hi0
        split at hi0
        · ok_simp hi0; obtain ⟨_, _, heq⟩ := hi0
          simp at heq
        · simp at hi0
  | some number =>
    rcases hspec with ⟨h0, -⟩ | ⟨hnum_eq, hstep, hri'⟩
    · cases h0
    · simp only [Option.some.injEq] at hnum_eq
      subst hnum_eq
      obtain ⟨hrp', hrf', hrsr'⟩ := hrr_flags.2 (by simp)
      have htr' := serverTraceOk_snoc_of htr hstep
      have hL := hri.live (hri.opened hsp0).1
      have hnum_val : s.rules.next_number.val = Http1EngineRules.recvCount log % 2 ^ 64 := hL.next
      have hrc' : Http1EngineRules.recvCount (log ++ [.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs]) =
          Http1EngineRules.recvCount log + 1 := by
        rw [Http1EngineRules.recvCount_append]; rfl
      have hnext_mod : s.rules.next_number.val = (s.rules.first.val + s.rules.pending.val) % 2 ^ 64 := by
        rw [hL.next, hL.first, hL.count]; simp [Nat.add_mod]
      ok_simp h
      obtain ⟨o1, s_ins, hins, h⟩ := h
      obtain ⟨hins_some, hins_ex, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11⟩ :=
        http1_insert_ok aR aM cB hH kK cC (s := { s with rules := rr }) hex hpend_lt hrf' hrp' hnext_mod hins
      have hins_ex' : ExchangesOk s_ins.exchanges s_ins.oldest rr := hins_ex
      cases o1 with
      | none => exact absurd rfl hins_some
      | some row =>
        ok_simp h
        obtain ⟨req, -, o2, gmb, hgm, t_upd, ht_upd, h⟩ := h
        have hex_upd : ExchangesOk t_upd s_ins.oldest rr := by
          cases o2 with
          | none =>
            ok_simp ht_upd; subst ht_upd
            exact exchanges_get_mut hins_ex' row none gmb hgm none
          | some ex =>
            ok_simp ht_upd; subst ht_upd
            exact exchanges_get_mut hins_ex' row (some ex) gmb hgm (some { ex with request := req })
        have htail : ∀ (s_a : Http1 B H K C HEAD LINES PENDING USER WIRE)
            (hsa_srv : s_a.server = true) (hsa_cfg : s_a.config = config)
            (hsa_rules : s_a.rules = rr) (hsa_read : s_a.read = s_ins.read)
            (hsa_write : s_a.write = s.write) (hsa_conn : s_a.connection = s.connection)
            (hsa_dec : s_a.decoder = s.decoder) (hsa_rng : s_a.reading = s.reading)
            (hsa_seg : s_a.segment = s.segment) (hsa_ex : ExchangesOk s_a.exchanges s_a.oldest rr)
            (hsa_u : s_a.user = s.user) (hsa_ph : s_a.pending_handoff = none)
            (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) {abs_flag : Bool}
            (hexp : rules.Http1.expose_request_fields aR aM cB hH kK cC s_a abs_flag = ok s2)
            (r_next : Read)
            (hr_next : (if e_emp = true then rules.after_request s.decoder.request.close connect
              else ok (Read.Body ⟨s.rules.next_number, s.decoder.request.close, false, false,
                ⟨connect, false, false⟩⟩)) = ok r_next)
            (s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
            (hact : rules.Http1.active aR aM cB hH kK cC
              { s2 with connection := { s2.connection with peer11 := Bool.or s2.connection.peer11 (Http1Bridge.Head.specVersion s.decoder.request.version).atLeast11 },
                        read := r_next } = ok s3)
            (s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
            (he1 : rules.Http1.emit aR aM cB hH kK cC s3 (Event.RequestHead s.rules.next_number) = ok s4)
            (he2 : (if e_emp = true then rules.Http1.emit aR aM cB hH kK cC s4 (Event.EndMessage s.rules.next_number 0#usize)
              else ok s4) = ok s'),
            ServerInv ctx s' (log ++ [.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs]) ∧
            ∃ es, Pushed s.user s'.user es ∧
              ∀ num, Event.RequestHead num ∈ es →
                ∃ k m v fs', ServerEvent.recvRequest k m v fs' ∈ [.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs] ∧
                  k % 2 ^ 64 = num.val := by
          intro s_a hsa_srv hsa_cfg hsa_rules hsa_read hsa_write hsa_conn hsa_dec hsa_rng
            hsa_seg hsa_ex hsa_u hsa_ph s2 abs_flag hexp r_next hr_next s3 hact s4 he1 he2
          have hs2 : SameCore s_a s2 ∧ s2.user = s_a.user := by
            unfold rules.Http1.expose_request_fields at hexp
            split at hexp
            · ok_simp hexp; obtain ⟨cnt, -, a, b1, vis, -, hexp⟩ := hexp; subst hexp
              exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
            · ok_simp hexp; subst hexp
              exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          obtain ⟨sc3, hu3⟩ := active_core aR aM cB hH kK cC _ s3 hact
          obtain ⟨sc4, hp4⟩ := emit_core aR aM cB hH kK cC s3 (Event.RequestHead s.rules.next_number) s4 he1
          have hfin_push : SameCore s4 s' ∧ ∃ es', Pushed s4.user s'.user es' ∧ ∀ e ∈ es', NoReqHead e := by
            split at he2
            · obtain ⟨sc5, hp5⟩ := emit_core aR aM cB hH kK cC s4 (Event.EndMessage s.rules.next_number 0#usize) s' he2
              rcases hp5 with ⟨-, hp5⟩ | ⟨-, hp5⟩
              · exact ⟨sc5, [Event.EndMessage s.rules.next_number 0#usize], hp5, by simp [NoReqHead]⟩
              · exact ⟨sc5, [], hp5, by simp⟩
            · ok_simp he2; subst he2; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
          have hsc3' : SameCore s3 s' := sc4.trans hfin_push.1
          have hpush : ∃ es, Pushed s.user s'.user es ∧
              ∀ num, Event.RequestHead num ∈ es →
                ∃ k m v fs', ServerEvent.recvRequest k m v fs' ∈ [.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs] ∧
                  k % 2 ^ 64 = num.val := by
            obtain ⟨es', hp', hno'⟩ := hfin_push.2
            have hu30 : s3.user = s.user := hu3.trans (hs2.2.trans hsa_u)
            rcases hp4 with ⟨-, hp4⟩ | ⟨-, hp4⟩
            · refine ⟨[Event.RequestHead s.rules.next_number] ++ es', (hu30 ▸ hp4).trans hp', fun num hmem => ?_⟩
              rcases List.mem_append.mp hmem with hm1 | hm2
              · simp at hm1; subst hm1
                exact ⟨Http1EngineRules.recvCount log, rl.method, rl.version, fs, by simp, hnum_val.symm⟩
              · exact False.elim (hno' _ hm2)
            · refine ⟨es', by simpa using (hu30 ▸ hp4).trans hp', fun num hmem => False.elim (hno' _ hmem)⟩
          have hkind_cases : (e_emp = true ∧ (s.decoder.request.kind = .None ∨ s.decoder.request.kind = .Length 0#u64)) ∨
              (e_emp = false ∧ (s.decoder.request.kind = .Chunked ∨ ∃ n, s.decoder.request.kind = .Length n ∧ n ≠ 0#u64)) := by
            have hk_rfc := DecodeFacts.request_kind ctx.strict hf
            have hag := hR.body
            cases hdk : s.decoder.request.kind with
            | «None» =>
              rw [hdk] at he_emp; simp [rules.empty_body] at he_emp
              exact Or.inl ⟨he_emp, Or.inl rfl⟩
            | Length len =>
              rw [hdk] at he_emp; simp [rules.empty_body] at he_emp
              by_cases hz : len = 0#u64
              · subst hz; simp at he_emp; exact Or.inl ⟨he_emp, Or.inr rfl⟩
              · simp [hz] at he_emp; exact Or.inr ⟨he_emp, Or.inr ⟨len, rfl, hz⟩⟩
            | Chunked =>
              rw [hdk] at he_emp; simp [rules.empty_body] at he_emp
              exact Or.inr ⟨he_emp, Or.inl rfl⟩
            | Tunnel | Switched | UntilClose =>
              rw [hdk] at hag
              rcases hk_rfc with ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h] at hag <;> simp [Http1Bridge.Head.KindAgrees] at hag
          have hI3 : ServerInv ctx s3 (log ++ [.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs]) := by
            refine ⟨sc3.server.trans (hs2.1.server.trans hsa_srv),
              sc3.config.trans (hs2.1.config.trans hsa_cfg),
              by rw [sc3.decoder, hs2.1.decoder, hsa_dec]; exact hds,
              by rw [sc3.decoder, hs2.1.decoder, hsa_dec]; exact hdc,
              by rw [sc3.decoder, hs2.1.decoder, hsa_dec]; exact hdhb,
              by rw [sc3.rules, hs2.1.rules, hsa_rules]; exact hri', htr',
              fun _ => by rw [sc3.exchanges, sc3.oldest, sc3.rules, hs2.1.exchanges, hs2.1.oldest, hs2.1.rules, hsa_rules]; exact hsa_ex,
              fun _ => sc3.handoff.trans (hs2.1.handoff.trans hsa_ph),
              by rw [sc3.segment, hs2.1.segment, hsa_seg]; exact hseg,
              fun _ => by rw [sc3.reading, hs2.1.reading, hsa_rng]; exact hags,
              fun _ => by rw [sc3.reading, sc3.segment, hs2.1.reading, hs2.1.segment, hsa_rng, hsa_seg]; exact hagseg,
              fun _ hsp => (by rw [sc3.rules, hs2.1.rules, hsa_rules, hrr_flags.1, hsp0] at hsp; cases hsp),
              (fun hor => by
                rcases hor with hl | hw
                · rw [sc3.connection] at hl; dsimp only at hl; rw [hs2.1.connection, hsa_conn, hlive] at hl; cases hl
                · rw [sc3.write, hs2.1.write, hsa_write] at hw; exact absurd hw hwe),
              ?_, ?_, ?_, ?_,
              by rw [sc3.rules, hs2.1.rules, hsa_rules]; exact herr'⟩
            · intro _ hhd
              rw [sc3.read] at hhd
              rw [sc3.rules, hs2.1.rules, hsa_rules, sc3.reading, hs2.1.reading, hsa_rng]
              rcases hkind_cases with ⟨he_t, hk_emp⟩ | ⟨he_f, -⟩
              · subst he_t; simp only [↓reduceIte] at hr_next
                unfold rules.after_request at hr_next
                split at hr_next
                · ok_simp hr_next; subst hr_next; cases hhd
                · rename_i hcl_f
                  have hcl_f' : s.decoder.request.close = false := by simpa using hcl_f
                  split at hr_next
                  · ok_simp hr_next; subst hr_next; cases hhd
                  · ok_simp hr_next; subst hr_next
                    obtain ⟨hst_f, hag_f⟩ := hstop_emp hk_emp
                    exact ⟨by rw [hrsr', hsr0, hcl_f']; rfl, hag_f,
                      by rw [hrp']; exact recv_empty_noDue ctx.strict hf (hee.mp rfl) hri hnd0 (hri.opened hsp0).1,
                      fun hs => by rw [hst_f] at hs; cases hs⟩
              · subst he_f; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr_next
                subst hr_next; cases hhd
            · intro _ hpa
              rw [sc3.read] at hpa
              rw [sc3.rules, hs2.1.rules, hsa_rules, sc3.reading, hs2.1.reading, hsa_rng]
              rcases hkind_cases with ⟨he_t, hk_emp⟩ | ⟨he_f, -⟩
              · subst he_t; obtain ⟨hst_f, hag_f⟩ := hstop_emp hk_emp
                exact ⟨hst_f, hag_f,
                  by rw [hrp']; exact recv_empty_noDue ctx.strict hf (hee.mp rfl) hri hnd0 (hri.opened hsp0).1⟩
              · subst he_f; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr_next
                subst hr_next; cases hpa
            · intro rd _ hbd
              rw [sc3.read] at hbd
              rw [sc3.rules, hs2.1.rules, hsa_rules, sc3.reading, hs2.1.reading, hsa_rng,
                sc3.decoder, hs2.1.decoder, hsa_dec, hrc']
              rcases hkind_cases with ⟨he_t, -⟩ | ⟨he_f, hk_bd⟩
              · subst he_t; simp only [↓reduceIte] at hr_next
                unfold rules.after_request at hr_next
                split at hr_next
                · ok_simp hr_next; subst hr_next; cases hbd
                · split at hr_next <;> (ok_simp hr_next; subst hr_next; cases hbd)
              · subst he_f; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr_next
                subst hr_next; cases hbd
                obtain ⟨hst_t, hnh, hnst⟩ := hstop_body hk_bd
                exact ⟨by rw [hrr_flags.1, hsp0], by omega, by simpa using hnum_val, rfl,
                  fun hc => by dsimp only at hc; rw [hrsr', hc]; simp, hst_t, hnh, hnst⟩
            · intro _ hdi
              rw [sc3.read] at hdi
              rw [sc3.rules, hs2.1.rules, hsa_rules]
              rcases hkind_cases with ⟨he_t, -⟩ | ⟨he_f, -⟩
              · subst he_t; simp only [↓reduceIte] at hr_next
                unfold rules.after_request at hr_next
                split at hr_next
                · rename_i hcl_t; ok_simp hr_next; subst hr_next; rw [hrsr', hcl_t]; simp
                · split at hr_next <;> (ok_simp hr_next; subst hr_next; rcases hdi with h | h <;> cases h)
              · subst he_f; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr_next
                subst hr_next; rcases hdi with h | h <;> cases h
          exact ⟨hI3.of_sameCore hsc3', hpush⟩
        split at h <;> (
          ok_simp h
          obtain ⟨s2, hexp, r_next, hr_next, s3, hact, s4, he1, he2⟩ := h
          obtain ⟨hI', hpush⟩ := htail { s_ins with exchanges := t_upd } (hi1.trans hsrv) (hi2.trans hcfg) hi3 rfl
            hi5 hi6 hi7 hi8 hi9
            hex_upd hi10 (hi11.trans hph) s2 hexp r_next hr_next s3 hact s4 he1 he2
          exact ⟨[.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs], Or.inr rfl, hI', hpush⟩)

theorem server_rejected_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hex : ExchangesOk s.exchanges s.oldest s.rules)
    (hph : s.pending_handoff = none)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hags : s.reading.again = true → s.reading.started = true)
    (hagseg : s.reading.again = true → s.segment ≠ none)
    (hlive : s.connection.live = true)
    (hsr0 : s.rules.stop_requests = false)
    (hpend_lt : s.rules.pending.val < PENDING.val)
    (hnd0 : ∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k))
    (hwe : s.write ≠ .Ended)
    (herr : ∀ k < s.rules.pending.val, ∀ info reason st,
      Http1EngineRules.rowAt s.rules k = some info →
      info.error = some (reason, st) → isInformational st.val = false)
    (err : fictionet_proto_http1.http1.head.RequestError)
    (h : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok s') :
    ∃ evs : List ServerEvent,
      (evs = [] ∨ evs = [.recvRequest (Http1EngineRules.recvCount log) [] http11 []]) ∧
      ServerInv ctx s' (log ++ evs) ∧
      s'.connection = s.connection ∧ s'.reading = s.reading ∧ s'.user = s.user := by
  have hsp0 : s.rules.stop_processing = false := by
    cases e : s.rules.stop_processing
    · rfl
    · rw [hri.procReq e] at hsr0; cases hsr0
  unfold rules.Http1.server_rejected at h
  ok_simp h
  obtain ⟨reason, -, status, hst, rh, -, oc, -, s1, -, asked, x1, x2, -, req, -, o, rr, hrr, h⟩ := h
  have hst_fin := error_status_not_info reason status hst
  have hRef : Http1EngineRules.Refused
      { asked := asked, close := true, received := true, work := connection.Work.Waiting,
        upgrade := false, error := some (reason, status),
        traits := { modern := true, safe := false, idempotent := true },
        expect := { continue_due := false, sent100 := false, expects := false } } :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hspec := Http1EngineRules.receive_request_spec (m := []) (v := http11) ch hri (Or.inr ⟨hRef, rfl⟩) hnd0 (o, rr) hrr
  have herr' := rowAt_error_of_receive_request s.rules rr _ o hri.start hri.pend hrr
    (fun _ st' he => by simp at he; rw [← he.2]; exact hst_fin) herr
  have hrr_flags : rr.stop_processing = s.rules.stop_processing ∧
      (o ≠ none → rr.pending.val = s.rules.pending.val + 1 ∧
        rr.first = s.rules.first ∧ rr.stop_requests = true) := by
    rcases Http1EngineRules.receive_request_ok s.rules _ (o, rr) hri.start hri.pend hrr with
      ⟨h1, h2⟩ | ⟨-, -, r1, hIns, -, -, hp_r, hf_r, -, -, -, hsr_r, hsp_r⟩
    · dsimp only at h1 h2; exact ⟨by rw [h2], fun hne => absurd h1 hne⟩
    · dsimp only at hp_r hf_r hsr_r hsp_r
      exact ⟨hsp_r, fun _ => ⟨by rw [hp_r, hIns.pending], hf_r.trans hIns.first, hsr_r⟩⟩
  cases o with
  | none =>
    exfalso
    unfold connection.Rules.receive_request at hrr
    simp only [hsr0, Bool.false_eq_true, ↓reduceIte] at hrr
    ok_simp hrr
    obtain ⟨o0, r0, hi0, hrr⟩ := hrr
    have ho0 : o0 = none := by
      cases o0 with
      | none => rfl
      | some _ => dsimp only at hrr; split at hrr <;> simp at hrr
    subst ho0
    unfold connection.Rules.insert at hi0
    have hnotge : ¬ (s.rules.pending ≥ PENDING) := by simp [ge_iff_le, UScalar.le_equiv]; omega
    split at hi0
    · exact absurd ‹_› hnotge
    · ok_simp hi0
      obtain ⟨idx, hidx, hi0⟩ := hi0
      have hsl := Http1EngineRules.slot_ok s.rules s.rules.pending idx hri.start hri.pend hidx
      split at hi0
      · rename_i hge
        simp [ge_iff_le, UScalar.le_equiv] at hge; omega
      · ok_simp hi0
        obtain ⟨_, _, _, _, _, _, _, _, _, hi0⟩ := hi0
        split at hi0
        · ok_simp hi0; obtain ⟨_, _, heq⟩ := hi0
          simp at heq
        · simp at hi0
  | some number =>
    rcases hspec with ⟨h0, -⟩ | ⟨hnum_eq, hstep, hri'⟩
    · cases h0
    · simp only [Option.some.injEq] at hnum_eq
      subst hnum_eq
      obtain ⟨hrp', hrf', hrsr'⟩ := hrr_flags.2 (by simp)
      have htr' := serverTraceOk_snoc_of htr hstep
      have hL := hri.live (hri.opened hsp0).1
      have hnext_mod : s.rules.next_number.val = (s.rules.first.val + s.rules.pending.val) % 2 ^ 64 := by
        rw [hL.next, hL.first, hL.count]; simp [Nat.add_mod]
      ok_simp h
      obtain ⟨o1, s_ins, hins, h⟩ := h
      obtain ⟨hins_some, hins_ex, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11⟩ :=
        http1_insert_ok aR aM cB hH kK cC (s := { s with rules := rr }) hex hpend_lt hrf' hrp' hnext_mod hins
      have hins_ex' : ExchangesOk s_ins.exchanges s_ins.oldest rr := hins_ex
      cases o1 with
      | none => exact absurd rfl hins_some
      | some row =>
        ok_simp h
        obtain ⟨o2, gmb, hgm, h⟩ := h
        have hfin : s'.server = true ∧ s'.config = config ∧ s'.rules = rr ∧
            s'.read = .Discard ∧ s'.write = s.write ∧ s'.connection = s.connection ∧
            s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
            ExchangesOk s'.exchanges s'.oldest rr ∧ s'.user = s.user ∧ s'.pending_handoff = none := by
          cases o2 with
          | none =>
            ok_simp h; subst h
            exact ⟨hi1.trans hsrv, hi2.trans hcfg, hi3, rfl, hi5, hi6, hi7, hi8, hi9,
              exchanges_get_mut hins_ex' row none gmb hgm none, hi10, hi11.trans hph⟩
          | some ex =>
            ok_simp h; subst h
            exact ⟨hi1.trans hsrv, hi2.trans hcfg, hi3, rfl, hi5, hi6, hi7, hi8, hi9,
              exchanges_get_mut hins_ex' row (some ex) gmb hgm (some { ex with request := req }), hi10, hi11.trans hph⟩
        refine ⟨[.recvRequest (Http1EngineRules.recvCount log) [] http11 []], Or.inr rfl, ?_,
          hfin.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨hfin.1, hfin.2.1,
          by rw [hfin.2.2.2.2.2.2.1]; exact hds,
          by rw [hfin.2.2.2.2.2.2.1]; exact hdc,
          by rw [hfin.2.2.2.2.2.2.1]; exact hdhb,
          by rw [hfin.2.2.1]; exact hri', htr',
          fun _ => by rw [hfin.2.2.1]; exact hfin.2.2.2.2.2.2.2.2.2.1,
          fun _ => hfin.2.2.2.2.2.2.2.2.2.2.2,
          by rw [hfin.2.2.2.2.2.2.2.2.1]; exact hseg,
          fun _ => by rw [hfin.2.2.2.2.2.2.2.1]; exact hags,
          fun _ => by rw [hfin.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.1]; exact hagseg,
          fun _ hsp => (by rw [hfin.2.2.1, hrr_flags.1, hsp0] at hsp; cases hsp),
          (fun hor => by
            rcases hor with hl | hw
            · rw [hfin.2.2.2.2.2.1, hlive] at hl; cases hl
            · rw [hfin.2.2.2.2.1] at hw; exact absurd hw hwe),
          fun _ hr => (by rw [hfin.2.2.2.1] at hr; cases hr),
          fun _ hr => (by rw [hfin.2.2.2.1] at hr; cases hr),
          fun _ _ hr => (by rw [hfin.2.2.2.1] at hr; cases hr),
          fun _ _ => by rw [hfin.2.2.1]; exact hrsr',
          by rw [hfin.2.2.1]; exact herr'⟩

theorem server_rejected_stopped {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hsr : s.rules.stop_requests = true)
    (err : fictionet_proto_http1.http1.head.RequestError)
    (h : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok s') :
    SameCore { s with read := .Discard } s' ∧ s'.user = s.user := by
  unfold rules.Http1.server_rejected at h
  ok_simp h
  obtain ⟨reason, -, status, -, rh, -, oc, -, s1, -, asked, x1, x2, -, req, -, o, rr, hrr, h⟩ := h
  unfold connection.Rules.receive_request at hrr
  simp only [hsr, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hrr
  obtain ⟨rfl, rfl⟩ := hrr
  ok_simp h
  obtain ⟨r1, hr1, h⟩ := h
  unfold connection.Rules.end_requests at hr1
  ok_simp hr1
  have hr1e : r1 = s.rules := by
    rw [← hr1]
    cases hs : s.rules with
    | mk rows start pend first next errs unrep sp sr rg =>
      rw [hs] at hsr; dsimp only at hsr; subst hsr; rfl
  subst hr1e; subst h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem server_receive_data_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (rd : Receiving) (hrd : s.read = .Body rd) (b : Bool)
    (h : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s')) :
    ∃ evs : List ServerEvent,
      (evs = [] ∨ evs = [.recvContent (Http1EngineRules.recvCount log - 1)]) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoReqHead e := by
  unfold rules.Http1.receive_data at h
  cases hca : s.carry with
  | none =>
    rw [hca] at h; ok_simp h; obtain ⟨-, rfl⟩ := h
    exact ⟨[], Or.inl rfl, by simpa using hI, [], Pushed.refl _, by simp⟩
  | some span =>
    rw [hca] at h; dsimp only at h
    ok_simp h
    obtain ⟨r, rd1, hbr, h⟩ := h
    rw [hI.is_server] at hbr; simp only [↓reduceIte] at hbr
    ok_simp hbr
    obtain ⟨r1, hcont, heq_br⟩ := hbr
    simp only [Prod.mk.injEq] at heq_br
    obtain ⟨hr_eq, hrd_eq⟩ := heq_br
    subst hr_eq; subst hrd_eq
    obtain ⟨hsp, hrc, hnum, htc, hcl_sr, hst0, hnh, hnst⟩ := hI.body_ok rd hlive hrd
    obtain ⟨hstep, hri'⟩ := Http1EngineRules.content_spec ch hI.rules_inv hsp hrc rd.number hnum r1 hcont
    obtain ⟨hrp, hrst, hrsp, hrsr, hrf, herr'⟩ := rowAt_error_of_content s.rules r1 rd.number hI.rules_inv.start hI.rules_inv.pend hcont
    have htr' := serverTraceOk_snoc_of hI.trace_ok hstep
    have hrc' : Http1EngineRules.recvCount (log ++ [.recvContent (Http1EngineRules.recvCount log - 1)]) =
        Http1EngineRules.recvCount log := by rw [Http1EngineRules.recvCount_append]; rfl
    have hI_r1 : ServerInv ctx { s with rules := r1 }
        (log ++ [.recvContent (Http1EngineRules.recvCount log - 1)]) :=
      ⟨hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb, hri', htr',
       fun hl => by
         have := hI.exch hl
         exact ⟨this.distinct, fun k => by
             unfold Http1EngineRules.offOf; rw [hrf, hrp]; exact this.keys k,
           fun hp => by rw [hrf]; exact this.oldest_hit (hrp ▸ hp)⟩,
       hI.no_handoff, hI.seg_bound, hI.again_started, hI.again_seg,
       fun hl hsp0 => (by rw [hrsp, hsp] at hsp0; cases hsp0),
       fun hor => List.mem_append_left _ (hI.closed_log hor),
       fun _ hr => (by rw [hrd] at hr; cases hr),
       fun _ hr => (by rw [hrd] at hr; cases hr),
       fun rd' _ hbd => (by
         rw [hrd] at hbd; cases hbd
         exact ⟨hrsp.trans hsp, by rw [hrc']; exact hrc, by rw [hrc']; exact hnum, htc,
           fun hc => hrsr.trans (hcl_sr hc), hst0, hnh, hnst⟩),
       fun _ hr => (by rcases hr with hr | hr <;> (rw [hrd] at hr; cases hr)),
       fun k hk info reason st hrow he => by
         obtain ⟨info0, h0, he0⟩ := herr' k hk info reason st hrow he
         exact hI.errors_final k (hrp ▸ hk) info0 reason st h0 he0⟩
    split at h
    · ok_simp h
      obtain ⟨s1, hact, -, rfl⟩ := h
      obtain ⟨sc, hu⟩ := active_core aR aM cB hH kK cC { s with rules := r1, carry := none } s' hact
      have sc' : SameCore { s with rules := r1 } s' :=
        ⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
         sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩
      exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)], Or.inr rfl,
        hI_r1.of_sameCore sc', [], hu ▸ Pushed.refl _, by simp⟩
    · split at h
      · ok_simp h; obtain ⟨-, rfl⟩ := h
        exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)], Or.inr rfl,
          hI_r1.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          [], Pushed.refl _, by simp⟩
      · ok_simp h
        obtain ⟨sp, -, len, -, cnt, -, cut, -, h⟩ := h
        split at h
        · ok_simp h; obtain ⟨-, rfl⟩ := h
          exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)], Or.inr rfl,
            hI_r1.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            [], Pushed.refl _, by simp⟩
        · ok_simp h
          obtain ⟨bytes, -, o, -, s1, hact, s2, hem, -, rfl⟩ := h
          obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC { s with rules := r1, carry := o } s1 hact
          obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC s1 (Event.Content rd.number bytes) s' hem
          have sc' : SameCore { s with rules := r1 } s' :=
            SameCore.trans ⟨sc1.server, sc1.config, sc1.rules, sc1.read, sc1.write, sc1.connection,
              sc1.decoder, sc1.reading, sc1.segment, sc1.exchanges, sc1.oldest, sc1.handoff⟩ sc2
          refine ⟨[.recvContent (Http1EngineRules.recvCount log - 1)], Or.inr rfl,
            hI_r1.of_sameCore sc', ?_⟩
          rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
          · exact ⟨[Event.Content rd.number bytes], hu1 ▸ hp2, by simp [NoReqHead]⟩
          · exact ⟨[], hu1 ▸ hp2, by simp⟩

/-- Shared dispatch after `Decoder.step` in `read_message` on a server state. -/
theorem server_step_dispatch {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hrb : s.read = .Head ∨ ∃ rd, s.read = .Body rd)
    (hstart : s.reading.started = true)
    {held : Held B} (hseg_eq : s.segment = some held)
    {s0 : Slice U8} (hbytes0 : fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes = ok s0)
    {s1 : Slice U8} (htail : fields.tail s0 held.at = ok s1)
    {step : fictionet_proto_http1.http1.decoder.Step}
    {d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    (hstep : fictionet_proto_http1.http1.decoder.Decoder.step s.decoder s1 = ok (step, d'))
    {i : Usize} (_hi : held.at + step.consumed = ok i)
    {b3 : Bool}
    (hb3 : (if core.option.Option.is_some step.stop = true then ok false else ok true) = ok b3)
    {s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {b : Bool}
    (hdisp :
      (match step.event with
       | none =>
         do
         let b4 ← match step.stop with
           | none => ok false
           | some a => match a with
             | .Next => ok false | .Tunnel => ok false | .Switched => ok false | .Close => ok true
         if b4 then
           let self1 ← rules.Http1.gave_up aR aM cB hH kK cC
             { s with decoder := d', segment := some { held with «at» := i },
                      reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
           ok (true, self1)
         else
           ok (true, { s with decoder := d', segment := some { held with «at» := i },
                              reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } })
       | some event =>
         do
         let self1 ← rules.Http1.decoded aR aM cB hH kK cC
           { s with decoder := d', segment := some { held with «at» := i },
                    reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
           event held.at
         ok (true, self1)) = ok (b, s')) :
    ∃ evs : List ServerEvent,
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        ∀ num, Event.RequestHead num ∈ es →
          ∃ k m v fs', ServerEvent.recvRequest k m v fs' ∈ evs ∧ k % 2 ^ 64 = num.val := by
  have hm := decoder_step_meta s.decoder s1 hstep
  have hwe : s.write ≠ .Ended := by
    intro hwe
    have hc := hI.closed_log (Or.inr hwe)
    rcases hrb with hhd | ⟨rd, hbd⟩
    · have hsr0 := (hI.head_ok hlive hhd).1
      have hsp0 : s.rules.stop_processing = false := by
        cases e : s.rules.stop_processing
        · rfl
        · rw [hI.rules_inv.procReq e] at hsr0; cases hsr0
      exact (hI.rules_inv.opened hsp0).1 hc
    · exact (hI.rules_inv.opened (hI.body_ok rd hlive hbd).1).1 hc
  have hseg_b : olen held.bytes ≤ config.stream_segment.val := hI.seg_bound held hseg_eq
  have hs0_len : s0.val.length ≤ config.stream_segment.val := by
    have := octets_bytes aR held.bytes s0 hbytes0
    simp only [Slice.length] at this; omega
  have hs1_len : s1.val.length < Usize.max := by
    have := tail_len s0 held.at s1 htail
    simp only [Slice.length] at this
    have := ctx.segLt; omega
  have hb3_eq : b3 = core.option.Option.is_none step.stop := by
    cases hst : step.stop <;>
      (rw [hst] at hb3; simp [core.option.Option.is_some, core.option.Option.is_none] at hb3 ⊢; exact hb3)
  have hseg' : ∀ held', (some { held with «at» := i } : Option (Held B)) = some held' →
      olen held'.bytes ≤ config.stream_segment.val := by
    intro held' h'; cases h'; exact hseg_b
  rcases hrb with hhd | ⟨rd, hbd⟩
  · -- Case `s.read = .Head`
    obtain ⟨hsr0, -, hnd0, hst_hd⟩ := hI.head_ok hlive hhd
    obtain ⟨hpend_lt, q, hHat⟩ := hst_hd hstart
    have hd_state : s.decoder.state = .Head := hHat.state
    have hstep_ent := decoder_step_head_enter s.decoder s1 hd_state hstep
    by_cases hne : s1.val = []
    · obtain ⟨hst_eq, hd_eq⟩ := decoder_step_empty_head s.decoder s1 hd_state hne hstep
      have hev0 : step.event = none := by rw [hst_eq]
      have hst0 : step.stop = none := by rw [hst_eq]
      rw [hev0] at hdisp; dsimp only at hdisp; ok_simp hdisp
      obtain ⟨b4, hb4, hdisp⟩ := hdisp
      rw [hst0] at hb4; ok_simp hb4; subst hb4
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hdisp
      obtain ⟨-, rfl⟩ := hdisp
      refine ⟨[], ?_, [], Pushed.refl _, by simp⟩
      simp only [List.append_nil]
      exact ⟨hI.is_server, hI.cfg, hm.server.trans hI.dec_server,
        hm.config.trans hI.dec_config, hm.head_bounds.trans hI.dec_hb,
        hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff, hseg',
        fun _ h => (by simp [core.option.Option.is_some] at h),
        fun _ h => (by simp [core.option.Option.is_some] at h),
        hI.stop_shape, hI.closed_log,
        fun _ _ => ⟨hsr0, by simp [core.option.Option.is_some], hnd0,
          fun _ => ⟨hpend_lt, q, hd_eq ▸ hHat⟩⟩,
        fun _ hr => (by rw [hhd] at hr; cases hr),
        fun _ _ hr => (by rw [hhd] at hr; cases hr),
        fun _ hr => (by rcases hr with hr | hr <;> (rw [hhd] at hr; cases hr)),
        hI.errors_final⟩
    · have hstep_hd := Http1Rfc.step_head (serverLim config.decoder.limits) ch ctx.strict ctx.invTe
        ctx.honorKA ctx.scan ctx.headBound ctx.fit32 s.decoder q hHat hI.dec_server
        (by rw [hI.dec_config]; rfl) (by rw [hI.dec_config]; rfl)
        (by rw [hI.dec_config]; exact ctx.maxContent) s1 hne hs1_len ctx.headLt hstep
      rcases hstep_ent.2.2.2.2.1 hI.dec_server with hev | hev | ⟨err, hev⟩
      · rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
        obtain ⟨b4, hb4, hdisp⟩ := hdisp
        have hmid_inv : ServerInv ctx
            { s with decoder := d', segment := some { held with «at» := i },
                     reading := { s.reading with started := b3, again := (core.option.Option.is_some (none : Option fictionet_proto_http1.http1.decoder.Event) && core.option.Option.is_none step.stop) } } log := by
          refine ⟨hI.is_server, hI.cfg, hm.server.trans hI.dec_server,
            hm.config.trans hI.dec_config, hm.head_bounds.trans hI.dec_hb,
            hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff, hseg',
            fun _ h => (by simp [core.option.Option.is_some] at h),
            fun _ h => (by simp [core.option.Option.is_some] at h),
            hI.stop_shape, hI.closed_log,
            fun _ _ => ⟨hsr0, by simp [core.option.Option.is_some], hnd0, ?_⟩,
            fun _ hr => (by rw [hhd] at hr; cases hr),
            fun _ _ hr => (by rw [hhd] at hr; cases hr),
            fun _ hr => (by rcases hr with hr | hr <;> (rw [hhd] at hr; cases hr)),
            hI.errors_final⟩
          intro hst_b3
          have hsn : step.stop = none := by
            cases hst : step.stop with
            | none => rfl
            | some _ => rw [hb3_eq, hst] at hst_b3; simp [core.option.Option.is_none] at hst_b3
          by_cases hmore : (Http1BridgeLinesFacts.ref (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits)) (q ++ Http1Bridge.sb s1)).out = Http1BridgeLinesFacts.Out.more
          · exact ⟨hpend_lt, q ++ Http1Bridge.sb s1, (hstep_hd.1 hmore).2.2.2.1⟩
          · exact absurd hsn ((hstep_hd.2 hmore).1 hev)
        split at hdisp
        · ok_simp hdisp; obtain ⟨s_g, hg, -, rfl⟩ := hdisp
          unfold rules.Http1.gave_up at hg
          simp only [hI.is_server, ↓reduceIte, ok_eq_ok] at hg; subst hg
          exact ⟨[], by simpa using hmid_inv.of_sameCore (s' := { s with server := true, decoder := d', segment := some { held with «at» := i }, reading := { s.reading with started := b3, again := (core.option.Option.is_some (none : Option fictionet_proto_http1.http1.decoder.Event) && core.option.Option.is_none step.stop) }, overrun := true }) ⟨hI.is_server.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, [], Pushed.refl _, by simp⟩
        · ok_simp hdisp; obtain ⟨-, rfl⟩ := hdisp
          exact ⟨[], by simpa using hmid_inv, [], Pushed.refl _, by simp⟩
      · rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
        obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
        have hnm : (Http1BridgeLinesFacts.ref (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits)) (q ++ Http1Bridge.sb s1)).out ≠ Http1BridgeLinesFacts.Out.more := by
          intro hm0; have := (hstep_hd.1 hm0).1; rw [hev] at this; cases this
        obtain ⟨start, fls, ah, rl, fs, kind, hacc⟩ := (hstep_hd.2 hnm).2.1.mp hev
        obtain ⟨bytes, hoct, hR, -⟩ := ((hstep_hd.2 hnm).2.2 hev).2 start fls ah rl fs kind hacc
        have hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind :=
          (hacc.2.1 ⟨none, false, none, true, fun _ => false⟩ rfl).framing
        unfold rules.Http1.decoded at hdec; dsimp only at hdec
        have hbytes' : Http1.octets aR aM cB hH kK cC
            { s with decoder := d', segment := some { held with «at» := i },
                     reading := { s.reading with started := b3, again := (core.option.Option.is_some (some fictionet_proto_http1.http1.decoder.Event.RequestHead) && core.option.Option.is_none step.stop) },
                     head_at := held.at } = ok bytes := by
          unfold Http1.octets
          simp only [hbytes0, bind_ok, htail, hoct]
        have hhe := hstep_ent.1 hev
        obtain ⟨evs, hevs, hI', es, hp, hreq⟩ := server_head_step aR aM cB hH kK cC
          (s := { s with decoder := d', segment := some { held with «at» := i },
                         reading := { s.reading with started := b3, again := (core.option.Option.is_some (some fictionet_proto_http1.http1.decoder.Event.RequestHead) && core.option.Option.is_none step.stop) },
                         head_at := held.at })
          hI.is_server hI.cfg (hm.server.trans hI.dec_server) (hm.config.trans hI.dec_config)
          (hm.head_bounds.trans hI.dec_hb) hI.rules_inv hI.trace_ok (hI.exch hlive)
          (hI.no_handoff hlive) hseg'
          (fun h => by
            dsimp only at h
            simp [core.option.Option.is_some, core.option.Option.is_none] at h
            rw [hb3_eq, h]; rfl)
          (fun _ => by simp)
          hlive hsr0 hpend_lt hnd0 hwe hI.errors_final hbytes' hR hf
          (fun hk => by
            have hne0 := hhe.1 (by
              rcases hk with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr h)))
            cases hst : step.stop with
            | none => exact absurd hst hne0
            | some a =>
              dsimp only; rw [hb3_eq, hst]
              exact ⟨rfl, by simp [core.option.Option.is_some, core.option.Option.is_none]⟩)
          (fun hk => by
            obtain ⟨hsn, hnh, hnst⟩ := hhe.2 (by rcases hk with h | ⟨n, h, hn⟩; exact Or.inl h; exact Or.inr (Or.inr ⟨n, h, hn⟩))
            exact ⟨by rw [hb3_eq, hsn]; rfl, hnh, hnst⟩)
          hdec
        exact ⟨evs, hI', es, hp, hreq⟩
      · rw [hev] at hdisp; dsimp only at hdisp; ok_simp hdisp
        obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
        unfold rules.Http1.decoded at hdec; dsimp only at hdec
        obtain ⟨evs, -, hI', -, -, hu'⟩ := server_rejected_step aR aM cB hH kK cC
          (s := { s with decoder := d', segment := some { held with «at» := i },
                         reading := { s.reading with started := b3, again := (core.option.Option.is_some (some (fictionet_proto_http1.http1.decoder.Event.RejectedHead err)) && core.option.Option.is_none step.stop) },
                         head_at := held.at, visible_fields := none })
          hI.is_server hI.cfg (hm.server.trans hI.dec_server) (hm.config.trans hI.dec_config)
          (hm.head_bounds.trans hI.dec_hb) hI.rules_inv hI.trace_ok (hI.exch hlive)
          (hI.no_handoff hlive) hseg'
          (fun h => by simp [core.option.Option.is_some, core.option.Option.is_none] at h; rw [hb3_eq, h]; rfl)
          (fun _ => by simp)
          hlive hsr0 hpend_lt hnd0 hwe hI.errors_final err hdec
        exact ⟨evs, hI', [], hu' ▸ Pushed.refl _, by simp⟩
  · -- Case `s.read = .Body rd`
    obtain ⟨hsp, hrc, hnum, htc, hcl_sr, -, hnh, hnst⟩ := hI.body_ok rd hlive hbd
    obtain ⟨hnh', hbe, hend_st, hbrk_st, hnst', hsrv_st, hcnt_st⟩ :=
      decoder_step_body s.decoder s1 hnh hnst hstep
    have hmid_inv : ∀ (hsp_none : step.stop = none),
        ServerInv ctx
          { s with decoder := d', segment := some { held with «at» := i },
                   reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } } log := by
      intro hsp_none
      have hb3_t : b3 = true := by rw [hb3_eq, hsp_none]; rfl
      exact ⟨hI.is_server, hI.cfg, hm.server.trans hI.dec_server,
        hm.config.trans hI.dec_config, hm.head_bounds.trans hI.dec_hb,
        hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff, hseg',
        fun _ _ => hb3_t, fun _ _ => by simp,
        fun _ h => (by rw [hsp] at h; cases h), hI.closed_log,
        fun _ hr => (by rw [hbd] at hr; cases hr),
        fun _ hr => (by rw [hbd] at hr; cases hr),
        fun rd' _ hr => by
          rw [hbd] at hr; cases hr
          exact ⟨hsp, hrc, hnum, htc, hcl_sr, hb3_t, hnh', hnst' hsp_none⟩,
        fun _ hr => by rcases hr with hr | hr <;> (rw [hbd] at hr; cases hr),
        hI.errors_final⟩
    rcases hbe with hev | ⟨sp, hev⟩ | hev | ⟨err, hev⟩
    · -- `step.event = none`
      rw [hev] at hdisp
      have hsn : step.stop = none := by
        by_contra hne
        exact absurd hev (hsrv_st hI.dec_server hne)
      dsimp only at hdisp
      ok_simp hdisp
      obtain ⟨b4, hb4, hdisp⟩ := hdisp
      rw [hsn] at hb4; ok_simp hb4; subst hb4
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hdisp
      obtain ⟨-, rfl⟩ := hdisp
      rw [hev] at hmid_inv
      exact ⟨[], by simpa using hmid_inv hsn, [], Pushed.refl _, by simp⟩
    · -- `step.event = some (.Content sp)`
      rw [hev] at hdisp
      dsimp only at hdisp
      ok_simp hdisp
      obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
      have hsn : step.stop = none := hcnt_st sp hev
      unfold rules.Http1.decoded at hdec
      dsimp only at hdec
      rw [hbd] at hdec
      ok_simp hdec
      obtain ⟨s_a, -, s_b, -, b_rd, s_rd, h_rd, hdec⟩ := hdec
      subst hdec
      have hmid_c := (hmid_inv hsn).of_sameCore (s' := { s with read := .Body rd, decoder := d',
                                                                segment := some { held with «at» := i },
                                                                reading := { s.reading with started := b3, again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) },
                                                                carry := some ⟨s_a, s_b⟩ })
        ⟨rfl, rfl, rfl, hbd.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hev] at hmid_c
      obtain ⟨evs, -, hI', es, hp, hno⟩ :=
        server_receive_data_step aR aM cB hH kK cC hmid_c hlive rd rfl b_rd h_rd
      exact ⟨evs, hI', es, hp, fun num hmem => False.elim (hno _ hmem)⟩
    · -- `step.event = some .EndBody`
      rw [hev] at hdisp
      dsimp only at hdisp
      ok_simp hdisp
      obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
      have hne := hend_st hev
      have hb3_f : b3 = false := by
        cases hst : step.stop with
        | none => exact absurd hst hne
        | some _ => rw [hb3_eq, hst]; rfl
      have hag_f : (core.option.Option.is_some (some fictionet_proto_http1.http1.decoder.Event.EndBody) && core.option.Option.is_none step.stop) = false := by
        cases hst : step.stop with
        | none => exact absurd hst hne
        | some _ => simp [core.option.Option.is_none]
      unfold rules.Http1.decoded at hdec
      dsimp only at hdec
      rw [hbd] at hdec
      unfold rules.Http1.receive_end at hdec
      ok_simp hdec
      obtain ⟨s_act, hact, tr, -, hfr⟩ := hdec
      obtain ⟨sc_act, hu_act⟩ := active_core aR aM cB hH kK cC _ s_act hact
      obtain ⟨hI', -, -, es, hp, hno⟩ := server_finish_receive_step aR aM cB hH kK cC
        (sc_act.server.trans hI.is_server) (sc_act.config.trans hI.cfg)
        (by rw [sc_act.decoder]; exact hm.server.trans hI.dec_server)
        (by rw [sc_act.decoder]; exact hm.config.trans hI.dec_config)
        (by rw [sc_act.decoder]; exact hm.head_bounds.trans hI.dec_hb)
        (by rw [sc_act.rules]; exact hI.rules_inv) hI.trace_ok
        (by rw [sc_act.connection, sc_act.exchanges, sc_act.oldest, sc_act.rules]; exact hI.exch)
        (by rw [sc_act.connection, sc_act.handoff]; exact hI.no_handoff)
        (by rw [sc_act.segment]; exact hseg')
        (by rw [sc_act.reading]; exact hb3_f)
        (by rw [sc_act.reading]; exact hag_f)
        (by rw [sc_act.connection]; exact hlive)
        rd (by rw [sc_act.rules]; exact hsp) hrc hnum
        (fun hc => by rw [sc_act.rules]; exact hcl_sr hc)
        (by rw [sc_act.write]; exact hwe)
        (by rw [sc_act.rules]; exact hI.errors_final) tr hfr
      exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)], hI', es, hu_act ▸ hp,
        fun num hmem => False.elim (hno _ hmem)⟩
    · -- `step.event = some (.BrokenBody err)`
      rw [hev] at hdisp
      dsimp only at hdisp
      ok_simp hdisp
      obtain ⟨s_dec, hdec, -, rfl⟩ := hdisp
      have hne := hbrk_st err hev
      have hb3_f : b3 = false := by
        cases hst : step.stop with
        | none => exact absurd hst hne
        | some _ => rw [hb3_eq, hst]; rfl
      have hag_f : (core.option.Option.is_some (some (fictionet_proto_http1.http1.decoder.Event.BrokenBody err)) && core.option.Option.is_none step.stop) = false := by
        cases hst : step.stop with
        | none => exact absurd hst hne
        | some _ => simp [core.option.Option.is_none]
      unfold rules.Http1.decoded at hdec
      dsimp only at hdec
      rw [hbd] at hdec
      unfold rules.Http1.body_failure at hdec
      rw [hI.is_server] at hdec
      simp only [↓reduceIte] at hdec
      ok_simp hdec
      obtain ⟨reason, -, status, hst_eq, hfb⟩ := hdec
      have hst_fin := error_status_not_info reason status hst_eq
      unfold rules.Http1.fail_body at hfb
      simp only [↓reduceIte] at hfb
      ok_simp hfb
      obtain ⟨r, hcf, hfb⟩ := hfb
      have hri' := Http1EngineRules.content_failed_spec ch hI.rules_inv hsp hrc rd.number hnum reason status r hcf
      obtain ⟨hsr', hsp', hrp', hrf', herr'⟩ :=
        rowAt_error_of_content_failed s.rules r rd.number reason status hst_fin hI.rules_inv.start hI.rules_inv.pend hcf hI.errors_final
      obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ (Event.Error rd.number reason) s' hfb
      have hI1 : ServerInv ctx
          { s with server := true, read := .Discard, rules := r, decoder := d',
                   segment := some { held with «at» := i },
                   reading := { s.reading with started := b3, again := (core.option.Option.is_some (some (fictionet_proto_http1.http1.decoder.Event.BrokenBody err)) && core.option.Option.is_none step.stop) } } log :=
        ⟨rfl, hI.cfg, hm.server.trans hI.dec_server, hm.config.trans hI.dec_config,
         hm.head_bounds.trans hI.dec_hb, hri', hI.trace_ok,
         fun hl => by
           have := hI.exch hl
           exact ⟨this.distinct, fun k => by
               unfold Http1EngineRules.offOf; rw [hrf', hrp']; exact this.keys k,
             fun hp0 => by rw [hrf']; exact this.oldest_hit (hrp' ▸ hp0)⟩,
         hI.no_handoff, hseg',
         fun _ h => (by dsimp only at h; rw [hag_f] at h; cases h),
         fun _ h => (by dsimp only at h; rw [hag_f] at h; cases h),
         fun _ h => (by rw [hsp', hsp] at h; cases h),
         hI.closed_log,
         fun _ hr => (by cases hr), fun _ hr => (by cases hr), fun _ _ hr => (by cases hr),
         fun _ _ => hsr', herr'⟩
      refine ⟨[], by simpa using hI1.of_sameCore sc, ?_⟩
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact ⟨[Event.Error rd.number reason], hp, by simp⟩
      · exact ⟨[], hp, by simp⟩

theorem server_end_of_stream_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hag_f : s.reading.again = false)
    (b : Bool)
    (h : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ServerEvent,
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoReqHead e := by
  unfold rules.Http1.end_of_stream at h
  cases hbel : s.below with
  | Open =>
    rw [hbel] at h; ok_simp h; obtain ⟨-, rfl⟩ := h
    exact ⟨[], by simpa using hI, [], Pushed.refl _, by simp⟩
  | Failed =>
    rw [hbel] at h; ok_simp h; obtain ⟨-, rfl⟩ := h
    exact ⟨[], by simpa using hI, [], Pushed.refl _, by simp⟩
  | Ended ending =>
    rw [hbel] at h; dsimp only at h
    split at h
    · ok_simp h; obtain ⟨-, rfl⟩ := h
      exact ⟨[], by simpa using hI, [], Pushed.refl _, by simp⟩
    · ok_simp h
      obtain ⟨s1, hs1, clean, -, h⟩ := h
      -- Analyze `s1` (after optional `Decoder.end` + `decoded`):
      -- Note `s1.reading.started = false`, `s1.reading.again = false`, `s1.server = true`, `s1.connection = s.connection`.
      -- And if `s1.read = .Body rd`, then `s1` only came from `s.read = .Body rd` with `step.event = none`, so
      -- `s1` has all `body_ok` facts EXCEPT `started = false` (which `body_eof` doesn't need!).
      have hs1_inv : ∃ evs1 : List ServerEvent,
          s1.server = true ∧ s1.config = config ∧ s1.decoder.server = true ∧
          s1.decoder.config = config.decoder ∧ s1.decoder.head_bounds = ctx.hb ∧
          Http1EngineRules.RulesInv ch s1.rules (log ++ evs1) ∧
          ServerTraceOk ch true (fun _ => false) (log ++ evs1) ∧
          ExchangesOk s1.exchanges s1.oldest s1.rules ∧
          s1.pending_handoff = none ∧
          (∀ held, s1.segment = some held → olen held.bytes ≤ config.stream_segment.val) ∧
          s1.connection.live = true ∧ s1.reading.started = false ∧ s1.reading.again = false ∧
          (s1.rules.stop_processing = true →
            (s1.write = .Ended ∨ ∃ w, s1.write = .Body w ∧ w.close.closing = true) ∧
            (s1.read = .Discard ∨ s1.read = .Ended)) ∧
          (s1.write = .Ended → ServerEvent.close ∈ log ++ evs1) ∧
          (∀ rd, s1.read = .Body rd →
            s1.rules.stop_processing = false ∧ 0 < Http1EngineRules.recvCount (log ++ evs1) ∧
            rd.number.val = (Http1EngineRules.recvCount (log ++ evs1) - 1) % 2 ^ 64 ∧
            rd.to_close = false) ∧
          ((s1.read = .Discard ∨ s1.read = .Ended) → s1.rules.stop_requests = true) ∧
          (∀ k < s1.rules.pending.val, ∀ info reason st,
            Http1EngineRules.rowAt s1.rules k = some info →
            info.error = some (reason, st) → isInformational st.val = false) ∧
          ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoReqHead e := by
        split at hs1
        · rename_i hst_t
          ok_simp hs1
          obtain ⟨step, d', hend, hs1⟩ := hs1
          obtain ⟨hm, hne_hd, -, hhd_ev⟩ := decoder_end_meta s.decoder hend
          cases hev : step.event with
          | none =>
            rw [hev] at hs1; ok_simp hs1; subst hs1
            refine ⟨[], hI.is_server, hI.cfg, hm.server.trans hI.dec_server,
              hm.config.trans hI.dec_config, hm.head_bounds.trans hI.dec_hb,
              by simpa using hI.rules_inv, by simpa using hI.trace_ok, hI.exch hlive,
              hI.no_handoff hlive, hI.seg_bound, hlive, rfl, hag_f,
              hI.stop_shape hlive, fun hw => by simpa using hI.closed_log (Or.inr hw),
              fun rd hbd => by
                obtain ⟨h1, h2, h3, h4, -⟩ := hI.body_ok rd hlive hbd
                exact ⟨h1, by simpa using h2, by simpa using h3, h4⟩,
              hI.discard_ok hlive,
              hI.errors_final, [], Pushed.refl _, by simp⟩
          | some event =>
            rw [hev] at hs1; dsimp only at hs1
            cases hread : s.read with
            | Head =>
              obtain ⟨hsr0, -, hnd0, hst_hd⟩ := hI.head_ok hlive hread
              obtain ⟨hpend_lt, q, hHat⟩ := hst_hd hst_t
              have hwe : s.write ≠ .Ended := by
                intro hwe
                have hsp0 : s.rules.stop_processing = false := by
                  cases e : s.rules.stop_processing
                  · rfl
                  · rw [hI.rules_inv.procReq e] at hsr0; cases hsr0
                exact (hI.rules_inv.opened hsp0).1 (hI.closed_log (Or.inr hwe))
              rcases hhd_ev hHat.state with h0 | ⟨err, h0⟩
              · rw [hev] at h0; cases h0
              · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
                unfold rules.Http1.decoded at hs1; dsimp only at hs1
                obtain ⟨evs1, -, hI1, hconn1, hrng1, hu1⟩ := server_rejected_step aR aM cB hH kK cC
                  (s := { s with decoder := d', head_at := 0#usize, visible_fields := none,
                                 below := .Ended ending,
                                 reading := { started := false, again := s.reading.again, settled := true } })
                  hI.is_server hI.cfg (hm.server.trans hI.dec_server)
                  (hm.config.trans hI.dec_config) (hm.head_bounds.trans hI.dec_hb)
                  hI.rules_inv hI.trace_ok (hI.exch hlive) (hI.no_handoff hlive)
                  hI.seg_bound (fun h => by rw [hag_f] at h; cases h)
                  (fun h => by rw [hag_f] at h; cases h)
                  hlive hsr0 hpend_lt hnd0 hwe hI.errors_final err hs1
                have hlive1 : s1.connection.live = true := hconn1 ▸ hlive
                exact ⟨evs1, hI1.is_server, hI1.cfg, hI1.dec_server, hI1.dec_config, hI1.dec_hb,
                  hI1.rules_inv, hI1.trace_ok, hI1.exch hlive1, hI1.no_handoff hlive1,
                  hI1.seg_bound, hlive1, by rw [hrng1], by rw [hrng1]; exact hag_f,
                  hI1.stop_shape hlive1, fun hw => hI1.closed_log (Or.inr hw),
                  fun rd hbd => by
                    obtain ⟨h1, h2, h3, h4, -⟩ := hI1.body_ok rd hlive1 hbd
                    exact ⟨h1, h2, h3, h4⟩,
                  hI1.discard_ok hlive1,
                  hI1.errors_final, [], hu1 ▸ Pushed.refl _, by simp⟩
            | Body rd =>
              obtain ⟨hsp, hrc, hnum, htc, hcl_sr, -, hnh, -⟩ := hI.body_ok rd hlive hread
              have hwe : s.write ≠ .Ended := fun hwe => (hI.rules_inv.opened hsp).1 (hI.closed_log (Or.inr hwe))
              rcases hne_hd hnh with h0 | h0
              · rw [hev] at h0; cases h0
              · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
                unfold rules.Http1.decoded at hs1
                dsimp only at hs1
                rw [hread] at hs1
                unfold rules.Http1.receive_end at hs1
                ok_simp hs1
                obtain ⟨s_act, hact, tr, -, hfr⟩ := hs1
                obtain ⟨sc_act, hu_act⟩ := active_core aR aM cB hH kK cC _ s_act hact
                obtain ⟨hI1, hconn1, hrng1, es1, hp1, hno1⟩ := server_finish_receive_step aR aM cB hH kK cC
                  (sc_act.server.trans hI.is_server) (sc_act.config.trans hI.cfg)
                  (by rw [sc_act.decoder]; exact hm.server.trans hI.dec_server)
                  (by rw [sc_act.decoder]; exact hm.config.trans hI.dec_config)
                  (by rw [sc_act.decoder]; exact hm.head_bounds.trans hI.dec_hb)
                  (by rw [sc_act.rules]; exact hI.rules_inv) hI.trace_ok
                  (by rw [sc_act.connection, sc_act.exchanges, sc_act.oldest, sc_act.rules]; exact hI.exch)
                  (by rw [sc_act.connection, sc_act.handoff]; exact hI.no_handoff)
                  (by rw [sc_act.segment]; exact hI.seg_bound)
                  (by rw [sc_act.reading]) (by rw [sc_act.reading]; exact hag_f)
                  (by rw [sc_act.connection]; exact hlive)
                  rd (by rw [sc_act.rules]; exact hsp) hrc hnum
                  (fun hc => by rw [sc_act.rules]; exact hcl_sr hc)
                  (by rw [sc_act.write]; exact hwe)
                  (by rw [sc_act.rules]; exact hI.errors_final) tr hfr
                have hlive1 : s1.connection.live = true := by rw [hconn1, sc_act.connection]; exact hlive
                exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)],
                  hI1.is_server, hI1.cfg, hI1.dec_server, hI1.dec_config, hI1.dec_hb,
                  hI1.rules_inv, hI1.trace_ok, hI1.exch hlive1, hI1.no_handoff hlive1,
                  hI1.seg_bound, hlive1, by rw [hrng1, sc_act.reading],
                  by rw [hrng1, sc_act.reading]; exact hag_f,
                  hI1.stop_shape hlive1, fun hw => hI1.closed_log (Or.inr hw),
                  fun rd' hbd => by
                    obtain ⟨h1, h2, h3, h4, -⟩ := hI1.body_ok rd' hlive1 hbd
                    exact ⟨h1, h2, h3, h4⟩,
                  hI1.discard_ok hlive1,
                  hI1.errors_final, es1, hu_act ▸ hp1, hno1⟩
            | Paused =>
              have := (hI.paused_ok hlive hread).1; rw [this] at hst_t; cases hst_t
            | Discard =>
              have hsr1 := hI.discard_ok hlive (Or.inl hread)
              by_cases hhd_st : s.decoder.state = .Head
              · rcases hhd_ev hhd_st with h0 | ⟨err, h0⟩
                · rw [hev] at h0; cases h0
                · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
                  unfold rules.Http1.decoded at hs1; dsimp only at hs1
                  obtain ⟨sc, hu1⟩ := server_rejected_stopped aR aM cB hH kK cC
                    (s := { s with decoder := d', head_at := 0#usize, visible_fields := none,
                                   below := .Ended ending,
                                   reading := { started := false, again := s.reading.again, settled := true } })
                    hsr1 err hs1
                  exact ⟨[], sc.server.trans hI.is_server, sc.config.trans hI.cfg,
                    by rw [sc.decoder]; exact hm.server.trans hI.dec_server,
                    by rw [sc.decoder]; exact hm.config.trans hI.dec_config,
                    by rw [sc.decoder]; exact hm.head_bounds.trans hI.dec_hb,
                    by rw [sc.rules]; simpa using hI.rules_inv,
                    by simpa using hI.trace_ok,
                    by rw [sc.exchanges, sc.oldest, sc.rules]; exact hI.exch hlive,
                    sc.handoff.trans (hI.no_handoff hlive),
                    by rw [sc.segment]; exact hI.seg_bound,
                    by rw [sc.connection]; exact hlive,
                    by rw [sc.reading], by rw [sc.reading]; exact hag_f,
                    fun hsp => ⟨by rw [sc.write]; exact (hI.stop_shape hlive (sc.rules ▸ hsp)).1, Or.inl sc.read⟩,
                    fun hw => by simpa using hI.closed_log (Or.inr (sc.write ▸ hw)),
                    fun _ hr => (by rw [sc.read] at hr; cases hr),
                    fun _ => by rw [sc.rules]; exact hsr1,
                    by rw [sc.rules]; exact hI.errors_final,
                    [], hu1 ▸ Pushed.refl _, by simp⟩
              · rcases hne_hd hhd_st with h0 | h0
                · rw [hev] at h0; cases h0
                · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
                  unfold rules.Http1.decoded at hs1; dsimp only at hs1; rw [hread] at hs1
                  ok_simp hs1; subst hs1
                  exact ⟨[], hI.is_server, hI.cfg, hm.server.trans hI.dec_server,
                    hm.config.trans hI.dec_config, hm.head_bounds.trans hI.dec_hb,
                    by simpa using hI.rules_inv, by simpa using hI.trace_ok, hI.exch hlive,
                    hI.no_handoff hlive, hI.seg_bound, hlive, rfl, hag_f,
                    fun hsp => ⟨(hI.stop_shape hlive hsp).1, Or.inl rfl⟩,
                    fun hw => by simpa using hI.closed_log (Or.inr hw),
                    fun _ hr => (by cases hr),
                    fun _ => hsr1,
                    hI.errors_final, [], Pushed.refl _, by simp⟩
            | Ended =>
              have hsr1 := hI.discard_ok hlive (Or.inr hread)
              by_cases hhd_st : s.decoder.state = .Head
              · rcases hhd_ev hhd_st with h0 | ⟨err, h0⟩
                · rw [hev] at h0; cases h0
                · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
                  unfold rules.Http1.decoded at hs1; dsimp only at hs1
                  obtain ⟨sc, hu1⟩ := server_rejected_stopped aR aM cB hH kK cC
                    (s := { s with decoder := d', head_at := 0#usize, visible_fields := none,
                                   below := .Ended ending,
                                   reading := { started := false, again := s.reading.again, settled := true } })
                    hsr1 err hs1
                  exact ⟨[], sc.server.trans hI.is_server, sc.config.trans hI.cfg,
                    by rw [sc.decoder]; exact hm.server.trans hI.dec_server,
                    by rw [sc.decoder]; exact hm.config.trans hI.dec_config,
                    by rw [sc.decoder]; exact hm.head_bounds.trans hI.dec_hb,
                    by rw [sc.rules]; simpa using hI.rules_inv,
                    by simpa using hI.trace_ok,
                    by rw [sc.exchanges, sc.oldest, sc.rules]; exact hI.exch hlive,
                    sc.handoff.trans (hI.no_handoff hlive),
                    by rw [sc.segment]; exact hI.seg_bound,
                    by rw [sc.connection]; exact hlive,
                    by rw [sc.reading], by rw [sc.reading]; exact hag_f,
                    fun hsp => ⟨by rw [sc.write]; exact (hI.stop_shape hlive (sc.rules ▸ hsp)).1, Or.inl sc.read⟩,
                    fun hw => by simpa using hI.closed_log (Or.inr (sc.write ▸ hw)),
                    fun _ hr => (by rw [sc.read] at hr; cases hr),
                    fun _ => by rw [sc.rules]; exact hsr1,
                    by rw [sc.rules]; exact hI.errors_final,
                    [], hu1 ▸ Pushed.refl _, by simp⟩
              · rcases hne_hd hhd_st with h0 | h0
                · rw [hev] at h0; cases h0
                · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
                  unfold rules.Http1.decoded at hs1; dsimp only at hs1; rw [hread] at hs1
                  ok_simp hs1; subst hs1
                  exact ⟨[], hI.is_server, hI.cfg, hm.server.trans hI.dec_server,
                    hm.config.trans hI.dec_config, hm.head_bounds.trans hI.dec_hb,
                    by simpa using hI.rules_inv, by simpa using hI.trace_ok, hI.exch hlive,
                    hI.no_handoff hlive, hI.seg_bound, hlive, rfl, hag_f,
                    fun hsp => ⟨(hI.stop_shape hlive hsp).1, Or.inr rfl⟩,
                    fun hw => by simpa using hI.closed_log (Or.inr hw),
                    fun _ hr => (by cases hr),
                    fun _ => hsr1,
                    hI.errors_final, [], Pushed.refl _, by simp⟩
        · ok_simp hs1; subst hs1
          refine ⟨[], hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
            by simpa using hI.rules_inv, by simpa using hI.trace_ok, hI.exch hlive,
            hI.no_handoff hlive, hI.seg_bound, hlive, ?_, hag_f,
            hI.stop_shape hlive, fun hw => by simpa using hI.closed_log (Or.inr hw),
            fun rd hbd => by
              obtain ⟨h1, h2, h3, h4, -⟩ := hI.body_ok rd hlive hbd
              exact ⟨h1, by simpa using h2, by simpa using h3, h4⟩,
            hI.discard_ok hlive,
            hI.errors_final, [], Pushed.refl _, by simp⟩
          rename_i hnst; simpa using hnst
      obtain ⟨evs1, hs1_srv, hs1_cfg, hs1_ds, hs1_dc, hs1_dhb, hs1_ri, hs1_tr, hs1_ex,
        hs1_ph, hs1_seg, hs1_live, hs1_st, hs1_ag, hs1_sp, hs1_cl, hs1_bd, hs1_di, hs1_err,
        es1, hp1, hno1⟩ := hs1_inv
      cases hread1 : s1.read with
      | Head =>
        rw [hread1] at h; dsimp only at h
        rw [hs1_srv] at h; simp only [↓reduceIte] at h
        ok_simp h
        obtain ⟨s2, hseof, -, rfl⟩ := h
        unfold rules.Http1.server_eof at hseof
        ok_simp hseof
        obtain ⟨r2, her, hseof⟩ := hseof
        subst hseof
        have hri2 := Http1EngineRules.end_requests_spec ch hs1_ri r2 her
        have hr2 : r2.rows = s1.rules.rows ∧ r2.start = s1.rules.start ∧ r2.pending = s1.rules.pending ∧
            r2.first = s1.rules.first ∧ r2.stop_processing = s1.rules.stop_processing ∧ r2.stop_requests = true := by
          unfold connection.Rules.end_requests at her; ok_simp her; rw [← her]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨evs1, ⟨hs1_srv, hs1_cfg, hs1_ds, hs1_dc, hs1_dhb, hri2, hs1_tr,
          fun _ => ⟨hs1_ex.distinct, fun k => by unfold Http1EngineRules.offOf; rw [hr2.2.2.2.1, hr2.2.2.1]; exact hs1_ex.keys k,
            fun hp => by rw [hr2.2.2.2.1]; exact hs1_ex.oldest_hit (hr2.2.2.1 ▸ hp)⟩,
          fun _ => hs1_ph, hs1_seg,
          fun _ h => (by rw [hs1_ag] at h; cases h),
          fun _ h => (by rw [hs1_ag] at h; cases h),
          fun _ h => ⟨(hs1_sp (hr2.2.2.2.2.1 ▸ h)).1, Or.inr rfl⟩,
          fun hor => by rcases hor with hl | hw; rw [hs1_live] at hl; cases hl; exact hs1_cl hw,
          fun _ hr => (by cases hr), fun _ hr => (by cases hr), fun _ _ hr => (by cases hr),
          fun _ _ => hr2.2.2.2.2.2,
          fun k hk info reason st hrow he => by
            unfold Http1EngineRules.rowAt at hrow; rw [hr2.1, hr2.2.1] at hrow
            exact hs1_err k (hr2.2.2.1 ▸ hk) info reason st hrow he⟩,
          es1, hp1, hno1⟩
      | Body rd =>
        rw [hread1] at h; dsimp only at h
        obtain ⟨hsp1, hrc1, hnum1, htc1⟩ := hs1_bd rd hread1
        rw [htc1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        ok_simp h
        obtain ⟨s2, hbeof, -, rfl⟩ := h
        unfold rules.Http1.body_eof at hbeof
        ok_simp hbeof
        obtain ⟨s_fb, hfb, hbeof⟩ := hbeof
        subst hbeof
        unfold rules.Http1.fail_body at hfb
        rw [hs1_srv] at hfb; simp only [↓reduceIte] at hfb
        ok_simp hfb
        obtain ⟨r2, hcf, hem⟩ := hfb
        have hri2 := Http1EngineRules.content_failed_spec ch hs1_ri hsp1 hrc1 rd.number hnum1
          Error.Incomplete 400#u16 r2 hcf
        obtain ⟨hsr2, hsp2, hrp2, hrf2, herr2⟩ :=
          rowAt_error_of_content_failed s1.rules r2 rd.number Error.Incomplete 400#u16 (by decide) hs1_ri.start hs1_ri.pend hcf hs1_err
        obtain ⟨sc, hp2⟩ := emit_core aR aM cB hH kK cC { s1 with server := true, read := .Discard, rules := r2 }
          (Event.Error rd.number Error.Incomplete) s_fb hem
        refine ⟨evs1, ⟨sc.server, sc.config.trans hs1_cfg,
          by rw [sc.decoder]; exact hs1_ds, by rw [sc.decoder]; exact hs1_dc,
          by rw [sc.decoder]; exact hs1_dhb,
          by rw [sc.rules]; exact hri2, hs1_tr,
          fun _ => by
            rw [sc.exchanges, sc.oldest, sc.rules]
            exact ⟨hs1_ex.distinct, fun k => by unfold Http1EngineRules.offOf; rw [hrf2, hrp2]; exact hs1_ex.keys k,
              fun hp => by rw [hrf2]; exact hs1_ex.oldest_hit (hrp2 ▸ hp)⟩,
          fun _ => sc.handoff.trans hs1_ph,
          by rw [sc.segment]; exact hs1_seg,
          fun _ h => (by rw [sc.reading, hs1_ag] at h; cases h),
          fun _ h => (by rw [sc.reading, hs1_ag] at h; cases h),
          fun _ h => (by rw [sc.rules, hsp2, hsp1] at h; cases h),
          (fun hor => by
            rcases hor with hl | hw
            · rw [sc.connection, hs1_live] at hl; cases hl
            · rw [sc.write] at hw; exact hs1_cl hw),
          fun _ hr => (by cases hr), fun _ hr => (by cases hr), fun _ _ hr => (by cases hr),
          fun _ _ => by rw [sc.rules]; exact hsr2,
          by rw [sc.rules]; exact herr2⟩, ?_⟩
        rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
        · refine ⟨es1 ++ [Event.Error rd.number Error.Incomplete], hp1.trans hp2, fun e he => ?_⟩
          rcases List.mem_append.mp he with h1 | h2
          · exact hno1 e h1
          · simp at h2; subst h2; trivial
        · exact ⟨es1, by simpa using hp1.trans hp2, hno1⟩
      | Paused =>
        rw [hread1] at h; dsimp only at h
        ok_simp h
        obtain ⟨s2, hpeof, -, rfl⟩ := h
        unfold rules.Http1.paused_eof at hpeof
        ok_simp hpeof
        obtain ⟨r2, her, hpeof⟩ := hpeof
        subst hpeof
        have hri2 := Http1EngineRules.end_requests_spec ch hs1_ri r2 her
        have hr2 : r2.rows = s1.rules.rows ∧ r2.start = s1.rules.start ∧ r2.pending = s1.rules.pending ∧
            r2.first = s1.rules.first ∧ r2.stop_processing = s1.rules.stop_processing ∧ r2.stop_requests = true := by
          unfold connection.Rules.end_requests at her; ok_simp her; rw [← her]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨evs1, ⟨hs1_srv, hs1_cfg, hs1_ds, hs1_dc, hs1_dhb, hri2, hs1_tr,
          fun _ => ⟨hs1_ex.distinct, fun k => by unfold Http1EngineRules.offOf; rw [hr2.2.2.2.1, hr2.2.2.1]; exact hs1_ex.keys k,
            fun hp => by rw [hr2.2.2.2.1]; exact hs1_ex.oldest_hit (hr2.2.2.1 ▸ hp)⟩,
          fun _ => hs1_ph, hs1_seg,
          fun _ h => (by rw [hs1_ag] at h; cases h),
          fun _ h => (by rw [hs1_ag] at h; cases h),
          fun _ h => ⟨(hs1_sp (hr2.2.2.2.2.1 ▸ h)).1, Or.inr rfl⟩,
          fun hor => by rcases hor with hl | hw; rw [hs1_live] at hl; cases hl; exact hs1_cl hw,
          fun _ hr => (by cases hr), fun _ hr => (by cases hr), fun _ _ hr => (by cases hr),
          fun _ _ => hr2.2.2.2.2.2,
          fun k hk info reason st hrow he => by
            unfold Http1EngineRules.rowAt at hrow; rw [hr2.1, hr2.2.1] at hrow
            exact hs1_err k (hr2.2.2.1 ▸ hk) info reason st hrow he⟩,
          es1, hp1, hno1⟩
      | Discard =>
        rw [hread1] at h; dsimp only at h
        ok_simp h
        obtain ⟨s2, hdeof, -, rfl⟩ := h
        unfold rules.Http1.discard_eof at hdeof
        rcases finish_closure_core aR aM cB hH kK cC _ s' hdeof with rfl | hfc
        · refine ⟨evs1, ⟨hs1_srv, hs1_cfg, hs1_ds, hs1_dc, hs1_dhb, hs1_ri, hs1_tr,
            fun _ => hs1_ex, fun _ => hs1_ph, hs1_seg,
            fun _ h => (by rw [hs1_ag] at h; cases h),
            fun _ h => (by rw [hs1_ag] at h; cases h),
            fun _ h => ⟨(hs1_sp h).1, Or.inr rfl⟩,
            fun hor => by rcases hor with hl | hw; dsimp only at hl; rw [hs1_live] at hl; cases hl; exact hs1_cl hw,
            fun _ hr => (by cases hr), fun _ hr => (by cases hr), fun _ _ hr => (by cases hr),
            fun _ _ => hs1_di (Or.inl hread1), hs1_err⟩,
            es1, hp1, hno1⟩
        · obtain ⟨f1, f2, hcl, fre, fwe, flive, fdec, frng, fseg, es2, hp2, hb2⟩ := hfc
          have hri2 := Http1EngineRules.close_spec ch hs1_ri s'.rules hcl
          have hsp2 : s'.rules.stop_processing = true := by
            unfold connection.Rules.close at hcl; ok_simp hcl; rw [← hcl]
          have hrows2 : s'.rules.rows = s1.rules.rows ∧ s'.rules.start = s1.rules.start ∧
              s'.rules.pending = s1.rules.pending := by
            unfold connection.Rules.close at hcl; ok_simp hcl; rw [← hcl]; exact ⟨rfl, rfl, rfl⟩
          have hcl_ev : ∃ evs2 : List ServerEvent, (evs2 = [] ∨ evs2 = [.close]) ∧
              ServerEvent.close ∈ (log ++ evs1) ++ evs2 ∧
              ServerTraceOk ch true (fun _ => false) ((log ++ evs1) ++ evs2) ∧
              Http1EngineRules.RulesInv ch s'.rules ((log ++ evs1) ++ evs2) := by
            by_cases hc : ServerEvent.close ∈ log ++ evs1
            · exact ⟨[], Or.inl rfl, by simpa using hc, by simpa using hs1_tr, by simpa using hri2⟩
            · obtain ⟨hst, hri'⟩ := Http1EngineRules.close_event ch hri2 hsp2 hc
              exact ⟨[.close], Or.inr rfl, by simp, serverTraceOk_snoc_of hs1_tr hst, hri'⟩
          obtain ⟨evs2, -, hcin, htr', hri'⟩ := hcl_ev
          refine ⟨evs1 ++ evs2, ?_, es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩
          · rw [← List.append_assoc]
            exact ⟨f1.trans hs1_srv, f2.trans hs1_cfg,
              by rw [fdec]; exact hs1_ds, by rw [fdec]; exact hs1_dc, by rw [fdec]; exact hs1_dhb,
              hri', htr', fun hl => (by rw [flive] at hl; cases hl),
              fun hl => (by rw [flive] at hl; cases hl),
              by rw [fseg]; exact hs1_seg,
              fun hl => (by rw [flive] at hl; cases hl),
              fun hl => (by rw [flive] at hl; cases hl),
              fun hl _ => (by rw [flive] at hl; cases hl), fun _ => hcin,
              fun hl _ => (by rw [flive] at hl; cases hl),
              fun hl _ => (by rw [flive] at hl; cases hl),
              fun _ hl _ => (by rw [flive] at hl; cases hl),
              fun hl _ => (by rw [flive] at hl; cases hl),
              fun k hk info reason st hrow he => by
                unfold Http1EngineRules.rowAt at hrow; rw [hrows2.1, hrows2.2.1] at hrow
                exact hs1_err k (hrows2.2.2 ▸ hk) info reason st hrow he⟩
          · rcases List.mem_append.mp he with h1 | h2
            · exact hno1 e h1
            · exact noReqHead_of_benign (hb2 e h2).1
      | Ended =>
        rw [hread1] at h; ok_simp h; obtain ⟨-, rfl⟩ := h
        refine ⟨evs1, ⟨hs1_srv, hs1_cfg, hs1_ds, hs1_dc, hs1_dhb, hs1_ri, hs1_tr,
          fun _ => hs1_ex, fun _ => hs1_ph, hs1_seg,
          fun _ h => (by rw [hs1_ag] at h; cases h),
          fun _ h => (by rw [hs1_ag] at h; cases h),
          fun _ h => hs1_sp h,
          fun hor => by rcases hor with hl | hw; rw [hs1_live] at hl; cases hl; exact hs1_cl hw,
          fun _ hr => (by rw [hread1] at hr; cases hr),
          fun _ hr => (by rw [hread1] at hr; cases hr),
          fun _ _ hr => (by rw [hread1] at hr; cases hr),
          fun _ _ => hs1_di (Or.inr hread1), hs1_err⟩,
          es1, hp1, hno1⟩

theorem server_read_message_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hrb : s.read = .Head ∨ ∃ rd, s.read = .Body rd)
    (hfull : ∀ held len, s.segment = some held →
      fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len →
      ¬ (held.at ≥ len) → s.reading.started = false → s.rules.pending.val < PENDING.val)
    (b : Bool)
    (h : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ServerEvent,
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        ∀ num, Event.RequestHead num ∈ es →
          ∃ k m v fs', ServerEvent.recvRequest k m v fs' ∈ evs ∧ k % 2 ^ 64 = num.val := by
  have hrel : ∀ (whole : Bool) (b0 : Bool) (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE),
      rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (b0, s0) →
      ServerInv ctx s0 log ∧ s0.user = s.user := by
    intro whole b0 s0 hr
    unfold rules.Http1.release_segment at hr
    ok_simp hr
    obtain ⟨b1, -, hr⟩ := hr
    split at hr
    · ok_simp hr; obtain ⟨-, rfl⟩ := hr
      refine ⟨⟨hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
        hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff,
        fun _ hc => (by cases hc),
        fun _ h => (by cases h), fun _ h => (by cases h),
        hI.stop_shape, hI.closed_log,
        fun hl hhd => by
          obtain ⟨h1, -, h3, h4⟩ := hI.head_ok hl hhd
          exact ⟨h1, rfl, h3, h4⟩,
        fun hl hpa => by
          obtain ⟨h1, -, h3⟩ := hI.paused_ok hl hpa
          exact ⟨h1, rfl, h3⟩,
        hI.body_ok, hI.discard_ok, hI.errors_final⟩, rfl⟩
    · ok_simp hr; obtain ⟨-, rfl⟩ := hr; exact ⟨hI, rfl⟩
  have hstart_req : ∀ (hsf : s.reading.started = false)
      (hplt : s.rules.pending.val < PENDING.val)
      (d0 : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES),
      fictionet_proto_http1.http1.decoder.Decoder.impl.request s.decoder = ok d0 →
      ServerInv ctx { s with decoder := d0, reading := { s.reading with started := true } } log := by
    intro hsf hplt d0 hd0
    have hhd : s.read = .Head := by
      rcases hrb with h1 | ⟨rd, h1⟩
      · exact h1
      · have := (hI.body_ok rd hlive h1).2.2.2.2.2.1; rw [hsf] at this; cases this
    have hm := decoder_request_meta s.decoder d0 hd0
    have hHat := (Http1Rfc.request_headAt ctx.scan s.decoder d0 hI.dec_hb hd0).1
    obtain ⟨hsr0, hag0, hnd0, -⟩ := hI.head_ok hlive hhd
    exact ⟨hI.is_server, hI.cfg, hm.1.server.trans hI.dec_server, hm.1.config.trans hI.dec_config,
      hm.1.head_bounds.trans hI.dec_hb, hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff,
      hI.seg_bound, fun _ _ => rfl, hI.again_seg, hI.stop_shape, hI.closed_log,
      fun _ _ => ⟨hsr0, hag0, hnd0, fun _ => ⟨hplt, [], hHat⟩⟩,
      fun _ hr => (by rw [hhd] at hr; cases hr),
      fun _ _ hr => (by rw [hhd] at hr; cases hr),
      fun _ hr => by rcases hr with hr | hr <;> (rw [hhd] at hr; cases hr),
      hI.errors_final⟩
  unfold rules.Http1.read_message at h
  cases hseg : s.segment with
  | none =>
    rw [hseg] at h; dsimp only at h
    have hag_f : s.reading.again = false := by
      cases e : s.reading.again
      · rfl
      · exact absurd hseg (hI.again_seg hlive e)
    obtain ⟨evs, hI', es, hp, hno⟩ := server_end_of_stream_step aR aM cB hH kK cC hI hlive hag_f b h
    exact ⟨evs, hI', es, hp, fun num hmem => False.elim (hno _ hmem)⟩
  | some held =>
    rw [hseg] at h; dsimp only at h
    ok_simp h
    obtain ⟨len, hlen, h⟩ := h
    -- Both `held.at >= len` (with `again = true`) and `¬ (held.at >= len)` run the exact same decoder step!
    split at h
    · split at h
      · split at h
        · rename_i hst_t
          ok_simp h
          obtain ⟨s0, hb0, s1, htl, step, d', hstep, i, hi, b3, hb3, hdisp⟩ := h
          have hb3' : (if core.option.Option.is_some step.stop = true then ok false else ok true) = ok b3 := by
            rw [hst_t] at hb3; exact hb3
          exact server_step_dispatch aR aM cB hH kK cC hI hlive hrb hst_t hseg hb0 htl hstep hi hb3' hdisp
        · rename_i hag_t hst_f
          exact absurd (hI.again_started hlive hag_t) hst_f
      · obtain ⟨hI', hu'⟩ := hrel false b s' h
        exact ⟨[], by simpa using hI', [], hu' ▸ Pushed.refl _, by simp⟩
    · rename_i hlt_len
      split at h
      · rename_i hst_t
        ok_simp h
        obtain ⟨s0, hb0, s1, htl, step, d', hstep, i, hi, b3, hb3, hdisp⟩ := h
        have hb3' : (if core.option.Option.is_some step.stop = true then ok false else ok true) = ok b3 := by
          rw [hst_t] at hb3; exact hb3
        exact server_step_dispatch aR aM cB hH kK cC hI hlive hrb hst_t hseg hb0 htl hstep hi hb3' hdisp
      · rename_i hst_f
        have hsf : s.reading.started = false := by simpa using hst_f
        rw [hI.is_server] at h; simp only [↓reduceIte] at h
        ok_simp h
        obtain ⟨d0, hd0, s0, hb0, s1, htl, step, d', hstep, i, hi, b3, hb3, hdisp⟩ := h
        have hI0 := (hstart_req hsf (hfull held len hseg hlen hlt_len hsf) d0 hd0).of_sameCore
          (s' := { s with server := true, decoder := d0, reading := { s.reading with started := true } })
          ⟨hI.is_server.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact server_step_dispatch aR aM cB hH kK cC hI0 hlive hrb rfl hseg hb0 htl hstep hi hb3 hdisp

theorem server_receive_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (b : Bool)
    (h : rules.Http1.receive aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ServerEvent,
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        ∀ num, Event.RequestHead num ∈ es →
          ∃ k m v fs', ServerEvent.recvRequest k m v fs' ∈ evs ∧ k % 2 ^ 64 = num.val := by
  have hrel : ∀ (whole : Bool) (b0 : Bool) (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE),
      rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (b0, s0) →
      ServerInv ctx s0 log ∧ s0.user = s.user := by
    intro whole b0 s0 hr
    unfold rules.Http1.release_segment at hr
    ok_simp hr
    obtain ⟨b1, -, hr⟩ := hr
    split at hr
    · ok_simp hr; obtain ⟨-, rfl⟩ := hr
      refine ⟨⟨hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
        hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff,
        fun _ hc => (by cases hc),
        fun _ h => (by cases h), fun _ h => (by cases h),
        hI.stop_shape, hI.closed_log,
        fun hl hhd => by
          obtain ⟨h1, -, h3, h4⟩ := hI.head_ok hl hhd
          exact ⟨h1, rfl, h3, h4⟩,
        fun hl hpa => by
          obtain ⟨h1, -, h3⟩ := hI.paused_ok hl hpa
          exact ⟨h1, rfl, h3⟩,
        hI.body_ok, hI.discard_ok, hI.errors_final⟩, rfl⟩
    · ok_simp hr; obtain ⟨-, rfl⟩ := hr; exact ⟨hI, rfl⟩
  unfold rules.Http1.receive at h
  ok_simp h
  obtain ⟨br, hbr, h⟩ := h
  split at h
  · rename_i hbr_t
    subst hbr_t
    have hmsg_full : ∀ (hmr : rules.Http1.message_ready aR aM cB hH kK cC s = ok true)
        (held : Held B) (len : Usize), s.segment = some held →
        fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len →
        ¬ (held.at ≥ len) → s.reading.started = false → s.rules.pending.val < PENDING.val := by
      intro hmr held len hsg hlen hlt hsf
      unfold rules.Http1.message_ready at hmr
      rw [hsg] at hmr; dsimp only at hmr
      rw [hlen, bind_ok] at hmr
      have hlt_b : decide (held.at < len) = true := by
        simp [UScalar.lt_equiv, ge_iff_le, UScalar.le_equiv] at hlt ⊢; omega
      simp only [hlt_b, Bool.true_or, ↓reduceIte, hsf, Bool.false_eq_true, hI.is_server] at hmr
      ok_simp hmr
      obtain ⟨bf, hbf, hmr⟩ := hmr
      have hbf_f : bf = false := by
        cases e : bf
        · rfl
        · rw [e] at hmr; simp at hmr
      unfold connection.Rules.full at hbf
      rw [hbf_f] at hbf; ok_simp hbf
      have hpP := hI.rules_inv.pend
      simp [ge_iff_le, UScalar.le_equiv] at hbf; omega
    cases hread : s.read with
    | Head =>
      rw [hread] at h; dsimp only at h
      have hmr : rules.Http1.message_ready aR aM cB hH kK cC s = ok true := by
        unfold rules.Http1.readable at hbr
        ok_simp hbr; obtain ⟨rr, -, hbr⟩ := hbr
        split at hbr
        · rw [hread] at hbr; exact hbr
        · simp at hbr
      exact server_read_message_step aR aM cB hH kK cC hI hlive (Or.inl hread)
        (hmsg_full hmr) b h
    | Body rd =>
      rw [hread] at h; dsimp only at h
      cases hca : s.carry with
      | none =>
        rw [hca] at h; dsimp only at h
        exact server_read_message_step aR aM cB hH kK cC hI hlive (Or.inr ⟨rd, hread⟩)
          (fun _ _ _ _ _ hsf => by have := (hI.body_ok rd hlive hread).2.2.2.2.2.1; rw [hsf] at this; cases this) b h
      | some _ =>
        rw [hca] at h; dsimp only at h
        obtain ⟨evs, -, hI', es, hp, hno⟩ := server_receive_data_step aR aM cB hH kK cC hI hlive rd hread b h
        exact ⟨evs, hI', es, hp, fun num hmem => False.elim (hno _ hmem)⟩
    | Paused =>
      rw [hread] at h; dsimp only at h
      have hag_f := (hI.paused_ok hlive hread).2.1
      obtain ⟨evs, hI', es, hp, hno⟩ := server_end_of_stream_step aR aM cB hH kK cC hI hlive hag_f b h
      exact ⟨evs, hI', es, hp, fun num hmem => False.elim (hno _ hmem)⟩
    | Discard =>
      rw [hread] at h; dsimp only at h
      split at h
      · rename_i hnone
        have hsn : s.segment = none := by cases hsg : s.segment <;> simp [hsg, core.option.Option.is_none] at hnone ⊢
        have hag_f : s.reading.again = false := by
          cases e : s.reading.again
          · rfl
          · exact absurd hsn (hI.again_seg hlive e)
        obtain ⟨evs, hI', es, hp, hno⟩ := server_end_of_stream_step aR aM cB hH kK cC hI hlive hag_f b h
        exact ⟨evs, hI', es, hp, fun num hmem => False.elim (hno _ hmem)⟩
      · ok_simp h
        obtain ⟨bu, -, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨s1, hdisc, -, rfl⟩ := h
          unfold rules.Http1.discard at hdisc
          ok_simp hdisc
          obtain ⟨seg', hseg', hact⟩ := hdisc
          obtain ⟨sc, hu⟩ := active_core aR aM cB hH kK cC _ s' hact
          have hseg_b : ∀ held, seg' = some held → olen held.bytes ≤ config.stream_segment.val := by
            cases hsg : s.segment with
            | none => rw [hsg] at hseg'; ok_simp hseg'; subst hseg'; intro _ hc; cases hc
            | some held =>
              rw [hsg] at hseg'; ok_simp hseg'; obtain ⟨_, -, hseg'⟩ := hseg'; subst hseg'
              intro held' h'; cases h'; exact hI.seg_bound held hsg
          have hI1 : ServerInv ctx { s with segment := seg', carry := none, reading := { s.reading with again := false } } log :=
            ⟨hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
             hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff, hseg_b,
             fun _ h => (by cases h), fun _ h => (by cases h),
             hI.stop_shape, hI.closed_log,
             fun _ hr => (by rw [hread] at hr; cases hr),
             fun _ hr => (by rw [hread] at hr; cases hr),
             fun _ _ hr => (by rw [hread] at hr; cases hr),
             hI.discard_ok, hI.errors_final⟩
          exact ⟨[], by simpa using hI1.of_sameCore sc, [], hu ▸ Pushed.refl _, by simp⟩
        · obtain ⟨hI', hu'⟩ := hrel true b s' h
          exact ⟨[], by simpa using hI', [], hu' ▸ Pushed.refl _, by simp⟩
    | Ended =>
      rw [hread] at h; dsimp only at h
      obtain ⟨hI', hu'⟩ := hrel true b s' h
      exact ⟨[], by simpa using hI', [], hu' ▸ Pushed.refl _, by simp⟩
  · ok_simp h; obtain ⟨-, rfl⟩ := h
    exact ⟨[], by simpa using hI, [], Pushed.refl _, by simp⟩

theorem server_drive_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (b : Bool)
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ServerEvent,
      (∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoReqHead e := by
  unfold rules.Http1.drive at h
  ok_simp h
  obtain ⟨ow, how, h⟩ := h
  cases ow with
  | none =>
    ok_simp h; obtain ⟨-, rfl⟩ := h
    exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp⟩
  | some work =>
    cases work with
    | Tick =>
      ok_simp h
      obtain ⟨s1, htick, -, rfl⟩ := h
      unfold rules.Http1.tick at htick
      cases hw : s.write with
      | Body w =>
        rw [hw] at htick; dsimp only at htick
        obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ s' htick
        have hI0 : ServerInv ctx { s with write := .Body { w with waiting := none } } log :=
          ⟨hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
           hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff, hI.seg_bound,
           hI.again_started, hI.again_seg,
           (fun hl hsp => by
             obtain ⟨hw0, hr0⟩ := hI.stop_shape hl hsp
             refine ⟨?_, hr0⟩
             rcases hw0 with h0 | ⟨w', h0, hcl⟩
             · rw [hw] at h0; cases h0
             · rw [hw] at h0; cases h0; exact Or.inr ⟨_, rfl, hcl⟩),
           fun hor => (by rcases hor with hl | hw'; exact hI.closed_log (Or.inl hl); cases hw'),
           hI.head_ok, hI.paused_ok, hI.body_ok, hI.discard_ok, hI.errors_final⟩
        refine ⟨[], by simp, by simpa using hI0.of_sameCore sc, ?_⟩
        rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
        · exact ⟨[Event.BodyMayProceed w.number], hp, by simp [NoReqHead]⟩
        · exact ⟨[], hp, by simp⟩
      | _ =>
        rw [hw] at htick; ok_simp htick; subst htick
        exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp⟩
    | SendError =>
      have hown : s.write = .Ready ∧ connection.Rules.owed s.rules = ok connection.Owed.Error := by
        unfold rules.Http1.own_work at how
        ok_simp how
        obtain ⟨b0, -, how⟩ := how
        split at how
        · cases hw : s.write with
          | Ready =>
            rw [hw] at how; dsimp only at how
            simp only [hI.is_server, Bool.and_self, ↓reduceIte] at how
            ok_simp how
            obtain ⟨ow0, how0, how⟩ := how
            cases ow0 with
            | Error => exact ⟨rfl, how0⟩
            | Continue => simp at how
            | Nothing =>
              ok_simp how; obtain ⟨b3, -, how⟩ := how; split at how <;> simp at how
            | Idle =>
              ok_simp how; obtain ⟨r0, b3, -, how⟩ := how
              split at how
              · simp at how
              · ok_simp how; obtain ⟨b4, -, how⟩ := how; split at how <;> simp at how
          | Body w =>
            rw [hw] at how; dsimp only at how
            cases hwt : w.waiting with
            | none =>
              rw [hwt] at how; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at how
              ok_simp how; obtain ⟨b1, -, how⟩ := how; split at how <;> simp at how
            | some _ =>
              rw [hwt] at how; dsimp only at how
              split at how
              · simp at how
              · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at how
                ok_simp how; obtain ⟨b1, -, how⟩ := how; split at how <;> simp at how
          | Ended =>
            rw [hw] at how; dsimp only at how
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at how
            ok_simp how; obtain ⟨b1, -, how⟩ := how; split at how <;> simp at how
        · simp at how
      ok_simp h
      obtain ⟨o1, ho1, h⟩ := h
      cases o1 with
      | none =>
        ok_simp h; obtain ⟨-, rfl⟩ := h
        exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp⟩
      | some exchange =>
        ok_simp h
        obtain ⟨s1, hse, -, rfl⟩ := h
        have hrow_pn : 0 < s.rules.pending.val ∧ Http1EngineRules.rowAt s.rules 0 = some exchange := by
          rcases Http1EngineRules.oldest_ok s.rules (some exchange) ho1 with ⟨hc, -⟩ | ⟨info, heq, hne, -, hrow⟩
          · cases hc
          · simp only [Option.some.injEq] at heq; subst heq; exact ⟨by omega, hrow⟩
        obtain ⟨evs, hnr, hI', es, hp, hb⟩ :=
          server_send_error_step aR aM cB hH kK cC hI hlive hown.1 exchange hrow_pn.2 hrow_pn.1 hse
        exact ⟨evs, hnr, hI', es, hp, fun e he => noReqHead_of_benign (hb e he)⟩
    | ContinueNow =>
      have hown : s.write = .Ready ∧ connection.Rules.owed s.rules = ok connection.Owed.Continue := by
        unfold rules.Http1.own_work at how
        ok_simp how
        obtain ⟨b0, -, how⟩ := how
        split at how
        · cases hw : s.write with
          | Ready =>
            rw [hw] at how; dsimp only at how
            simp only [hI.is_server, Bool.and_self, ↓reduceIte] at how
            ok_simp how
            obtain ⟨ow0, how0, how⟩ := how
            cases ow0 with
            | Continue => exact ⟨rfl, how0⟩
            | Error => simp at how
            | Nothing =>
              ok_simp how; obtain ⟨b3, -, how⟩ := how; split at how <;> simp at how
            | Idle =>
              ok_simp how; obtain ⟨r0, b3, -, how⟩ := how
              split at how
              · simp at how
              · ok_simp how; obtain ⟨b4, -, how⟩ := how; split at how <;> simp at how
          | Body w =>
            rw [hw] at how; dsimp only at how
            cases hwt : w.waiting with
            | none =>
              rw [hwt] at how; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at how
              ok_simp how; obtain ⟨b1, -, how⟩ := how; split at how <;> simp at how
            | some _ =>
              rw [hwt] at how; dsimp only at how
              split at how
              · simp at how
              · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at how
                ok_simp how; obtain ⟨b1, -, how⟩ := how; split at how <;> simp at how
          | Ended =>
            rw [hw] at how; dsimp only at how
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at how
            ok_simp how; obtain ⟨b1, -, how⟩ := how; split at how <;> simp at how
        · simp at how
      ok_simp h
      obtain ⟨o1, ho1, h⟩ := h
      cases o1 with
      | none =>
        ok_simp h; obtain ⟨-, rfl⟩ := h
        exact ⟨[], by simp, by simpa using hI, [], Pushed.refl _, by simp⟩
      | some exchange =>
        ok_simp h
        obtain ⟨s1, hcn, -, rfl⟩ := h
        have hsp0 : s.rules.stop_processing = false := by
          cases e : s.rules.stop_processing
          · rfl
          · rcases (hI.stop_shape hlive e).1 with h0 | ⟨_, h0, -⟩ <;> (rw [hown.1] at h0; cases h0)
        have how_facts : 0 < s.rules.pending.val ∧ Http1EngineRules.rowAt s.rules 0 = some exchange ∧
            exchange.error = none ∧ exchange.expect.continue_due = true := by
          rcases Http1EngineRules.oldest_ok s.rules (some exchange) ho1 with ⟨hc, -⟩ | ⟨info, heq, hne, hst, hrow0⟩
          · cases hc
          · simp only [Option.some.injEq] at heq; subst heq
            have howc := hown.2
            unfold connection.Rules.owed at howc
            have hne0 : s.rules.pending ≠ 0#usize := fun e => hne (by simpa using congrArg UScalar.val e)
            have hnotge : ¬ (s.rules.start ≥ PENDING) := fun e => by
              have := (UScalar.le_equiv _ _).mp e; omega
            simp only [hne0, hnotge, ↓reduceIte] at howc
            ok_simp howc
            obtain ⟨row, hrow, howc⟩ := howc
            have hreq : row = exchange := by
              unfold Http1EngineRules.rowAt at hrow0
              rw [Nat.add_zero, Nat.mod_eq_of_lt hst] at hrow0
              rw [Http1EngineRules.index_ok s.rules.rows s.rules.start row hrow] at hrow0
              exact Option.some.inj hrow0
            rw [hreq] at howc
            split at howc
            · simp at howc
            · rename_i hnerr
              have herr0 : exchange.error = none := by
                cases e : exchange.error <;> simp [e, core.option.Option.is_some] at hnerr ⊢
              split at howc
              · rename_i hcd_t
                exact ⟨by omega, hrow0, herr0, hcd_t⟩
              · simp at howc
        have hallow := interim_allowed_of_continue ch s.rules log hI.rules_inv hsp0
          how_facts.1 exchange how_facts.2.1 how_facts.2.2.1 how_facts.2.2.2
        obtain ⟨-, -, -, hu1, hI'⟩ := server_continue_now_step aR aM cB hH kK cC hI exchange hallow hcn
        exact ⟨[.sendResponse (finalCount log) 100 false], by simp, hI', [], hu1 ▸ Pushed.refl _, by simp⟩
    | FinishServer =>
      ok_simp h
      obtain ⟨s1, hfs, -, rfl⟩ := h
      unfold rules.Http1.finish_server at hfs
      ok_simp hfs
      obtain ⟨s2, hhc, hfc⟩ := hfs
      obtain ⟨evs, hevs, -, hI', es, hp, hb⟩ :=
        server_half_close_finish aR aM cB hH kK cC hI hhc hfc
      exact ⟨evs, fun e he => by rcases hevs with rfl | rfl <;> simp at he; subst he; trivial,
        hI', es, hp, fun e he => noReqHead_of_benign (hb e he)⟩
    | Timeout =>
      ok_simp h
      obtain ⟨s1, hto, -, rfl⟩ := h
      unfold rules.Http1.timeout at hto
      ok_simp hto
      obtain ⟨s2, hab, s3, hhc, hfc⟩ := hto
      obtain ⟨sc, es1, hp1, hb1⟩ := abandon_response_core aR aM cB hH kK cC s s2 hab
      obtain ⟨evs, hevs, -, hI', es2, hp2, hb2⟩ :=
        server_half_close_finish aR aM cB hH kK cC (hI.of_sameCore sc) hhc hfc
      refine ⟨evs, fun e he => by rcases hevs with rfl | rfl <;> simp at he; subst he; trivial,
        hI', es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · rcases hb1 with rfl | ⟨rd, -, rfl⟩
        · cases h1
        · simp at h1; subst h1; trivial
      · exact noReqHead_of_benign (hb2 e h2)

/-- Shared commit tail for `server_upgrade` and `server_tunnel`:
`switched`, `drop_oldest`, `send`, `hand_over`. -/
theorem server_switch_commit {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s2 s3 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) {st : Nat}
    {r : connection.Rules PENDING}
    (hsw : connection.Rules.switched s.rules = ok r)
    (hstep1 : ServerStepOk ch true (fun _ => false) log (.sendResponse (finalCount log) st false))
    (hstep2 : ServerStepOk ch true (fun _ => false) (log ++ [.sendResponse (finalCount log) st false]) .close)
    (hri' : Http1EngineRules.RulesInv ch r (log ++ [.sendResponse (finalCount log) st false, .close]))
    (hpn : 0 < s.rules.pending.val)
    (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r } = ok s2)
    {bytes : fictionet_core.byte_stream.octets.Octets B}
    (hsend : rules.Http1.send aR aM cB hH kK cC s2 (Wire.Octets bytes false) = ok s3)
    {hand : Handoff}
    (hho : rules.Http1.hand_over aR aM cB hH kK cC s3 hand = ok s') :
    ServerInv ctx s' (log ++ [.sendResponse (finalCount log) st false, .close]) ∧
    ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  have htr' := serverTraceOk_snoc2_of hI.trace_ok hstep1 hstep2
  obtain ⟨r1, hrm, rfl⟩ := Http1EngineRules.switched_ok s.rules r hsw
  rcases Http1EngineRules.remove_oldest_ok s.rules r1 hrm with ⟨-, h0 | h0⟩ | ⟨info1, hR⟩
  · omega
  · have := hI.rules_inv.start; omega
  have herr_r : ∀ k < r1.pending.val, ∀ info reason st',
      Http1EngineRules.rowAt { r1 with stop_processing := true, stop_requests := true } k = some info →
      info.error = some (reason, st') → isInformational st'.val = false := by
    intro k hk info reason st' hrow he
    have hrow' : Http1EngineRules.rowAt s.rules (k + 1) = some info := by
      unfold Http1EngineRules.rowAt at hrow ⊢
      dsimp only at hrow
      rw [hR.rows, hR.start] at hrow
      have hmod : ((s.rules.start.val + 1) % PENDING.val + k) % PENDING.val =
          (s.rules.start.val + (k + 1)) % PENDING.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rwa [hmod] at hrow
    exact hI.errors_final (k + 1) (by rw [hR.pending] at hk; omega) info reason st' hrow' he
  have hd_meta : s2.server = s.server ∧ s2.config = s.config ∧
      s2.rules = { r1 with stop_processing := true, stop_requests := true } ∧
      s2.decoder = s.decoder ∧ s2.segment = s.segment ∧ s2.user = s.user := by
    unfold rules.Http1.drop_oldest at hdrop
    ok_simp hdrop
    obtain ⟨o, t, -, i, -, hdrop⟩ := hdrop
    split at hdrop
    · ok_simp hdrop
      obtain ⟨b0, -, a, -, hdrop⟩ := hdrop
      cases a <;> (ok_simp hdrop; subst hdrop; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · ok_simp hdrop; subst hdrop; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨sc3, hu3⟩ := send_core aR aM cB hH kK cC s2 _ s3 hsend
  obtain ⟨ho1, ho2, ho_er, ho_live, ho_dec, -, ho_seg, es, hp, hb⟩ :=
    hand_over_core aR aM cB hH kK cC s3 hand s' hho
  have hri2 := Http1EngineRules.end_requests_spec ch (by rw [sc3.rules, hd_meta.2.2.1]; exact hri') s'.rules ho_er
  have her_rows : s'.rules.rows = s3.rules.rows ∧ s'.rules.start = s3.rules.start ∧
      s'.rules.pending = s3.rules.pending := by
    unfold connection.Rules.end_requests at ho_er; ok_simp ho_er; rw [← ho_er]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨ho1.trans (sc3.server.trans (hd_meta.1.trans hI.is_server)),
    ho2.trans (sc3.config.trans (hd_meta.2.1.trans hI.cfg)),
    by rw [ho_dec, sc3.decoder, hd_meta.2.2.2.1]; exact hI.dec_server,
    by rw [ho_dec, sc3.decoder, hd_meta.2.2.2.1]; exact hI.dec_config,
    by rw [ho_dec, sc3.decoder, hd_meta.2.2.2.1]; exact hI.dec_hb,
    hri2, htr',
    fun hl => (by rw [ho_live] at hl; cases hl),
    fun hl => (by rw [ho_live] at hl; cases hl),
    by rw [ho_seg, sc3.segment, hd_meta.2.2.2.2.1]; exact hI.seg_bound,
    fun hl => (by rw [ho_live] at hl; cases hl),
    fun hl => (by rw [ho_live] at hl; cases hl),
    fun hl _ => (by rw [ho_live] at hl; cases hl),
    fun _ => by simp,
    fun hl _ => (by rw [ho_live] at hl; cases hl),
    fun hl _ => (by rw [ho_live] at hl; cases hl),
    fun _ hl _ => (by rw [ho_live] at hl; cases hl),
    fun hl _ => (by rw [ho_live] at hl; cases hl),
    fun k hk info reason st' hrow he => by
      unfold Http1EngineRules.rowAt at hrow
      rw [her_rows.1, her_rows.2.1, sc3.rules, hd_meta.2.2.1] at hrow
      rw [her_rows.2.2, sc3.rules, hd_meta.2.2.1] at hk
      exact herr_r k hk info reason st' hrow he⟩,
    es, by rw [hu3, hd_meta.2.2.2.2.2] at hp; exact hp, fun e he => (hb e he).1⟩

theorem server_respond_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (head : H) (response : rules.ResponseMessage) (room : B) (drain : Bool) (done : Bool)
    (h : rules.Http1.respond aR aM cB hH kK cC s head response room drain = ok (done, s')) :
    ∃ evs : List ServerEvent,
      (∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True) ∧
      ServerInv ctx s' (log ++ evs) ∧
      (done = false → evs = [] ∧ s'.user = s.user) ∧
      (done = true → ∃ k c, ServerEvent.sendResponse k response.status.val c ∈ evs) := by
  unfold rules.Http1.respond at h
  ok_simp h
  obtain ⟨w0, b0, hw0, h⟩ := h
  have hw0e : w0 = s.write ∧ (b0 = true ↔ s.write = .Ready) := by
    cases e : s.write <;> rw [e] at hw0 <;> ok_simp hw0 <;> obtain ⟨rfl, rfl⟩ := hw0 <;> simp
  split at h
  · ok_simp h; obtain ⟨rfl, rfl⟩ := h
    have hs_eq : ({ s with write := w0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [hw0e.1]
    rw [hs_eq]
    exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
  · rename_i hok
    have hw_ready : s.write = .Ready := hw0e.2.mp (by simpa [hI.is_server] using hok)
    have hs_eq : ({ s with write := w0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [hw0e.1]
    ok_simp h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none =>
      ok_simp h; obtain ⟨rfl, rfl⟩ := h
      rw [hs_eq]
      exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
    | some exchange =>
      have hrow_pn : 0 < s.rules.pending.val ∧ Http1EngineRules.rowAt s.rules 0 = some exchange := by
        rcases Http1EngineRules.oldest_ok s.rules (some exchange) ho with ⟨hc, -⟩ | ⟨info, heq, hne, -, hrow⟩
        · cases hc
        · simp only [Option.some.injEq] at heq; subst heq; exact ⟨by omega, hrow⟩
      ok_simp h
      obtain ⟨facts, -, h⟩ := h
      rw [hs_eq] at h
      split at h
      · -- `response.status = 101#u16`: `server_upgrade`
        rename_i h101
        unfold rules.Http1.server_upgrade at h
        ok_simp h
        obtain ⟨bk, b_sw, -, h⟩ := h
        split at h
        · ok_simp h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
        · ok_simp h
          obtain ⟨bsel, -, h⟩ := h
          split at h
          · ok_simp h
            obtain ⟨bup, hbup, h⟩ := h
            split at h
            · rename_i hbup_t
              subst hbup_t
              ok_simp h
              obtain ⟨o_enc, s1, henc, h⟩ := h
              obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s _ _ _ _ (o_enc, s1) henc
              cases o_enc with
              | none =>
                ok_simp h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨[], by simp, by simpa using hI.of_sameCore sc1, fun _ => ⟨rfl, hu1⟩, fun hc => by cases hc⟩
              | some bytes =>
                ok_simp h
                obtain ⟨num, -, r, hsw, s2, hdrop, s3, hsend, s4, hho, rfl, rfl⟩ := h
                have hI1 := hI.of_sameCore sc1
                obtain ⟨hstep1, hstep2, hri'⟩ :=
                  Http1EngineRules.upgrade_spec ch hI1.rules_inv (sc1.rules ▸ hbup) r hsw
                obtain ⟨hI', -, -, -⟩ :=
                  server_switch_commit aR aM cB hH kK cC hI1 hsw hstep1 hstep2 hri'
                    (sc1.rules ▸ hrow_pn.1) hdrop hsend hho
                refine ⟨[.sendResponse (finalCount log) 101 false, .close], ?_, hI',
                  fun hc => (by cases hc), fun _ => ⟨finalCount log, false, by rw [h101]; simp⟩⟩
                intro e he; simp at he; rcases he with rfl | rfl <;> trivial
            · ok_simp h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
          · ok_simp h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
      · rename_i hne101
        ok_simp h
        obtain ⟨b_info, hb_info, h⟩ := h
        have hinfo_iff : b_info = true ↔ isInformational response.status.val = true := by
          unfold isInformational
          split at hb_info
          · split at hb_info <;>
              (ok_simp hb_info; subst hb_info; simp [UScalar.le_equiv] at *; omega)
          · ok_simp hb_info; subst hb_info; simp [UScalar.le_equiv] at *; omega
        split at h
        · -- `100 <= status <= 199` (and `status ≠ 101`): `server_interim`
          rename_i hbi_t
          have hst_info : isInformational response.status.val = true := hinfo_iff.mp hbi_t
          have hst_ne101 : response.status.val ≠ 101 := fun e => hne101 (UScalar.eq_of_val_eq (by simpa using e))
          unfold rules.Http1.server_interim at h
          ok_simp h
          obtain ⟨bk, b_none, -, h⟩ := h
          split at h
          · ok_simp h
            obtain ⟨ball, hball, h⟩ := h
            split at h
            · rename_i hball_t
              subst hball_t
              ok_simp h
              obtain ⟨o_enc, s1, henc, h⟩ := h
              obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s _ _ _ _ (o_enc, s1) henc
              cases o_enc with
              | none =>
                ok_simp h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨[], by simp, by simpa using hI.of_sameCore sc1, fun _ => ⟨rfl, hu1⟩, fun hc => by cases hc⟩
              | some bytes =>
                ok_simp h
                obtain ⟨s2, hs2, r, hint, s3, hact, s4, hsend, h⟩ := h
                have hI1 := hI.of_sameCore sc1
                have hball1 : connection.Rules.interim_allowed s1.rules facts.connection.close = ok true := by
                  rw [sc1.rules]; exact hball
                have hs2_res : ∃ evs1 : List ServerEvent,
                    (evs1 = [] ∨ evs1 = [.sendResponse (finalCount log) 100 false]) ∧
                    ServerInv ctx s2 (log ++ evs1) ∧
                    connection.Rules.interim_allowed s2.rules facts.connection.close = ok true ∧
                    finalCount (log ++ evs1) = finalCount log ∧
                    (∀ info, Http1EngineRules.rowAt s2.rules 0 = some info →
                      info.expect.continue_due = false ∨ response.status.val = 100) := by
                  split at hs2
                  · rename_i hcd
                    have hallow0 := interim_allowed_false s1.rules facts.connection.close hball1
                    obtain ⟨r0, hr0, sc2, -, hI2⟩ :=
                      server_continue_now_step aR aM cB hH kK cC hI1 exchange hallow0 hs2
                    obtain ⟨hallow2, hdue2, -⟩ := interim_sent_100_next s1.rules r0 facts.connection.close hI1.rules_inv.pend hball1 hr0
                    refine ⟨[.sendResponse (finalCount log) 100 false], Or.inr rfl, hI2,
                      by rw [sc2.rules]; exact hallow2,
                      by rw [Http1EngineRules.finalCount_append, Http1EngineRules.finalCount_interim (by decide), Nat.add_zero],
                      fun info hi => Or.inl (hdue2 info (by rw [sc2.rules] at hi; exact hi))⟩
                  · rename_i hncd
                    ok_simp hs2; subst hs2
                    refine ⟨[], Or.inl rfl, by simpa using hI1, hball1, by simp, fun info hi => ?_⟩
                    have hrow1 : Http1EngineRules.rowAt s1.rules 0 = some exchange := by
                      rw [sc1.rules]; exact hrow_pn.2
                    rw [hrow1] at hi; cases hi
                    by_cases h100 : response.status = 100#u16
                    · exact Or.inr (by rw [h100]; rfl)
                    · simp [h100] at hncd; exact Or.inl hncd
                obtain ⟨evs1, hevs1, hI2, hallow2, hfc2, hdue2⟩ := hs2_res
                obtain ⟨hstep, hri'⟩ := Http1EngineRules.interim_spec ch hI2.rules_inv facts.connection.close
                  hallow2 response.status hst_info hst_ne101
                  (fun hne info hi => (hdue2 info hi).resolve_right hne) r hint
                have htr' := serverTraceOk_snoc_of hI2.trace_ok hstep
                -- Extract `interim_sent` facts:
                obtain ⟨info2, ⟨hsp2, hrow2, hpn2, hst2, herr2⟩, -, -⟩ :=
                  Http1EngineRules.interim_allowed_ok s2.rules facts.connection.close hallow2
                have hint_meta : r.pending = s2.rules.pending ∧ r.first = s2.rules.first ∧
                    r.start = s2.rules.start ∧
                    r.stop_processing = (s2.rules.stop_processing || facts.connection.close) ∧
                    r.stop_requests = (s2.rules.stop_requests || facts.connection.close) ∧
                    (∀ k < r.pending.val, ∀ info reason st, Http1EngineRules.rowAt r k = some info →
                      info.error = some (reason, st) →
                      ∃ info0, Http1EngineRules.rowAt s2.rules k = some info0 ∧ info0.error = some (reason, st)) := by
                  rcases Http1EngineRules.interim_sent_ok s2.rules response.status facts.connection.close r hst2 hpn2 hint with
                    ⟨-, rfl⟩ | ⟨-, info0, rows', hrow0, rfl, hrows'⟩
                  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ info _ _ hk he => ⟨info, hk, he⟩⟩
                  · refine ⟨rfl, rfl, rfl, rfl, rfl, fun k hk info reason st hk' he => ?_⟩
                    dsimp only at hk
                    have hpP2 := hI2.rules_inv.pend
                    have := hrows' k (by omega)
                    rw [hk'] at this
                    split at this
                    · rename_i hk0; subst hk0; cases this; exact ⟨info0, hrow0, he⟩
                    · exact ⟨info, this.symm, he⟩
                obtain ⟨sc3, hu3⟩ := active_core aR aM cB hH kK cC { s2 with rules := r } s3 hact
                obtain ⟨sc4, hu4⟩ := send_core aR aM cB hH kK cC s3 _ s4 hsend
                have sc24 : SameCore { s2 with rules := r } s4 := sc3.trans sc4
                have hrc' : Http1EngineRules.recvCount (log ++ evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val facts.connection.close]) =
                    Http1EngineRules.recvCount (log ++ evs1) := by rw [Http1EngineRules.recvCount_append]; rfl
                have hfc' : finalCount (log ++ evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val facts.connection.close]) =
                    finalCount (log ++ evs1) := by
                  rw [Http1EngineRules.finalCount_append, Http1EngineRules.finalCount_interim hst_info, Nat.add_zero]
                split at h
                · rename_i hfcl_t
                  ok_simp h
                  obtain ⟨s5, hhc, s6, hfc, rfl, rfl⟩ := h
                  obtain ⟨evs2, hevs2, -, hI', -, -, -⟩ :=
                    server_half_close_finish_raw aR aM cB hH kK cC
                      (sc24.server.trans hI2.is_server) (sc24.config.trans hI2.cfg)
                      (by rw [sc24.decoder]; exact hI2.dec_server)
                      (by rw [sc24.decoder]; exact hI2.dec_config)
                      (by rw [sc24.decoder]; exact hI2.dec_hb)
                      (by rw [sc24.rules]; exact hri') htr'
                      (fun hl => by
                        rw [sc24.exchanges, sc24.oldest, sc24.rules]
                        have := hI2.exch (sc24.connection ▸ hl)
                        exact ⟨this.distinct, fun k => by unfold Http1EngineRules.offOf; rw [hint_meta.2.1, hint_meta.1]; exact this.keys k,
                          fun hp => by rw [hint_meta.2.1]; exact this.oldest_hit (hint_meta.1 ▸ hp)⟩)
                      (fun hl => sc24.handoff.trans (hI2.no_handoff (sc24.connection ▸ hl)))
                      (by rw [sc24.segment]; exact hI2.seg_bound)
                      (fun hl => by rw [sc24.reading]; exact hI2.again_started (sc24.connection ▸ hl))
                      (fun hl => by rw [sc24.reading, sc24.segment]; exact hI2.again_seg (sc24.connection ▸ hl))
                      (fun k hk info reason st hrow he => by
                        rw [sc24.rules] at hk hrow
                        obtain ⟨info0, h0, he0⟩ := hint_meta.2.2.2.2.2 k hk info reason st hrow he
                        exact hI2.errors_final k (hint_meta.1 ▸ hk) info0 reason st h0 he0)
                      hhc hfc
                  refine ⟨evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val facts.connection.close] ++ evs2,
                    ?_, by simpa [List.append_assoc] using hI', fun hc => (by cases hc),
                    fun _ => ⟨finalCount (log ++ evs1), facts.connection.close, by simp⟩⟩
                  intro e he
                  rcases List.mem_append.mp he with h1 | h2
                  · rcases List.mem_append.mp h1 with h1a | h1b
                    · rcases hevs1 with rfl | rfl <;> simp at h1a; subst h1a; trivial
                    · simp at h1b; subst h1b; trivial
                  · rcases hevs2 with rfl | rfl <;> simp at h2; subst h2; trivial
                · rename_i hfcl_f
                  have hfcl_f' : facts.connection.close = false := by simpa using hfcl_f
                  ok_simp h; obtain ⟨rfl, rfl⟩ := h
                  have hI_mid : ServerInv ctx { s2 with rules := r }
                      (log ++ evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val facts.connection.close]) :=
                    ⟨hI2.is_server, hI2.cfg, hI2.dec_server, hI2.dec_config, hI2.dec_hb, hri', htr',
                     fun hl => by
                       have := hI2.exch hl
                       exact ⟨this.distinct, fun k => by unfold Http1EngineRules.offOf; rw [hint_meta.2.1, hint_meta.1]; exact this.keys k,
                         fun hp => by rw [hint_meta.2.1]; exact this.oldest_hit (hint_meta.1 ▸ hp)⟩,
                     hI2.no_handoff, hI2.seg_bound, hI2.again_started, hI2.again_seg,
                     fun hl hsp => hI2.stop_shape hl (by rw [hint_meta.2.2.2.1, hfcl_f', Bool.or_false] at hsp; exact hsp),
                     fun hor => List.mem_append_left _ (hI2.closed_log hor),
                     fun hl hhd => by
                       obtain ⟨h1, h2, h3, h4⟩ := hI2.head_ok hl hhd
                       exact ⟨by rw [hint_meta.2.2.2.2.1, hfcl_f', Bool.or_false, h1], h2,
                         hint_meta.1 ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h3,
                         fun hs => by rw [hint_meta.1]; exact h4 hs⟩,
                     fun hl hpa => by
                       obtain ⟨h1, h2, h3⟩ := hI2.paused_ok hl hpa
                       exact ⟨h1, h2, hint_meta.1 ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h3⟩,
                     fun rd hl hbd => by
                       obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI2.body_ok rd hl hbd
                       exact ⟨by rw [hint_meta.2.2.2.1, hfcl_f', Bool.or_false, h1], hrc' ▸ h2, hrc' ▸ h3, h4,
                         fun hc => by rw [hint_meta.2.2.2.2.1, hfcl_f', Bool.or_false, h5 hc], h6, h7, h8⟩,
                     fun hl hdi => by rw [hint_meta.2.2.2.2.1, hfcl_f', Bool.or_false, hI2.discard_ok hl hdi],
                     fun k hk info reason st hrow he => by
                       obtain ⟨info0, h0, he0⟩ := hint_meta.2.2.2.2.2 k hk info reason st hrow he
                       exact hI2.errors_final k (hint_meta.1 ▸ hk) info0 reason st h0 he0⟩
                  refine ⟨evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val facts.connection.close],
                    ?_, by simpa [List.append_assoc] using hI_mid.of_sameCore sc24, fun hc => (by cases hc),
                    fun _ => ⟨finalCount (log ++ evs1), facts.connection.close, by simp⟩⟩
                  intro e he
                  rcases List.mem_append.mp he with h1 | h2
                  · rcases hevs1 with rfl | rfl <;> simp at h1; subst h1; trivial
                  · simp at h2; subst h2; trivial
            · ok_simp h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
          · ok_simp h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
        · -- Final response (`isInformational response.status.val = false`)
          rename_i hbi_f
          have hst_fin : isInformational response.status.val = false := by
            cases e : isInformational response.status.val
            · rfl
            · exact absurd (hinfo_iff.mpr e) hbi_f
          ok_simp h
          obtain ⟨succ, hsucc, a, b_conn, hab, h⟩ := h
          have hsucc_iff : succ = true ↔ isSuccessful response.status.val = true := by
            unfold isSuccessful
            split at hsucc
            · split at hsucc <;> (ok_simp hsucc; subst hsucc; simp [UScalar.le_equiv] at *; omega)
            · ok_simp hsucc; subst hsucc; simp [UScalar.le_equiv] at *; omega
          have hab_eq : a = exchange.asked ∧ (b_conn = true ↔ exchange.asked = .Connect) := by
            cases e : exchange.asked <;> rw [e] at hab <;> ok_simp hab <;> obtain ⟨rfl, rfl⟩ := hab <;> simp
          split at h
          · -- `server_tunnel`: `exchange.asked = .Connect ∧ isSuccessful response.status.val = true`
            rename_i htun_cond
            have hconn_t : exchange.asked = .Connect := hab_eq.2.mp (Bool.and_eq_true _ _ |>.mp htun_cond).1
            have h2xx : isSuccessful response.status.val = true := hsucc_iff.mp (Bool.and_eq_true _ _ |>.mp htun_cond).2
            unfold rules.Http1.server_tunnel at h
            ok_simp h
            obtain ⟨bk, b_tun, -, b_ta, hta, h⟩ := h
            split at h
            · ok_simp h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
            · rename_i hok_tun
              have hta_t : b_ta = true := by
                cases e : b_ta
                · simp [e] at hok_tun
                · rfl
              subst hta_t
              ok_simp h
              obtain ⟨o_enc, s1, henc, h⟩ := h
              obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s _ _ _ _ (o_enc, s1) henc
              cases o_enc with
              | none =>
                ok_simp h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨[], by simp, by simpa using hI.of_sameCore sc1, fun _ => ⟨rfl, hu1⟩, fun hc => by cases hc⟩
              | some bytes =>
                ok_simp h
                obtain ⟨num, -, r, hsw, s2, hdrop, s3, hsend, s4, hho, rfl, rfl⟩ := h
                have hI1 := hI.of_sameCore sc1
                obtain ⟨hstep1, hstep2, hri'⟩ :=
                  Http1EngineRules.tunnel_spec ch hI1.rules_inv (sc1.rules ▸ hta)
                    (fun info hi => by rw [sc1.rules, hrow_pn.2] at hi; cases hi; exact hconn_t)
                    response.status h2xx r hsw
                obtain ⟨hI', -, -, -⟩ :=
                  server_switch_commit aR aM cB hH kK cC hI1 hsw hstep1 hstep2 hri'
                    (sc1.rules ▸ hrow_pn.1) hdrop hsend hho
                refine ⟨[.sendResponse (finalCount log) response.status.val false, .close], ?_, hI',
                  fun hc => (by cases hc), fun _ => ⟨finalCount log, false, by simp⟩⟩
                intro e he; simp at he; rcases he with rfl | rfl <;> trivial
          · -- `server_final`: not (CONNECT ∧ 2xx)
            rename_i hntun_cond
            have htunnel_hyp : ∀ info, Http1EngineRules.rowAt s.rules 0 = some info →
                info.asked = .Connect → isSuccessful response.status.val = false := by
              intro info hi hca
              rw [hrow_pn.2] at hi; cases hi
              cases e : isSuccessful response.status.val
              · rfl
              · exfalso; apply hntun_cond
                rw [hab_eq.2.mpr hca, hsucc_iff.mpr e]; rfl
            -- Unfold `server_final`: every live branch evaluates `cl` with `if exchange.close then true else ...`,
            -- then calls `final_allowed`, `encode_response`, `final_sent`, `resume_after_connect`, `drop_oldest`, `start_response`!
            unfold rules.Http1.server_final at h
            ok_simp h
            obtain ⟨kind0, b_bad, -, h⟩ := h
            split at h
            · ok_simp h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
            · -- Split on `response.status = 205` and `kind0`
              have hcl_of : ∀ (early : Bool) (v : fictionet_proto_http1.http1.start.Version) (cl : Bool)
                  (other : Result (fictionet_proto_http1.http1.start.Version × Bool)),
                  (if exchange.close = true then ok (response.version, true) else other) = ok (v, cl) →
                  exchange.close = true → cl = true := by
                intro _ _ _ _ h' hce; rw [hce] at h'; simp only [↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h'; exact h'.2.symm
              have htail : ∀ (resp : rules.ResponseMessage)
                  (kind1 : fictionet_proto_http1.http1.head.BodyKind) (cl : Bool) (b1 : Bool)
                  (asked : fictionet_proto_http1.http1.head.Asked),
                  (exchange.close = true → cl = true) →
                  connection.Rules.final_allowed s.rules cl = ok b1 →
                  (if b1 = true then do
                      let (o, self1) ← rules.Http1.encode_response aR aM cB hH kK cC s head
                        resp room cl
                      match o with
                      | none => ok (false, self1)
                      | some bytes =>
                        let number ← connection.Rules.impl.first self1.rules
                        let r ← connection.Rules.final_sent self1.rules cl
                        match asked with
                        | .Head =>
                          let self2 ← rules.Http1.resume_after_connect aR aM cB hH kK cC { self1 with rules := r } false
                          let self3 ← rules.Http1.drop_oldest aR aM cB hH kK cC self2
                          let self4 ← rules.Http1.start_response aR aM cB hH kK cC self3 number cl kind1 (response.status != 205#u16) bytes
                          ok (true, self4)
                        | .Connect =>
                          let self2 ← rules.Http1.resume_after_connect aR aM cB hH kK cC { self1 with rules := r } true
                          let self3 ← rules.Http1.drop_oldest aR aM cB hH kK cC self2
                          let self4 ← rules.Http1.start_response aR aM cB hH kK cC self3 number cl kind1 (response.status != 205#u16) bytes
                          ok (true, self4)
                        | .Other =>
                          let self2 ← rules.Http1.resume_after_connect aR aM cB hH kK cC { self1 with rules := r } false
                          let self3 ← rules.Http1.drop_oldest aR aM cB hH kK cC self2
                          let self4 ← rules.Http1.start_response aR aM cB hH kK cC self3 number cl kind1 (response.status != 205#u16) bytes
                          ok (true, self4)
                    else ok (false, s)) = ok (done, s') →
                  ∃ evs : List ServerEvent,
                    (∀ e ∈ evs, match e with | .recvRequest _ _ _ _ => False | _ => True) ∧
                    ServerInv ctx s' (log ++ evs) ∧
                    (done = false → evs = [] ∧ s'.user = s.user) ∧
                    (done = true → ∃ k cl, ServerEvent.sendResponse k response.status.val cl ∈ evs) := by
                intro resp kind1 cl b1 asked hce hb1 ht
                split at ht
                · rename_i hb1_t; subst hb1_t
                  ok_simp ht; obtain ⟨o1, s1, henc, ht⟩ := ht
                  obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s _ _ _ _ (o1, s1) henc
                  cases o1 with
                  | none => ok_simp ht; obtain ⟨rfl, rfl⟩ := ht; exact ⟨[], by simp, by simpa using hI.of_sameCore sc1, fun _ => ⟨rfl, hu1⟩, fun hc => by cases hc⟩
                  | some bytes =>
                    ok_simp ht; obtain ⟨num, -, r, hfs, ht⟩ := ht
                    cases asked <;> (
                      ok_simp ht; obtain ⟨s2, hres, s3, hdrop, s4, hsr, rfl, rfl⟩ := ht
                      have hI1 := hI.of_sameCore sc1
                      obtain ⟨hstep, hri'⟩ := Http1EngineRules.final_spec ch hI1.rules_inv cl
                        (sc1.rules ▸ hb1) response.status hst_fin
                        (fun info hi => htunnel_hyp info (sc1.rules ▸ hi))
                        (fun info hi hcl => by rw [sc1.rules, hrow_pn.2] at hi; cases hi; exact hce hcl)
                        r hfs
                      obtain ⟨evs2, hevs2, hI', -, -, -⟩ :=
                        server_final_commit aR aM cB hH kK cC hI1 (sc1.connection ▸ hlive)
                          (sc1.write ▸ hw_ready) hst_fin hfs hstep hri' (sc1.rules ▸ hrow_pn.1) hres hdrop hsr
                      refine ⟨[.sendResponse (finalCount log) response.status.val cl] ++ evs2, ?_,
                        by simpa [List.append_assoc] using hI', fun hc => (by cases hc),
                        fun _ => ⟨finalCount log, cl, by simp⟩⟩
                      intro e he; rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; trivial
                      · rcases hevs2 with rfl | rfl <;> simp at h2; subst h2; trivial)
                · ok_simp ht; obtain ⟨rfl, rfl⟩ := ht; exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
              split at h
              · cases kind0 with
                | Length len =>
                  dsimp only at h
                  split at h
                  · ok_simp h; obtain ⟨rfl, rfl⟩ := h
                    exact ⟨[], by simp, by simpa using hI, fun _ => ⟨rfl, rfl⟩, fun hc => by cases hc⟩
                  · ok_simp h; obtain ⟨early, -, v, cl, hcl_eq, b1, hb1, h⟩ := h
                    exact htail { response with version := v } (.Length len) cl b1 a (hcl_of early v cl _ hcl_eq) hb1 h
                | UntilClose =>
                  dsimp only at h
                  ok_simp h; obtain ⟨b1, hb1, h⟩ := h
                  exact htail response .UntilClose true b1 a (fun _ => rfl) hb1 h
                | _ =>
                  dsimp only at h
                  ok_simp h; obtain ⟨early, -, v, cl, hcl_eq, b1, hb1, h⟩ := h
                  exact htail { response with version := v } _ cl b1 a (hcl_of early v cl _ hcl_eq) hb1 h
              · ok_simp h; obtain ⟨early, -, v, kind1, cl, hcl_eq, b1, hb1, h⟩ := h
                have hce : exchange.close = true → cl = true := by
                  intro hc; rw [hc] at hcl_eq
                  simp only [↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hcl_eq
                  exact hcl_eq.2.2.symm
                exact htail { response with version := v } kind1 cl b1 a hce hb1 h

/-! ## The six engine step theorems (server) -/

theorem server_time_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    ServerInv ctx s' log := by
  unfold rules.Http1.time at h
  split at h <;> (ok_simp h; subst h; exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem server_take_below_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (ev : fictionet_interface_byte_stream.Event B)
    (h : rules.Http1.take_below aR aM cB hH kK cC s ev = ok s') :
    ServerInv ctx s' log := by
  unfold rules.Http1.take_below at h
  cases ev with
  | Data span =>
    dsimp only at h; ok_simp h
    obtain ⟨len, hlen, blen, -, h⟩ := h
    split at h
    · ok_simp h; subst h; exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i hok
      have hle : olen span ≤ config.stream_segment.val := by
        have h1 : len.val ≤ s.config.stream_segment.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt, UScalar.lt_equiv] at hok; omega
        have := octets_len aR span len hlen
        rw [hI.cfg] at h1; omega
      ok_simp h; subst h
      exact ⟨hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
        hI.rules_inv, hI.trace_ok, hI.exch, hI.no_handoff,
        fun held hh => by cases hh; exact hle,
        hI.again_started, fun _ _ => by simp,
        hI.stop_shape, hI.closed_log, hI.head_ok, hI.paused_ok, hI.body_ok,
        hI.discard_ok, hI.errors_final⟩
  | Ended ending =>
    dsimp only at h; ok_simp h
    obtain ⟨b, b1, -, h⟩ := h
    split at h <;> (ok_simp h; subst h; exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | _ =>
    dsimp only at h; ok_simp h; subst h
    exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem server_give_down_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log)
    {r : Option (fictionet_codec.machine.Down (fictionet_interface_byte_stream.Command B)) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC s = ok r) :
    ServerInv ctx r.2 log := by
  unfold Http1.Insts.Fictionet_codecMachineSourceDownCommand.next rules.Http1.give_down at h
  generalize core.option.Option.take s.front = p at h
  obtain ⟨o, o1⟩ := p
  ok_simp h
  split at h
  · ok_simp h; subst h; exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · ok_simp h
      obtain ⟨len, -, count, -, i, -, h⟩ := h
      split at h
      · ok_simp h; obtain ⟨f, -, o2, -, h⟩ := h; subst h
        exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · ok_simp h; obtain ⟨o2, q, -, h⟩ := h; subst h
        exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      ok_simp h; obtain ⟨o2, q, -, h⟩ := h; subst h
      exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem server_pull_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log)
    {r : Option (fictionet_codec.machine.Up (Event B)) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC s = ok r) :
    ServerInv ctx r.2 log := by
  have hunp : ∀ (s0 s1 : Http1 B H K C HEAD LINES PENDING USER WIRE),
      rules.Http1.unpark aR aM cB hH kK cC s0 = ok s1 → SameCore s0 s1 := by
    intro s0 s1 hu; unfold rules.Http1.unpark at hu
    split at hu
    · ok_simp hu; obtain ⟨i, -, hu⟩ := hu; subst hu
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · ok_simp hu; subst hu; exact SameCore.refl _
  unfold Http1.Insts.Fictionet_codecMachineSourceUpEvent.next at h
  ok_simp h
  obtain ⟨o, q, -, h⟩ := h
  cases o with
  | none =>
    ok_simp h; subst h
    exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some ev =>
    dsimp only at h
    have hq : SameCore s { s with user := q } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases ev with
    | RequestHead _ | ResponseHead _ _ _ | Interim _ _ _ =>
      ok_simp h; obtain ⟨s1, h1, rfl⟩ := h
      exact (hI.of_sameCore hq).of_sameCore (hunp { s with user := q } s1 h1)
    | Content _ _ =>
      ok_simp h; obtain ⟨l, -, i, -, rfl⟩ := h
      exact hI.of_sameCore ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | EndMessage _ _ =>
      dsimp only at h
      split at h
      · ok_simp h; obtain ⟨s1, h1, rfl⟩ := h
        exact (hI.of_sameCore hq).of_sameCore (hunp { s with user := q } s1 h1)
      · ok_simp h; subst h; exact hI.of_sameCore hq
    | _ =>
      ok_simp h; subst h; exact hI.of_sameCore hq

theorem server_advance_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (b : Bool)
    (h : rules.Http1.advance aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs : List ServerEvent,
      ServerInv ctx s' (log ++ evs) ∧
      ∃ es, Pushed s.user s'.user es ∧
        ∀ num, Event.RequestHead num ∈ es →
          ∃ k m v fs', ServerEvent.recvRequest k m v fs' ∈ evs ∧ k % 2 ^ 64 = num.val := by
  unfold rules.Http1.advance at h
  split at h
  · rename_i hlive
    ok_simp h
    obtain ⟨b0, b1, hb0, h⟩ := h
    have hb0e : b0 = s.below := by
      cases e : s.below <;> rw [e] at hb0 <;> ok_simp hb0 <;> (simp only [Prod.mk.injEq] at hb0; exact hb0.1.symm)
    have hseq : ({ s with below := b0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [hb0e]
    rw [hseq] at h
    split at h
    · ok_simp h
      obtain ⟨b2, -, h⟩ := h
      split at h
      · ok_simp h
        obtain ⟨s1, htf, -, rfl⟩ := h
        unfold rules.Http1.transport_failed at htf
        ok_simp htf
        obtain ⟨s2, hab, len, -, q, -, hcl⟩ := htf
        obtain ⟨sc, es1, hp1, hb1⟩ := abandon_response_core aR aM cB hH kK cC s s2 hab
        obtain ⟨evs, -, -, hI', es2, hp2, hb2⟩ := server_close_raw aR aM cB hH kK cC
          (s := { s2 with read := .Ended, wire := q, front := none, wire_octets := 0#usize,
                          reading := { s2.reading with settled := true } })
          (sc.server.trans hI.is_server) (sc.config.trans hI.cfg)
          (by rw [sc.decoder]; exact hI.dec_server) (by rw [sc.decoder]; exact hI.dec_config)
          (by rw [sc.decoder]; exact hI.dec_hb) (by rw [sc.rules]; exact hI.rules_inv) hI.trace_ok
          (by rw [sc.segment]; exact hI.seg_bound) (by rw [sc.rules]; exact hI.errors_final) hcl
        refine ⟨evs, hI', es1 ++ es2, hp1.trans hp2, fun num hmem => ?_⟩
        rcases List.mem_append.mp hmem with h1 | h2
        · rcases hb1 with rfl | ⟨rd, -, rfl⟩
          · cases h1
          · simp at h1
        · exact absurd (hb2 _ h2) (by simp [Benign])
      · ok_simp h; obtain ⟨-, rfl⟩ := h
        exact ⟨[], by simpa using hI, [], Pushed.refl _, by simp⟩
    · ok_simp h
      obtain ⟨b2, s1, hdr, h⟩ := h
      obtain ⟨evs1, -, hI1, es1, hp1, hno1⟩ := server_drive_step aR aM cB hH kK cC hI hlive b2 hdr
      split at h
      · ok_simp h; obtain ⟨-, rfl⟩ := h
        exact ⟨evs1, hI1, es1, hp1, fun num hmem => False.elim (hno1 _ hmem)⟩
      · rename_i hb2_f
        have hb2f : b2 = false := by simpa using hb2_f
        subst hb2f
        have hs1 : s1 = s := by
          unfold rules.Http1.drive at hdr; ok_simp hdr; obtain ⟨ow, -, hdr⟩ := hdr
          cases ow with
          | none => ok_simp hdr; simp only [Prod.mk.injEq] at hdr; exact hdr.2.symm
          | some w =>
            cases w with
            | Tick | FinishServer | Timeout =>
              ok_simp hdr; obtain ⟨_, -, heq⟩ := hdr; simp only [Prod.mk.injEq] at heq; cases heq.1
            | SendError | ContinueNow =>
              ok_simp hdr; obtain ⟨o1, -, hdr⟩ := hdr
              cases o1 with
              | none => ok_simp hdr; simp only [Prod.mk.injEq] at hdr; cases hdr.1
              | some _ => ok_simp hdr; obtain ⟨_, -, heq⟩ := hdr; simp only [Prod.mk.injEq] at heq; cases heq.1
        subst hs1
        obtain ⟨evs2, hI2, es2, hp2, hreq2⟩ := server_receive_step aR aM cB hH kK cC hI hlive b h
        exact ⟨evs2, hI2, es2, hp2, hreq2⟩
  · rename_i hnlive
    have hlf : s.connection.live = false := by simpa using hnlive
    split at h
    · ok_simp h; obtain ⟨-, rfl⟩ := h
      exact ⟨[], by simpa using hI, [], Pushed.refl _, by simp⟩
    · unfold rules.Http1.release_segment at h
      ok_simp h; obtain ⟨b1, -, h⟩ := h
      split at h
      · ok_simp h; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        refine ⟨[], ?_, [], Pushed.refl _, by simp⟩
        simp only [List.append_nil]
        exact ⟨hI.is_server, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb,
          hI.rules_inv, hI.trace_ok, fun hl => (by rw [hlf] at hl; cases hl),
          fun hl => (by rw [hlf] at hl; cases hl), fun _ hc => (by cases hc),
          fun hl => (by rw [hlf] at hl; cases hl), fun hl => (by rw [hlf] at hl; cases hl),
          fun hl => (by rw [hlf] at hl; cases hl), hI.closed_log,
          fun hl => (by rw [hlf] at hl; cases hl), fun hl => (by rw [hlf] at hl; cases hl),
          fun _ hl => (by rw [hlf] at hl; cases hl), fun hl => (by rw [hlf] at hl; cases hl),
          hI.errors_final⟩
      · ok_simp h; simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact ⟨[], by simpa using hI, [], Pushed.refl _, by simp⟩

theorem server_command_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (cmd : Command B H)
    (h : rules.Http1.command aR aM cB hH kK cC s cmd = ok s') :
    ∃ evs : List ServerEvent,
      (∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ((s.user.len.val + 1 ≤ USER.val →
        s'.user.len.val = s.user.len.val + 1 ∧
        ∃ r, s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
          then s.user.head.val + s.user.len.val
          else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r))) ∨
       (match cmd with
        | .Process n => ∃ k, k % 2 ^ 64 = n.val ∧ evs = [.process k]
        | .Processed n => ∃ k, k % 2 ^ 64 = n.val ∧ evs = [.finishProcessing k]
        | .Response _ _ _ st _ _ _ _ => ∃ k c, ServerEvent.sendResponse k st.val c ∈ evs
        | .Close => ServerEvent.close ∈ log ++ evs
        | _ => True)) := by
  have href : ∀ (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : Refusal),
      s1.user = s.user →
      ServerInv ctx s1 log →
      rules.Http1.emit aR aM cB hH kK cC s1 (Event.Refused r) = ok s' →
      ServerInv ctx s' log ∧
      (s.user.len.val + 1 ≤ USER.val →
        s'.user.len.val = s.user.len.val + 1 ∧
        ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
          then s.user.head.val + s.user.len.val
          else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) := by
    intro s1 r hu1 hI1 hem
    obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s1 (Event.Refused r) s' hem
    refine ⟨hI1.of_sameCore sc, fun hlt => ?_⟩
    rcases hp with ⟨-, hp⟩ | ⟨hge, -⟩
    · rw [hu1] at hp
      refine ⟨by simpa using hp.len, r, ?_⟩
      have hs0 := hp.slots 0 (by simp)
      simpa [Http1EngineLengthBody.qpos] using hs0
    · rw [hu1] at hge; omega
  unfold rules.Http1.command at h
  split at h
  · rename_i hlive
    ok_simp h
    obtain ⟨s1, done1, hcmd, hfin⟩ := h
    have hcancel : ∀ (hu : s1.user = s.user) (hI1 : ServerInv ctx s1 log),
        done1 = false →
        ServerInv ctx s' log ∧
        (s.user.len.val + 1 ≤ USER.val →
          s'.user.len.val = s.user.len.val + 1 ∧
          ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
            then s.user.head.val + s.user.len.val
            else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) := by
      intro hu hI1 hdf
      rw [hdf] at hfin; simp only [Bool.false_eq_true, ↓reduceIte] at hfin
      ok_simp hfin
      obtain ⟨e1, -, hem⟩ := hfin
      have hsc1 : SameCore s1 { s1 with encoder := e1 } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact href { s1 with encoder := e1 } Refusal.Invalid hu (hI1.of_sameCore hsc1) hem
    cases cmd with
    | Request head context method target version room kind wait =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hcr, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      unfold rules.Http1.client_request at hcr
      ok_simp hcr
      obtain ⟨w0, _, hw0, hcr⟩ := hcr
      have hw0e : w0 = s.write := by
        cases e : s.write <;> rw [e] at hw0 <;> ok_simp hw0 <;> (simp only [Prod.mk.injEq] at hw0; exact hw0.1.symm)
      rw [hI.is_server] at hcr; simp only [Bool.true_or, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hcr
      obtain ⟨rfl, rfl⟩ := hcr
      obtain ⟨hI', href'⟩ := hcancel rfl
        (hI.of_sameCore (s' := { s with server := true, write := w0 })
          ⟨hI.is_server.symm, rfl, rfl, rfl, hw0e, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl
      exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
    | Response head context version status reason room kind drain =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hresp, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      obtain ⟨evs, hnr, hI2, hdf, hdt⟩ :=
        server_respond_step aR aM cB hH kK cC hI hlive head
          { version, status, reason, kind, context } room drain d2 hresp
      cases d2 with
      | false =>
        obtain ⟨rfl, hu2⟩ := hdf rfl
        obtain ⟨hI', href'⟩ := hcancel hu2 (by simpa using hI2) rfl
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      | true =>
        simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        exact ⟨evs, hnr, hI2, Or.inr (hdt rfl)⟩
    | Content bytes =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hsd, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      rcases send_data_core aR aM cB hH kK cC s bytes (d2, s2) hsd with
        ⟨rfl, sc2, hu2⟩ | ⟨rfl, w, hw, m1, m2, m3, m4, m5, hstay | hfin_s⟩
      · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) rfl
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨hr, hre, hco, hex, hold, hu, hph, w', hw', hcl_eq⟩ := hstay
        refine ⟨[], by simp, ?_, Or.inr trivial⟩
        simp only [List.append_nil]
        exact ⟨m1.symm.trans hI.is_server, m2.symm.trans hI.cfg,
          by rw [← m3]; exact hI.dec_server, by rw [← m3]; exact hI.dec_config,
          by rw [← m3]; exact hI.dec_hb, hr ▸ hI.rules_inv, hI.trace_ok,
          by rw [hco, hex, hold, hr]; exact hI.exch,
          by rw [hco, hph]; exact hI.no_handoff,
          by rw [← m5]; exact hI.seg_bound,
          by rw [hco, ← m4]; exact hI.again_started,
          by rw [hco, ← m4, ← m5]; exact hI.again_seg,
          (fun hl hsp => by
            obtain ⟨hw0, hr0⟩ := hI.stop_shape (hco ▸ hl) (hr ▸ hsp)
            refine ⟨?_, hre ▸ hr0⟩
            rcases hw0 with h0 | ⟨w0, h0, hc0⟩
            · rw [hw] at h0; cases h0
            · rw [hw] at h0; cases h0; exact Or.inr ⟨w', hw', by rw [hcl_eq]; exact hc0⟩),
          (fun hor => by
            rcases hor with hl | hw0
            · exact hI.closed_log (Or.inl (hco ▸ hl))
            · rw [hw'] at hw0; cases hw0),
          by rw [hco, hre, hr, ← m4, ← m3]; exact hI.head_ok,
          by rw [hco, hre, ← m4, hr]; exact hI.paused_ok,
          by intro rd; rw [hco, hre, hr, ← m4, ← m3]; exact hI.body_ok rd,
          by rw [hco, hre, hr]; exact hI.discard_ok,
          by rw [hr]; exact hI.errors_final⟩
      · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨s_pre, hfs, c1, c2, c3, c4, c_wr, c5, c6, c7, c8, c9, c10, hu, c11⟩ := hfin_s
        have hI_pre : ServerInv ctx s_pre log :=
          ⟨c1.trans hI.is_server, c2.trans hI.cfg,
           by rw [c6]; exact hI.dec_server, by rw [c6]; exact hI.dec_config,
           by rw [c6]; exact hI.dec_hb, c3 ▸ hI.rules_inv, hI.trace_ok,
           by rw [c5, c9, c10, c3]; exact hI.exch,
           by rw [c5, c11]; exact hI.no_handoff,
           by rw [c8]; exact hI.seg_bound,
           by rw [c5, c7]; exact hI.again_started,
           by rw [c5, c7, c8]; exact hI.again_seg,
           (fun hl hsp => by
             obtain ⟨hw0, hr0⟩ := hI.stop_shape (c5 ▸ hl) (c3 ▸ hsp)
             refine ⟨?_, c4 ▸ hr0⟩
             rcases hw0 with h0 | ⟨w0, h0, hc0⟩
             · rw [hw] at h0; cases h0
             · rw [hw] at h0; cases h0; exact Or.inr ⟨_, c_wr, hc0⟩),
           fun hor => (by rcases hor with hl | hw0; exact hI.closed_log (Or.inl (c5 ▸ hl)); rw [c_wr] at hw0; cases hw0),
           by rw [c5, c4, c3, c7, c6]; exact hI.head_ok,
           by rw [c5, c4, c7, c3]; exact hI.paused_ok,
           by intro rd; rw [c5, c4, c3, c7, c6]; exact hI.body_ok rd,
           by rw [c5, c4, c3]; exact hI.discard_ok,
           by rw [c3]; exact hI.errors_final⟩
        obtain ⟨evs, hevs, hI', -, -, -⟩ :=
          server_finish_sending_step aR aM cB hH kK cC hI_pre (c5 ▸ hlive) _ c_wr hfs
        exact ⟨evs, fun e he => by rcases hevs with rfl | rfl <;> simp at he; subst he; trivial, hI', Or.inr trivial⟩
    | Finish =>
      dsimp only at hcmd
      cases hw : s.write with
      | Body w =>
        rw [hw] at hcmd; dsimp only at hcmd
        split at hcmd
        · ok_simp hcmd; obtain ⟨d2, s2, hscde, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          unfold rules.Http1.send_close_delimited_end at hscde
          rw [hI.is_server] at hscde; simp only [↓reduceIte] at hscde
          ok_simp hscde; obtain ⟨s_hc, hhc, s_fc, hfc, heq2⟩ := hscde
          simp only [Prod.mk.injEq] at heq2; rcases heq2 with ⟨rfl, rfl⟩
          simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
          obtain ⟨evs, hevs, -, hI', -, -, -⟩ := server_half_close_finish aR aM cB hH kK cC hI hhc hfc
          exact ⟨evs, fun e he => by rcases hevs with rfl | rfl <;> simp at he; subst he; trivial, hI', Or.inr trivial⟩
        · ok_simp hcmd; obtain ⟨d2, s2, hse, heq⟩ := hcmd
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          rcases send_end_core aR aM cB hH kK cC s none (d2, s2) hse with
            ⟨rfl, sc2, hu2⟩ | ⟨rfl, w', hw', s_pre, hfs, sc_pre, hu_pre⟩
          · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) rfl
            exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
          · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
            obtain ⟨evs, hevs, hI', -, -, -⟩ :=
              server_finish_sending_step aR aM cB hH kK cC (hI.of_sameCore sc_pre)
                (sc_pre.connection ▸ hlive) w' (sc_pre.write ▸ hw') hfs
            exact ⟨evs, fun e he => by rcases hevs with rfl | rfl <;> simp at he; subst he; trivial, hI', Or.inr trivial⟩
      | _ =>
        rw [hw] at hcmd; dsimp only at hcmd
        ok_simp hcmd; obtain ⟨d2, s2, hse, heq⟩ := hcmd
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rcases send_end_core aR aM cB hH kK cC s none (d2, s2) hse with
          ⟨rfl, sc2, hu2⟩ | ⟨rfl, w', hw', -⟩
        · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) rfl
          exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
        · rw [hw] at hw'; cases hw'
    | FinishWith trailers room =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hse, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      rcases send_end_core aR aM cB hH kK cC s (some (trailers, room)) (d2, s2) hse with
        ⟨rfl, sc2, hu2⟩ | ⟨rfl, w', hw', s_pre, hfs, sc_pre, hu_pre⟩
      · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) rfl
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨evs, hevs, hI', -, -, -⟩ :=
          server_finish_sending_step aR aM cB hH kK cC (hI.of_sameCore sc_pre)
            (sc_pre.connection ▸ hlive) w' (sc_pre.write ▸ hw') hfs
        exact ⟨evs, fun e he => by rcases hevs with rfl | rfl <;> simp at he; subst he; trivial, hI', Or.inr trivial⟩
    | Process number =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hp, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      unfold rules.Http1.process at hp
      rw [hI.is_server] at hp; simp only [↓reduceIte] at hp
      ok_simp hp; obtain ⟨d3, r3, hpr, heq2⟩ := hp
      simp only [Prod.mk.injEq] at heq2; rcases heq2 with ⟨rfl, rfl⟩
      rcases Http1EngineRules.process_spec ch hI.rules_inv number (d3, r3) hpr with
        ⟨rfl, rfl⟩ | ⟨rfl, k, hk_mod, -, -, hstep, hri'⟩
      · obtain ⟨hI', href'⟩ := hcancel rfl
          (hI.of_sameCore (s' := { s with server := true })
            ⟨hI.is_server.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨hsr', hsp', hrp', hrf', herr'⟩ := rowAt_error_of_process s.rules r3 number true hI.rules_inv.start hI.rules_inv.pend hpr hI.errors_final
        have htr' := serverTraceOk_snoc_of hI.trace_ok hstep
        have hrc' : Http1EngineRules.recvCount (log ++ [.process k]) = Http1EngineRules.recvCount log := by
          rw [Http1EngineRules.recvCount_append]; rfl
        have hfc' : finalCount (log ++ [.process k]) = finalCount log := by
          rw [Http1EngineRules.finalCount_append]; rfl
        refine ⟨[.process k], by simp,
          ⟨rfl, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb, hri', htr',
           fun hl => by
             have := hI.exch hl
             exact ⟨this.distinct, fun k' => by unfold Http1EngineRules.offOf; rw [hrf', hrp']; exact this.keys k',
               fun hp0 => by rw [hrf']; exact this.oldest_hit (hrp' ▸ hp0)⟩,
           hI.no_handoff, hI.seg_bound, hI.again_started, hI.again_seg,
           fun hl hsp => hI.stop_shape hl (hsp' ▸ hsp),
           fun hor => List.mem_append_left _ (hI.closed_log hor),
           fun hl hhd => by
             obtain ⟨h1, h2, h3, h4⟩ := hI.head_ok hl hhd
             exact ⟨hsr'.trans h1, h2, hrp' ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h3,
               fun hs => by rw [hrp']; exact h4 hs⟩,
           fun hl hpa => by
             obtain ⟨h1, h2, h3⟩ := hI.paused_ok hl hpa
             exact ⟨h1, h2, hrp' ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h3⟩,
           fun rd hl hbd => by
             obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI.body_ok rd hl hbd
             exact ⟨hsp'.trans h1, hrc' ▸ h2, hrc' ▸ h3, h4, fun hc => hsr'.trans (h5 hc), h6, h7, h8⟩,
           fun hl hdi => hsr'.trans (hI.discard_ok hl hdi), herr'⟩,
          Or.inr ⟨k, hk_mod, rfl⟩⟩
    | Processed number =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hp, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      unfold rules.Http1.processed at hp
      rw [hI.is_server] at hp; simp only [↓reduceIte] at hp
      ok_simp hp; obtain ⟨d3, r3, hpr, heq2⟩ := hp
      simp only [Prod.mk.injEq] at heq2; rcases heq2 with ⟨rfl, rfl⟩
      rcases Http1EngineRules.processed_spec ch hI.rules_inv number (d3, r3) hpr with
        ⟨rfl, rfl⟩ | ⟨rfl, k, hk_mod, -, -, hstep, hri'⟩
      · obtain ⟨hI', href'⟩ := hcancel rfl
          (hI.of_sameCore (s' := { s with server := true })
            ⟨hI.is_server.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨hsr', hsp', hrp', hrf', herr'⟩ := rowAt_error_of_processed s.rules r3 number true hI.rules_inv.start hI.rules_inv.pend hpr hI.errors_final
        have htr' := serverTraceOk_snoc_of hI.trace_ok hstep
        have hrc' : Http1EngineRules.recvCount (log ++ [.finishProcessing k]) = Http1EngineRules.recvCount log := by
          rw [Http1EngineRules.recvCount_append]; rfl
        have hfc' : finalCount (log ++ [.finishProcessing k]) = finalCount log := by
          rw [Http1EngineRules.finalCount_append]; rfl
        refine ⟨[.finishProcessing k], by simp,
          ⟨rfl, hI.cfg, hI.dec_server, hI.dec_config, hI.dec_hb, hri', htr',
           fun hl => by
             have := hI.exch hl
             exact ⟨this.distinct, fun k' => by unfold Http1EngineRules.offOf; rw [hrf', hrp']; exact this.keys k',
               fun hp0 => by rw [hrf']; exact this.oldest_hit (hrp' ▸ hp0)⟩,
           hI.no_handoff, hI.seg_bound, hI.again_started, hI.again_seg,
           fun hl hsp => hI.stop_shape hl (hsp' ▸ hsp),
           fun hor => List.mem_append_left _ (hI.closed_log hor),
           fun hl hhd => by
             obtain ⟨h1, h2, h3, h4⟩ := hI.head_ok hl hhd
             exact ⟨hsr'.trans h1, h2, hrp' ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h3,
               fun hs => by rw [hrp']; exact h4 hs⟩,
           fun hl hpa => by
             obtain ⟨h1, h2, h3⟩ := hI.paused_ok hl hpa
             exact ⟨h1, h2, hrp' ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h3⟩,
           fun rd hl hbd => by
             obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI.body_ok rd hl hbd
             exact ⟨hsp'.trans h1, hrc' ▸ h2, hrc' ▸ h3, h4, fun hc => hsr'.trans (h5 hc), h6, h7, h8⟩,
           fun hl hdi => hsr'.trans (hI.discard_ok hl hdi), herr'⟩,
          Or.inr ⟨k, hk_mod, rfl⟩⟩
    | Close =>
      dsimp only at hcmd; ok_simp hcmd
      obtain ⟨d2, s2, hac, heq⟩ := hcmd
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      unfold rules.Http1.application_close at hac
      ok_simp hac; obtain ⟨bmc, -, hac⟩ := hac
      split at hac
      · ok_simp hac; obtain ⟨s_ab, hab, s_hc, hhc, s_fc, hfc, heq2⟩ := hac
        simp only [Prod.mk.injEq] at heq2; rcases heq2 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, ok_eq_ok] at hfin; subst hfin
        obtain ⟨sc, -, -, -⟩ := abandon_response_core aR aM cB hH kK cC s s_ab hab
        obtain ⟨evs, hevs, hcin, hI', -, -, -⟩ :=
          server_half_close_finish aR aM cB hH kK cC (hI.of_sameCore sc) hhc hfc
        exact ⟨evs, fun e he => by rcases hevs with rfl | rfl <;> simp at he; subst he; trivial, hI', Or.inr hcin⟩
      · ok_simp hac; simp only [Prod.mk.injEq] at hac; rcases hac with ⟨rfl, rfl⟩
        obtain ⟨hI', href'⟩ := hcancel rfl hI rfl
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
  · obtain ⟨hI', href'⟩ := href s Refusal.Closed rfl hI h
    exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩

end Server

end Http1EngineRuns
