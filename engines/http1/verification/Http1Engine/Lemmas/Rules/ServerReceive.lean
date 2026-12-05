import Http1Engine.Lemmas.Rules.ServerDefs

/-! # Server rule state transitions: requests, content, and processing

`new_inv`, `receive_request_spec`, `content_spec`, `content_end_spec`,
`content_failed_spec`, `end_requests_spec`, `process_spec`, `processed_spec`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {P : Usize} (ch : Choices)

/-- The events after which processing has not stopped. -/
abbrev safe0 : Bytes → Bool := fun _ => false

/-- A new connection's rule state is the state for no events. -/
theorem new_inv (hP : 0 < P.val) (r : connection.Rules P)
    (h : connection.Rules.new P false = ok r) : RulesInv ch r [] := by
  have hn := rules_new_post h
  exact {
    pos := hP
    start := by rw [hn.start]; simpa using hP
    pend := by rw [hn.pending]; simp
    live := fun _ => {
      count := by rw [hn.pending]; rfl
      first := by rw [hn.first]; simp [finalCount]
      next := by rw [hn.next_number]; simp [recvCount]
      rows := fun k hk => by rw [hn.pending] at hk; simp at hk
      errors := by rw [hn.errors, hn.pending]; simp
      unrepeatable := by rw [hn.unrepeatable, hn.pending]; simp
      answered := fun j => by simp [ServerEvent.answered, finalCount]
      lastClose := fun k hk => by rw [hn.pending] at hk; simp at hk
      lastDue := fun k hk => by rw [hn.pending] at hk; simp at hk
    }
    recvLt := fun _ _ _ _ h => by simp at h
    unique := fun _ _ _ _ _ _ _ h => by simp at h
    sentRecv := fun _ _ _ h => by simp at h
    procRecv := fun _ h => by simp at h
    finishProc := fun _ h => by simp at h
    contentRecv := fun _ h => by simp at h
    procReq := fun h => by rw [hn.stop_processing] at h; cases h
    open_ := fun _ => ⟨by simp, fun _ _ _ hm => by cases hm⟩
  }

/-- `recvRequest`: a request head the engine accepted or refused. -/
theorem receive_request_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) {info : connection.Info} {m : Bytes} {v : Version}
    {fs : List Field} (hA : Accepted ch m v fs info ∨ (Refused info ∧ fs = []))
    (hnodue : ∀ k < r.pending.val, ¬ specDue ch log (finalCount log + k))
    (p : Option U64 × connection.Rules P)
    (h : connection.Rules.receive_request r info = ok p) :
    (p.1 = none ∧ p.2 = r) ∨
    (p.1 = some r.next_number ∧
      ServerStepOk ch true safe0 log (.recvRequest (recvCount log) m v fs) ∧
      RulesInv ch p.2 (log ++ [.recvRequest (recvCount log) m v fs])) := by
  have hpP := hI.pend
  rcases receive_request_ok r info p hI.start hpP h with ⟨h1, h2⟩ | ⟨r1, hrr⟩
  · exact Or.inl ⟨h1, h2⟩
  right
  have hsr := hrr.was_open
  have hins := hrr.inserted
  have hsp : r.stop_processing = false := by
    cases e : r.stop_processing
    · rfl
    · rw [hI.procReq e] at hsr; cases hsr
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hroom := hins.room
  have hrowp : ∀ k, rowAt p.2 k = rowAt r1 k := fun k => by unfold rowAt; rw [hrr.rows, hrr.start]
  have hnew : rowAt p.2 r.pending.val = some info := by rw [hrowp, hins.rows _ hroom]; simp
  have hold : ∀ k < r.pending.val, rowAt p.2 k = rowAt r k := fun k hk => by
    rw [hrowp, hins.rows _ (by omega)]; simp [show k ≠ r.pending.val by omega]
  have hpend' : p.2.pending.val = r.pending.val + 1 := by rw [hrr.pending]; exact hins.pending
  refine ⟨hrr.number, stepOk_open hc hno (fun _ _ _ he => by cases he)
    (fun j _ _ _ he => by cases he; rfl) (fun _ he => by cases he) (fun _ he => by cases he)
    (fun _ _ => by simp), ?_⟩
  have nrecv : ∀ m' v' fs', ServerEvent.recvRequest (recvCount log) m' v' fs' ∉ log :=
    fun m' v' fs' hx => Nat.lt_irrefl _ (hI.recvLt _ _ _ _ hx)
  have nsend : ∀ s c, ServerEvent.sendResponse (recvCount log) s c ∉ log :=
    fun s c hx => Nat.lt_irrefl _ (hI.sentRecv _ _ _ hx)
  have nproc : ServerEvent.process (recvCount log) ∉ log :=
    fun hx => Nat.lt_irrefl _ (hI.procRecv _ hx)
  have ncont : ServerEvent.recvContent (recvCount log) ∉ log :=
    fun hx => Nat.lt_irrefl _ (hI.contentRecv _ hx)
  have hrc : recvCount (log ++ [.recvRequest (recvCount log) m v fs]) = recvCount log + 1 := by
    rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.recvRequest (recvCount log) m v fs]) = finalCount log := by
    rw [finalCount_append]; rfl
  have hne : ∀ x, x ∈ log ++ [.recvRequest (recvCount log) m v fs] →
      (∀ m' v' fs', x ≠ .recvRequest (recvCount log) m' v' fs') → x ∈ log := by
    intro x hx hn
    rcases mem_snoc.mp hx with hx | hx
    · exact hx
    · exact absurd hx (hn m v fs)
  have hg : Globals (log ++ [.recvRequest (recvCount log) m v fs]) := {
    recvLt := fun j m' v' fs' hm => by
      rw [hrc]
      rcases mem_snoc.mp hm with hm | hm
      · have := hI.recvLt _ _ _ _ hm; omega
      · simp only [ServerEvent.recvRequest.injEq] at hm; omega
    unique := fun j m1 v1 fs1 m2 v2 fs2 ha hb => by
      rcases mem_snoc.mp ha with ha | ha <;> rcases mem_snoc.mp hb with hb | hb
      · exact hI.unique _ _ _ _ _ _ _ ha hb
      · simp only [ServerEvent.recvRequest.injEq] at hb
        obtain ⟨rfl, -⟩ := hb; exact absurd ha (nrecv _ _ _)
      · simp only [ServerEvent.recvRequest.injEq] at ha
        obtain ⟨rfl, -⟩ := ha; exact absurd hb (nrecv _ _ _)
      · simp only [ServerEvent.recvRequest.injEq] at ha hb
        obtain ⟨-, rfl, rfl, rfl⟩ := ha
        obtain ⟨-, rfl, rfl, rfl⟩ := hb
        exact ⟨rfl, rfl, rfl⟩
    sentRecv := fun j s c hm => by
      rw [hrc]; have := hI.sentRecv _ _ _ (hne _ hm (by simp)); omega
    procRecv := fun j hm => by
      rw [hrc]; have := hI.procRecv _ (hne _ hm (by simp)); omega
    finishProc := fun j hm =>
      List.mem_append_left _ (hI.finishProc _ (hne _ hm (by simp)))
    contentRecv := fun j hm => by
      rw [hrc]; have := hI.contentRecv _ (hne _ hm (by simp)); omega
  }
  refine RulesInv.ofGlobals hI.pos (by rw [hrr.start, hins.start]; exact hI.start)
    (by rw [hpend']; omega) (fun _ => ?_) hg
    (fun h => by rw [hrr.stop_processing, hsp] at h; cases h)
    (fun _ => ⟨fun hx => hc (hne _ hx (by simp)),
      noEnd_snoc hno (fun _ _ _ he => by cases he)
        (fun i s c hm m' v' fs' he => by cases he; exact absurd hm (nsend _ _))⟩)
  have hrow : RowOk ch (log ++ [.recvRequest (recvCount log) m v fs]) (recvCount log) info := by
    have hspec : specDue ch (log ++ [.recvRequest (recvCount log) m v fs]) (recvCount log) ↔
        (v.atLeast11 = true ∧ hasExpect100 fs ∧
          ∃ k, Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k) := by
      constructor
      · rintro ⟨hd⟩
        rcases mem_snoc.mp hd.mem with hm | hm
        · exact absurd hm (nrecv _ _ _)
        · simp only [ServerEvent.recvRequest.injEq] at hm
          obtain ⟨-, -, hv, hfs⟩ := hm
          have h11 := hd.at_least_11; rw [hv] at h11
          have hexp := hd.expects; rw [hfs] at hexp
          have hfr := hd.framing; rw [hfs] at hfr
          have hhas : ∃ k, Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k :=
            ⟨hd.k, hfr, hd.has_content⟩
          exact ⟨h11, hexp, hhas⟩
      · intro h
        obtain ⟨k, hf, hcf⟩ := h.2.2
        exact ⟨{
          m := m, v := v, fs := fs, k := k, mem := by simp
          at_least_11 := h.1, expects := h.2.1, framing := hf, has_content := hcf
          no_content := fun hx => ncont (hne _ hx (by simp))
          no_100 := fun c hx => nsend _ _ (hne _ hx (by simp))
          unanswered := fun ⟨s, c, hx, _⟩ => nsend _ _ (hne _ hx (by simp))
        }⟩
    have hwait : ServerEvent.process (recvCount log) ∉ log ++ [.recvRequest (recvCount log) m v fs] ∧
        ServerEvent.finishProcessing (recvCount log) ∉
          log ++ [.recvRequest (recvCount log) m v fs] :=
      ⟨fun hx => nproc (hne _ hx (by simp)),
        fun hx => nproc (hI.finishProc _ (hne _ hx (by simp)))⟩
    have hsent : ∀ s c, ServerEvent.sendResponse (recvCount log) s c ∉
        log ++ [.recvRequest (recvCount log) m v fs] :=
      fun s c hx => nsend _ _ (hne _ hx (by simp))
    rcases hA with a | ⟨b, rfl⟩
    · exact {
        recv := ⟨{
          m := m, v := v, fs := fs, mem := by simp
          head := Or.inl {
            connect := a.connect, safe := a.safe, modern := a.modern
            close := fun _ => a.close, expects := a.expects, upgrade := a.upgrade
          }
        }⟩
        errorClose := fun h => by rw [a.error] at h; cases h
        due := fun _ => a.due.trans hspec.symm
        waiting := fun _ => hwait
        running := fun h => by rw [a.work] at h; cases h
        finished := fun h => by rw [a.work] at h; cases h
        sent100 := ⟨fun h => (by rw [a.sent100] at h; cases h), fun ⟨c, hx⟩ => absurd hx (hsent 100 c)⟩
        interims := fun s c hx => absurd hx (hsent s c)
      }
    · exact {
        recv := ⟨{
          m := m, v := v, fs := [], mem := by simp
          head := Or.inr {
            empty_fields := rfl, has_error := b.error, waiting := b.work, no_due := b.due
          }
        }⟩
        errorClose := fun _ => b.close
        due := fun h => by have := b.error; rw [h] at this; cases this
        waiting := fun _ => hwait
        running := fun h => by rw [b.work] at h; cases h
        finished := fun h => by rw [b.work] at h; cases h
        sent100 := ⟨fun h => (by rw [b.sent100] at h; cases h), fun ⟨c, hx⟩ => absurd hx (hsent 100 c)⟩
        interims := fun s c hx => absurd hx (hsent s c)
      }
  have hNk : ∀ k < r.pending.val, ∀ m' v' fs',
      ServerEvent.recvRequest (recvCount log) m v fs ≠
        .recvRequest (finalCount log + k) m' v' fs' := by
    intro k hk m' v' fs' he
    simp only [ServerEvent.recvRequest.injEq] at he
    omega
  exact {
    count := by rw [hrc, hfc, hpend']; omega
    first := by rw [hfc, hrr.first, hins.first]; exact L.first
    next := by rw [hrc, hrr.next_number, hins.next, L.next]; omega
    rows := fun k hk => by
      rw [hpend'] at hk
      by_cases e : k = r.pending.val
      · subst e
        refine ⟨info, hnew, ?_⟩
        rw [hfc, show finalCount log + r.pending.val = recvCount log by omega]
        exact hrow
      · obtain ⟨infok, hk0, hokk⟩ := L.rows k (by omega)
        refine ⟨infok, by rw [hold k (by omega)]; exact hk0, ?_⟩
        rw [hfc]
        exact hokk.snoc (fun m' v' fs' he => hNk k (by omega) m' v' fs' he) (by simp) (by simp)
          (by simp) (by simp)
    errors := by
      show p.2.errors.val = cnt p.2.pending.val (errF p.2)
      rw [hpend', cnt_succ_last, hrr.errors, hins.errors, L.errors']
      have h1 : errF p.2 r.pending.val = info.error.isSome := by simp [errF, hnew]
      rw [h1, cnt_congr r.pending.val (errF p.2) (errF r)
        (fun k hk => by simp only [errF, hold k hk])]
    unrepeatable := by
      show p.2.unrepeatable.val = cnt p.2.pending.val (idemF p.2)
      rw [hpend', cnt_succ_last, hrr.unrepeatable, hins.unrepeatable, L.unrepeatable']
      have h1 : idemF p.2 r.pending.val = !info.traits.idempotent := by simp [idemF, hnew]
      rw [h1, cnt_congr r.pending.val (idemF p.2) (idemF r)
        (fun k hk => by simp only [idemF, hold k hk])]
      cases info.traits.idempotent <;> simp
    answered := fun j => by rw [hfc, answered_snoc, L.answered]; simp
    lastClose := fun k hk inf hinf hcl => by
      rw [hpend'] at hk ⊢
      by_cases e : k = r.pending.val
      · subst e
        rw [hnew] at hinf; cases hinf
        exact ⟨by rw [hrr.stop_requests]; exact hcl, rfl⟩
      · rw [hold k (by omega)] at hinf
        have := (L.lastClose k (by omega) inf hinf hcl).1
        rw [hsr] at this; cases this
    lastDue := fun k hk hd => by
      rw [hpend'] at hk ⊢
      by_cases e : k = r.pending.val
      · rw [e]
      · rw [hfc] at hd
        exact absurd (specDue_snoc_mono (fun m' v' fs' he => hNk k (by omega) m' v' fs' he) hd)
          (hnodue k (by omega))
  }

/-- `recvContent` of the newest request, for `content` and `content_end`. -/
theorem content_core {r r' : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (hp : r'.pending = r.pending) (hst : r'.start = r.start) (hf : r'.first = r.first)
    (hn : r'.next_number = r.next_number) (he : r'.errors = r.errors)
    (hu : r'.unrepeatable = r.unrepeatable) (hsr : r'.stop_requests = r.stop_requests)
    (hsp : r'.stop_processing = r.stop_processing)
    (hrows : ∀ k < r.pending.val, k + 1 ≠ r.pending.val → rowAt r' k = rowAt r k)
    (hlast : 0 < r.pending.val → ∃ info info', rowAt r (r.pending.val - 1) = some info ∧
      rowAt r' (r.pending.val - 1) = some info' ∧ SameButDue info info') :
    ServerStepOk ch true safe0 log (.recvContent (recvCount log - 1)) ∧
      RulesInv ch r' (log ++ [.recvContent (recvCount log - 1)]) := by
  obtain ⟨hc, hno, L⟩ := hI.opened hopen
  have hcount := L.count
  refine ⟨stepOk_open hc hno (fun _ _ _ he => by cases he) (fun _ _ _ _ he => by cases he)
    (fun _ he => by cases he) (fun _ he => by cases he) (fun i hd => ?_), ?_⟩
  · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
    right; right; right; left
    congr 1; omega
  have hrc : recvCount (log ++ [.recvContent (recvCount log - 1)]) = recvCount log := by
    rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.recvContent (recvCount log - 1)]) = finalCount log := by
    rw [finalCount_append]; rfl
  refine RulesInv.ofGlobals hI.pos (by rw [hst]; exact hI.start) (by rw [hp]; exact hI.pend)
    (fun _ => ?_) (hI.globals.snoc (by simp) (fun _ _ _ he => by cases he)
      (fun _ he => by cases he) (fun _ he => by cases he)
      (fun j he => by cases he; omega))
    (by rw [hsp, hsr]; exact hI.procReq) (fun h => ?_)
  · refine Live.transfer L hrc hfc hp hf hn he hu (fun h => by rw [hsr]; exact h)
      (fun k hk => ?_) (fun j => by rw [answered_snoc]; simp)
      (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨info0, h0, hok⟩ := L.rows k hk
    by_cases hk1 : k + 1 = r.pending.val
    · have hl1 := hlast (by omega)
      revert hl1
      simp only [forall_exists_index, and_imp]
      intro info info' h1 h2 hs
      have ek : k = r.pending.val - 1 := by omega
      subst ek
      rw [h1] at h0
      cases h0
      have e : recvCount log - 1 = finalCount log + (r.pending.val - 1) := by omega
      exact ⟨info0, info', {
        old_row := h1, new_row := h2, error := hs.error, traits := hs.traits
        close := hs.close, row_ok := by rw [e]; exact hok.content hs
      }⟩
    · exact ⟨info0, info0, {
        old_row := h0, new_row := by rw [hrows k hk hk1]; exact h0
        error := rfl, traits := rfl, close := rfl
        row_ok := hok.snoc (by simp) (by simp) (by simp) (by simp) (by simp; omega)
      }⟩
  · rw [hsp] at h
    exact ⟨fun hx => hc (mem_snoc_ne hx (by simp)), noEnd_snoc_quiet hno (by simp) (by simp)⟩

/-- `recvContent`: content of the request being read, the newest. -/
theorem content_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64)
    (r' : connection.Rules P) (h : connection.Rules.content r n = ok r') :
    ServerStepOk ch true safe0 log (.recvContent (recvCount log - 1)) ∧
      RulesInv ch r' (log ++ [.recvContent (recvCount log - 1)]) := by
  obtain ⟨-, -, L⟩ := hI.opened hopen
  have hcount := L.count
  have hpP := hI.pend
  rcases content_ok r n r' hI.start hI.pend h with ⟨hr, hge⟩ | ⟨info, rows', hcp⟩
  · rw [hr]
    have hp0 : r.pending.val = 0 := by
      by_contra hne
      have := offOf_eq L n (r.pending.val - 1) (by omega) (by rw [hn]; congr 1; omega)
      omega
    exact content_core ch hI hopen hrecv rfl rfl rfl rfl rfl rfl rfl rfl (fun k hk _ => rfl)
      (fun h => by omega)
  · have hoff := hcp.in_range
    have hoe : offOf r n = r.pending.val - 1 :=
      offOf_eq L n _ (by omega) (by rw [hn]; congr 1; omega)
    rw [hcp.state]
    apply content_core ch (r' := { r with rows := rows' }) hI hopen hrecv rfl rfl rfl rfl rfl rfl
      rfl rfl
    · intro k hk hk1
      rw [← hcp.state, hcp.rows_eq k (by omega)]
      simp [show k ≠ offOf r n by omega]
    · intro hpos
      refine ⟨info, { info with expect := { info.expect with continue_due := false } }, ?_⟩
      exact ⟨by rw [← hoe]; exact hcp.row,
        by rw [← hcp.state, hcp.rows_eq _ (by omega)]; simp [hoe],
        { asked := rfl, close := rfl, work := rfl, upgrade := rfl, error := rfl
          traits := rfl, sent100 := rfl, expects := rfl, continue_due := rfl }⟩

/-- `recvContent` at the end of the content of the request being read. -/
theorem content_end_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64)
    (r' : connection.Rules P) (h : connection.Rules.content_end r n = ok r') :
    ServerStepOk ch true safe0 log (.recvContent (recvCount log - 1)) ∧
      RulesInv ch r' (log ++ [.recvContent (recvCount log - 1)]) := by
  obtain ⟨-, -, L⟩ := hI.opened hopen
  have hcount := L.count
  have hpP := hI.pend
  rcases content_end_ok r n r' hI.start hI.pend h with ⟨hr, hge⟩ | ⟨info, rows', hcp⟩
  · rw [hr]
    have hp0 : r.pending.val = 0 := by
      by_contra hne
      have := offOf_eq L n (r.pending.val - 1) (by omega) (by rw [hn]; congr 1; omega)
      omega
    exact content_core ch hI hopen hrecv rfl rfl rfl rfl rfl rfl rfl rfl (fun k hk _ => rfl)
      (fun h => by omega)
  · have hoff := hcp.in_range
    have hoe : offOf r n = r.pending.val - 1 :=
      offOf_eq L n _ (by omega) (by rw [hn]; congr 1; omega)
    rw [hcp.state]
    apply content_core ch (r' := { r with rows := rows' }) hI hopen hrecv rfl rfl rfl rfl rfl rfl
      rfl rfl
    · intro k hk hk1
      rw [← hcp.state, hcp.rows_eq k (by omega)]
      simp [show k ≠ offOf r n by omega]
    · intro hpos
      refine ⟨info, { info with received := true, expect := { info.expect with continue_due := false } }, ?_⟩
      exact ⟨by rw [← hoe]; exact hcp.row,
        by rw [← hcp.state, hcp.rows_eq _ (by omega)]; simp [hoe],
        { asked := rfl, close := rfl, work := rfl, upgrade := rfl, error := rfl
          traits := rfl, sent100 := rfl, expects := rfl, continue_due := rfl }⟩

/-- The content of the request being read cannot be read to its end: no event now. -/
theorem content_failed_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64) (reason : fictionet_engine_http1.Error)
    (status : U16) (r' : connection.Rules P)
    (h : connection.Rules.content_failed r n reason status = ok r') :
    RulesInv ch r' log := by
  obtain ⟨-, -, L⟩ := hI.opened hopen
  have hcount := L.count
  have hpP := hI.pend
  rcases content_failed_ok r n reason status r' hI.start hI.pend h with
    ⟨hr, -⟩ | ⟨info, rows', e', hcf⟩
  · rw [hr]
    exact hI.flags true r.stop_processing (fun _ => rfl) (fun _ => rfl) id
  have hoff := hcf.in_range
  have hoe : offOf r n = r.pending.val - 1 :=
    offOf_eq L n _ (by omega) (by rw [hn]; congr 1; omega)
  have hrowAt := hcf.rows_eq
  rw [hcf.state] at hrowAt ⊢
  refine RulesInv.ofGlobals hI.pos hI.start hI.pend (fun _ => ?_) hI.globals (fun _ => rfl)
    (fun h => hI.open_ h)
  have hr' : ∀ k < r.pending.val, k ≠ offOf r n →
      rowAt { r with rows := rows', errors := e', stop_requests := true } k = rowAt r k := by
    intro k hk hne; rw [hrowAt k (by omega)]; simp [hne]
  have hro : rowAt { r with rows := rows', errors := e', stop_requests := true } (offOf r n) =
      some (failedInfo info reason status) := by
    rw [hrowAt _ (by omega)]; simp
  exact {
    count := L.count
    first := L.first
    next := L.next
    rows := fun k hk => by
      obtain ⟨info0, h0, hok⟩ := L.rows k hk
      by_cases e : k = offOf r n
      · subst e
        rw [hcf.row] at h0; cases h0
        exact ⟨_, hro, hok.failed reason status⟩
      · exact ⟨info0, by rw [hr' k hk e]; exact h0, hok⟩
    errors := by
      show e'.val = cnt r.pending.val (errF _)
      have hu := cnt_update r.pending.val (errF r)
        (errF { r with rows := rows', errors := e', stop_requests := true }) (offOf r n) hoff
        (fun k hk hne => by simp only [errF, hr' k hk hne])
      have h1 : errF r (offOf r n) = info.error.isSome := by simp [errF, hcf.row]
      have h2 : errF { r with rows := rows', errors := e', stop_requests := true } (offOf r n) =
          true := by
        simp only [errF, hro]; unfold failedInfo; split <;> simp_all [Option.isSome_iff_ne_none]
      rw [h1, h2, ← L.errors'] at hu
      rw [hcf.errors_eq]
      cases hh : info.error <;> simp [hh] at hu ⊢ <;> omega
    unrepeatable := by
      show r.unrepeatable.val = cnt r.pending.val (idemF _)
      rw [L.unrepeatable']
      apply cnt_congr
      intro k hk
      by_cases e : k = offOf r n
      · subst e; simp [idemF, hcf.row, hro, failedInfo]
      · simp only [idemF, hr' k hk e]
    answered := L.answered
    lastClose := fun k hk inf hinf hc => by
      refine ⟨rfl, ?_⟩
      show k + 1 = r.pending.val
      by_cases e : k = offOf r n
      · omega
      · rw [hr' k hk e] at hinf
        exact (L.lastClose k hk inf hinf hc).2
    lastDue := L.lastDue
  }

/-- Reading stops: no event. -/
theorem end_requests_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.end_requests r = ok r') : RulesInv ch r' log := by
  rw [rules_end_requests_eq] at h
  have h := ok_eq_ok.mp h
  subst h
  exact hI.flags true r.stop_processing (fun _ => rfl) (fun _ => rfl) id

/-- Postcondition of `process_spec` and `processed_spec` when admitted. -/
structure WorkStepPost (ch : Choices) (r' : connection.Rules P) (log : List ServerEvent)
    (n : U64) (ev : Nat → ServerEvent) (k : Nat) : Prop where
  mod_eq : k % 2 ^ 64 = n.val
  ge_final : finalCount log ≤ k
  lt_recv : k < recvCount log
  step_ok : ServerStepOk ch true safe0 log (ev k)
  inv : RulesInv ch r' (log ++ [ev k])

/-- `process`: the server starts on request `n`. -/
theorem process_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (n : U64) (p : Bool × connection.Rules P)
    (h : connection.Rules.process r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
      (p.1 = true ∧ ∃ k, WorkStepPost ch p.2 log n ServerEvent.process k) := by
  rcases process_ok r n p hI.start hI.pend h with ⟨h1, h2⟩ | ⟨h1, info, rows', hpp⟩
  · exact Or.inl ⟨h1, h2⟩
  right
  obtain ⟨hc, hno, L⟩ := hI.opened hpp.was_open
  have hcount := L.count
  have hpP := hI.pend
  have hoff := hpp.in_range
  obtain ⟨info0, h0, hok⟩ := L.rows _ hoff
  rw [hpp.row] at h0
  cases h0
  refine ⟨h1, finalCount log + offOf r n, {
    mod_eq := offOf_num L n
    ge_final := by omega
    lt_recv := by omega
    step_ok := ?_
    inv := ?_
  }⟩
  · refine stepOk_open hc hno (fun _ _ _ he => by cases he) (fun _ _ _ _ he => by cases he)
      (fun i he => ?_) (fun _ he => by cases he) (fun i hd => ?_)
    · cases he
      obtain ⟨hrecv⟩ := hok.recv
      refine {
        received := ⟨hrecv.m, hrecv.v, hrecv.fs, hrecv.mem⟩
        not_started := (hok.waiting hpp.waiting).1
        unanswered := fun ha => by have := (L.answered _).mp ha; omega
        no_earlier_close := fun j hj hcl => ?_
        safe_concurrent := fun j hpj k' m' hk' hmeth => ?_
      }
      · by_cases hjF : j < finalCount log
        · obtain ⟨s, c, hs, hfin⟩ := (L.answered j).mpr hjF
          exact hno j s c hs (by simp [ServerEvent.closesAfter, hfin, hcl])
        · revert hcl
          unfold ServerEvent.reqCloses
          simp only [forall_exists_index, and_imp]
          intro mj vj fsj hmj hclj
          obtain ⟨infoj, hj0, hokj⟩ := L.rows (j - finalCount log) (by omega)
          have e : finalCount log + (j - finalCount log) = j := by omega
          rw [e] at hokj
          obtain ⟨hrecvj⟩ := hokj.recv
          obtain ⟨rfl, rfl, rfl⟩ := hI.unique j _ _ _ _ _ _ hmj hrecvj.mem
          have hclose : infoj.close = true := by
            cases herrj : infoj.error with
            | none => exact ((hrecvj.head.left_of_none herrj).close herrj).mpr (closeRequired_of_close hclj)
            | some _ => exact hokj.errorClose (by simp [herrj])
          have := (L.lastClose _ (by omega) infoj hj0 hclose).2
          omega
      · obtain ⟨hpj1, hpj2, hpj3⟩ := hpj
        have hjr := hI.procRecv j hpj1
        obtain ⟨hge, hlt⟩ := pending_of L hjr hpj3
        obtain ⟨infoj, hj0, hokj⟩ := L.rows _ hlt
        have e : finalCount log + (j - finalCount log) = j := by omega
        rw [e] at hokj
        have hrun : infoj.work = .Running := by
          cases hwj : infoj.work
          · exact absurd hpj1 (hokj.waiting hwj).1
          · rfl
          · exact absurd (hokj.finished hwj).2 hpj2
        obtain ⟨hsj, hsi⟩ := hpp.safe_concurrent _ hlt infoj hj0 hrun
        obtain ⟨vx, fsx, hmx⟩ := hmeth
        rcases hk' with rfl | rfl
        · obtain ⟨hrecvj⟩ := hokj.recv
          obtain ⟨hm_eq, -, -⟩ := hI.unique _ _ _ _ _ _ _ hmx hrecvj.mem
          rcases hrecvj.head with hacc | href
          · have e2 : safeMethodKnown safe0 m' = infoj.traits.safe := by rw [hm_eq]; exact hacc.safe.symm
            rw [e2]; exact hsj
          · have hw2 := href.waiting; rw [hw2] at hrun; cases hrun
        · obtain ⟨hm_eq, -, -⟩ := hI.unique _ _ _ _ _ _ _ hmx hrecv.mem
          have e2 : safeMethodKnown safe0 m' = info.traits.safe := by
            rw [hm_eq]; exact (hrecv.head.left_of_none hpp.no_error).safe.symm
          rw [e2]; exact hsi
    · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
      right; left; congr 1; omega
  · have hrowAt := hpp.rows_eq
    rw [hpp.state] at hrowAt ⊢
    have hrc : recvCount (log ++ [.process (finalCount log + offOf r n)]) = recvCount log := by
      rw [recvCount_append]; rfl
    have hfc : finalCount (log ++ [.process (finalCount log + offOf r n)]) = finalCount log := by
      rw [finalCount_append]; rfl
    refine RulesInv.ofGlobals hI.pos hI.start hI.pend (fun _ => ?_)
      (hI.globals.snoc (by simp) (fun _ _ _ he => by cases he)
        (fun j he => by cases he; omega) (fun _ he => by cases he)
        (fun _ he => by cases he))
      hI.procReq (fun _ => ⟨fun hx => hc (mem_snoc_ne hx (by simp)),
        noEnd_snoc_quiet hno (by simp) (by simp)⟩)
    refine Live.transfer L hrc hfc rfl rfl rfl rfl rfl id (fun k hk => ?_)
      (fun j => by rw [answered_snoc]; simp) (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨infok, hk0, hokk⟩ := L.rows k hk
    by_cases e : k = offOf r n
    · subst e
      rw [hpp.row] at hk0; cases hk0
      exact ⟨info, { info with work := .Running }, {
        old_row := hpp.row, new_row := by rw [hrowAt _ (by omega)]; simp
        error := rfl, traits := rfl, close := rfl
        row_ok := hokk.started hpp.waiting hpp.no_error
      }⟩
    · exact ⟨infok, infok, {
        old_row := hk0, new_row := by rw [hrowAt _ (by omega)]; simp [e]; exact hk0
        error := rfl, traits := rfl, close := rfl
        row_ok := hokk.snoc (by simp) (by simp; omega) (by simp) (by simp) (by simp)
      }⟩

/-- `finishProcessing`: the server finished processing request `n`. -/
theorem processed_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (n : U64) (p : Bool × connection.Rules P)
    (h : connection.Rules.processed r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
      (p.1 = true ∧ ∃ k, WorkStepPost ch p.2 log n ServerEvent.finishProcessing k) := by
  rcases processed_ok r n p hI.start hI.pend h with ⟨h1, h2⟩ | ⟨h1, info, rows', hpp⟩
  · exact Or.inl ⟨h1, h2⟩
  right
  obtain ⟨hc, hno, L⟩ := hI.opened hpp.was_open
  have hcount := L.count
  have hpP := hI.pend
  have hoff := hpp.in_range
  obtain ⟨info0, h0, hok⟩ := L.rows _ hoff
  rw [hpp.row] at h0
  cases h0
  refine ⟨h1, finalCount log + offOf r n, {
    mod_eq := offOf_num L n
    ge_final := by omega
    lt_recv := by omega
    step_ok := ?_
    inv := ?_
  }⟩
  · refine stepOk_open hc hno (fun _ _ _ he => by cases he) (fun _ _ _ _ he => by cases he)
      (fun _ he => by cases he) (fun i he => ?_) (fun i hd => ?_)
    · cases he
      exact hok.running hpp.running
    · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
      right; right; left; congr 1; omega
  · have hrowAt := hpp.rows_eq
    rw [hpp.state] at hrowAt ⊢
    have hrc : recvCount (log ++ [.finishProcessing (finalCount log + offOf r n)]) =
        recvCount log := by
      rw [recvCount_append]; rfl
    have hfc : finalCount (log ++ [.finishProcessing (finalCount log + offOf r n)]) =
        finalCount log := by
      rw [finalCount_append]; rfl
    refine RulesInv.ofGlobals hI.pos hI.start hI.pend (fun _ => ?_)
      (hI.globals.snoc (by simp) (fun _ _ _ he => by cases he)
        (fun _ he => by cases he) (fun j he => by cases he; exact (hok.running hpp.running).1)
        (fun _ he => by cases he))
      hI.procReq (fun _ => ⟨fun hx => hc (mem_snoc_ne hx (by simp)),
        noEnd_snoc_quiet hno (by simp) (by simp)⟩)
    refine Live.transfer L hrc hfc rfl rfl rfl rfl rfl id (fun k hk => ?_)
      (fun j => by rw [answered_snoc]; simp) (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨infok, hk0, hokk⟩ := L.rows k hk
    by_cases e : k = offOf r n
    · subst e
      rw [hpp.row] at hk0; cases hk0
      exact ⟨info, { info with work := .Finished }, {
        old_row := hpp.row, new_row := by rw [hrowAt _ (by omega)]; simp
        error := rfl, traits := rfl, close := rfl
        row_ok := hokk.done hpp.running
      }⟩
    · exact ⟨infok, infok, {
        old_row := hk0, new_row := by rw [hrowAt _ (by omega)]; simp [e]; exact hk0
        error := rfl, traits := rfl, close := rfl
        row_ok := hokk.snoc (by simp) (by simp) (by simp; omega) (by simp) (by simp)
      }⟩

end Http1EngineRules
