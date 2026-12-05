import Http1Engine.Lemmas.Rules.ServerReceive

/-! # Server rule state transitions: responses, switches, and closure

`interim_spec`, `final_core`, `final_spec`, `error_spec`, `switch_inv`,
`upgrade_spec`, `tunnel_spec`, `half_close_spec`, `close_spec`, `close_event`,
`peer_event`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {P : Usize} (ch : Choices)

/-- `sendResponse` of an interim response (not 101) to the oldest request, after
`interim_allowed`. -/
theorem interim_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (closes : Bool)
    (hallowed : connection.Rules.interim_allowed r closes = ok true)
    (s : U16) (h1xx : isInformational s.val = true) (h101 : s.val ≠ 101)
    (hfirst : s.val ≠ 100 → ∀ info, rowAt r 0 = some info → info.expect.continue_due = false)
    (r' : connection.Rules P) (h : connection.Rules.interim_sent r s closes = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val closes) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val closes]) := by
  obtain ⟨info, hold, hmod, -⟩ := interim_allowed_ok r closes hallowed
  have hsp := hold.open_
  have hrow0 := hold.row
  have hpn := hold.pend
  have hst := hold.start
  have herr := hold.error
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨hrecv⟩ := hok.recv
  have hleft := hrecv.head.left_of_none herr
  refine ⟨stepOk_open hc hno (fun i s' c he => ?_) (fun _ _ _ _ he => by cases he)
    (fun _ he => by cases he) (fun _ he => by cases he) (fun i hd => ?_), ?_⟩
  · cases he
    exact {
      received := ⟨hrecv.m, hrecv.v, hrecv.fs, hrecv.mem⟩
      unanswered := fun ha => by have := (L.answered _).mp ha; omega
      earlier_answered := fun j hj => (L.answered j).mpr hj
      modern_interim := fun _ m v fs hm => by
        obtain ⟨-, rfl, -⟩ := hI.unique _ _ _ _ _ _ _ hm hrecv.mem
        exact atLeast11_ne_http10 (by rw [← hleft.modern]; exact hmod)
      upgrade_100 := fun h => absurd h h101
    }
  · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
    subst hi
    left
    by_cases h100 : s.val = 100
    · exact ⟨s.val, closes, rfl, Or.inl h100⟩
    · exfalso
      have hcd := hfirst h100 info hrow0
      have := (hok.due herr).mpr (continueDue_specDue hd)
      rw [hcd] at this; cases this
  have hrc : recvCount (log ++ [.sendResponse (finalCount log) s.val closes]) = recvCount log := by
    rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.sendResponse (finalCount log) s.val closes]) =
      finalCount log := by
    rw [finalCount_append, finalCount_interim h1xx]; rfl
  have hg := hI.globals.snoc (log := log) (e := .sendResponse (finalCount log) s.val closes)
    (by simp) (fun j _ _ he => by cases he; omega) (fun _ he => by cases he)
    (fun _ he => by cases he) (fun _ he => by cases he)
  have hans : ∀ j, ServerEvent.answered (log ++ [.sendResponse (finalCount log) s.val closes]) j ↔
      ServerEvent.answered log j := by
    intro j; rw [answered_snoc]
    constructor
    · rintro (h | ⟨s', c', hh, hi⟩)
      · exact h
      · simp only [ServerEvent.sendResponse.injEq] at hh; rw [← hh.2.1, h1xx] at hi; cases hi
    · exact Or.inl
  have hopen : ∀ (r'' : connection.Rules P), r''.stop_processing = (r.stop_processing || closes) →
      r''.stop_processing = false →
      ServerEvent.close ∉ log ++ [.sendResponse (finalCount log) s.val closes] ∧
      NoEnd ch (log ++ [.sendResponse (finalCount log) s.val closes]) := by
    intro r'' e1 e2
    rw [e1, hsp] at e2
    simp only [Bool.false_or] at e2
    subst e2
    refine ⟨fun hx => hc (mem_snoc_ne hx (by simp)), noEnd_snoc hno ?_ (fun _ _ _ _ _ _ _ => by simp)⟩
    intro i s' c he
    simp only [ServerEvent.sendResponse.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rintro (hcl | hsw)
    · rcases hcl with hcl | ⟨hi, -⟩
      · cases hcl
      · rw [h1xx] at hi; cases hi
    · rcases hsw with hsw | ⟨hsw, -⟩
      · exact h101 hsw
      · rw [informational_not_successful h1xx] at hsw; cases hsw
  rcases interim_sent_ok r s closes r' hst (by omega) h with
    ⟨h100, hr'⟩ | ⟨h100, info1, rows', hi100⟩
  · subst hr'
    refine RulesInv.ofGlobals hI.pos hst hpP (fun _ => ?_) hg
      (fun hs => by simp only [hsp, Bool.false_or] at hs; simp [hs])
      (hopen _ rfl)
    refine Live.transfer L hrc hfc rfl rfl rfl rfl rfl (fun h => by simp [h]) (fun k hk => ?_)
      hans (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨infok, hk0, hokk⟩ := L.rows k hk
    refine ⟨infok, infok, {
      old_row := hk0, new_row := hk0, error := rfl, traits := rfl,
      close := rfl, row_ok := ?_
    }⟩
    by_cases e : k = 0
    · subst e
      rw [Nat.add_zero] at hokk ⊢
      exact hokk.interim h1xx h101 h100
    · exact hokk.snoc (by simp) (by simp) (by simp) (by simp; omega) (by simp)
  · have hrowAt := hi100.rows_eq
    have hrow1 := hi100.row
    rw [hi100.state] at hrowAt ⊢
    rw [hrow0] at hrow1
    cases hrow1
    refine RulesInv.ofGlobals hI.pos hst hpP (fun _ => ?_) hg
      (fun hs => by simp only [hsp, Bool.false_or] at hs; simp [hs])
      (hopen _ rfl)
    refine Live.transfer L hrc hfc rfl rfl rfl rfl rfl (fun h => by simp [h]) (fun k hk => ?_)
      hans (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨infok, hk0, hokk⟩ := L.rows k hk
    by_cases e : k = 0
    · subst e
      rw [hrow0] at hk0
      cases hk0
      rw [Nat.add_zero] at hokk
      refine ⟨info, { info with expect := { info.expect with sent100 := true, continue_due := false } }, {
        old_row := hrow0, new_row := by rw [hrowAt 0 (by omega)]; simp
        error := rfl, traits := rfl, close := rfl, row_ok := ?_
      }⟩
      rw [Nat.add_zero, h100]
      exact hokk.continue
    · exact ⟨infok, infok, {
        old_row := hk0, new_row := by rw [hrowAt k (by omega)]; simp [e]; exact hk0
        error := rfl, traits := rfl, close := rfl
        row_ok := hokk.snoc (by simp) (by simp) (by simp) (by simp; omega) (by simp)
      }⟩

/-- A final response to the oldest request, for `final_sent` after
`final_allowed` and for an error response: the oldest row leaves. -/
theorem final_core {r r' : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hsp : r.stop_processing = false) {info : connection.Info}
    (hrow0 : rowAt r 0 = some info) (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (s : Nat) (cl : Bool) (hfinal : isInformational s = false)
    (h : connection.Rules.final_sent r cl = ok r')
    (hend : cl = false →
      ¬ (ServerEvent.closesAfter ch (log ++ [.sendResponse (finalCount log) s cl])
          (finalCount log) s cl ∨
        ServerEvent.switchesAt (log ++ [.sendResponse (finalCount log) s cl]) (finalCount log) s)) :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s cl) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s cl]) := by
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  refine ⟨stepOk_open hc hno (fun i s' c he => ?_) (fun _ _ _ _ he => by cases he)
    (fun _ he => by cases he) (fun _ he => by cases he) (fun i hd => ?_), ?_⟩
  · cases he
    obtain ⟨hrecv⟩ := hok.recv
    exact {
      received := ⟨hrecv.m, hrecv.v, hrecv.fs, hrecv.mem⟩
      unanswered := fun ha => by have := (L.answered _).mp ha; omega
      earlier_answered := fun j hj => (L.answered j).mpr hj
      modern_interim := fun hi => by rw [hfinal] at hi; cases hi
      upgrade_100 := fun h101 => by rw [h101] at hfinal; cases hfinal
    }
  · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
    subst hi
    exact Or.inl ⟨s, cl, rfl, Or.inr hfinal⟩
  obtain ⟨r1, hrm, hr'⟩ := final_sent_ok r cl r' h
  rcases remove_oldest_ok r r1 hrm with ⟨-, hn | hn⟩ | ⟨info1, hR⟩
  · omega
  · omega
  have e1 : info = info1 := by have := hR.row; rw [hrow0] at this; exact Option.some.inj this
  subst e1
  subst hr'
  have hrc : recvCount (log ++ [.sendResponse (finalCount log) s cl]) = recvCount log := by
    rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.sendResponse (finalCount log) s cl]) = finalCount log + 1 := by
    rw [finalCount_append, finalCount_final hfinal]
  have hrow' : ∀ k, rowAt {
      r1 with
      stop_requests := r1.stop_requests || cl
      stop_processing := r1.stop_processing || cl
    } k = rowAt r (k + 1) :=
    fun k => rowAt_removed hR k
  refine RulesInv.ofGlobals hI.pos (by rw [show _ = _ from hR.start]; exact Nat.mod_lt _ hI.pos)
    (by show r1.pending.val ≤ P.val; rw [hR.pending]; omega) (fun _ => ?_)
    (hI.globals.snoc (by simp) (fun j _ _ he => by cases he; omega) (fun _ he => by cases he)
      (fun _ he => by cases he) (fun _ he => by cases he))
    (fun hs => by
      show (r1.stop_requests || cl) = true
      have : (r1.stop_processing || cl) = true := hs
      rw [hR.stopProc, hsp, Bool.false_or] at this
      simp [this])
    (fun hs => by
      have : (r1.stop_processing || cl) = false := hs
      rw [hR.stopProc, hsp, Bool.false_or] at this
      exact ⟨fun hx => hc (mem_snoc_ne hx (by simp)),
        noEnd_snoc hno (fun i s' c he => by
          simp only [ServerEvent.sendResponse.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact hend this) (fun _ _ _ _ _ _ _ => by simp)⟩)
  have hpend' : r1.pending.val = r.pending.val - 1 := hR.pending
  exact {
    count := by show recvCount _ = finalCount _ + r1.pending.val; rw [hrc, hfc, hpend']; omega
    first := by show r1.first.val = _; rw [hR.first, hfc, L.first]; omega
    next := by show r1.next_number.val = _; rw [hR.next, hrc]; exact L.next
    rows := fun k hk => by
      change k < r1.pending.val at hk
      obtain ⟨infok, hk0, hokk⟩ := L.rows (k + 1) (by omega)
      refine ⟨infok, by rw [hrow']; exact hk0, ?_⟩
      rw [hfc, show finalCount log + 1 + k = finalCount log + (k + 1) by omega]
      exact hokk.snoc (by simp) (by simp) (by simp) (by simp) (by simp)
    errors := by
      show r1.errors.val = cnt r1.pending.val (errF _)
      have hsplit := cnt_succ_first (r.pending.val - 1) (errF r)
      rw [show r.pending.val - 1 + 1 = r.pending.val by omega, ← L.errors'] at hsplit
      have h0 : errF r 0 = info.error.isSome := by simp [errF, hrow0]
      rw [h0] at hsplit
      rw [hR.errors, hpend']
      have hc : cnt (r.pending.val - 1) (errF {
            r1 with
            stop_requests := r1.stop_requests || cl
            stop_processing := r1.stop_processing || cl
          }) =
          cnt (r.pending.val - 1) (fun k => errF r (k + 1)) :=
        cnt_congr _ _ _ (fun k _ => by simp only [errF, hrow'])
      rw [hc]
      cases hh : info.error.isSome <;> simp [hh] at hsplit ⊢ <;> (try split_ifs) <;> omega
    unrepeatable := by
      show r1.unrepeatable.val = cnt r1.pending.val (idemF _)
      have hsplit := cnt_succ_first (r.pending.val - 1) (idemF r)
      rw [show r.pending.val - 1 + 1 = r.pending.val by omega, ← L.unrepeatable'] at hsplit
      have h0 : idemF r 0 = !info.traits.idempotent := by simp [idemF, hrow0]
      rw [h0] at hsplit
      rw [hR.unrepeatable, hpend']
      have hc : cnt (r.pending.val - 1) (idemF {
            r1 with
            stop_requests := r1.stop_requests || cl
            stop_processing := r1.stop_processing || cl
          }) =
          cnt (r.pending.val - 1) (fun k => idemF r (k + 1)) :=
        cnt_congr _ _ _ (fun k _ => by simp only [idemF, hrow'])
      rw [hc]
      cases hh : info.traits.idempotent <;> simp [hh] at hsplit ⊢ <;> (try split_ifs) <;> omega
    answered := fun j => by
      rw [answered_snoc, hfc, L.answered]
      constructor
      · rintro (h | ⟨s', c', hh, -⟩)
        · omega
        · simp only [ServerEvent.sendResponse.injEq] at hh; omega
      · intro hj
        by_cases e : j < finalCount log
        · exact Or.inl e
        · exact Or.inr ⟨s, cl, by simp; omega, hfinal⟩
    lastClose := fun k hk inf hinf hcl => by
      change k < r1.pending.val at hk
      rw [hrow'] at hinf
      obtain ⟨a, b⟩ := L.lastClose (k + 1) (by omega) inf hinf hcl
      refine ⟨by show (r1.stop_requests || cl) = true; rw [hR.stopReq, a]; rfl, ?_⟩
      show k + 1 = r1.pending.val
      omega
    lastDue := fun k hk hd => by
      change k < r1.pending.val at hk
      show k + 1 = r1.pending.val
      rw [hfc, show finalCount log + 1 + k = finalCount log + (k + 1) by omega] at hd
      have := L.lastDue (k + 1) (by omega) (specDue_snoc_mono (by simp) hd)
      omega
  }

/-- `sendResponse` of a final response to the oldest request, after `final_allowed`. -/
theorem final_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (cl : Bool)
    (hallowed : connection.Rules.final_allowed r cl = ok true)
    (s : U16) (hfinal : isInformational s.val = false)
    (htunnel : ∀ info, rowAt r 0 = some info →
      info.asked = fictionet_proto_http1.http1.head.Asked.Connect → isSuccessful s.val = false)
    (hclose : ∀ info, rowAt r 0 = some info → info.close = true → cl = true)
    (r' : connection.Rules P) (h : connection.Rules.final_sent r cl = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val cl) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val cl]) := by
  obtain ⟨info, hold, -⟩ := final_allowed_ok r cl hallowed
  have hsp := hold.open_
  have hrow0 := hold.row
  have hpn := hold.pend
  have hst := hold.start
  have herr := hold.error
  obtain ⟨-, -, L⟩ := hI.opened hsp
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨hrecv⟩ := hok.recv
  have hleft := hrecv.head.left_of_none herr
  refine final_core ch hI hsp hrow0 hpn hst s.val cl hfinal h (fun hcl => ?_)
  subst hcl
  have hnc : info.close = false := by
    cases e : info.close
    · rfl
    · exact absurd (hclose info hrow0 e) (by simp)
  rintro (hca | hsw)
  · rcases hca with hca | ⟨-, hca⟩
    · cases hca
    · rcases hca with hcl_req | hcl_req
      · revert hcl_req
        simp only [ServerEvent.reqCloses, forall_exists_index, and_imp]
        intro m v fs hm hcl
        obtain ⟨-, rfl, rfl⟩ := hI.unique _ _ _ _ _ _ _ (mem_snoc_ne hm (by simp)) hrecv.mem
        have := (hleft.close herr).mpr (closeRequired_of_close hcl)
        rw [hnc] at this; cases this
      · revert hcl_req
        simp only [ServerEvent.reqMustClose, forall_exists_index, and_imp]
        intro m v fs hm hcl
        obtain ⟨-, rfl, rfl⟩ := hI.unique _ _ _ _ _ _ _ (mem_snoc_ne hm (by simp)) hrecv.mem
        have := (hleft.close herr).mpr hcl
        rw [hnc] at this; cases this
  · rcases hsw with h101 | ⟨hsucc, v, fs, hm⟩
    · rw [h101] at hfinal; cases hfinal
    · obtain ⟨hm_eq, -, -⟩ := hI.unique _ _ _ _ _ _ _ (mem_snoc_ne hm (by simp)) hrecv.mem
      have := htunnel info hrow0 (hleft.connect.mpr hm_eq.symm)
      rw [hsucc] at this; cases this

/-- `sendResponse` of the error response the oldest request is owed, with "close". -/
theorem error_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false)
    (reason : fictionet_engine_http1.Error) (s : U16)
    (herr : ∃ info, rowAt r 0 = some info ∧ info.error = some (reason, s))
    (hpend : 0 < r.pending.val) (hfinal : isInformational s.val = false)
    (r' : connection.Rules P) (h : connection.Rules.final_sent r true = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val true) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val true]) := by
  obtain ⟨info, hrow0, herr⟩ := herr
  exact final_core ch hI hopen hrow0 (by omega) hI.start s.val true hfinal h
    (fun h => by cases h)

/-- The state after a response that ends HTTP/1.1 on the connection and the
close after it. -/
theorem switch_inv {r r' : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (hF : finalCount log < recvCount log) (h : connection.Rules.switched r = ok r')
    (s : Nat) (c : Bool) :
    RulesInv ch r' (log ++ [.sendResponse (finalCount log) s c, .close]) := by
  obtain ⟨r1, hrm, rfl⟩ := switched_ok r r' h
  rcases remove_oldest_ok r r1 hrm with ⟨-, hn | hn⟩ | ⟨info1, hR⟩
  · omega
  · omega
  have hg := (hI.globals.snoc (log := log) (e := .sendResponse (finalCount log) s c) (by simp)
    (fun j _ _ he => by cases he; omega) (fun _ he => by cases he)
    (fun _ he => by cases he) (fun _ he => by cases he)).snoc (e := .close) (by simp)
    (fun _ _ _ he => by cases he) (fun _ he => by cases he) (fun _ he => by cases he)
    (fun _ he => by cases he)
  rw [List.append_assoc] at hg
  have hpP := hI.pend
  exact RulesInv.ofGlobals hI.pos (by show r1.start.val < P.val; rw [hR.start]; exact Nat.mod_lt _ hI.pos)
    (by show r1.pending.val ≤ P.val; rw [hR.pending]; omega) (fun hc => absurd (by simp) hc) hg
    (fun _ => rfl) (fun h => by cases h)

/-- A 101 to the oldest request, after `upgrade_allowed`, then `close`. -/
theorem upgrade_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hallowed : connection.Rules.upgrade_allowed r = ok true)
    (r' : connection.Rules P) (h : connection.Rules.switched r = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) 101 false) ∧
      ServerStepOk ch true safe0 (log ++ [.sendResponse (finalCount log) 101 false]) .close ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) 101 false, .close]) := by
  obtain ⟨info, hup⟩ := upgrade_allowed_ok r hallowed
  have hsp := hup.oldest.open_
  have hrow0 := hup.oldest.row
  have hpn := hup.oldest.pend
  have hst := hup.oldest.start
  have herr := hup.oldest.error
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨hrecv⟩ := hok.recv
  have hleft := hrecv.head.left_of_none herr
  have h100 : hasExpect100 hrecv.fs → ∃ c, ServerEvent.sendResponse (finalCount log) 100 c ∈ log :=
    fun hx => hok.sent100.mp (hup.sent100 (hleft.expects.mpr hx))
  refine ⟨stepOk_open hc hno (fun i s' c he => ?_) (fun _ _ _ _ he => by cases he)
    (fun _ he => by cases he) (fun _ he => by cases he) (fun i hd => ?_), close_step ?_,
    switch_inv ch hI hpn hst (by omega) h 101 false⟩
  · cases he
    exact {
      received := ⟨hrecv.m, hrecv.v, hrecv.fs, hrecv.mem⟩
      unanswered := fun ha => by have := (L.answered _).mp ha; omega
      earlier_answered := fun j hj => (L.answered j).mpr hj
      modern_interim := fun _ m v fs hm => by
        obtain ⟨-, rfl, -⟩ := hI.unique _ _ _ _ _ _ _ hm hrecv.mem
        exact atLeast11_ne_http10 (by rw [← hleft.modern]; exact hup.modern)
      upgrade_100 := fun _ m v fs hm _ hx => by
        obtain ⟨-, -, rfl⟩ := hI.unique _ _ _ _ _ _ _ hm hrecv.mem
        exact h100 hx
    }
  · obtain ⟨hi, -⟩ := continueDue_oldest hI L hd
    subst hi
    exfalso
    have hv := ContinueDueView.of_continueDue hd
    obtain ⟨hdv⟩ := hv.due
    obtain ⟨-, -, hfs_eq⟩ := hI.unique _ _ _ _ _ _ _ hdv.mem hrecv.mem
    obtain ⟨c, hc100⟩ := h100 (hfs_eq ▸ hdv.expects)
    exact hdv.no_100 c hc100
  · intro hx
    exact hc (mem_snoc_ne hx (by simp))

set_option linter.unusedVariables false in
/-- A 2xx to the oldest request, a CONNECT, after `tunnel_allowed`, then `close`. -/
theorem tunnel_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hallowed : connection.Rules.tunnel_allowed r = ok true)
    (hconnect : ∀ info, rowAt r 0 = some info →
      info.asked = fictionet_proto_http1.http1.head.Asked.Connect)
    (s : U16) (h2xx : isSuccessful s.val = true)
    (r' : connection.Rules P) (h : connection.Rules.switched r = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val false) ∧
      ServerStepOk ch true safe0 (log ++ [.sendResponse (finalCount log) s.val false]) .close ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val false, .close]) := by
  obtain ⟨info, hold, -⟩ := tunnel_allowed_ok r hallowed
  have hsp := hold.open_
  have hrow0 := hold.row
  have hpn := hold.pend
  have hst := hold.start
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  have hfin := successful_not_informational h2xx
  refine ⟨stepOk_open hc hno (fun i s' c he => ?_) (fun _ _ _ _ he => by cases he)
    (fun _ he => by cases he) (fun _ he => by cases he) (fun i hd => ?_), close_step ?_,
    switch_inv ch hI hpn hst (by omega) h s.val false⟩
  · cases he
    obtain ⟨hrecv⟩ := hok.recv
    exact {
      received := ⟨hrecv.m, hrecv.v, hrecv.fs, hrecv.mem⟩
      unanswered := fun ha => by have := (L.answered _).mp ha; omega
      earlier_answered := fun j hj => (L.answered j).mpr hj
      modern_interim := fun hi => by rw [hfin] at hi; cases hi
      upgrade_100 := fun h101 => by rw [h101] at hfin; cases hfin
    }
  · obtain ⟨hi, -⟩ := continueDue_oldest hI L hd
    subst hi
    exact Or.inl ⟨s.val, false, rfl, Or.inr hfin⟩
  · intro hx
    exact hc (mem_snoc_ne hx (by simp))

/-- The server half-closes, or HTTP ends: no event. -/
theorem half_close_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.half_close r = ok r') : RulesInv ch r' log := by
  rw [rules_half_close_eq] at h
  have h := ok_eq_ok.mp h
  subst h
  exact hI.flags true true (fun _ => rfl) (fun _ => rfl) (fun h => by cases h)

theorem close_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.close r = ok r') : RulesInv ch r' log := by
  rw [rules_close_eq] at h
  have h := ok_eq_ok.mp h
  subst h
  exact hI.flags true true (fun _ => rfl) (fun _ => rfl) (fun h => by cases h)

/-- The `close` event, when the stream is told to finish or close. -/
theorem close_event {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hstop : r.stop_processing = true)
    (hnot : ServerEvent.close ∉ log) :
    ServerStepOk ch true safe0 log .close ∧ RulesInv ch r (log ++ [.close]) := by
  refine ⟨close_step hnot, ?_⟩
  have hrc : recvCount (log ++ [.close]) = recvCount log := by rw [recvCount_append]; rfl
  exact {
    pos := hI.pos
    start := hI.start
    pend := hI.pend
    live := fun hc => absurd (by simp) hc
    recvLt := fun j m v fs hm => by rw [hrc]; exact hI.recvLt j m v fs (mem_snoc_ne hm (by simp))
    unique := fun j m v fs m' v' fs' h1 h2 =>
      hI.unique j m v fs m' v' fs' (mem_snoc_ne h1 (by simp)) (mem_snoc_ne h2 (by simp))
    sentRecv := fun j s c hm => by rw [hrc]; exact hI.sentRecv j s c (mem_snoc_ne hm (by simp))
    procRecv := fun j hm => by rw [hrc]; exact hI.procRecv j (mem_snoc_ne hm (by simp))
    finishProc := fun j hm => List.mem_append_left _ (hI.finishProc j (mem_snoc_ne hm (by simp)))
    contentRecv := fun j hm => by rw [hrc]; exact hI.contentRecv j (mem_snoc_ne hm (by simp))
    procReq := hI.procReq
    open_ := fun hs => by rw [hstop] at hs; cases hs
  }

/-- The `peerClosed` event: the client closed the connection, or it failed. -/
theorem peer_event {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log)
    (honce : ServerEvent.close ∈ log → ServerEvent.peerClosed ∉ log)
    (hnoswitch : ¬ ∃ i s c, ServerEvent.sendResponse i s c ∈ log ∧ ServerEvent.switchesAt log i s) :
    ServerStepOk ch true safe0 log .peerClosed ∧ RulesInv ch r (log ++ [.peerClosed]) := by
  refine ⟨ServerStepSpec.to_stepOk {
    after_close := fun h => ⟨rfl, honce h⟩
    after_switch := fun h => absurd h hnoswitch
    on_send := fun _ _ _ he => by cases he
    on_recv := fun _ _ _ _ he => by cases he
    on_process := fun _ he => by cases he
    on_finish := fun _ he => by cases he
    after_closeDue := fun _ => Or.inr rfl
    after_continueDue := fun _ _ => by simp
  }, ?_⟩
  have hrc : recvCount (log ++ [.peerClosed]) = recvCount log := by rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.peerClosed]) = finalCount log := by
    rw [finalCount_append]; rfl
  exact {
    pos := hI.pos
    start := hI.start
    pend := hI.pend
    live := fun hc => by
      have L := hI.live (fun h => hc (List.mem_append_left _ h))
      exact {
        count := by rw [hrc, hfc]; exact L.count
        first := by rw [hfc]; exact L.first
        next := by rw [hrc]; exact L.next
        rows := fun k hk => by
          obtain ⟨info, hr, hok⟩ := L.rows k hk
          exact ⟨info, hr, by rw [hfc]; exact hok.snoc (by simp) (by simp) (by simp) (by simp) (by simp)⟩
        errors := L.errors
        unrepeatable := L.unrepeatable
        answered := fun j => by rw [answered_snoc, hfc, ← L.answered j]; simp
        lastClose := L.lastClose
        lastDue := fun k hk hd => by rw [hfc] at hd; exact L.lastDue k hk (specDue_snoc_mono (by simp) hd)
      }
    recvLt := fun j m v fs hm => by rw [hrc]; exact hI.recvLt j m v fs (mem_snoc_ne hm (by simp))
    unique := fun j m v fs m' v' fs' h1 h2 =>
      hI.unique j m v fs m' v' fs' (mem_snoc_ne h1 (by simp)) (mem_snoc_ne h2 (by simp))
    sentRecv := fun j s c hm => by rw [hrc]; exact hI.sentRecv j s c (mem_snoc_ne hm (by simp))
    procRecv := fun j hm => by rw [hrc]; exact hI.procRecv j (mem_snoc_ne hm (by simp))
    finishProc := fun j hm => List.mem_append_left _ (hI.finishProc j (mem_snoc_ne hm (by simp)))
    contentRecv := fun j hm => by rw [hrc]; exact hI.contentRecv j (mem_snoc_ne hm (by simp))
    procReq := hI.procReq
    open_ := fun hs => ⟨fun h => (hI.open_ hs).1 (mem_snoc_ne h (by simp)),
      noEnd_snoc_quiet (ch := ch) (hI.open_ hs).2 (by simp) (by simp)⟩
  }

end Http1EngineRules
