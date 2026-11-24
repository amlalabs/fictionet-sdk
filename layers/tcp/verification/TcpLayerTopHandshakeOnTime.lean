import TcpLayerTopHandshakeHostLog
import TcpLayerTopHandshakeTrace
import RfcFormTcpCalls

/-! # Pure `HostCalls.form` `OnTime` & `Agreed`-independence lemmas

100% invariant-independent (ZERO dependence on `TcpLayerTopInv`):

* `swapCallsEv` + `toHostLog_map_swapCallsEv`, `owedFrom_map_swapCallsEv`,
  `swapCallsEv_own`, `swapCallsEv_time`, `nonDecreasing_map_swapCallsEv`,
  `fresh_name_of_list`: record-ID involution alpha-renaming on `CallsEv`.
* `mem_toHostLog_of_own_form`, `own_hostEv_is_conn`, `evOk_of_own_hostEv`:
  structural properties of `Own` call-layer tails.
* `hostReads_clean`: cleans a `HostReads` witness outside `names log` to `[]`.
* `endpointFinished_openPassive_reclaimed`: closes a fresh passive OPEN via
  `[.reclaimed t, .wire (.closed t .abort)]`.
* `hostReads_insert_closed_fresh_conn`: inserts a fresh 3-event closed
  incarnation `[.conn nm x, .conn nm r1, .conn nm r2]` between `pre` and an
  `Own` `post` when `nm ∉ names (pre ++ post)`.
* `onTime_fresh_openPassive` & `onTime_fresh_openActive`: complete `OnTime`
  proofs for fresh `OpenPassive` and fresh `OpenActive` over `HostCalls.form`.
* `sndState_core_indep_agreed`, `established_indep_agreed`,
  `phase_indep_agreed`, `rcvShiftNow_eq_of_agreedOk`,
  `receiveState_eq_of_agreedOk`, `needsAck_eq_of_agreedOk`,
  `acksRx_eq_of_agreedOk`: `Agreed`-independence of protocol core state.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOnTime

/-! ## Record-ID alpha-renaming on `CallsEv` -/

def swapCallsEv {M : Type} (a b : Nat) : CallsEv M → CallsEv M
  | .host e => .host (swapHostEv a b e)
  | .listenOwe t nm arr r bs => .listenOwe t (swapId a b nm) arr r bs
  | .connRstOwe t nm p x m tx more => .connRstOwe t (swapId a b nm) p x m tx more
  | .abortOwe t nm p tx more => .abortOwe t (swapId a b nm) p tx more
  | .flushAbort t nm => .flushAbort t (swapId a b nm)
  | .unsentSeg nm p tx more why => .unsentSeg (swapId a b nm) p tx more why
  | .deferred t nm => .deferred t (swapId a b nm)
  | .queueReport nm t r => .queueReport (swapId a b nm) t r
  | .negativeAdvice nm pair t => .negativeAdvice (swapId a b nm) pair t
  | .pullReport t nm r => .pullReport t (swapId a b nm) r
  | .localSetting t nm => .localSetting t (swapId a b nm)
  | .clockTick t => .clockTick t
  | .upperRefusal t => .upperRefusal t
  | e => e

def swapOwedState (a b : Nat) (st : OwedState) : OwedState :=
  { replies := st.replies, aborts := st.aborts.map (fun p => (swapId a b p.1, p.2)) }

def swapReports (a b : Nat) (prs : List (Nat × Report)) : List (Nat × Report) :=
  prs.map (fun p => (swapId a b p.1, p.2))

theorem swapId_beq_iff (a b x y : Nat) : (swapId a b x == swapId a b y) = (x == y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : swapId a b x ≠ swapId a b y := fun h => hxy (swapId_inj a b h)
    simp [hxy, hne]

theorem toHostLog_map_swapCallsEv {M : Type} (a b : Nat) (l : List (CallsEv M)) :
    toHostLog (l.map (swapCallsEv a b)) = (toHostLog l).map (swapHostEv a b) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [swapCallsEv, toHostLog, swapHostEv, ih]

theorem noDeferredReply_swapHostEv {M : Type} (a b : Nat) (e : HostEv M) :
    noDeferredReply (swapHostEv a b e) = noDeferredReply e := by
  cases e with
  | closed _ _ r => cases r <;> rfl
  | listen _ _ _ r => cases r <;> rfl
  | _ => rfl

private theorem find_map_swapId (a b nm : Nat) (ab : List (Nat × QueuedReply)) :
    (ab.map (fun p => (swapId a b p.1, p.2))).find? (fun p => p.1 == swapId a b nm) =
      (ab.find? (fun p => p.1 == nm)).map (fun p => (swapId a b p.1, p.2)) := by
  induction ab with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.find?_cons, swapId_beq_iff]
    cases p.1 == nm <;> simp [ih]

private theorem eraseFirstAbort_map_swapId (a b nm : Nat) (ab : List (Nat × QueuedReply)) :
    eraseFirstAbort (swapId a b nm) (ab.map (fun p => (swapId a b p.1, p.2))) =
      (eraseFirstAbort nm ab).map (fun p => (swapId a b p.1, p.2)) := by
  induction ab with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, eraseFirstAbort, swapId_beq_iff]
    cases p.1 == nm <;> simp [ih]

theorem owedStep_swapCallsEv {M : Type} (a b : Nat) (st : OwedState) (e : CallsEv M) :
    HostCalls.owedStep (swapOwedState a b st) (swapCallsEv a b e) =
      (HostCalls.owedStep st e).map (swapOwedState a b) := by
  cases e with
  | host he =>
    simp only [swapCallsEv, HostCalls.owedStep, noDeferredReply_swapHostEv]
    cases noDeferredReply he <;> rfl
  | flushAbort t nm =>
    simp only [swapCallsEv, swapOwedState, HostCalls.owedStep, find_map_swapId, eraseFirstAbort_map_swapId]
    cases h : st.aborts.find? (fun p => p.1 == nm) with
    | none => rfl
    | some p => simp [swapOwedState]
  | sendReply t arr r bs =>
    simp only [swapCallsEv, swapOwedState, HostCalls.owedStep]
    cases st.replies with
    | nil => rfl
    | cons x rest =>
      cases x with
      | reply a' r' bs' => split <;> simp [swapOwedState]
      | conn _ _ _ _ => rfl
  | unsentReply t arr r bs why =>
    simp only [swapCallsEv, swapOwedState, HostCalls.owedStep]
    cases st.replies with
    | nil => rfl
    | cons x rest =>
      cases x with
      | reply a' r' bs' => split <;> simp [swapOwedState]
      | conn _ _ _ _ => rfl
  | sendConnReply t src dst tx more =>
    simp only [swapCallsEv, swapOwedState, HostCalls.owedStep]
    cases st.replies with
    | nil => rfl
    | cons x rest =>
      cases x with
      | reply _ _ _ => rfl
      | conn _ _ _ _ => split <;> simp [swapOwedState]
  | unsentConnReply t src dst tx more why =>
    simp only [swapCallsEv, swapOwedState, HostCalls.owedStep]
    cases st.replies with
    | nil => rfl
    | cons x rest =>
      cases x with
      | reply _ _ _ => rfl
      | conn _ _ _ _ => split <;> simp [swapOwedState]
  | _ => simp [swapCallsEv, swapOwedState, HostCalls.owedStep]

theorem owedFrom_map_swapCallsEv {M : Type} (a b : Nat) (st : OwedState)
    (l : List (CallsEv M)) :
    owedFrom (swapOwedState a b st) (l.map (swapCallsEv a b)) =
      (owedFrom st l).map (swapOwedState a b) := by
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, owedFrom, owedStep_swapCallsEv]
    cases HostCalls.owedStep st e with
    | none => rfl
    | some st' => exact ih st'

private theorem upsertReport_go_swap (a b nm : Nat) (r : Report) (prs : List (Nat × Report)) :
    upsertReport.go (swapId a b nm) r (swapReports a b prs) =
      let res := upsertReport.go nm r prs
      (res.1, swapReports a b res.2) := by
  induction prs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨n, r'⟩
    simp only [swapReports, List.map_cons, upsertReport.go, swapId_beq_iff]
    cases h : ((n == nm) && sameReportSlot r' r) with
    | true => simp [swapReports]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ih' := ih
      simp only [swapReports] at ih'
      rw [ih']; rfl

theorem upsertReport_swap (a b nm : Nat) (r : Report) (prs : List (Nat × Report)) :
    upsertReport (swapReports a b prs) (swapId a b nm) r =
      swapReports a b (upsertReport prs nm r) := by
  unfold upsertReport
  rw [upsertReport_go_swap]
  dsimp only
  cases (upsertReport.go nm r prs).1 with
  | true => rfl
  | false => simp [swapReports]

theorem removeReport_swap (a b nm : Nat) (r : Report) (prs : List (Nat × Report)) :
    removeReport (swapId a b nm) r (swapReports a b prs) =
      (removeReport nm r prs).map (swapReports a b) := by
  induction prs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨n, r'⟩
    simp only [swapReports, List.map_cons, removeReport, swapId_beq_iff]
    cases h : ((n == nm) && (r' == r)) with
    | true => simp [swapReports]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ih' := ih
      simp only [swapReports] at ih'
      rw [ih']
      cases removeReport nm r rest <;> simp [swapReports]

theorem reportsStep_swapCallsEv {M : Type} (a b : Nat) (prs : List (Nat × Report)) (e : CallsEv M) :
    HostCalls.reportsStep (swapReports a b prs) (swapCallsEv a b e) =
      (HostCalls.reportsStep prs e).map (swapReports a b) := by
  cases e with
  | queueReport nm t r => simp [swapCallsEv, HostCalls.reportsStep, upsertReport_swap]
  | pullReport t nm r => simp [swapCallsEv, HostCalls.reportsStep, removeReport_swap]
  | _ => rfl

theorem pendingReportsFrom_map_swapCallsEv {M : Type} (a b : Nat) (prs : List (Nat × Report))
    (l : List (CallsEv M)) :
    pendingReportsFrom (swapReports a b prs) (l.map (swapCallsEv a b)) =
      (pendingReportsFrom prs l).map (swapReports a b) := by
  induction l generalizing prs with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, pendingReportsFrom, reportsStep_swapCallsEv]
    cases HostCalls.reportsStep prs e with
    | none => rfl
    | some prs' => exact ih prs'

theorem ackDeferredBelow_map_swapCallsEv {M : Type} (a b : Nat) (l : List (CallsEv M))
    (nm : Nat) (rx : Rx) :
    AckDeferredBelow (l.map (swapCallsEv a b)) (swapId a b nm) rx ↔ AckDeferredBelow l nm rx := by
  constructor
  · rintro ⟨t_def, hmem, h1, h2⟩
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    cases e with
    | deferred td n =>
      simp only [swapCallsEv, CallsEv.deferred.injEq] at heq
      obtain ⟨rfl, hn⟩ := heq
      obtain rfl := swapId_inj a b hn
      exact ⟨td, he, h1, h2⟩
    | _ => simp [swapCallsEv] at heq
  · rintro ⟨t_def, hmem, h1, h2⟩
    exact ⟨t_def, List.mem_map.mpr ⟨.deferred t_def nm, hmem, rfl⟩, h1, h2⟩

theorem swapCallsEv_time {M : Type} (a b : Nat) (e : CallsEv M) :
    (swapCallsEv a b e).time = e.time := by
  cases e with
  | host he => simp [swapCallsEv, CallsEv.time, swapHostEv_time]
  | _ => rfl

theorem tagged_below_nil_iff {M : Type} (nm₁ nm₂ : Nat) (x : Tagged M) :
    x.below nm₁ = [] ↔ x.below nm₂ = [] := by
  simp only [Tagged.below, List.flatMap_eq_nil_iff]
  constructor <;> intro h b hb <;> have h0 := h b hb
  · cases b with
    | segment _ =>
      cases hp : x.pair with
      | none => rfl
      | some p => rw [hp] at h0; simp at h0
    | _ => simp at h0
  · cases b with
    | segment _ =>
      cases hp : x.pair with
      | none => rfl
      | some p => rw [hp] at h0; simp at h0
    | _ => simp at h0

theorem tagged_above_nil_iff {M : Type} (nm₁ nm₂ : Nat) (x : Tagged M) :
    x.above nm₁ = [] ↔ x.above nm₂ = [] := by
  simp [Tagged.above]

theorem swapHostEv_below_nil {M : Type} (a b : Nat) {e : HostEv M} (h : e.below = []) :
    (swapHostEv a b e).below = [] := by
  cases e with
  | conn nm x =>
    simp only [HostEv.below, swapHostEv] at h ⊢
    exact (tagged_below_nil_iff nm (swapId a b nm) x).mp h
  | _ => exact h

theorem swapHostEv_above_nil {M : Type} (a b : Nat) {e : HostEv M} (h : e.above = []) :
    (swapHostEv a b e).above = [] := by
  cases e with
  | conn nm x =>
    simp only [HostEv.above, swapHostEv] at h ⊢
    exact (tagged_above_nil_iff nm (swapId a b nm) x).mp h
  | _ => exact h

theorem swapCallsEv_own {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    (a b : Nat) {e : CallsEv M}
    (hown : (HostCalls.form M cfgOf secret tolPpm cfg).Own e) :
    (HostCalls.form M cfgOf secret tolPpm cfg).Own (swapCallsEv a b e) := by
  obtain ⟨hb, ha⟩ := hown
  cases e with
  | host he =>
    simp only [HostCalls.form, CallsEv.below, CallsEv.above, List.map_eq_nil_iff] at hb ha
    exact ⟨by simp [HostCalls.form, swapCallsEv, CallsEv.below, swapHostEv_below_nil a b hb],
           by simp [HostCalls.form, swapCallsEv, CallsEv.above, swapHostEv_above_nil a b ha]⟩
  | flushAbort _ _ | sendReply _ _ _ _ | sendConnReply _ _ _ _ _
  | deferred _ _ | queueReport _ _ _ | negativeAdvice _ _ _ | pullReport _ _ _ => exact ⟨rfl, rfl⟩
  | closedOwe _ _ _ _ => cases hb
  | listenOwe _ _ _ _ _ => cases hb
  | connRstOwe _ _ _ _ _ _ _ => cases hb
  | unsentReply _ _ _ _ _ => cases hb
  | unsentConnReply _ _ _ _ _ _ => cases hb
  | unsentSeg _ _ _ _ _ => cases hb
  | unmatchedIcmp _ _ => cases hb
  | unmatchedPath _ _ _ _ _ => cases hb
  | abortOwe _ _ _ _ _ => cases ha
  | hostRefused _ _ _ => cases ha
  | localSetting _ _ => cases ha
  | clockTick _ => exact ⟨rfl, rfl⟩
  | upperRefusal _ => cases ha

theorem swapCallsEv_from {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    (a b t : Nat) {l : List (CallsEv M)}
    (hfrom : (HostCalls.form M cfgOf secret tolPpm cfg).From t l) :
    (HostCalls.form M cfgOf secret tolPpm cfg).From t (l.map (swapCallsEv a b)) := by
  intro e he ta hta
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  change (swapCallsEv a b e0).time = some ta at hta
  rw [swapCallsEv_time] at hta
  exact hfrom e0 he0 ta hta

theorem nonDecreasing_map_swapCallsEv {M : Type} (a b : Nat) {l : List (CallsEv M)}
    (h : NonDecreasing l) : NonDecreasing (l.map (swapCallsEv a b)) := by
  unfold NonDecreasing at h ⊢
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {e1 e2} hij ta tb hta htb => ?_) h
  rw [swapCallsEv_time] at hta htb
  exact hij ta tb hta htb

private theorem le_foldl_max (xs : List Nat) : ∀ init : Nat, init ≤ xs.foldl max init := by
  induction xs with
  | nil => intro init; exact Nat.le_refl _
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem mem_le_foldl_max (xs : List Nat) :
    ∀ (init x : Nat), x ∈ xs → x ≤ xs.foldl max init := by
  induction xs with
  | nil => intro _ _ h; cases h
  | cons y rest ih =>
    intro init x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hr
    · exact Nat.le_trans (Nat.le_max_right _ _) (le_foldl_max rest _)
    · exact ih _ x hr

theorem fresh_name_of_list (a : Nat) (xs : List Nat) : ∃ b : Nat, b ≠ a ∧ b ∉ xs := by
  refine ⟨xs.foldl max a + 1, ?_, ?_⟩
  · have := le_foldl_max xs a; omega
  · intro hmem
    have := mem_le_foldl_max xs a _ hmem
    omega

/-! ## Properties of `Own` call-layer tails -/

theorem own_hostEv_of_own_tail {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tail : List (CallsEv M)}
    (hown : ∀ e ∈ tail, (HostCalls.form M cfgOf secret tolPpm cfg).Own e)
    {b : HostEv M} (hb : b ∈ toHostLog tail) :
    b.below = [] ∧ b.above = [] := by
  induction tail with
  | nil => simp [toHostLog] at hb
  | cons e rest ih =>
    have he_own := hown e List.mem_cons_self
    have hrest_own : ∀ x ∈ rest, (HostCalls.form M cfgOf secret tolPpm cfg).Own x :=
      fun x hx => hown x (List.mem_cons_of_mem _ hx)
    cases e with
    | host he' =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hr
      · obtain ⟨h1, h2⟩ := he_own
        exact ⟨by simpa [HostCalls.form, CallsEv.below] using h1,
               by simpa [HostCalls.form, CallsEv.above] using h2⟩
      · exact ih hrest_own hr
    | queueReport nm tr r =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hr
      · exact ⟨rfl, rfl⟩
      · exact ih hrest_own hr
    | negativeAdvice nm pair tr =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hr
      · exact ⟨rfl, rfl⟩
      · exact ih hrest_own hr
    | flushAbort _ _ | sendReply _ _ _ _ | sendConnReply _ _ _ _ _
    | deferred _ _ | pullReport _ _ _ | clockTick _ => exact ih hrest_own hb
    | closedOwe _ _ _ _ => cases he_own.1
    | listenOwe _ _ _ _ _ => cases he_own.1
    | connRstOwe _ _ _ _ _ _ _ => cases he_own.1
    | unsentReply _ _ _ _ _ => cases he_own.1
    | unsentConnReply _ _ _ _ _ _ => cases he_own.1
    | unsentSeg _ _ _ _ _ => cases he_own.1
    | unmatchedIcmp _ _ => cases he_own.1
    | unmatchedPath _ _ _ _ _ => cases he_own.1
    | abortOwe _ _ _ _ _ => cases he_own.2
    | hostRefused _ _ _ => cases he_own.2
    | localSetting _ _ => cases he_own.2
    | upperRefusal _ => cases he_own.2

theorem evOk_of_own_hostEv {M : Type} (cs : Nat → List (Inc M)) (pre : List (HostEv M))
    {e : HostEv M} (hb : e.below = []) (ha : e.above = []) :
    EvOk cs pre e := by
  cases e with
  | conn nm x =>
    rcases x with ⟨xp, xo, xev⟩
    simp only [HostEv.below, Tagged.below, HostEv.above, Tagged.above] at hb ha
    unfold EvOk; dsimp only
    cases xev with
    | entry ent =>
      cases ent with
      | received r m =>
        cases xp with
        | none => trivial
        | some p => simp [Ev.below] at hb
      | icmp t ie => simp [Ev.below] at hb
      | _ => cases xp <;> trivial
    | dropped t s d =>
      cases xp with
      | none => trivial
      | some p => simp [Ev.below] at hb
    | reset t s d =>
      cases xp with
      | none => trivial
      | some p => simp [Ev.below] at hb
  | closed _ _ _ => simp [HostEv.below] at hb
  | listen _ _ _ _ => simp [HostEv.below] at hb
  | ignored _ _ => simp [HostEv.below] at hb
  | discarded _ _ _ _ _ => simp [HostEv.below] at hb
  | refused _ _ _ _ => simp [HostEv.above] at ha

theorem own_hostEv_no_user {M : Type} {nm : Nat} {x : Tagged M} {t : Nat} {c : UserCall}
    (ha : (HostEv.conn nm x).above = []) :
    x.ev ≠ .entry (.user t c) := by
  intro heq
  simp [HostEv.above, Tagged.above, heq, Ev.above] at ha

theorem own_hostEv_not_refused {M : Type} {e : HostEv M} {t l la why}
    (ha : e.above = []) : e ≠ .refused t l la why := by
  intro h; subst h; simp [HostEv.above] at ha

/-! ## Cleaning a `HostReads` witness outside `names log` -/

theorem hostReads_clean {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs) :
    HostReads cfgOf secret tolPpm cfg log (fun n => if n ∈ names log then cs n else []) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hpw⟩ := hreads
  set cs' : Nat → List (Inc M) := fun n => if n ∈ names log then cs n else []
  have hrec_mem : ∀ k n, n ∈ names log → recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k n hn; simp [recordAt, cs', hn]
  have hrec_nmem : ∀ k n, n ∉ names log → recordAt cs' (log.take k) n = ⟨[], []⟩ := by
    intro k n hn; simp [recordAt, stateOf, current, cs', hn]
  have hheld : ∀ k, held cs' (log.take k) = held cs (log.take k) := by
    intro k
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n hn
      rw [hrec_mem k n (mem_names_take hn)]
    · apply List.flatMap_congr; intro n hn
      rw [hrec_mem k n (mem_names_take hn)]
  refine ⟨?_, ?_, ?_, ?_, ?_, hpw⟩
  · intro nm hnm; simp only [cs', hnm, ↓reduceIte]; exact hrecs nm hnm
  · intro i e hi
    have hev0 := hev_all i e hi
    cases e with
    | conn nm x =>
      have hmem := mem_names_of_getElem?_conn hi
      rcases x with ⟨xp, xo, xev⟩
      unfold EvOk at hev0 ⊢; dsimp only at hev0 ⊢
      cases xev with
      | entry ent =>
        cases ent with
        | received r m =>
          cases xp with
          | none => exact hev0
          | some p =>
            obtain ⟨w, hd, hh, hl⟩ := hev0
            refine ⟨w, by rwa [hheld], ?_, hl⟩
            cases w with
            | tcb q => unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem]
            | listen l => unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem]
            | _ => exact hh
        | icmp t ie =>
          obtain ⟨p, h1, h2, hh, h3⟩ := hev0
          exact ⟨p, h1, h2, by unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem], h3⟩
        | _ => exact hev0
      | dropped _ _ _ =>
        cases xp with
        | none => exact hev0
        | some p => unfold Holds at hev0 ⊢; rwa [hrec_mem i nm hmem]
      | reset _ _ _ =>
        cases xp with
        | none => exact hev0
        | some p => unfold Holds at hev0 ⊢; rwa [hrec_mem i nm hmem]
    | closed t a r => unfold EvOk at hev0 ⊢; rwa [hheld]
    | listen t nm a r =>
      unfold EvOk at hev0 ⊢
      obtain ⟨h1, h2, h3, l, hd, hh, hok⟩ := hev0
      have hmem : nm ∈ names log := by
        apply mem_names_take (i := i)
        unfold Holds recordAt stateOf at hh
        cases hc : current (cs nm) (subLog nm (log.take i)).length with
        | none => rw [hc] at hh; simp at hh
        | some p =>
          rcases p with ⟨c, lv⟩
          rw [hc] at hh; dsimp only at hh
          split at hh
          · simp at hh
          · split at hh
            · cases haw : awaitsAt nm (log.take i) with
              | none => rw [haw] at hh; simp at hh
              | some w => exact mem_names_of_awaitsAt_some haw
            · simp at hh
      exact ⟨h1, h2, h3, l, by rwa [hheld], by unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem], hok⟩
    | ignored t a => unfold EvOk at hev0 ⊢; rwa [hheld]
    | discarded _ _ _ _ _ => exact hev0
    | refused _ _ _ _ => exact hev0
  · refine ⟨hopen_ok.1, fun i t0 l la hi => ?_⟩
    obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
    have hmem : nm ∈ names log := mem_names_take hnm
    exact ⟨nm, hnm, c, evs, by simp only [cs', hmem, ↓reduceIte]; exact hcur, hend, hns, hnr, hdisj⟩
  · intro i nm₁ nm₂ p hne hp1
    by_cases h1 : nm₁ ∈ names log
    · rw [hrec_mem i nm₁ h1] at hp1
      by_cases h2 : nm₂ ∈ names log
      · rw [hrec_mem i nm₂ h2]
        exact huniq_all i nm₁ nm₂ p hne hp1
      · rw [hrec_nmem i nm₂ h2]; simp
    · rw [hrec_nmem i nm₁ h1] at hp1; simp at hp1
  · intro i nm x t0 l b r p hi hx hp nm' hne
    have hmem := mem_names_of_getElem?_conn hi
    simp only [cs', hmem, ↓reduceIte] at hp
    by_cases h2 : nm' ∈ names log
    · rw [hrec_mem i nm' h2]
      exact hact_all i nm x t0 l b r p hi hx hp nm' hne
    · rw [hrec_nmem i nm' h2]; simp

/-! ## `endpointFinished_openPassive_reclaimed` -/

/-- A fresh passive OPEN closed immediately by `[.reclaimed t', .wire (.closed t' .abort)]`
satisfies `EndpointFinished`. -/
theorem endpointFinished_openPassive_reclaimed {M : Type}
    (receiveBytes : Aeneas.Std.Usize) (key : Aeneas.Std.Array Aeneas.Std.U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t t' : Nat)
    (la : Option AddressesRoutes.Address)
    (hle : t ≤ t') (hla : ∀ l, la = some l → net.localAddress = l) :
    EndpointFinished (tcpLocalConfigOf receiveBytes) key net 0 tcpEndpointConfig a
      ([Entry.user t (.openPassive la), Entry.reclaimed t',
        Entry.wire (.closed t' .abort)] : List (Entry M)) false := by
  let tr : List (Entry M) :=
    [Entry.user t (.openPassive la), Entry.reclaimed t', Entry.wire (.closed t' .abort)]
  have hproj : proj tr = [.closed t' .abort] := rfl
  have hvt := validTrace_closed_abort receiveBytes key net a t'
  have hvft := validFinishedTrace_closed_abort receiveBytes key net a t'
  have hend : ended (proj tr) = true := by simp [hproj, ended, withPrefix, withPrefixAux]
  have htr : EndpointTrace (tcpLocalConfigOf receiveBytes) key net 0 tcpEndpointConfig a tr false := by
    refine ⟨?_, ?_, tcpEndpointConfig_valid, rfl, by rw [hproj]; exact hvt,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> trivial
    · intro i j hij x y hx hy
      have hj : j < 3 := (List.getElem?_eq_some_iff.mp hy).1
      have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [tr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy; subst hx hy; exact hle
      · simp only [tr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy; subst hx hy; exact hle
      · simp only [tr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy; subst hx hy; exact Nat.le_refl _
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro i j t0 _ hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro k t0 r hk; match k with | 0 | 1 | 2 | _ + 3 => simp [tr] at hk
    · intro i j s n x m _ _ hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro i j x m z n y _ hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · refine ⟨fun j z n hj => by match j with | 0 | 1 | 2 | _ + 3 => simp [tr] at hj,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i t0 hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun pe hpe => by
          simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
          rcases hpe with h | h | h <;> (rw [h]; trivial),
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i j s n x m _ hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i x m pc hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · refine ⟨fun i t0 c pc hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m pc hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m h => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at h,
        fun t0 c hc hfin => ?_⟩
      match i with
      | 0 | 1 | _ + 3 => simp [tr] at hc
      | 2 =>
        simp only [tr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Entry.wire.injEq, Event.closed.injEq] at hc
        rcases hfin with rfl | rfl <;> exact absurd hc.2 (by decide)
    -- UrgentReportOk, SendUrgentOk, WindowUpdateBackedOk
    · intro i x m hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro i x m hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    -- UserCallsStateOk
    · intro pe hpe
      simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h
      · rw [h]; simp [connectionLive]
      · rw [h]; trivial
      · rw [h]; trivial
    -- OpenOk
    · refine ⟨fun i t0 c hi => ?_, fun i t0 c e hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
      match i with
      | 1 | 2 | _ + 3 => simp [tr] at hi
      | 0 =>
        simp only [tr, List.getElem?_cons_zero, Option.some.injEq, Entry.user.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        refine ⟨(fun l hl => ?_), (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
        rcases hl with ⟨_, _, h⟩ | h
        · exact nomatch h
        · cases h
          exact ⟨hla l rfl, fun _ _ hm => by simp [tr] at hm, fun _ _ hm => by simp [tr] at hm⟩
    -- PushOk, IcmpOk, IpFieldsOk, LossRecoveryOk, LocalAddressOk, ReturnRouteFromOptionOk
    · intro _ pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i t0 c hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 e hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i t0 y hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i j s n x m e _ hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i j s n x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 y hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i j x m _ hj; match j with | 0 | 1 | 2 | _ + 3 => simp [tr] at hj
    · intro x m hm; simp [tr] at hm
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe _
      simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; try trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    -- AbortCloseOk
    · intro i t0 hi
      match i with
      | 0 | 1 | _ + 3 => simp [tr] at hi
      | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, t', rfl⟩)))
    -- RefusedOk, CloseCallOk, LossDetectedOk, SynRequiresOpenOk, UserTimeoutOk, ReportSoundOk
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i t0 r hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
  refine ⟨htr, by rw [hproj]; exact hvft, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 c hi hfin => ?_,
      fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 e hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 y hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 y hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i j s n x m _ hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    match i with
    | 0 | 1 | _ + 3 => simp [tr] at hi
    | 2 =>
      simp only [tr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Entry.wire.injEq, Event.closed.injEq] at hi
      rcases hfin with rfl | rfl <;> exact absurd hi.2 (by decide)
  · intro h; simp [tr, Entry.closeCall] at h
  · intro _; exact hend
  · intro i t0 y hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
  · intro _ _ _ _ _ _ _; exact Or.inr hend

/-! ## Inserting a fresh closed 3-event incarnation between `pre` and an `Own` `post` -/

/-- Insert a fresh record `nm ∉ names (pre ++ post)` whose 3 events are
`[x, reclaimed t, closed t .abort]` (where `x` is a fresh passive or active OPEN,
so `proj [x.ev] = []`) between `pre` and a pure-`Own` `post`. -/
theorem hostReads_insert_closed_fresh_conn {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {pre post : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg (pre ++ post) cs)
    (nm : Nat) (x : Tagged M) (t : Nat) (inc : Inc M)
    (hfresh : nm ∉ names (pre ++ post))
    (hpost_own : ∀ e ∈ post, e.below = [] ∧ e.above = [])
    (hstart : inc.start = .fresh) (hcar : inc.carried = [])
    (hown : inc.own = [x.ev, .entry (.reclaimed t), .entry (.wire (.closed t .abort))])
    (hproj_x : proj (entries [x.ev]) = [])
    (htime_x : x.ev.time = some t)
    (hx_ok : ∀ net, network inc.pair = some net → x.ev.Ok net)
    (htag : TagOk inc.pair x)
    (hfin : inc.Finished cfgOf secret tolPpm cfg)
    (hev_x : ∀ cs0, EvOk cs0 pre (.conn nm x))
    (hpre_le : ∀ a ∈ pre, ∀ ta, a.time = some ta → ta ≤ t)
    (hpost_ge : ∀ b ∈ post, ∀ tb, b.time = some tb → t ≤ tb)
    (hact : ∀ t0 l b r p, x.ev = .entry (.user t0 (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs pre nm').tcbs) :
    let r1 : Tagged M := ⟨none, none, .entry (.reclaimed t)⟩
    let r2 : Tagged M := ⟨none, none, .entry (.wire (.closed t .abort))⟩
    let mid : List (HostEv M) := [.conn nm x, .conn nm r1, .conn nm r2]
    let cs' : Nat → List (Inc M) := fun n => if n = nm then [inc] else cs n
    HostReads cfgOf secret tolPpm cfg (pre ++ mid ++ post) cs' ∧
    (∀ c ∈ [inc], AckDeadlinesOk c.agreed c.proto) ∧
    IncLive (Inc.Finished cfgOf secret tolPpm cfg) [inc] := by
  intro r1 r2 mid cs'
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hpw⟩ := hreads
  have hfresh_pre : nm ∉ names pre := fun h => hfresh (by rw [names_append]; exact List.mem_append_left _ h)
  have hfresh_post : nm ∉ names post := fun h => hfresh (by rw [names_append]; exact List.mem_append_right _ h)
  have hmid_len : mid.length = 3 := rfl
  have hnames_mid : names mid = [nm, nm, nm] := rfl
  have hsub_mid_eq : subLog nm mid = [x, r1, r2] := by simp [mid, subLog]
  have hsub_mid_ne : ∀ n, n ≠ nm → subLog n mid = [] := by
    intro n hn; simp [mid, subLog, hn.symm]
  have hrec_ne_pre : ∀ k n, k ≤ pre.length → n ≠ nm →
      recordAt cs' ((pre ++ mid ++ post).take k) n = recordAt cs ((pre ++ post).take k) n := by
    intro k n hk hn
    rw [List.append_assoc, List.take_append_of_le_length hk, List.take_append_of_le_length hk]
    simp [recordAt, cs', hn]
  have hrec_ne_post : ∀ k n, pre.length + 3 ≤ k → n ≠ nm →
      recordAt cs' ((pre ++ mid ++ post).take k) n = recordAt cs ((pre ++ post).take (k - 3)) n := by
    intro k n hk hn
    have htake1 : (pre ++ mid ++ post).take k = pre ++ mid ++ post.take (k - (pre.length + 3)) := by
      rw [List.take_append, List.take_of_length_le (by simp [hmid_len]; omega),
          List.length_append, hmid_len]
    have htake2 : (pre ++ post).take (k - 3) = pre ++ post.take (k - (pre.length + 3)) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      congr 2; omega
    rw [htake1, htake2]
    have hsub : subLog n (pre ++ mid ++ post.take (k - (pre.length + 3))) =
        subLog n (pre ++ post.take (k - (pre.length + 3))) := by
      simp only [subLog_append, hsub_mid_ne n hn, List.append_nil]
    have haw : awaitsAt n (pre ++ mid ++ post.take (k - (pre.length + 3))) =
        awaitsAt n (pre ++ post.take (k - (pre.length + 3))) := by
      simp only [awaitsAt, hsub]
    simp only [recordAt, cs', hn, ↓reduceIte, hsub, haw]
  have hnm_tcbs_nil : ∀ k, (recordAt cs' ((pre ++ mid ++ post).take k) nm).tcbs = [] := by
    intro k
    unfold recordAt stateOf
    simp only [cs', ↓reduceIte, current, hcar, List.nil_append, hown]
    set m := (subLog nm ((pre ++ mid ++ post).take k)).length
    set aw := awaitsAt nm ((pre ++ mid ++ post).take k)
    have hph0 : phase inc.agreed [] = .start := rfl
    have hend0 : ended [] = false := rfl
    cases m with
    | zero =>
      simp only [List.take_zero, entries, proj, List.filterMap_nil, hend0, hph0,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      cases aw with
      | none => rfl
      | some w => by_cases hl : listens ([] : List (Ev M)) = true <;> simp [hl]
    | succ m1 =>
      cases m1 with
      | zero =>
        have hp : proj (entries [x.ev]) = [] := hproj_x
        simp only [List.take_succ_cons, List.take_zero, hp, hend0, hph0,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        cases aw with
        | none => rfl
        | some w => by_cases hl : listens [x.ev] = true <;> simp [hl]
      | succ m2 =>
        cases m2 with
        | zero =>
          have hp : proj (entries [x.ev, .entry (.reclaimed t)]) = [] := by
            have h1 : entries [x.ev, .entry (.reclaimed t)] = entries [x.ev] ++ [.reclaimed t] := by
              cases x.ev <;> rfl
            rw [h1, proj, List.filterMap_append]
            change proj (entries [x.ev]) ++ [] = []
            rw [hproj_x]; rfl
          simp only [List.take_succ_cons, List.take_zero, hp, hend0, hph0,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          cases aw with
          | none => rfl
          | some w => by_cases hl : listens [x.ev, .entry (.reclaimed t)] = true <;> simp [hl]
        | succ m3 =>
          have hend : ended (proj (entries [x.ev, .entry (.reclaimed t), .entry (.wire (.closed t .abort))])) = true := by
            have h1 : entries [x.ev, .entry (.reclaimed t), .entry (.wire (.closed t .abort))] =
                entries [x.ev] ++ [.reclaimed t, .wire (.closed t .abort)] := by
              cases x.ev <;> rfl
            rw [h1, proj, List.filterMap_append]
            change ended (proj (entries [x.ev]) ++ [.closed t .abort]) = true
            rw [hproj_x]; simp [ended, withPrefix, withPrefixAux]
          simp [List.take_succ_cons, hend]
  have hinc_proto : inc.proto = [.closed t .abort] := by
    unfold Conn.proto Conn.log
    rw [hcar, List.nil_append, hown]
    have h1 : entries [x.ev, .entry (.reclaimed t), .entry (.wire (.closed t .abort))] =
        entries [x.ev] ++ [.reclaimed t, .wire (.closed t .abort)] := by
      cases x.ev <;> rfl
    rw [h1, proj, List.filterMap_append]
    change proj (entries [x.ev]) ++ [.closed t .abort] = [.closed t .abort]
    rw [hproj_x]; rfl
  have hinc_ok : inc.Ok cfgOf secret tolPpm cfg := by
    obtain ⟨net, hnet, hfin_e⟩ := hfin
    refine ⟨net, hnet, ?_, ((endpointTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _ _ _).mp hfin_e.1).1⟩
    intro e he
    rw [hown] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hx_ok net hnet
    · trivial
    · trivial
  have hheld_pre : ∀ k, k ≤ pre.length →
      held cs' ((pre ++ mid ++ post).take k) = held cs ((pre ++ post).take k) := by
    intro k hk
    rw [List.append_assoc, List.take_append_of_le_length hk, List.take_append_of_le_length hk]
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n hn
      have hne : n ≠ nm := fun h => hfresh_pre (h ▸ mem_names_take hn)
      simp [recordAt, cs', hne]
    · apply List.flatMap_congr; intro n hn
      have hne : n ≠ nm := fun h => hfresh_pre (h ▸ mem_names_take hn)
      simp [recordAt, cs', hne]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  -- 1. RecReads
  · intro n hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte]
      have hsub : subLog nm (pre ++ mid ++ post) = [x, r1, r2] := by
        simp [subLog_append, subLog_eq_nil_of_not_mem_names hfresh_pre,
          subLog_eq_nil_of_not_mem_names hfresh_post, hsub_mid_eq]
      rw [hsub]
      refine ⟨⟨inc, [], rfl, hstart, hcar⟩, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc _
        simp only [List.getLast?_singleton, Option.some.injEq] at hc
        subst hc
        simp [nextStart, hinc_proto]
      · simp [hown, r1, r2]
      · simp only [List.map_cons, List.map_nil]
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
        · intro b hb ta tb hta htb
          rw [htime_x] at hta; cases hta
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> (simp [r1, r2, Ev.time, Entry.time, Event.time] at htb; omega)
        · intro b hb ta tb hta htb
          rw [List.mem_singleton] at hb; subst hb
          simp [r1, r2, Ev.time, Entry.time, Event.time] at hta htb
          omega
      · intro k y hy
        match k with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy
          exact ⟨inc, by simp [incAt, hown], htag⟩
        | 1 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy
          exact ⟨inc, by simp [incAt, hown],
            ⟨(fun _ h => by simp [r1] at h), (fun h => by simp [r1, Ev.addressed] at h),
              ⟨(fun _ _ _ h => by simp [r1, Ev.ends] at h), by simp [r1, OpensOk, Ev.openCall]⟩⟩⟩
        | 2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy
          exact ⟨inc, by simp [incAt, hown],
            ⟨(fun _ h => by simp [r2] at h), (fun h => by simp [r2, Ev.addressed] at h),
              ⟨(fun _ _ _ h => by simp [r2, Ev.ends] at h), by simp [r2, OpensOk, Ev.openCall]⟩⟩⟩
        | _ + 3 => simp at hy
      · intro c hc; rw [List.mem_singleton] at hc; subst hc; exact hinc_ok
    · simp only [cs', hne, ↓reduceIte]
      have hsub : subLog n (pre ++ mid ++ post) = subLog n (pre ++ post) := by
        simp [subLog_append, hsub_mid_ne n hne]
      rw [hsub]
      have hn' : n ∈ names (pre ++ post) := by
        simp only [names_append, hnames_mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with (h1 | h2) | h3
        · rw [names_append]; exact List.mem_append_left _ h1
        · rcases h2 with rfl | rfl | rfl <;> exact absurd rfl hne
        · rw [names_append]; exact List.mem_append_right _ h3
      exact hrecs n hn'
  -- 2. EvOk
  · intro i e hi
    by_cases hlt : i < pre.length
    · have hi1 : (pre ++ post)[i]? = some e := by
        rw [List.getElem?_append_left hlt]
        rw [List.append_assoc, List.getElem?_append_left hlt] at hi
        exact hi
      have hev0 := hev_all i e hi1
      have hhh := hheld_pre i (Nat.le_of_lt hlt)
      have hrec_eq : ∀ n, n ∈ names ((pre ++ post).take i) →
          recordAt cs' ((pre ++ mid ++ post).take i) n = recordAt cs ((pre ++ post).take i) n := by
        intro n hn
        have hn_pre : n ∈ names pre := by
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hn
          exact mem_names_take hn
        exact hrec_ne_pre i n (Nat.le_of_lt hlt) (fun h => hfresh_pre (h ▸ hn_pre))
      cases e with
      | conn n y =>
        have hn_ne : n ≠ nm := by
          intro h; subst n
          have hmem : nm ∈ names pre := mem_names_of_getElem?_conn
            (by rw [List.append_assoc, List.getElem?_append_left hlt] at hi; exact hi)
          exact hfresh_pre hmem
        have hrn := hrec_ne_pre i n (Nat.le_of_lt hlt) hn_ne
        rcases y with ⟨yp, yo, yev⟩
        unfold EvOk at hev0 ⊢; dsimp only at hev0 ⊢
        cases yev with
        | entry ent =>
          cases ent with
          | received r m =>
            cases yp with
            | none => exact hev0
            | some p =>
              obtain ⟨w, hd, hh, hl⟩ := hev0
              refine ⟨w, by rwa [hhh], ?_, hl⟩
              cases w with
              | tcb q => unfold Holds at hh ⊢; rwa [hrn]
              | listen l => unfold Holds at hh ⊢; rwa [hrn]
              | _ => exact hh
          | icmp t0 ie =>
            obtain ⟨p, h1, h2, hh, h3⟩ := hev0
            exact ⟨p, h1, h2, by unfold Holds at hh ⊢; rwa [hrn], h3⟩
          | _ => exact hev0
        | dropped _ _ _ =>
          cases yp with
          | none => exact hev0
          | some p => unfold Holds at hev0 ⊢; rwa [hrn]
        | reset _ _ _ =>
          cases yp with
          | none => exact hev0
          | some p => unfold Holds at hev0 ⊢; rwa [hrn]
      | closed _ _ _ => unfold EvOk at hev0 ⊢; rwa [hhh]
      | listen t0 n a r =>
        unfold EvOk at hev0 ⊢
        obtain ⟨h1, h2, h3, l, hd, hh, hok⟩ := hev0
        have hn_mem : n ∈ names ((pre ++ post).take i) := by
          unfold Holds recordAt stateOf at hh
          cases hc : current (cs n) (subLog n ((pre ++ post).take i)).length with
          | none => rw [hc] at hh; simp at hh
          | some p =>
            rcases p with ⟨c, lv⟩
            rw [hc] at hh; dsimp only at hh
            split at hh
            · simp at hh
            · split at hh
              · cases haw : awaitsAt n ((pre ++ post).take i) with
                | none => rw [haw] at hh; simp at hh
                | some w => exact mem_names_of_awaitsAt_some haw
              · simp at hh
        exact ⟨h1, h2, h3, l, by rwa [hhh], by unfold Holds at hh ⊢; rwa [hrec_eq n hn_mem], hok⟩
      | ignored _ _ => unfold EvOk at hev0 ⊢; rwa [hhh]
      | discarded _ _ _ _ _ => exact hev0
      | refused _ _ _ _ => exact hev0
    · by_cases hmid : i < pre.length + 3
      · have htake_pre : (pre ++ mid ++ post).take pre.length = pre := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        have hidx : i = pre.length ∨ i = pre.length + 1 ∨ i = pre.length + 2 := by omega
        rcases hidx with rfl | rfl | rfl
        · have heq : e = .conn nm x := by
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hi
            simp [mid] at hi; exact hi.symm
          subst heq
          rw [htake_pre]
          exact hev_x cs'
        · have heq : e = .conn nm r1 := by
            rw [List.append_assoc, List.getElem?_append_right (by omega)] at hi
            have : pre.length + 1 - pre.length = 1 := by omega
            rw [this] at hi; simp [mid] at hi; exact hi.symm
          subst heq; simp [EvOk, r1]
        · have heq : e = .conn nm r2 := by
            rw [List.append_assoc, List.getElem?_append_right (by omega)] at hi
            have : pre.length + 2 - pre.length = 2 := by omega
            rw [this] at hi; simp [mid] at hi; exact hi.symm
          subst heq; simp [EvOk, r2]
      · have hge : pre.length + 3 ≤ i := by omega
        have hi_post : post[i - (pre.length + 3)]? = some e := by
          rw [List.getElem?_append_right (by simp [hmid_len]; omega)] at hi
          simpa [List.length_append, hmid_len] using hi
        have he_mem : e ∈ post := List.mem_of_getElem? hi_post
        have ⟨hb, ha⟩ := hpost_own e he_mem
        exact evOk_of_own_hostEv cs' _ hb ha
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hne : n = nm
      · subst n
        -- Any `.conn nm _` in `pre ++ mid ++ post` must be at index `pre.length`, `pre.length + 1`, or `pre.length + 2`
        have hj_ge : pre.length ≤ j := by
          by_contra hlt
          have hj_pre : pre[j]? = some (.conn nm y') := by
            rw [List.append_assoc, List.getElem?_append_left (by omega)] at hj; exact hj
          exact hfresh_pre (mem_names_of_getElem?_conn hj_pre)
        have hi_lt : i < pre.length + 3 := by
          by_contra hge
          have hi_post : post[i - (pre.length + 3)]? = some (.conn nm y) := by
            rw [List.getElem?_append_right (by simp [hmid_len]; omega)] at hi
            simpa [List.length_append, hmid_len] using hi
          exact hfresh_post (mem_names_of_getElem?_conn hi_post)
        have hi_cases : i = pre.length ∨ i = pre.length + 1 ∨ i = pre.length + 2 := by omega
        rcases hi_cases with rfl | rfl | rfl
        · omega
        · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi
          simp [mid, r1] at hi
          obtain ⟨t0, la, hp⟩ := hpass; rw [← hi] at hp; cases hp
        · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi
          simp [mid, r2] at hi
          obtain ⟨t0, la, hp⟩ := hpass; rw [← hi] at hp; cases hp
      · -- n ≠ nm, so neither i nor j is in mid; also post has no .openPassive
        have hi_lt : i < pre.length := by
          by_contra hge
          by_cases hmid : i < pre.length + 3
          · have hcases : i = pre.length ∨ i = pre.length + 1 ∨ i = pre.length + 2 := by omega
            rcases hcases with rfl | rfl | rfl
            · rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
              simp [mid] at hi; exact hne hi.1.symm
            · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi
              simp [mid] at hi; exact hne hi.1.symm
            · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi
              simp [mid] at hi; exact hne hi.1.symm
          · have hi_post : post[i - (pre.length + 3)]? = some (.conn n y) := by
              rw [List.getElem?_append_right (by simp [hmid_len]; omega)] at hi
              simpa [List.length_append, hmid_len] using hi
            have ⟨_, ha⟩ := hpost_own _ (List.mem_of_getElem? hi_post)
            obtain ⟨t0, la, hp⟩ := hpass
            exact own_hostEv_no_user ha hp
        have hi0 : (pre ++ post)[i]? = some (.conn n y) := by
          rw [List.getElem?_append_left hi_lt]
          rw [List.append_assoc, List.getElem?_append_left hi_lt] at hi; exact hi
        have hj0 : (pre ++ post)[j]? = some (.conn n y') := by
          rw [List.getElem?_append_left (by omega)]
          rw [List.append_assoc, List.getElem?_append_left (by omega)] at hj; exact hj
        exact hopen_ok.1 i n y hi0 hpass j hji y' hj0
    · intro i t0 l la hi
      have hi_lt : i < pre.length := by
        by_contra hge
        by_cases hmid : i < pre.length + 3
        · have hcases : i = pre.length ∨ i = pre.length + 1 ∨ i = pre.length + 2 := by omega
          rcases hcases with rfl | rfl | rfl
          · rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi; simp [mid] at hi
          · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi; simp [mid] at hi
          · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi; simp [mid] at hi
        · have hi_post : post[i - (pre.length + 3)]? = some (.refused t0 l la .portInUse) := by
            rw [List.getElem?_append_right (by simp [hmid_len]; omega)] at hi
            simpa [List.length_append, hmid_len] using hi
          have ⟨_, ha⟩ := hpost_own _ (List.mem_of_getElem? hi_post)
          exact own_hostEv_not_refused ha rfl
      have hi0 : (pre ++ post)[i]? = some (.refused t0 l la .portInUse) := by
        rw [List.getElem?_append_left hi_lt]
        rw [List.append_assoc, List.getElem?_append_left hi_lt] at hi; exact hi
      have htake : (pre ++ mid ++ post).take i = (pre ++ post).take i := by
        rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hi_lt),
            List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
      rw [htake]
      obtain ⟨n0, hn0, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi0
      have hne : n0 ≠ nm := by
        intro h; subst h
        rw [List.take_append_of_le_length (Nat.le_of_lt hi_lt)] at hn0
        exact hfresh_pre (mem_names_take hn0)
      exact ⟨n0, hn0, c, evs, by simp only [cs', hne, ↓reduceIte]; exact hcur, hend, hns, hnr, hdisj⟩
  -- 4. 4-tuple uniqueness
  · intro i nm₁ nm₂ p hne hp1
    by_cases h1 : nm₁ = nm
    · subst h1; rw [hnm_tcbs_nil i] at hp1; cases hp1
    · by_cases h2 : nm₂ = nm
      · subst h2; rw [hnm_tcbs_nil i]; simp
      · by_cases hlt : i ≤ pre.length
        · rw [hrec_ne_pre i nm₁ hlt h1] at hp1
          rw [hrec_ne_pre i nm₂ hlt h2]
          exact huniq_all i nm₁ nm₂ p hne hp1
        · by_cases hmid : i < pre.length + 3
          · -- For pre.length < i < pre.length + 3, mid only has nm, so recordAt for n ≠ nm equals pre!
            have hrec_mid : ∀ n, n ≠ nm →
                recordAt cs' ((pre ++ mid ++ post).take i) n = recordAt cs ((pre ++ post).take pre.length) n := by
              intro n hn
              have htake : (pre ++ mid ++ post).take i = pre ++ mid.take (i - pre.length) := by
                rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
                    List.take_append_of_le_length (by simp [hmid_len]; omega)]
              have hsub_m : subLog n (mid.take (i - pre.length)) = [] := by
                have hcases : i - pre.length = 1 ∨ i - pre.length = 2 := by omega
                rcases hcases with h | h <;> rw [h] <;> simp [mid, subLog, hn.symm]
              rw [htake, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
              have hsub : subLog n (pre ++ mid.take (i - pre.length)) = subLog n pre := by
                rw [subLog_append, hsub_m, List.append_nil]
              have haw : awaitsAt n (pre ++ mid.take (i - pre.length)) = awaitsAt n pre := by
                simp [awaitsAt, hsub]
              simp [recordAt, cs', hn, hsub, haw]
            rw [hrec_mid nm₁ h1] at hp1
            rw [hrec_mid nm₂ h2]
            exact huniq_all pre.length nm₁ nm₂ p hne hp1
          · rw [hrec_ne_post i nm₁ (by omega) h1] at hp1
            rw [hrec_ne_post i nm₂ (by omega) h2]
            exact huniq_all (i - 3) nm₁ nm₂ p hne hp1
  -- 5. Active OPEN collision check
  · intro i n y t0 l b r p hi hy hp n' hne
    by_cases hlt : i < pre.length
    · have hi0 : (pre ++ post)[i]? = some (.conn n y) := by
        rw [List.getElem?_append_left hlt]
        rw [List.append_assoc, List.getElem?_append_left hlt] at hi; exact hi
      have hn_ne : n ≠ nm := fun h => hfresh_pre (h ▸ mem_names_of_getElem?_conn
        (by rw [List.append_assoc, List.getElem?_append_left hlt] at hi; exact hi))
      by_cases hn' : n' = nm
      · subst hn'; rw [hnm_tcbs_nil i]; simp
      · have htake : (pre ++ mid ++ post).take i = (pre ++ post).take i := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlt),
              List.take_append_of_le_length (Nat.le_of_lt hlt)]
        rw [htake] at hp
        simp only [cs', hn_ne, ↓reduceIte] at hp
        rw [hrec_ne_pre i n' (Nat.le_of_lt hlt) hn']
        exact hact_all i n y t0 l b r p hi0 hy hp n' hne
    · by_cases hmid : i < pre.length + 3
      · have hcases : i = pre.length ∨ i = pre.length + 1 ∨ i = pre.length + 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hi
          simp [mid] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have htake : (pre ++ mid ++ post).take pre.length = pre := by
            rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          rw [htake] at hp ⊢
          have hp' : x.pair = some p ∨ p = inc.pair := by
            rcases hp with hx | ⟨c, hc, hcp⟩
            · exact Or.inl hx
            · have hsub : subLog nm pre = [] := subLog_eq_nil_of_not_mem_names hfresh_pre
              simp only [cs', ↓reduceIte, hsub, List.length_nil, incAt, hown, List.length_cons,
                Nat.zero_lt_succ, ↓reduceIte, Option.some.injEq] at hc
              subst hc; exact Or.inr hcp.symm
          have hrn' : recordAt cs' pre n' = recordAt cs pre n' := by
            simp [recordAt, cs', hne]
          rw [hrn']
          exact hact t0 l b r p hy hp' n' hne
        · rw [List.append_assoc, List.getElem?_append_right (by omega)] at hi
          have : pre.length + 1 - pre.length = 1 := by omega
          rw [this] at hi; simp [mid, r1] at hi
          obtain ⟨-, rfl⟩ := hi; simp [r1] at hy
        · rw [List.append_assoc, List.getElem?_append_right (by omega)] at hi
          have : pre.length + 2 - pre.length = 2 := by omega
          rw [this] at hi; simp [mid, r2] at hi
          obtain ⟨-, rfl⟩ := hi; simp [r2] at hy
      · have hi_post : post[i - (pre.length + 3)]? = some (.conn n y) := by
          rw [List.getElem?_append_right (by simp [hmid_len]; omega)] at hi
          simpa [List.length_append, hmid_len] using hi
        have ⟨_, ha⟩ := hpost_own _ (List.mem_of_getElem? hi_post)
        exact False.elim (own_hostEv_no_user ha hy)
  -- 6. Pairwise timestamps
  · rw [List.pairwise_append] at hpw
    rw [List.pairwise_append, List.pairwise_append]
    have hmid_time : ∀ e ∈ mid, e.time = some t := by
      intro e he
      simp only [mid, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simpa [HostEv.time] using htime_x
      · rfl
      · rfl
    refine ⟨⟨hpw.1, ?_, fun a ha b hb ta tb hta htb => ?_⟩, hpw.2.1, fun a ha b hb ta tb hta htb => ?_⟩
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
      · intro b hb ta tb hta htb
        simp only [HostEv.time] at hta; rw [htime_x] at hta; cases hta
        have := hmid_time b (List.mem_cons_of_mem _ hb); rw [this] at htb; cases htb; exact Nat.le_refl _
      · intro b hb ta tb hta htb
        rw [List.mem_singleton] at hb; subst hb
        simp [r1, r2, HostEv.time, Ev.time, Entry.time, Event.time] at hta htb; omega
    · rw [hmid_time b hb] at htb; cases htb
      exact hpre_le a ha ta hta
    · rcases List.mem_append.mp ha with ha' | ha'
      · exact hpw.2.2 a ha' b hb ta tb hta htb
      · rw [hmid_time a ha'] at hta; cases hta
        exact hpost_ge b hb tb htb
  -- 7. AckDeadlinesOk for [inc]
  · intro c hc; rw [List.mem_singleton] at hc; subst hc
    rw [hinc_proto]
    intro i j r _ hi; cases i <;> simp at hi
  -- 8. IncLive Inc.Finished for [inc]
  · exact ⟨fun _ => hfin, trivial⟩

/-! ## `Agreed`-independence of protocol core state & `recordAt` -/

theorem sndStep_core_indep (a₁ a₂ : Agreed) (st₁ st₂ : SndState) (pe : List Event × Event)
    (hiss : st₁.iss = st₂.iss) (huna : st₁.una = st₂.una)
    (hnxt : st₁.nxt = st₂.nxt) (hsa : st₁.synAcked = st₂.synAcked) :
    (sndStep a₁ st₁ pe).iss = (sndStep a₂ st₂ pe).iss ∧
    (sndStep a₁ st₁ pe).una = (sndStep a₂ st₂ pe).una ∧
    (sndStep a₁ st₁ pe).nxt = (sndStep a₂ st₂ pe).nxt ∧
    (sndStep a₁ st₁ pe).synAcked = (sndStep a₂ st₂ pe).synAcked := by
  rcases pe with ⟨p, e⟩
  cases e with
  | sent x =>
    dsimp only [sndStep]
    have hka : keepAliveForm st₁ x.seg = keepAliveForm st₂ x.seg := by
      simp [keepAliveForm, hiss, huna, hnxt, hsa]
    rw [hka]
    by_cases hrf : (x.seg.header.flags.rst || keepAliveForm st₂ x.seg) = true
    · simp only [hrf, ↓reduceIte]; exact ⟨hiss, huna, hnxt, hsa⟩
    · simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      rw [hiss]
      cases st₂.iss with
      | none =>
        by_cases hs : x.seg.isSyn = true <;> simp [hs, hiss, huna, hnxt, hsa]
      | some _ =>
        simp [huna, hnxt, hsa]
  | received r =>
    dsimp only [sndStep]
    simp only [hiss, huna, hnxt, hsa]
    by_cases h1 : (r.d.action == RxAction.process && r.seg.header.flags.ack && st₂.iss.isSome) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (r.d.action == RxAction.process && r.seg.isInitialSyn && st₂.iss.isSome && st₁.wnd.isNone) = true <;>
      by_cases h3 : (r.d.action == RxAction.process && r.seg.isInitialSyn && st₂.iss.isSome && st₂.wnd.isNone) = true <;>
      simp [h2, h3, hiss, huna, hnxt, hsa]
  | _ => exact ⟨hiss, huna, hnxt, hsa⟩

theorem sndState_core_indep (a₁ a₂ : Agreed) (tr : List Event) :
    (sndState a₁ tr).iss = (sndState a₂ tr).iss ∧
    (sndState a₁ tr).una = (sndState a₂ tr).una ∧
    (sndState a₁ tr).nxt = (sndState a₂ tr).nxt ∧
    (sndState a₁ tr).synAcked = (sndState a₂ tr).synAcked := by
  unfold sndState
  suffices ∀ (xs : List (List Event × Event)) (st₁ st₂ : SndState),
      st₁.iss = st₂.iss → st₁.una = st₂.una → st₁.nxt = st₂.nxt → st₁.synAcked = st₂.synAcked →
      (xs.foldl (sndStep a₁) st₁).iss = (xs.foldl (sndStep a₂) st₂).iss ∧
      (xs.foldl (sndStep a₁) st₁).una = (xs.foldl (sndStep a₂) st₂).una ∧
      (xs.foldl (sndStep a₁) st₁).nxt = (xs.foldl (sndStep a₂) st₂).nxt ∧
      (xs.foldl (sndStep a₁) st₁).synAcked = (xs.foldl (sndStep a₂) st₂).synAcked from
    this (withPrefix tr) SndState.init SndState.init rfl rfl rfl rfl
  intro xs
  induction xs with
  | nil => intro st₁ st₂ h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  | cons pe rest ih =>
    intro st₁ st₂ h1 h2 h3 h4
    obtain ⟨g1, g2, g3, g4⟩ := sndStep_core_indep a₁ a₂ st₁ st₂ pe h1 h2 h3 h4
    exact ih _ _ g1 g2 g3 g4

theorem established_indep (a₁ a₂ : Agreed) (tr : List Event) :
    established a₁ tr = established a₂ tr := by
  unfold established
  rw [(sndState_core_indep a₁ a₂ tr).2.2.2]

theorem phase_indep (a₁ a₂ : Agreed) (tr : List Event) :
    phase a₁ tr = phase a₂ tr := by
  unfold phase
  rw [established_indep a₁ a₂ tr]

theorem synced_indep (a₁ a₂ : Agreed) (tr : List Event) :
    synced a₁ tr = synced a₂ tr := by
  unfold synced
  rw [phase_indep a₁ a₂ tr]

theorem abortMayRst_indep (a₁ a₂ : Agreed) (tr : List Event)
    (h1 : closing a₁ tr = closing a₂ tr)
    (h2 : lastAck a₁ tr = lastAck a₂ tr)
    (h3 : timeWait a₁ tr = timeWait a₂ tr) :
    abortMayRst a₁ tr = abortMayRst a₂ tr := by
  unfold abortMayRst
  rw [synced_indep a₁ a₂ tr, h1, h2, h3]

end TcpLayerTopHandshakeOnTime

