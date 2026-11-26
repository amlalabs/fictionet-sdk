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
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisU, htoL, hpw⟩ := hreads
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpw⟩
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
              | none =>
                rw [haw] at hh
                split at hh
                · simp at hh
                · split at hh <;> simp at hh
              | some w => exact mem_names_of_awaitsAt_some haw
            · simp at hh
      refine ⟨h1, h2, h3, l, by rwa [hheld], by unfold Holds at hh ⊢; rwa [hrec_mem i nm hmem], ?_⟩
      simpa only [tsForNewAt, cs', hmem, ↓reduceIte] using hok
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
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hn1 : n1 ∈ names log
    · by_cases hn2 : n2 ∈ names log
      · rw [hrec_mem i n1 hn1] at h1; rw [hrec_mem i n2 hn2] at h2
        exact hlisU i n1 n2 aw1 aw2 hne h1 h2
      · rw [hrec_nmem i n2 hn2] at h2; cases h2
    · rw [hrec_nmem i n1 hn1] at h1; cases h1
  · intro n hn idx c hget hend hns
    have hcs : cs' n = cs n := by simp [cs', hn]
    rw [hcs] at hget ⊢
    have h0 := htoL n hn idx c hget hend hns
    dsimp only at h0 ⊢
    obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log
      (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
    rw [htk] at h0 ⊢
    have hbe : ((∃ aw, awaitsAt n (log.take m) = some aw ∧ otherListenerAt cs' (log.take m) n aw) ↔
        (∃ aw, awaitsAt n (log.take m) = some aw ∧ otherListenerAt cs (log.take m) n aw)) := by
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_mem m nm' (mem_names_take hnm')], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_mem m nm' (mem_names_take hnm')], hov⟩
    cases h2 : (cs n)[idx + 1]? with
    | none => rw [h2] at h0; exact hbe.mpr h0
    | some d =>
      rw [h2] at h0
      exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩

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

