import RfcFormTcpCalls.LastRules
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataKept

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Frozen `Kept`, `At`, `NonDecreasing`, `owedQueue`, and `OnTime` helpers for Phase 2 (`Data`)

Provides reusable, invariant-clean step lemmas over `TcpProtoSpec.HostCalls.form`,
`TcpProtoSpec.HostCalls.tcpReading`, and `Machines.Calls.Kept`:
* Timestamp / clock helpers: `latest_le_clock`, `now_le_clock`,
  `latest_le_append_left`, `latest_append_eq`, `time_le_latest_of_mem`,
  `time_le_clock_of_mem`, `nonDecreasing_snoc`, `nonDecreasing_append_at`.
* `owedQueue` helpers: `owedQueue_snoc_host`, `owedQueue_snoc_hostRefused`,
  `owedQueue_append_hosts`.
* `Kept` step lemmas: `kept_step`, `kept_snoc_hostRefused`,
  `kept_snoc_call_refused`, `kept_snoc_call_send`, `kept_snoc_call_receive`,
  `kept_snoc_arrive_burst`.
* `OnTime` base case: `onTime_snoc_hostRefused` (zero-change `ext` reuse for
  stale/closed/invalid-handle `host_send`/`host_receive` refusals).
-/

private theorem forall2_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

/-! ## Clock, `latest`, `At`, and `NonDecreasing` helpers -/

theorem latest_le_clock {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (now : U64) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
  Nat.le_max_right _ _

theorem latest_append_eq {E B U W D : Type} (r : Rfc E B U W D) (l es : List E) :
    r.latest (l ++ es) = max (r.latest l) (r.latest es) := by
  induction l with
  | nil => simp [Rfc.latest]
  | cons a t ih =>
    simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]

theorem time_le_latest_of_mem {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {e : CallsEv Msg} {te : Nat}
    (he : e ∈ l) (ht : e.time = some te) :
    te ≤ (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l :=
  HostCalls.latest_ge_of_mem he ht

theorem time_le_clock_of_mem {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {e : CallsEv Msg} {te : Nat} (now : U64)
    (he : e ∈ l) (ht : e.time = some te) :
    te ≤ (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
  Nat.le_trans (time_le_latest_of_mem he ht) (latest_le_clock l now)

theorem nonDecreasing_snoc {Message : Type} {l : List (CallsEv Message)} {ev : CallsEv Message} {t : Nat}
    (hnd : NonDecreasing l)
    (hle : ∀ e ∈ l, ∀ te, e.time = some te → te ≤ t)
    (ht : ∀ te, ev.time = some te → te = t) :
    NonDecreasing (l ++ [ev]) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb ta tb hta htb
  simp only [List.mem_singleton] at hb; subst hb
  rw [ht tb htb]
  exact hle a ha ta hta

theorem nonDecreasing_append_at {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {t : Nat}
    (hnd : NonDecreasing l)
    (hle : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (hat : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).At t es) :
    NonDecreasing (l ++ es) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, ?_, ?_⟩
  · induction es with
    | nil => exact List.Pairwise.nil
    | cons a rest ih =>
      refine List.Pairwise.cons ?_ (ih (fun e he => hat e (List.mem_cons_of_mem _ he)))
      intro b hb ta tb hta htb
      have h1 : ta = t := hat a List.mem_cons_self ta hta
      have h2 : tb = t := hat b (List.mem_cons_of_mem _ hb) tb htb
      omega
  · intro a ha b hb ta tb hta htb
    have htb_eq : tb = t := hat b hb tb htb
    rw [htb_eq]
    exact Nat.le_trans (time_le_latest_of_mem ha hta) hle

theorem latest_snoc_at {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {t : Nat}
    (hle : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (ht : ev.time = some t) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) = t := by
  rw [latest_append_eq]
  have h1 : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest [ev] = t := by
    simp [Rfc.latest, tcpHostForm, HostCalls.form, ht]
  rw [h1]
  exact Nat.max_eq_right hle

/-! ## `owedState`, `pendingReports`, and `AckDeferredBelow` helpers -/

theorem owedState_snoc_host {Message : Type} {l : List (CallsEv Message)} {st : OwedState}
    {e : HostEv Message}
    (hq : owedState l = some st) (hnd : noDeferredReply e = true) :
    owedState (l ++ [.host e]) = some st := by
  unfold owedState at hq ⊢
  rw [owedFrom_append, hq]
  simp [owedFrom, HostCalls.owedStep, hnd]

theorem owedState_snoc_hostRefused {Message : Type} {l : List (CallsEv Message)} {st : OwedState}
    (t : Nat) (ask : Above) (why : CallError)
    (hq : owedState l = some st) :
    owedState (l ++ [.hostRefused t ask why]) = some st := by
  unfold owedState at hq ⊢
  rw [owedFrom_append, hq]
  rfl

theorem pendingReports_snoc_host {Message : Type} {l : List (CallsEv Message)}
    {prs : List (Nat × Report)} {e : HostEv Message}
    (hp : pendingReports l = some prs) :
    pendingReports (l ++ [.host e]) = some prs := by
  unfold pendingReports at hp ⊢
  rw [pendingReportsFrom_append, hp]
  rfl

theorem pendingReports_snoc_hostRefused {Message : Type} {l : List (CallsEv Message)}
    {prs : List (Nat × Report)} (t : Nat) (ask : Above) (why : CallError)
    (hp : pendingReports l = some prs) :
    pendingReports (l ++ [.hostRefused t ask why]) = some prs := by
  unfold pendingReports at hp ⊢
  rw [pendingReportsFrom_append, hp]
  rfl

export TcpLayerTopHandshakeSpecs
  (ackDeferredBelow_mono ackDeadlinesOkCalls_mono finishedAckOkCalls_mono incFinishedCalls_mono)

/-! ## Generic and specialized `Kept` step lemmas -/

theorem kept_step {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
    {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {l es : List E} {h hs : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (hk : Kept r rd l h)
    (hallowed : r.Allowed (l ++ es))
    (hbelow : es.flatMap r.below = tookBelow rd h hs)
    (habove : es.flatMap r.above = tookAbove rd h hs)
    (hup : List.Forall₂ rd.up (ups hs) (es.flatMap r.up))
    (hdown : List.Forall₂ rd.down (downs hs) (es.flatMap r.down)) :
    Kept r rd (l ++ es) (h ++ hs) where
  allowed := hallowed
  below := by
    rw [List.flatMap_append, hk.below, tookBelow_append, List.nil_append, hbelow]
  above := by
    rw [List.flatMap_append, hk.above, tookAbove_append, List.nil_append, habove]
  up := by
    rw [ups_append, Rfc.madeUp, List.flatMap_append]
    exact forall2_append hk.up hup
  down := by
    rw [downs_append, Rfc.madeDown, List.flatMap_append]
    exact forall2_append hk.down hdown

private theorem unmatchedIcmpOk_insert_refusal {receiveBytes : Nat → Usize}
    {key : Std.Array U8 32#usize} {l ext : List (CallsEv Msg)}
    (t : Nat) (ask : Above) (why : CallError)
    (h : UnmatchedIcmpOk (tcpNamedConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig (l ++ ext) (tcpCookieTags cookieKey)) :
    UnmatchedIcmpOk (tcpNamedConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ [.hostRefused t ask why] ++ ext) (tcpCookieTags cookieKey) := by
  intro i ti e he hp pair hpair cs hreads
  by_cases hleft : i < l.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hleft] at he
    rw [List.take_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (Nat.le_of_lt hleft)] at hreads ⊢
    have hkept := h i ti e (by rwa [List.getElem?_append_left hleft]) hp pair hpair cs
      (by rwa [List.take_append_of_le_length (Nat.le_of_lt hleft)])
    rwa [List.take_append_of_le_length (Nat.le_of_lt hleft)] at hkept
  · by_cases hself : i = l.length
    · subst i
      rw [List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self] at he
      cases he
    · have hright : (l ++ [CallsEv.hostRefused t ask why]).length ≤ i := by simp; omega
      have he' : (l ++ ext)[i - 1]? = some (.unmatchedIcmp ti e) := by
        rw [List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right hright] at he
        simp only [List.length_append, List.length_singleton] at he
        rwa [show i - 1 - l.length = i - (l.length + 1) by omega]
      have htakes : toHostLog ((l ++ [CallsEv.hostRefused t ask why] ++ ext).take i) =
          toHostLog ((l ++ ext).take (i - 1)) := by
        rw [List.take_append, List.take_of_length_le hright,
          List.take_append, List.take_of_length_le (show l.length ≤ i - 1 by omega)]
        simp only [List.length_append, List.length_singleton, toHostLog_append, toHostLog,
          List.nil_append, List.append_nil]
        rw [show i - (l.length + 1) = i - 1 - l.length by omega]
      rw [htakes] at hreads ⊢
      exact h _ ti e he' hp pair hpair cs hreads

theorem kept_snoc_hostRefused {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hk : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (now : U64) (q : HostQ) (err : fictionet_interface_streams.tcp.TcpError)
    (why : CallError) (out' : List U8) (nm : Nat)
    (herr : tcpErrorMatches err why)
    (hask_call : ∃ c, tcpReading.above (ups h) (.call q) = .call nm c)
    (given : tcpReading.above (ups h) (.call q) = .call nm .receive →
      why = .connectionDoesNotExist) :
    let t := (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let ev : CallsEv Msg := .hostRefused t (tcpReading.above (ups h) (.call q)) why
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
      (h ++ [.above (.call q), .up (.answer (.Refused err, out'))]) ∧
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).At t [ev] := by
  intro t ev
  obtain ⟨c, hc⟩ := hask_call
  have hnd : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc hk.allowed.2.2.2.1 (fun e he te ht => time_le_clock_of_mem now he ht) (fun _ ht => by cases ht; rfl)
  obtain ⟨st0, hst0⟩ := hk.allowed.2.1
  obtain ⟨prs0, hprs0⟩ := hk.allowed.2.2.1
  have hallowed : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ [ev]) := by
    have hto : toHostLog (l ++ [ev]) = toHostLog l := by
      rw [toHostLog_append]; simp [ev, toHostLog]
    refine ⟨?_, ⟨st0, owedState_snoc_hostRefused t _ why hst0⟩,
      ⟨prs0, pendingReports_snoc_hostRefused t _ why hprs0⟩, hnd, ?_, ?_⟩
    · exact allowedReading_append hk.allowed.1 rfl
    · exact unmatchedIcmpOk_append hk.allowed.2.2.2.2.1 (by
        intro x hx ti e
        rw [List.mem_singleton] at hx
        subst x
        exact fun contra => nomatch contra)
    · exact ⟨by simpa only [HostChallengeThrottleOk, hto] using hk.allowed.2.2.2.2.2.1,
        lastRulesOk_snoc_hostRefused hk.allowed.2.2.2.2.2.2 (by
          intro other asked
          rw [hc] at asked given
          obtain ⟨rfl, rfl⟩ := Above.call.inj asked
          exact ⟨given rfl, .inl trivial⟩)⟩
  refine ⟨kept_step hk hallowed ?_ ?_ ?_ ?_, ?_⟩
  · simp [tcpHostForm, HostCalls.form, CallsEv.below, ev, tookBelow]
  · simp [tcpHostForm, HostCalls.form, CallsEv.above, ev, tookAbove]
  · have hup_ev : CallsEv.up ev = [.user nm (.refused why)] := by
      simp only [ev, hc, CallsEv.up]
    simp only [ups, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asUp, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, tcpHostForm, HostCalls.form, hup_ev]
    exact List.Forall₂.cons (Or.inr ⟨nm, why, herr, rfl⟩) List.Forall₂.nil
  · simp [downs, Calls.Ev.asDown, tcpHostForm, HostCalls.form, CallsEv.down, ev]
  · intro e he t' ht
    simp only [List.mem_singleton] at he; subst he
    simp only [tcpHostForm, HostCalls.form, CallsEv.time, ev, Option.some.injEq] at ht
    exact ht.symm

theorem kept_snoc_call_refused {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hk : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (t : Nat) (q : HostQ) (nm : Nat) (call : UserCall)
    (err : fictionet_interface_streams.tcp.TcpError) (why : CallError) (out' : List U8)
    (herr : tcpErrorMatches err why)
    (hask : tcpReading.above (ups h) (.call q) = .call nm call.toAsk)
    (hallowed : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
      (l ++ [.host (.conn nm ⟨none, none, .entry (.refused t call why)⟩)])) :
    let ev : CallsEv Msg := .host (.conn nm ⟨none, none, .entry (.refused t call why)⟩)
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
      (h ++ [.above (.call q), .up (.answer (.Refused err, out'))]) ∧
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).At t [ev] := by
  intro ev
  refine ⟨kept_step hk hallowed ?_ ?_ ?_ ?_, ?_⟩
  · simp [tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below,
      TcpProtoSpec.Ev.below, ev, tookBelow]
  · simp [tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
      TcpProtoSpec.Ev.above, ev, tookAbove, hask]
  · simp only [ups, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asUp, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up,
      Tagged.up, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up, ev, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.map_cons, List.map_nil]
    exact List.Forall₂.cons (Or.inr ⟨nm, why, herr, rfl⟩) List.Forall₂.nil
  · simp [downs, Calls.Ev.asDown, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down,
      Tagged.down, ev]
  · intro e he t' ht
    simp only [List.mem_singleton] at he; subst he
    simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, TcpProtoSpec.Ev.time,
      Entry.time, ev, Option.some.injEq] at ht
    exact ht.symm

theorem kept_snoc_call_send {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hk : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (t : Nat) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize) (urgent : Bool)
    (data : Slice U8) (out' : List U8)
    (hallowed : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
      (l ++ [.host (.conn (tcpNameId nm) ⟨none, none, .entry (.user t (.send (tcpOcts data.val) urgent false))⟩)])) :
    let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry (.user t (.send (tcpOcts data.val) urgent false))⟩)
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
      (h ++ [.above (.call (.SendWritten nm count urgent, data)), .up (.answer (.Taken, out'))]) ∧
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).At t [ev] := by
  intro ev
  refine ⟨kept_step hk hallowed ?_ ?_ ?_ ?_, ?_⟩
  · simp [tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below,
      TcpProtoSpec.Ev.below, ev, tookBelow]
  · simp [tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
      TcpProtoSpec.Ev.above, UserCall.toAsk, ev, tookAbove, tcpReading]
  · simp only [ups, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asUp, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up,
      Tagged.up, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up, ev, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.map_cons, List.map_nil]
    exact List.Forall₂.cons ⟨tcpNameId nm, rfl⟩ List.Forall₂.nil
  · simp [downs, Calls.Ev.asDown, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down,
      Tagged.down, ev]
  · intro e he t' ht
    simp only [List.mem_singleton] at he; subst he
    simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, TcpProtoSpec.Ev.time,
      Entry.time, ev, Option.some.injEq] at ht
    exact ht.symm

theorem kept_snoc_call_receive {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hk : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (t : Nat) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (data : Slice U8) (out' : List U8) (n : Usize)
    (hallowed : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
      (l ++ [.host (.conn (tcpNameId nm) ⟨none, none, .entry (.user t (.receive (tcpOcts (out'.take n.val))))⟩)])) :
    let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry (.user t (.receive (tcpOcts (out'.take n.val))))⟩)
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
      (h ++ [.above (.call (.ReceiveRead nm count, data)), .up (.answer (.Received n, out'))]) ∧
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).At t [ev] := by
  intro ev
  refine ⟨kept_step hk hallowed ?_ ?_ ?_ ?_, ?_⟩
  · simp [tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below,
      TcpProtoSpec.Ev.below, ev, tookBelow]
  · simp [tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
      TcpProtoSpec.Ev.above, UserCall.toAsk, ev, tookAbove, tcpReading]
  · simp only [ups, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asUp, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up,
      Tagged.up, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up, ev, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.map_cons, List.map_nil]
    exact List.Forall₂.cons ⟨tcpNameId nm, rfl⟩ List.Forall₂.nil
  · simp [downs, Calls.Ev.asDown, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down,
      Tagged.down, ev]
  · intro e he t' ht
    simp only [List.mem_singleton] at he; subst he
    simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, TcpProtoSpec.Ev.time,
      Entry.time, ev, Option.some.injEq] at ht
    exact ht.symm

theorem kept_snoc_arrive_burst {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l burst : List (CallsEv Msg)} {h : List LayerEv}
    (hk : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (b : Bl) (nm : Nat) (p : Lookup.Pair Address) (x : Rx) (m : RecvMore)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment p.remoteSocket.address p.localSocket.address (x.input m)))
    (hburst_below : burst.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).below = [])
    (hburst_above : burst.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).above = [])
    (hburst_up : burst.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).up = [])
    (hburst_down : burst.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).down = [])
    (hallowed : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
      (l ++ (.host (.conn nm ⟨some p, none, .entry (.received x m)⟩) :: burst))) :
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ (.host (.conn nm ⟨some p, none, .entry (.received x m)⟩) :: burst))
      (h ++ [.below b]) := by
  refine kept_step hk hallowed ?_ ?_ ?_ ?_
  · rw [List.flatMap_cons, hburst_below, List.append_nil]
    simp [tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls, HostEv.below, Tagged.below,
      TcpProtoSpec.Ev.below, tookBelow, hb]
  · rw [List.flatMap_cons, hburst_above, List.append_nil]
    simp [tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
      TcpProtoSpec.Ev.above, tookAbove]
  · rw [List.flatMap_cons, hburst_up, List.append_nil]
    simp only [ups, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asUp,
      tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up,
      TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up, Bool.false_eq_true, ↓reduceIte,
      List.map_nil, List.nil_append]
    exact List.Forall₂.nil
  · rw [List.flatMap_cons, hburst_down, List.append_nil]
    simp only [downs, List.filterMap_cons, List.filterMap_nil, Calls.Ev.asDown,
      tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down,
      TcpProtoSpec.Ev.down, List.map_nil]
    exact List.Forall₂.nil

/-! ## `OnTime` base case for `.hostRefused` -/

/-- The last three rules hold with a refusal the host makes by itself put inside the log, when
a RECEIVE it refuses is told that the connection does not exist. -/
private theorem lastRulesOk_insert_refused {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {l m : List (CallsEv Msg)} {t : Nat} {ask : Above} {why : CallError}
    (h : LastRulesOk cfgOf secret tolPpm cfg (l ++ m) cookies)
    (given : ∀ nm, ask = .call nm .receive → why = .connectionDoesNotExist) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ [.hostRefused t ask why] ++ m) cookies := by
  refine ⟨(pathLimitOk_insert_hostless (by rfl)).mpr h.1, fun i t' nm why' found => ⟨?_, .inl trivial⟩,
    (releaseClosesOk_insert_hostless rfl).mpr h.2.2⟩
  have old (listed : CallsEv.hostRefused t' (.call nm .receive) why' ∈ l ++ m) :
      why' = .connectionDoesNotExist := by
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp listed
    exact (h.2.1 j t' nm why' at_).1
  have listed := List.mem_of_getElem? found
  rw [List.mem_append, List.mem_append, List.mem_singleton] at listed
  rcases listed with (before | now) | after
  · exact old (List.mem_append_left _ before)
  · cases now
    exact given nm rfl
  · exact old (List.mem_append_right _ after)

theorem onTime_snoc_hostRefused {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} (now : U64) (ask : Above) (why : CallError)
    (given : ∀ nm, ask = .call nm .receive → why = .connectionDoesNotExist) :
    let r := tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    OnTime r l [.hostRefused t ask why] t t := by
  intro r t hrec
  obtain ⟨ext, hown, hfrom, hfin⟩ := hrec
  refine ⟨ext, hown, hfrom, ?_⟩
  rcases hfin with ⟨⟨cs, hreads, runs, hack, hlive⟩, howed, hprs, hnd, hicmp, hchallenge⟩
  have hsub : ∀ e ∈ l ++ ext, e ∈ l ++ [.hostRefused t ask why] ++ ext := by
    intro e he
    rcases List.mem_append.mp he with hl | hext
    · exact List.mem_append_left _ (List.mem_append_left _ hl)
    · exact List.mem_append_right _ hext
  have hto : toHostLog (l ++ [.hostRefused t ask why] ++ ext) = toHostLog (l ++ ext) := by
    rw [toHostLog_append, toHostLog_append, toHostLog_append]
    simp [toHostLog]
  refine ⟨?_, ?_, ?_, ?_, unmatchedIcmpOk_insert_refusal t ask why hicmp, ?_⟩
  · rw [hto]
    refine ⟨cs, hreads, (TimerRunsWhileKept.insert_hostless (e := .hostRefused t ask why) rfl (fun _ _ _ _ _ => nofun)).mpr runs,
      fun nm hnm c hc => ackDeadlinesOkCalls_mono hsub (hack nm hnm c hc),
      fun nm hnm => TcpLayerTopHandshakeSpecs.incLive_mono
        (fun _ => incFinishedCalls_mono hsub) _ (hlive nm hnm)⟩
  · unfold owedState at howed ⊢
    rw [owedFrom_append] at howed
    rw [owedFrom_append, owedFrom_append]
    cases hql : owedFrom OwedState.empty l with
    | none => rw [hql] at howed; cases howed
    | some st =>
      rw [hql] at howed
      simpa [owedFrom, HostCalls.owedStep] using howed
  · unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append] at hprs
    rw [pendingReportsFrom_append, pendingReportsFrom_append]
    cases hpl : pendingReportsFrom [] l with
    | none => rw [hpl] at hprs; cases hprs
    | some prs =>
      rw [hpl] at hprs
      simpa [pendingReportsFrom, HostCalls.reportsStep] using hprs
  · unfold NonDecreasing at hnd ⊢
    rw [List.pairwise_append] at hnd
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hnd.1, List.pairwise_singleton _ _, ?_⟩, hnd.2.1, ?_⟩
    · intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb; subst hb
      simp only [CallsEv.time, Option.some.injEq] at htb; subst htb
      exact time_le_clock_of_mem now ha hta
    · intro a ha b hb ta tb hta htb
      rcases List.mem_append.mp ha with ha | ha
      · exact hnd.2.2 a ha b hb ta tb hta htb
      · simp only [List.mem_singleton] at ha; subst ha
        simp only [CallsEv.time, Option.some.injEq] at hta; subst hta
        exact hfrom b hb tb htb
  · exact ⟨by simpa only [HostChallengeThrottleOk, hto] using hchallenge.1,
      lastRulesOk_insert_refused hchallenge.2 given⟩

#print axioms kept_step
#print axioms kept_snoc_hostRefused
#print axioms kept_snoc_call_refused
#print axioms kept_snoc_call_send
#print axioms kept_snoc_call_receive
#print axioms kept_snoc_arrive_burst
#print axioms onTime_snoc_hostRefused

end TcpLayerTopDataKept
