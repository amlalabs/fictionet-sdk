import RfcFormTcpCalls.PathAndReceive
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import LayerRfc
import Pool
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import LayerDeferred

/-! # A host log with no connection

`HostNoConnOk`: every event of a `HostForm` log is allowed with nothing held, at every MMS_S
(none of these events reads it), and names no
connection, listener or cookie. Such a log names nothing, keeps its unmatched-ICMP and
challenge-throttle clauses, and, with non-decreasing times, is finished
(`hostFinished_of_noConn`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

def HostNoConnOk (hl : List (TcpProtoSpec.HostForm.HostEv Msg)) : Prop :=
  ∀ e ∈ hl,
    (match e with
      | .conn .. | .listen .. | .refused .. | .cookie .. | .cookieHeld .. => False
      | _ => True) ∧
    ∀ mmsS, TcpProtoSpec.HostForm.EvOk mmsS (fun _ => []) [] e

theorem names_nil_of_noConn {hl : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (h : HostNoConnOk hl) : TcpProtoSpec.HostForm.names hl = [] := by
  induction hl with
  | nil => rfl
  | cons e rest ih =>
    have he := (h e List.mem_cons_self).1
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases e with
    | conn _ _ | cookie _ _ _ | cookieHeld _ _ => exact he.elim
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ | dropped _ _ _ =>
      exact hrest

private theorem hostNoConnOk_take {hl : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (h : HostNoConnOk hl) (i : Nat) : HostNoConnOk (hl.take i) :=
  fun e he => h e (List.mem_of_mem_take he)

theorem unmatchedIcmp_of_noConn {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (closed : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l)) :
    TcpProtoSpec.HostCalls.UnmatchedIcmpOk cfgOf secret tolPpm cfg l cookies := by
  intro i _ _ _ _ pair _ cs _
  have closedPrefix : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l.take i)) := by
    intro event member
    apply closed event
    rw [← List.take_append_drop i l, TcpProtoSpec.HostCalls.toHostLog_append]
    exact List.mem_append_left _ member
  simp [TcpProtoSpec.HostForm.held, names_nil_of_noConn closedPrefix]

theorem hostThrottle_of_noConn {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (closed : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l)) :
    TcpProtoSpec.HostCalls.HostChallengeThrottleOk cfgOf secret tolPpm cfg l cookies := by
  apply TcpProtoSpec.HostCalls.hostChallengeThrottleOk_of_none
  intro _ nm event _ _ member _
  exact (closed (.conn nm event) (List.mem_of_getElem? member)).1.elim

/-- The last two rules of the call form for a host with no connection: no segment of a
connection is refused for its size, and what the log says of a RECEIVE the host refused
(`recv`) stands. -/
theorem pathLimit_of_noConn {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (closed : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (recv : TcpProtoSpec.HostCalls.HostReceiveRefusedOk l
      fun _ _ => False) :
    TcpProtoSpec.HostCalls.PathAndReceiveOk cfgOf secret tolPpm cfg l cookies
      fun _ _ => False := by
  refine ⟨?_, recv⟩
  intro i x member _ _
  have logged : TcpProtoSpec.HostCalls.toHostLog [x] ⊆ TcpProtoSpec.HostCalls.toHostLog l := by
    intro e he
    obtain ⟨pre, post, split⟩ := List.append_of_mem (List.mem_of_getElem? member)
    rw [split, show pre ++ x :: post = pre ++ ([x] ++ post) from rfl,
      TcpProtoSpec.HostCalls.toHostLog_append, TcpProtoSpec.HostCalls.toHostLog_append]
    exact List.mem_append_right _ (List.mem_append_left _ he)
  cases x with
  | pathLimited nm pair t limit tx more lost =>
    exact (closed (.conn nm ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩)
      (logged (by cases lost <;> simp [TcpProtoSpec.HostCalls.toHostLog]))).1.elim
  | unsentSeg nm pair tx more _ =>
    exact (closed (.conn nm ⟨some pair, none, .entry (.sent tx more)⟩)
      (logged (by simp [TcpProtoSpec.HostCalls.toHostLog]))).1.elim
  | _ => trivial

private theorem evOk_of_names_nil {mmsS : TcpProtoSpec.IpVersion → Nat} {pre : List (TcpProtoSpec.HostForm.HostEv Msg)}
    (hn : TcpProtoSpec.HostForm.names pre = []) {e : TcpProtoSpec.HostForm.HostEv Msg}
    (hne : match e with
      | .conn .. | .listen .. | .refused .. | .cookie .. | .cookieHeld .. => False
      | _ => True)
    (hok : TcpProtoSpec.HostForm.EvOk mmsS (fun _ => []) [] e) {dropSynFin : Bool} :
    TcpProtoSpec.HostForm.EvOk mmsS (fun _ => []) pre e dropSynFin := by
  have hheld : TcpProtoSpec.HostForm.held (fun _ => []) pre = ⟨[], []⟩ := by
    simp [TcpProtoSpec.HostForm.held, hn]
  cases e with
  | conn _ _ | listen _ _ _ _ | refused _ _ _ _ | cookie _ _ _ | cookieHeld _ _ => exact hne.elim
  | closed _ _ _ =>
    simp only [TcpProtoSpec.HostForm.EvOk, hheld]
    simpa [TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostForm.held,
      TcpProtoSpec.HostForm.names] using hok
  | ignored _ _ =>
    simp only [TcpProtoSpec.HostForm.EvOk, hheld]
    simpa [TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostForm.held,
      TcpProtoSpec.HostForm.names] using hok
  | discarded _ _ _ _ _ => exact hok
  | dropped _ _ cause =>
    cases cause
    rcases hok.2.2.2.2.2.2.2 with ⟨_, _, _, hw, _⟩ | ⟨_, _, _, _, hk⟩
    · simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names] at hw
    · obtain ⟨_, hk, _⟩ := hk
      simp [TcpProtoSpec.HostForm.kept, TcpProtoSpec.HostForm.names] at hk

private theorem pairwise_toHostLog {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l) :
    List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb)
      (TcpProtoSpec.HostCalls.toHostLog l) := by
  induction l with
  | nil => exact .nil
  | cons e rest ih =>
    rw [TcpProtoSpec.HostCalls.NonDecreasing, List.pairwise_cons] at hnd
    have hmem_time : ∀ x ∈ TcpProtoSpec.HostCalls.toHostLog rest,
        HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) →
        ∃ c ∈ rest, c.time = x.time := by
      intro x hx hncr
      clear ih hnd e hnc
      induction rest with
      | nil => cases hx
      | cons y ys ihy =>
        cases y with
        | host he =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.host he, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | closedOwe t a r bs =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.closedOwe t a r bs, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | listenOwe t nm a r bs =>
          simp only [TcpProtoSpec.HostCalls.toHostLog, List.mem_cons] at hx
          rcases hx with hx' | hx'
          · rw [hx']; exact ⟨.listenOwe t nm a r bs, List.mem_cons_self, rfl⟩
          · obtain ⟨c, hc, ht⟩ := ihy hx' (fun z hz => hncr z (List.mem_cons_of_mem _ hz))
            exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
        | connRstOwe _ _ _ _ _ _ _ | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _
        | queueReport _ _ _ | negativeAdvice _ _ _ | unsentSeg _ _ _ _ _ | release _ _ _
        | cookieOwe _ _ _ _ =>
          exact (hncr _ List.mem_cons_self).1.elim
        | pathLimited nm pair t limit _ _ =>
          exact (hncr (.conn nm ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩)
            (by simp [TcpProtoSpec.HostCalls.toHostLog])).1.elim
        | sendReply _ _ _ _ | unsentReply _ _ _ _ _
        | sendConnReply _ _ _ _ _ | unsentConnReply _ _ _ _ _ _
        | flushAbort _ _ | deferred _ _ | pullReport _ _ _ | droppedReply _
        | unmatchedIcmp _ _ | unmatchedPath _ _ _ _ _
        | hostRefused _ _ _ | localSetting _ _ | clockTick _ | upperRefusal _ | resolution _ =>
          obtain ⟨c, hc, ht⟩ := ihy hx hncr
          exact ⟨c, List.mem_cons_of_mem _ hc, ht⟩
    cases e with
    | host he =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | closedOwe t a r bs =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | listenOwe t nm a r bs =>
      have hncr : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog rest) :=
        fun z hz => hnc z (List.mem_cons_of_mem _ hz)
      refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih hncr hnd.2)
      obtain ⟨c, hc, hct⟩ := hmem_time b hb hncr
      exact hnd.1 c hc ta tb hta (hct.trans htb)
    | connRstOwe _ _ _ _ _ _ _ | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _
    | queueReport _ _ _ | negativeAdvice _ _ _ | unsentSeg _ _ _ _ _ | release _ _ _
    | cookieOwe _ _ _ _ =>
      exact (hnc _ List.mem_cons_self).1.elim
    | pathLimited nm pair t limit _ _ =>
      exact (hnc (.conn nm ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩)
        (by simp [TcpProtoSpec.HostCalls.toHostLog])).1.elim
    | sendReply _ _ _ _ | unsentReply _ _ _ _ _
    | sendConnReply _ _ _ _ _ | unsentConnReply _ _ _ _ _ _
    | flushAbort _ _ | deferred _ _ | pullReport _ _ _ | droppedReply _
    | unmatchedIcmp _ _ | unmatchedPath _ _ _ _ _
    | hostRefused _ _ _ | localSetting _ _ | clockTick _ | upperRefusal _ | resolution _ =>
      exact ih hnc hnd.2

theorem hostFinished_of_noConn {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l) :
    (TcpProtoSpec.HostForm.form Msg cfgOf secret tolPpm cfg).Finished
      (TcpProtoSpec.HostCalls.toHostLog l) := by
  have hnames := names_nil_of_noConn hnc
  refine ⟨fun _ => [], ⟨(fun nm hm => by rw [hnames] at hm; cases hm), ?_⟩,
    ⟨(fun nm hm => by rw [hnames] at hm; cases hm),
     (fun nm hm => by rw [hnames] at hm; cases hm)⟩⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, pairwise_toHostLog hnc hnd, ?_⟩
  · intro i e hi
    have hmem : e ∈ TcpProtoSpec.HostCalls.toHostLog l := List.mem_of_getElem? hi
    obtain ⟨hne, hok⟩ := hnc e hmem
    exact evOk_of_names_nil (names_nil_of_noConn (hostNoConnOk_take hnc i)) hne (hok _)
  · intro i nm x hi
    have hmem : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro i t lw la hi
    have hmem : TcpProtoSpec.HostForm.HostEv.refused t lw la .portInUse ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro i nm₁ nm₂ p _ hp
    simp [TcpProtoSpec.HostForm.recordAt, TcpProtoSpec.HostForm.stateOf,
      TcpProtoSpec.HostForm.current] at hp
  · intro i nm x _ _ _ _ _ hi
    have hmem : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog l :=
      List.mem_of_getElem? hi
    exact (hnc _ hmem).1.elim
  · intro nm hm
    rw [hnames] at hm; cases hm
  · refine ⟨fun i nm x _ found => (hnc _ (List.mem_of_getElem? found)).1.elim, ?_⟩
    unfold TcpProtoSpec.HostForm.CookieOpensOk
    exact ⟨fun i nm x _ _ found => (hnc _ (List.mem_of_getElem? found)).1.elim,
      fun i nm x _ found => (hnc _ (List.mem_of_getElem? found)).1.elim⟩

end TcpLayerTop
