import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Cookie.Tag

/-! # The events of a `.process` arrival (`TcpLayerTopDataGeneralProcEvs`)

A `.process` arrival on record `nm` at time `t` logs `procEv nm p x m` (the
`.received x m` entry) and then `rest`, every one an internal event of `nm` at
`t` (`IsInternalConnEv`: `.rtt`, `.congestion`, `.wire (.cwndReduced _)`, a
queued report, negative advice). Facts about such a burst that read only its
shape: every host event it adds is a non-OPEN event of `nm` at `t`, so it adds
no record name, leaves every other record's events and every `awaitsAt` as
they were, and leaves the owed-reply state alone; without a queued report it
also leaves the pending reports alone.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataHostBurst

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralProcEvs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The `.received x m` event of record `nm` on pair `p`. -/
def procEv (nm : Nat) (p : Lookup.Pair Address) (x : Rx) (m : RecvMore) : CallsEv Msg :=
  .host (.conn nm ⟨some p, none, .entry (.received x m)⟩)

/-- A host event of record `nm` at time `t` that is not an OPEN. -/
def QuietOf (nm t : Nat) (he : HostEv Msg) : Prop :=
  ∃ tg : Tagged Msg, he = .conn nm tg ∧ tg.ev.isOpen = false ∧ tg.ev.time = some t

theorem quietOf_internal {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    ∀ h0 ∈ toHostLog [e], QuietOf nm t h0 := by
  rcases he with ⟨en, rfl, ht, hk⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · intro h0 hh0
    simp only [toHostLog, List.mem_singleton] at hh0
    subst hh0
    refine ⟨⟨none, none, .entry en⟩, rfl, ?_, by simp [Ev.time, ht]⟩
    rcases hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · intro h0 hh0
    simp only [toHostLog, List.mem_singleton] at hh0
    subst hh0
    exact ⟨⟨none, none, .entry (.report t r)⟩, rfl, rfl, rfl⟩
  · intro h0 hh0
    simp only [toHostLog, List.mem_singleton] at hh0
    subst hh0
    exact ⟨⟨some p, none, .entry (.negativeAdvice t)⟩, rfl, rfl, rfl⟩

theorem quietOf_procEv {nm : Nat} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore} :
    ∀ h0 ∈ toHostLog [procEv nm p x m], QuietOf nm x.t h0 := by
  intro h0 hh0
  simp only [procEv, toHostLog, List.mem_singleton] at hh0
  subst hh0
  exact ⟨⟨some p, none, .entry (.received x m)⟩, rfl, rfl, rfl⟩

/-- Every host event of the burst `procEv nm p x m :: rest` is a non-OPEN
event of `nm` at `x.t`. -/
theorem quietOf_burst {nm : Nat} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    {rest : List (CallsEv Msg)} (hrest : ∀ e ∈ rest, IsInternalConnEv nm x.t e) :
    ∀ h0 ∈ toHostLog (procEv nm p x m :: rest), QuietOf nm x.t h0 := by
  induction rest with
  | nil => exact quietOf_procEv
  | cons e rest ih =>
    intro h0 hh0
    have hsplit : toHostLog (procEv nm p x m :: e :: rest) =
        toHostLog [procEv nm p x m] ++ toHostLog [e] ++ toHostLog rest := by
      rw [show procEv nm p x m :: e :: rest = [procEv nm p x m] ++ [e] ++ rest from rfl,
        toHostLog_append, toHostLog_append]
    rw [hsplit, List.mem_append, List.mem_append] at hh0
    rcases hh0 with (hh0 | hh0) | hh0
    · exact quietOf_procEv h0 hh0
    · exact quietOf_internal (hrest e List.mem_cons_self) h0 hh0
    · have hrest' : ∀ e' ∈ rest, IsInternalConnEv nm x.t e' :=
        fun e' he' => hrest e' (List.mem_cons_of_mem _ he')
      have hall := ih hrest'
      have hsplit' : toHostLog (procEv nm p x m :: rest) =
          toHostLog [procEv nm p x m] ++ toHostLog rest := by
        rw [show procEv nm p x m :: rest = [procEv nm p x m] ++ rest from rfl, toHostLog_append]
      exact hall h0 (by rw [hsplit']; exact List.mem_append_right _ hh0)

theorem names_of_quiet {nm t : Nat} {L : List (HostEv Msg)} (h : ∀ h0 ∈ L, QuietOf nm t h0) :
    ∀ n ∈ names L, n = nm := by
  induction L with
  | nil => intro n hn; simp [names] at hn
  | cons a L ih =>
    obtain ⟨tg, rfl, -, -⟩ := h a List.mem_cons_self
    intro n hn
    simp only [names, List.mem_cons] at hn
    rcases hn with rfl | hn
    · rfl
    · exact ih (fun h0 hh0 => h h0 (List.mem_cons_of_mem _ hh0)) n hn

theorem subLog_of_quiet_ne {nm t n : Nat} {L : List (HostEv Msg)}
    (h : ∀ h0 ∈ L, QuietOf nm t h0) (hne : n ≠ nm) : subLog n L = [] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨tg, rfl, -, -⟩ := h a List.mem_cons_self
    have hne' : ¬ nm = n := fun e => hne e.symm
    simp only [subLog, hne', ↓reduceIte]
    exact ih (fun h0 hh0 => h h0 (List.mem_cons_of_mem _ hh0))

theorem awaitsAt_append_quiet {nm t n : Nat} {L L2 : List (HostEv Msg)}
    (h : ∀ h0 ∈ L2, QuietOf nm t h0) : awaitsAt n (L ++ L2) = awaitsAt n L := by
  induction L2 generalizing L with
  | nil => simp
  | cons a L2 ih =>
    obtain ⟨tg, rfl, hno, -⟩ := h a List.mem_cons_self
    rw [show L ++ HostEv.conn nm tg :: L2 = (L ++ [HostEv.conn nm tg]) ++ L2 by simp,
      ih (fun h0 hh0 => h h0 (List.mem_cons_of_mem _ hh0))]
    exact TcpLayerTopDataRfc.awaitsAt_snoc_nonOpen n nm L tg hno

theorem time_of_quiet {nm t : Nat} {L : List (HostEv Msg)} (h : ∀ h0 ∈ L, QuietOf nm t h0) :
    ∀ h0 ∈ L, ∀ ta, h0.time = some ta → ta = t := by
  intro h0 hh0 ta hta
  obtain ⟨tg, rfl, -, ht⟩ := h h0 hh0
  simp only [HostEv.time, ht, Option.some.injEq] at hta
  exact hta.symm

/-- The burst leaves the owed-reply state as it was. -/
theorem owedState_append_burst {nm : Nat} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    {rest : List (CallsEv Msg)} (hrest : ∀ e ∈ rest, IsInternalConnEv nm x.t e)
    (L : List (CallsEv Msg)) :
    owedState (L ++ procEv nm p x m :: rest) = owedState L := by
  unfold owedState
  rw [owedFrom_append]
  cases hL : owedFrom OwedState.empty L with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    have hgo : ∀ (st0 : OwedState) (es : List (CallsEv Msg)),
        (∀ e ∈ es, IsInternalConnEv nm x.t e) → owedFrom st0 es = some st0 := by
      intro st0 es hes
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp only [owedFrom, internalConnEv_owedStep st0 (hes e List.mem_cons_self)]
        exact ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
    show owedFrom st (procEv nm p x m :: rest) = some st
    simp only [owedFrom]
    exact hgo st rest hrest

private theorem pendingReportsFrom_internal_burst {nm t : Nat} {es : List (CallsEv Msg)}
    (hes : ∀ e ∈ es, IsInternalConnEv nm t e) (prs : List (Nat × Report)) :
    pendingReportsFrom prs es =
      pendingReportsFrom prs (es.filter fun e => match e with | .queueReport .. => true | _ => false) := by
  induction es generalizing prs with
  | nil => rfl
  | cons e rest ih =>
    have htail : ∀ e' ∈ rest, IsInternalConnEv nm t e' :=
      fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    rcases hes e List.mem_cons_self with ⟨en, rfl, _, _⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
    · exact ih htail prs
    · exact ih htail (upsertReport prs nm r)
    · exact ih htail prs

/-- Pending reports depend only on the report events in the receive burst. -/
theorem pendingReports_append_burst_reports {nm : Nat} {p : Lookup.Pair Address} {x : Rx}
    {m : RecvMore} {rest : List (CallsEv Msg)} (hrest : ∀ e ∈ rest, IsInternalConnEv nm x.t e)
    {L : List (CallsEv Msg)} {prs : List (Nat × Report)} (hL : pendingReports L = some prs) :
    pendingReports (L ++ procEv nm p x m :: rest) =
      pendingReportsFrom prs (rest.filter fun e => match e with | .queueReport .. => true | _ => false) := by
  unfold pendingReports at hL ⊢
  rw [pendingReportsFrom_append, hL]
  exact pendingReportsFrom_internal_burst hrest prs

/-- Without a queued report the burst leaves the pending reports as they were. -/
theorem pendingReports_append_burst {nm : Nat} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    {rest : List (CallsEv Msg)} (hrest : ∀ e ∈ rest, IsInternalConnEv nm x.t e)
    (hno : ∀ e ∈ rest, ∀ r, e ≠ .queueReport nm x.t r)
    {L : List (CallsEv Msg)} {prs : List (Nat × Report)} (hL : pendingReports L = some prs) :
    pendingReports (L ++ procEv nm p x m :: rest) = some prs := by
  have hf : (rest.filter fun e => match e with | .queueReport .. => true | _ => false) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    rcases hrest e he with ⟨en, rfl, _, _⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
    · intro h; cases h
    · exact False.elim (hno _ he r rfl)
    · intro h; cases h
  rw [pendingReports_append_burst_reports hrest hL, hf]
  rfl

/-- Every event of the burst is at `x.t`. -/
theorem time_burst {nm : Nat} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    {rest : List (CallsEv Msg)} (hrest : ∀ e ∈ rest, IsInternalConnEv nm x.t e) :
    ∀ e ∈ procEv nm p x m :: rest, e.time = some x.t := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · simp [procEv, CallsEv.time, HostEv.time, Ev.time, Entry.time]
  · exact internalConnEv_time (hrest e he)

/-- The burst adds nothing below, above, up or down after its `.received`. -/
theorem iface_rest {receiveBytes : Usize} {key : Std.Array U8 32#usize} {nm t : Nat}
    {rest : List (CallsEv Msg)} (hrest : ∀ e ∈ rest, IsInternalConnEv nm t e) :
    rest.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).below = [] ∧
    rest.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).above = [] ∧
    rest.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).up = [] ∧
    rest.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).down = [] :=
  internalConnEv_flatMap_empty hrest

#print axioms quietOf_burst
#print axioms awaitsAt_append_quiet
#print axioms owedState_append_burst
#print axioms pendingReports_append_burst_reports
#print axioms pendingReports_append_burst

end TcpLayerTopDataGeneralProcEvs
