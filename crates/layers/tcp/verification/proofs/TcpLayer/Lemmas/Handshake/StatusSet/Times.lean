import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeStatusSet: ACK deadlines, latest times and entry times over appended calls -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeHostLog
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

theorem ackDeferredBelow_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat} {rx : Rx}
    (h : AckDeferredBelow l nm rx) : AckDeferredBelow (l ++ es) nm rx := by
  rcases h with ⟨td, hmem, h1, h2⟩
  exact ⟨td, List.mem_append_left _ hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat}
    {a : Agreed} {tr : List Event}
    (h : AckDeadlinesOkCalls l nm a tr) : AckDeadlinesOkCalls (l ++ es) nm a tr := fun i j r hij hi hna hj =>
  (h i j r hij hi hna hj).imp id ackDeferredBelow_append_left

theorem finishedAckOkCalls_append_left {M : Type} {l es : List (CallsEv M)} {nm : Nat}
    {a : Agreed} {tr : List Event}
    (h : FinishedAckOkCalls l nm a tr) : FinishedAckOkCalls (l ++ es) nm a tr := fun i r hi hna =>
  match h i r hi hna with
  | Or.inl ⟨k, tx, hik, hk, hcond, hacks⟩ =>
    Or.inl ⟨k, tx, hik, hk, hcond.imp id ackDeferredBelow_append_left, hacks⟩
  | Or.inr ⟨k, e, hik, hk, hcond, hend⟩ =>
    Or.inr ⟨k, e, hik, hk, hcond.imp id ackDeferredBelow_append_left, hend⟩

theorem latest_append_eq_clock {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  let r := tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have hte : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, hte, Option.getD_some, Nat.max_zero]
  rw [hsing]
  exact Nat.max_eq_right (Nat.le_max_right (callTime now) (r.latest l))

theorem mem_proj_time {M : Type} : ∀ (tr : List (Entry M)) (ev : Event),
    ev ∈ proj tr → ∃ e ∈ tr, e.time = ev.time
  | [], _, h => by simp [proj] at h
  | e :: rest, ev, h => by
    simp only [proj, List.filterMap_cons] at h
    cases he : e.event? with
    | none =>
      rw [he] at h
      obtain ⟨e', he', ht⟩ := mem_proj_time rest ev h
      exact ⟨e', List.mem_cons_of_mem _ he', ht⟩
    | some ev0 =>
      rw [he] at h
      rcases List.mem_cons.mp h with rfl | hr
      · refine ⟨e, List.mem_cons_self, ?_⟩
        cases e with
        | user t c => cases c <;> simp [Entry.event?] at he; subst he; rfl
        | wire w => simp [Entry.event?] at he; subst he; rfl
        | sent x _ => simp [Entry.event?] at he; subst he; rfl
        | received r _ => simp [Entry.event?] at he; subst he; rfl
        | _ => simp [Entry.event?] at he
      · obtain ⟨e', he', ht⟩ := mem_proj_time rest ev hr
        exact ⟨e', List.mem_cons_of_mem _ he', ht⟩

theorem mem_rxs_event {p : List Event} {r : Rx} (hr : r ∈ rxs p) :
    Event.received r ∈ p := by
  unfold rxs at hr
  obtain ⟨ev, hev, hfev⟩ := List.mem_filterMap.mp hr
  cases ev <;> simp [Event.rx?] at hfev
  subst hfev; exact hev

/-- A fold that keeps its value, clears it, or sets it to a value tied to the
element it reads ends at its start or at such a value. -/
private theorem foldl_option_tied {β : Type} (f : Option Nat → β → Option Nat)
    (Q : β → Nat → Prop) :
    ∀ (xs : List β) (acc : Option Nat) (t0 : Nat),
      (∀ t b, b ∈ xs → f t b = t ∨ f t b = none ∨ ∃ n, f t b = some n ∧ Q b n) →
      xs.foldl f acc = some t0 → acc = some t0 ∨ ∃ b ∈ xs, Q b t0 := by
  intro xs
  induction xs with
  | nil => intro acc t0 _ h; exact Or.inl h
  | cons hd tl ih =>
    intro acc t0 hf h
    simp only [List.foldl_cons] at h
    rcases ih (f acc hd) t0 (fun t b hb => hf t b (List.mem_cons_of_mem _ hb)) h with h1 | ⟨b, hb, hq⟩
    · rcases hf acc hd List.mem_cons_self with he | he | ⟨n, he, hq⟩
      · exact Or.inl (he ▸ h1)
      · rw [he] at h1; cases h1
      · rw [he] at h1; cases h1; exact Or.inr ⟨hd, List.mem_cons_self, hq⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hq⟩

theorem lastKeepAliveTime_mem {Message : Type} {a : Agreed} {tr : List (Entry Message)} {t0 : Nat}
    (h : lastKeepAliveTime a tr = some t0) :
    ∃ x : Tx, Event.sent x ∈ proj tr ∧ x.t = t0 := by
  unfold lastKeepAliveTime at h
  rcases foldl_option_tied _ (fun pe n => ∃ (x : Tx) (m : SendMore), pe.2 = .sent x m ∧ x.t = n)
      _ none t0 (fun t pe _ => by
        rcases pe with ⟨pre, e⟩
        cases e with
        | sent x m =>
          dsimp only
          split
          · exact Or.inr (Or.inr ⟨x.t, rfl, x, m, rfl, rfl⟩)
          · exact Or.inl rfl
        | received r m =>
          dsimp only
          split
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        | _ => exact Or.inl rfl) h with hc | ⟨⟨pre, e⟩, hmem, x, m, he, hxt⟩
  · cases hc
  · dsimp only at he; subst he
    obtain ⟨rest, hrest⟩ := SendStream.prefixes_split hmem
    refine ⟨x, ?_, hxt⟩
    rw [hrest]
    unfold proj
    simp [Entry.event?]

theorem mem_inc_entries_time_le {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    {nm : Nat} {inc : Inc M} {t : Nat}
    (hmem : nm ∈ names log) (hinc : inc ∈ cs nm)
    (ht : ∀ e ∈ log, ∀ ta, e.time = some ta → ta ≤ t) :
    ∀ e ∈ entries inc.log, e.time ≤ t := by
  exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hreads ht hmem inc hinc

#print axioms mem_proj_time

#print axioms mem_rxs_event

#print axioms lastKeepAliveTime_mem

end TcpLayerTopHandshakeStatusSet
