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

theorem latest_append_eq_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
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

theorem lastKeepAliveTime_mem {a : Agreed} {p : List Event} {t0 : Nat}
    (h : lastKeepAliveTime a p = some t0) :
    ∃ x : Tx, Event.sent x ∈ p ∧ x.t = t0 := by
  have hgen : ∀ (xs : List (List Event × Event)) (acc : Option Nat),
      (xs.foldl (fun t pe => match pe.2 with
        | .sent x => if keepAliveForm (sndState a pe.1) x.seg then some x.t else t
        | .received r => if r.d.action == .process then none else t
        | _ => t) acc) = some t0 →
      (∃ t1, acc = some t1 ∧ t1 = t0) ∨ ∃ (pre : List Event) (x : Tx), (pre, Event.sent x) ∈ xs ∧ x.t = t0 := by
    intro xs
    induction xs with
    | nil => intro acc hf; exact Or.inl ⟨t0, hf, rfl⟩
    | cons hd tl ih =>
      intro acc hf
      simp only [List.foldl_cons] at hf
      let acc1 := match hd.2 with
        | .sent x => if keepAliveForm (sndState a hd.1) x.seg then some x.t else acc
        | .received r => if r.d.action == RxAction.process then none else acc
        | _ => acc
      rcases ih acc1 (by simpa [acc1] using hf) with ⟨t1, hacc1, rfl⟩ | ⟨pre, x, hmem, hxt⟩
      · cases hhd : hd.2 with
        | sent x =>
          simp only [acc1, hhd] at hacc1
          split at hacc1
          · exact Or.inr ⟨hd.1, x, by rw [← hhd]; exact List.mem_cons_self, Option.some.inj hacc1⟩
          · exact Or.inl ⟨t1, hacc1, rfl⟩
        | received r =>
          simp only [acc1, hhd] at hacc1
          split at hacc1
          · cases hacc1
          · exact Or.inl ⟨t1, hacc1, rfl⟩
        | _ =>
          simp only [acc1, hhd] at hacc1
          exact Or.inl ⟨t1, hacc1, rfl⟩
      · exact Or.inr ⟨pre, x, List.mem_cons_of_mem _ hmem, hxt⟩
  have hwp_mem : ∀ (l acc : List Event) (pre : List Event) (e : Event),
      (pre, e) ∈ withPrefixAux acc l → e ∈ l := by
    intro l
    induction l with
    | nil => intro acc pre e hm; simp [withPrefixAux] at hm
    | cons x rest ih =>
      intro acc pre e hm
      simp only [withPrefixAux, List.mem_cons] at hm
      rcases hm with heq | hr
      · obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ _ hr)
  unfold lastKeepAliveTime at h
  rcases hgen (withPrefix p) none h with ⟨_, hc, _⟩ | ⟨pre, x, hmem, hxt⟩
  · cases hc
  · exact ⟨x, hwp_mem p [] pre (.sent x) hmem, hxt⟩

theorem mem_inc_entries_time_le {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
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
