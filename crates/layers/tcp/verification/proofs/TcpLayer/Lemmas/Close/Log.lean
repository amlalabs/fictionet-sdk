import RfcFormTcpCalls.PathAndReceive
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 3 (close): call-log events that add nothing to the host log

`TcpProtoSpec.HostCalls.form` reads a call-layer log through `toHostLog`,
`owedState` and `pendingReports`. An event that none of the three sees
(`Neutral`: a `hostRefused` answer to a stale name, say) changes neither
what the RFC allows nor what it requires. These lemmas say so for
`Allowed`, `Finished`, `Recoverable` (`OnTime`) and `Kept`, so the
refusal branches of `MeetsRfc` reuse them.
-/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseLog

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A call-layer event that adds no host event, moves no reset, queues
or pulls no report and is no size refusal. -/
def Neutral (e : CallsEv Msg) : Prop :=
  toHostLog [e] = [] ∧ (∀ st, owedStep st e = some st) ∧
    (∀ prs, reportsStep prs e = some prs) ∧ (∀ t err, e ≠ .unmatchedIcmp t err) ∧
    e.sizeQuiet = true

theorem neutral_hostRefused (t : Nat) (ask : Above) (why : CallError) :
    Neutral (.hostRefused t ask why) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, nofun, rfl⟩

section neutral

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {e : CallsEv Msg} (he : Neutral e)
include he

theorem toHostLog_neutral (l m : List (CallsEv Msg)) :
    toHostLog (l ++ [e] ++ m) = toHostLog (l ++ m) := by
  rw [toHostLog_append, toHostLog_append, he.1, toHostLog_append]; simp

theorem owedState_neutral (l m : List (CallsEv Msg)) :
    owedState (l ++ [e] ++ m) = owedState (l ++ m) := by
  unfold owedState
  rw [List.append_assoc, owedFrom_append, owedFrom_append]
  congr 1
  funext st
  simp [owedFrom, he.2.1 st]

theorem pendingReports_neutral (l m : List (CallsEv Msg)) :
    pendingReports (l ++ [e] ++ m) = pendingReports (l ++ m) := by
  unfold pendingReports
  rw [List.append_assoc, pendingReportsFrom_append, pendingReportsFrom_append]
  congr 1
  funext prs
  simp [pendingReportsFrom, he.2.2.1 prs]

end neutral

/-! ## Times -/

section times

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (rb : Usize) (key : Std.Array U8 32#usize)

theorem form_time (x : CallsEv Msg) : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).time x = x.time := rfl

theorem time_le_latest : ∀ (l : List (CallsEv Msg)) (x : CallsEv Msg), x ∈ l →
    ∀ t, x.time = some t → t ≤ (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l
  | [], _, hx, _, _ => by cases hx
  | y :: ys, x, hx, t, ht => by
    simp only [Machines.Rfc.latest]
    rcases List.mem_cons.1 hx with h | h
    · subst h; rw [form_time, ht]; simp
    · exact Nat.le_trans (time_le_latest ys x h t ht) (Nat.le_max_right _ _)

theorem latest_append : ∀ (l m : List (CallsEv Msg)),
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ m) =
      max ((tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l) ((tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest m)
  | [], m => by simp [Machines.Rfc.latest]
  | y :: ys, m => by
    simp only [List.cons_append, Machines.Rfc.latest]
    rw [latest_append ys m]; omega

theorem latest_single (x : CallsEv Msg) :
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest [x] = (x.time).getD 0 := by
  simp [Machines.Rfc.latest, form_time]

/-- `NonDecreasing` with one event `e` at `t` inserted between `l`, whose
times are at most `t`, and `m`, whose times are at least `t`. -/
theorem nonDecreasing_insert {l m : List (CallsEv Msg)} {e : CallsEv Msg} {t : Nat}
    (hnd : NonDecreasing (l ++ m)) (het : e.time = some t)
    (hl : ∀ x ∈ l, ∀ tx, x.time = some tx → tx ≤ t)
    (hm : ∀ x ∈ m, ∀ tx, x.time = some tx → t ≤ tx) :
    NonDecreasing (l ++ [e] ++ m) := by
  unfold NonDecreasing at *
  rw [List.pairwise_append] at hnd
  rw [List.append_assoc, List.pairwise_append, List.pairwise_append]
  refine ⟨hnd.1, ⟨List.pairwise_singleton _ _, hnd.2.1, ?_⟩, ?_⟩
  · intro a ha b hb ta tb hta htb
    rw [List.mem_singleton] at ha; subst ha
    rw [het] at hta; cases hta
    exact hm b hb tb htb
  · intro a ha b hb ta tb hta htb
    rcases List.mem_append.1 hb with hb | hb
    · rw [List.mem_singleton] at hb; subst hb
      rw [het] at htb; cases htb
      exact hl a ha ta hta
    · exact hnd.2.2 a ha b hb ta tb hta htb

end times

/-! ## Monotonicity in the call log of the ACK-deadline readings -/

section mono

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {log log' : List (CallsEv Msg)}
  (sub : ∀ t nm, CallsEv.deferred t nm ∈ log → CallsEv.deferred t nm ∈ log')
include sub

theorem ackDeferredBelow_mono {nm : Nat} {rx : Rx} (h : AckDeferredBelow log nm rx) :
    AckDeferredBelow log' nm rx := by
  obtain ⟨t, ht, h1, h2⟩ := h
  exact ⟨t, sub _ _ ht, h1, h2⟩

theorem ackDeadlinesOkCalls_mono {nm : Nat} {a : Agreed} {tr : List Event}
    (h : AckDeadlinesOkCalls log nm a tr) : AckDeadlinesOkCalls log' nm a tr := by
  intro i j r hij hi hn hj
  rcases h i j r hij hi hn hj with h | h
  · exact Or.inl h
  · exact Or.inr (ackDeferredBelow_mono sub h)

theorem finishedAckOkCalls_mono {nm : Nat} {a : Agreed} {tr : List Event}
    (h : FinishedAckOkCalls log nm a tr) : FinishedAckOkCalls log' nm a tr := by
  intro i r hi hn
  rcases h i r hi hn with ⟨k, t, hk, ht, hd, ha⟩ | ⟨k, e, hk, he, hd, hen⟩
  · refine Or.inl ⟨k, t, hk, ht, ?_, ha⟩
    rcases hd with hd | hd
    · exact Or.inl hd
    · exact Or.inr (ackDeferredBelow_mono sub hd)
  · refine Or.inr ⟨k, e, hk, he, ?_, hen⟩
    rcases hd with hd | hd
    · exact Or.inl hd
    · exact Or.inr (ackDeferredBelow_mono sub hd)

theorem incFinishedCalls_mono {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {nm : Nat} {c : Inc Msg}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (h : IncFinishedCalls cfgOf secret tolPpm cfg log nm c staleOffer handedOff) :
    IncFinishedCalls cfgOf secret tolPpm cfg log' nm c staleOffer handedOff := by
  obtain ⟨net, hnet, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨net, hnet, h1, ackDeadlinesOkCalls_mono sub h2, h3, h4, finishedAckOkCalls_mono sub h5, h6⟩

end mono

theorem incLive_mono {P Q : Inc Msg → Prop} (hPQ : ∀ c, P c → Q c) :
    ∀ cs : List (Inc Msg), IncLive P cs → IncLive Q cs
  | [], _ => trivial
  | c :: rest, h => ⟨fun hs => hPQ c (h.1 hs), incLive_mono hPQ rest h.2⟩

/-! ## The form across a neutral event -/

section form

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (rb : Usize) (key : Std.Array U8 32#usize)

private theorem unmatched_neutral {l m : List (CallsEv Msg)} {e : CallsEv Msg} (he : Neutral e) :
    UnmatchedIcmpOk (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (l ++ [e] ++ m) (tcpCookieTags cookieKey) ↔
    UnmatchedIcmpOk (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (l ++ m) (tcpCookieTags cookieKey) := by
  have inserted := TcpLayerTopHandshakeSpecs.unmatchedIcmpOk_insert_empty_host
    (pre := l) (post := m) (receiveBytes := rb) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu) e he.1
  refine ⟨fun h => (inserted.mp h).1, fun h => inserted.mpr ⟨h, ?_⟩⟩
  exact unmatchedIcmpOk_append (TcpLayerTopHandshakeSpecs.unmatchedIcmpOk_append_iff.mp h).1 (by
    intro x hx
    rw [List.mem_singleton] at hx
    subst x
    exact he.2.2.2.1)

/-- `Allowed` survives a neutral event at a time no earlier than the log's,
when the last two rules do. -/
theorem allowed_neutral_of_last {l : List (CallsEv Msg)} {e : CallsEv Msg} {t : Nat}
    (he : Neutral e) (het : e.time = some t) (hlt : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (h : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Allowed l)
    (last : PathAndReceiveOk (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (l ++ [e])
      (tcpCookieTags cookieKey)) :
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ [e]) := by
  obtain ⟨h1, h2, h3, h4, hi, ht⟩ := h
  have hh := toHostLog_neutral he l []
  have ho := owedState_neutral he l []
  have hp := pendingReports_neutral he l []
  simp only [List.append_nil] at hh ho hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact allowedReading_append h1 he.1 (quiet_keeps_none (List.forall_mem_singleton.mpr he.2.2.2.2))
  · rw [ho]; exact h2
  · rw [hp]; exact h3
  · have := nonDecreasing_insert (l := l) (m := []) (e := e) (t := t) (by simpa using h4) het
      (fun x hx tx htx => Nat.le_trans (time_le_latest rb key l x hx tx htx) hlt)
      (fun x hx => by cases hx)
    simpa using this
  · exact unmatchedIcmpOk_append hi (by
      intro x hx
      rw [List.mem_singleton] at hx
      subst x
      exact he.2.2.2.1)
  · exact ⟨by simpa only [HostChallengeThrottleOk, hh] using ht.1,
      last⟩

/-- `Allowed` survives a neutral event that refuses no RECEIVE, at a time no
earlier than the log's. -/
theorem allowed_neutral {l : List (CallsEv Msg)} {e : CallsEv Msg} {t : Nat}
    (he : Neutral e) (het : e.time = some t) (hlt : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (h : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Allowed l)
    (quiet : e.receiveQuiet = true := by rfl) :
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ [e]) :=
  allowed_neutral_of_last rb key he het hlt h (by
    simpa using (pathAndReceiveOk_insert_hostless (l := l) (m := []) he.1 quiet he.2.2.2.2).mpr
      (by simpa using h.2.2.2.2.2.2))

/-- `Finished` of `l ++ m` gives `Finished` of `l ++ [e] ++ m` for a neutral
`e` at `t` between them. -/
theorem finished_neutral {l m : List (CallsEv Msg)} {e : CallsEv Msg} {t : Nat}
    (he : Neutral e) (het : e.time = some t) (hlt : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (hm : ∀ x ∈ m, ∀ tx, x.time = some tx → t ≤ tx)
    (h : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Finished (l ++ m))
    (quiet : e.receiveQuiet = true := by rfl) :
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Finished (l ++ [e] ++ m) := by
  obtain ⟨⟨cs, hr, runs, hack, hlive⟩, ho, hp, hnd, hi, ht⟩ := h
  have sub : ∀ t nm, CallsEv.deferred t nm ∈ l ++ m →
      CallsEv.deferred t nm ∈ l ++ [e] ++ m := by
    intro t nm hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
    · exact List.mem_append_right _ hx
  have hh := toHostLog_neutral he l m
  refine ⟨⟨cs, ?_, (TimerRunsWhileKept.insert_hostless he.1 (CallsEv.not_kept_of_quiet he.2.2.2.2)).mpr runs, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]; exact hr
  · rw [hh]
    intro nm hnm c hc
    exact ackDeadlinesOkCalls_mono sub (hack nm hnm c hc)
  · rw [hh]
    intro nm hnm
    exact incLive_mono (fun c hc => incFinishedCalls_mono sub hc) _ (hlive nm hnm)
  · rw [owedState_neutral he]; exact ho
  · rw [pendingReports_neutral he]; exact hp
  · exact nonDecreasing_insert hnd het
      (fun x hx tx htx => Nat.le_trans (time_le_latest rb key l x hx tx htx) hlt) hm
  · exact (unmatched_neutral rb key he).mpr hi
  · exact ⟨by simpa only [HostChallengeThrottleOk, hh] using ht.1,
      (pathAndReceiveOk_insert_hostless he.1 quiet he.2.2.2.2).mpr ht.2⟩

/-- `Finished` of `l ++ [e] ++ m` gives `Finished` of `l ++ m` for a neutral
`e` that is no deferral. -/
theorem finished_drop_neutral {l m : List (CallsEv Msg)} {e : CallsEv Msg}
    (he : Neutral e) (hnd : ∀ t nm, e ≠ CallsEv.deferred t nm)
    (h : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Finished (l ++ [e] ++ m)) :
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Finished (l ++ m) := by
  obtain ⟨⟨cs, hr, runs, hack, hlive⟩, ho, hp, hnd', hi, ht⟩ := h
  have sub : ∀ t nm, CallsEv.deferred t nm ∈ l ++ [e] ++ m →
      CallsEv.deferred t nm ∈ l ++ m := by
    intro t nm hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · rw [List.mem_singleton] at hx
        exact absurd hx.symm (hnd t nm)
    · exact List.mem_append_right _ hx
  have hh := toHostLog_neutral he l m
  refine ⟨⟨cs, ?_, (TimerRunsWhileKept.insert_hostless he.1 (CallsEv.not_kept_of_quiet he.2.2.2.2)).mp runs, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hh]; exact hr
  · rw [← hh]
    intro nm hnm c hc
    exact ackDeadlinesOkCalls_mono sub (hack nm hnm c hc)
  · rw [← hh]
    intro nm hnm
    exact incLive_mono (fun c hc => incFinishedCalls_mono sub hc) _ (hlive nm hnm)
  · rw [← owedState_neutral he]; exact ho
  · rw [← pendingReports_neutral he]; exact hp
  · exact List.Pairwise.sublist ((List.sublist_append_left l [e]).append (List.Sublist.refl m)) hnd'
  · exact (unmatched_neutral rb key he).mp hi
  · exact ⟨by simpa only [HostChallengeThrottleOk, ← hh] using ht.1,
      pathAndReceiveOk_drop_hostless he.1 ht.2⟩

/-- A log recoverable from `t` after a neutral event that is no deferral was
recoverable from any time up to `t` before it. -/
theorem recoverable_drop_neutral {l : List (CallsEv Msg)} {e : CallsEv Msg} {t t' : Nat}
    (he : Neutral e) (hnd : ∀ t nm, e ≠ CallsEv.deferred t nm) (hle : t' ≤ t)
    (h : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ [e]) t) :
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t' := by
  obtain ⟨ext, own, from', fin⟩ := h
  exact ⟨ext, own, fun x hx tx htx => Nat.le_trans hle (from' x hx tx htx),
    finished_drop_neutral rb key he hnd fin⟩

/-- A neutral event at `t`, no earlier than the log's latest time, keeps
the log recoverable from `t`. -/
theorem onTime_neutral {l : List (CallsEv Msg)} {e : CallsEv Msg} {t : Nat}
    (he : Neutral e) (het : e.time = some t) (hlt : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (quiet : e.receiveQuiet = true := by rfl) :
    OnTime (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) l [e] t t := by
  intro hrec
  obtain ⟨ext, own, from', fin⟩ := hrec
  refine ⟨ext, own, from', ?_⟩
  have := finished_neutral rb key (m := ext) he het hlt
    (fun x hx tx htx => from' x hx tx htx) fin quiet
  simpa [List.append_assoc] using this

end form

/-! ## `Kept` across a refused call -/

section kept

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (rb : Usize) (key : Std.Array U8 32#usize)

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {a₁ : List α} {b₁ : List β} {a₂ : List α} {b₂ : List β},
      List.Forall₂ R a₁ b₁ → List.Forall₂ R a₂ b₂ → List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂)
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hab h, h' => .cons hab (forall₂_append h h')

/-- A host call answered with a refusal that `hostRefused` logs: the call is
the log's input from above, its answer the refusal the log makes up. A RECEIVE
is refused so only with "connection does not exist" (`HostReceiveRefusedOk`). -/
theorem kept_refused {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    (q : HostQ) (x : HostA) (nm : Nat) (c : UserAsk) (why : CallError)
    (habove : ∀ done, tcpReading.above done (.call q) = .call nm c)
    (hup : tcpReading.up (.answer x) (.user nm (.refused why)))
    (hlt : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (hk : Kept (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (given : c = .receive → why = .connectionDoesNotExist := by nofun) :
    Kept (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [.hostRefused t (.call nm c) why])
      (h ++ [.above (.call q), .up (.answer x)]) := by
  obtain ⟨hal, hbe, hab, hu, hd⟩ := hk
  refine ⟨allowed_neutral_of_last rb key (neutral_hostRefused t (.call nm c) why) rfl hlt hal
    (pathAndReceiveOk_snoc_hostRefused hal.2.2.2.2.2.2 (by rintro _ ⟨⟩; exact ⟨given rfl, .inl trivial⟩)), ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, hbe, tookBelow_append]
    simp [tookBelow, CallsEv.below]
    rfl
  · rw [List.flatMap_append, hab, tookAbove_append]
    simp [tookAbove, habove]
    rfl
  · have hups : ups (h ++ [.above (.call q), .up (.answer x)]) = ups h ++ [.answer x] := by
      simp only [ups, List.filterMap_append]; rfl
    have hmade : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ [.hostRefused t (.call nm c) why]) =
        (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).madeUp l ++ [.user nm (.refused why)] := by
      unfold Machines.Rfc.madeUp
      rw [List.flatMap_append]
      rfl
    rw [hups, hmade]
    exact forall₂_append hu (.cons hup .nil)
  · have hdowns : downs (h ++ [.above (.call q), .up (.answer x)]) = downs h := by
      simp only [downs, List.filterMap_append]; simp [Ev.asDown]
    have hmade : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).madeDown (l ++ [.hostRefused t (.call nm c) why]) =
        (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
      unfold Machines.Rfc.madeDown
      rw [List.flatMap_append]
      simp
      rfl
    rw [hdowns, hmade]
    exact hd

end kept

end TcpLayerTopCloseLog
