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
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Handshake.UserTrace.EndpointTraceUntimedAndNoPendingSnocStatusOrSetting
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

/-! # A SYN-RECEIVED reopened from TIME-WAIT back to TIME-WAIT: the next log

RFC 9293 §3.6.1 (MAY-2, condition (2)) and RFC 6191: a connection reopened
from TIME-WAIT by a new SYN goes back to TIME-WAIT when that new connection
is reset (§3.10.7.4 second check) or takes an in-window SYN (fourth check).
In `rfc-form` the reopened log ends with the arrival (`RxAction.toListen`),
and the next log is the TIME-WAIT log again without the SYN that reopened it
(`Start.resumed`, carrying whether that TIME-WAIT log was itself reopened).

Pure `rfc-form` / `rfc/tcp` facts; the TIME-WAIT log's facts come from
`RowsInv.reopen_saved_sync`, which the caller projects:

* `resumedNext`: the next log (own events none, the TIME-WAIT log's agreed
  values and events before the reopening SYN, plus later settings).
* `follows_resumed`: it follows the ended reopened log (`Follows`).
* `incOk_resumedNext`: it is correct for its pair (`Inc.Ok`).
* `resumedNext_proto`, `resumedNext_not_ended`: its protocol log is the
  TIME-WAIT log's without the SYN, and has not ended.
* `reopenOkUntimed_snoc_toListen`: the reopened log with the arrival still
  meets `ReopenOkUntimed` against the TIME-WAIT log, now with the resumed
  branch (`rest = []`, the resumed log has no events of its own yet).
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvToListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvResumed

/-- The log after a reopened log returns to TIME-WAIT: the TIME-WAIT log
`prev` again without the SYN that reopened it, with its agreed values and
the settings requested during the tentative handshake. -/
def resumedNext {M : Type} (prev inc : Inc M) : Inc M where
  start := .resumed prev.start.isReopened
  agreed := prev.agreed
  carried := resumeCarried prev.log inc.own
  own := []
  pair := inc.pair

/-- A suffix of protocol events that contains no SET calls leaves the latest
settings carried to the restored TIME-WAIT log unchanged. -/
theorem resumeCarried_append_nonSettings {M : Type} (old own tail : List (Ev M))
    (quiet : ∀ e ∈ tail, e.setting = false) :
    resumeCarried old (own ++ tail) = resumeCarried old own := by
  unfold resumeCarried settingsCarried
  rw [List.filter_append]
  have empty : tail.filter Ev.setting = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hx
    rw [quiet x hm] at ht
    cases ht
  rw [empty, List.append_nil]

/-- A `toListen` arrival on a reopened log: the next log resumes the
TIME-WAIT log before it. -/
theorem follows_resumed {M : Type} (prev c d : Conn M) (x : Rx) (m : RecvMore)
    (hact : x.d.action = .toListen) (hstart : c.start = .reopened)
    (hd_start : d.start = .resumed prev.start.isReopened)
    (hd_car : d.carried = resumeCarried prev.log c.own) (hd_ag : d.agreed = prev.agreed) :
    Follows (some prev) { c with own := c.own ++ [.entry (.received x m)] } d := by
  have hp := proto_snoc_rx c x m
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    unfold ended
    rw [Uniq.withPrefix_snoc, List.any_append]
    simp [hact]
  · rw [hd_start]
    unfold nextStart
    rw [hp]
    simp [hact, hstart]
  · simp only [hd_start]
    exact ⟨prev, rfl, hd_car.trans (resumeCarried_append_nonSettings prev.log c.own
      [.entry (.received x m)] (by intro e he; rw [List.mem_singleton] at he; subst e; rfl)).symm,
      hd_ag, rfl⟩

theorem follows_resumedNext {M : Type} (prev inc : Inc M) (x : Rx) (m : RecvMore)
    (hact : x.d.action = .toListen) (hstart : inc.start = .reopened) :
    Follows (some prev.toConn) ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc M).toConn
      (resumedNext prev inc).toConn :=
  follows_resumed prev.toConn inc.toConn (resumedNext prev inc).toConn x m hact hstart rfl rfl rfl

/-- Dropping a log's last event, a received segment, drops the last event of
its protocol log. -/
theorem proj_entries_dropLast_rx {M : Type} (l : List (Ev M)) (x : Rx) (m : RecvMore)
    (hl : l.getLast? = some (.entry (.received x m))) :
    proj (entries l.dropLast) = (proj (entries l)).dropLast := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rw [List.dropLast_concat, Uniq.entries_append, Uniq.proj_append]
  simp [entries, proj, Entry.event?]

theorem resumedNext_proto {M : Type} (prev inc : Inc M) (y : Rx) (m : RecvMore)
    (hlast : prev.log.getLast? = some (.entry (.received y m))) :
    (resumedNext prev inc).proto = prev.proto.dropLast := by
  show proj (entries (resumeCarried prev.log inc.own ++ [])) = (proj (entries prev.log)).dropLast
  rw [List.append_nil, resumeCarried_proj]
  exact proj_entries_dropLast_rx prev.log y m hlast

theorem resumedNext_not_ended {M : Type} (prev inc : Inc M) (y : Rx) (m : RecvMore)
    (hlast : prev.log.getLast? = some (.entry (.received y m)))
    (hne : ended prev.proto.dropLast = false) :
    ended (resumedNext prev inc).proto = false := by
  rw [resumedNext_proto prev inc y m hlast]
  exact hne

private theorem carriedSettings_entries {M : Type} (log : List (Ev M)) :
    (entries (settingsCarried log)) = (entries log).filter Entry.setting := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | entry en =>
      change entries ((Ev.entry en :: rest).filter Ev.setting) =
        (en :: entries rest).filter Entry.setting
      cases he : en.setting <;> simp [he, Ev.setting, entries, settingsCarried] at ih ⊢ <;>
        rw [ih]
    | dropped => simpa [settingsCarried, Ev.setting, entries] using ih
    | reset t x err =>
      simpa [settingsCarried, Ev.setting, entries, Entry.setting] using ih

/-- The resumed log keeps the old protocol entries and the successful setting
calls that were made during the tentative handshake. -/
theorem resumedNext_entries {M : Type} (prev inc : Inc M) :
    entries (resumedNext prev inc).log = entries prev.log.dropLast ++
      (entries inc.own).filter Entry.setting := by
  change entries (resumeCarried prev.log inc.own ++ []) = _
  rw [List.append_nil, resumeCarried, Uniq.entries_append, carriedSettings_entries]

/-- The saved connection resumes with the setting values of the live row. -/
theorem resumedNext_read_settings {M : Type} (defaults : Settings) (prev inc : Inc M)
    (x y : Rx) (mx my : RecvMore)
    (hclose : prev.log.getLast? = some (.entry (.received x mx)))
    (hcarry : inc.carried = reopenCarried prev.log y my) :
    Settings.read defaults (entries (resumedNext prev inc).log) =
      Settings.read defaults (entries inc.log) := by
  change Settings.read defaults (entries (resumeCarried prev.log inc.own ++ [])) =
    Settings.read defaults (entries (inc.carried ++ inc.own))
  rw [List.append_nil, hcarry]
  exact resumeCarried_read_latest defaults prev.log inc.own x y mx my hclose

/-- An observer unchanged by each SET reads the resumed history exactly as
it read the previous connection before the reopening SYN. -/
theorem resumedNext_read_previous {M A : Type} (prev inc : Inc M)
    (read : List (Entry M) → A)
    (unchanged : ∀ tr t c, TcpLayerTopHandshakeUserTrace.IsStatusOrSetting c →
      read (tr ++ [.user t c]) = read tr) :
    read (entries (resumedNext prev inc).log) = read (entries prev.log.dropLast) := by
  rw [resumedNext_entries]
  let base := entries prev.log.dropLast
  suffices stable : ∀ suffix : List (Entry M),
      (∀ e ∈ suffix, e.setting = true) → read (base ++ suffix) = read base by
    exact stable _ (fun e member => (List.mem_filter.mp member).2)
  intro suffix
  induction suffix using List.reverseRecOn with
  | nil => simp
  | append_singleton suffix e ih =>
    intro settings
    rw [← List.append_assoc]
    have he := settings e (List.mem_append_right _ List.mem_cons_self)
    cases e with
    | user t c =>
      have hc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting c := by
        cases c <;> simp_all [Entry.setting, UserCall.isSetting,
          TcpLayerTopHandshakeUserTrace.IsStatusOrSetting]
      rw [unchanged _ t c hc]
      exact ih (fun x hx => settings x (List.mem_append_left _ hx))
    | _ => cases he

private theorem entryTimesOk_iff_pairwise {M : Type} (es : List (Entry M)) :
    EntryTimesOk es ↔ es.Pairwise (fun x y => x.time ≤ y.time) := by
  rw [EntryTimesOk, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    exact h i j hij _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  · intro h i j hij x y hx hy
    obtain ⟨hi, hix⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hj, hjy⟩ := List.getElem?_eq_some_iff.mp hy
    rw [← hix, ← hjy]
    exact h i j hi hj hij

/-- The reopening SYN occurs at the end of the old log and the end of the
new carried prefix. It bounds old events from above and new SETs from below. -/
theorem resumedNext_entryTimes {M : Type} (prev inc : Inc M)
    (y z : Rx) (m : RecvMore)
    (hprev : prev.log.getLast? = some (.entry (.received y m)))
    (hinc : inc.carried.getLast? = some (.entry (.received z m)))
    (ht : z.t = y.t)
    (htPrev : EntryTimesOk (entries prev.log)) (htInc : EntryTimesOk (entries inc.log)) :
    EntryTimesOk (entries (resumedNext prev inc).log) := by
  have hprev_eq := List.getLast?_eq_some_iff.mp hprev
  have hinc_eq := List.getLast?_eq_some_iff.mp hinc
  obtain ⟨old, hold⟩ := hprev_eq
  obtain ⟨carried, hcarried⟩ := hinc_eq
  have oldPairs := (entryTimesOk_iff_pairwise _).mp htPrev
  have newPairs := (entryTimesOk_iff_pairwise _).mp htInc
  rw [hold, Uniq.entries_append, List.pairwise_append] at oldPairs
  change (entries old).Pairwise _ ∧ _ ∧
    (∀ x ∈ entries old, ∀ v ∈ [Entry.received y m], x.time ≤ v.time) at oldPairs
  have newLog : inc.log = (carried ++ [.entry (.received z m)]) ++ inc.own := by
    unfold Conn.log
    rw [hcarried]
  rw [newLog, Uniq.entries_append, List.pairwise_append] at newPairs
  apply (entryTimesOk_iff_pairwise _).mpr
  change (entries (resumeCarried prev.log inc.own ++ [])).Pairwise _
  rw [List.append_nil, resumeCarried, hold, List.dropLast_concat,
    Uniq.entries_append, carriedSettings_entries, List.pairwise_append]
  refine ⟨oldPairs.1, newPairs.2.1.filter _, ?_⟩
  intro x hx setting hsetting
  have hz : Entry.received z m ∈ entries (carried ++ [.entry (.received z m)]) := by
    rw [Uniq.entries_append]
    exact List.mem_append_right _ (by simp [entries])
  have oldBound := oldPairs.2.2 x hx _ List.mem_cons_self
  have newBound := newPairs.2.2 _ hz setting (List.mem_filter.mp hsetting).1
  change x.time ≤ y.t at oldBound
  change z.t ≤ setting.time at newBound
  exact oldBound.trans (ht ▸ newBound)

private theorem append_settings {M Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a : Agreed) (reopened : Bool) (base suffix : List (Entry M))
    (hbase : EndpointTraceUntimed cfgOf secret net tolPpm cfg a base reopened)
    (hno : NoPendingEndpointObligations cfg a base reopened)
    (hsettings : ∀ e ∈ suffix, e.setting = true)
    (htimes : EntryTimesOk (base ++ suffix)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (base ++ suffix) reopened ∧
    NoPendingEndpointObligations cfg a (base ++ suffix) reopened := by
  induction suffix using List.reverseRecOn with
  | nil => simpa using And.intro hbase hno
  | append_singleton suffix e ih =>
    rw [← List.append_assoc] at htimes ⊢
    have ordered := (entryTimesOk_iff_pairwise _).mp htimes
    rw [List.pairwise_append] at ordered
    obtain ⟨htr, hnp⟩ := ih
      (fun x hx => hsettings x (List.mem_append_left _ hx))
      ((entryTimesOk_iff_pairwise _).mpr ordered.1)
    have hwhen : ∀ x ∈ base ++ suffix, x.time ≤ e.time :=
      fun x hx => ordered.2.2 x hx e List.mem_cons_self
    have hsetting := hsettings e (List.mem_append_right _ List.mem_cons_self)
    cases e with
    | user t c =>
      have hc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting c := by
        cases c <;> simp_all [Entry.setting, UserCall.isSetting,
          TcpLayerTopHandshakeUserTrace.IsStatusOrSetting]
      exact TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_setting_or_release
        cfgOf secret net tolPpm cfg a (base ++ suffix) reopened t c htr hnp hwhen (Or.inl hc) (by
          intro h
          subst c
          cases hsetting)
    | _ => cases hsetting

/-- The saved protocol trace stays valid when it incorporates the accepted
settings from the failed handshake. -/
theorem incOk_resumedNext {M Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (net : Network) (prev inc : Inc M)
    (hnet : network inc.pair = some net)
    (hetu : EndpointTraceUntimed cfgOf secret net tolPpm cfg prev.agreed
      (entries prev.log.dropLast) prev.start.isReopened)
    (hno : NoPendingEndpointObligations cfg prev.agreed (entries prev.log.dropLast)
      prev.start.isReopened)
    (htimes : EntryTimesOk (entries (resumedNext prev inc).log)) :
    (resumedNext prev inc).Ok cfgOf secret tolPpm cfg ∧
    NoPendingEndpointObligations cfg (resumedNext prev inc).agreed
      (entries (resumedNext prev inc).log) (resumedNext prev inc).start.isReopened := by
  have hlog : entries (resumedNext prev inc).log =
      entries prev.log.dropLast ++ (entries inc.own).filter Entry.setting := by
    change entries (resumeCarried prev.log inc.own ++ []) = _
    rw [List.append_nil, resumeCarried, Uniq.entries_append, carriedSettings_entries]
  rw [hlog] at htimes
  obtain ⟨tr, pending⟩ := append_settings cfgOf secret net tolPpm cfg prev.agreed
    prev.start.isReopened _ _ hetu hno (fun e he => (List.mem_filter.mp he).2) htimes
  refine ⟨⟨net, hnet, fun e he => by simp [resumedNext] at he, ?_⟩, ?_⟩
  · rw [hlog]
    exact tr
  · rw [hlog]
    exact pending

/-- A non-processed arrival leaves `SND` as it was. -/
theorem sndState_snoc_rx_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [Uniq.withPrefix_snoc, List.foldl_append]
  have hb : (x.d.action == .process) = false := by
    cases h : x.d.action <;> simp_all
  simp [sndStep, hb]

/-- `ReopenOkUntimed` of the TIME-WAIT log `old` and the reopened log
`opened` (no resumed events yet) still holds once `opened` takes the
`toListen` arrival that sends it back to TIME-WAIT, given the reopened log
with the arrival is valid and the TIME-WAIT log without its SYN is valid. -/
theorem reopenOkUntimed_snoc_toListen {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (aOld : Agreed) (old : List Event)
    (aNew : Agreed) (opened : List Event) (x : Rx)
    (hro : ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew opened [])
    (hact : x.d.action = .toListen)
    (hv' : ValidTraceUntimed cfgOf secret net tolPpm aNew (opened ++ [.received x]))
    (hvold : ValidTraceUntimed cfgOf secret net tolPpm aOld old.dropLast) :
    ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew (opened ++ [.received x]) [] := by
  obtain ⟨h1, -, ⟨x0, y, tail, hx, hxreop, hop, ht1, hbs, har⟩, hisn, -, hTie⟩ := hro
  have hnp : x.d.action ≠ .process := by rw [hact]; decide
  refine ⟨h1, hv', ⟨x0, y, tail ++ [.received x], hx, hxreop, by rw [hop]; rfl, ht1, hbs, har⟩,
    ?_, ?_, hTie⟩
  · intro iss hss
    rw [sndState_snoc_rx_nonProcess aNew opened x hnp] at hss
    exact hisn iss hss
  · intro _
    refine ⟨by rw [List.append_nil]; exact hvold, fun _ _ e he => by cases he⟩

end TcpLayerTopHandshakeSynRecvResumed
