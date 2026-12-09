import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.EndpointFinish.ValidFinishEntry

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopDataEndpointFinish

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataOnTime

variable {Message : Type}

private theorem withPrefixAux_append (acc xs ys : List Event) :
    withPrefixAux acc (xs ++ ys) = withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a t ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

theorem withPrefix_append (xs ys : List Event) :
    withPrefix (xs ++ ys) = withPrefix xs ++ withPrefixAux xs ys := by
  simpa [withPrefix] using withPrefixAux_append [] xs ys

theorem sndState_snoc_rst (a : Agreed) (p : List Event) (tx : Tx)
    (hrst : tx.seg.header.flags.rst = true) :
    sndState a (p ++ [.sent tx]) = sndState a p := by
  unfold sndState
  rw [withPrefix_append, List.foldl_append]
  simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep, hrst, Bool.true_or, ↓reduceIte]

/-! ## `finishEntryToCalls`: converting `ValidFinishEntry` to `CallsEv` -/

def finishEntryToCalls (nm : Nat) (p : Pair Address) : Entry Message → CallsEv Message
  | .report t r => .queueReport nm t r
  | .sent tx m => .host (.conn nm ⟨some p, none, .entry (.sent tx m)⟩)
  | e => .host (.conn nm ⟨none, none, .entry e⟩)

def finishEntryToTag (p : Pair Address) : Entry Message → Tagged Message
  | .report t r => ⟨none, none, .entry (.report t r)⟩
  | .sent tx m => ⟨some p, none, .entry (.sent tx m)⟩
  | e => ⟨none, none, .entry e⟩

theorem finishEntryToCalls_toHostLog (nm : Nat) (p : Pair Address) (suf : List (Entry Message)) :
    toHostLog (suf.map (finishEntryToCalls nm p)) =
      suf.map (fun e => HostEv.conn nm (finishEntryToTag p e)) := by
  induction suf with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [finishEntryToCalls, finishEntryToTag, toHostLog, ih]

theorem finishEntryToTag_ev (p : Pair Address) (e : Entry Message) :
    (finishEntryToTag p e).ev = .entry e := by
  cases e <;> rfl

theorem finishEntryToCalls_own {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {net : Network} {p : Pair Address} {t : Nat} {nm : Nat} {e : Entry Message}
    (hvf : ValidFinishEntry net p t e) :
    (HostCalls.form Message cfgOf secret tolPpm cfg).Own (finishEntryToCalls nm p e) := by
  rcases hvf.2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem finishEntryToCalls_time {net : Network} {p : Pair Address} {t : Nat} {nm : Nat}
    {e : Entry Message} (hvf : ValidFinishEntry net p t e) :
    (finishEntryToCalls nm p e).time = some t := by
  have ht : e.time = t := hvf.2.2.1
  rcases hvf.2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩
  · simpa [finishEntryToCalls, CallsEv.time, HostEv.time, Ev.time, Entry.time] using ht
  · simpa [finishEntryToCalls, CallsEv.time, HostEv.time, Ev.time, Entry.time] using ht
  · simpa [finishEntryToCalls, CallsEv.time, HostEv.time, Ev.time, Entry.time] using ht
  · simpa [finishEntryToCalls, CallsEv.time, Entry.time] using ht

theorem finishEntryToCalls_owedStep {net : Network} {p : Pair Address} {t : Nat} {nm : Nat}
    {e : Entry Message} (hvf : ValidFinishEntry net p t e) (st : OwedState) :
    HostCalls.owedStep st (finishEntryToCalls nm p e) = some st := by
  rcases hvf.2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩ <;> rfl

theorem finishEntryToCalls_owedFrom {net : Network} {p : Pair Address} {t : Nat} {nm : Nat}
    {suf : List (Entry Message)} (hvf : ∀ e ∈ suf, ValidFinishEntry net p t e) (st : OwedState) :
    owedFrom st (suf.map (finishEntryToCalls nm p)) = some st := by
  induction suf with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, owedFrom, finishEntryToCalls_owedStep (hvf e List.mem_cons_self)]
    exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx))

theorem finishEntryToCalls_pendingReportsFrom {net : Network} {p : Pair Address} {t : Nat} {nm : Nat}
    {suf : List (Entry Message)} (hvf : ∀ e ∈ suf, ValidFinishEntry net p t e)
    (prs : List (Nat × Report)) :
    ∃ prs', pendingReportsFrom prs (suf.map (finishEntryToCalls nm p)) = some prs' := by
  induction suf generalizing prs with
  | nil => exact ⟨prs, rfl⟩
  | cons e rest ih =>
    rcases (hvf e List.mem_cons_self).2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩
    · exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx)) prs
    · exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx)) prs
    · exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx)) prs
    · exact ih (fun x hx => hvf x (List.mem_cons_of_mem _ hx)) (upsertReport prs nm r)

theorem finishEntryToTag_tagOk {net : Network} {p : Pair Address} {t : Nat}
    {e : Entry Message} (hvf : ValidFinishEntry net p t e) :
    TagOk p (finishEntryToTag p e) := by
  rcases hvf.2.2.2.2.2 with ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, r, rfl⟩
  · refine ⟨fun q h => by simp [finishEntryToTag] at h,
      fun h => by simp [finishEntryToTag, Ev.addressed] at h,
      fun lp rp la h => by simp [finishEntryToTag, Ev.ends] at h, trivial⟩
  · obtain ⟨hsp, hdp, hloc, _, _⟩ := hvf.2.2.2.2.1 tx m rfl
    refine ⟨fun q h => by simp [finishEntryToTag] at h; exact h.symm,
      fun _ => rfl,
      fun lp rp la h => by
        simp only [finishEntryToTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hsp, hdp, hloc⟩,
      trivial⟩
  · refine ⟨fun q h => by simp [finishEntryToTag] at h,
      fun h => by simp [finishEntryToTag, Ev.addressed] at h,
      fun lp rp la h => by simp [finishEntryToTag, Ev.ends] at h, trivial⟩
  · refine ⟨fun q h => by simp [finishEntryToTag] at h,
      fun h => by simp [finishEntryToTag, Ev.addressed] at h,
      fun lp rp la h => by simp [finishEntryToTag, Ev.ends] at h, trivial⟩

theorem phase_snoc_finish_rst (a : Agreed) (p : List Event) (tx : Tx)
    (hrst : tx.seg.header.flags.rst = true) (hsyn : tx.seg.isSyn = false) :
    phase a (p ++ [.sent tx]) = phase a p := by
  have hrxs : rxs (p ++ [.sent tx]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have hpsyn : peerSyn (p ++ [.sent tx]) = peerSyn p := by unfold peerSyn; rw [hrxs]
  have htxs : txs (p ++ [.sent tx]) = txs p ++ [tx] := by simp [txs, List.filterMap_append, Event.tx?]
  have hsyns : ourSyns (p ++ [.sent tx]) = ourSyns p := by
    unfold ourSyns; rw [htxs, List.map_append, List.filter_append]; simp [hsyn]
  have hfin : ourFinSeq (p ++ [.sent tx]) = ourFinSeq p := by
    unfold ourFinSeq; rw [htxs, List.find?_append]; simp [hrst]
  unfold phase established
  rw [hpsyn, hsyns, hfin, sndState_snoc_rst _ _ _ hrst]

theorem phase_snoc_finish_closed (a : Agreed) (p : List Event) (t : Nat) (cl : CloseCause) :
    phase a (p ++ [.closed t cl]) = phase a p := by
  have hrxs : rxs (p ++ [.closed t cl]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have htxs : txs (p ++ [.closed t cl]) = txs p := by simp [txs, List.filterMap_append, Event.tx?]
  have hs : sndState a (p ++ [.closed t cl]) = sndState a p := by
    unfold sndState
    rw [withPrefix_append, List.foldl_append]
    simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep]
  unfold phase established peerSyn ourSyns ourFinSeq
  rw [hrxs, htxs, hs]

/-! ## Master `host_finish_live_records`: finishing all live records + `drainAll` -/

/-- A live last incarnation ready to be finished at time `t` by a `ValidFinishEntry` suffix. -/
def ReadyToFinish {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (l : List (CallsEv Message)) (nm : Nat)
    (t : Nat) (pre : List (Inc Message)) (c : Inc Message)
    (offer : Nat → List (Option Bool)) (handed : Bool) : Prop :=
  ∃ net suf cause,
    network c.pair = some net ∧
    suf ≠ [] ∧
    (∀ e ∈ suf, ValidFinishEntry net c.pair t e) ∧
    (∀ time passive, Entry.wire (.closed time (.hardIcmp passive)) ∉ suf) ∧
    (∀ time, Entry.wire (.closed time .handOff) ∉ suf) ∧
    (∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false) ∧
    EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log ++ suf) c.start.isReopened offer handed
      (c.own.any Ev.isRebuilt) ∧
    AckDeadlinesOkCalls l nm c.agreed (proj (entries c.log ++ suf)) ∧
    owedReplies c.agreed (proj (entries c.log ++ suf)) = [] ∧
    pendingAbort c.agreed (proj (entries c.log ++ suf)) = false ∧
    FinishedAckOkCalls l nm c.agreed (proj (entries c.log ++ suf)) ∧
    NoPendingEndpointObligations cfg c.agreed (entries c.log ++ suf) c.start.isReopened
      (c.own.any Ev.isRebuilt) ∧
    ended (proj (entries c.log ++ suf)) = true ∧
    (proj (entries c.log ++ suf)).getLast? = some (.closed t cause) ∧
    cause ≠ .toListenTimeout ∧ (∀ passive, cause ≠ .hardIcmp passive) ∧
    (∀ b ∈ pre, ∀ ev ∈ b.proto, ev.time ≤ t)

#print axioms finishEntryToCalls_own
#print axioms finishEntryToCalls_time
#print axioms finishEntryToCalls_owedFrom
#print axioms finishEntryToCalls_pendingReportsFrom
end TcpLayerTopDataOnTime
