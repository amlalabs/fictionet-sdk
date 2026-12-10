import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.Loss.Host.RecReadsSnocLastCwndReduced
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcLoss
open TcpLayerTopRecoverable (extendLast hostReads_snoc incOk_snoc_no_receive HandoffIssChange)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcLossHost

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {Message : Type}

private theorem incReopens_snoc_last_none_ev {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (hev_none : e.event? = none)
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e hev_none]
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hre ⊢
      refine ⟨fun hs net hnet => ?_, trivial⟩
      have := hre.1 hs net hnet
      simpa only [hproto] using this
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hre ⊢
        refine ⟨fun hs net hnet => ?_, ?_⟩
        · have := hre.1 hs net hnet
          unfold resumedOwn at this ⊢
          simp only [List.map_cons, List.map_nil] at this ⊢
          by_cases hres : last.start.isResumed = true
          · simp only [hres, ↓reduceIte] at this ⊢
            rw [entries_snoc_entry, proj_snoc_none _ e hev_none]
            exact this
          · simp only [hres, ↓reduceIte] at this ⊢
            exact this
        · exact ih hre.2
      | cons c t'' =>
        simp only [List.cons_append] at hre ⊢
        exact ⟨hre.1, ih hre.2⟩

/-! ## `RecReads` and `HostReads` snoc preservation for `.lossDetected t y` -/

private theorem listens_snoc_lossDetected (l : List (Ev Message)) (t : Nat) (y : UInt32) :
    listens (l ++ [.entry (.lossDetected t y)]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  unfold lastCall
  simp

private theorem stateOf_append_last_snoc_lossDetected_end (init : List (Inc Message))
    (last : Inc Message) (t : Nat) (y : UInt32) (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h1 := current_append_last_snoc_end init last (.entry (.lossDetected t y))
  have h2 := current_append_last_at_end_lh init last
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry (.lossDetected t y)]))) =
      proj (entries (last.carried ++ last.own)) := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ _ rfl]
  have hlis : listens (last.carried ++ (last.own ++ [.entry (.lossDetected t y)])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]; exact listens_snoc_lossDetected _ t y
  have hact : activeOpen (last.carried ++ (last.own ++ [.entry (.lossDetected t y)])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]; unfold activeOpen; rw [entries_snoc_entry]; unfold lastCall; simp
  simp only [hproj, hlis, hact]

theorem recReads_snoc_last_lossDetected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {init : List (Inc Message)} {last : Inc Message}
    {t : Nat} {y : UInt32}
    (hrec : RecReads cfgOf secret tolPpm cfg tl (init ++ [last]))
    (htime : ∀ x ∈ tl, ∀ tx, x.ev.time = some tx → tx ≤ t)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.lossDetected t y]) last.start.isReopened (cookie := last.own.any Ev.isRebuilt)) :
    RecReads cfgOf secret tolPpm cfg (tl ++ [⟨none, none, .entry (.lossDetected t y)⟩])
      (init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }]) := by
  let last' : Inc Message := { last with own := last.own ++ [.entry (.lossDetected t y)] }
  have hproj_eq : last'.proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.lossDetected t y)]))) =
      proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]
    exact proj_snoc_none _ _ rfl
  obtain ⟨hfirst, hlink, hpl, hreo, hlast_end, hmap, hpw, htags, hoks⟩ := hrec
  have hlen_tl : tl.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c0, rest, heq, hst, hcar⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨last', [], rfl, hst, hcar⟩
    | cons a tail =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨a, tail ++ [last'], rfl, hst, hcar⟩
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact TcpLayerTopHandshakeHostLog.linked_snoc_own_extend _ _ _ _ hlink
  · exact TcpLayerTopHandshakeHostLog.pairsLinked_snoc_own_extend _ _ _ hpl
  · exact incReopens_snoc_last_none_ev rfl hreo
  · intro c hc hend
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hprev := hlast_end last (by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
    have hns : nextStart last'.toConn = nextStart last.toConn := by
      unfold nextStart; rw [hproj_eq]
    rw [hns]
    exact hprev (by rw [← hproj_eq]; exact hend)
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact htime x hx ta hta
  · intro k x hx
    by_cases hlt : k < tl.length
    · rw [getElem?_snoc_lt hlt] at hx
      obtain ⟨c, hinc, htok⟩ := htags k x hx
      have hinc_eq := incAt_append_last_snoc init last (.entry (.lossDetected t y)) k (by omega)
      rw [hinc] at hinc_eq
      by_cases hlt_i : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        exact ⟨c, hinc_eq, htok⟩
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        have hc_eq : c = last := by
          have := incAt_append_last_tail_lh init last k hlt_i (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        subst hc_eq
        exact ⟨last', hinc_eq, htok⟩
    · by_cases heq : k = tl.length
      · subst heq
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        refine ⟨last', ?_, ?_⟩
        · rw [hlen_tl]; exact incAt_append_last_at_end init last (.entry (.lossDetected t y))
        · refine ⟨fun _ h => (by cases h), fun h => (by simp [Ev.addressed] at h), ?_⟩
          exact ⟨fun _ _ _ h => (by simp [Ev.ends] at h), trivial⟩
      · have hge : (tl ++ [(⟨none, none, .entry (.lossDetected t y)⟩ : Tagged Message)]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none hge] at hx; cases hx
  · intro c hc
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hoks c (List.mem_append_left _ hc)
    · obtain ⟨net, hnet, hok, -⟩ := hoks last (List.mem_append_right _ List.mem_cons_self)
      refine ⟨net, hnet, ?_, ?_⟩
      · intro ev hev
        simp only [last', List.mem_append, List.mem_singleton] at hev
        rcases hev with hev | rfl
        · exact hok ev hev
        · trivial
      · simp only [last', Inc.toConn, Conn.log, ← List.append_assoc, entries_snoc_entry]
        exact (hlast_ok net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm

/-- Append a loss detection to the existing record, given the extended log's
endpoint rules read with the host observations of `last` before the event. -/
theorem hostReads_snoc_conn_lossDetected {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message}
    {t : Nat} {y : UInt32}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.lossDetected t y]) last.start.isReopened
        (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) (cookie := last.own.any Ev.isRebuilt))
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.lossDetected t y)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.lossDetected t y)] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  intro ev cs'
  let tag : Tagged Message := ⟨none, none, .entry (.lossDetected t y)⟩
  have reads := hhr.1 nm hmem
  rw [hcs_nm] at reads
  obtain ⟨net, hnet, hown, -⟩ := reads.incOk last (by simp)
  obtain ⟨_, _, _, reopens, lastStart, _, _, _, _⟩ := reads
  have sameProto : (extendLast last tag.ev).proto = last.proto := by
    change proj (entries (last.carried ++ (last.own ++ [.entry (.lossDetected t y)]))) = last.proto
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ _ rfl]
    rfl
  have sameNext : nextStart (extendLast last tag.ev).toConn = nextStart last.toConn := by
    change (extendLast last tag.ev).toConn.proto = last.toConn.proto at sameProto
    simp only [nextStart, sameProto]
  have before : (extendLast last tag.ev).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro x member
      rcases List.mem_append.mp member with old | new
      · exact hown x old
      · rw [List.mem_singleton.mp new]
        trivial
    · change EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ (last.own ++ [.entry (.lossDetected t y)])))
        last.start.isReopened (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last)
        ((last.own ++ [Ev.entry (.lossDetected t y)]).any Ev.isRebuilt)
      rw [← List.append_assoc, entries_snoc_entry]
      exact (hlast_ok net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  have noReceive : ∀ rx more, Entry.received rx more ∉ entries [tag.ev] := by
    intro rx more
    simp [tag, entries]
  have nextOk := incOk_snoc_no_receive hhr hmem hcs_nm tag noReceive complete before
  refine hostReads_snoc hhr hmem hcs_nm tag htime rfl ?_ rfl rfl
    (fun _ _ => trivial) ?_ ?_ complete (fun _ same => nomatch same)
    (HandoffIssChange.of_eq ?_) nextOk ?_
  · simp [tag, TagOk, Fits, Ev.ends, Ev.addressed, Ev.openCall, OpensOk]
  · intro endedAfter
    rw [sameNext]
    rw [sameProto] at endedAfter
    exact (lastStart last (by rw [List.getLast?_concat]) endedAfter).resolve_right
      (hnot_tl endedAfter)
  · intro p member
    simpa only [tag, extendLast, TcpLayerTopRecoverable.total,
      stateOf_append_last_snoc_lossDetected_end init last t y] using member
  · change (sndState last.agreed (extendLast last tag.ev).proto).iss =
      (sndState last.agreed last.proto).iss
    rw [sameProto]
  · exact incReopens_snoc_last_none_ev rfl reopens

#print axioms recReads_snoc_last_lossDetected
#print axioms hostReads_snoc_conn_lossDetected

end TcpLayerTopDataRfcLossHost
