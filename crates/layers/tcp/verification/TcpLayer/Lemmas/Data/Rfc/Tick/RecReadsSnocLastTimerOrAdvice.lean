import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Tick.CongestionNowSnocTimerOrAdvice
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcTick

variable {Message : Type}

/-! ## `RecReads` and `HostReads` snoc preservation for `.timerExpired` and `.negativeAdvice` -/

private theorem linked_snoc_last_tk {before : Option (Conn Message)} {init : List (Conn Message)}
    {last last' : Conn Message}
    (hlk : Linked before (init ++ [last]))
    (hst : last'.start = last.start)
    (hcar : last'.carried = last.carried)
    (_hag : last'.agreed = last.agreed) :
    Linked before (init ++ [last']) := by
  induction init generalizing before with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hlk ⊢
      rcases hlk with ⟨⟨hend, hns, hmat⟩, -⟩
      refine ⟨⟨hend, by rw [hst]; exact hns, ?_⟩, trivial⟩
      rw [hst]
      cases h : last.start
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar]; exact hmat
    | cons b t' =>
      simp only [List.cons_append] at hlk ⊢
      exact ⟨hlk.1, ih hlk.2⟩

private theorem pairsLinked_snoc_last_tk {init : List (Inc Message)} {last : Inc Message}
    {ev : Ev Message} (hpl : PairsLinked (init ++ [last])) :
    PairsLinked (init ++ [{ last with own := last.own ++ [ev] }]) := by
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hpl ⊢
      refine ⟨?_, trivial⟩
      rcases hpl.1 with hp | ⟨hs, -⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hs, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at hpl ⊢
      exact ⟨hpl.1, ih hpl.2⟩

theorem incAt_append_last_tail_tk (init : List (Inc Message)) (last : Inc Message)
    (k : Nat) (hge : ¬ k < (init.map fun c => c.own).flatten.length)
    (hlt : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [last]) k = some last := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hlt ⊢
    unfold incAt; simp only [hlt, ↓reduceIte]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hge hlt ⊢
    unfold incAt
    have hna : ¬ (k < a.own.length) := by omega
    simp only [hna, ↓reduceIte]
    exact ih (k - a.own.length) (by omega) (by omega)

private theorem current_append_last_at_end_tk (init : List (Inc Message)) (last : Inc Message) :
    current (init ++ [last]) ((init.map fun c => c.own).flatten.length + last.own.length) =
      some (last, last.carried ++ last.own) := by
  induction init with
  | nil => simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
      rw [hsub]
      exact ih

theorem mem_of_mem_subLog_tk {nm : Nat} {log : List (HostEv Message)} {x : Tagged Message}
    (hx : x ∈ subLog nm log) : HostEv.conn nm x ∈ log := by
  induction log with
  | nil => simp [subLog] at hx
  | cons e rest ih =>
    cases e with
    | conn n y =>
      simp only [subLog] at hx
      by_cases hn : n = nm
      · subst hn
        simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest)
      · simp only [hn, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | _ =>
      simp only [subLog] at hx
      exact List.mem_cons_of_mem _ (ih hx)

private theorem incReopens_snoc_last_none_ev_tk {Secret : Type}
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

private theorem listens_snoc_timerOrAdvice (l : List (Ev Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    listens (l ++ [.entry e]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  unfold lastCall
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem stateOf_append_last_snoc_ta_end (init : List (Inc Message))
    (last : Inc Message) (e : Entry Message) (he : IsTimerOrAdvice e)
    (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry e] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h1 := current_append_last_snoc_end init last (.entry e)
  have h2 := current_append_last_at_end_tk init last
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
      proj (entries (last.carried ++ last.own)) := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ _ (isTimerOrAdvice_event?_none he)]
  have hlis : listens (last.carried ++ (last.own ++ [.entry e])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]; exact listens_snoc_timerOrAdvice _ e he
  have hact : activeOpen (last.carried ++ (last.own ++ [.entry e])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]; unfold activeOpen; rw [entries_snoc_entry]; unfold lastCall
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  simp only [hproj, hlis, hact]

theorem recReads_snoc_last_timerOrAdvice {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {init : List (Inc Message)} {last : Inc Message}
    {e : Entry Message} (he : IsTimerOrAdvice e)
    (hrec : RecReads cfgOf secret tolPpm cfg tl (init ++ [last]))
    (htime : ∀ x ∈ tl, ∀ tx, x.ev.time = some tx → tx ≤ e.time)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened (cookie := last.own.any Ev.isRebuilt)) :
    let tagPair : Option (Lookup.Pair Address) :=
      if (Ev.entry e).addressed then some last.pair else none
    RecReads cfgOf secret tolPpm cfg (tl ++ [⟨tagPair, none, .entry e⟩])
      (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  intro tagPair
  let last' : Inc Message := { last with own := last.own ++ [.entry e] }
  have hnone := isTimerOrAdvice_event?_none he
  have hproj_eq : last'.proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
      proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]
    exact proj_snoc_none _ _ hnone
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
    exact linked_snoc_last_tk hlink rfl rfl rfl
  · exact pairsLinked_snoc_last_tk hpl
  · exact incReopens_snoc_last_none_ev_tk hnone hreo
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
    simp only [Ev.time, Option.some.injEq] at htb; subst htb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact htime x hx ta hta
  · intro k x hx
    by_cases hlt : k < tl.length
    · rw [getElem?_snoc_lt hlt] at hx
      obtain ⟨c, hinc, htok⟩ := htags k x hx
      have hinc_eq := incAt_append_last_snoc init last (.entry e) k (by omega)
      rw [hinc] at hinc_eq
      by_cases hlt_i : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        exact ⟨c, hinc_eq, htok⟩
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        have hc_eq : c = last := by
          have := incAt_append_last_tail_tk init last k hlt_i (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        subst hc_eq
        exact ⟨last', hinc_eq, htok⟩
    · by_cases heq : k = tl.length
      · subst heq
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        refine ⟨last', ?_, ?_⟩
        · rw [hlen_tl]; exact incAt_append_last_at_end init last (.entry e)
        · rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
          · dsimp only [tagPair, Ev.addressed]
            exact ⟨fun _ h => (by cases h), fun h => (by cases h), ⟨fun _ _ _ h => (by cases h), trivial⟩⟩
          · dsimp only [tagPair, Ev.addressed]
            exact ⟨fun p hp => (by cases hp; rfl), fun _ => rfl, ⟨fun _ _ _ h => (by cases h), trivial⟩⟩
          · dsimp only [tagPair, Ev.addressed]
            exact ⟨fun _ h => (by cases h), fun h => (by cases h), ⟨fun _ _ _ h => (by cases h), trivial⟩⟩
      · have hge : (tl ++ [(⟨tagPair, none, .entry e⟩ : Tagged Message)]).length ≤ k := by simp; omega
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
        · rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
      · simp only [last', Inc.toConn, Conn.log, ← List.append_assoc, entries_snoc_entry]
        exact (hlast_ok net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm

/-! ## Pure endpoint observer snoc lemmas for `.timerExpired` and `.negativeAdvice` -/

theorem proj_snoc_timerOrAdvice (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    proj (tr ++ [e]) = proj tr :=
  proj_snoc_none tr e (isTimerOrAdvice_event?_none he)

theorem dupAcks_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    dupAcks a (tr ++ [.timerExpired t]) = 0 := by
  unfold dupAcks; rw [prefixes_snoc, List.foldl_append]; rfl

theorem dupAcks_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    dupAcks a (tr ++ [.negativeAdvice t]) = dupAcks a tr := by
  unfold dupAcks; rw [prefixes_snoc, List.foldl_append]; rfl

theorem inRecovery_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    inRecovery a (tr ++ [.timerExpired t]) = false := by
  unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl

theorem inRecovery_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    inRecovery a (tr ++ [.negativeAdvice t]) = inRecovery a tr := by
  unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl

theorem lossEpisode_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    lossEpisode a (tr ++ [.timerExpired t]) =
      (none, match (lossEpisode a tr).1 with
        | some ep =>
          let st := sndState a (proj tr)
          some { start := ep.recover, windowEnd := st.nxt + UInt32.ofNat (max ep.flight 1) }
        | none => (lossEpisode a tr).2) := by
  unfold lossEpisode
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem lossEpisode_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    lossEpisode a (tr ++ [.negativeAdvice t]) = lossEpisode a tr := by
  unfold lossEpisode; rw [prefixes_snoc, List.foldl_append]; rfl

theorem sackedBlocksSinceRto_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    sackedBlocksSinceRto a (tr ++ [.timerExpired t]) = [] := by
  rw [sackedBlocksSinceRto_snoc]; rfl

theorem sackedBlocksSinceRto_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    sackedBlocksSinceRto a (tr ++ [.negativeAdvice t]) = sackedBlocksSinceRto a tr := by
  rw [sackedBlocksSinceRto_snoc]; rfl

theorem sentNew_snoc_timerOrAdvice (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    sentNew a (tr ++ [e]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc, List.map_append, List.sum_append]
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem written_snoc_timerOrAdvice (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    written (tr ++ [e]) = written tr := by
  unfold written sendStream
  rw [List.filterMap_append]
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem receivedStream_snoc_timerOrAdvice (tr : List (Entry Message)) (e : Entry Message)
    (he : IsTimerOrAdvice e) :
    receivedStream (tr ++ [e]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem lastReductionOffset_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    lastReductionOffset a (tr ++ [.timerExpired t]) =
      if onlyZeroWindowProbeOutstanding a (proj tr) then lastReductionOffset a tr
      else some (sentNew a tr) := by
  unfold lastReductionOffset
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem lastReductionOffset_snoc_negativeAdvice (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    lastReductionOffset a (tr ++ [.negativeAdvice t]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem reducedThisWindow_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    reducedThisWindow a (tr ++ [.timerExpired t]) =
      if onlyZeroWindowProbeOutstanding a (proj tr) then reducedThisWindow a tr else true := by
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_timerExpired, sentNew_snoc_timerOrAdvice a tr _ (Or.inl ⟨t, rfl⟩)]
  have hproj : proj (tr ++ [.timerExpired t]) = proj tr := by
    simp [proj, Entry.event?]
  rw [hproj]
  cases hp : onlyZeroWindowProbeOutstanding a (proj tr) <;> simp [hp]

theorem settings_snoc_timerOrAdvice (cfg : EndpointConfig) (tr : List (Entry Message))
    (e : Entry Message) (he : IsTimerOrAdvice e) :
    nagleOn cfg (tr ++ [e]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [e]) = cubicOn tr ∧
    r2Now cfg (tr ++ [e]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [e]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [e]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [e]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [e]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [e]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [e]) = openedPassively tr ∧
    listening (tr ++ [e]) = listening tr := by
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [e]) f = lastCall tr f := by
    intro α f
    unfold lastCall
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have settings (defaults : Settings) : Settings.read defaults (tr ++ [e]) = Settings.read defaults tr := by
    rw [Settings.read_append]
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn; rw [show settingsNow cfg (tr ++ [e]) = settingsNow cfg tr from settings _]
  · unfold cubicOn; rw [settings]
  · unfold r2Now; rw [show settingsNow cfg (tr ++ [e]) = settingsNow cfg tr from settings _]
  · unfold userTimeoutNow; rw [settings]
  · unfold keepAliveNow; rw [show settingsNow cfg (tr ++ [e]) = settingsNow cfg tr from settings _]
  · unfold reportsOn; rw [show settingsNow cfg (tr ++ [e]) = settingsNow cfg tr from settings _]
  · unfold diffservNow; rw [show settingsNow cfg (tr ++ [e]) = settingsNow cfg tr from settings _]
  · unfold ttlNow; rw [show settingsNow cfg (tr ++ [e]) = settingsNow cfg tr from settings _]
  · unfold openedPassively; rw [hlc]
  · unfold listening; rw [hlc, proj_snoc_timerOrAdvice tr e he]

theorem connectionLive_snoc_timerOrAdvice (a : Agreed) (tr : List (Entry Message))
    (reopened : Bool) (e : Entry Message) (he : IsTimerOrAdvice e) :
    connectionLive a (tr ++ [e]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_snoc_timerOrAdvice tr e he, List.any_append]
  have hno : e.openCall = false := by
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  simp [hno]

#print axioms lossEpisode_snoc_timerExpired
#print axioms reducedThisWindow_snoc_timerExpired
#print axioms settings_snoc_timerOrAdvice
#print axioms connectionLive_snoc_timerOrAdvice

end TcpLayerTopDataRfcTick
