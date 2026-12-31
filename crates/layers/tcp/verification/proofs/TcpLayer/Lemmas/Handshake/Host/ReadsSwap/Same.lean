import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame
import TcpLayer.Lemmas.Frame.Host.NoProcAgreed
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # `HostReads` when a record's live log is read under an `Agreed` that reads it the same

A crossed handshake can fix Timestamps or window scaling only with the peer's
`<SYN,ACK>`, after the peer's `<SYN>` was processed (RFC 7323 sections 2.2 and
3.2). From then on the record's last log is read under the `Agreed` value the
`<SYN,ACK>` completes. Where the two values read the log the same
(`TcpLayerTopAgreedSameBase.Same`) and the new one is allowed at every prefix
(`AgreedOk`), every host reading of the log and of its prefixes is the same
under either value: the phase (`stateOf`, `IncHostOpenOk`, the hard-ICMP
close) does not read it at all, the sequence in flight of a quoted segment
reads the send state, and the endpoint rules hold
(`TcpLayerTopAgreedSame.endpointTraceUntimed_agreed_same`).

* `hostReads_agreed_swap_same`: `HostReads` of the host's log with the record's
  last log read under `a'` instead, for a last log that is neither reopened
  nor resumed.
* `hostReads_snoc_conn_received_swap_same`: that, followed by
  `TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received`: the record takes a
  received segment into its last log and the log is read under `a'`.

The general lemmas on the swapped record list (`current_swap`,
`incAt_swap_pair`, `swapCs`, `evOk_of_readings`, the linking lemmas) are those
of `TcpLayerTopHandshakeHostReadsSwap`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopAgreedSameBase (Same same_append_left same_symm)
open TcpLayerTopHandshakeHostLog (totalOwn current_append_left current_append_right
  incAt_append_left incAt_append_right entries_append_hl)
open TcpLayerTopHandshakeHostReadsSwap (current_swap incAt_swap_pair getElem?_swap swapCs
  tsForNewAt_swap evOk_of_readings linked_swap pairsLinked_swap incReopens_replace_last
  toListenOk_of_readings)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostReadsSwapSame

variable {Message : Type}

/-! ## Prefixes of the last log -/

theorem same_prefix (L : Inc Message) {a' : Agreed} (h : Same L.agreed a' L.proto) (j : Nat) :
    Same L.agreed a' (proj (entries (L.carried ++ L.own.take j))) := by
  have hsplit : L.carried ++ L.own = (L.carried ++ L.own.take j) ++ L.own.drop j := by
    rw [List.append_assoc, List.take_append_drop]
  have h' : Same L.agreed a' (proj (entries (L.carried ++ L.own))) := h
  rw [hsplit, entries_append_hl, TcpLayerTopHandshakeSynSentAgreedUserCommon.proj_append] at h'
  exact same_append_left h'

/-! ## `stateOf` with the last log swapped: the phase does not read the `Agreed` value -/

theorem stateOf_swap (init : List (Inc Message)) (L : Inc Message) (a' : Agreed) (k : Nat)
    (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [{ L with agreed := a' }]) k aw = stateOf (init ++ [L]) k aw := by
  unfold stateOf
  rcases current_swap init L a' k with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, h2]
    dsimp only
    rw [TcpLayerTopDataAgreedIndep.phase_agreed_indep a' L.agreed]

section Readings

variable {cs : Nat → List (Inc Message)} {nm : Nat} {init : List (Inc Message)}
  {L : Inc Message} (a' : Agreed)

theorem recordAt_swap (hcs : cs nm = init ++ [L]) (pre : List (HostEv Message)) (n : Nat) :
    recordAt (swapCs cs nm init L a') pre n = recordAt cs pre n := by
  unfold recordAt swapCs
  by_cases hn : n = nm
  · subst hn
    simp only [↓reduceIte, hcs]
    exact stateOf_swap init L a' _ _
  · simp only [hn, ↓reduceIte]

theorem held_swap (hcs : cs nm = init ++ [L]) (pre : List (HostEv Message)) :
    held (swapCs cs nm init L a') pre = held cs pre := by
  unfold held
  simp only [recordAt_swap a' hcs]

theorem hardIcmpCloseOk_swap (hcs : cs nm = init ++ [L]) (hsame : Same L.agreed a' L.proto)
    {pre : List (HostEv Message)} {n t : Nat} {passive : Bool}
    (h : HardIcmpCloseOk cs pre n t passive) :
    HardIcmpCloseOk (swapCs cs nm init L a') pre n t passive := by
  by_cases hn : n = nm
  · subst hn
    obtain ⟨tag, e, c, evs, hlast, he, hcur, htcp, hquote, hhard, hcode, hin, hopen, hclose⟩ := h
    rw [hcs] at hcur
    rcases current_swap init L a' (subLog n pre).length with h' | ⟨h1, h2⟩
    · refine ⟨tag, e, c, evs, hlast, he, ?_, htcp, hquote, hhard, hcode, hin, hopen, hclose⟩
      unfold swapCs
      simp only [↓reduceIte]
      rw [h', hcur]
    · rw [h1] at hcur
      simp only [Option.some.injEq, Prod.mk.injEq] at hcur
      obtain ⟨rfl, rfl⟩ := hcur
      have hpre := same_prefix L hsame ((subLog n pre).length - totalOwn init)
      refine ⟨tag, e, { L with agreed := a' }, _, hlast, he, ?_, htcp, hquote, hhard, hcode, ?_,
        hopen, ?_⟩
      · unfold swapCs
        simp only [↓reduceIte]
        exact h2
      · dsimp only
        rw [TcpLayerTopAgreedSameUserCommon.seqInFlight_same a' L.agreed (same_symm hpre)]
        exact hin
      · dsimp only
        unfold CloseOk at hclose ⊢
        rw [TcpLayerTopDataAgreedIndep.phase_agreed_indep a' L.agreed]
        exact hclose
  · obtain ⟨tag, e, c, evs, hlast, he, hcur, rest⟩ := h
    refine ⟨tag, e, c, evs, hlast, he, ?_, rest⟩
    unfold swapCs
    simp only [hn, ↓reduceIte]
    exact hcur

theorem kept_swap (hcs : cs nm = init ++ [L]) (pre : List (HostEv Message)) :
    kept (swapCs cs nm init L a') pre = kept cs pre := by
  unfold kept
  apply List.flatMap_congr
  intro n _
  unfold keptAt swapCs
  by_cases hn : n = nm
  · subst hn
    simp only [↓reduceIte, hcs]
    rcases current_swap init L a' (subLog n pre).length with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]
      cases awaitsAt n pre with
      | none => rfl
      | some w =>
        dsimp only
        rw [TcpLayerTopDataAgreedIndep.phase_agreed_indep a' L.agreed]
  · simp only [hn, ↓reduceIte]

end Readings

/-! ## `HostReads` with the last log swapped -/

/-- `HostReads` with the last log of record `nm` read under `a'`, for a last
log that is neither reopened nor resumed, which `last.agreed` and `a'` read
the same and whose every prefix allows `a'`. -/
theorem hostReads_agreed_swap_same {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message}
    (a' : Agreed)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hcs_nm : cs nm = init ++ [last])
    (named : nm ∈ names log) (live : ended last.proto = false)
    (hreo : last.start ≠ .reopened) (hres : last.start.isResumed = false)
    (hsame : Same last.agreed a' last.proto)
    (hag : ∀ net, network last.pair = some net → ∀ pe ∈ withPrefix last.proto,
      AgreedOk net.version ((cfgOf secret).of nm).rcvShiftWanted (pe.1 ++ [pe.2]) a')
    (hclk : ∀ net, network last.pair = some net → a'.tsOk = true →
      (txs last.proto).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk ((cfgOf secret).of nm).clock tolPpm (bytesSent last.proto) mslMs) :
    HostReads cfgOf secret tolPpm cfg log (swapCs cs nm init last a') cookies := by
  have hrec := recordAt_swap a' hcs_nm
  have hheld := held_swap a' hcs_nm
  have hts := tsForNewAt_swap (L := last) a' hcs_nm
  have hcsn : swapCs cs nm init last a' nm = init ++ [{ last with agreed := a' }] := by
    unfold swapCs; simp
  have hcso : ∀ n, n ≠ nm → swapCs cs nm init last a' n = cs n := by
    intro n hn; unfold swapCs; simp [hn]
  have noClose (t : Nat) : Ev.entry (.wire (.closed t .handOff)) ∉ last.own := by
    intro member
    have logged : Entry.wire (.closed t .handOff) ∈ entries last.log := by
      exact TcpLayerTopTimersTickReads.entry_mem_entries (List.mem_append_right _ member)
    exact TcpLayerTopDataRfcRx.not_mem_closed_of_ended_false live t .handOff
      (List.mem_filterMap.mpr ⟨_, logged, rfl⟩)
  have donorFrame {i n t : Nat} {x : Tagged Message} (atClose : log[i]? = some (.conn n x))
      (closes : x.ev = .entry (.wire (.closed t .handOff))) :
      current (swapCs cs nm init last a' n) (subLog n (log.take i)).length =
        current (cs n) (subLog n (log.take i)).length := by
    by_cases changed : n = nm
    · subst changed
      have own := (hreads.1 n named).ownEvents
      rw [hcs_nm] at own
      have before := TcpLayerTopFrameHostNoProcAgreed.handOff_close_before_last own noClose atClose closes
      rw [hcsn, hcs_nm, current_append_left init _ before, current_append_left init _ before]
    · rw [hcso n changed]
  have handoffOK : HandOffsOk log (swapCs cs nm init last a') := by
    have handoffs := hreads.2.handOffsOk
    have kept := TcpLayerTopFrameToListen.handOffsOk_append_non_handoff (M := []) (cs' := swapCs cs nm init last a')
      handoffs
      (fun _ _ _ _ _ _ successor => by simpa using successor)
      (fun _ _ _ member => nomatch member)
      (fun i n x t c evs _ atClose closes read =>
        ⟨c, evs, by rw [donorFrame atClose closes]; exact read,
          rfl, rfl, rfl⟩)
      (fun i _ => held_eq_of_recordAt (fun n _ => hrec _ n))
      (by
        intro i donor x t recipient y r m c evs within atClose closes read atNext _ c' readNew iss issued
        obtain ⟨c0, evs0, read0, _, rest⟩ := handoffs i donor x t atClose closes
        rw [read] at read0
        obtain ⟨rfl, rfl⟩ := Option.some.inj read0
        obtain ⟨recipient0, _, _, _, _, atNext0, _, _, _, _, floor⟩ := rest within
        have sameName := (HostEv.conn.inj (Option.some.inj (atNext0.symm.trans atNext))).1
        subst sameName
        by_cases changed : recipient0 = nm
        · subst changed
          rw [hcsn] at readNew
          by_cases early : (subLog recipient0 (log.take (i + 1))).length < totalOwn init
          · rw [incAt_append_left init _ early] at readNew
            exact floor c' (by rw [hcs_nm, incAt_append_left init _ early]; exact readNew) iss issued
          · have past := Nat.le_of_not_lt early
            rw [incAt_append_right init _ past] at readNew
            have bound : (subLog recipient0 (log.take (i + 1))).length - totalOwn init <
                last.own.length := by
              by_contra no
              simp [incAt, no] at readNew
            simp only [incAt, bound, ↓reduceIte, Option.some.injEq] at readNew
            subst readNew
            have issuedOld : (sndState last.agreed last.proto).iss = some iss := by
              rw [TcpLayerTopAgreedSameBase.sndState_agreed_same last.agreed a' last.proto hsame]
              exact issued
            exact floor last (by rw [hcs_nm, incAt_append_right init _ past]; simp [incAt, bound])
              iss issuedOld
        · rw [hcso recipient0 changed] at readNew
          exact floor c' readNew iss issued)
    rw [List.append_nil] at kept
    exact kept
  have oldLink := (hreads.1 nm named).linked
  rw [hcs_nm] at oldLink
  have notOld : last ∉ init := fun m =>
    Bool.false_ne_true (live.symm.trans (TcpProtoSpec.HostCalls.Uniq.ended_of_mem_init_linked init last oldLink last m))
  have notNew : ({ last with agreed := a' } : Inc Message) ∉ init := fun m =>
    Bool.false_ne_true (live.symm.trans
      (TcpProtoSpec.HostCalls.Uniq.ended_of_mem_init_linked init last oldLink { last with agreed := a' } m))
  have sameOffer (k : Nat) :
      hostStaleOffer log (swapCs cs nm init last a') nm { last with agreed := a' } k =
        hostStaleOffer log cs nm last k := by
    unfold hostStaleOffer
    rw [hcsn, hcs_nm, incPriorLens_last_of_not_mem notOld, incPriorLens_last_of_not_mem notNew]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    change hostOfferAtOffset log (swapCs cs nm init last a') nm _ last k = _
    exact hostOfferAtOffset_congr (fun i _ n _ => ⟨by rw [hrec], hts _ n⟩)
  have carryHanded (old : hostHandedOff log cs nm last = true) :
      hostHandedOff log (swapCs cs nm init last a') nm { last with agreed := a' } = true := by
    obtain ⟨_, every⟩ := hostHandedOff_eq_true_iff.mp old
    rw [hcs_nm, incPriorLens_last_of_not_mem notOld] at every
    apply hostHandedOff_eq_true_iff.mpr
    rw [hcsn, incPriorLens_last_of_not_mem notNew]
    refine ⟨by simp, fun prior member => ?_⟩
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp (every _ List.mem_cons_self)
    have priorEq : init.foldl (fun n d => n + d.own.length) 0 = totalOwn init := by
      simp [foldl_own_length_eq, totalOwn]
    have bound : totalOwn init ≤ init.foldl (fun n d => n + d.own.length) 0 + receipt.ownIndex := by omega
    have hcur : current (swapCs cs nm init last a' nm)
        (init.foldl (fun n d => n + d.own.length) 0 + receipt.ownIndex) =
        some ({ last with agreed := a' }, receipt.listenLog) := by
      rw [hcsn, current_append_right init _ (by simp) bound]
      have read := receipt.listenerCurrent
      rw [hcs_nm, current_append_right init _ (by simp) bound] at read
      have eq := congrArg Prod.snd (Option.some.inj read)
      change last.carried ++ last.own.take
        (init.foldl (fun n d => n + d.own.length) 0 + receipt.ownIndex - totalOwn init) = receipt.listenLog at eq
      change some ({ last with agreed := a' },
        last.carried ++ last.own.take
          (init.foldl (fun n d => n + d.own.length) 0 + receipt.ownIndex - totalOwn init)) = _
      rw [eq]
    exact hostHandedOffAtOffset_receipt.mpr ⟨{
      receipt with
      previousCurrent := by rw [donorFrame receipt.atClose receipt.closes]; exact receipt.previousCurrent
      selects := by
        rw [firstMatchingListener_congr (fun n _ => congrArg (·.listening) (hrec _ n))]
        exact receipt.selects
      connectionPair := receipt.connectionPair
      ownBound := receipt.ownBound
      ownEvent := receipt.ownEvent
      listenerCurrent := hcur
      listenerStart := by
        rw [TcpLayerTopDataAgreedIndep.phase_agreed_indep a' last.agreed]
        exact receipt.listenerStart }⟩
  have lastOk : ({ last with agreed := a' } : Inc Message).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer log (swapCs cs nm init last a') nm { last with agreed := a' })
      (hostHandedOff log (swapCs cs nm init last a') nm { last with agreed := a' }) := by
    obtain ⟨net, hnet, hev, htr⟩ := (hreads.1 nm named).incOk last (by rw [hcs_nm]; simp)
    have trace := TcpLayerTopAgreedSame.endpointTraceUntimed_agreed_same (ownConfig cfgOf nm) secret net tolPpm cfg
      last.agreed a' _ hsame (hag net hnet) htr (hclk net hnet)
    have reading := trace.congr_staleOffer (fun i _ _ _ _ => (sameOffer i).symm)
    refine ⟨net, hnet, hev, reading.replace_isnClockDrivenOk fun notHanded ck => ?_⟩
    refine reading.isnClockDrivenOk ?_ ck
    cases old : hostHandedOff log cs nm last
    · rfl
    · rw [carryHanded old] at notHanded
      cases notHanded
  have swappedOK := recReads_extendLast_preserve_init (log := log) (suf := [])
    hcs_nm hcsn (hreads.1 nm named).ownEvents (hreads.1 nm named).incOk
    (by rw [List.append_nil]; exact lastOk)
    (fun i _ _ _ _ _ _ atRecipient _ => by rw [List.append_nil] at atRecipient
                                           exact (List.getElem?_eq_some_iff.mp atRecipient).1)
    (fun i _ _ _ _ atClose closes => by rw [donorFrame atClose closes])
    (fun i _ n _ => ⟨by rw [hrec], hts _ n⟩)
  rw [List.append_nil] at swappedOK
  obtain ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, htol, hpw⟩ := hreads
  refine ⟨?_, ?_, ⟨hopen1, ?_⟩, ?_, ?_, ?_, hpw.1, handoffOK,
    TcpLayerCookie.cookieOpensOk_congr hpw.2.2 (fun i _ n _ => hrec _ n)⟩
  -- RecReads of every record
  · intro n hn
    by_cases heq : n = nm
    · subst heq
      rw [hcsn]
      have hr := hrecs n hn
      rw [hcs_nm] at hr
      obtain ⟨hfirst, hlink, hplink, hreop, hlastend, hflat, hpw', htag, hok⟩ := hr
      refine ⟨?_, linked_swap last a' hres none init hlink, pairsLinked_swap last a' init hplink,
        incReopens_replace_last (ownConfig cfgOf n) secret tolPpm last ({ last with agreed := a' } : Inc Message)
          rfl hreo hres init hreop, ?_, ?_, hpw',
        ?_, ?_⟩
      · obtain ⟨c, rest, heq, hs, hc⟩ := hfirst
        cases init with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨hlc, -⟩ := heq
          subst hlc
          exact ⟨{ last with agreed := a' }, [], rfl, hs, hc⟩
        | cons i init' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨hic, -⟩ := heq
          subst hic
          exact ⟨i, init' ++ [{ last with agreed := a' }], rfl, hs, hc⟩
      · intro c hc hend
        rw [List.getLast?_append, List.getLast?_singleton] at hc
        simp only [Option.some_or, Option.some.injEq] at hc
        subst hc
        exact hlastend last (by rw [List.getLast?_append, List.getLast?_singleton]; rfl) hend
      · rw [hflat]
        simp only [List.map_append, List.map_cons, List.map_nil]
      · intro k x hx
        obtain ⟨c0, hc0, htag0⟩ := htag k x hx
        have hp := incAt_swap_pair init last a' k
        rw [hc0] at hp
        cases hi : incAt (init ++ [{ last with agreed := a' }]) k with
        | none => rw [hi] at hp; cases hp
        | some c =>
          rw [hi] at hp
          simp only [Option.map_some, Option.some.injEq] at hp
          exact ⟨c, rfl, by rw [hp]; exact htag0⟩
      · intro c hc
        exact swappedOK c (by rw [hcsn]; exact hc)
    · have appended := TcpLayerTopFrameToListen.recReads_append_same (suffix := [])
        (cs' := swapCs cs nm init last a') (hrecs n hn) (by rw [List.append_nil]) (hcso n heq)
        (fun i _ _ _ _ atClose closes => by rw [donorFrame atClose closes])
        (fun i _ m _ => ⟨by rw [hrec], hts _ m⟩)
      rw [List.append_nil] at appended
      exact appended
  -- EvOk
  · intro i e hi
    exact evOk_of_readings (hheld _).symm (fun n => (hrec _ n).symm) (fun n => (hts _ n).symm)
      (fun n t p hh => hardIcmpCloseOk_swap a' hcs_nm hsame hh) (kept_swap a' hcs_nm _).symm
      (hevok i e hi)
  -- IncHostOpenOk: refusals
  · intro i t l la hi
    obtain ⟨n, hn, c, evs, hcur, hend', hp1, hp2, hdisj⟩ := hopen2 i t l la hi
    by_cases heqn : n = nm
    · subst heqn
      rw [hcs_nm] at hcur
      rcases current_swap init last a' (subLog n (log.take i)).length with h' | ⟨h1, h2⟩
      · exact ⟨n, hn, c, evs, by rw [hcsn, h', hcur], hend', hp1, hp2, hdisj⟩
      · rw [h1] at hcur
        simp only [Option.some.injEq, Prod.mk.injEq] at hcur
        obtain ⟨rfl, rfl⟩ := hcur
        have hph := TcpLayerTopDataAgreedIndep.phase_agreed_indep a' last.agreed
          (proj (entries (last.carried ++ last.own.take
            ((subLog n (log.take i)).length - totalOwn init))))
        refine ⟨n, hn, { last with agreed := a' }, _, by rw [hcsn]; exact h2, hend', ?_, ?_, ?_⟩
        · dsimp only; rw [hph]; exact hp1
        · dsimp only; rw [hph]; exact hp2
        · dsimp only; rw [hph]; exact hdisj
    · exact ⟨n, hn, c, evs, by rw [hcso n heqn]; exact hcur, hend', hp1, hp2, hdisj⟩
  -- 4-tuple uniqueness
  · intro i n1 n2 p hne h1 h2
    rw [hrec] at h1 h2
    exact huniq i n1 n2 p hne h1 h2
  -- active OPEN collision
  · intro i n y t l b r p hi hy hp n' hne
    rw [hrec]
    apply hact i n y t l b r p hi hy _ n' hne
    rcases hp with hp | ⟨c, hinc, hcp⟩
    · exact Or.inl hp
    · by_cases heqn : n = nm
      · subst heqn
        rw [hcsn] at hinc
        have hpair := incAt_swap_pair init last a' (subLog n (log.take i)).length
        rw [hinc] at hpair
        cases hi0 : incAt (init ++ [last]) (subLog n (log.take i)).length with
        | none => rw [hi0] at hpair; cases hpair
        | some c0 =>
          rw [hi0] at hpair
          simp only [Option.map_some, Option.some.injEq] at hpair
          exact Or.inr ⟨c0, by rw [hcs_nm]; exact hi0, by rw [← hpair]; exact hcp⟩
      · exact Or.inr ⟨c, by rw [← hcso n heqn]; exact hinc, hcp⟩
  -- ToListenOk
  · refine toListenOk_of_readings ?_ ?_ htol
    · intro n
      by_cases heqn : n = nm
      · subst heqn
        rw [hcsn, hcs_nm]
        simp only [List.map_append, List.map_cons, List.map_nil]
      · rw [hcso n heqn]
    · intro n idx c hc hend hns
      by_cases heqn : n = nm
      · subst heqn
        rw [hcsn] at hc
        rcases getElem?_swap init last a' idx c hc with hc' | ⟨rfl, hc'⟩
        · exact ⟨c, by rw [hcs_nm]; exact hc', hend, hns⟩
        · exact ⟨last, by rw [hcs_nm]; exact hc', hend, hns⟩
      · exact ⟨c, by rw [← hcso n heqn]; exact hc, hend, hns⟩

#print axioms hostReads_agreed_swap_same

/-- The record `nm` takes a received segment into its last log, and that log is
read under `a'`: `hostReads_agreed_swap_same`, then
`TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received`. -/
theorem hostReads_snoc_conn_received_swap_same {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (a' : Agreed)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hreo : last.start ≠ .reopened) (hres : last.start.isResumed = false)
    (hsame : Same last.agreed a' last.proto)
    (hag : ∀ net, network last.pair = some net → ∀ pe ∈ withPrefix last.proto,
      AgreedOk net.version ((cfgOf secret).of nm).rcvShiftWanted (pe.1 ++ [pe.2]) a')
    (hend : ended last.proto = false)
    (hph : phase last.agreed last.proto ≠ .start)
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ x.t)
    (hlast_ok :
      let ev : HostEv Message := .conn nm ⟨some last.pair, none, .entry (.received x m)⟩
      let extended := ({ last with agreed := a', own := last.own ++ [.entry (.received x m)] } : Inc Message)
      let records := fun n => if n = nm then init ++ [extended] else cs n
      extended.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer (log ++ [ev]) records nm extended)
        (hostHandedOff (log ++ [ev]) records nm extended))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hdispatch : Lookup.Dispatch (held cs log) last.pair x.arrival (.tcb last.pair)) :
    HostReads cfgOf secret tolPpm cfg
      (log ++ [.conn nm ⟨some last.pair, none, .entry (.received x m)⟩])
      (fun n => if n = nm then
        init ++ [{ last with agreed := a', own := last.own ++ [.entry (.received x m)] }] else cs n) cookies := by
  have hsw := hostReads_agreed_swap_same a' hreads hcs_nm hmem hend hreo hres hsame hag
    (fun _ _ => TcpLayerTopHandshakeHostReadsSwap.tsClockClause_of_ok_snoc_received (cfgOf := ownConfig cfgOf nm) last a' x m hlast_ok)
  have hcsn : swapCs cs nm init last a' nm = init ++ [{ last with agreed := a' }] := by
    unfold swapCs; simp
  have hrecs := (hreads.1 nm hmem)
  rw [hcs_nm] at hrecs
  have hreop := incReopens_replace_last (ownConfig cfgOf nm) secret tolPpm last
    { last with agreed := a', own := last.own ++ [.entry (.received x m)] } rfl hreo hres init
    hrecs.2.2.2.1
  have hph' : phase ({ last with agreed := a' } : Inc Message).agreed
      ({ last with agreed := a' } : Inc Message).proto ≠ .start := by
    show phase a' last.proto ≠ .start
    rw [TcpLayerTopDataAgreedIndep.phase_agreed_indep a' last.agreed]
    exact hph
  have hfun : (fun n => if n = nm then
        init ++ [{ ({ last with agreed := a' } : Inc Message) with
          own := ({ last with agreed := a' } : Inc Message).own ++ [.entry (.received x m)] }]
        else swapCs cs nm init last a' n) =
      (fun n => if n = nm then
        init ++ [{ last with agreed := a', own := last.own ++ [.entry (.received x m)] }] else cs n) := by
    funext n
    by_cases hn : n = nm
    · simp only [hn, ↓reduceIte]
    · unfold swapCs; simp only [hn, ↓reduceIte]
  have step := TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received (last := { last with agreed := a' })
    (x := x) (m := m) hsw hmem hcsn hend hph' htime hfits hno_reopen_act hreop
    (by rw [held_swap a' hcs_nm]; exact hdispatch) complete
    (by dsimp only [TcpLayerTopRecoverable.extendLast]; rw [hfun]; exact hlast_ok)
  rw [hfun] at step
  exact step

#print axioms hostReads_snoc_conn_received_swap_same

end TcpLayerTopHandshakeHostReadsSwapSame
