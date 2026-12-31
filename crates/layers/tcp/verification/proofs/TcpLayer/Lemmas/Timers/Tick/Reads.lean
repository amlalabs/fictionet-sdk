import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # Appending several events of one record keeps the host reading

A timer tick logs several entries for one record at once (an R2 close logs
the expiry, the deletion and the report; a backoff logs the expiry, the new
congestion state, the window reduction, the negative advice and the
report). The endpoint rules (`EndpointTraceUntimed`) are not closed under
prefixes (`CloseReportOk` wants the report after the close), so the one-event
step `TcpLayerTopRecoverable.hostReads_snoc` cannot be applied once per
entry. This module proves the step for a whole list of the record's events,
asking the connection's rules only of the final log.

* `hostReads_append_entries`: record `nm`'s connection logs are
  `pre ++ [c]`; appending the record's events `xs` (no OPEN call, all at a
  time `t` no earlier than any event of the host log, each fitting the
  log's pair and meeting the host's arrival rules) keeps the host reading
  with `c` extended by the events of `xs`, given that the final log meets
  the connection's rules, that the record holds no TCB part way through
  that it did not hold before, and that a final log that ends starts the
  record afresh (a log that returns to LISTEN has a next log, which the
  reincarnating steps in `TcpLayerTopTimersTickReturnReads` append).
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopRecoverable (total names_append subLog_take_length_le mem_subLog subLog_of_mem
  current_last linked_congr_last evOk_congr key stateOf_congr handoffRead_eq_of_current_key
  HandoffIssChange handOffsOk_append_extend_own)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickReads

variable {Message : Type}

/-- The record's logs with the last one extended by the events `es`. -/
def csAppend (cs : Nat → List (Inc Message)) (nm : Nat) (pre : List (Inc Message)) (c : Inc Message)
    (es : List (Ev Message)) : Nat → List (Inc Message) :=
  fun n => if n = nm then pre ++ [extendMany c es] else cs n

section Step

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- **Several own events of a record.** Record `nm`'s connection logs are
`pre ++ [c]`. Appending the record's events `xs`, none of which makes an
OPEN call, all at a time `t` no earlier than any event of `L`, to the last
log `c` keeps the host reading, given that the final log meets the
connection's rules (`hok`, `hre`), that each event fits the log's pair and
meets the host's arrival rules (`hpair`, `hevok`), that after every nonempty
prefix of `xs` the record holds no TCB it did not hold before (`htcb`), and
that the final log, if it ends, starts the record afresh (`hnext`). -/
theorem hostReads_append_entries_checked {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} (xs : List (Tagged Message))
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : ∀ x ∈ xs, x.ev.time = some t)
    (hpair : ∀ x ∈ xs, TagOk c.pair x)
    (hcall : ∀ x ∈ xs, x.ev.openCall = none)
    (hevok : ∀ j x, xs[j]? = some x →
      EvOk (cfgOf secret).host.mmsSAtOpen (csAppend cs nm pre c (xs.map (·.ev))) (L ++ (xs.take j).map (HostEv.conn nm))
        (HostEv.conn nm x) (cfgOf secret).host.dropListenSynFin)
    (hnext : ended (extendMany c (xs.map (·.ev))).toConn.proto = true →
      nextStart (extendMany c (xs.map (·.ev))).toConn = .fresh)
    (htcb : ∀ ys, ys <+: xs → ys ≠ [] → ∀ p,
      p ∈ (stateOf (pre ++ [extendMany c (ys.map (·.ev))]) (total pre + c.own.length + ys.length)
        (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ x ∈ xs, ∀ u, x.ev ≠ .entry (.wire (.closed u .handOff)))
    (issChange : HandoffIssChange L cs nm c (extendMany c (xs.map (·.ev))))
    (hok : (extendMany c (xs.map (·.ev))).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer (L ++ xs.map (HostEv.conn nm)) (csAppend cs nm pre c (xs.map (·.ev))) nm
        (extendMany c (xs.map (·.ev))))
      (hostHandedOff (L ++ xs.map (HostEv.conn nm)) (csAppend cs nm pre c (xs.map (·.ev))) nm
        (extendMany c (xs.map (·.ev)))))
    (hre : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [extendMany c (xs.map (·.ev))]))
    (notRebuilt : ∀ x ∈ xs, ∀ en, x.ev ≠ .rebuilt en := by no_rebuilt_tags) :
    HostReads cfgOf secret tolPpm cfg (L ++ xs.map (HostEv.conn nm))
      (csAppend cs nm pre c (xs.map (·.ev))) cookies := by
  set cs' := csAppend cs nm pre c (xs.map (·.ev)) with hcs'
  have hnopen : ∀ x ∈ xs, x.ev.isOpen = false := fun x hx => isOpen_eq_false_of_openCall (hcall x hx)
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [extendMany c (xs.map (·.ev))] := by simp [cs', csAppend]
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csAppend, h]
  have hsub : ∀ n, subLog n (L ++ xs.map (HostEv.conn nm)) =
      subLog n L ++ (if nm = n then xs else []) := fun n => subLog_append_map_conn n nm L xs
  -- the record's events and its logs' own events
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]
    simp [total]
  have hold_nm : recordAt cs L nm = stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L) := by
    unfold recordAt; rw [hcs, hlen]
  -- records held at prefixes of `L` are the same under `cs'`
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply stateOf_congr
      apply current_key_extendMany
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply current_key_extendMany
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have ordinarySuffix : ∀ n y u, HostEv.conn n y ∈ xs.map (HostEv.conn nm) →
      y.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n y u member
    obtain ⟨x, inSuffix, same⟩ := List.mem_map.mp member
    obtain rfl := (HostEv.conn.inj same).2
    exact ordinary x inSuffix u
  have cookieOpens := hrules.cookieOpensOk
  have handoffs := handOffsOk_append_extend_own hrules.handOffsOk complete ordinarySuffix
    hcs hcs'nm hcs'ne hlen (by rw [extendMany_own_length]; omega) hcurr hrecAt issChange
  have donorFrame : ∀ i n y u, i + 1 < L.length → L[i]? = some (.conn n y) →
      y.ev = .entry (.wire (.closed u .handOff)) →
      (current (cs' n) (subLog n (L.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs n) (subLog n (L.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) :=
    fun i n _ _ _ _ _ => handoffRead_eq_of_current_key (hcurr i n)
  have prefixFrame : ∀ i < L.length, ∀ n ∈ names (L.take i),
      (recordAt cs' (L.take i) n).listening = (recordAt cs (L.take i) n).listening ∧
      tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n :=
    fun i _ n _ => ⟨congrArg (·.listening) (hrecAt i n), tsForNewAt_eq_of_current_key (hcurr i n)⟩
  have nextOk := recReads_extendLast_preserve_init (suf := xs.map (HostEv.conn nm)) hcs hcs'nm
    (by rwa [hcs]) (by rwa [hcs]) hok
    (fun i n y u _ old closed _ _ =>
      TcpLayerTopFrameToListen.handOffRecipient_in_prefix complete ordinarySuffix i n y u old closed)
    donorFrame prefixFrame
  rw [hcs'nm] at nextOk
  have htakeL : ∀ i, i ≤ L.length → (L ++ xs.map (HostEv.conn nm)).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ xs.map (HostEv.conn nm))[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ xs.map (HostEv.conn nm))[i]? = some e → ¬ i < L.length →
      ∃ x ∈ xs, e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega), List.getElem?_map] at he
    cases hxi : xs[i - L.length]? with
    | none => rw [hxi] at he; cases he
    | some x =>
      rw [hxi] at he
      simp only [Option.map_some, Option.some.injEq] at he
      exact ⟨x, List.mem_of_getElem? hxi, he.symm⟩
  have htakeNew : ∀ i, L.length ≤ i → (L ++ xs.map (HostEv.conn nm)).take i =
      L ++ (xs.take (i - L.length)).map (HostEv.conn nm) := by
    intro i hi
    rw [List.take_append, List.take_of_length_le hi]
    simp
  -- records held part way through the new events
  have hrecNew : ∀ ys, ys <+: xs → ∀ n, n ≠ nm →
      recordAt cs' (L ++ ys.map (HostEv.conn nm)) n = recordAt cs L n := by
    intro ys hys n hn
    unfold recordAt
    rw [hcs'ne n hn, subLog_append_map_conn,
      awaitsAt_append_noOpen n nm L ys (fun x hx => hnopen x (hys.subset hx))]
    have hne : ¬ nm = n := fun h => hn h.symm
    simp [hne]
  have hrecNewNm : ∀ ys, ys <+: xs →
      recordAt cs' (L ++ ys.map (HostEv.conn nm)) nm =
        stateOf (pre ++ [extendMany c (ys.map (·.ev))]) (total pre + c.own.length + ys.length)
          (awaitsAt nm L) := by
    intro ys hys
    obtain ⟨zs, hzs⟩ := hys
    unfold recordAt
    rw [hcs'nm, subLog_append_map_conn,
      awaitsAt_append_noOpen nm nm L ys (fun x hx => hnopen x (by rw [← hzs]; exact List.mem_append_left _ hx))]
    simp only [↓reduceIte, List.length_append, hlen]
    have hes : xs.map (·.ev) = ys.map (·.ev) ++ zs.map (·.ev) := by rw [← hzs, List.map_append]
    have hmid := stateOf_extendMany_mid pre c (ys.map (·.ev)) (zs.map (·.ev)) (awaitsAt nm L)
    rw [List.length_map] at hmid
    rw [hes, hmid]
  have holdT : ∀ ys, ys <+: xs → ∀ n q,
      q ∈ (recordAt cs' (L ++ ys.map (HostEv.conn nm)) n).tcbs → q ∈ (recordAt cs L n).tcbs := by
    intro ys hys n q hq
    by_cases hn : n = nm
    · subst hn
      by_cases hye : ys = []
      · subst hye
        have h0 := hrecAt L.length n
        rw [List.take_length] at h0
        simp only [List.map_nil, List.append_nil] at hq
        rw [h0] at hq
        exact hq
      · rw [hrecNewNm ys hys] at hq
        rw [hold_nm]
        exact htcb ys hys hye q hq
    · rw [hrecNew ys hys n hn] at hq; exact hq
  refine ⟨?_, ?_⟩
  · -- every record's events are read by its logs
    intro n hn
    by_cases hnn : n = nm
    · rw [hnn]
      rw [hsub, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨extendMany c (xs.map (·.ev)), [], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [extendMany c (xs.map (·.ev))], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        exact linked_congr_last c.toConn (extendMany c (xs.map (·.ev))).toConn rfl rfl none _ hR2
      · exact pairsLinked_congr_last_of_own c (extendMany c (xs.map (·.ev))) rfl rfl
          (fun h => by simp [extendMany, h]) pre hR3
      · intro d hd hdend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact Or.inl (hnext hdend)
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [extendMany]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, pairwise_times_const Ev.time (t := t) (fun a ha => ?_), ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
          exact hxt x hx
        · intro a ha b hb ta tb hta htb
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
          have hyL := mem_subLog hy
          rw [hxt x hx] at htb
          cases htb
          exact ht _ hyL ta hta
      · intro k y hk
        by_cases hkl : k < (subLog nm L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_extendMany pre c (xs.map (·.ev)) k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [extendMany c (xs.map (·.ev))]) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hj : k - (subLog nm L).length < xs.length := (List.getElem?_eq_some_iff.1 hk).1
          refine ⟨extendMany c (xs.map (·.ev)), ?_, hpair y (List.mem_of_getElem? hk)⟩
          have hk' : k = total pre + c.own.length + (k - (subLog nm L).length) := by omega
          rw [hk']
          exact incAt_extendMany_new pre c _ _ (by rw [List.length_map]; exact hj)
      · exact nextOk
    · have hnL : n ∈ names L := by
        rcases mem_names_append_map_conn hn with h | h
        · exact h
        · exact absurd h hnn
      have keepLog : subLog n (L ++ xs.map (HostEv.conn nm)) = subLog n L := by
        rw [hsub]
        simp [Ne.symm hnn]
      exact TcpLayerTopFrameToListen.recReads_append_same (hrec n hnL) keepLog
        (hcs'ne n hnn) donorFrame prefixFrame
  · obtain ⟨hev, hopen, huniq, hact, htoListen, htime, _⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, handoffs, TcpLayerCookie.cookieOpensOk_append cookieOpens (fun i _ n _ => hrecAt i n) (fun _ member _ y en same => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member; cases same; exact notRebuilt _ hx en)⟩
    · -- `EvOk` of every event after the events before it
      intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i)
          (fun n => tsForNewAt_eq_of_current_key (hcurr i n)) (hcurr i) e]
        exact hev i e he
      · rw [htakeNew i (by omega)]
        rw [List.getElem?_append_right (by omega), List.getElem?_map] at he
        cases atTag : xs[i - L.length]? with
        | none => rw [atTag] at he; cases he
        | some x =>
          rw [atTag, Option.map_some, Option.some.injEq] at he
          subst e
          exact hevok _ _ atTag
    · -- MUST-41
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [hgetL j (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · obtain ⟨x, hx, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        have hc := hcall y hx
        rw [hla] at hc
        simp [Ev.openCall] at hc
    · -- MUST-42
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n
        rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk
          subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩
          rw [ha, hp]
          exact hrest
      · obtain ⟨_, _, he'⟩ := hgetNew i _ he hi
        cases he'
    · -- distinct records hold distinct TCBs
      intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢
        rw [hrecAt] at hp₁ ⊢
        exact huniq i n₁ n₂ p hne hp₁
      · rw [htakeNew i (by omega)] at hp₁ ⊢
        have hys : xs.take (i - L.length) <+: xs := List.take_prefix _ _
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        intro hp₂
        exact hu (holdT _ hys n₁ p hp₁) (holdT _ hys n₂ p hp₂)
    · -- an active OPEN takes no other record's TCB
      intro i n y t0 l b r p he hcl hp n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)] at hp ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r p he hcl ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn
            rw [hcs'nm] at hd
            rw [hcs]
            have hk : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hle := subLog_take_length_le n L i
              have hlt : (subLog n (L.take i)).length < (subLog n L).length := by
                have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                  rw [← TcpLayerTopRecoverable.subLog_append, List.take_append_drop]
                have hdrop : (L.drop i)[0]? = L[i]? := by simp
                rw [he] at hdrop
                have hmem : HostEv.conn n y ∈ L.drop i := List.mem_of_getElem? hdrop
                have hne : subLog n (L.drop i) ≠ [] := by
                  intro h0
                  have := subLog_of_mem hmem
                  rw [h0] at this; cases this
                rw [hsplit, List.length_append]
                have : 0 < (subLog n (L.drop i)).length := List.length_pos_of_ne_nil hne
                omega
              omega
            have hmap := incAt_pair_extendMany pre c (xs.map (·.ev)) _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd
            exact ⟨d, hd, hdp⟩
      · obtain ⟨x, hx, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        have hc := hcall y hx
        rw [hcl] at hc
        simp [Ev.openCall] at hc
    · -- the extended log does not end toward LISTEN; every other record keeps its logs
      refine TcpLayerTopFrameToListen.toListenOk_append_conns htoListen xs hcs'ne ?_
      rw [hcs'nm]
      exact TcpLayerTopFrameToListen.listenNext_snoc
        (TcpLayerTopFrameToListen.listenNext_of_last htoListen hnm hcs) rfl
        (fun he hl => by rw [hnext he] at hl; cases hl)
    · -- host-wide times
      rw [List.pairwise_append]
      refine ⟨htime, pairwise_times_const HostEv.time (t := t) (fun a ha => ?_), ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact hxt x hx
      · intro a ha b hb ta tb hta htb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
        have htb' : tb = t := by
          simp only [HostEv.time] at htb
          rw [hxt x hx] at htb; exact (Option.some.inj htb).symm
        subst htb'
        exact ht a ha ta hta

theorem hostReads_append_entries {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} (xs : List (Tagged Message))
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : ∀ x ∈ xs, x.ev.time = some t)
    (hpair : ∀ x ∈ xs, TagOk c.pair x)
    (hcall : ∀ x ∈ xs, x.ev.openCall = none)
    (hevok : ∀ x ∈ xs, ∀ (cs₀ : Nat → List (Inc Message)) P, EvOk (cfgOf secret).host.mmsSAtOpen cs₀ P (HostEv.conn nm x) (cfgOf secret).host.dropListenSynFin)
    (hnext : ended (extendMany c (xs.map (·.ev))).toConn.proto = true →
      nextStart (extendMany c (xs.map (·.ev))).toConn = .fresh)
    (htcb : ∀ ys, ys <+: xs → ys ≠ [] → ∀ p,
      p ∈ (stateOf (pre ++ [extendMany c (ys.map (·.ev))]) (total pre + c.own.length + ys.length)
        (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ x ∈ xs, ∀ u, x.ev ≠ .entry (.wire (.closed u .handOff)))
    (issChange : HandoffIssChange L cs nm c (extendMany c (xs.map (·.ev))))
    (hok : (extendMany c (xs.map (·.ev))).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer (L ++ xs.map (HostEv.conn nm)) (csAppend cs nm pre c (xs.map (·.ev))) nm
        (extendMany c (xs.map (·.ev))))
      (hostHandedOff (L ++ xs.map (HostEv.conn nm)) (csAppend cs nm pre c (xs.map (·.ev))) nm
        (extendMany c (xs.map (·.ev)))))
    (hre : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [extendMany c (xs.map (·.ev))]))
    (notRebuilt : ∀ x ∈ xs, ∀ en, x.ev ≠ .rebuilt en := by no_rebuilt_tags) :
    HostReads cfgOf secret tolPpm cfg (L ++ xs.map (HostEv.conn nm))
      (csAppend cs nm pre c (xs.map (·.ev))) cookies :=
  hostReads_append_entries_checked hR hnm hcs xs ht hxt hpair hcall
    (fun _ x h => hevok x (List.mem_of_getElem? h) _ _) hnext htcb complete ordinary issChange hok hre
    notRebuilt

end Step

end TcpLayerTopTimersTickReads
