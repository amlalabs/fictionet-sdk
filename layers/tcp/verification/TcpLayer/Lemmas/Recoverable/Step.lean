import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Frame.ToListen

/-! # TcpLayerTopRecoverable: the delete step through HostReads -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

/-! ## The delete step -/

section Step

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- The record's logs with the last one extended. -/
def csSnoc (cs : Nat → List (Inc Message)) (nm : Nat) (pre : List (Inc Message)) (c : Inc Message)
    (e : Ev Message) : Nat → List (Inc Message) :=
  fun n => if n = nm then pre ++ [extendLast c e] else cs n

theorem current_key_csSnoc_prefix {L : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat} {pre : List (Inc Message)} {c : Inc Message}
    (records : cs nm = pre ++ [c])
    (length : (subLog nm L).length = total pre + c.own.length)
    (ev : Ev Message) (i n : Nat) :
    (current (csSnoc cs nm pre c ev n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
  by_cases named : n = nm
  · subst n
    rw [records]
    simp only [csSnoc, ↓reduceIte]
    apply current_key_extend
    rw [← length]
    exact subLog_take_length_le nm L i
  · simp only [csSnoc, ite_eq_right named]

/-- Attach a log extended without an arrival to the updated host readings. -/
theorem incOk_snoc_no_receive {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (named : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (records : cs nm = pre ++ [c])
    (x : Tagged Message) (noReceive : ∀ r m, Entry.received r m ∉ entries [x.ev])
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ t, x.ev ≠ .entry (.wire (.closed t .handOff)))
    (before : (extendLast c x.ev).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c)) :
    (extendLast c x.ev).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer (L ++ [.conn nm x]) (csSnoc cs nm pre c x.ev) nm (extendLast c x.ev))
      (hostHandedOff (L ++ [.conn nm x]) (csSnoc cs nm pre c x.ev) nm (extendLast c x.ev)) := by
  let cs' := csSnoc cs nm pre c x.ev
  have recordReads := reads.1 nm named
  have length : (subLog nm L).length = total pre + c.own.length := by
    have flattened := congrArg List.length recordReads.ownEvents
    rw [records] at flattened
    simpa [total] using flattened
  have currentFrame := current_key_csSnoc_prefix records length x.ev
  have recordFrame (i n : Nat) : recordAt cs' (L.take i) n = recordAt cs (L.take i) n :=
    stateOf_congr (awaitsAt n (L.take i)) (currentFrame i n)
  have records' : cs' nm = pre ++ [extendLast c x.ev] := by simp [cs', csSnoc]
  have ordinarySuffix : ∀ n y t, HostEv.conn n y ∈ [HostEv.conn nm x] →
      y.ev ≠ .entry (.wire (.closed t .handOff)) := by
    intro n y t member
    obtain rfl := (HostEv.conn.inj (List.mem_singleton.mp member)).2
    exact ordinary t
  have handed := incOk_replace_handedOff_extendLast (suf := [HostEv.conn nm x])
    (tail := [x.ev]) (tail' := []) records records' (by simp) recordReads.ownEvents
    rfl rfl rfl rfl recordReads.incOk before complete ordinarySuffix
    (fun i n _ _ _ _ _ => handoffRead_eq_of_current_key (currentFrame i n))
    (fun i _ n _ => congrArg (·.listening) (recordFrame i n))
  obtain ⟨net, networkRead, events, trace⟩ := handed
  have timestamp := timestampOfferOkWith_extendLast_no_recv (suf := [HostEv.conn nm x])
    records records' recordReads.ownEvents rfl rfl rfl rfl rfl noReceive
    (fun d member => by
      obtain ⟨_, _, _, oldTrace⟩ := recordReads.incOk d member
      exact oldTrace.timestampOfferOk)
    (fun i _ n _ => ⟨congrArg (·.listening) (recordFrame i n),
      tsForNewAt_eq_of_current_key (currentFrame i n)⟩)
    trace.timestampOfferOk
  exact ⟨net, networkRead, events, trace.replace_timestampOfferOk timestamp⟩

theorem tagOk_close (p : Pair Address) (t : Nat) (cause : CloseCause) :
    TagOk p (closeTag (Message := Message) t cause) := by
  unfold TagOk Fits
  refine ⟨fun q h => by simp [closeTag] at h, fun h => by simp [closeTag, closeEv, Ev.addressed] at h,
    ?_, ?_⟩
  · intro lp rp la h; simp [closeTag, closeEv, Ev.ends] at h
  · simp [closeTag, closeEv, Ev.openCall, OpensOk]

/-- **One own event of a record.** Record `nm`'s connection logs are
`pre ++ [c]`. Appending an event `x` of the record that is no OPEN, at a
time `t` no earlier than any event of `L`, to the last log `c` keeps the
host reading, given that the extended log meets the connection's rules
(`hok`, `hre`), that `x` fits the log's pair and meets the host's
arrival rules (`hpair`, `hevok`), and that the record holds no TCB after it
that it did not hold before (`htcb`). -/
theorem hostReads_snoc {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} (x : Tagged Message)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : x.ev.time = some t)
    (hpair : TagOk c.pair x) (hnopen : x.ev.isOpen = false) (hcall : x.ev.openCall = none)
    (hevok : ∀ (cs₀ : Nat → List (Inc Message)) P, EvOk cs₀ P (HostEv.conn nm x) (cfgOf secret).dropListenSynFin)
    (hnext : ended (extendLast c x.ev).toConn.proto = true →
      nextStart (extendLast c x.ev).toConn = .fresh)
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c x.ev]) (total pre + c.own.length + 1)
        (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, x.ev ≠ .entry (.wire (.closed u .handOff)))
    (issChange : HandoffIssChange L cs nm c (extendLast c x.ev))
    (hok : (extendLast c x.ev).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer (L ++ [.conn nm x]) (csSnoc cs nm pre c x.ev) nm (extendLast c x.ev))
      (hostHandedOff (L ++ [.conn nm x]) (csSnoc cs nm pre c x.ev) nm (extendLast c x.ev)))
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c x.ev])) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm x])
      (csSnoc cs nm pre c x.ev) := by
  set c' := extendLast c x.ev with hc'
  set cs' := csSnoc cs nm pre c x.ev with hcs'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c'] := by rw [hcs']; unfold csSnoc; simp only [↓reduceIte, hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csSnoc, h]
  have hnames : names (L ++ [HostEv.conn nm x]) = names L ++ [nm] := by
    rw [names_append]; rfl
  have hsub : ∀ n, subLog n (L ++ [HostEv.conn nm x]) =
      subLog n L ++ (if nm = n then [x] else []) := fun n => by
    rw [subLog_append, subLog_conn]
  -- the record's events and its logs' own events
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]
    simp [total]
  have hcurr := current_key_csSnoc_prefix hcs hlen x.ev
  have hrecAt (i n : Nat) : recordAt cs' (L.take i) n = recordAt cs (L.take i) n :=
    stateOf_congr (awaitsAt n (L.take i)) (hcurr i n)
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n :=
    fun i n => tsForNewAt_eq_of_current_key (hcurr i n)
  have ordinarySuffix : ∀ n y u, HostEv.conn n y ∈ [HostEv.conn nm x] →
      y.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n y u member
    obtain rfl := (HostEv.conn.inj (List.mem_singleton.mp member)).2
    exact ordinary u
  have handoffs := handOffsOk_append_extend_own hrules.handOffsOk complete ordinarySuffix
    hcs hcs'nm hcs'ne hlen (by simp [c', extendLast]) hcurr hrecAt issChange
  have donorFrame : ∀ i n y u, i + 1 < L.length → L[i]? = some (.conn n y) →
      y.ev = .entry (.wire (.closed u .handOff)) →
      (current (cs' n) (subLog n (L.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs n) (subLog n (L.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) := by
    intro i n _ _ _ _ _
    exact handoffRead_eq_of_current_key (hcurr i n)
  have prefixFrame : ∀ i < L.length, ∀ n ∈ names (L.take i),
      (recordAt cs' (L.take i) n).listening = (recordAt cs (L.take i) n).listening ∧
      tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n :=
    fun i _ n _ => ⟨congrArg (·.listening) (hrecAt i n), htsAt i n⟩
  have nextOk := recReads_extendLast_preserve_init (suf := [HostEv.conn nm x]) hcs hcs'nm
    (by rwa [hcs]) (by rwa [hcs]) hok complete
    (fun _ n y u _ after old closed _ => by
      rw [List.getElem?_append_right after] at old
      exact (ordinarySuffix n y u (List.mem_of_getElem? old) closed).elim)
    donorFrame prefixFrame
  rw [hcs'nm] at nextOk
  have htakeL : ∀ i, i ≤ L.length → (L ++ [HostEv.conn nm x]).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ [HostEv.conn nm x])[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ [HostEv.conn nm x])[i]? = some e → ¬ i < L.length →
      i = L.length ∧ e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega)] at he
    have : i - L.length < 1 := by
      have := (List.getElem?_eq_some_iff.1 he).1
      simpa using this
    have hi' : i = L.length := by omega
    subst hi'
    simp at he
    exact ⟨rfl, he.symm⟩
  refine ⟨?_, ?_⟩
  · -- every record's events are read by its logs
    intro n hn
    rw [hnames, List.mem_append] at hn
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
          exact ⟨c', [], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [c'], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        exact linked_congr_last c.toConn c'.toConn rfl rfl none _ hR2
      · exact pairsLinked_congr_last c c' rfl rfl (by simp [c', extendLast]) pre hR3
      · intro d hd hdend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact Or.inl (hnext hdend)
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [c', extendLast]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, by simp, ?_⟩
        intro a ha b hb ta tb hta htb
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        have hyL := mem_subLog hy
        have htb' : tb = t := by
          rw [hxt] at htb; exact (Option.some.inj htb).symm
        subst htb'
        exact ht _ hyL ta hta
      · intro k y hk
        by_cases hkl : k < (subLog nm L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_extend pre c x.ev k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c']) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog nm L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1
            simpa using this
          have hkk : k = (subLog nm L).length := by omega
          subst hkk
          simp at hk
          subst hk
          refine ⟨c', ?_, hpair⟩
          rw [hlen]
          exact incAt_new pre c x.ev
      · exact nextOk
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · simp at hn; exact absurd hn hnn
      have keepLog : subLog n (L ++ [HostEv.conn nm x]) = subLog n L := by
        rw [hsub]
        simp [Ne.symm hnn]
      exact TcpLayerTopFrameToListen.recReads_append_same (hrec n hnL) keepLog
        (hcs'ne n hnn) complete ordinarySuffix donorFrame prefixFrame
  · obtain ⟨hev, hopen, huniq, hact, htoListen, htime, _⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, handoffs⟩
    · -- `EvOk` of every event after the events before it
      intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi
        exact hevok cs' _
    · -- MUST-41
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [hgetL j (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        rw [hla] at hcall
        simp [Ev.openCall] at hcall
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
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        cases he'
    · -- distinct records hold distinct TCBs
      intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢
        rw [hrecAt] at hp₁ ⊢
        exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        have hsub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).tcbs ⊆ (recordAt cs L nm).tcbs := by
          intro p hp
          unfold recordAt at hp ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L hnopen] at hp
          rw [hcs]
          simp only [↓reduceIte, List.length_append, List.length_singleton] at hp
          rw [hlen] at hp ⊢
          exact htcb p hp
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L hnopen]
          have hne : ¬ nm = n := fun h => hn h.symm
          simp [hne]
        have hold : ∀ n, ∀ q, q ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).tcbs →
            q ∈ (recordAt cs L n).tcbs := by
          intro n q hq
          by_cases hn : n = nm
          · rw [hn] at hq ⊢; exact hsub_nm hq
          · rw [hsame n hn] at hq; exact hq
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        intro hp₂
        by_cases h₂ : n₂ = nm
        · -- the record whose log grew holds no TCB it did not hold before
          exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
        · exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
    · -- an active OPEN takes no other record's TCB
      intro i n y t0 l b r p he hcall hp n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)] at hp ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r p he hcall ?_ n' hn'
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
                  rw [← subLog_append, List.take_append_drop]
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
            have hmap := incAt_pair_extend pre c x.ev _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd
            exact ⟨d, hd, hdp⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        rename_i hcall'
        rw [hcall'] at hcall
        simp [Ev.openCall] at hcall
    · -- the extended log does not end toward LISTEN; every other record keeps its logs
      refine TcpLayerTopFrameToListen.toListenOk_snoc_conn htoListen x hcs'ne ?_
      rw [hcs'nm]
      exact TcpLayerTopFrameToListen.listenNext_snoc
        (TcpLayerTopFrameToListen.listenNext_of_last htoListen hnm hcs) rfl
        (fun he hl => by rw [hnext he] at hl; cases hl)
    · -- host-wide times
      rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb
      subst hb
      have htb' : tb = t := by
        simp only [HostEv.time] at htb
        rw [hxt] at htb; exact (Option.some.inj htb).symm
      subst htb'
      exact ht a ha ta hta

/-- **The delete step.** Extending record `nm`'s last connection log `c` by
its deletion at `t` keeps the host reading, given that the extended log
meets the connection's rules. -/
theorem hostReads_close {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} {cause : CloseCause} (hnt : cause ≠ .toListenTimeout)
    (hni : ∀ passive, cause ≠ .hardIcmp passive)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : cause ≠ .handOff)
    (hok : (extendLast c (closeEv t cause)).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer (L ++ [HostEv.conn nm (closeTag t cause)])
        (csSnoc cs nm pre c (closeEv t cause)) nm (extendLast c (closeEv t cause)))
      (hostHandedOff (L ++ [HostEv.conn nm (closeTag t cause)])
        (csSnoc cs nm pre c (closeEv t cause)) nm (extendLast c (closeEv t cause))))
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (closeEv t cause)])) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (closeTag t cause)])
      (csSnoc cs nm pre c (closeEv t cause)) := by
  refine hostReads_snoc hR hnm hcs (closeTag t cause) ht rfl (tagOk_close _ t cause) rfl rfl
    (fun _ _ => by
      cases cause with
      | hardIcmp passive => exact False.elim (hni passive rfl)
      | _ => trivial) ?_ ?_ complete (fun _ same => by cases same; exact ordinary rfl)
    (HandoffIssChange.of_eq (by
      change (sndState (extendLast c (closeEv t cause)).agreed
        (extendLast c (closeEv t cause)).proto).iss = (sndState c.agreed c.proto).iss
      rw [show (extendLast c (closeEv t cause)).agreed = c.agreed from rfl, proto_extend,
        TcpLayerTopHandshakeReclaim.sndState_snoc_closed])) hok hre
  · intro _
    show nextStart (extendLast c (closeEv t cause)).toConn = .fresh
    unfold nextStart
    rw [proto_extend]
    cases cause with
    | hardIcmp passive => exact False.elim (hni passive rfl)
    | _ => simp_all
  · intro p hp
    have hk : total pre + c.own.length + 1 =
        total pre + (extendLast c (closeEv (Message := Message) t cause)).own.length := by
      simp [extendLast]; omega
    have hlast := current_last (extendLast c (closeEv (Message := Message) t cause)) pre
    rw [← hk] at hlast
    have hend := ended_extend (Message := Message) c t cause
    unfold stateOf at hp
    simp only [closeTag] at hp
    rw [hlast] at hp
    simp only [Conn.proto, Conn.log] at hend
    simp [hend] at hp

end Step

end TcpLayerTopRecoverable
