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
import TcpLayer.Lemmas.Data.OnTime.ExtendOwn
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists

/-! # A live record's last log, extended by several events (`TcpLayerTopDataGeneralGoReadsAppend`)

A `.process` arrival logs several events of one record at once: the
`.received` entry, then the reactions it causes (RTT sample, urgent report,
congestion step, `cwndReduced`, loss detection). Each is an event of the
record's last connection log `c`, and the log stays live (not ended, past
`Phase.start`) after each of them, so the record holds the TCB of `c.pair`
before, between and after them.

`hostReads_append_live`: appending such events `xs` to `c` keeps the host
reading (`HostReads`), given what the connection's own rules say of the
whole extended log (`Inc.Ok`, `IncReopens`), that each event fits `c.pair`
(`TagOk`), opens nothing, is at a time `t` no earlier than the log, that the
first meets the host's arrival rules at the log before it (`EvOk`) and the
others meet them anywhere. Only the extended log as a whole has to meet the
endpoint rules: the logs in between are never read as records' logs.

The helpers about `extendOwn` are the ones `TcpLayerTopDataOnTime` keeps
private for `hostReads_append_finish`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopRecoverable
open TcpLayerTopDataOnTime (extendOwn)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReadsAppend

variable {Message : Type}

/-! ## `extendOwn` and the record's logs -/

theorem incAt_pair_extendOwn (pre : List (Inc Message)) (c : Inc Message)
    (evs : List (Ev Message)) (k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [extendOwn c evs]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair := by
  rw [incAt_append, incAt_append]
  by_cases hlt : k < total pre
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have h1 : k - total pre < c.own.length := by omega
    have h2 : k - total pre < (extendOwn c evs).own.length := by simp [extendOwn]; omega
    simp only [incAt, h1, h2, ↓reduceIte, Option.map_some]
    rfl

theorem incAt_new_extendOwn (pre : List (Inc Message)) (c : Inc Message)
    (evs : List (Ev Message)) (k : Nat)
    (hge : total pre + c.own.length ≤ k) (hlt : k < total pre + c.own.length + evs.length) :
    incAt (pre ++ [extendOwn c evs]) k = some (extendOwn c evs) := by
  rw [incAt_append]
  have h1 : ¬ k < total pre := by omega
  have h2 : k - total pre < (extendOwn c evs).own.length := by simp [extendOwn]; omega
  simp [h1, h2, incAt]

theorem current_key_extendOwn (c : Inc Message) (evs : List (Ev Message)) :
    ∀ (pre : List (Inc Message)) (k : Nat), k ≤ total pre + c.own.length →
      (current (pre ++ [extendOwn c evs]) k).map TcpLayerTopRecoverable.key =
        (current (pre ++ [c]) k).map TcpLayerTopRecoverable.key
  | [], k, hk => by
    have hk' : k ≤ c.own.length := by simpa [total] using hk
    simp [current, TcpLayerTopRecoverable.key, extendOwn, List.take_append_of_le_length hk']
  | a :: pre, k, hk => by
    rw [List.cons_append, List.cons_append, current_cons_ne (by simp), current_cons_ne (by simp)]
    split
    · rfl
    · rw [total_cons] at hk
      exact current_key_extendOwn c evs pre (k - a.own.length) (by omega)

theorem current_tail_extendOwn (c : Inc Message) (evs : List (Ev Message)) :
    ∀ (pre : List (Inc Message)) (k : Nat), total pre + c.own.length ≤ k →
      current (pre ++ [extendOwn c evs]) k =
        some (extendOwn c evs, c.carried ++ (c.own ++ evs).take (k - total pre))
  | [], k, _ => by simp [current, extendOwn, total]
  | a :: pre, k, hk => by
    rw [total_cons] at hk
    rw [List.cons_append, current_cons_ne (by simp), total_cons]
    have hnot : ¬ k < a.own.length := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : k - a.own.length - total pre = k - (a.own.length + total pre) := by omega
    rw [current_tail_extendOwn c evs pre (k - a.own.length) (by omega), hsub]

theorem names_map_conn (nm : Nat) (xs : List (Tagged Message)) :
    names (xs.map (HostEv.conn nm)) = xs.map (fun _ => nm) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [names, ih]

theorem subLog_map_conn (n nm : Nat) (xs : List (Tagged Message)) :
    subLog n (xs.map (HostEv.conn nm)) = if nm = n then xs else [] := by
  induction xs with
  | nil => simp [subLog]
  | cons x rest ih =>
    by_cases h : nm = n
    · subst h; simp [subLog, ih]
    · have hne : n ≠ nm := Ne.symm h
      simp [subLog, h, hne, ih]

theorem awaitsAt_append_nonOpen (n nm : Nat) (xs : List (Tagged Message))
    (L : List (HostEv Message)) (hno : ∀ x ∈ xs, x.ev.isOpen = false) :
    awaitsAt n (L ++ xs.map (HostEv.conn nm)) = awaitsAt n L := by
  unfold awaitsAt
  rw [subLog_append, subLog_map_conn]
  by_cases h : nm = n
  · simp only [h, ↓reduceIte]
    congr 1
    rw [List.filterMap_append]
    suffices h2 : List.filterMap _ xs = [] by rw [h2, List.append_nil]
    exact List.filterMap_eq_nil_iff.mpr (fun x hx => by simp [hno x hx])
  · simp [h]

/-- A record whose current log `l` (of `c`) has not ended and is past
`Phase.start` holds the TCB of `c.pair` and listens on nothing. -/
theorem stateOf_live {cs : List (Inc Message)} {k : Nat} (aw : Option (Awaits Address))
    {c : Inc Message} {l : List (Ev Message)} (hcur : current cs k = some (c, l))
    (hend : ended (proj (entries l)) = false) (hph : phase c.agreed (proj (entries l)) ≠ .start) :
    stateOf cs k aw = ⟨[c.pair], []⟩ := by
  unfold stateOf
  rw [hcur]
  have hph' : (phase c.agreed (proj (entries l)) == .start) = false := by
    cases h : (phase c.agreed (proj (entries l)) == .start) with
    | false => rfl
    | true => exact absurd (by simpa using h) hph
  simp only [hend, Bool.false_eq_true, ↓reduceIte, hph']

/-! ## Appending live events to the last log -/

/-- Record `nm`'s connection logs are `pre ++ [c]`. Appending the events
`xs` of the record, none an OPEN, each at time `t` no earlier than any event
of `L` and fitting `c.pair`, to `c`, keeps the host reading when the log is
live after each of them (`hlive`), the first meets the host's arrival rules
after `L` (`hev0`) and the others meet them after anything (`hevs`), and the
extended log meets the connection's rules (`hok`, `hre`). -/
theorem hostReads_append_live {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} {xs : List (Tagged Message)} (hxs : xs ≠ [])
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : ∀ x ∈ xs, x.ev.time = some t)
    (htag : ∀ x ∈ xs, TagOk c.pair x)
    (hnopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hcall : ∀ x ∈ xs, x.ev.openCall = none)
    (hev0 : ∀ y, xs.head? = some y → EvOk cs L (.conn nm y))
    (hevs : ∀ x ∈ xs.tail, ∀ (cs₀ : Nat → List (Inc Message)) P, EvOk cs₀ P (.conn nm x))
    (hlive : ∀ j ≤ xs.length,
      ended (proj (entries (c.log ++ (xs.map Tagged.ev).take j))) = false ∧
      phase c.agreed (proj (entries (c.log ++ (xs.map Tagged.ev).take j))) ≠ .start)
    (hok : (extendOwn c (xs.map Tagged.ev)).Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendOwn c (xs.map Tagged.ev)])) :
    HostReads cfgOf secret tolPpm cfg (L ++ xs.map (HostEv.conn nm))
      (Function.update cs nm (pre ++ [extendOwn c (xs.map Tagged.ev)])) := by
  have hupd : Function.update cs nm (pre ++ [extendOwn c (xs.map Tagged.ev)]) =
      fun n => if n = nm then pre ++ [extendOwn c (xs.map Tagged.ev)] else cs n := by
    funext n; simp [Function.update_apply]
  rw [hupd]
  generalize hcs'_def : (fun n => if n = nm then pre ++ [extendOwn c (xs.map Tagged.ev)] else cs n) = cs'
  set c' := extendOwn c (xs.map Tagged.ev) with hc'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c'] := by rw [← hcs'_def]; simp
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by rw [← hcs'_def]; simp [h]
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]; simp [total]
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n; unfold recordAt
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      apply stateOf_congr
      exact current_key_extendOwn c (xs.map Tagged.ev) pre _
        (by have := subLog_take_length_le n L i; omega)
    · rw [hcs'ne n hn]
  have hrecL : ∀ n, recordAt cs' L n = recordAt cs L n := fun n => by
    have h := hrecAt L.length n
    rwa [List.take_length] at h
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key := by
    intro i n
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      exact current_key_extendOwn c (xs.map Tagged.ev) pre _
        (by have := subLog_take_length_le n L i; omega)
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (cs₀ : Nat → List (Inc Message)) :
        tsForNewAt cs₀ (L.take i) n =
          (((current (cs₀ n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      generalize current (cs₀ n) (subLog n (L.take i)).length = cur
      cases cur <;> rfl
    rw [read cs', read cs, hcurr i n]
  -- the record holds `c.pair` before the events, and after each of them
  have hold_nm : ∀ aw, stateOf (pre ++ [c]) (total pre + c.own.length) aw = ⟨[c.pair], []⟩ := by
    intro aw
    obtain ⟨h1, h2⟩ := hlive 0 (Nat.zero_le _)
    simp only [List.take_zero, List.append_nil] at h1 h2
    exact stateOf_live aw (current_last c pre) h1 h2
  have hnew_nm : ∀ j, j ≤ xs.length → ∀ aw,
      stateOf (pre ++ [c']) (total pre + c.own.length + j) aw = ⟨[c.pair], []⟩ := by
    intro j hj aw
    have hcur := current_tail_extendOwn c (xs.map Tagged.ev) pre (total pre + c.own.length + j)
      (by omega)
    have hk : total pre + c.own.length + j - total pre = c.own.length + j := by omega
    rw [hk, List.take_append, List.take_of_length_le (by omega : c.own.length ≤ c.own.length + j)]
      at hcur
    have hk2 : c.own.length + j - c.own.length = j := by omega
    rw [hk2] at hcur
    obtain ⟨h1, h2⟩ := hlive j hj
    have hl : c.carried ++ (c.own ++ (xs.map Tagged.ev).take j) =
        c.log ++ (xs.map Tagged.ev).take j := by
      show c.carried ++ (c.own ++ (xs.map Tagged.ev).take j) =
        (c.carried ++ c.own) ++ (xs.map Tagged.ev).take j
      rw [List.append_assoc]
    rw [hl] at hcur
    exact stateOf_live (c := c') aw hcur h1 h2
  have hrecAt_new : ∀ j n,
      recordAt cs' (L ++ (xs.take j).map (HostEv.conn nm)) n = recordAt cs L n := by
    intro j n
    have hno_tk : ∀ x ∈ xs.take j, x.ev.isOpen = false :=
      fun x hx => hnopen x (List.mem_of_mem_take hx)
    unfold recordAt
    rw [awaitsAt_append_nonOpen n nm (xs.take j) L hno_tk, subLog_append, subLog_map_conn]
    by_cases hn : n = nm
    · subst hn
      simp only [↓reduceIte, List.length_append, List.length_take]
      rw [hcs'nm, hcs, hlen, hold_nm]
      exact hnew_nm (min j xs.length) (Nat.min_le_right _ _) _
    · have hne' : nm ≠ n := Ne.symm hn
      simp only [hne', ↓reduceIte, List.append_nil]
      rw [hcs'ne n hn]
  have htk_new : ∀ i, L.length ≤ i →
      (L ++ xs.map (HostEv.conn nm)).take i = L ++ (xs.take (i - L.length)).map (HostEv.conn nm) := by
    intro i hi
    rw [List.take_append, List.take_of_length_le hi, List.map_take]
  have hc'_live : ended c'.proto = false := by
    have h := (hlive xs.length (le_refl _)).1
    rw [List.take_of_length_le (by simp)] at h
    have hp : c'.proto = proj (entries (c.log ++ xs.map Tagged.ev)) := by
      show proj (entries (c.carried ++ (c.own ++ xs.map Tagged.ev))) =
        proj (entries ((c.carried ++ c.own) ++ xs.map Tagged.ev))
      rw [List.append_assoc]
    rw [hp]; exact h
  refine ⟨?_, ?_⟩
  · -- 1. RecReads for every record
    intro n hn
    rw [names_append, names_map_conn, List.mem_append] at hn
    by_cases hnn : n = nm
    · subst hnn
      rw [subLog_append, subLog_map_conn, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq; exact ⟨c', [], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq; exact ⟨a, pre' ++ [c'], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        exact linked_congr_last c.toConn c'.toConn rfl rfl rfl none _ hR2
      · exact pairsLinked_congr_last c c' rfl rfl (by simp [c', extendOwn, hxs]) pre hR3
      · intro d hd hend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd
        rw [hc'_live] at hend; cases hend
      · rw [List.map_append, hR6]
        simp [c', extendOwn]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, ?_, ?_⟩
        · have hall_t : ∀ a ∈ xs.map Tagged.ev, a.time = some t := by
            intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hxt x hx
          clear hR7
          generalize xs.map Tagged.ev = ys at hall_t ⊢
          induction ys with
          | nil => exact List.Pairwise.nil
          | cons a tl ih =>
            refine List.Pairwise.cons ?_ (ih (fun y hy => hall_t y (List.mem_cons_of_mem _ hy)))
            intro b hb ta tb hta htb
            rw [hall_t a List.mem_cons_self] at hta; rw [hall_t b (List.mem_cons_of_mem _ hb)] at htb
            cases hta; cases htb; exact Nat.le_refl _
        · intro a ha b hb ta tb hta htb
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
          rw [hxt y hy] at htb; cases htb
          exact ht (.conn n x) (mem_subLog hx) ta hta
      · intro k y hk
        by_cases hkl : k < (subLog n L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htg⟩ := hR8 k y hk
          have hmap := incAt_pair_extendOwn pre c (xs.map Tagged.ev) k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c']) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htg⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk_lt : k - (subLog n L).length < xs.length := (List.getElem?_eq_some_iff.mp hk).1
          have hy_mem : y ∈ xs := List.mem_of_getElem? hk
          refine ⟨c', ?_, htag y hy_mem⟩
          exact incAt_new_extendOwn pre c (xs.map Tagged.ev) k (by omega)
            (by simp only [List.length_map]; omega)
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_singleton] at hd; subst hd; exact hok
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hn; exact absurd hEq.symm hnn
      rw [subLog_append, subLog_map_conn, hcs'ne n hnn]
      have hne' : nm ≠ n := Ne.symm hnn
      simp only [hne', ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · -- 2. HostRules
    obtain ⟨hev, hopen, huniq, hact, hlistUniq, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- EvOk
      intro i e he
      by_cases hi : i < L.length
      · rw [List.getElem?_append_left hi] at he
        rw [List.take_append_of_le_length (Nat.le_of_lt hi), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · rw [List.getElem?_append_right (by omega), List.getElem?_map] at he
        cases hj : xs[i - L.length]? with
        | none => rw [hj] at he; cases he
        | some x =>
          rw [hj] at he
          simp only [Option.map_some, Option.some.injEq] at he
          subst he
          by_cases hj0 : i - L.length = 0
          · have hil : i = L.length := by omega
            have htk : (L ++ xs.map (HostEv.conn nm)).take i = L := by
              rw [hil, List.take_append_of_le_length (le_refl _), List.take_length]
            have htsL (n : Nat) := htsAt L.length n
            have hcurrL (n : Nat) := hcurr L.length n
            simp only [List.take_length] at htsL hcurrL
            rw [htk, evOk_congr hrecL htsL hcurrL]
            refine hev0 x ?_
            rw [hj0] at hj
            rw [List.head?_eq_getElem?]; exact hj
          · obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hxs
            obtain ⟨k, hk⟩ : ∃ k, i - L.length = k + 1 := ⟨i - L.length - 1, by omega⟩
            rw [hk, List.getElem?_cons_succ] at hj
            exact hevs x (List.mem_of_getElem? hj) cs' _
    · -- IncHostOpenOk (1): passive OPEN
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [List.getElem?_append_left hi] at he
        rw [List.getElem?_append_left (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · rw [List.getElem?_append_right (by omega)] at he
        have he_mem : HostEv.conn n y ∈ xs.map (HostEv.conn nm) := List.mem_of_getElem? he
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp he_mem
        cases heq
        obtain ⟨t0, la, hla⟩ := hop
        have hnc := hcall y hx
        rw [hla] at hnc; simp [Ev.openCall] at hnc
    · -- IncHostOpenOk (2): portInUse refusal
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [List.getElem?_append_left hi] at he
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n; rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, TcpLayerTopRecoverable.key, Option.some.injEq,
            Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk; subst hl
          exact ⟨n, hn, d', evs', hd', by rw [ha, hp]; exact hrest⟩
      · rw [List.getElem?_append_right (by omega)] at he
        have he_mem := List.mem_of_getElem? he
        obtain ⟨_, _, heq⟩ := List.mem_map.mp he_mem
        cases heq
    · -- 4-tuple uniqueness
      intro i n₁ n₂ p hne hp₁ hp₂
      by_cases hi : i ≤ L.length
      · rw [List.take_append_of_le_length hi, hrecAt] at hp₁ hp₂
        exact huniq i n₁ n₂ p hne hp₁ hp₂
      · rw [htk_new i (by omega), hrecAt_new] at hp₁ hp₂
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        exact hu hp₁ hp₂
    · -- Active OPEN collision check
      intro i n y t0 l b r p he hcall' hp n' hn'
      by_cases hi : i < L.length
      · rw [List.getElem?_append_left hi] at he
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hp ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r p he hcall' ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn
            rw [hcs'nm] at hd; rw [hcs]
            have hlt_sub : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                rw [← subLog_append, List.take_append_drop]
              have hdrop : (L.drop i)[0]? = L[i]? := by simp
              rw [he] at hdrop
              have hmem : HostEv.conn n y ∈ L.drop i := List.mem_of_getElem? hdrop
              have hne_d : subLog n (L.drop i) ≠ [] := fun h0 => by
                have := subLog_of_mem hmem; rw [h0] at this; cases this
              have hpos : 0 < (subLog n (L.drop i)).length := List.length_pos_of_ne_nil hne_d
              rw [hsplit, List.length_append] at hlen; omega
            have hmap := incAt_pair_extendOwn pre c (xs.map Tagged.ev) _ hlt_sub
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd; exact ⟨d, hd, hdp⟩
      · rw [List.getElem?_append_right (by omega)] at he
        have he_mem := List.mem_of_getElem? he
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp he_mem
        cases heq
        have hnc := hcall y hx
        rw [hcall'] at hnc; simp [Ev.openCall] at hnc
    · -- Listener uniqueness
      intro i n₁ n₂ aw₁ aw₂ hne hp₁ hp₂
      by_cases hi : i ≤ L.length
      · rw [List.take_append_of_le_length hi, hrecAt] at hp₁ hp₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne hp₁ hp₂
      · rw [htk_new i (by omega), hrecAt_new] at hp₁ hp₂
        have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
        rw [List.take_length] at hu
        exact hu hp₁ hp₂
    · -- `toListen` return or close
      intro n hn idx d hget hend hns
      have hn_log : n ∈ names L := by
        rw [names_append, names_map_conn, List.mem_append] at hn
        rcases hn with h | h
        · exact h
        · obtain ⟨_, _, hnm_eq⟩ := List.mem_map.mp h
          exact hnm_eq ▸ hnm
      have hrec_n := hrec n hn_log
      have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n L).length →
          ((∃ aw, awaitsAt n (hostPrefixAt n (L ++ (xs.map (HostEv.conn nm))) k) = some aw ∧
            otherListenerAt cs' (hostPrefixAt n (L ++ (xs.map (HostEv.conn nm))) k) n aw) ↔
          (∃ aw, awaitsAt n (hostPrefixAt n L k) = some aw ∧
            otherListenerAt cs (hostPrefixAt n L k) n aw)) := by
        intro k hk1 hkle
        rw [hostPrefixAt_append_left n L (xs.map (HostEv.conn nm)) k hk1 hkle]
        obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n L k
        have hrec_m : ∀ n', recordAt cs' (L.take m) n' = recordAt cs (L.take m) n' := fun n' =>
          hrecAt m n'
        rw [htk]
        constructor
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_m nm'], hov⟩
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_m nm'], hov⟩
      by_cases heqn : n = nm
      · subst heqn
        rw [hcs'nm] at hget ⊢
        by_cases hidx : idx < pre.length
        · have hget_old : (cs n)[idx]? = some d := by
            rw [hcs, List.getElem?_append_left hidx]
            rwa [List.getElem?_append_left hidx] at hget
          have htake_eq : (pre ++ [c']).take (idx + 1) = (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega),
              List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤
              (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs,
              List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun x => x.own).flatten.length ≤
                (pre.map fun x => x.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            simp only [total]
            omega
          have h0 := htoListen n hn_log idx d hget_old hend hns
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [c'])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some d =>
              rw [h2] at h0
              exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c'])[idx + 1]? = some c' := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx = pre.length := by
            have hlt := (List.getElem?_eq_some_iff.mp hget).1
            simp only [List.length_append, List.length_singleton] at hlt
            omega
          subst hidx_eq
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rw [hc'_live] at hend; cases hend
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤
            (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hn_log idx d hget hend hns
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some d =>
          rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · -- Host-wide timestamp monotonicity
      rw [List.pairwise_append]
      refine ⟨htime, ?_, ?_⟩
      · have hall_t : ∀ e ∈ xs.map (HostEv.conn nm), e.time = some t := by
          intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hxt x hx
        generalize xs.map (HostEv.conn nm) = ys at hall_t ⊢
        induction ys with
        | nil => exact List.Pairwise.nil
        | cons a tl ih =>
          refine List.Pairwise.cons ?_ (ih (fun y hy => hall_t y (List.mem_cons_of_mem _ hy)))
          intro b hb ta tb hta htb
          rw [hall_t a List.mem_cons_self] at hta; rw [hall_t b (List.mem_cons_of_mem _ hb)] at htb
          cases hta; cases htb; exact Nat.le_refl _
      · intro a ha b hb ta tb hta htb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        change x.ev.time = some tb at htb
        rw [hxt x hx] at htb; cases htb
        exact ht a ha ta hta

end TcpLayerTopDataGeneralGoReadsAppend
