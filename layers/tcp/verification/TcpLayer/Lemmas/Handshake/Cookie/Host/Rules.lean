import TcpLayer.Lemmas.Handshake.Cookie.Host.Frame
import TcpLayer.Lemmas.Data.General.Go.Reads.Append

/-!
# The host rules that read the records, after a record in LISTEN opens

A record `nm` in LISTEN takes the events `xs` at once and its last log
becomes `opened inc p a (xs.map Tagged.ev)` (RFC 4987 §3.6, a cookie open).
The host rules that read what the records hold keep holding:

* `incHostOpenOk_opened`: the OPEN rules (MUST-41, MUST-42): the events open
  nothing, and a refusal earlier in the log reads the record in LISTEN as
  before.
* `unique_opened`: no two records hold a TCB of one pair (RFC 9293 §3.3.1),
  after every prefix: after the events the record holds at most the TCB of
  `p`, which no other record holds.
* `active_opened`: an active OPEN earlier in the log collides with no TCB.
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeHostLog (totalOwn totalOwn_append totalOwn_cons totalOwn_nil
  current_append_right incAt_append_left)
open TcpLayerTopHandshakeListenSynTrace (ListenEntryOk listen_proto_take_nil entry_before_last_listen)
open TcpLayerTopDataGeneralGoReadsAppend (subLog_map_conn awaitsAt_append_nonOpen)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieHost

variable {M : Type}

/-- A record whose current log is `c` holds at most the TCB of `c.pair`. -/
theorem stateOf_tcbs_sub {cs : List (Inc M)} {k : Nat} {aw : Option (Lookup.Awaits AddressesRoutes.Address)}
    {c : Inc M} {l : List (Ev M)} (h : current cs k = some (c, l)) :
    (stateOf cs k aw).tcbs ⊆ [c.pair] := by
  intro q hq
  unfold stateOf at hq
  rw [h] at hq
  dsimp only at hq
  split at hq
  · cases hq
  · split at hq
    · split at hq
      · cases aw <;> simp at hq
      · split at hq
        · simpa using hq
        · cases hq
    · simpa using hq

theorem current_opened_after (init : List (Inc M)) (inc : Inc M)
    (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed) (evs : List (Ev M)) {k : Nat}
    (hge : totalOwn init ≤ k) :
    ∃ l, current (init ++ [opened inc p a evs]) k = some (opened inc p a evs, l) := by
  rw [current_append_right _ _ (by simp) hge]
  exact ⟨_, rfl⟩

/-- The records after the log and some of the record's events: the record
`nm` holds at most the TCB of `p`, every other record what it held. -/
theorem recordAt_opened_mid {log : List (HostEv M)} {cs cs' : Nat → List (Inc M)} {nm : Nat}
    {init : List (Inc M)} {inc : Inc M} {p : Lookup.Pair AddressesRoutes.Address} {a : Agreed}
    {xs ys : List (Tagged M)}
    (hcs' : cs' nm = init ++ [opened inc p a (xs.map Tagged.ev)])
    (hother : ∀ n, n ≠ nm → cs' n = cs n)
    (htot : (subLog nm log).length = totalOwn (init ++ [inc]))
    (hno : ∀ y ∈ ys, y.ev.isOpen = false) :
    (recordAt cs' (log ++ ys.map (HostEv.conn nm)) nm).tcbs ⊆ [p] ∧
      ∀ n, n ≠ nm → recordAt cs' (log ++ ys.map (HostEv.conn nm)) n = recordAt cs log n := by
  refine ⟨?_, fun n hn => ?_⟩
  · unfold recordAt
    rw [hcs', TcpLayerTopHandshakeHostLog.subLog_append, subLog_map_conn]
    simp only [↓reduceIte, List.length_append]
    have hge : totalOwn init ≤ (subLog nm log).length + ys.length := by
      rw [htot, totalOwn_append]; omega
    obtain ⟨l, hl⟩ := current_opened_after init inc p a (xs.map Tagged.ev) hge
    exact stateOf_tcbs_sub hl
  · unfold recordAt
    rw [awaitsAt_append_nonOpen n nm ys log hno, TcpLayerTopHandshakeHostLog.subLog_append,
      subLog_map_conn, hother n hn]
    simp [Ne.symm hn]

section Rules

variable {log : List (HostEv M)} {cs cs' : Nat → List (Inc M)} {nm : Nat}
  {init : List (Inc M)} {inc : Inc M} {p : Lookup.Pair AddressesRoutes.Address} {a : Agreed}
  {xs : List (Tagged M)}

theorem isOpen_false_of_openCall {x : Tagged M} (h : x.ev.openCall = none) : x.ev.isOpen = false := by
  rcases x with ⟨_, _, ev⟩
  cases ev with
  | entry e =>
    cases e with
    | user t c => cases c <;> simp_all [Ev.openCall, Ev.isOpen]
    | _ => rfl
  | _ => rfl

theorem incHostOpenOk_opened (old : IncHostOpenOk log cs)
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [opened inc p a (xs.map Tagged.ev)])
    (hother : ∀ n, n ≠ nm → cs' n = cs n) (hproto : inc.proto = [])
    (htot : (subLog nm log).length = totalOwn (init ++ [inc]))
    (hcall : ∀ x ∈ xs, x.ev.openCall = none) :
    IncHostOpenOk (log ++ xs.map (HostEv.conn nm)) cs' := by
  refine ⟨?_, ?_⟩
  · intro i n y hi hpass j hji y' hj
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.getElem?_append_left (by omega)] at hj
      exact old.1 i n y hi hpass j hji y' hj
    · rw [List.getElem?_append_right (by omega)] at hi
      obtain ⟨x, hx, heq⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
      obtain ⟨rfl, rfl⟩ := HostEv.conn.inj heq
      obtain ⟨t0, la, hla⟩ := hpass
      have hnc := hcall x hx
      rw [hla] at hnc; simp [Ev.openCall] at hnc
  · intro i t0 l la hi
    have hilt : i < log.length := by
      by_contra hge
      rw [List.getElem?_append_right (by omega)] at hi
      obtain ⟨_, _, heq⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
      cases heq
    rw [List.getElem?_append_left hilt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
    obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := old.2 i t0 l la hi
    by_cases hne : n = nm
    · subst n
      rw [hcs] at hcur
      by_cases early : (subLog nm (log.take i)).length < totalOwn init
      · rw [← current_opened_left init inc p a (xs.map Tagged.ev) early, ← hcs'] at hcur
        exact ⟨nm, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩
      · obtain ⟨h1, h2⟩ := current_opened_right init inc p a (xs.map Tagged.ev) (by omega)
          (le_total_pre htot i)
        rw [h2] at hcur
        simp only [Option.some.injEq, Prod.mk.injEq] at hcur
        obtain ⟨-, hl⟩ := hcur
        subst hl
        have hp0 := listen_proto_take_nil inc hproto ((subLog nm (log.take i)).length - totalOwn init)
        have hph : ∀ b : Agreed, phase b (proj (entries (inc.carried ++
            inc.own.take ((subLog nm (log.take i)).length - totalOwn init)))) = .start := by
          intro b; rw [hp0]; rfl
        refine ⟨nm, hn, _, _, by rw [hcs']; exact h1, hend, by rw [hph]; decide,
          by rw [hph]; decide, ?_⟩
        rcases hdisj with ⟨_, hlis, haw⟩ | ⟨hph', _⟩
        · exact Or.inl ⟨hph _, hlis, haw⟩
        · exact absurd (hph _) hph'
    · exact ⟨n, hn, c, evs, by rw [hother n hne]; exact hcur, hend, hns, hnr, hdisj⟩

theorem unique_opened
    (old : ∀ i nm₁ nm₂ q, nm₁ ≠ nm₂ → q ∈ (recordAt cs (log.take i) nm₁).tcbs →
      q ∉ (recordAt cs (log.take i) nm₂).tcbs)
    (hrec_pre : ∀ k n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n)
    (hcs' : cs' nm = init ++ [opened inc p a (xs.map Tagged.ev)])
    (hother : ∀ n, n ≠ nm → cs' n = cs n)
    (htot : (subLog nm log).length = totalOwn (init ++ [inc]))
    (hno : ∀ x ∈ xs, x.ev.isOpen = false)
    (huniq : ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs) :
    ∀ i nm₁ nm₂ q, nm₁ ≠ nm₂ →
      q ∈ (recordAt cs' ((log ++ xs.map (HostEv.conn nm)).take i) nm₁).tcbs →
      q ∉ (recordAt cs' ((log ++ xs.map (HostEv.conn nm)).take i) nm₂).tcbs := by
  intro i nm₁ nm₂ q hne hq1
  by_cases hle : i ≤ log.length
  · rw [List.take_append_of_le_length hle] at hq1 ⊢
    rw [hrec_pre] at hq1 ⊢
    exact old i nm₁ nm₂ q hne hq1
  · have htk : (log ++ xs.map (HostEv.conn nm)).take i =
        log ++ (xs.take (i - log.length)).map (HostEv.conn nm) := by
      rw [List.take_append, List.take_of_length_le (by omega), List.map_take]
    rw [htk] at hq1 ⊢
    have hno' : ∀ y ∈ xs.take (i - log.length), y.ev.isOpen = false :=
      fun y hy => hno y (List.mem_of_mem_take hy)
    obtain ⟨hnm, hrest⟩ := recordAt_opened_mid (cs := cs) (xs := xs) hcs' hother htot hno'
    have hold := old log.length nm₁ nm₂ q hne
    rw [List.take_length] at hold
    by_cases h1 : nm₁ = nm
    · subst nm₁
      have hq : q = p := List.mem_singleton.mp (hnm hq1)
      subst hq
      rw [hrest nm₂ (Ne.symm hne)]
      exact huniq nm₂ (Ne.symm hne)
    · rw [hrest nm₁ h1] at hq1
      by_cases h2 : nm₂ = nm
      · subst nm₂
        intro hq2
        have hq : q = p := List.mem_singleton.mp (hnm hq2)
        subst hq
        exact huniq nm₁ h1 hq1
      · rw [hrest nm₂ h2]
        exact hold hq1

theorem active_opened {bound : conn.Bound}
    (old : ∀ i n y t l b r q, log[i]? = some (.conn n y) →
      y.ev = .entry (.user t (.openActive l b r)) →
      (y.pair = some q ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = q) →
      ∀ nm', nm' ≠ n → q ∉ (recordAt cs (log.take i) nm').tcbs)
    (hrec_pre : ∀ k n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n)
    (hcs : cs nm = init ++ [inc]) (hcs' : cs' nm = init ++ [opened inc p a (xs.map Tagged.ev)])
    (hother : ∀ n, n ≠ nm → cs' n = cs n)
    (hflat : (subLog nm log).map Tagged.ev = ((init ++ [inc]).map fun c => c.own).flatten)
    (hent : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (hcall : ∀ x ∈ xs, x.ev.openCall = none) :
    ∀ i n y t l b r q, (log ++ xs.map (HostEv.conn nm))[i]? = some (.conn n y) →
      y.ev = .entry (.user t (.openActive l b r)) →
      (y.pair = some q ∨ ∃ c, incAt (cs' n)
        (subLog n ((log ++ xs.map (HostEv.conn nm)).take i)).length = some c ∧ c.pair = q) →
      ∀ nm', nm' ≠ n → q ∉ (recordAt cs' ((log ++ xs.map (HostEv.conn nm)).take i) nm').tcbs := by
  intro i n y t0 l b r q hi hy hp nm' hne
  by_cases hlt : i < log.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
    rw [hrec_pre i nm']
    have hp' : y.pair = some q ∨
        ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = q := by
      rcases hp with hx | ⟨c, hc, hcp⟩
      · exact Or.inl hx
      · right
        by_cases hn : n = nm
        · subst n
          rw [hcs'] at hc
          rw [hcs]
          have before := entry_before_last_listen hflat hent hi hy
            (by simp [ListenEntryOk, UserCall.isSetting])
          rw [incAt_append_left init _ before] at hc
          rw [incAt_append_left init [inc] before]
          exact ⟨c, hc, hcp⟩
        · rw [hother n hn] at hc
          exact ⟨c, hc, hcp⟩
    exact old i n y t0 l b r q hi hy hp' nm' hne
  · rw [List.getElem?_append_right (by omega)] at hi
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
    obtain ⟨rfl, rfl⟩ := HostEv.conn.inj heq
    have hnc := hcall x hx
    rw [hy] at hnc; simp [Ev.openCall] at hnc

end Rules

end TcpLayerCookieHost
