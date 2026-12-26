import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.Apply6
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersNoop
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue.Congr
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Constants

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `clear_due_failed_slot_stateInv`, `timers_loop1_quiet_stateInv`, `TimersQuiescentFullPost`, `timers_quiescent_full`. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

attribute [local instance] LinkLayerNdBridge.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqReach_linkLayer

/-- Clearing a single due failed row (`n.failed = true ∧ n.deadline ≤ s.now`) to `NO_NEIGHBOUR6`
with `ns_unheld := noted s.nd.ns_unheld n` preserves `StateInv c s' q` with
zero RFC steps (same `q`). -/
private theorem clear_due_failed_slot_stateInv {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (place : Nat) (hpl8 : place < 8) (n : nd.Neighbour6)
    (hn_get : s.nd.cache.val[place]? = some n) (hnz : n.address ≠ 0#u128)
    (hfl : n.failed = true) (hdue : n.deadline.val ≤ s.now.val)
    (hs'_eq : s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := noted s.nd.ns_unheld n } })
    (hc_val : s'.nd.cache.val = s.nd.cache.val.set place nd.NO_NEIGHBOUR6) :
    StateInv c s' q := by
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn_get
  have hcf := inv.cache_fields n hn_mem hnz
  have hfailed := inv.cache_failed n hn_mem hnz hfl
  have hwn0 : n.want_ns = .Nothing := hfailed.2.1
  have hs'_nd : s'.nd = { s.nd with cache := s'.nd.cache, ns_unheld := noted s.nd.ns_unheld n } := by rw [hs'_eq]
  have hs'_now : s'.now = s.now := by rw [hs'_eq]
  have huniq : ∀ j < 8, j ≠ place → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 → nb.address ≠ n.address :=
    fun j hj hne nb hnb hnbz => inv.cache_nodup j place hj hpl8 hne nb n hnb hn_get hnbz hnz
  refine
    (LinkStateFrame.inv_frame inv [.ndCache, .ndNsUnheld] [.ndCache]
      (by frame_same [hs'_eq, hs'_nd, hfl, hfind_eq, hs'_now])
      (by frame_same)
      (by
        state_frame_rest
        case owedNdRel =>
          rw [hs'_eq]; exact inv.owed_nd_rel
        case cacheTokens =>
          rw [hc_val]
          exact cacheTokens_set _ _ _ inv.cache_tokens (fun nonzero => (nonzero (by simp [LinkEffect.no_neighbour6_eq])).elim)
        case cacheNodup =>
          intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
          rw [hc_val] at hn1 hn2
          by_cases hip : i = place
          · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1; simp [LinkEffect.no_neighbour6_eq] at h1nz
          · by_cases hjp : j = place
            · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2; simp [LinkEffect.no_neighbour6_eq] at h2nz
            · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
              exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        case cacheNonmcast =>
          intro nb hnb hnbz; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place
          · subst hjp; rw [List.getElem_set_self] at hnbz; simp [LinkEffect.no_neighbour6_eq] at hnbz
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
            exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
        case cacheEq =>
          intro a; rw [inv.cache_eq a, hc_val]
          let p : nd.Neighbour6 → Bool := fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = a)
          by_cases ha : a = ip6Of n.address
          · subst ha
            have hl : (s.nd.cache.val.find? p).bind (fun nb => if nb.failed then none else some (readEntry nb.entry)) = none := by
              cases hf : s.nd.cache.val.find? p with
              | none => rfl
              | some nb =>
                have hpm := List.find?_some hf
                have hmem := List.mem_of_find?_eq_some hf
                simp only [p, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                have hjp : j = place := by
                  by_contra hne
                  exact huniq j hj8 hne _ (List.getElem?_eq_getElem hj) hpm.1 (ip6Of_inj hpm.2)
                subst hjp
                have hge := List.getElem?_eq_getElem hj; rw [hn_get, Option.some.injEq] at hge
                simp only [Option.bind_some, ← hge, hfl, ↓reduceIte]
            have hr : (s.nd.cache.val.set place nd.NO_NEIGHBOUR6).find? p = none := by
              rw [List.find?_eq_none]
              intro nb hnb hpt
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
              by_cases hjp : j = place
              · subst hjp; rw [List.getElem_set_self] at hpt; simp [p, LinkEffect.no_neighbour6_eq] at hpt
              · rw [List.getElem_set_ne (Ne.symm hjp)] at hpt
                simp only [p, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpt
                exact huniq j hj8 hjp _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hpt.1 (ip6Of_inj hpt.2)
            rw [hl, hr]; rfl
          · have hfind_eq : (s.nd.cache.val.set place nd.NO_NEIGHBOUR6).find? p = s.nd.cache.val.find? p := by
              have hgen : ∀ (l : List nd.Neighbour6) (k : Nat) (x : nd.Neighbour6),
                  l[k]? = some x → p x = false → p nd.NO_NEIGHBOUR6 = false →
                  (l.set k nd.NO_NEIGHBOUR6).find? p = l.find? p := by
                intro l; induction l with
                | nil => intro k x hk; simp at hk
                | cons b t ih =>
                  intro k x hk hpx hp0
                  cases k with
                  | zero => simp at hk; subst hk; simp [hpx, hp0]
                  | succ k =>
                    simp only [List.set_cons_succ, List.find?_cons]
                    cases p b <;> simp [ih k x (by simpa using hk) hpx hp0]
              exact hgen s.nd.cache.val place n hn_get
                (by simp [p, show ip6Of n.address ≠ a from Ne.symm ha]) (by simp [p, LinkEffect.no_neighbour6_eq])
            rw [hfind_eq]
        case cacheFields =>
          intro nb hnb hnbz; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place
          · subst hjp; rw [List.getElem_set_self] at hnbz; simp [LinkEffect.no_neighbour6_eq] at hnbz
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
            have h := inv.cache_fields _ (List.getElem_mem (by simpa using hj)) hnbz
            have hcd : cacheDeadline s'.nd (s.nd.cache.val[j]'(by simpa using hj)) =
                cacheDeadline s.nd (s.nd.cache.val[j]'(by simpa using hj)) := by unfold cacheDeadline; rw [hs'_nd]
            rw [hs'_now, hcd]; exact h
        case cacheFailed =>
          intro nb hnb hnbz hbf; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place
          · subst hjp; rw [List.getElem_set_self] at hnbz; simp [LinkEffect.no_neighbour6_eq] at hnbz
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hbf ⊢
            exact inv.cache_failed _ (List.getElem_mem (by simpa using hj)) hnbz hbf
        case ndCooldown =>
          rw [hs'_now, hc_val]
          exact inv.nd_cooldown.writeWithoutFailure hn_get (fun _ _ => hdue)
            (fun h => by simp [LinkEffect.no_neighbour6_eq] at h) rfl
        case owedNsPerm =>
          have hfm_eq : ∀ (l : List nd.Neighbour6) (k : Nat) (x : nd.Neighbour6),
              l[k]? = some x → x.want_ns = .Nothing →
              (l.set k nd.NO_NEIGHBOUR6).filterMap (fun nb => if nb.address == 0#u128 then none else (readSolicit nb.want_ns).map (ip6Of nb.address, ·)) =
              l.filterMap (fun nb => if nb.address == 0#u128 then none else (readSolicit nb.want_ns).map (ip6Of nb.address, ·)) := by
            intro l; induction l with
            | nil => intro k x hk; simp at hk
            | cons b t ih =>
              intro k x hk hxw
              cases k with
              | zero => simp at hk; subst hk; simp [hxw, readSolicit, LinkEffect.no_neighbour6_eq]
              | succ k => simp only [List.set_cons_succ, List.filterMap_cons, ih k x (by simpa using hk) hxw]
          rw [hc_val, hfm_eq s.nd.cache.val place n hn_get hwn0]
          exact inv.owedNs_perm
        case nsTimesBound =>
          intro a t ht
          rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, ha, l, hl, htl⟩ | ⟨habs, u, hu, htu⟩
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            by_cases hjp : j = place
            · subst hjp
              have hge := List.getElem?_eq_getElem hj; rw [hn_get, Option.some.injEq] at hge
              rw [← hge] at ha hl
              right
              refine ⟨?_, ?_⟩
              · intro nb' hnb' hnb'z heq; rw [hc_val] at hnb'
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb'
                have hk8 : k < 8 := by rw [List.length_set, cache_len_8] at hk; exact hk
                by_cases hkp : k = j
                · subst hkp; rw [List.getElem_set_self] at hnb'z; simp [LinkEffect.no_neighbour6_eq] at hnb'z
                · rw [List.getElem_set_ne (Ne.symm hkp)] at hnb'z heq
                  exact huniq k hk8 hkp _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hk8)) hnb'z
                    (ip6Of_inj (heq.trans ha.symm))
              · rw [hs'_nd]; dsimp only
                obtain ⟨u', hu', hle'⟩ := lastAsked_noted_own s.nd.ns_unheld hl
                exact ⟨u', ha ▸ hu', Nat.le_trans htl hle'⟩
            · left
              have hmem' : s.nd.cache.val[j]'hj ∈ s'.nd.cache.val := by
                rw [hc_val]
                have hk : j < (s.nd.cache.val.set place nd.NO_NEIGHBOUR6).length := by simpa using hj
                have h := List.getElem_mem hk
                rwa [List.getElem_set_ne (Ne.symm hjp)] at h
              exact ⟨_, hmem', hnbz, ha, l, hl, htl⟩
          · right
            refine ⟨?_, ?_⟩
            · intro nb' hnb' hnb'z heq; rw [hc_val] at hnb'
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb'
              by_cases hkp : k = place
              · subst hkp; rw [List.getElem_set_self] at hnb'z; simp [LinkEffect.no_neighbour6_eq] at hnb'z
              · rw [List.getElem_set_ne (Ne.symm hkp)] at hnb'z heq
                exact habs _ (List.getElem_mem (by simpa using hk)) hnb'z heq
            · rw [hs'_nd]; dsimp only
              obtain ⟨u', hu', hle'⟩ := lastAsked_noted_other (habs n hn_mem hnz).symm hu
              exact ⟨u', hu', Nat.le_trans htu hle'⟩
        case nsSourced =>
          rw [hc_val, hs'_nd]
          exact inv.ns_sourced.lose place hn_mem hnz
        case nsUnheldLe =>
          rw [hs'_nd, hs'_now]
          exact inv.ns_unheld_le.noted hcf.spaced_le
        case cacheSpacedLeSince =>
          intro nb hnb hnbz l hl; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place
          · subst hjp; rw [List.getElem_set_self] at hnbz; simp [LinkEffect.no_neighbour6_eq] at hnbz
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl ⊢
            exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnbz l hl
        case dueBoundFld =>
          obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
          refine ⟨by rw [hs'_eq]; exact d1, by rw [hs'_eq]; exact d2, ?_, by rw [hs'_eq]; exact d4⟩
          intro nb hnb hnbz; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place
          · subst hjp; rw [List.getElem_set_self] at hnbz; simp [LinkEffect.no_neighbour6_eq] at hnbz
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
            have h := d3 _ (List.getElem_mem (by simpa using hj)) hnbz
            have hdue_eq : s'.due = s.due := by rw [hs'_eq]
            have hret_eq : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
            rw [hdue_eq, hret_eq]; exact h))

/-- When every row is quiet but for failures whose time is over, `timers_loop1` only empties those, and the record
takes no step. -/
private theorem timers_loop1_quiet_stateInv {c : _root_.Link.Calls.Config} (m : Nat) {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize) (left : 8 - place.val = m)
    (quiet : ∀ j row, place.val ≤ j → j < 8 → s.nd.cache.val[j]? = some row → row.address ≠ 0#u128 →
      (row.failed = false → row.want_ns = .Nothing → LiveRowQuiet s row) ∧ ¬ Ends s row) :
    ∃ s', discovery.Link.timers_loop1 Mem s s.now place = ok (LinkMarkFree.rowOf s') ∧
      LinkRecord.Keeps [.ndCache, .ndNsUnheld] s s' ∧ StateInv c s' q ∧
      (∀ j, j < place.val → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      ∀ j, place.val ≤ j → j < 8 → QuietRow s s' j := by
  induction m generalizing s place with
  | zero => exact ⟨s, LinkEffect.timers_loop1_end (by omega), .refl _, inv, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ m ih =>
    have inside : place.val < 8 := by omega
    obtain ⟨row, read⟩ : ∃ row, s.nd.cache.val[place.val]? = some row :=
      ⟨_, List.getElem?_eq_getElem (by simpa using inside)⟩
    have pure := cachePure_of_stateInv inv
    obtain ⟨s₁, run, kept, inv₁, others, here⟩ : ∃ s₁, LinkEffect.rowTimers s s.now place row = ok s₁ ∧
        LinkRecord.Keeps [.ndCache, .ndNsUnheld] s s₁ ∧ StateInv c s₁ q ∧
        (∀ j, j ≠ place.val → s₁.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧ QuietRow s s₁ place.val := by
      by_cases over : row.address ≠ 0#u128 ∧ row.failed = true ∧ row.deadline.val ≤ s.now.val
      · obtain ⟨held, failed, due⟩ := over
        have waits := (inv.cache_failed row (List.mem_of_getElem? read) held failed).2.1
        obtain ⟨cache, emptied, forgets⟩ := forget6_spec s place read
        have empty : cache.val[place.val]? = some nd.NO_NEIGHBOUR6 := by
          rw [emptied, List.getElem?_set_self (by simpa using inside)]
        have inv₁ := clear_due_failed_slot_stateInv inv place.val inside row read held failed due rfl emptied
        refine ⟨_, ?_, by frame_same, inv₁, fun j other => by rw [emptied, List.getElem?_set_ne (Ne.symm other)],
          .inr ⟨row, read, failed, due, empty⟩⟩
        obtain ⟨_, last, steps⟩ := unsendable6_pure (cachePure_of_stateInv inv₁) empty
        cases steps with
        | ends ends => exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ends.1.wants
        | stays =>
          rw [LinkEffect.rowTimers, ite_eq_right held, ite_eq_left ⟨waits, due⟩, discovery.Link.neighbour_timer,
            ite_eq_left failed, apply6_forgets s s.now (place_of_row s.nd inv.cache_nodup inside read held) inside
              (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq]), forgets, Std.bind_ok]
          exact last
      · obtain ⟨s₁, run, pass⟩ := row_timers_pass inside pure read
        have later (held : row.address ≠ 0#u128) (failed : row.failed = true) : s.now.val < row.deadline.val :=
          Nat.not_le.mp fun due => over ⟨held, failed, due⟩
        obtain rfl := pass.noop fun j other from_ below there held => by
          obtain rfl : j = place.val := by omega
          obtain rfl := Option.some.inj (read.symm.trans there)
          obtain ⟨still, goes_on⟩ := quiet _ row le_rfl inside read held
          exact ⟨still, later held, goes_on⟩
        refine ⟨_, run, .refl _, inv, fun _ _ => rfl, .inl ⟨rfl, fun other there held failed => ?_⟩⟩
        obtain rfl := Option.some.inj (read.symm.trans there)
        exact later held failed
    obtain ⟨next, -, after⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have after : next.val = place.val + 1 := by simpa using after
    obtain ⟨s', rest, kept', inv', before, rows⟩ := ih inv₁ next (by omega) fun j row from_ below there held => by
      rw [others j (by omega)] at there
      obtain ⟨still, goes_on⟩ := quiet j row (by omega) below there held
      exact ⟨fun live waits => liveRowQuiet_mono (still live waits) kept.now kept.nd_retrans_ms kept.nd_reachable_ms
          (by rw [kept.owed_up_len]),
        fun ends => goes_on (ends.of_later kept.now kept.nd_own kept.nd_own_len kept.nd_retrans_ms
          (by rw [kept.owed_up_len]))⟩
    refine ⟨s', (LinkEffect.timers_loop1_next inside read run after).trans (kept.now ▸ rest), (kept.trans kept').mono,
      inv', fun j below => (before j (by omega)).trans (others j (by omega)), fun j from_ below => ?_⟩
    by_cases here_ : j = place.val
    · subst here_
      simpa only [QuietRow, before place.val (by omega)] using here
    · simpa only [QuietRow, others j here_, kept.now] using rows j (by omega) below

/-- What `timers_quiescent_full` gives about `s'`, `es`, `q'`. -/
structure TimersQuiescentFullPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, LinkLayerNdRecv.SilentAt c s.now.val e)
  serial_eq : s'.resolution_serial = s.resolution_serial
  now_eq : s'.now = s.now
  addresses_len_eq : s'.addresses_len = s.addresses_len
  neighbours_eq : s'.neighbours = s.neighbours
  keep_ms_eq : s'.keep_ms = s.keep_ms
  arp_due_eq : s'.arp_due = s.arp_due
  own_len_eq : s'.nd.own_len = s.nd.own_len
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'
  quiescent : TimersQuiescentFull s'
  failed_live : (s.now.val + 1 < U64.max →
      (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true → s'.now.val < nb.deadline.val) ∧
      discovery.Link.timers Mem s' s'.now = ok s')
  failed_end : (U64.max ≤ s.now.val + 1 →
      ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true → U64.max - 1 ≤ nb.deadline.val)
  goes_on : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → ¬ Ends s' nb
  due_set : discovery.Link.next_due Mem s' = ok s'.due
  quiet : (TimersQuiescentFull s →
      (∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → ¬ Ends s nb) →
      s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } ∧
      StateInv c s' q ∧
      ∀ j < 8, QuietRow s s' j)

/-- Helper: `timers` unconditionally establishes `TimersQuiescentFull s'`, leaves no lookup that
ends for want of an address, leaves all surviving failed rows non-due when `s.now + 1 < U64.max`
(hence is idempotent when `s.now + 1 < U64.max`), and when `TimersQuiescentFull s` already holds
and no lookup ends, only clears due failed rows (updating `cache`, `ns_unheld`, `due`) while preserving `StateInv c s' q` with zero RFC steps (`q' = q`). -/
theorem timers_quiescent_full {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ s' es q', TimersQuiescentFullPost c s q s' es q' := by
  obtain ⟨s', es, q', timers_post⟩ := LinkLayerNdCore.timers_spec inv
  have htim := timers_post.run
  have hruns := timers_post.runs
  have hsil := timers_post.silent
  have hnow' := timers_post.now_eq
  have hlive_r := timers_post.routers_live
  obtain ⟨halen, hnb, hkm, had, hownl, hup_mono, hrs⟩ := timers_post.fields_kept
  have inv' := timers_post.inv
  -- Also run the pure 3-phase decomposition to extract quiescence and idempotence!
  obtain ⟨s1, _, q1, timers_loop0_quiescent_post⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_quiescent_post.run
  have hs1_eq := timers_loop0_quiescent_post.frame
  have hup0 := timers_loop0_quiescent_post.owed_up_len_le
  have hq0 := timers_loop0_quiescent_post.quiescent
  have hnoop0 := timers_loop0_quiescent_post.noop
  have inv1 := timers_loop0_quiescent_post.inv
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
  have hs1_own_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
  obtain ⟨s2, hl1, pass⟩ := timers_loop1_pass 8 (cachePure_of_stateInv inv1) 0#usize rfl
  have hs2_now := pass.now_eq
  have hs2_own := pass.own_eq
  have hs2_ownl := pass.own_len_eq
  have hs2_ret := pass.retrans_ms_eq
  have hs2_reach := pass.reachable_ms_eq
  obtain ⟨s2_spec, _, q2, loop1⟩ := timers_loop1_spec 8 inv1 0#usize rfl
  have hs2_same : s2_spec = s2 := by
    have equal := loop1.run.symm.trans hl1
    rw [ok.injEq] at equal
    exact congrArg linkOfFields equal
  subst s2_spec
  obtain ⟨n3, es3, q3, loop2⟩ := timers_loop2_spec 2 loop1.inv 0#usize (by decide) rfl
  have hl2 := loop2.run
  have notice_mono := owed_up_len_le_of_silent_runs loop1.inv loop2.inv loop2.runs loop2.silent
  have hn3_fields : n3.nd.own = s2.nd.own ∧ n3.nd.own_len = s2.nd.own_len ∧
      n3.nd.cache = s2.nd.cache ∧ n3.nd.retrans_ms = s2.nd.retrans_ms ∧
      n3.nd.reachable_ms = s2.nd.reachable_ms := by
    rw [loop2.frame]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hn3_own, hn3_ownl, hn3_cache, hn3_ret, hn3_reach⟩ := hn3_fields
  rw [hs2_now, hs1_now] at hl2
  obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec n3 loop2.inv.own_len_le
  have htim_u := htim
  rw [LinkEffect.timers_of_steps Mem hl0 (hs1_now ▸ hl1) hl2 hd', ok.injEq] at htim_u
  have hs'_eq_s2 : s' = { n3 with due := s'.due } := by rw [← htim_u]
  have hnd_eq : discovery.Link.next_due Mem s' = ok s'.due := by
    rw [← htim_u]; exact LinkLayerNdCore.next_due_congr rfl loop2.inv.own_len_le hd'
  have hs'_own : s'.nd.own = s1.nd.own := by rw [hs'_eq_s2]; exact hn3_own.trans hs2_own
  have hs'_ownl : s'.nd.own_len = s1.nd.own_len := by rw [hs'_eq_s2]; exact hn3_ownl.trans hs2_ownl
  have hs'_cache : s'.nd.cache = s2.nd.cache := by rw [hs'_eq_s2]; exact hn3_cache
  have hs'_ret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_eq_s2]; exact hn3_ret.trans (hs2_ret.trans hs1_ret)
  have hs'_reach : s'.nd.reachable_ms = s.nd.reachable_ms := by rw [hs'_eq_s2]; exact hn3_reach.trans (hs2_reach.trans (by rw [hs1_eq]))
  have passed : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → Passed s' nb := by
    intro nb hnb hnbz
    rw [hs'_cache] at hnb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    exact (pass.passed j _ (Nat.zero_le _) (by simpa using hj) (List.getElem?_eq_getElem hj) hnbz).of_same
      (hnow'.trans (hs2_now.trans hs1_now).symm) (hs'_own.trans hs2_own.symm) (hs'_ownl.trans hs2_ownl.symm)
      (hs'_ret.trans (hs2_ret.trans hs1_ret).symm) (hs'_reach.trans (hs2_reach.trans (by rw [hs1_eq])).symm)
      (by rw [hs'_eq_s2]; exact notice_mono)
  have hquiesc' : TimersQuiescentFull s' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi o ho ht hs
      rw [hnow', hs'_ret]
      rw [hs'_ownl] at hi; rw [hs'_own] at ho
      have := hq0 i (Nat.zero_le _) hi o ho ht hs
      rwa [hs1_ret] at this
    · exact fun nb hnb hnbz => (passed nb hnb hnbz).quiet
    · intro r hr hnz; rw [hnow']; exact hlive_r r hr hnz
  refine ⟨s', es, q', { run := htim,
                        runs := hruns,
                        silent := hsil,
                        serial_eq := timers_post.serial_eq,
                        now_eq := hnow',
                        addresses_len_eq := halen,
                        neighbours_eq := hnb,
                        keep_ms_eq := hkm,
                        arp_due_eq := had,
                        own_len_eq := hownl,
                        owed_up_len_le := hup_mono,
                        preserved := ⟨hrs.solicitations, hrs.enabled_at, hrs.rs_delay, hrs.last_rs, hrs.solicit_at⟩,
                        inv := inv',
                        quiescent := hquiesc',
                        failed_live := ?_,
                        failed_end := ?_,
                        goes_on := fun nb hnb hnbz => (passed nb hnb hnbz).goes_on,
                        due_set := hnd_eq,
                        quiet := ?_ }⟩
  · -- When `s.now + 1 < U64.max`: all surviving failed rows are non-due, and `timers` is idempotent!
    intro hnsat
    have hfl_live : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true → s'.now.val < nb.deadline.val :=
      fun nb hnb hnbz hbf => (passed nb hnb hnbz).failed hbf (hnow'.symm ▸ hnsat)
    exact ⟨hfl_live, timers_noop inv' ⟨hquiesc', hfl_live, fun nb hnb hnbz => (passed nb hnb hnbz).goes_on, hnd_eq⟩⟩
  · exact fun hend nb hnb hnbz hbf => (passed nb hnb hnbz).failed_end hbf (hnow'.symm ▸ hend)
  · -- Quiet case: when `TimersQuiescentFull s` and no lookup ends, only `cache`, `ns_unheld`, `due` change, and `StateInv c s' q` holds!
    intro hq_s hnw0
    have hs1_id : s1 = s := hnoop0 (fun j _ hj o ho ht hs => hq_s.1 j hj o ho ht hs)
    subst s1
    obtain ⟨s2_q, hl1_q, hs2_q_kept, inv2_q, -, hrows_q⟩ :=
      timers_loop1_quiet_stateInv 8 inv 0#usize rfl fun j nb _ _ hnb hnbz =>
        have member := List.mem_of_getElem? hnb
        ⟨hq_s.2.1 nb member hnbz, hnw0 nb member hnbz⟩
    rw [hl1, ok.injEq] at hl1_q
    have hs2_same : s2_q = s2 := congrArg linkOfFields hl1_q.symm
    subst hs2_same
    have hl2_id := timers_loop2_noop 2 s2_q s.now 0#usize (by decide) rfl
      (fun j _ hj rt hrt hnz => by
        have hr_eq : s2_q.nd.routers = s.nd.routers := by rw [hs2_q_eq]
        rw [hr_eq] at hrt
        exact hq_s.2.2 rt (List.mem_of_getElem? hrt) hnz)
    rw [hl2, ok.injEq] at hl2_id
    have hn3_same : n3 = s2_q := congrArg linkOfFields hl2_id
    subst n3
    have hs'_field_eq : s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } := by
      have hc2 : s'.nd.cache = s2_q.nd.cache := by rw [hs'_eq_s2]
      have hns2 : s'.nd.ns_unheld = s2_q.nd.ns_unheld := by rw [hs'_eq_s2]
      rw [hc2, hns2, hs'_eq_s2, hs2_q_eq]
    have hrows' : ∀ j < 8, QuietRow s s' j := by
      intro j hj
      have r := hrows_q j (Nat.zero_le _) hj
      have hc2 : s'.nd.cache = s2_q.nd.cache := by rw [hs'_eq_s2]
      unfold QuietRow at r ⊢
      rw [hc2]; exact r
    refine ⟨hs'_field_eq,
      (LinkStateFrame.inv_frame inv2_q [.due] []
        (by frame_same [hs'_eq_s2])
        (by frame_same)
        (by
          state_frame_rest
          case dueBoundFld =>
            exact inv'.due_bound)), hrows'⟩

end LinkLayerNdBridge
