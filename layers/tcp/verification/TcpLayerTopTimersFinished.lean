import TcpLayerTopTimersProgressWrap
import TcpLayerTopTimersTickCloseTw
import TcpLayerTopTimersTickRelOut

/-! # Phase 4: `prepare_none_finished` (`wake = U64.max → Finished`)

Proves the 3rd and final obligation of `Phase4Timers.prepare_step`'s `o = none` branch:
given `prepare s now = ok (none, s')`, `pull s' now = ok (.Nothing, s'')`,
`wake s' = ok w` with `w.val = U64.max`, `TcpTopRel` at `s'` and `l ++ es`, and
`Recoverable (l ++ es) (latest (l ++ es))`, proves `(tcpHostForm ...).Finished (l ++ es)`.

Deferred rows are excluded by the actual FAR wake. Queued FIN progress comes
from the same chosen post-state incarnation histories and their `DueInv`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerTopTimersWake (Hot planOf walk MinIn NearWork far_val earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec effNow effNow_val)
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing pull_nothing_no_pending)
open TcpLayerTopTimersWakeStep (isDefRow HotNonDefIn NonDefLeIn earliest_deferred_spec
  earliest_deferred_loop_spec dwalk dwalkEnd)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersQuiet (prepare_none_quiet)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersFinished

/-! ## 1. Pure RFC Endpoint / Trace Helpers -/

section RfcHelpers

private theorem withPrefixAux_append (acc l1 l2 : List Event) :
    TcpProtoSpec.withPrefixAux acc (l1 ++ l2) =
      TcpProtoSpec.withPrefixAux acc l1 ++ TcpProtoSpec.withPrefixAux (acc ++ l1) l2 := by
  induction l1 generalizing acc with
  | nil => simp [TcpProtoSpec.withPrefixAux]
  | cons a rest ih =>
    simp only [List.cons_append, TcpProtoSpec.withPrefixAux]
    rw [ih (acc ++ [a]), List.append_assoc, List.singleton_append]

private theorem mem_withPrefix_snd {l : List Event} {p : List Event} {e : Event}
    (h : (p, e) ∈ TcpProtoSpec.withPrefix l) : e ∈ l := by
  have haux : ∀ (acc xs : List Event), (p, e) ∈ TcpProtoSpec.withPrefixAux acc xs → e ∈ xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro h0; cases h0
    | cons a rest ih =>
      intro h0
      simp only [TcpProtoSpec.withPrefixAux, List.mem_cons] at h0
      rcases h0 with heq | hmem
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (acc ++ [a]) hmem)
  exact haux [] l h

private theorem twAnchor_le_of_all_le (a : Agreed) (p : List Event) (T : Nat)
    (hall : ∀ e ∈ p, e.time ≤ T) :
    twAnchor a p ≤ T := by
  unfold twAnchor
  have haux : ∀ (init : Nat) (l : List (List Event × Event)),
      init ≤ T → (∀ pe ∈ l, pe.2.time ≤ T) →
      l.foldl (fun acc pe =>
        if timeWait a (pe.1 ++ [pe.2]) then
          if !timeWait a pe.1 then pe.2.time
          else match pe.2 with
            | .received r => if restartsTimeWait a pe.1 r then r.t else acc
            | _ => acc
        else acc) init ≤ T := by
    intro init l
    induction l generalizing init with
    | nil => intro h _; exact h
    | cons pe rest ih =>
      intro hinit hmem
      have hpe := hmem pe List.mem_cons_self
      have hstep_le :
          (if timeWait a (pe.1 ++ [pe.2]) then
            if !timeWait a pe.1 then pe.2.time
            else match pe.2 with
              | .received r => if restartsTimeWait a pe.1 r then r.t else init
              | _ => init
          else init) ≤ T := by
        split
        · split
          · exact hpe
          · cases h2 : pe.2 with
            | received r =>
              simp only [h2] at hpe ⊢
              split
              · exact hpe
              · exact hinit
            | _ => simp only [h2]; exact hinit
        · exact hinit
      exact ih _ hstep_le (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
  exact haux 0 (withPrefix p) (Nat.zero_le T)
    (fun pe hpe => hall pe.2 (mem_withPrefix_snd hpe))

private theorem proj_append {M : Type} (l1 l2 : List (Entry M)) :
    proj (l1 ++ l2) = proj l1 ++ proj l2 := by
  unfold proj; rw [List.filterMap_append]

private theorem ended_of_mem_closed (p : List Event) (t : Nat) (cause : CloseCause)
    (hmem : Event.closed t cause ∈ p) :
    ended p = true := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hmem
  unfold ended withPrefix
  have h1 : pre ++ Event.closed t cause :: suf = pre ++ [Event.closed t cause] ++ suf := by
    simp [List.append_assoc]
  rw [h1, withPrefixAux_append, withPrefixAux_append]
  simp [withPrefixAux]

private theorem ended_mono_append (p1 p2 : List Event) (he : ended p1 = true) :
    ended (p1 ++ p2) = true := by
  unfold ended withPrefix at he ⊢
  rw [withPrefixAux_append, List.any_append]
  simp [he]

private theorem ended_mono_take {M : Type} (tr : List (Entry M)) (k : Nat)
    (he : ended (proj (tr.take k)) = true) :
    ended (proj tr) = true := by
  have hsplit : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
  rw [hsplit, proj_append]
  exact ended_mono_append _ _ he

private theorem peerSyn_none_of_append_left (p1 p2 : List Event)
    (h : (peerSyn (p1 ++ p2)).isNone = true) :
    (peerSyn p1).isNone = true := by
  unfold peerSyn rxs at h ⊢
  rw [List.filterMap_append, List.find?_append] at h
  cases hf : (p1.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rfl
  | some r => rw [hf] at h; simp at h

private theorem ourSyns_empty_of_append_left (p1 p2 : List Event)
    (h : (ourSyns (p1 ++ p2)).isEmpty = true) :
    (ourSyns p1).isEmpty = true := by
  unfold ourSyns txs at h ⊢
  rw [List.filterMap_append, List.map_append, List.filter_append] at h
  simp only [List.isEmpty_iff, List.append_eq_nil_iff] at h ⊢
  exact h.1

private theorem peerSyn_none_take {M : Type} (tr : List (Entry M)) (k : Nat)
    (h : (peerSyn (proj tr)).isNone = true) :
    (peerSyn (proj (tr.take k))).isNone = true := by
  have hsplit : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
  rw [hsplit, proj_append] at h
  exact peerSyn_none_of_append_left _ _ h

private theorem ourSyns_empty_take {M : Type} (tr : List (Entry M)) (k : Nat)
    (h : (ourSyns (proj tr)).isEmpty = true) :
    (ourSyns (proj (tr.take k))).isEmpty = true := by
  have hsplit : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
  rw [hsplit, proj_append] at h
  exact ourSyns_empty_of_append_left _ _ h

private theorem sndState_init_of_ourSyns_empty (a : Agreed) (p : List Event)
    (he : (ourSyns p).isEmpty = true) :
    sndState a p = SndState.init := by
  have hsyn_nil : ∀ t ∈ txs p, t.seg.isSyn = false := by
    intro t ht; by_contra hsyn
    have hmem : t.seg ∈ ((txs p).map (·.seg)).filter (·.isSyn) := by
      rw [List.mem_filter]
      exact ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, Bool.eq_true_of_not_eq_false hsyn⟩
    rw [List.isEmpty_iff] at he
    unfold ourSyns at he; rw [he] at hmem; cases hmem
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have hsnoc : sndState a (l ++ [e]) = sndStep a (sndState a l) (l, e) := by
      unfold sndState withPrefix
      rw [withPrefixAux_append [] l [e], List.foldl_append]
      simp [withPrefixAux]
    rw [hsnoc]
    have h1 : (ourSyns l).isEmpty = true := ourSyns_empty_of_append_left l [e] he
    rw [ih h1 (fun t ht => hsyn_nil t (by unfold txs at ht ⊢; rw [List.filterMap_append]; exact List.mem_append_left _ ht))]
    cases e with
    | sent tx =>
      have hnf : tx.seg.isSyn = false := hsyn_nil tx (by
        unfold txs; rw [List.filterMap_append]; simp [Event.tx?])
      unfold sndStep; dsimp only
      split
      · rfl
      · simp [SndState.init, hnf]
    | received _ => unfold sndStep; simp [SndState.init]
    | _ => unfold sndStep; rfl

private theorem phase_start_of_no_syns (a : Agreed) (p : List Event)
    (hps : (peerSyn p).isNone = true) (hos : (ourSyns p).isEmpty = true) :
    phase a p = .start := by
  have hsnd := sndState_init_of_ourSyns_empty a p hos
  have hest : established a p = false := by
    unfold established; rw [hsnd]; simp [SndState.init]
  have hps_f : (peerSyn p).isSome = false := by cases h0 : peerSyn p <;> simp [h0] at hps ⊢
  unfold phase; simp [hest, hps_f, hos]

private theorem no_syns_of_phase_start (a : Agreed) (p : List Event)
    (hp : phase a p = .start) :
    (peerSyn p).isNone = true ∧ (ourSyns p).isEmpty = true := by
  unfold phase at hp
  split at hp
  · cases hp
  · rename_i h1
    split at hp
    · cases hp
    · rename_i h2
      split at hp
      · rename_i h3
        refine ⟨?_, h3⟩
        cases h0 : peerSyn p with
        | none => rfl
        | some _ => simp [h0] at h2
      · cases hp

private theorem earliestOutstanding_of_outstanding (a : Agreed) (p : List Event) (y : UInt32)
    (ho : outstanding (sndState a p) y = true) :
    ∃ t0, earliestOutstanding a p = some t0 := by
  unfold outstanding at ho
  simp only [Bool.and_eq_true] at ho
  obtain ⟨hiss, hrng⟩ := ho
  have hne : (sndState a p).una != (sndState a p).nxt := by
    by_contra hneg
    have heq : (sndState a p).una = (sndState a p).nxt := by
      by_contra hne'; exact hneg (bne_iff_ne.mpr hne')
    rw [heq] at hrng
    have h0 : ((sndState a p).nxt - (sndState a p).nxt).toNat = 0 := by simp
    rw [h0] at hrng
    unfold inRange32 at hrng
    cases hd : SerialArithmetic.distance SerialArithmetic.tcpBits (sndState a p).nxt.toNat y.toNat with
    | none => rw [hd] at hrng; cases hrng
    | some d => rw [hd] at hrng; simp at hrng
  refine ⟨(sndState a p).una, ?_⟩
  unfold earliestOutstanding
  simp [hiss, hne]

private theorem ourFinSeq_none_of_no_syns_valid {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {p : List Event}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hps : (peerSyn p).isNone = true) (hos : (ourSyns p).isEmpty = true) :
    ourFinSeq p = none := by
  by_contra hne
  cases hfs : ourFinSeq p with
  | none => exact hne hfs
  | some fs =>
    unfold ourFinSeq txs at hfs
    cases hfind : (p.filterMap Event.tx?).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
    | none => rw [hfind] at hfs; cases hfs
    | some tx =>
      have hmem_f := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
      have hmem_tx : Event.sent tx ∈ p := by
        rw [List.mem_filterMap] at hmem_f
        obtain ⟨e, he, htx⟩ := hmem_f
        cases e <;> simp [Event.tx?] at htx
        subst htx; exact he
      obtain ⟨pre, suf, hp_eq⟩ := List.append_of_mem hmem_tx
      have hpe_mem : (pre, Event.sent tx) ∈ withPrefix p := by
        rw [hp_eq]
        unfold withPrefix
        have h1 : pre ++ Event.sent tx :: suf = pre ++ [Event.sent tx] ++ suf := by simp [List.append_assoc]
        rw [h1, withPrefixAux_append, withPrefixAux_append]
        simp [withPrefixAux]
      have hev_ok := hvalid.2.2.2.2.2.2.2.2.2.2 (pre, .sent tx) hpe_mem
      have hsr : SendRules net (cfgOf secret) a pre tx := hev_ok.2.2.2.2.2.2.2.1
      have hnsyn : tx.seg.header.flags.syn = false := by
        by_contra hsyn
        have hsyn_t : tx.seg.header.flags.syn = true := Bool.eq_true_of_not_eq_false hsyn
        have hmem_s : tx.seg ∈ ourSyns p := by
          unfold ourSyns txs
          rw [List.mem_filter]
          refine ⟨List.mem_map.mpr ⟨tx, ?_, rfl⟩, ?_⟩
          · rw [List.mem_filterMap]; exact ⟨.sent tx, hmem_tx, rfl⟩
          · unfold Segment.isSyn; simp [hsyn_t, hpred.2]
        rw [List.isEmpty_iff] at hos; rw [hos] at hmem_s; cases hmem_s
      have hsynced : synced a pre = true := (hsr.2.2.2.2.2.2.1 hnsyn hpred.2).1
      have hps_pre : (peerSyn pre).isNone = true := by
        rw [hp_eq] at hps; exact peerSyn_none_of_append_left pre _ hps
      have hos_pre : (ourSyns pre).isEmpty = true := by
        rw [hp_eq] at hos; exact ourSyns_empty_of_append_left pre _ hos
      have hph := phase_start_of_no_syns a pre hps_pre hos_pre
      unfold synced at hsynced; rw [hph] at hsynced; cases hsynced

private theorem prefixes_mem_of_getElem? {α : Type} (l : List α) (i : Nat) (x : α)
    (hi : l[i]? = some x) :
    (l.take i, x) ∈ prefixes l := by
  have hilt : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  have hsplit : l = l.take i ++ x :: l.drop (i + 1) := by
    have h1 := (List.take_append_drop i l).symm
    have h2 : l.drop i = x :: l.drop (i + 1) := List.drop_eq_getElem_cons hilt ▸ by
      have hx : l[i] = x := by
        rw [List.getElem?_eq_getElem hilt] at hi; exact Option.some.inj hi
      rw [hx]
    rw [h2] at h1; exact h1
  unfold prefixes
  have haux : ∀ (acc l1 l2 : List α), prefixesAux acc (l1 ++ l2) =
      prefixesAux acc l1 ++ prefixesAux (acc ++ l1) l2 := by
    intro acc l1 l2
    induction l1 generalizing acc with
    | nil => simp [prefixesAux]
    | cons a rest ih =>
      simp only [List.cons_append, prefixesAux]
      rw [ih (acc ++ [a]), List.append_assoc, List.singleton_append]
  have hmem' : (l.take i, x) ∈ prefixesAux [] (l.take i ++ x :: l.drop (i + 1)) := by
    rw [haux [] (l.take i) (x :: l.drop (i + 1))]
    simp [prefixesAux]
  rwa [← hsplit] at hmem'

private theorem listen_no_closeCall {M : Type} {a : Agreed} {tr : List (Entry M)}
    {reopened : Bool} {cfg : EndpointConfig}
    (hlist : listening tr = true)
    (hnot_end : ended (proj tr) = false)
    (huser : UserCallsStateOk a tr reopened)
    (hclose : CloseCallOk a tr reopened)
    (hno_obl : NoPendingEndpointObligations cfg a tr reopened) :
    tr.any Entry.closeCall = false := by
  by_contra hne
  have hany : tr.any Entry.closeCall = true := Bool.eq_true_of_not_eq_false hne
  rw [List.any_eq_true] at hany
  obtain ⟨e, hmem, hec⟩ := hany
  obtain ⟨i, hilt, hi⟩ := List.getElem_of_mem hmem
  have hi' : tr[i]? = some e := by rw [List.getElem?_eq_getElem hilt, hi]
  cases e with
  | user t c =>
    cases c with
    | close =>
      have hpe := prefixes_mem_of_getElem? tr i (.user t .close) hi'
      have hlive : connectionLive a (tr.take i) reopened = true := (huser _ hpe).1
      unfold listening at hlist
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlist
      have hph : phase a (proj (tr.take i)) = .start :=
        phase_start_of_no_syns a (proj (tr.take i))
          (peerSyn_none_take tr i hlist.1.2)
          (ourSyns_empty_take tr i hlist.2)
      have hlt1 : i + 1 < tr.length := (hno_obl.2.2.2.2.1 i t hi' hlive (Or.inl hph)).1
      obtain ⟨k, t', _, hk⟩ := (hclose.2 i t hi' hlive (Or.inl hph)).1 hlt1
      have hmem_cl : Event.closed t' .userClose ∈ proj tr := by
        unfold proj; rw [List.mem_filterMap]
        exact ⟨.wire (.closed t' .userClose), List.mem_of_getElem? hk, rfl⟩
      have hend := ended_of_mem_closed (proj tr) t' .userClose hmem_cl
      rw [hend] at hnot_end; cases hnot_end
    | _ => simp [Entry.closeCall] at hec
  | _ => simp [Entry.closeCall] at hec

private theorem activeOpen_no_syn_implies_phase_start {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    (hshape : ShapeOk tr)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr))
    (huser : UserCallsStateOk a tr reopened)
    (hsyn_req : SynRequiresOpenOk a tr reopened)
    (hnot_end : ended (proj tr) = false)
    {i t : Nat} {l : Option AddressesRoutes.Address} {r : Option (List Nat)}
    (hi : tr[i]? = some (.user t (.openActive l false r)))
    (hph_i : phase a (proj (tr.take i)) = .start)
    (hno_syn : ∀ j x m, i < j → tr[j]? = some (.sent x m) → x.seg.isInitialSyn = false) :
    phase a (proj tr) = .start ∧ listening tr = false := by
  have hilt : i < tr.length := (List.getElem?_eq_some_iff.mp hi).1
  have hlive_after : ∀ k, i < k → k ≤ tr.length → connectionLive a (tr.take k) reopened = true := by
    intro k hik hk
    unfold connectionLive
    have hne : ended (proj (tr.take k)) = false := by
      cases he : ended (proj (tr.take k)) with
      | false => rfl
      | true => exact False.elim (by have := ended_mono_take tr k he; rw [this] at hnot_end; cases hnot_end)
    have hopen : (tr.take k).any Entry.openCall = true := by
      rw [List.any_eq_true]
      refine ⟨.user t (.openActive l false r), ?_, rfl⟩
      have hget : (tr.take k)[i]? = some (.user t (.openActive l false r)) := by
        rw [List.getElem?_take_of_lt hik]; exact hi
      exact List.mem_of_getElem? hget
    simp [hopen, hne]
  have hno_passive : ∀ k, i < k → ∀ tp lp, tr[k]? ≠ some (.user tp (.openPassive lp)) := by
    intro k hik tp lp hk
    have hpe := prefixes_mem_of_getElem? tr k (.user tp (.openPassive lp)) hk
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact (huser _ hpe) (hlive_after k hik (Nat.le_of_lt hklt))
  have hlist_false : ∀ k, i < k → k ≤ tr.length → listening (tr.take k) = false := by
    intro k hik hk
    have hlast_f : ∀ (f : UserCall → Option Bool),
        (∀ lp, f (.openPassive lp) = some true) →
        (∀ l' b' r', f (.openActive l' b' r') = some false) →
        (∀ c, (∀ lp, c ≠ .openPassive lp) → (∀ l' b' r', c ≠ .openActive l' b' r') → f c = none) →
        ∀ m, i < m → m ≤ tr.length → lastCall (tr.take m) f = some false := by
      intro f hf_p hf_a hf_o m him hm
      induction hd : m - (i + 1) generalizing m with
      | zero =>
        have hm_eq : m = i + 1 := by omega
        subst hm_eq
        rw [List.take_add_one, hi]
        unfold lastCall
        simp [List.reverse_append, hf_a]
      | succ d ih =>
        have hm1 : m = (m - 1) + 1 := by omega
        have hlt1 : m - 1 < tr.length := by omega
        have htake : tr.take m = tr.take (m - 1) ++ [tr[m - 1]] := by
          conv_lhs => rw [hm1, List.take_add_one, List.getElem?_eq_getElem hlt1]
          rfl
        have hih := ih (m - 1) (by omega) (by omega) (by omega)
        rw [htake]
        unfold lastCall at hih ⊢
        rw [List.reverse_append, List.filterMap_append]
        simp only [List.reverse_singleton, List.filterMap_cons, List.filterMap_nil]
        cases hget : tr[m - 1] with
        | user tp c =>
          by_cases hp : ∃ lp, c = .openPassive lp
          · obtain ⟨lp, rfl⟩ := hp
            exfalso
            have hsome : tr[m - 1]? = some (.user tp (.openPassive lp)) := by
              rw [List.getElem?_eq_getElem hlt1, hget]
            exact hno_passive (m - 1) (by omega) tp lp hsome
          · by_cases ha : ∃ l' b' r', c = .openActive l' b' r'
            · obtain ⟨l', b', r', rfl⟩ := ha
              simp [hf_a]
            · have hfn : f c = none := hf_o c (fun lp h => hp ⟨lp, h⟩) (fun l' b' r' h => ha ⟨l', b', r', h⟩)
              simpa [hfn] using hih
        | _ => simpa using hih
    unfold listening
    rw [hlast_f _ (fun _ => rfl) (fun _ _ _ => rfl) (fun c hp ha => by
      cases c with
      | openPassive lp => exact False.elim (hp lp rfl)
      | openActive l' b' r' => exact False.elim (ha l' b' r' rfl)
      | _ => rfl) k hik hk]
    rfl
  have hstep_start : ∀ k, i ≤ k → k ≤ tr.length →
      (peerSyn (proj (tr.take k))).isNone = true ∧ (ourSyns (proj (tr.take k))).isEmpty = true := by
    intro k hik hk
    induction hd : k - i generalizing k with
    | zero =>
      have hk_eq : k = i := by omega
      subst hk_eq
      exact no_syns_of_phase_start a _ hph_i
    | succ d ih =>
      have hk1 : k = (k - 1) + 1 := by omega
      have hlt1 : k - 1 < tr.length := by omega
      obtain ⟨hps1, hos1⟩ := ih (k - 1) (by omega) (by omega) (by omega)
      have hph1 : phase a (proj (tr.take (k - 1))) = .start :=
        phase_start_of_no_syns a _ hps1 hos1
      have htake : tr.take k = tr.take (k - 1) ++ [tr[k - 1]] := by
        conv_lhs => rw [hk1, List.take_add_one, List.getElem?_eq_getElem hlt1]
        rfl
      rw [htake, proj_append]
      cases hget : tr[k - 1] with
      | received x m =>
        have hsome : tr[k - 1]? = some (.received x m) := by
          rw [List.getElem?_eq_getElem hlt1, hget]
        have hact_ne : x.d.action ≠ .process := by
          intro hact
          have hpe := prefixes_mem_of_getElem? tr (k - 1) (.received x m) hsome
          rcases hsyn_req _ hpe hph1 hact with hl | ⟨_, hnil⟩
          · have hgt_i : i < k - 1 := by
              by_contra hle
              have heq_i : k - 1 = i := by omega
              rw [heq_i, hi] at hsome; cases hsome
            rw [hlist_false (k - 1) hgt_i (Nat.le_of_lt hlt1)] at hl; cases hl
          · dsimp only at hnil
            have beforeReceive : i < k - 1 := by
              by_contra notBefore
              have sameIndex : k - 1 = i := by omega
              rw [sameIndex, hi] at hsome
              cases hsome
            have opening : (tr.take (k - 1))[i]? = some (.user t (.openActive l false r)) := by
              rw [List.getElem?_take_of_lt beforeReceive]
              exact hi
            have setting := List.all_eq_true.mp hnil _ (List.mem_of_getElem? opening)
            cases setting
        have hp1 : proj ([.received x m] : List (Entry Msg)) = [.received x] := rfl
        have hps' : (peerSyn (proj (tr.take (k - 1)) ++ proj ([.received x m] : List (Entry Msg)))).isNone = true := by
          rw [hp1]; unfold peerSyn rxs at hps1 ⊢
          rw [List.filterMap_append, List.find?_append]
          have hnone : ((proj (tr.take (k - 1))).filterMap Event.rx?).find?
              (fun r => r.seg.isSyn && r.d.action == .process) = none := Option.isNone_iff_eq_none.mp hps1
          rw [hnone]
          have hact_b : (x.d.action == .process) = false := beq_false_of_ne hact_ne
          simp [Event.rx?, hact_b]
        have hos' : (ourSyns (proj (tr.take (k - 1)) ++ proj ([.received x m] : List (Entry Msg)))).isEmpty = true := by
          rw [hp1]; unfold ourSyns txs at hos1 ⊢
          rw [List.filterMap_append, List.map_append, List.filter_append]
          have htx_nil : (([Event.received x] : List Event).filterMap Event.tx?) = [] := rfl
          rw [htx_nil]; simp only [List.map_nil, List.filter_nil, List.append_nil]; exact hos1
        exact ⟨hps', hos'⟩
      | sent x m =>
        have hsome : tr[k - 1]? = some (.sent x m) := by
          rw [List.getElem?_eq_getElem hlt1, hget]
        have hgt_i : i < k - 1 := by
          by_contra hle
          have heq_i : k - 1 = i := by omega
          rw [heq_i, hi] at hsome; cases hsome
        have hnis := hno_syn (k - 1) x m hgt_i hsome
        have hnsyn : x.seg.isSyn = false := by
          by_contra hsyn
          have hsyn_t : x.seg.header.flags.syn = true := Bool.eq_true_of_not_eq_false hsyn
          have hack_t : x.seg.header.flags.ack = true := by
            unfold Segment.isInitialSyn at hnis
            cases ha : x.seg.header.flags.ack with
            | true => rfl
            | false =>
              rw [hsyn_t, ha] at hnis
              cases hnis
          have hsplit_tr : proj tr = proj (tr.take (k - 1)) ++ [Event.sent x] ++ proj (tr.drop k) := by
            have h1 : tr = tr.take (k - 1) ++ [.sent x m] ++ tr.drop k := by
              conv_lhs => rw [← List.take_append_drop k tr, htake, hget]
            conv_lhs => rw [h1, proj_append, proj_append]
            rfl
          have hpe_mem : (proj (tr.take (k - 1)), Event.sent x) ∈ withPrefix (proj tr) := by
            rw [hsplit_tr]
            unfold withPrefix
            rw [withPrefixAux_append, withPrefixAux_append]
            simp [withPrefixAux]
          have hev_ok := hvalid.2.2.2.2.2.2.2.2.2.2 (proj (tr.take (k - 1)), .sent x) hpe_mem
          have hsr : SendRules net (cfgOf secret) a (proj (tr.take (k - 1))) x := hev_ok.2.2.2.2.2.2.2.1
          have hps_some : (peerSyn (proj (tr.take (k - 1)))).isSome = true :=
            (hsr.2.2.2.2.2.1 hsyn_t hack_t).1
          rw [Option.isNone_iff_eq_none.mp hps1] at hps_some; cases hps_some
        have hp1 : proj ([.sent x m] : List (Entry Msg)) = [.sent x] := rfl
        have hps' : (peerSyn (proj (tr.take (k - 1)) ++ proj ([.sent x m] : List (Entry Msg)))).isNone = true := by
          rw [hp1]; unfold peerSyn rxs at hps1 ⊢
          rw [List.filterMap_append, List.find?_append]
          have hnone : ((proj (tr.take (k - 1))).filterMap Event.rx?).find?
              (fun r => r.seg.isSyn && r.d.action == .process) = none := Option.isNone_iff_eq_none.mp hps1
          rw [hnone]; simp [Event.rx?]
        have hos' : (ourSyns (proj (tr.take (k - 1)) ++ proj ([.sent x m] : List (Entry Msg)))).isEmpty = true := by
          rw [hp1]; unfold ourSyns txs at hos1 ⊢
          rw [List.filterMap_append, List.map_append, List.filter_append]
          have htx_one : (([Event.sent x] : List Event).filterMap Event.tx?) = [x] := rfl
          rw [htx_one]
          simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
            hnsyn, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact hos1
        exact ⟨hps', hos'⟩
      | wire w =>
        have hmem_w : Entry.wire w ∈ tr := hget ▸ List.getElem_mem hlt1
        have hsh_w := hshape (Entry.wire w) hmem_w
        have hrx_tx : w.rx? = none ∧ w.tx? = none := by
          cases w with
          | sent _ => exact False.elim hsh_w
          | received _ => exact False.elim hsh_w
          | closed _ _ => exact ⟨rfl, rfl⟩
          | cwndReduced _ => exact ⟨rfl, rfl⟩
          | pathMtuReduced _ _ => exact ⟨rfl, rfl⟩
          | pathMtuConfirmed _ _ => exact ⟨rfl, rfl⟩
          | pathProbeRequested _ _ _ => exact ⟨rfl, rfl⟩
          | closeRequested _ => exact ⟨rfl, rfl⟩
        have hpw : proj ([Entry.wire w] : List (Entry Msg)) = [w] := rfl
        rw [hpw]
        refine ⟨?_, ?_⟩
        · unfold peerSyn rxs at hps1 ⊢
          rw [List.filterMap_append, List.find?_append]
          have hnone := Option.isNone_iff_eq_none.mp hps1
          rw [hnone]; simp [hrx_tx.1]
        · unfold ourSyns txs at hos1 ⊢
          rw [List.filterMap_append, List.map_append, List.filter_append]
          simp [hrx_tx.2, hos1]
      | user tu cu =>
        cases cu with
        | close =>
          have hpw : proj ([Entry.user tu .close] : List (Entry Msg)) = [.closeRequested tu] := rfl
          rw [hpw]
          refine ⟨?_, ?_⟩
          · unfold peerSyn rxs at hps1 ⊢
            rw [List.filterMap_append, List.find?_append]
            have hnone := Option.isNone_iff_eq_none.mp hps1
            rw [hnone]; rfl
          · unfold ourSyns txs at hos1 ⊢
            rw [List.filterMap_append, List.map_append, List.filter_append]
            simpa [Event.tx?] using hos1
        | _ =>
          have hnil : proj [tr[k - 1]] = [] := by rw [hget]; rfl
          rw [← hget, hnil, List.append_nil]
          exact ⟨hps1, hos1⟩
      | _ =>
        have hnil : proj [tr[k - 1]] = [] := by rw [hget]; rfl
        rw [← hget, hnil, List.append_nil]
        exact ⟨hps1, hos1⟩
  obtain ⟨hps_all, hos_all⟩ := hstep_start tr.length (Nat.le_of_lt hilt) (le_refl _)
  rw [List.take_length] at hps_all hos_all
  have hlist_all := hlist_false tr.length hilt (le_refl _)
  rw [List.take_length] at hlist_all
  exact ⟨phase_start_of_no_syns a (proj tr) hps_all hos_all, hlist_all⟩

end RfcHelpers

/-! ## 2. Host `wake = seq.FAR` Extraction -/

section WakeFar

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem u64_max_eq_far : U64.max = seq.FAR.val := by
  rw [far_val]; simp [U64.max, UScalar.max, U64.numBits]

private theorem wake_far_facts
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    {cs' : Nat → List (Inc Msg)} (now w : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hRows' : RowsInv mem laws config key s' cs' (l ++ es))
    (hNB' : NotBeforeInv mem laws s' cs' (l ++ es))
    (hDue' : DueInv mem laws s' cs' (l ++ es))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_max : w.val = U64.max)
    (hno_def : ∀ i row, SlotSome mem s' i row →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    s'.owed_len = 0#usize ∧
    (∀ i row, SlotSome mem s' i row →
      row.incarnation.timers.wake = seq.FAR ∧
      row.incarnation.timers.retransmit = seq.FAR ∧
      row.incarnation.timers.ack = seq.FAR ∧
      row.incarnation.timers.time_wait = seq.FAR ∧
      row.incarnation.timers.persist = seq.FAR ∧
      row.incarnation.timers.idle = seq.FAR ∧
      row.reset = conn.Reset.None ∧
      (row.incarnation.state ≠ .Closed → ¬ RowReadyOrDeferred row) ∧
      (seq.FAR.val / 2 ≤ s'.clock.val → ¬ NearWork row)) := by
  have hw_eq : w = seq.FAR := UScalar.eq_of_val_eq (hw_max.trans u64_max_eq_far)
  subst hw_eq
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hprep
  obtain ⟨_, hcnt', _, hnone⟩ := choose_len_facts mem laws.rows s s' now none count hcnt hcl
  obtain ⟨_, howed0, _, _, _⟩ := hnone rfl
  have hplan_all : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p :=
    fun j row hj hrow => planOf_total mem laws config key hRows' ⟨count, hcnt', hj, hrow⟩
  have hwalk_facts :
      ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j = ok (some row) →
        row.incarnation.timers.wake = seq.FAR ∧
        (∀ p, planOf mem row = ok p → ¬ Hot row p) ∧
        (seq.FAR.val / 2 ≤ s'.clock.val → ¬ NearWork row) := by
    change Tcp.earliest mem s' = ok seq.FAR at hwake
    by_cases hdm : s'.deferred_mask = 0#u8
    · have heq_walk := earliest_spec mem s' count howed0 hdm hcnt'
      rw [heq_walk] at hwake
      rcases earliest_loop_spec mem laws.rows s' count.val count 0#usize seq.FAR (by simp)
          (fun j row _ hj hr _ => hplan_all j row hj hr) with ⟨_, h0⟩ | ⟨hnohot, m, hmin, hend⟩
      · rw [h0] at hwake
        have h0eq : (0#u64).val = seq.FAR.val := congrArg UScalar.val (ok_inj hwake)
        have h0v : (0#u64).val = 0 := rfl
        rw [far_val] at h0eq; omega
      · rw [hend] at hwake
        have hm_far : m = seq.FAR := by
          by_contra hm_ne
          unfold TcpLayerTopTimersWake.walkEnd at hwake
          simp only [hm_ne, Bool.false_and, ↓reduceIte] at hwake
          exact hm_ne (ok_inj hwake)
        have hnear_no : seq.FAR.val / 2 ≤ s'.clock.val →
            ∀ j row, j.val < count.val →
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j = ok (some row) →
              ¬ NearWork row := by
          intro hhalf j row hj hr hnw
          unfold TcpLayerTopTimersWake.walkEnd at hwake
          simp only [hm_far, hhalf, and_self, ↓reduceIte] at hwake
          unfold Tcp.earliest_near_max at hwake
          rw [hcnt', bind_ok] at hwake
          obtain ⟨w1, hw1, h1, _⟩ := near_max_loop_spec mem laws.rows s'.rows count.val count 0#usize (by simp)
          rw [hw1] at hwake
          have hw1_eq := ok_inj hwake
          have hv := h1 ⟨j, row, Nat.zero_le _, hj, hr, hnw⟩
          rw [hw1_eq] at hv; rw [far_val] at hv; omega
        intro j row hj hr
        refine ⟨?_, ?_, fun hhalf => hnear_no hhalf j row hj hr⟩
        · have hle := hmin.2.1 j row (Nat.zero_le _) hj hr
          rw [hm_far] at hle
          have hle2 : row.incarnation.timers.wake.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
          exact UScalar.eq_of_val_eq (by omega)
        · intro p hp hhot
          exact hnohot ⟨j, row, p, Nat.zero_le _, hj, hr, hp, hhot⟩
    · have hdm_b : (s'.deferred_mask != 0#u8) = true := bne_iff_ne.mpr hdm
      unfold Tcp.earliest at hwake
      have how_f : ((s'.owed_len > 0#usize) && ((s'.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = false := by
        simp [howed0]
      simp only [lift, bind_ok, how_f, Bool.false_eq_true, ↓reduceIte, hdm_b] at hwake
      obtain ⟨w1, hw1, hspec⟩ := earliest_deferred_spec mem laws.rows s' count hcnt' hplan_all
      rw [hw1] at hwake; obtain rfl := ok_inj hwake
      rcases hspec with h0 | ⟨hclk_eq, hnohot, m, hnd, hwm, _⟩
      · have h0eq : seq.FAR.val = (0#u64).val := congrArg UScalar.val h0
        have h0v : (0#u64).val = 0 := rfl
        rw [far_val] at h0eq; omega
      · have hm_far : m = seq.FAR := by
          by_contra hm_ne
          exact hm_ne (hwm hm_ne).symm
        have hnear_no : seq.FAR.val / 2 ≤ s'.clock.val →
            ∀ j row, j.val < count.val →
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j = ok (some row) →
              ¬ NearWork row := by
          intro hhalf j row hj hr hnw
          unfold Tcp.earliest_deferred at hw1
          have hclk_ne_f : (s'.clock != s'.deferred_at) = false := by
            rw [hclk_eq]; exact bne_self_eq_false _
          simp only [hclk_ne_f, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hw1
          obtain ⟨far1, hfar1, _⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
            (by rw [far_val]; decide))
          rw [hfar1, bind_ok] at hw1
          obtain ⟨floor, _, hw1⟩ := bind_ok_inv hw1
          rw [hcnt', bind_ok] at hw1
          change dwalk mem s' far1 ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor count seq.FAR 0#usize =
            ok seq.FAR at hw1
          rcases earliest_deferred_loop_spec mem laws.rows s' far1
              ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor count.val count 0#usize seq.FAR
              (by simp) (fun j' r' _ hj' hr' => hplan_all j' r' hj' hr') with ⟨_, h0⟩ | ⟨_, m0, _, _, hend⟩
          · rw [h0] at hw1
            have h0eq : (0#u64).val = seq.FAR.val := congrArg UScalar.val (ok_inj hw1)
            have h0v : (0#u64).val = 0 := rfl
            rw [far_val] at h0eq; omega
          · rw [hend] at hw1
            unfold dwalkEnd TcpLayerTopTimersWake.walkEnd at hw1
            have ho_f : ((s'.owed_len > 0#usize) && (m0 = seq.FAR)) = false := by simp [howed0]
            simp only [ho_f, Bool.false_eq_true, ↓reduceIte] at hw1
            by_cases hm0 : m0 = seq.FAR
            · simp only [hm0, hhalf, and_self, ↓reduceIte] at hw1
              unfold Tcp.earliest_near_max at hw1
              rw [hcnt', bind_ok] at hw1
              obtain ⟨w2, hw2, h1, _⟩ := near_max_loop_spec mem laws.rows s'.rows count.val count 0#usize (by simp)
              rw [hw2] at hw1
              have hw2_eq := ok_inj hw1
              have hv := h1 ⟨j, row, Nat.zero_le _, hj, hr, hnw⟩
              rw [hw2_eq] at hv; rw [far_val] at hv; omega
            · simp only [hm0, Bool.false_and, ↓reduceIte] at hw1
              exact hm0 (ok_inj hw1)
        intro j row hj hr
        have hnd_row : ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row :=
          fun hd => hd.2 (hno_def j row ⟨count, hcnt', hj, hr⟩)
        refine ⟨?_, ?_, fun hhalf => hnear_no hhalf j row hj hr⟩
        · have hle := hnd.2 j row (Nat.zero_le _) hj hr hnd_row
          rw [hm_far] at hle
          have hle2 : row.incarnation.timers.wake.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
          exact UScalar.eq_of_val_eq (by omega)
        · intro p hp hhot
          exact hnohot ⟨j, row, p, Nat.zero_le _, hj, hr, hnd_row, hp, hhot⟩
  refine ⟨howed0, fun i row hslot => ?_⟩
  obtain ⟨n, hn, hilt, hrow⟩ := hslot
  rw [hcnt'] at hn; obtain rfl := ok_inj hn
  obtain ⟨hwake_row, hno_hot, hno_near⟩ := hwalk_facts i row hilt hrow
  have hweq := hNB'.timers_wake_eq i row ⟨count, hcnt', hilt, hrow⟩
  change row.incarnation.timers.wake.val = min row.incarnation.timers.retransmit.val
    (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val
      (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))) at hweq
  rw [hwake_row] at hweq
  have hle_far : ∀ x : U64, x.val ≤ seq.FAR.val := fun x => by rw [far_val]; scalar_tac
  have hret_far : row.incarnation.timers.retransmit = seq.FAR :=
    UScalar.eq_of_val_eq (by have := hle_far row.incarnation.timers.retransmit; omega)
  have hack_far : row.incarnation.timers.ack = seq.FAR :=
    UScalar.eq_of_val_eq (by have := hle_far row.incarnation.timers.ack; omega)
  have htw_far : row.incarnation.timers.time_wait = seq.FAR :=
    UScalar.eq_of_val_eq (by have := hle_far row.incarnation.timers.time_wait; omega)
  have hpers_far : row.incarnation.timers.persist = seq.FAR :=
    UScalar.eq_of_val_eq (by have := hle_far row.incarnation.timers.persist; omega)
  have hidle_far : row.incarnation.timers.idle = seq.FAR :=
    UScalar.eq_of_val_eq (by have := hle_far row.incarnation.timers.idle; omega)
  have hrst_none : row.reset = conn.Reset.None := by
    by_contra hrst_ne
    have howes := hDue'.pending_reset_tracked i row ⟨count, hcnt', hilt, hrow⟩ hrst_ne
    obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
    exact hno_hot p hp ⟨howes, Or.inl hrst_ne⟩
  have hnd_row : ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row :=
    fun hd => hd.2 (hno_def i row ⟨count, hcnt', hilt, hrow⟩)
  have hnot_ready : row.incarnation.state ≠ .Closed → ¬ RowReadyOrDeferred row := by
    intro hlive hrd
    have hq := prepare_none_quiet mem now hRel hprep i row ⟨count, hcnt', hilt, hrow⟩ hnd_row
    rcases hrd with how | hdef
    · rw [hq.1] at how; cases how
    · exact hdef (hno_def i row ⟨count, hcnt', hilt, hrow⟩)
  exact ⟨hwake_row, hret_far, hack_far, htw_far, hpers_far, hidle_far, hrst_none, hnot_ready, hno_near⟩

end WakeFar

/-! ## 3. Main Theorem: `prepare_none_finished` -/

section Main

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem incLive_of_forall {P : Inc Msg → Prop} {cs : List (Inc Msg)}
    (hall : ∀ c ∈ cs, P c) : IncLive P cs := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    exact ⟨fun _ => hall c List.mem_cons_self,
      ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))⟩

private theorem linked_nonlast_ended : ∀ (b : Option (Conn Msg)) (xs : List (Inc Msg)),
    Linked b (xs.map Inc.toConn) →
    ∀ pre c nxt rest, xs = pre ++ c :: nxt :: rest → ended c.proto = true := by
  intro b xs
  induction xs generalizing b with
  | nil => intro _ pre c nxt rest h; cases pre <;> simp at h
  | cons a tl ih =>
    intro hL pre c nxt rest heq
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hL.1.1
    | cons p pre' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htl⟩ := heq
      cases tl with
      | nil => cases pre' <;> simp at htl
      | cons d tl' =>
        exact ih (some a.toConn) hL.2 pre' c nxt rest htl

private theorem getLast?_of_not_ended {xs : List (Inc Msg)} {c : Inc Msg}
    (hL : Linked none (xs.map Inc.toConn))
    (hmem : c ∈ xs) (hne : ended c.proto = false) :
    xs.getLast? = some c := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hmem
  cases suf with
  | nil =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  | cons nxt rest =>
    exfalso
    have hend := linked_nonlast_ended none _ hL pre c nxt rest rfl
    rw [hne] at hend; cases hend

/-- Complete proof of `prepare_step`'s `o = none` `Finished` obligation:
when `prepare s now = ok (none, s')`, `pull s' now = ok (.Nothing, s'')`,
`wake s' = ok w` with `w.val = U64.max`, `TcpTopRel` holds at `(s', l ++ es, h)`,
and `Recoverable (l ++ es) (latest (l ++ es))` holds, the log `l ++ es` is `Finished`! -/
theorem prepare_none_finished_of_rel
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hpull : (tcpTakes mem).pull s' now = ok (.Nothing, s''))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_max : w.val = U64.max)
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes key).latest (l ++ es))) :
    (tcpHostForm config.receive_bytes key).Finished (l ++ es) := by
  obtain ⟨cs', hR', hRows', hNB', hDue'⟩ := hRel'.witness
  have hw_far : w = seq.FAR :=
    UScalar.eq_of_val_eq (hw_max.trans u64_max_eq_far)
  have hno_def := TcpLayerTopTimersWakeStep.wake_far_no_deferred mem hRows' hRel'.host_queue
    (hw_far ▸ hwake)
  obtain ⟨howed0, hslots⟩ := wake_far_facts mem now w hRel hprep hRows' hNB' hDue' hwake hw_max hno_def
  have hrec_clk : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es) s'.clock.val := by
    rw [hRel'.clock_inv.clock_eq]; exact hrec
  obtain ⟨hack_all, hfin_closed, _⟩ :=
    ackDeadlines_and_live_of_rel_recoverable hRel'.clock_inv hR' hRows' (Nat.le_refl _) hrec_clk
  -- 1. `owedState (l ++ es) = some OwedState.empty`
  have hoved_empty : owedState (l ++ es) = some OwedState.empty := by
    obtain ⟨ost, host, hlen_r, _, _, hab_mem, _⟩ := hRel'.host_queue.owed_match
    have hrep_nil : ost.replies = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_r, howed0]; rfl)
    have hab_nil : ost.aborts = [] := by
      cases hab : ost.aborts with
      | nil => rfl
      | cons p rest =>
        exfalso
        obtain ⟨i, row, ends, sq, tos, hop, ts_p, ts_v, ts_e, hslot, _, hrst, _⟩ :=
          hab_mem p.1 p.2 (by rw [hab]; exact List.mem_cons_self)
        have hnone := (hslots i row hslot).2.2.2.2.2.2.1
        rw [hnone] at hrst; cases hrst
    have host_eq : ost = OwedState.empty := by
      cases ost; simp only [OwedState.empty]; congr 1
    rw [host, host_eq]
  -- 2. `pendingReports (l ++ es) = some []`
  have hpend_empty : pendingReports (l ++ es) = some [] := by
    have hno_pend := pull_nothing_no_pending mem hRel'.host_queue hpull
    obtain ⟨prs, hprs, _, hp_iff, hmem_iff⟩ := hRel'.host_queue.pending_reports_match
    have hprs_nil : prs = [] := by
      cases hpl : prs with
      | nil => rfl
      | cons p rest =>
        exfalso
        obtain ⟨i, row, hslot, _, hrmem⟩ := (hmem_iff p.1 p.2).mp (by rw [hpl]; exact List.mem_cons_self)
        have hne : rowPendingReports row ≠ [] := fun hnil => by rw [hnil] at hrmem; cases hrmem
        have hpt := (hp_iff i row hslot).mpr hne
        rw [hno_pend i row hslot] at hpt; cases hpt
    rw [hprs, hprs_nil]
  -- 3. `IncLive (IncFinishedCalls ...) (cs' nm)` for every `nm ∈ names (toHostLog (l ++ es))`
  refine ⟨⟨cs', hR', hack_all, fun nm hnm => incLive_of_forall fun inc hinc => ?_⟩,
    hoved_empty, hpend_empty, hRel'.clock_inv.non_decreasing,
      hRel'.kept.allowed.2.2.2.2.1, hRel'.kept.allowed.2.2.2.2.2⟩
  by_cases hact_owns : ActiveRowOwns mem laws s' (l ++ es) nm inc
  · -- Active row owns `inc`: discharge all 11 conjuncts of `IncFinishedCalls`!
    obtain ⟨i, row, hslot, hlive, hnm_eq, hmatch⟩ := hact_owns
    subst hnm_eq
    have hlast : (cs' (slotRecordId i row)).getLast? = some inc :=
      getLast?_of_not_ended (hR'.1 (slotRecordId i row) hnm).2.1 hinc hmatch.not_ended
    have hact : ActiveRowInc mem laws s' cs' (l ++ es) i row inc := ⟨hslot, hlive, hlast, hmatch⟩
    obtain ⟨_, hret_far, hack_far, htw_far, hpers_far, _, _, hnot_ready, hno_near⟩ := hslots i row hslot
    have hnr := hnot_ready hlive
    obtain ⟨net, hnet, _, het⟩ := (hR'.1 (slotRecordId i row) hnm).2.2.2.2.2.2.2.2 inc hinc
    -- Helper: `earliestOutstanding inc.agreed inc.proto = none`
    have heo_none : earliestOutstanding inc.agreed inc.proto = none := by
      cases heo : earliestOutstanding inc.agreed inc.proto with
      | none => rfl
      | some t0 =>
        exfalso
        obtain ⟨huna_lt, hdisj⟩ := hDue'.unacked_rto_armed i row inc t0 hact heo
        rcases hdisj with hrd | hne_ret | hsat
        · exact hnr hrd
        · exact hne_ret hret_far
        · have hft : HasFourTuple row.incarnation.state := by
            cases hst : row.incarnation.state with
            | Closed => exact False.elim (hlive hst)
            | Listen =>
              have hlist := (hmatch.listen_sync hst).2.1
              unfold listening at hlist
              simp only [Bool.and_eq_true] at hlist
              have hsnd := sndState_init_of_ourSyns_empty inc.agreed inc.proto hlist.2
              unfold earliestOutstanding at heo; rw [hsnd] at heo; simp [SndState.init] at heo
            | _ => trivial
          have hwf := (hRows'.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          have hrto_le : row.rtt.rto.val ≤ 60000 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hhalf : seq.FAR.val / 2 ≤ s'.clock.val := by rw [far_val] at hsat ⊢; omega
          have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft, Or.inr (Or.inl huna_lt)⟩
          exact hno_near hhalf hnw
    -- Helper: `FinishedAckOkCalls` for active row
    have hfin_ack : FinishedAckOkCalls (l ++ es) (slotRecordId i row) inc.agreed inc.proto := by
      intro idx rx hidx hna
      by_cases hex : ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          acksRx inc.agreed (inc.proto.take idx) rx tx = true
      · obtain ⟨k, tx, hik, hk, hacks⟩ := hex
        by_cases hlt : tx.t < rx.t + ackDelayMs
        · exact Or.inl ⟨k, tx, hik, hk, Or.inl hlt, hacks⟩
        · rcases hack_all (slotRecordId i row) hnm inc hinc idx k rx hik hidx hna
              ⟨.sent tx, hk, by simp [Event.time]; omega⟩ with
            ⟨k', tx', hik', _, hk', hkt', hacks'⟩ | hdef
          · exact Or.inl ⟨k', tx', hik', hk', Or.inl hkt', hacks'⟩
          · exact Or.inl ⟨k, tx, hik, hk, Or.inr hdef, hacks⟩
      · exfalso
        have hunacked : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
            acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
          intro k tx hik hk
          cases ha : acksRx inc.agreed (inc.proto.take idx) rx tx with
          | false => rfl
          | true => exact False.elim (hex ⟨k, tx, hik, hk, ha⟩)
        obtain ⟨_, _, _, hcases⟩ := hDue'.ack_deadline_armed i row inc idx rx hact hidx hna hunacked
        rcases hcases with ⟨_, how⟩ | ⟨_, hdef, _⟩ | ⟨hne_ack, _⟩
        · exact hnr (Or.inl how)
        · exact hnr (Or.inr hdef)
        · exact hne_ack hack_far
    -- Extract needed components of `EndpointTraceUntimed`
    have hshape_et := het.1
    have hvalid_et := het.2.2.2.2.1
    have huser_et := het.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hclose_et := het.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsynreq_et := het.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hproto_eq : inc.proto = proj (entries inc.log) := rfl
    -- Helper: `((lastAck && ourFinAcked) || timeWait) = true → ended = true`
    have htw_la : ((lastAck inc.agreed inc.proto && ourFinAcked inc.agreed inc.proto) ||
        timeWait inc.agreed inc.proto) = true → ended inc.proto = true := by
      intro hcond
      exfalso
      cases hst : row.incarnation.state with
      | Closed => exact hlive hst
      | Listen =>
        have hlist := (hmatch.listen_sync hst).2.1
        unfold listening at hlist
        simp only [Bool.and_eq_true] at hlist
        have hofs : ourFinSeq inc.proto = none := ourFinSeq_none_of_no_syns_valid hvalid_et hlist.1.2 hlist.2
        have hla_f : lastAck inc.agreed inc.proto = false := by unfold lastAck; rw [hofs]; simp
        have htw_f : timeWait inc.agreed inc.proto = false := by
          unfold timeWait ourFinAcked; rw [hofs]; simp
        rw [hla_f, htw_f] at hcond; simp at hcond
      | TimeWait =>
        have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
        have htw_ex := (hNB'.time_wait_exact i row inc hact hst).1
        rw [htw_far] at htw_ex
        have hanch_le : twAnchor inc.agreed inc.proto ≤ s'.clock.val :=
          twAnchor_le_of_all_le inc.agreed inc.proto s'.clock.val (fun e he =>
            Uniq.proto_event_time_le hR' hRel'.clock_inv.host_time_le hnm hinc he)
        have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
        have hhalf : seq.FAR.val / 2 ≤ s'.clock.val := by rw [far_val] at htw_ex ⊢; omega
        have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft, Or.inl hst⟩
        exact hno_near hhalf hnw
      | _ =>
        have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
        obtain ⟨htw_eq, _, hla_eq, hfa_eq⟩ := hmatch.state_sync hft
        change row.state = _ at hst
        rw [htw_eq, hla_eq, hfa_eq, hst] at hcond
        simp at hcond
    -- Helper: `closeCall → ourFinSeq.isSome ∨ ended`
    have hclose_fin : (entries inc.log).any Entry.closeCall = true →
        (ourFinSeq inc.proto).isSome = true ∨ ended inc.proto = true := by
      intro hcc
      cases hst : row.incarnation.state with
      | Closed => exact False.elim (hlive hst)
      | Listen =>
        exfalso
        have hno_cc := listen_no_closeCall (hmatch.listen_sync hst).2.1 hmatch.not_ended
          huser_et hclose_et hmatch.no_pending_obl
        rw [hno_cc] at hcc; cases hcc
      | _ =>
        have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
        have hfin_ne := (hmatch.fin_called_iff hft).mpr hcc
        cases hf : row.send.fin with
        | None => exact False.elim (hfin_ne hf)
        | Sent at' =>
          left; rw [(hmatch.fin_sent_iff hft).1 at' hf]; rfl
        | Queued =>
          exfalso
          have hwf := (hRows'.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          rcases hDue'.fin_queued_progress i row inc hact hf with hrd | huna_lt | hne_pers | hsat
          · exact hnr hrd
          · have hiss_lt : row.send.iss.val < row.send.max.val := by have := hwf.2.1; omega
            have hsnd := hmatch.snd_sync hft hiss_lt
            have hne_u : UInt32.ofNat row.send.una.val ≠ UInt32.ofNat row.send.max.val := by
              intro heq
              have hval := congrArg UInt32.toNat heq
              simp only [UInt32.toNat_ofNat'] at hval
              have hdiff := hwf.2.2.2.2.2.1
              omega
            have hne_b : ((sndState inc.agreed inc.proto).una != (sndState inc.agreed inc.proto).nxt) = true := by
              rw [hsnd.2.1, hsnd.2.2.1]; exact bne_iff_ne.mpr hne_u
            unfold earliestOutstanding at heo_none
            simp [hsnd.1, hne_b] at heo_none
          · exact hne_pers hpers_far
          · have hrto_le : row.rtt.rto.val ≤ 60000 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hhalf : seq.FAR.val / 2 ≤ s'.clock.val := by rw [far_val] at hsat ⊢; omega
            have hnw : NearWork row := ⟨hlive, fun hli => by rw [hli] at hft; exact hft,
              Or.inr (Or.inr (Or.inr (Or.inl (by rw [hf]; intro hc; cases hc))))⟩
            exact hno_near hhalf hnw
    -- Helper: `RetransmittedOnExpiry`
    have hretx_exp : RetransmittedOnExpiry inc.agreed (entries inc.log) := by
      intro idx t y _ _
      right; left
      cases ho : outstanding (sndState inc.agreed inc.proto) y with
      | false => exact ho
      | true =>
        exfalso
        obtain ⟨t0, ht0⟩ := earliestOutstanding_of_outstanding inc.agreed inc.proto y ho
        rw [heo_none] at ht0; cases ht0
    -- Helper: `ActiveOpenSentOk`
    have hact_open : ActiveOpenSentOk net inc.agreed (entries inc.log) := by
      intro idx t l_opt r_opt hidx _ hph_i
      by_cases hex : ∃ j x m, idx < j ∧ (entries inc.log)[j]? = some (.sent x m) ∧ x.seg.isInitialSyn = true
      · exact Or.inl hex
      · exfalso
        have hno_syn : ∀ j x m, idx < j → (entries inc.log)[j]? = some (.sent x m) →
            x.seg.isInitialSyn = false := by
          intro j x m hij hj
          cases h1 : x.seg.isInitialSyn with
          | false => rfl
          | true => exact False.elim (hex ⟨j, x, m, hij, hj, h1⟩)
        obtain ⟨hph_all, hlist_f⟩ := activeOpen_no_syn_implies_phase_start hshape_et hvalid_et huser_et
          hsynreq_et hmatch.not_ended hidx hph_i hno_syn
        have hnot_list : row.incarnation.state ≠ .Listen := by
          intro hli
          change row.state = .Listen at hli
          have listens := hmatch.listening_eq
          rw [hli, hlist_f] at listens
          cases listens
        have hft : HasFourTuple row.incarnation.state := by
          cases hst : row.incarnation.state with
          | Closed => exact False.elim (hlive hst)
          | Listen => exact False.elim (hnot_list hst)
          | _ => trivial
        have hrp := hmatch.phase_eq
        rw [hproto_eq, hph_all] at hrp
        unfold rowPhase at hrp
        cases hst : row.state with
        | Closed => exact hlive hst
        | Listen => exact hnot_list hst
        | SynSent =>
          rw [hst] at hrp
          have hnot_lt : ¬ (row.send.iss.val < row.send.max.val) := by
            intro hlt; simp [hlt] at hrp
          have hwf := (hRows'.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          have hnx_eq : row.send.next = row.send.iss :=
            UScalar.eq_of_val_eq (by have := hwf.2.1; have := hwf.2.2.1; have := hwf.2.2.2.1; omega)
          rcases hDue'.active_open_syn_due i row inc hact hst hnx_eq with hrd | ⟨hlt, hne_ret | _⟩
          · exact hnr hrd
          · exact hne_ret hret_far
          · exact hnot_lt (by have := hwf.2.1; have := hwf.2.2.1; have := hwf.2.2.2.1; omega)
        | _ => rw [hst] at hrp; cases hrp
    -- Assemble all 11 conjuncts of `IncFinishedCalls`!
    refine ⟨net, hnet, het, hack_all (slotRecordId i row) hnm inc hinc, ?_,
      hmatch.not_pending_abort, hfin_ack, htw_la, hmatch.no_pending_obl, hclose_fin,
      (fun hab => by rw [hmatch.no_abort_call] at hab; cases hab), hretx_exp, hact_open⟩
    by_contra hne
    exact hnr (hDue'.owed_conn_replies i row inc hact hne)
  · -- Closed/superseded incarnation: directly from `RowsInv.closed_inc_ended`!
    obtain ⟨_, ⟨net, hnet, het, how, hpa, htw, hno, hcc, hab, hre, hao⟩, hrec_ack⟩ :=
      hRows'.closed_inc_ended nm hnm inc hinc hact_owns
    obtain ⟨hack_c, hfin_c⟩ := hrec_ack hrec
    exact ⟨net, hnet, het, hack_c, how, hpa, hfin_c, htw, hno, hcc, hab, hre, hao⟩


/-- Compatibility wrapper for callers carrying the former explicit progress facts. -/
theorem prepare_none_finished
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hpull : (tcpTakes mem).pull s' now = ok (.Nothing, s''))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_max : w.val = U64.max)
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes key).latest (l ++ es)))
    (hno_def : ∀ i row, SlotSome mem s' i row →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hfin_prog : ∀ cs' i row inc,
      ActiveRowInc mem laws s' cs' (l ++ es) i row inc →
      row.send.fin = conn.Fin.Queued →
      RowReadyOrDeferred row ∨ row.send.una.val < row.send.max.val ∨
        row.incarnation.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ s'.clock.val + max 1000 row.rtt.rto.val) :
    (tcpHostForm config.receive_bytes key).Finished (l ++ es) := by
  exact (fun _ _ => prepare_none_finished_of_rel mem now w hRel hprep hRel' hpull hwake hw_max hrec)
    hno_def hfin_prog

/-- Once the native row walk returns no header, these are its quiet and
finished continuations from the actual post-prepare relation. -/
theorem prepare_none_continuations
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, after))
    (kept : TcpTopRel mem laws config key after (l ++ es) h)
    (timed : let r := tcpHostForm config.receive_bytes key
      OnTime r l es (r.clock l now) (r.clock l now)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
      ((∃ next, m.pull after now = ok (.Nothing, next)) →
        (∀ w : U64, m.LayerInst.wake after = ok w → r.clock l now < w.val →
          ¬ r.Due (l ++ es) (r.clock l now)) ∧
        ∀ w : U64, m.LayerInst.wake after = ok w → w.val = U64.max →
          r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)) := by
  refine ⟨TcpLayerTopTimersQuiet.prepare_none_onTime now rel run kept timed, ?_⟩
  rintro ⟨next, pull⟩
  exact ⟨fun _ _ _ => TcpLayerTopTimersQuiet.prepare_none_not_due l es now,
    fun w wake far recovers => prepare_none_finished_of_rel mem now w rel run kept pull wake far recovers⟩

#print axioms prepare_none_continuations

/-- The full prepare step for a scan of quiet slots and pending resets,
including exhaustion without a packet. -/
theorem prepare_mixed_quiet_reset_step
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (rows : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      (row.incarnation.timers.wake < seq.FAR → effNow s now < row.incarnation.timers.wake) ∧
      (row.owes = true → row.reset ≠ .None)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ o after es, m.LayerInst.prepare s now = ok (o, after) ∧
      Rel after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
            out'.length = hd.len.val ∧
            Rel after' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
          Rel after' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
          Rel after' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ next, m.pull after now = ok (.Nothing, next)) →
          (∀ w : U64, m.LayerInst.wake after = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake after = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))) := by
  intro m r Rel
  obtain ⟨result, after, es, run, kept, atNow, onTime, selected⟩ :=
    TcpLayerTopTimersProgressWrap.prepare_mixed_quiet_reset_rows mem now rel empty clear rows
  refine ⟨result, after, es, run, kept, atNow, ?_, ?_⟩
  · intro hd someHeader
    obtain ⟨limit, emit, unsent, deferred⟩ := selected hd someHeader
    exact ⟨limit, trivial, onTime, emit, unsent, deferred⟩
  · intro noHeader
    subst result
    exact prepare_none_continuations mem now rel run kept onTime

#print axioms prepare_none_finished_of_rel
#print axioms prepare_none_finished

end Main

section TimeWait

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

open TcpLayerTopTimersTickTake (TickRun backToListen raiseFlags stateClosed tick_row_for_take_spec)
open TcpLayerTopTimersProgress (offer_after_tick_of_row_tick offer_after_tick_clock_update
  offer_of_due offer_tail_not_owed_records)

/-- The native due offer closes the selected TIME-WAIT row, queues its report,
and preserves every other slot for the remaining prepare scan. -/
theorem offer_time_wait_due_records {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (present : SlotSome mem s i row)
    (wake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (expires : row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ (effNow s now).val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (effNow s now = seq.FAR ∧ row.incarnation.tw_at_far = true))) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ after events, Tcp.offer mem s i now = ok (none, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧ r.At t events ∧ OnTime r l events t t ∧
      after.reports_owed = true ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem { s with clock := effNow s now } after i ∧
      ∃ closed, SlotSome mem after i closed ∧ closed.state = .Closed ∧
        closed.reports.close = .Normal ∧ closed.reports.pending = true ∧
        closed.owes = false ∧ closed.timers.wake = seq.FAR := by
  dsimp only
  let eff := effNow s now
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨cs, reads, rows, before, due⟩ := rel.witness
  obtain ⟨count, counted, inside, read⟩ := present
  obtain ⟨observed, back, observedRead, mutable⟩ := laws.rows.1 s.rows i
  rw [read] at observedRead
  cases ok_inj observedRead
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  obtain ⟨sameCount, writeRead⟩ := laws.rows.2.1 s.rows i row back mutable row
  have sameRead (j : Usize) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row written.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
    rw [writeRead j]
    split
    · rename_i same
      simpa only [same] using read.symm
    · rfl
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := ⟨rfl, sameCount, sameRead⟩
  obtain ⟨writtenRel, writtenRows, writtenBefore, writtenDue⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records observed rel reads rows before due
  let clocked := TcpLayerTopTimersChosen.stepped written now
  obtain ⟨_, sameRows, clockEq, _, clockedRel, clockedReads, clockedRows, clockedBefore,
    clockedDue, atClock, onClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now writtenRel reads writtenRows writtenBefore writtenDue
  have clockedEq : clocked = { written with clock := eff } := by
    unfold clocked TcpLayerTopTimersChosen.stepped eff effNow
    change (if now > s.clock then { written with clock := now } else written) =
      { written with clock := if now > s.clock then now else s.clock }
    split <;> rfl
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = written.rows from sameRows, sameCount, sameRead i]
    exact ⟨count, counted, inside, read⟩
  obtain ⟨found, tickBack, tickRead, tickMutable⟩ := laws.rows.1 written.rows i
  rw [sameRead i, read] at tickRead
  cases ok_inj tickRead
  have tickWrite : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut clocked.rows i =
      ok (some row, tickBack) := by rwa [show clocked.rows = written.rows from sameRows]
  let bumped := if row.now.val < eff.val then eff else row.now
  let reports := { row.reports with close := conn.CloseReport.Normal, pending := true }
  let closed := TcpLayerTopCloseSpec.closedRow { row with now := bumped, reports := reports }
  have dueNative : TcpLayerTopCloseSpec.isTimeWaitDue row eff = true :=
    (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row eff).mpr
      ⟨expires.1, expires.2.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  have checked : conn.Conn.time_wait_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := bumped } eff = ok true := by
    rw [TcpLayerTopCloseSpec.time_wait_due_spec]
    exact congrArg ok dueNative
  have native : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff = ok closed :=
    TcpLayerTopCloseSpec.tick_time_wait_due_spec _ _ _ _ row eff checked
  have bumpedRun := (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row eff).trans native
  have tickSpec : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff closed := by
    unfold TickRun
    rw [ite_eq_left (Or.inl wake)]
    exact bumpedRun
  have noRelisten : backToListen row.state closed.state = false := by rw [expires.1]; rfl
  let ticked : Tcp M Bf Rn Rw Ow := raiseFlags closed { clocked with rows := tickBack (some closed) }
  have tickedRun : Tcp.tick_row_for_take mem clocked i eff = ok (stateClosed closed.state, ticked) := by
    rw [tick_row_for_take_spec mem clocked i eff row closed tickBack tickWrite tickSpec, noRelisten]
    rfl
  obtain ⟨tickEvents, tickRel, atTick, _, _, _, _, _, exactReads⟩ :=
    TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing clockedRel clockedReads clockedRows
      clockedBefore clockedDue (show clocked.clock = eff from clockEq) clockedSlot tickWrite bumpedRun expires
  obtain ⟨cs', tickReads, tickRows, tickBefore, tickDue, _, onTick⟩ := exactReads
  have tickRel' : TcpTopRel mem laws config key ticked ((l ++ clockEvents) ++ tickEvents) h := tickRel
  obtain ⟨tickCount, tickReadRow⟩ := laws.rows.2.1 clocked.rows i row tickBack tickWrite closed
  have tickSlot : SlotSome mem ticked i closed := by
    refine ⟨count, ?_, inside, ?_⟩
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.count (tickBack (some closed)) = ok count
      rw [tickCount, show clocked.rows = written.rows from sameRows, sameCount, counted]
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (tickBack (some closed)) i = ok (some closed)
      rw [tickReadRow i]
      simp
  obtain ⟨actual, planBack, actualRead, planWrite⟩ := laws.rows.1 ticked.rows i
  have readClosed : mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i = ok (some closed) := by
    obtain ⟨_, _, _, read⟩ := tickSlot
    exact read
  rw [readClosed] at actualRead
  cases ok_inj actualRead
  have quiet : closed.owes = false := by
    change (match row.reset with | .None => false | .Owed .. => true) = false
    rw [rows.live_no_reset i row ⟨count, counted, inside, read⟩ (by rw [expires.1]; intro contradiction; cases contradiction)]
  obtain ⟨tail, update, finalRel, _, _, _, _, _, _⟩ :=
    offer_tail_not_owed_records mem now tickRel' tickReads tickRows tickBefore tickDue tickSlot planWrite quiet
  have finalSlot := (TcpLayerTopTimersTickFrame.slot_cases update tickSlot i closed).2
    (Or.inl ⟨rfl, rfl⟩)
  have offer := (offer_of_due mem now mutable wake).trans
    ((offer_after_tick_of_row_tick mem laws.rows tickMutable wake ready native
      (by simpa only [clockedEq] using tickedRun) planWrite).trans tail)
  have cap : eff.val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  rw [cap] at atTick onTick
  refine ⟨_, clockEvents ++ tickEvents, offer, ?_, ?_, ?_, ?_, ?_,
    closed, finalSlot, rfl, rfl, rfl, quiet, by unfold closed TcpLayerTopCloseSpec.closedRow conn.Timers.NONE; rfl⟩
  · simpa only [List.append_assoc] using finalRel
  · intro ev member
    exact (List.mem_append.1 member).elim (atClock ev) (atTick ev)
  · intro recoverable
    simpa only [List.append_assoc] using onTick (onClock recoverable)
  · change closed.reports.pending || clocked.reports_owed = true
    rfl
  · refine ⟨update.clock.trans clockEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?count, ?other⟩
    case count =>
      exact update.count.trans (tickCount.trans
        (by rw [show clocked.rows = written.rows from sameRows]; exact sameCount))
    case other =>
      intro j other
      refine (update.other j other).trans ?_
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (tickBack (some closed)) j = _
      rw [tickReadRow j, ite_eq_right other, show clocked.rows = written.rows from sameRows]
      exact sameRead j
    all_goals simp [ticked, raiseFlags, clockedEq, written]

#print axioms offer_time_wait_due_records

end TimeWait

section PrepareTimeWait

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The native scan can finish without a header while closing due
TIME-WAIT rows among quiet slots and preserving every queued report. -/
theorem prepare_quiet_and_time_wait_due
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (readyRows : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      ((row.timers.wake < seq.FAR → effNow s now < row.timers.wake) ∧ row.owes = false) ∨
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧ row.state = .TimeWait ∧
        ((row.timers.time_wait.val ≤ (effNow s now).val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
          (effNow s now = seq.FAR ∧ row.incarnation.tw_at_far = true))) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ after es, m.LayerInst.prepare s now = ok (none, after) ∧
      TcpTopRel mem laws config key after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) := by
  intro m r
  let t := r.clock l now
  let Allowed (row : conn.Conn Bf Rn) : Prop :=
    ((row.timers.wake < seq.FAR → effNow s now < row.timers.wake) ∧ row.owes = false) ∨
    (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) ∧
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧ row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ (effNow s now).val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (effNow s now = seq.FAR ∧ row.incarnation.tw_at_far = true))
  let Ready (len : Option Usize) (current : Tcp M Bf Rn Rw Ow) : Prop :=
    len = none ∧ ∃ prior, TcpTopRel mem laws config key current (l ++ prior) h ∧
      r.At t prior ∧ OnTime r l prior t t ∧ effNow current now = effNow s now ∧
      ∀ i row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row current.rows i = ok (some row) →
        Allowed row
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have initial : Ready none s := by
    refine ⟨rfl, [], by simpa only [List.append_nil] using rel, ?_, ?_, rfl, readyRows⟩
    · intro _ impossible
      cases impossible
    · intro recoverable
      simpa only [List.append_nil] using recoverable
  have visit (current : Tcp M Bf Rn Rw Ow) (i : Usize)
      (invariant : Ready none current) (inside : i < count) :
      ∃ length next, Tcp.offer mem current i now = ok (length, next) ∧ Ready length next := by
    have keep := invariant
    obtain ⟨_, prior, currentRel, priorAt, priorTime, eff, allowed⟩ := invariant
    obtain ⟨cs, reads, currentRows, notBefore, due⟩ := currentRel.witness
    obtain ⟨currentCount, currentCounted, _⟩ := currentRows.count_ok
    obtain ⟨found, back, read, write⟩ := laws.rows.1 current.rows i
    cases found with
    | none =>
      refine ⟨none, current, ?_, keep⟩
      unfold Tcp.offer
      rw [write, bind_ok, uncurry_apply_pair, laws.rows.2.2.2 current.rows i back write]
    | some row =>
      have bound : i < currentCount := by
        change i.val < currentCount.val
        by_contra outside
        have absent := laws.rows.2.2.1 current.rows currentCount i currentCounted (by omega)
        rw [read] at absent
        cases ok_inj absent
      have present : SlotSome mem current i row := ⟨currentCount, currentCounted, bound, read⟩
      rcases allowed i row read with ⟨future, quiet⟩ | ⟨wake, notDeferred, expires⟩
      · obtain ⟨tail, update, kept, _, _, _, _, _, _⟩ :=
          TcpLayerTopTimersProgress.offer_tail_not_owed_records mem now currentRel reads currentRows
            notBefore due present write quiet
        have offer := (TcpLayerTopTimersProgress.offer_of_not_due mem now write
          (by rw [eff]; exact future)).trans tail
        refine ⟨none, _, offer, rfl, prior, kept, priorAt, priorTime, ?_, ?_⟩
        · exact eff
        · intro j another readAfter
          apply allowed j another
          by_cases same : j = i
          · subst j
            exact read.trans (update.at_row.symm.trans readAfter)
          · exact (update.other j same).symm.trans readAfter
      · have sameTime : r.clock (l ++ prior) now = t := by
          rw [← TcpLayerTopTimersReset.effNow_eq_clock now currentRel.clock_inv, eff]
          exact TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
        obtain ⟨next, events, offer, kept, timed, onTime, _, frame, closed, slot, _, _, _, quiet, far⟩ :=
          offer_time_wait_due_records now currentRel present
            (by rw [eff]; exact wake) notDeferred (by rw [eff]; exact expires)
        have nextEff : effNow next now = effNow s now := by
          apply UScalar.eq_of_val_eq
          have clock : next.clock = effNow current now := frame.clock
          rw [effNow_val, clock, eff, effNow_val]
          omega
        refine ⟨none, next, offer, rfl, prior ++ events, ?_, ?_, ?_, nextEff, ?_⟩
        · simpa only [List.append_assoc] using kept
        · intro event member
          rw [sameTime] at timed
          exact (List.mem_append.1 member).elim (priorAt event) (timed event)
        · intro recoverable
          rw [sameTime] at onTime
          simpa only [List.append_assoc] using onTime (priorTime recoverable)
        · intro j another readAfter
          by_cases same : j = i
          · subst j
            obtain ⟨_, _, _, closedRead⟩ := slot
            obtain rfl := Option.some.inj (ok_inj (closedRead.symm.trans readAfter))
            exact Or.inl ⟨fun finite => ((lt_irrefl seq.FAR) (by simpa only [far] using finite)).elim,
              quiet⟩
          · exact allowed j another ((frame.other j same).symm.trans readAfter)
  obtain ⟨length, scanned, chosen, noHeader, es, kept, timed, onTime, _, _⟩ :=
    TcpLayerTopTimersProgressWrap.choose_len_of_row_offers_when_empty mem s now count counted
      empty clear Ready initial visit
  subst length
  let after : Tcp M Bf Rn Rw Ow := { scanned with prepared := .Nothing }
  have run : m.LayerInst.prepare s now = ok (none, after) := by
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [chosen, bind_ok]
    rfl
  obtain ⟨cs, reads, finalRows, notBefore, due⟩ := kept.witness
  have finalKept : TcpTopRel mem laws config key after (l ++ es) h :=
    { kept := kept.kept
      clock_inv := { kept.clock_inv with }
      host_queue := { kept.host_queue with }
      witness := ⟨cs, reads, { finalRows with }, { notBefore with }, { due with }⟩
      no_wire_close := kept.no_wire_close
      open_first := kept.open_first }
  exact ⟨after, es, run, finalKept, timed, onTime⟩

#print axioms prepare_quiet_and_time_wait_due

end PrepareTimeWait

end TcpLayerTopTimersFinished
