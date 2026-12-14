import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerTopTimersWake (Hot planOf MinIn NearWork earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing pull_nothing_no_pending)
open TcpLayerTopTimersWakeStep (isDefRow HotNonDefIn NonDefLeIn earliest_deferred_spec
  earliest_deferred_loop_spec dwalkEnd)
open TcpLayerHostWalks (walk dwalk)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersQuiet (prepare_none_quiet)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersFinished

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RfcHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 4: `prepare_none_finished` (`wake = U64.max → Finished`)

Proves the 3rd and final obligation of `Phase4Timers.prepare_step`'s `o = none` branch:
given `prepare s now = ok (none, s')`, `pull s' now = ok (.Nothing, s'')`,
`wake s' = ok w` with `w.val = U64.max`, `TcpTopRel` at `s'` and `l ++ es`, and
`Recoverable (l ++ es) (latest (l ++ es))`, proves `(tcpHostForm ...).Finished (l ++ es)`.

Deferred rows are excluded by the actual FAR wake. Queued FIN progress comes
from the same chosen post-state incarnation histories and their `DueInv`.
-/

/-! ## 1. Pure RFC Endpoint / Trace Helpers -/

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

theorem twAnchor_le_of_all_le (a : Agreed) (p : List Event) (T : Nat)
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

theorem sndState_init_of_ourSyns_empty (a : Agreed) (p : List Event)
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

theorem earliestOutstanding_of_outstanding (a : Agreed) (p : List Event) (y : UInt32)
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

theorem ourFinSeq_none_of_no_syns_valid {Secret : Type} {cfgOf : Secret → LocalConfig}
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

theorem listen_no_closeCall {cookie : Bool}{M : Type} {a : Agreed} {tr : List (Entry M)}
    {reopened : Bool} {cfg : EndpointConfig}
    (hlist : listening tr = true)
    (hnot_end : ended (proj tr) = false)
    (huser : UserCallsStateOk a tr reopened)
    (hclose : CloseCallOk a tr reopened)
    (hno_obl : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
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

theorem activeOpen_no_syn_implies_phase_start {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    (hshape : ShapeOk tr)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr))
    (huser : UserCallsStateOk a tr reopened)
    (hnot_end : ended (proj tr) = false)
    (hnot_awaiting_rst : awaitingRstClose (proj tr) = false)
    (hnot_pending_abort : pendingAbort a (proj tr) = false)
    (hno_owed : owedReplies a (proj tr) = [])
    {i t : Nat} {l : Option AddressesRoutes.Address} {r : Option (List Nat)}
    (hi : tr[i]? = some (.user t (.openActive l false r)))
    (hph_i : phase a (proj (tr.take i)) = .start)
    (hno_syn : ∀ j x m, i < j → tr[j]? = some (.sent x m) → x.seg.isSyn = false) :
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
  have prefixEmpty := (no_syns_of_phase_start a _ hph_i).2
  have openPrefix : proj (tr.take (i + 1)) = proj (tr.take i) := by
    rw [List.take_add_one, hi, proj_append]
    exact List.append_nil _
  have suffixEmpty : ourSyns (proj (tr.drop (i + 1))) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro segment found
    unfold ourSyns txs proj at found
    obtain ⟨sent, syn⟩ := List.mem_filter.mp found
    obtain ⟨tx, txMem, rfl⟩ := List.mem_map.mp sent
    obtain ⟨ev, evMem, evTx⟩ := List.mem_filterMap.mp txMem
    cases ev with
    | sent wireTx =>
      have same : wireTx = tx := Option.some.inj evTx
      subst wireTx
      obtain ⟨entry, entryMem, projected⟩ := List.mem_filterMap.mp evMem
      cases entry with
      | sent original more =>
        have same : original = tx := Event.sent.inj (Option.some.inj projected)
        subst original
        obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp entryMem
        rw [List.getElem?_drop] at atJ
        rw [hno_syn _ tx more (by omega) atJ] at syn
        cases syn
      | wire event =>
        have same : event = .sent tx := Option.some.inj projected
        subst event
        exact hshape _ (List.mem_of_mem_drop entryMem)
      | user _ call => cases call <;> simp [Entry.event?] at projected
      | _ => simp [Entry.event?] at projected
    | _ => cases evTx
  have noSyns : (ourSyns (proj tr)).isEmpty = true := by
    rw [← List.take_append_drop (i + 1) tr, proj_append, openPrefix]
    unfold ourSyns txs at prefixEmpty suffixEmpty ⊢
    rw [List.filterMap_append, List.map_append, List.filter_append, suffixEmpty, List.append_nil]
    exact prefixEmpty
  have preIss := TcpProtoSpec.SendStream.noIss_inv (proj tr)
    hvalid.2.2.2.2.2.2.2.2.2.2 (by rw [sndState_init_of_ourSyns_empty a _ noSyns]; rfl)
  have noPeer : (peerSyn (proj tr)).isNone = true := by
    cases peer : peerSyn (proj tr) with
    | none => rfl
    | some x =>
      have seen : (peerSyn (proj tr)).isSome = true := by rw [peer]; rfl
      rcases preIss.synAck seen with ended | awaiting | abort | owed
      · rw [hnot_end] at ended; cases ended
      · rw [hnot_awaiting_rst] at awaiting; cases awaiting
      · rw [hnot_pending_abort] at abort; cases abort
      · rw [hno_owed] at owed; cases owed
  have hlist_all := hlist_false tr.length hilt (le_refl _)
  rw [List.take_length] at hlist_all
  exact ⟨phase_start_of_no_syns a (proj tr) noPeer noSyns, hlist_all⟩

end RfcHelpers

section WakeFar

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## 2. Host `wake = seq.FAR` Extraction -/

theorem u64_max_eq_far : U64.max = seq.FAR.val := by
  rw [seq.FAR_val]; simp [U64.max, UScalar.max, U64.numBits]

/-- A row with nothing to do: every timer at `FAR`, no reset owed, nothing
ready, and (past `FAR / 2`) no near work. What `wake = FAR` says of each row. -/
structure FarRow {Bf Rn : Type} (clock : U64) (row : conn.Conn Bf Rn) : Prop where
  wake : row.incarnation.timers.wake = seq.FAR
  retransmit : row.incarnation.timers.retransmit = seq.FAR
  ack : row.incarnation.timers.ack = seq.FAR
  time_wait : row.incarnation.timers.time_wait = seq.FAR
  persist : row.incarnation.timers.persist = seq.FAR
  idle : row.incarnation.timers.idle = seq.FAR
  no_reset : row.reset = conn.Reset.None
  not_ready : row.incarnation.state ≠ .Closed → ¬ RowReadyOrDeferred row
  no_near : seq.FAR.val / 2 ≤ clock.val → ¬ NearWork row

theorem wake_far_facts
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    {cs' : Nat → List (Inc Msg)} (now w : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
    (hNB' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es))
    (hDue' : DueInv deviceMtu mem laws s' cs' (l ++ es))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_max : w.val = U64.max)
    (hno_def : ∀ i row, SlotSome mem s' i row →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    s'.owed_len = 0#usize ∧
    (∀ i row, SlotSome mem s' i row → FarRow s'.clock row) := by
  have hw_eq : w = seq.FAR := UScalar.eq_of_val_eq (hw_max.trans u64_max_eq_far)
  subst hw_eq
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
  obtain ⟨_, hcnt', _, hnone⟩ := choose_len_facts mem laws.rows s s' now none count hcnt
    hRel.clock_inv.clock_lt_far hcl
  obtain ⟨_, howed0', hdef_clk', _, _⟩ := hnone rfl
  -- A host still holding its head reply at this time wakes at `FAR - 1` (or sooner), never at FAR.
  have howed0 : s'.owed_len = 0#usize := by
    rcases howed0' with h0 | ⟨hpos, hm, _⟩
    · exact h0
    · exfalso
      have hdm : s'.deferred_mask ≠ 0#u8 := fun h0 => hm (by rw [h0]; rewrite [DEFERRED_OWED_eq]; decide)
      obtain ⟨_, hda⟩ := hdef_clk' hdm
      have hwake' := hwake
      change Tcp.earliest mem s' = ok seq.FAR at hwake'
      simp only [TcpEffect.Tcp.earliest_eq] at hwake'
      have how_f : ((s'.owed_len > 0#usize) && ((s'.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = false := by
        simp [hm]
      have hdm_b : (s'.deferred_mask != 0#u8) = true := bne_iff_ne.mpr hdm
      simp only [lift, bind_ok, how_f, Bool.false_eq_true, ↓reduceIte, hdm_b] at hwake'
      simp only [TcpEffect.Tcp.earliest_deferred_eq] at hwake'
      have hclk_ne_f : (s'.clock != s'.deferred_at) = false := by
        rw [hda]; exact bne_self_eq_false _
      simp only [hclk_ne_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hwake'
      obtain ⟨far1, hfar1, hfar1v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
        (by rw [seq.FAR_val]; decide))
      have hfar1v' : far1.val = seq.FAR.val - 1 := by simp at hfar1v; exact hfar1v.1
      rw [hfar1, bind_ok] at hwake'
      obtain ⟨floor, _, hwake'⟩ := bind_ok_inv hwake'
      rw [(owedLaw laws).as_ref s'.owed, bind_ok, hcnt', bind_ok] at hwake'
      change dwalk mem s' far1 ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor
        (decide (s'.owed_len < Slice.len ((owedLaw laws).view s'.owed))) count seq.FAR 0#usize =
          ok seq.FAR at hwake'
      have hplan0 : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some row) →
          ∃ p, planOf mem row = ok p :=
        fun j row hj hrow => planOf_total mem laws config key hRows' ⟨count, hcnt', hj, hrow⟩
      rcases earliest_deferred_loop_spec mem laws.rows s' far1
          ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor
          (decide (s'.owed_len < Slice.len ((owedLaw laws).view s'.owed))) count.val count 0#usize seq.FAR
          (by simp) (fun j' r' _ hj' hr' => hplan0 j' r' hj' hr') with ⟨_, h0⟩ | ⟨_, m0, _, _, hend⟩
      · rw [h0] at hwake'
        have h0eq : (0#u64).val = seq.FAR.val := congrArg UScalar.val (ok_inj hwake')
        have h0v : (0#u64).val = 0 := rfl
        rw [seq.FAR_val] at h0eq; omega
      · rw [hend] at hwake'
        unfold dwalkEnd TcpLayerTopTimersWake.walkEnd at hwake'
        by_cases ho : ((s'.owed_len > 0#usize) && (m0 = seq.FAR)) = true
        · simp only [ho, ↓reduceIte] at hwake'
          have hv := congrArg UScalar.val (ok_inj hwake')
          have := seq.FAR_val
          omega
        · have hm0 : m0 ≠ seq.FAR := fun he => ho (by
            have hp : s'.owed_len > 0#usize := hpos
            simp [he, hp])
          have ho_f : ((s'.owed_len > 0#usize) && (m0 = seq.FAR)) = false := by simpa using ho
          simp only [ho_f, Bool.false_eq_true, ↓reduceIte, hm0, Bool.false_and, Bool.and_false,
            decide_false, false_and] at hwake'
          exact hm0 (ok_inj hwake')
  have hplan_all : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p :=
    fun j row hj hrow => planOf_total mem laws config key hRows' ⟨count, hcnt', hj, hrow⟩
  have hwalk_facts :
      ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some row) →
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
        rw [seq.FAR_val] at h0eq; omega
      · rw [hend] at hwake
        have hm_far : m = seq.FAR := by
          by_contra hm_ne
          unfold TcpLayerTopTimersWake.walkEnd at hwake
          simp only [hm_ne, Bool.false_and, ↓reduceIte] at hwake
          exact hm_ne (ok_inj hwake)
        have hnear_no : seq.FAR.val / 2 ≤ s'.clock.val →
            ∀ j row, j.val < count.val →
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some row) →
              ¬ NearWork row := by
          intro hhalf j row hj hr hnw
          unfold TcpLayerTopTimersWake.walkEnd at hwake
          simp only [hm_far, hhalf, and_self, ↓reduceIte] at hwake
          simp only [TcpEffect.Tcp.earliest_near_max_eq] at hwake
          rw [hcnt', bind_ok] at hwake
          obtain ⟨w1, hw1, h1, _⟩ := near_max_loop_spec mem laws.rows s'.rows count.val count 0#usize (by simp)
          rw [hw1] at hwake
          have hw1_eq := ok_inj hwake
          have hv := h1 ⟨j, row, Nat.zero_le _, hj, hr, hnw⟩
          rw [hw1_eq] at hv; rw [seq.FAR_val] at hv; omega
        intro j row hj hr
        refine ⟨?_, ?_, fun hhalf => hnear_no hhalf j row hj hr⟩
        · have hle := hmin.2.1 j row (Nat.zero_le _) hj hr
          rw [hm_far] at hle
          have hle2 : row.incarnation.timers.wake.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
          exact UScalar.eq_of_val_eq (by omega)
        · intro p hp hhot
          exact hnohot ⟨j, row, p, Nat.zero_le _, hj, hr, hp, hhot⟩
    · have hdm_b : (s'.deferred_mask != 0#u8) = true := bne_iff_ne.mpr hdm
      simp only [TcpEffect.Tcp.earliest_eq] at hwake
      have how_f : ((s'.owed_len > 0#usize) && ((s'.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = false := by
        simp [howed0]
      simp only [lift, bind_ok, how_f, Bool.false_eq_true, ↓reduceIte, hdm_b] at hwake
      obtain ⟨w1, hw1, hspec⟩ := earliest_deferred_spec mem laws.rows s' count hcnt' hplan_all
        _ ((owedLaw laws).as_ref s'.owed)
      rw [hw1] at hwake; obtain rfl := ok_inj hwake
      rcases hspec with h0 | ⟨_, hnohot, m, hnd, hwm, _⟩
      · have h0eq : seq.FAR.val = (0#u64).val := congrArg UScalar.val h0
        have h0v : (0#u64).val = 0 := rfl
        rw [seq.FAR_val] at h0eq; omega
      · have hm_far : m = seq.FAR := by
          by_contra hm_ne
          exact hm_ne (hwm hm_ne).symm
        have hnear_no : seq.FAR.val / 2 ≤ s'.clock.val →
            ∀ j row, j.val < count.val →
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some row) →
              ¬ NearWork row := by
          intro hhalf j row hj hr hnw
          simp only [TcpEffect.Tcp.earliest_deferred_eq] at hw1
          have hclk_ne_f : (s'.clock != s'.deferred_at) = false := by
            rw [(hdef_clk' hdm).2]; exact bne_self_eq_false _
          simp only [hclk_ne_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hw1
          obtain ⟨far1, hfar1, _⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
            (by rw [seq.FAR_val]; decide))
          rw [hfar1, bind_ok] at hw1
          obtain ⟨floor, _, hw1⟩ := bind_ok_inv hw1
          rw [(owedLaw laws).as_ref s'.owed, bind_ok, hcnt', bind_ok] at hw1
          change dwalk mem s' far1 ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor (decide (s'.owed_len < Slice.len ((owedLaw laws).view s'.owed))) count seq.FAR 0#usize =
            ok seq.FAR at hw1
          rcases earliest_deferred_loop_spec mem laws.rows s' far1
              ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor (decide (s'.owed_len < Slice.len ((owedLaw laws).view s'.owed))) count.val count 0#usize seq.FAR
              (by simp) (fun j' r' _ hj' hr' => hplan_all j' r' hj' hr') with ⟨_, h0⟩ | ⟨_, m0, _, _, hend⟩
          · rw [h0] at hw1
            have h0eq : (0#u64).val = seq.FAR.val := congrArg UScalar.val (ok_inj hw1)
            have h0v : (0#u64).val = 0 := rfl
            rw [seq.FAR_val] at h0eq; omega
          · rw [hend] at hw1
            unfold dwalkEnd TcpLayerTopTimersWake.walkEnd at hw1
            have ho_f : ((s'.owed_len > 0#usize) && (m0 = seq.FAR)) = false := by simp [howed0]
            simp only [ho_f, Bool.false_eq_true, ↓reduceIte] at hw1
            by_cases hm0 : m0 = seq.FAR
            · simp only [hm0, hhalf, and_self, ↓reduceIte] at hw1
              simp only [TcpEffect.Tcp.earliest_near_max_eq] at hw1
              rw [hcnt', bind_ok] at hw1
              obtain ⟨w2, hw2, h1, _⟩ := near_max_loop_spec mem laws.rows s'.rows count.val count 0#usize (by simp)
              rw [hw2] at hw1
              have hw2_eq := ok_inj hw1
              have hv := h1 ⟨j, row, Nat.zero_le _, hj, hr, hnw⟩
              rw [hw2_eq] at hv; rw [seq.FAR_val] at hv; omega
            · simp only [hm0, Bool.false_and, ↓reduceIte] at hw1
              exact hm0 (ok_inj hw1)
        intro j row hj hr
        have hnd_row : ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row :=
          fun hd => hd.2 (hno_def j row ⟨count, hcnt', hj, hr⟩)
        refine ⟨?_, ?_, fun hhalf => hnear_no hhalf j row hj hr⟩
        · have hle := hnd.2 j row (Nat.zero_le _) hj hr hnd_row
          rw [hm_far] at hle
          have hle2 : row.incarnation.timers.wake.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
          exact UScalar.eq_of_val_eq (by omega)
        · intro p hp hhot
          have q := prepare_none_quiet mem now hRel hprep j row ⟨count, hcnt', hj, hr⟩ hnd_row
          have howes := hhot.1
          rcases q.1 with hq1 | ⟨_, _, hpos', _⟩
          · rw [hq1] at howes
            exact Bool.false_ne_true howes
          · simp [howed0] at hpos'
  refine ⟨howed0, fun i row hslot => ?_⟩
  obtain ⟨n, hn, hilt, hrow⟩ := hslot
  rw [hcnt'] at hn; obtain rfl := ok_inj hn
  obtain ⟨hwake_row, hno_hot, hno_near⟩ := hwalk_facts i row hilt hrow
  have hweq := hNB'.timers_wake_eq i row ⟨count, hcnt', hilt, hrow⟩
  change row.incarnation.timers.wake.val = min row.incarnation.timers.retransmit.val
    (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val
      (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))) at hweq
  rw [hwake_row] at hweq
  have hle_far : ∀ x : U64, x.val ≤ seq.FAR.val := fun x => by rw [seq.FAR_val]; scalar_tac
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
    · rcases hq.1 with hq1 | ⟨_, _, hpos', _⟩
      · rw [hq1] at how; cases how
      · simp [howed0] at hpos'
    · exact hdef (hno_def i row ⟨count, hcnt', hilt, hrow⟩)
  exact
    { wake := hwake_row, retransmit := hret_far, ack := hack_far, time_wait := htw_far,
      persist := hpers_far, idle := hidle_far, no_reset := hrst_none, not_ready := hnot_ready,
      no_near := hno_near }

end WakeFar

section Main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## 3. Main Theorem: `prepare_none_finished` -/

theorem incLive_of_forall {P : Inc Msg → Prop} {cs : List (Inc Msg)}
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

theorem getLast?_of_not_ended {xs : List (Inc Msg)} {c : Inc Msg}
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

end Main
end TcpLayerTopTimersFinished
