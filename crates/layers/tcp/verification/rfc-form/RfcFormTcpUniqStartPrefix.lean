import RfcFormTcpUniqAcks

/-! # Listener start prefixes and reopen SYNs across `RecReads` -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## Part (a): Protocol boundary alignment across `RecReads` -/

/-- Protocol events contributed by one incarnation's own events. -/
def pevs {Message : Type} (c : Inc Message) : List Event := proj (entries c.own)

theorem proto_eq_carried_append_pevs {Message : Type} (c : Inc Message) :
    c.proto = proj (entries c.carried) ++ pevs c := by
  unfold Conn.proto Conn.log pevs
  rw [entries_append, proj_append]

theorem proj_entries_flatten {Message : Type} (cs : List (Inc Message)) :
    proj (entries ((cs.map fun c => c.own).flatten)) = (cs.map pevs).flatten := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, entries_append, proj_append, ih]
    rfl

/-- In a valid trace, no prefix strictly shorter than `tr` can have `ended = true`. -/
theorem ended_prefix_false {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {p q : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (p ++ q)) (hq : q ≠ []) :
    ended p = false := by
  cases q with
  | nil => exact absurd rfl hq
  | cons e rest =>
    have hget : (p ++ e :: rest)[p.length]? = some e := by simp
    have hmem := mem_withPrefix_of_getElem? (p ++ e :: rest) hget
    have hev := hv.2.2.2.2.2.2.2.2.2.2 ((p ++ e :: rest).take p.length, e) hmem
    have htk : (p ++ e :: rest).take p.length = p := by simp
    rw [htk] at hev
    exact hev.2.1

private theorem getLast_getD_le (n : Nat) (p : Nat → Bool) :
    ((List.range (n + 1)).filter p).getLast?.getD 0 ≤ n := by
  rcases hgl : ((List.range (n + 1)).filter p).getLast? with _ | k
  · simp
  · have hk := List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1
    simp only [Option.getD_some]
    omega

theorem ended_of_mem_init_linked {M : Type} {b : Option (Conn M)} :
    ∀ (init : List (Inc M)) (last : Inc M),
      Linked b ((init ++ [last]).map Inc.toConn) →
      ∀ d ∈ init, ended d.proto = true
  | [], _, _, _, hd => by cases hd
  | a :: rest, last, hlk, d, hd => by
    simp only [List.cons_append, List.map_cons] at hlk
    rcases List.mem_cons.mp hd with rfl | hr
    · cases rest with
      | nil => simp [Linked, Follows] at hlk; exact hlk.1
      | cons b2 rest2 => simp [Linked, Follows] at hlk; exact hlk.1
    · cases rest with
      | nil => cases hr
      | cons b2 rest2 =>
        simp only [List.cons_append, List.map_cons, Linked] at hlk
        exact ended_of_mem_init_linked (b2 :: rest2) last hlk.2 d hr

theorem startPrefix_length_le {M : Type} (a : Agreed) (l : List (Ev M)) :
    (startPrefix a l).length ≤ l.length := by
  unfold startPrefix
  simp

/-- The listener carries events drawn from the preceding log. -/
theorem mem_of_mem_listenCarried {M : Type} {a : Agreed} {l : List (Ev M)} {e : Ev M}
    (member : e ∈ listenCarried a l) : e ∈ l := by
  rw [listenCarried_eq] at member
  rcases List.mem_append.mp member with inPrefix | settings
  · rw [List.prefix_iff_eq_take.mp (startPrefix_prefix a l)] at inPrefix
    exact List.mem_of_mem_take inPrefix
  · exact List.mem_of_mem_drop (List.mem_filter.mp settings).1

theorem mem_entries_listenCarried {M : Type} {a : Agreed} {l : List (Ev M)} {e : Entry M}
    (member : e ∈ entries (listenCarried a l)) : e ∈ entries l :=
  entries_subset (fun _ => mem_of_mem_listenCarried) member

/-- A log still in the start phase is its own listener prefix. -/
theorem startPrefix_of_phase_start {M : Type} (a : Agreed) (l : List (Ev M))
    (starting : phase a (proj (entries l)) = .start) : startPrefix a l = l := by
  unfold startPrefix
  rw [List.range_succ, List.filter_append]
  simp [starting]

/-- An event after which the log is no longer in `Phase.start` does not move
the LISTEN prefix. -/
theorem startPrefix_snoc {M : Type} (a : Agreed) (l : List (Ev M)) (e : Ev M)
    (hph : phase a (proj (entries (l ++ [e]))) ≠ .start) :
    startPrefix a (l ++ [e]) = startPrefix a l := by
  unfold startPrefix
  have hlen : (l ++ [e]).length + 1 = (l.length + 1) + 1 := by simp
  have hfilt : (List.range ((l ++ [e]).length + 1)).filter
        (fun n => phase a (proj (entries ((l ++ [e]).take n))) == .start) =
      (List.range (l.length + 1)).filter
        (fun n => phase a (proj (entries (l.take n))) == .start) := by
    rw [hlen, List.range_succ, List.filter_append]
    have htk : (l ++ [e]).take (l.length + 1) = l ++ [e] :=
      List.take_of_length_le (by simp)
    have hlast : [l.length + 1].filter
        (fun n => phase a (proj (entries ((l ++ [e]).take n))) == .start) = [] := by
      simp [List.filter_cons, htk, beq_iff_eq, hph]
    rw [hlast, List.append_nil]
    apply List.filter_congr
    intro n hn
    have hle : n ≤ l.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
    rw [List.take_append_of_le_length hle]
  rw [hfilt]
  exact List.take_append_of_le_length (getLast_getD_le _ _)

/-- `startPrefix` projected to protocol events depends only on `proj (entries l)` (and
in fact on `ProtoRel`), because `phase _ p == .start` is prefix-closed and
independent of `Agreed`. -/
def isStartPhase (p : List Event) : Bool :=
  (peerSyn p).isNone && (ourSyns p).isEmpty

theorem phase_eq_start_iff (a : Agreed) (p : List Event) :
    (phase a p == .start) = isStartPhase p := by
  unfold phase isStartPhase established
  cases hps : peerSyn p with
  | none =>
    simp only [Option.isSome_none, Option.isNone_none, Bool.true_and, Bool.false_and,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases ourSyns p <;> rfl
  | some _ =>
    simp only [Option.isSome_some, Option.isNone_some, Bool.false_and]
    split <;> rfl

theorem isStartPhase_prefix {p q : List Event} (h : isStartPhase (p ++ q) = true) :
    isStartPhase p = true := by
  unfold isStartPhase at h ⊢
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · cases hps : peerSyn p with
    | none => rfl
    | some _ =>
      have := peerSyn_isSome_mono p q (by simp [hps])
      rw [h.1] at this; simp at this
  · rw [ourSyns_append, List.append_eq_nil_iff] at h
    exact h.2.1

theorem startPrefix_proj_eq_takeWhile {Message : Type} (a : Agreed) (l : List (Ev Message)) :
    proj (entries (startPrefix a l)) =
      (proj (entries l)).takeWhile (fun e => match e with
        | .received r => !(r.seg.isSyn && r.d.action == .process)
        | .sent t => !t.seg.isSyn
        | _ => true) := by
  -- Helper: `isStartPhase p = true` iff every element of `p` satisfies the predicate `ok`.
  let ok : Event → Bool := fun e => match e with
    | .received r => !(r.seg.isSyn && r.d.action == .process)
    | .sent t => !t.seg.isSyn
    | _ => true
  have hiff : ∀ p : List Event, isStartPhase p = true ↔ ∀ e ∈ p, ok e = true := by
    intro p
    induction p with
    | nil => simp [isStartPhase, peerSyn, rxs, ourSyns, txs]
    | cons x rest ih =>
      constructor
      · intro h e he
        have h1 : isStartPhase [x] = true := isStartPhase_prefix (p := [x]) (q := rest) h
        have h2 : isStartPhase rest = true := by
          unfold isStartPhase at h ⊢
          simp only [Bool.and_eq_true] at h ⊢
          constructor
          · cases x with
            | received r =>
              simp only [peerSyn, rxs, List.filterMap_cons, Event.rx?, List.find?_cons] at h
              split at h
              · simp at h
              · exact h.1
            | _ => simpa [peerSyn, rxs, Event.rx?] using h.1
          · cases x with
            | sent t =>
              simp only [ourSyns, txs, List.filterMap_cons, Event.tx?, List.map_cons,
                List.filter_cons] at h
              split at h
              · simp at h
              · exact h.2
            | _ => simpa [ourSyns, txs, Event.tx?] using h.2
        rcases List.mem_cons.mp he with rfl | hr
        · cases e with
          | received r =>
            simp only [isStartPhase, peerSyn, rxs, List.filterMap_cons, List.filterMap_nil,
              Event.rx?, List.find?_cons, List.find?_nil, ourSyns, txs, List.map_nil,
              List.filter_nil, List.isEmpty_nil, Bool.and_true] at h1
            dsimp only [ok]
            cases hb : (r.seg.isSyn && r.d.action == .process) <;> simp_all
          | sent t =>
            simp only [isStartPhase, peerSyn, rxs, List.filterMap_cons, List.filterMap_nil,
              Event.rx?, List.find?_nil, Option.isNone_none, Bool.true_and, ourSyns, txs,
              Event.tx?, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil] at h1
            dsimp only [ok]
            cases hb : t.seg.isSyn <;> simp_all
          | _ => rfl
        · exact (ih.mp h2) e hr
      · intro hall
        have hx : ok x = true := hall x List.mem_cons_self
        have hrest : isStartPhase rest = true := ih.mpr (fun e he => hall e (List.mem_cons_of_mem _ he))
        unfold isStartPhase at hrest ⊢
        simp only [Bool.and_eq_true] at hrest ⊢
        cases x with
        | received r =>
          dsimp only [ok] at hx
          have hf : (r.seg.isSyn && r.d.action == .process) = false := by
            cases hb : (r.seg.isSyn && r.d.action == .process)
            · rfl
            · rw [hb] at hx; cases hx
          constructor
          · simpa [peerSyn, rxs, Event.rx?, List.filterMap_cons, List.find?_cons, hf] using hrest.1
          · simpa [ourSyns, txs, Event.tx?] using hrest.2
        | sent t =>
          dsimp only [ok] at hx
          have hf : t.seg.isSyn = false := by
            cases hb : t.seg.isSyn
            · rfl
            · rw [hb] at hx; cases hx
          constructor
          · simpa [peerSyn, rxs, Event.rx?] using hrest.1
          · simpa [ourSyns, txs, Event.tx?, List.filterMap_cons, List.map_cons, List.filter_cons, hf] using hrest.2
        | _ =>
          exact ⟨by simpa [peerSyn, rxs, Event.rx?] using hrest.1,
            by simpa [ourSyns, txs, Event.tx?] using hrest.2⟩
  -- Now relate `startPrefix a l` to `takeWhile ok (proj (entries l))`.
  unfold startPrefix
  set filt := (List.range (l.length + 1)).filter fun n =>
    phase a (proj (entries (l.take n))) == .start
  have h0mem : 0 ∈ filt := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (Nat.succ_pos _), by
      rw [phase_eq_start_iff]
      simp [isStartPhase, peerSyn, rxs, ourSyns, txs, entries, proj]⟩
  have hne : filt ≠ [] := List.ne_nil_of_mem h0mem
  rcases hlast : filt.getLast? with _ | n
  · exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
  · simp only [Option.getD_some]
    have hn_mem : n ∈ filt := List.mem_of_getLast? hlast
    have hn_le : n ≤ l.length := by
      have := List.mem_range.mp (List.mem_filter.mp hn_mem).1; omega
    have hn_ok : isStartPhase (proj (entries (l.take n))) = true := by
      have := (List.mem_filter.mp hn_mem).2
      rwa [phase_eq_start_iff] at this
    -- Any m ∈ filt has m ≤ n (since `filt` is sorted ascending as a filter of `List.range`).
    have hmax : ∀ m, m ≤ l.length → isStartPhase (proj (entries (l.take m))) = true → m ≤ n := by
      intro m hml hmok
      have hm_mem : m ∈ filt := by
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr (by omega), by rw [phase_eq_start_iff]; exact hmok⟩
      have hpw : filt.Pairwise (· < ·) :=
        List.Pairwise.filter _ List.pairwise_lt_range
      have hsub : ∃ pre, filt = pre ++ [n] := by
        obtain ⟨pre, last, h⟩ := (List.eq_nil_or_concat filt).resolve_left hne
        rw [List.concat_eq_append] at h
        have : filt.getLast? = some last := by rw [h]; simp
        rw [hlast] at this; cases this
        exact ⟨pre, h⟩
      obtain ⟨pre, hpre⟩ := hsub
      rw [hpre] at hm_mem hpw
      rcases List.mem_append.mp hm_mem with h1 | h2
      · have := (List.pairwise_append.mp hpw).2.2 m h1 n List.mem_cons_self
        omega
      · simp at h2; omega
    have hsplit : proj (entries l) = proj (entries (l.take n)) ++ proj (entries (l.drop n)) := by
      conv_lhs => rw [← List.take_append_drop n l, entries_append, proj_append]
    rw [hsplit]
    have hall_n : ∀ e ∈ proj (entries (l.take n)), ok e = true := (hiff _).mp hn_ok
    have htw_append : ∀ (xs ys : List Event), (∀ e ∈ xs, ok e = true) →
        (xs ++ ys).takeWhile ok = xs ++ ys.takeWhile ok := by
      intro xs ys hxs
      induction xs with
      | nil => rfl
      | cons x r ih =>
        simp [List.takeWhile_cons, hxs x List.mem_cons_self,
          ih (fun e he => hxs e (List.mem_cons_of_mem _ he))]
    rw [htw_append _ _ hall_n]
    suffices hdrop : (proj (entries (l.drop n))).takeWhile ok = [] by
      rw [hdrop, List.append_nil]
    cases hrem : proj (entries (l.drop n)) with
    | nil => rfl
    | cons e rest =>
      by_cases hoke : ok e = true
      · exfalso
        have hfind : ∀ (xs : List (Ev Message)), proj (entries xs) = e :: rest →
            ∃ k < xs.length, proj (entries (xs.take (k + 1))) = [e] := by
          intro xs
          induction xs with
          | nil => intro h; simp [entries, proj] at h
          | cons ev r ih =>
            intro h
            cases ev with
            | entry ent | rebuilt ent =>
              cases hev : Entry.event? ent with
              | none =>
                have hr : proj (entries r) = e :: rest := by simpa [entries, proj, hev] using h
                obtain ⟨k, hk, htk⟩ := ih hr
                exact ⟨k + 1, by simp; omega, by simpa [entries, proj, hev] using htk⟩
              | some ev0 =>
                simp only [entries, proj, List.filterMap_cons, hev, List.cons.injEq] at h
                obtain ⟨rfl, -⟩ := h
                exact ⟨0, by simp, by simp [entries, proj, hev]⟩
            | dropped t s err =>
              have hr : proj (entries r) = e :: rest := by simpa [entries, proj] using h
              obtain ⟨k, hk, htk⟩ := ih hr
              exact ⟨k + 1, by simp; omega, by simpa [entries, proj] using htk⟩
            | reset t s err =>
              have hr : proj (entries r) = e :: rest := by
                simpa [entries, proj, List.filterMap_cons, Entry.event?] using h
              obtain ⟨k, hk, htk⟩ := ih hr
              exact ⟨k + 1, by simp; omega, by
                simpa [entries, proj, List.filterMap_cons, Entry.event?] using htk⟩
        obtain ⟨k, hk, htk⟩ := hfind (l.drop n) hrem
        have hmle : n + (k + 1) ≤ l.length := by simp at hk; omega
        have htake_eq : l.take (n + (k + 1)) = l.take n ++ (l.drop n).take (k + 1) := by
          rw [List.take_add]
        have hproj_eq : proj (entries (l.take (n + (k + 1)))) = proj (entries (l.take n)) ++ [e] := by
          rw [htake_eq, entries_append, proj_append, htk]
        have hmok : isStartPhase (proj (entries (l.take (n + (k + 1))))) = true := by
          rw [hiff, hproj_eq]
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hall_n x h1
          · simp at h2; subst h2; exact hoke
        have := hmax (n + (k + 1)) hmle hmok
        omega
      · simp [List.takeWhile_cons, hoke]

theorem startPrefix_proj_protoRel {Message : Type} {a₁ a₂ : Agreed}
    {l₁ l₂ : List (Ev Message)}
    (h : ProtoRel (proj (entries l₁)) (proj (entries l₂))) :
    proj (entries (startPrefix a₁ l₁)) = proj (entries (startPrefix a₂ l₂)) := by
  rw [startPrefix_proj_eq_takeWhile, startPrefix_proj_eq_takeWhile]
  rcases h with heq | ⟨y₁, y₂, tail, h1, h2, -, -, har, ha1, ha2, -, -, hsyn⟩
  · rw [heq]
  · rw [h1, h2]
    have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    have hsyn2 : y₂.seg.isSyn = true := by rw [← hseg]; exact hsyn
    simp [List.takeWhile_cons, hseg, ha1, ha2, hsyn2, beq_self_eq_true]

/-- An ended connection's last protocol event determines its next start. -/
theorem nextStart_protoRel {Message : Type} {c₁ c₂ : Inc Message}
    {b₁? b₂? : Option (Conn Message)}
    (_sameStart : c₁.start = .reopened ↔ c₂.start = .reopened) (hrel : ProtoRel c₁.proto c₂.proto)
    (hend : ended c₁.proto = true)
    (_samePrevious : b₁?.map (·.start.isReopened) = b₂?.map (·.start.isReopened)) :
    nextStart c₁.toConn b₁? = nextStart c₂.toConn b₂? := by
  have h2 : c₁.proto = c₂.proto ∨ 2 ≤ c₁.proto.length := by
    rcases hrel with heq | ⟨y₁, y₂, tail, h1, h2, -, -, -, ha1, -, -, -⟩
    · exact Or.inl heq
    · right
      cases tail with
      | nil =>
        rw [h1] at hend
        simp [ended, withPrefix, withPrefixAux, ha1] at hend
      | cons _ _ => rw [h1]; simp
  unfold nextStart
  rw [show c₁.toConn.proto = c₁.proto from rfl, show c₂.toConn.proto = c₂.proto from rfl,
    hrel.getLast?_of_two h2]

theorem nextStart_eq_reopened_iff {Message : Type} (c : Conn Message)
    (b? : Option (Conn Message)) :
    nextStart c b? = .reopened ↔ nextStart c none = .reopened := Iff.rfl

theorem nextStart_eq_fresh_iff {Message : Type} (c : Conn Message)
    (b? : Option (Conn Message)) :
    nextStart c b? = .fresh ↔ nextStart c none = .fresh := Iff.rfl

/-- An arrival a connection reopens on is an initial SYN without RST, and it
arrives in TIME-WAIT. -/
theorem actionOk_reopen_isInitialSyn {net : TcpProtoSpec.Network} (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (h : ActionOk net cfg a p x) (hr : x.d.action = .reopen) :
    x.seg.isInitialSyn = true ∧ x.seg.header.flags.rst = false ∧ timeWait a p = true ∧
      (phase a p = .synReceived ∨ phase a p = .synchronized) := by
  have hnc : ∀ (act : RxAction), ChallengeOk cfg x.d.throttled act → act ≠ .reopen := by
    intro act hc hre; subst hre; unfold ChallengeOk at hc; rcases hc with h1 | ⟨-, -, h1⟩ <;> cases h1
  have hns : ∀ (act : RxAction), SyncedActionOk cfg a p x act → act ≠ .reopen := by
    intro act hs hre; subst hre; dsimp only [SyncedActionOk] at hs
    repeat (first | split at hs
                  | (exact absurd rfl (hnc _ hs))
                  | (rcases hs with hs | hs)
                  | cases hs
                  | (unfold ackAction at hs; repeat (first | split at hs | cases hs)))
  dsimp only [ActionOk] at h
  split at h
  · rw [hr] at h; cases h
  · cases hph : phase a p with
    | start =>
      rw [hph] at h; dsimp only at h
      split at h
      · split at h <;> (rw [hr] at h; cases h)
      · split at h
        · rw [hr] at h; cases h
        · split at h
          · rw [hr] at h
            rcases h with h | ⟨_, h⟩ <;> cases h
          · rw [hr] at h; cases h
    | synSent =>
      rw [hph] at h; dsimp only at h
      split at h
      · split at h <;> (rw [hr] at h; cases h)
      · split at h
        · split at h <;> (rw [hr] at h; cases h)
        · split at h
          · split at h <;> (rw [hr] at h; cases h)
          · split at h <;> (rw [hr] at h; rcases h with h | ⟨-, h⟩ <;> cases h)
    | synReceived | synchronized =>
      rw [hph] at h; dsimp only at h
      rcases h with ⟨htw, hinit, hrst, -⟩ | hrest
      · exact ⟨hinit, hrst, htw, by simp⟩
      · exfalso
        split at hrest
        · rw [hr] at hrest; split at hrest <;> cases hrest
        · split at hrest
          · rw [hr] at hrest; cases hrest
          · split at hrest
            · exact hns _ hrest hr
            · split at hrest
              · exact hns _ hrest hr
              · split at hrest
                · exact hns _ hrest hr
                · rcases hrest with h1 | ⟨-, -, -, -, h2⟩ | ⟨-, -, -, h3, -⟩
                  · split at h1
                    · rw [hr] at h1; cases h1
                    · rw [hr] at h1; split at h1 <;> cases h1
                  · exact hnc _ h2 hr
                  · exact hns _ h3 hr

end Uniq
end HostCalls
end TcpProtoSpec
