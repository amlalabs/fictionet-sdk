import DnsEngineRust.CloseIdle

/-! # `wake` (brief step 6)

`wake_spec`: `wake::Dns::wake` on a related state is the spec's `wake`
(`DnsEngineSpec.lean`, the earliest mandatory driver wake), read as a
`u64`: now when an output is queued, else the earliest of each lookup's
deadline and due time (a TCP lookup with an open to a next server pending
is due at that open's timeout), now for a held question, and each idle
connection's close time. A close time past `u64::MAX` reads as
`u64::MAX` (`sat`); every other time already fits, and the clock stays
below `clockLimit`, so a saturated wake is never due. The engine's state
after the call is related to the same spec state: the two queues it reads
go round once and keep their order. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## The earliest of a list -/

/-- The earlier of a wake so far and a time. -/
def lower : Option Nat → Nat → Option Nat
  | none, t => some t
  | some b, t => some (min b t)

/-- A time as a `u64` reads it: past `u64::MAX` it is `u64::MAX`. -/
def sat (t : Nat) : Nat := min t (2^64 - 1)

theorem foldl_lower_some (a : Nat) (l : List Nat) :
    l.foldl lower (some a) = some (l.foldl min a) := by
  induction l generalizing a with
  | nil => rfl
  | cons t rest ih => simp only [List.foldl_cons, lower]; exact ih _

/-- The spec's `match` on the list of times is the fold from none. -/
theorem match_earliest (l : List Nat) :
    (match l with | [] => none | t :: rest => some (rest.foldl min t)) = l.foldl lower none := by
  cases l with
  | nil => rfl
  | cons t rest => simp only [List.foldl_cons, lower, foldl_lower_some]

theorem lower_sat (o : Option Nat) (t : Nat) : lower (o.map sat) (sat t) = (lower o t).map sat := by
  cases o with
  | none => rfl
  | some b => simp only [lower, sat, Option.map_some, Option.some.injEq]; omega

theorem foldl_lower_sat (o : Option Nat) (l : List Nat) :
    (l.map sat).foldl lower (o.map sat) = (l.foldl lower o).map sat := by
  induction l generalizing o with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, List.foldl_cons, lower_sat, ih]

theorem sat_of_lt {t : Nat} (h : t < 2^64) : sat t = t := by unfold sat; omega

theorem foldl_min_comm (d t : Nat) (l : List Nat) : l.foldl min (min d t) = min d (l.foldl min t) := by
  induction l generalizing t with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons, Nat.min_assoc, ih]

/-- A list of one time repeated lowers a wake once. -/
theorem foldl_lower_const {α : Type} (o : Option Nat) (l : List α) (t : Nat) :
    (l.map fun _ => t).foldl lower o = if l = [] then o else lower o t := by
  induction l generalizing o with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.foldl_cons, ih, reduceCtorEq, ↓reduceIte]
    split_ifs
    · rfl
    · cases o <;> simp [lower, Nat.min_assoc]

theorem earlier_spec (best : Option U64) (t : U64) :
    ∃ r, wake.earlier best t = ok r ∧ r.map (·.val) = lower (best.map (·.val)) t.val := by
  cases best with
  | none => exact ⟨some t, rfl, rfl⟩
  | some b =>
    by_cases hlt : t < b
    · refine ⟨some t, by simp [wake.earlier, hlt], ?_⟩
      have : t.val < b.val := hlt
      simp only [lower, Option.map_some, Option.some.injEq]; omega
    · refine ⟨some b, by simp [wake.earlier, hlt], ?_⟩
      have : ¬ t.val < b.val := hlt
      simp only [lower, Option.map_some, Option.some.injEq]; omega

/-! ## A next server, by endpoint -/

theorem next_to_loop_spec (p : Pending S A) (hround : p.round_count.val ≤ S.val) (allIn : Bool)
    (retry : U32) (remote : Endpoint) (count : Usize) (hcount : count.val ≤ S.val) :
    ∀ (m : Nat) (k : Usize), count.val - k.val = m → k.val ≤ count.val →
      wake.next_to_loop p.request p.current p.attempts p.attempt_count p.removed p.round
        p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.remaining p.tcp p.edns
        p.udp_size p.middle_size_tried p.preferred retry allIn remote count k =
        ok (((List.range count.val).drop k.val).any fun j =>
          isNextAt retry.val p allIn j && decide (epView (serverRow p j) = epView remote)) := by
  intro m
  induction m with
  | zero =>
    intro k hm hle
    have hnot : ¬ k < count := by scalar_tac
    rw [wake.next_to_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ m ih =>
    intro k hm hle
    have hlt : k < count := by scalar_tac
    have hS : k < S := by scalar_tac
    have hSv : k.val < S.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hrest := ih k1 (by omega) (by omega)
    rw [hv] at hrest
    rw [wake.next_to_loop, range_drop_cons (by omega), List.any_cons]
    have hnx := is_next_spec p k retry allIn hround
    simp only [hlt, hS, ↓reduceIte, hnx, bind_ok]
    cases hk : isNextAt retry.val p allIn k.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, Bool.false_and,
        Bool.false_or]
    | true =>
      simp only [↓reduceIte, index_ok _ _ hSv, bind_ok, Bool.true_and]
      rw [← server_row_eq p k.val hSv, same_spec]
      by_cases he : epView (serverRow p k.val) = epView remote
      · simp [he]
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest,
          Bool.false_or]

theorem next_to_spec (p : Pending S A) (hround : p.round_count.val ≤ S.val) (retry : U32)
    (allIn : Bool) (remote : Endpoint) :
    wake.next_to p retry allIn remote =
      ok ((List.range (serverCount p)).any fun j =>
        isNextAt retry.val p allIn j && decide (epView (serverRow p j) = epView remote)) := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  unfold wake.next_to
  rw [hn, bind_ok, next_to_loop_spec p hround allIn retry remote n (by omega) _ 0#usize rfl
    (by simp)]
  simp [serverCount, hnv]

/-- With the spec's `all` test, `next_to` is `NextServer` of the endpoint. -/
theorem next_to_view {p : Pending S A} (hok : RowOk cfg p) (hS : S.val ≤ 64) (retry : U32)
    (hr : retry.val = cfg.retryLimit) (remote : Endpoint) :
    wake.next_to p retry (allInSpec cfg p) remote =
      ok (decide (DnsEngine.NextServer cfg (pendView p) (epView remote))) := by
  rw [next_to_spec p hok.roundCount retry _ remote, hr]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hn, he⟩
    rw [← he]
    exact (isNextAt_iff hok hS i hi).mp hn
  · intro hne
    obtain ⟨i, hi, he⟩ := eligible_index hne.1
    exact ⟨i, hi, (isNextAt_iff hok hS i hi).mpr (he ▸ hne), he.symm⟩

/-! ## One lookup's wake -/

/-- An open's timeout when it goes to a next server of `p` (the spec's
`openTimes` filter). -/
def openTime (cfg : DnsEngine.Config) (p : DnsEngine.Pending) :
    Dns.Endpoint × Dns.Endpoint × Nat → Option Nat :=
  fun (_, r, t) => if DnsEngine.NextServer cfg p r then some t else none

/-- One lookup's time in the spec's `wake`. -/
def lookupTime (cfg : DnsEngine.Config) (s : DnsEngine.State) (p : DnsEngine.Pending) : Nat :=
  let openTimes := s.opening.filterMap (openTime cfg p)
  let due := if p.tcp && !openTimes.isEmpty then openTimes.foldl min p.request.deadline
    else p.next
  min p.request.deadline due

theorem take_drop_cons {α : Type} (l : List α) (n k : Nat) (hk : k < n) (hl : k < l.length) :
    (l.take n).drop k = l[k] :: (l.take n).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

theorem opens_wake_loop_spec {p : Pending S A} (hok : RowOk cfg p) (hS : S.val ≤ 64) (retry : U32)
    (hr : retry.val = cfg.retryLimit) (opening : Array Open C) (count : Usize)
    (hcount : count.val ≤ C.val) :
    ∀ (m : Nat) (k : Usize) (best : Option U64), count.val - k.val = m → k.val ≤ count.val →
      ∃ r, wake.opens_wake_loop p retry opening count (allInSpec cfg p) best k = ok r ∧
        r.map (·.val) = ((((opening.val.take count.val).drop k.val).map openView).filterMap
          (openTime cfg (pendView p))).foldl lower (best.map (·.val)) := by
  intro m
  induction m with
  | zero =>
    intro k best hm hle
    have hnot : ¬ k < count := by scalar_tac
    refine ⟨best, by rw [wake.opens_wake_loop]; simp [hnot], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ m ih =>
    intro k best hm hle
    have hlt : k < count := by scalar_tac
    have hCv : k.val < C.val := by omega
    have hC : k < C := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    rw [take_drop_cons _ _ _ (by omega) (by rw [array_length]; exact hCv), List.map_cons,
      List.filterMap_cons]
    rw [wake.opens_wake_loop]
    simp only [hlt, hC, ↓reduceIte, index_ok _ _ hCv, bind_ok, next_to_view hok hS retry hr]
    generalize hrow : opening.val[k.val]'(by rw [array_length]; exact hCv) = row
    by_cases hn : DnsEngine.NextServer cfg (pendView p) (epView row.remote)
    · obtain ⟨b1, hb1, hb1v⟩ := earlier_spec best row.deadline
      obtain ⟨r, run, hrv⟩ := ih k1 b1 (by omega) (by omega)
      refine ⟨r, by simp [hn, hb1, hadd, run], ?_⟩
      rw [hrv, hv, hb1v]
      simp [openTime, openView, hn]
    · obtain ⟨r, run, hrv⟩ := ih k1 best (by omega) (by omega)
      refine ⟨r, by simp [hn, hadd, run], ?_⟩
      rw [hrv, hv]
      simp [openTime, openView, hn]

/-- `opens_wake` of a live lookup: the earliest open timeout among the
spec's `openTimes`. -/
theorem opens_wake_view {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    {p : Pending S A} (hok : RowOk cfg p) :
    ∃ r, wake.opens_wake p st.config.retry_limit st.opening st.opening_count = ok r ∧
      r.map (·.val) = (s.opening.filterMap (openTime cfg (pendView p))).foldl lower none := by
  unfold wake.opens_wake
  rw [all_in_round_spec h.agrees hok h.capS, bind_ok]
  obtain ⟨r, run, hrv⟩ := opens_wake_loop_spec hok h.capS st.config.retry_limit h.agrees.retry
    st.opening st.opening_count h.openingCount _ 0#usize none rfl (by simp)
  refine ⟨r, run, ?_⟩
  rw [hrv, h.opening]
  rfl

theorem foldl_lower_none {l : List Nat} {o : Option Nat} (h : l.foldl lower o = none) :
    o = none ∧ l = [] := by
  cases o with
  | some a => rw [foldl_lower_some] at h; cases h
  | none =>
    cases l with
    | nil => exact ⟨rfl, rfl⟩
    | cons t rest => simp only [List.foldl_cons, lower, foldl_lower_some] at h; cases h

/-- `lookup_wake` of the lookup in `slot`: its time in the spec's `wake`. -/
theorem lookup_wake_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (slot : Usize) (hslot : slot.val < L.val)
    (hlive : st.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslot) ∈ live st.lookups) :
    ∃ w, wake.Dns.lookup_wake st slot = ok w ∧
      w.val = lookupTime cfg s (pendView (st.lookups.rows.val[slot.val]'(by
        rw [array_length]; exact hslot))) := by
  generalize hp : st.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslot) = p at hlive
  have hok := h.rows p hlive
  obtain ⟨r, run, hrv⟩ := opens_wake_view h hok
  unfold wake.Dns.lookup_wake
  rw [index_ok _ _ hslot, hp, bind_ok]
  have e1 : (pendView p).tcp = p.tcp := rfl
  have e2 : (pendView p).next = p.next.val := rfl
  have e3 : (pendView p).request.deadline = p.request.deadline.val := rfl
  unfold lookupTime
  simp only [e1, e2, e3]
  generalize hl : s.opening.filterMap (openTime cfg (pendView p)) = l at hrv ⊢
  have hmin : ∀ x : U64, ∃ w, (if x < p.request.deadline then ok x else ok p.request.deadline) =
      (ok w : Result U64) ∧ w.val = min p.request.deadline.val x.val := by
    intro x
    by_cases hlt : x < p.request.deadline
    · refine ⟨x, by simp [hlt], ?_⟩
      have : x.val < p.request.deadline.val := hlt
      omega
    · refine ⟨p.request.deadline, by simp [hlt], ?_⟩
      have : ¬ x.val < p.request.deadline.val := hlt
      omega
  cases htcp : p.tcp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and]
    exact hmin p.next
  | true =>
    simp only [↓reduceIte, run, bind_ok, Bool.true_and]
    cases r with
    | none =>
      have hnil := (foldl_lower_none hrv.symm).2
      subst hnil
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact hmin p.next
    | some t =>
      cases l with
      | nil => cases hrv
      | cons x rest =>
        simp only [List.foldl_cons, lower, foldl_lower_some, Option.map_some,
          Option.some.injEq] at hrv
        simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.foldl_cons,
          foldl_min_comm, bind_ok]
        obtain ⟨w, hw, hwv⟩ := hmin t
        refine ⟨w, hw, ?_⟩
        rw [hwv, hrv]
        omega


/-! ## Every lookup -/

theorem lookups_wake_loop_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State}
    (h : Rel cfg st s) :
    ∀ (m : Nat) (at' : Usize) (best : Option U64), st.lookups.count.val - at'.val = m →
      at'.val ≤ st.lookups.count.val →
      ∃ r, wake.Dns.lookups_wake_loop st best at' = ok r ∧
        r.map (·.val) = (((live st.lookups).drop at'.val).map fun p =>
          lookupTime cfg s (pendView p)).foldl lower (best.map (·.val)) := by
  intro m
  induction m with
  | zero =>
    intro at' best hm hle
    have hnot : ¬ at' < st.lookups.count := by scalar_tac
    refine ⟨best, by rw [wake.Dns.lookups_wake_loop]; simp [hnot], ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [h.lookupsOk.live_length]; omega)]
    rfl
  | succ m ih =>
    intro at' best hm hle
    have hlt : at' < st.lookups.count := by scalar_tac
    have hltv : at'.val < st.lookups.count.val := by omega
    obtain ⟨hs, hdrop⟩ := h.lookupsOk.live_drop at'.val hltv
    obtain ⟨i, hi, hiv⟩ := slot_spec (Pending.Insts.CoreMarkerCopy S A) st.lookups h.lookupsOk at'
      hltv
    have hiN : i.val < L.val := by rw [hiv]; exact hs
    have hiL : i < L := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hdrop' : (live st.lookups).drop at'.val =
        st.lookups.rows.val[i.val]'(by rw [array_length]; exact hiN) ::
          (live st.lookups).drop (at'.val + 1) := by
      rw [hdrop]; simp only [hiv]
    have hrow : st.lookups.rows.val[i.val]'(by rw [array_length]; exact hiN) ∈ live st.lookups := by
      have : st.lookups.rows.val[i.val]'(by rw [array_length]; exact hiN) ∈
          (live st.lookups).drop at'.val := by
        rw [hdrop']; exact List.mem_cons_self
      exact List.mem_of_mem_drop this
    obtain ⟨w, hw, hwv⟩ := lookup_wake_spec h i hiN hrow
    obtain ⟨b1, hb1, hb1v⟩ := earlier_spec best w
    obtain ⟨r, run, hr⟩ := ih at1 b1 (by omega) (by omega)
    refine ⟨r, ?_, ?_⟩
    · rw [wake.Dns.lookups_wake_loop]
      simp [hlt, hi, hiL, hiN, hw, hb1, hadd, run]
    · rw [hr, hv, hb1v, hwv, hdrop', List.map_cons, List.foldl_cons]

/-! ## Every idle connection -/

/-- An idle connection's close time in the spec's `wake`. -/
def closeTime (cfg : DnsEngine.Config) (s : DnsEngine.State) (c : DnsEngine.Connection) : Nat :=
  c.activity + (if c.client then c.negotiatedIdle.getD 0
    else s.serverIdleOverride.getD cfg.serverIdle)

/-- The parts a `connections_wake_loop` result is made of. -/
def wakeParts (st : Dns B L S A C Q P X) (r : Option U64) :
    Std.U64 × Std.Usize × Std.Usize × Std.U64 × (Option (Std.U16 × Std.U16)) ×
      (Option Std.U64) × (fictionet_core.queue.Queue (Queued B) Q) ×
      (fictionet_core.queue.Queue (Asked B) Q) × Std.U64 × (Config P X) ×
      (slots.Slots (Pending S A) L) × (slots.Slots Rtt 1024#usize) × (Array Connection C) ×
      (Array Open C) × (Option Std.U64) :=
  (st.now, st.connection_count, st.opening_count, st.client_credits, st.draw, st.server_idle,
    st.output, st.asked, st.next_handle, st.config, st.lookups, st.rtts, st.connections,
    st.opening, r)

/-- A connection's close time as the engine computes it: `activity +
idle`, or `u64::MAX` past it. -/
theorem close_spec (activity idle : U64) :
    ∃ c : U64, c.val = sat (activity.val + idle.val) ∧ ∀ {α : Type} (f : U64 → Result α),
      (do
        let i ← core.num.U64.MAX - activity
        let close ← if idle > i then ok core.num.U64.MAX else activity + idle
        f close) = f c := by
  have hmv : core.num.U64.MAX.val = 2^64 - 1 := by unfold core.num.U64.MAX; rfl
  have ha := activity.hBounds
  have hi := idle.hBounds
  simp only [UScalarTy.numBits] at ha hi
  obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := activity) (by rw [hmv]; omega))
  by_cases hgt : idle > d
  · have : d.val < idle.val := hgt
    refine ⟨core.num.U64.MAX, ?_, fun f => by simp [hd, this]⟩
    rw [hmv]; unfold sat; omega
  · have h1 : idle.val ≤ d.val := Nat.le_of_not_lt hgt
    rw [hdv.1, hmv] at h1
    obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := activity) (y := idle) (by simp only [U64.max]; scalar_tac))
    refine ⟨c, ?_, fun f => by simp [hd, hc, Nat.not_lt.mpr (Nat.le_of_not_lt hgt)]⟩
    rw [hcv]; unfold sat; omega

theorem connections_wake_loop_spec {s : DnsEngine.State} :
    ∀ (m : Nat) (st : Dns B L S A C Q P X) (at' : Usize) (best : Option U64), Rel cfg st s →
      st.connection_count.val - at'.val = m → at'.val ≤ st.connection_count.val →
      ∃ st' r, wake.Dns.connections_wake_loop st best at' = ok (wakeParts st' r) ∧
        Rel cfg st' s ∧
        r.map (·.val) = ((((s.connections.drop at'.val).filter fun c =>
          !DnsEngine.outstanding s c).map (closeTime cfg s)).map sat).foldl lower
            (best.map (·.val)) := by
  intro m
  induction m with
  | zero =>
    intro st at' best h hm hle
    have hnot : ¬ at' < st.connection_count := by scalar_tac
    refine ⟨st, best, by rw [wake.Dns.connections_wake_loop]; simp [hnot]; rfl, h, ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [h.connections_length]; omega)]
    rfl
  | succ m ih =>
    intro st at' best h hm hle
    have hlt : at' < st.connection_count := by scalar_tac
    have hltv : at'.val < st.connection_count.val := by omega
    have hCv : at'.val < C.val := Nat.lt_of_lt_of_le hltv h.connectionCount
    have hC : at' < C := by scalar_tac
    have hget := connection_at h at' hltv hCv
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    generalize hrow : st.connections.val[at'.val]'(by rw [array_length]; exact hCv) = row at hget
    have hdrop : s.connections.drop at'.val = connView row :: s.connections.drop (at'.val + 1) := by
      have hl : at'.val < s.connections.length := by rw [h.connections_length]; exact hltv
      rw [List.drop_eq_getElem_cons hl]
      congr 1
      rw [List.getElem?_eq_getElem hl] at hget
      exact Option.some.inj hget
    obtain ⟨b, q, qa, runo, hb, hrel⟩ := outstanding_spec h row.key
    have hout : DnsEngine.outstanding s (connView row) = b := by
      simp only [DnsEngine.outstanding, connView]
      exact hb.symm
    rw [hdrop, List.filter_cons, hout]
    cases b with
    | true =>
      obtain ⟨st', r, run, h', hr⟩ := ih { st with output := q, asked := qa } at1 best hrel
        (by simp only []; omega) (by simp only []; omega)
      refine ⟨st', r, ?_, h', ?_⟩
      · rw [wake.Dns.connections_wake_loop]
        simp [hlt, hltv, hC, hCv, index_ok _ _ hCv, hrow, runo, hadd, run]
      · rw [hr, hv]; rfl
    | false =>
      obtain ⟨c, hcv, hc⟩ := close_spec row.activity (idleOf st row)
      obtain ⟨b1, hb1, hb1v⟩ := earlier_spec best c
      obtain ⟨st', r, run, h', hr⟩ := ih { st with output := q, asked := qa } at1 b1 hrel
        (by simp only []; omega) (by simp only []; omega)
      refine ⟨st', r, ?_, h', ?_⟩
      · rw [wake.Dns.connections_wake_loop]
        have hidle : wake.Dns.idle_ms { st with output := q, asked := qa } row.client =
            ok (idleOf st row) := idle_ms_spec { st with output := q, asked := qa } row
        simp [hlt, hltv, hC, hCv, index_ok _ _ hCv, hrow, runo, hidle]
        refine (hc _).trans ?_
        simp [hb1, hadd, run]
      · rw [hr, hv, hb1v, hcv]
        simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.foldl_cons]
        congr 3
        unfold closeTime
        rw [idleOf_val h row]
        rfl

/-! ## The wake -/

/-- The spec's `wake`, as the fold this file computes. -/
theorem wake_eq (s : DnsEngine.State) :
    DnsEngine.wake cfg s = if !s.output.isEmpty then some s.now else
      ((s.lookups.map (lookupTime cfg s)) ++ (s.asked.map fun _ => s.now) ++
        ((s.connections.filter fun c => !DnsEngine.outstanding s c).map (closeTime cfg s))).foldl
        lower none := by
  unfold DnsEngine.wake
  rw [← match_earliest]
  rfl

/-- `wake::Dns::wake` on a related state: the spec's `wake`, each time read
as a `u64` (`sat`). The state after is related to the same spec state. -/
theorem wake_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    ∃ w st', wake.Dns.wake st = ok (w, st') ∧ Rel cfg st' s ∧
      w.map (·.val) = (DnsEngine.wake cfg s).map sat := by
  have hclock := h.clock
  have hnow : sat s.now = st.now.val := by
    rw [h.now]; apply sat_of_lt; unfold clockLimit at hclock; omega
  obtain ⟨xs, hx, hs, -⟩ := h.output
  rw [wake_eq]
  unfold wake.Dns.wake
  rw [QueueProofs.is_empty_spec st.output xs hx, bind_ok]
  by_cases hxs : xs = []
  · have hso : s.output = [] := by rw [hs, hxs]; rfl
    simp only [hxs, decide_true, ↓reduceIte, hso, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true]
    obtain ⟨r1, run1, hr1⟩ := lookups_wake_loop_spec h _ 0#usize none rfl (by simp)
    obtain ⟨zs, hz, hask⟩ := h.asked
    have hsat1 : (r1.map (·.val)).map sat = r1.map (·.val) := by
      cases r1 with
      | none => rfl
      | some v => simp only [Option.map_some]; rw [sat_of_lt (by have := v.hBounds; simpa using this)]
    have hl : (s.lookups.map (lookupTime cfg s)).foldl lower none = r1.map (·.val) := by
      rw [hr1, h.lookups, List.map_map]; rfl
    -- The held questions: now, once.
    have hq : ∃ b1 : Option U64,
        (if decide (zs = []) then ok (r1 : Option U64) else wake.earlier r1 st.now) = ok b1 ∧
        b1.map (·.val) = ((s.asked.map fun _ => s.now).map sat).foldl lower (r1.map (·.val)) := by
      rw [List.map_map, show (sat ∘ fun _ => s.now) = fun (_ : DnsEngine.Asked) => sat s.now from rfl,
        foldl_lower_const, hnow, hask]
      by_cases hzs : zs = []
      · exact ⟨r1, by simp [hzs], by simp [hzs]⟩
      · obtain ⟨b1, hb1, hb1v⟩ := earlier_spec r1 st.now
        exact ⟨b1, by simp [hzs, hb1], by simp [hzs, hb1v]⟩
    obtain ⟨b1, hb1, hb1v⟩ := hq
    obtain ⟨st', r, run, h', hr⟩ := connections_wake_loop_spec _ st 0#usize b1 h rfl (by simp)
    refine ⟨r, st', ?_, h', ?_⟩
    · simp only [wake.Dns.lookups_wake, run1, bind_ok,
        QueueProofs.is_empty_spec st.asked zs hz, hb1, wake.Dns.connections_wake, run, wakeParts]
      rfl
    · have hl' : ((s.lookups.map (lookupTime cfg s)).map sat).foldl lower none = r1.map (·.val) := by
        rw [show (none : Option Nat) = (none : Option Nat).map sat from rfl, foldl_lower_sat, hl, hsat1]
      rw [hr, hb1v, ← foldl_lower_sat, Option.map_none, List.map_append, List.map_append,
        List.foldl_append, List.foldl_append, hl']
      simp
  · have hso : s.output ≠ [] := by rw [hs]; simpa using hxs
    have hne : s.output.isEmpty = false := by
      cases ho : s.output with
      | nil => exact absurd ho hso
      | cons _ _ => rfl
    simp only [hxs, decide_false, Bool.false_eq_true, ↓reduceIte, hne, Bool.not_false]
    exact ⟨some st.now, st, rfl, h, by simp [hnow]⟩

end DnsEngineRust

#print axioms DnsEngineRust.next_to_view
#print axioms DnsEngineRust.opens_wake_view
#print axioms DnsEngineRust.lookup_wake_spec
#print axioms DnsEngineRust.lookups_wake_loop_spec
#print axioms DnsEngineRust.connections_wake_loop_spec
#print axioms DnsEngineRust.wake_spec
