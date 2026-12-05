import DnsEngine.Lemmas.Resolver.LogStepUnsent
import DnsEngine.Effect.Lib.DnsRemoveOpening
import DnsEngine.Effect.Lib.DnsEstablished
import DnsEngine.Effect.Lib.DnsHasConnection
import DnsEngine.Effect.Lib.DnsAbortConnection
import DnsEngine.Effect.Lib.DnsReduceUdp
import DnsEngine.Effect.Lib.DnsReduceRow
import DnsEngine.Effect.Lib.DnsCancel
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Lookup.RemoveHandle
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Tests

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open DnsResolverInv DnsEngineCancel
open Classical

variable {L S A C Q P X : Usize}

/-! ## The other inputs -/

/-- A state with the same lookups, queue, clock and connections keeps `K`. -/
theorem K.same {m : Nat} {tr : List (LEv S)} {s s' : Dns L S A C Q P X}
    (h : K m tr s) (hl : s'.lookups = s.lookups) (ho : s'.output = s.output)
    (hn : s'.now = s.now) (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) : K m tr s' :=
  ⟨Inv2.frame h.inv (by rw [hl]; exact h.inv.slots.frame rfl rfl) (by rw [hl]) hn (QKeep.same ho) hcfg hconn,
    by unfold QHolds; rw [ho]; exact h.holds⟩

theorem remove_opening_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (loc remote : Endpoint) (h : K m tr s) :
    Ok (Dns.remove_opening s loc remote) (K m tr) := by
  intro s' h'
  cases (DnsEffect.Lib.dns_remove_opening_effect s s' loc remote).mp h' with
  | run _ => exact h.same rfl rfl rfl

/-- RFC 7766 6: a connection key names one connection; an established notice
for a live key is ignored (board ruling), so the live keys stay distinct, and
every live connection keeps its remote end. -/
theorem established_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (c : Connection) (h : K m tr s) :
    Ok (Dns.established s c) (K m tr) := by
  intro s' h'
  match (DnsEffect.Lib.dns_established_effect s s' c).mp h' with
  | .kept (settle := settle) .. => exact remove_opening_K _ _ _ h s' settle
  | .added (a := a) (i := i) (has := has) (fits := fits) (store := store) (count := count)
      (settle := settle) .. =>
    refine remove_opening_K _ _ _ ?_ s' settle
    have hcCv : s.connection_count.val < C.val := by scalar_tac
    have hav := DnsResolverInv.arr_update _ _ _ _ hcCv store
    have hiv := DnsResolverInv.usize_succ count
    have hcon : connsOf { s with connection_count := i, connections := a } = connsOf s ++ [c] := by
      unfold connsOf
      simp only
      rw [hav, hiv, DnsResolverInv.take_set_succ _ _ _ (by rw [s.connections.property]; exact hcCv)]
    have hfresh : ∀ c' ∈ connsOf s, c'.key ≠ c.key := by
      intro c' hc' he
      rw [DnsEffect.Lib.dns_has_connection_eq,
        DnsEffect.Table.any_eq _ _ _ _ (fun x => decide (x.key = c.key))
          (fun x _ => DnsEffect.Table.keyIs_test _ _), ok.injEq] at has
      exact List.any_eq_false.mp has c' (by exact hc') (decide_eq_true he)
    have hkeys : (connsOf { s with connection_count := i, connections := a }).Pairwise
        (fun a b => a.key ≠ b.key) := by
      rw [hcon, List.pairwise_append]
      exact ⟨h.inv.keysOk, List.pairwise_singleton _ _, fun x hx y hy => by
        simp at hy; subst hy; exact hfresh x hx⟩
    refine ⟨Inv2.conns h.inv i a hkeys (fun xs hxs x hx hh r id q o hxe d hd => ?_), h.holds⟩
    cases r with
    | Udp l rm => exact hd
    | Tcp k =>
      by_cases hex : ∃ c' ∈ connsOf s, c'.key = k
      · obtain ⟨c', hc', rfl⟩ := hex
        have hc'' : c' ∈ connsOf { s with connection_count := i, connections := a } := by
          rw [hcon]; exact List.mem_append_left _ hc'
        rw [srcOf_conn _ hkeys c' hc'', ← srcOf_conn _ h.inv.keysOk c' hc']
        exact hd
      · rw [srcOf_none _ k (fun c' hc' he => hex ⟨c', hc', he⟩)] at hd
        cases hd

theorem abort_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (key : U64) (hi : Inv cfg d s)
    (h : K m tr s) :
    Ok (Dns.abort_connection s key) (K m tr) := by
  intro s' h'
  match (DnsEffect.Lib.dns_abort_connection_effect s s' key).mp h' with
  | .closed (lose := lose) (close := close) .. =>
    exact K.enqueue_nf _ _ rfl rfl (lose_connection_K s key hi h _ lose) s' close
  | .kept .. => exact h

theorem spend_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : K m tr s) (hp : LivePos s at_ slot) :
    Ok (retry.Dns.spend s slot) (K m tr) := by
  intro s' h'
  match (DnsEffect.Retry.spend_effect s s' slot).mp h' with
  | .idle .. => exact h
  | .spent (row := row) (rem := rem) (read := read) (take := take) .. =>
    obtain ⟨hsL, rfl⟩ := DnsResolverInv.rows_index _ _ _ read
    exact h.write at_ slot hp hsL
      { s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL) with remaining := rem } {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := (by have := DnsResolverInv.u32_pred take; simp only; omega) } rfl rfl rfl

theorem reduce_udp_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (handle : U64) (size : U16) (h : K m tr s) :
    Ok (Dns.reduce_udp s handle size) (K m tr) := by
  intro s' h'
  match (DnsEffect.Lib.dns_reduce_udp_effect s s' handle size).mp h' with
  | .missing .. => exact h
  | .outside .. => exact h
  | .refused .. => exact h
  | .reduced (idx := at_) (slot := slot) (live := live) (locate := locate) (reduce := reduce) .. =>
    have hp : LivePos s at_ slot := ⟨by scalar_tac, locate⟩
    cases (DnsEffect.Lib.dns_reduce_row_effect s s' slot size).mp reduce with
    | run read spend =>
      obtain ⟨hsL, rfl⟩ := DnsResolverInv.rows_index _ _ _ read
      refine spend_K (DnsEffect.Lib.withRow s slot (DnsEffect.Lib.reducedRow _ size)) at_ slot ?_
        (hp.congr rfl rfl) s' spend
      exact h.write at_ slot hp hsL (DnsEffect.Lib.reducedRow _ size) {
        request := rfl,
        current := rfl,
        server_next := rfl,
        udp_sends := rfl,
        remaining_le := Nat.le_refl _ } rfl rfl rfl

/-! ## A cancel -/

/-- The rounds of `remove_handle` keep the lookup table well formed. -/
theorem remove_handle_slots {handle : U64} {sl sl' : slots.Slots (Pending S A) L} {c c' : U64}
    {at_ : Usize} (steps : DnsEffect.Lookup.RemoveHandleFrom handle sl c at_ c' sl')
    (h : SlotsOk sl) : SlotsOk sl' := by
  match steps with
  | .done .. => exact h
  | .step (h := hat) (rm := rm) (rest := rest) .. =>
    exact remove_handle_slots rest (remove_at_live _ _ _ h _ hat rm).1

/-- `cancel` keeps the lookup table well formed. -/
theorem cancel_slots {s s' : Dns L S A C Q P X} {handle : U64}
    (run : DnsEffect.Lib.DnsCancelRun s handle s') (h : SlotsOk s.lookups) :
    SlotsOk s'.lookups := by
  match run with
  | .refunded (remove := remove) .. | .owned (remove := remove) .. =>
    obtain ⟨_, _, steps⟩ := (DnsEffect.Lookup.remove_handle_effect _ _ _ _).mp remove
    exact remove_handle_slots steps h

theorem qsend_drop_owned (h h' : U64) (d : Dns.Endpoint) (now : Nat) (x : Queued) :
    (if (!ownedBy x h) = true then qsendOf h' d now x else none) =
      if h' = h then none else qsendOf h' d now x := by
  cases x with
  | Query hq r id q opt =>
    cases r with
    | Udp loc rem =>
      by_cases hh : hq = h <;> by_cases hh' : h' = h <;> simp_all [ownedBy, qsendOf]
    | Tcp k => by_cases hh : hq = h <;> by_cases hh' : h' = h <;> simp [ownedBy, qsendOf, hh, hh']
  | Failed hf w => by_cases hh' : h' = h <;> by_cases hh : hf = h <;> simp [ownedBy, qsendOf, hh, hh']
  | _ => by_cases hh' : h' = h <;> simp [ownedBy, qsendOf, hh']

theorem qsends_drop_owned (h h' : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued) :
    (xs.filter fun x => !ownedBy x h).filterMap (qsendOf h' d now) =
      if h' = h then [] else xs.filterMap (qsendOf h' d now) := by
  induction xs with
  | nil => split <;> rfl
  | cons x xs ih =>
    have hp := qsend_drop_owned h h' d now x
    rw [List.filter_cons]
    by_cases hx : (!ownedBy x h) = true
    · simp only [hx, ↓reduceIte] at hp ⊢
      rw [List.filterMap_cons, List.filterMap_cons, ih, hp]
      by_cases hh : h' = h
      · simp [hh]
      · simp only [hh, ↓reduceIte]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rw [ih, List.filterMap_cons]
      by_cases hh : h' = h
      · simp [hh]
      · simp only [hh, ↓reduceIte] at hp ⊢
        rw [← hp]

theorem countP_drop_owned (h hh : U64) (xs : List Queued) :
    (xs.filter fun x => !ownedBy x h).countP (qIs hh) = if hh = h then 0 else xs.countP (qIs hh) := by
  induction xs with
  | nil => split <;> rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases x with
    | Query hq r id q opt =>
      by_cases h1 : hq = h <;> by_cases h2 : hh = h <;>
        simp_all [ownedBy, qIs, List.countP_cons]
    | Failed hf w =>
      by_cases h1 : hf = h <;> simp_all [ownedBy, qIs, List.countP_cons]
    | _ => simp_all [ownedBy, qIs, List.countP_cons]

theorem countP_filter_of {α : Type} (f g : α → Bool) (xs : List α)
    (h : ∀ y, f y = false → g y = false) : (xs.filter f).countP g = xs.countP g := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter_cons, List.countP_cons]
    split
    · rw [List.countP_cons, ih]
    · rename_i hfy
      rw [h y (by simpa using hfy), ih]; simp

/-- What a cancel leaves in the queue (`ys`) against what was there (`xs`). -/
structure CancelQueue (s : Dns L S A C Q P X) (handle : U64) (xs ys : List Queued) : Prop where
  sub : ∀ y ∈ ys, y ∈ xs
  noQuery : ∀ route id q opt, Queued.Query handle route id q opt ∉ ys
  sends : ∀ hh d t, ys.filterMap (qsendOf hh d t) =
    if hh = handle then [] else xs.filterMap (qsendOf hh d t)
  counts : ∀ hh, ys.countP (qIs hh) = if hh = handle then 0 else xs.countP (qIs hh)
  tcp : ∀ hh d, hh ≠ handle → ys.countP (qTcpTo s hh d) = xs.countP (qTcpTo s hh d)

theorem cancel_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (handle : U64) (h : K m tr s) :
    Ok (Dns.cancel s handle) (K m tr) := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h.holds
  obtain ⟨hlive, hlv, hnl⟩ := cancel_retracts s s' handle xs hxs h.inv.slots.count_le h'
  have run := (DnsEffect.Lib.dns_cancel_effect s s' handle).mp h'
  have hnow : s'.now = s.now := run.same .now (by decide)
  have hcfg : s'.config = s.config := run.same .config (by decide)
  have hcs : s'.connections = s.connections := run.same .connections (by decide)
  have hcc : s'.connection_count = s.connection_count := run.same .connection_count (by decide)
  have hsl : SlotsOk s'.lookups := cancel_slots run h.inv.slots
  -- the queue: the old one without what the cancel takes back, and no query of `handle`
  have hq : ∀ ys, QueueProofs.Holds s'.output ys → CancelQueue s handle xs ys := by
    intro ys hys
    have hfl : ∀ (f : Queued → Bool), (∀ y, f y = false → ∀ hh d, hh ≠ handle → qTcpTo s hh d y = false) →
        ∀ hh d, hh ≠ handle → (xs.filter f).countP (qTcpTo s hh d) = xs.countP (qTcpTo s hh d) :=
      fun f hf hh d hne => countP_filter_of _ _ xs (fun y hy => hf y hy hh d hne)
    by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = handle
    · rw [QueueProofs.holds_unique _ _ _ hys (hlv hl')]
      refine {
        sub := fun y hy => (List.mem_filter.mp hy).1
        noQuery := fun route id q opt hm => ?_
        sends := fun hh d t => qsends_drop_query _ _ _ _ _
        counts := fun hh => countP_drop_query _ _ _
        tcp := hfl _ (fun y hy hh d hne => ?_) }
      · have := (List.mem_filter.mp hm).2
        simp [queryOf] at this
      · cases y with
        | Query h' r id' q' o' =>
          simp only [queryOf, Bool.not_eq_false', decide_eq_true_eq] at hy
          subst hy
          cases r <;> simp [qTcpTo, hne, Ne.symm hne]
        | _ => simp [qTcpTo]
    · have hn : ∀ p ∈ live s.lookups, p.request.handle ≠ handle :=
        fun p hp he => hl' ⟨p, hp, he⟩
      rw [QueueProofs.holds_unique _ _ _ hys (hnl hn)]
      refine {
        sub := fun y hy => (List.mem_filter.mp hy).1
        noQuery := fun route id q opt hm => ?_
        sends := fun hh d t => qsends_drop_owned _ _ _ _ _
        counts := fun hh => countP_drop_owned _ _ _
        tcp := hfl _ (fun y hy hh d hne => ?_) }
      · obtain ⟨p, hp, pq⟩ := h.inv.queries xs hxs handle route id q opt (List.mem_filter.mp hm).1
        have hph := pq.handle
        exact absurd hph (hn p hp)
      · cases y with
        | Query h' r id' q' o' =>
          simp only [ownedBy, Bool.not_eq_false', decide_eq_true_eq] at hy
          subst hy
          cases r <;> simp [qTcpTo, hne, Ne.symm hne]
        | _ => simp [qTcpTo]
  have hkeep : ∀ x ∈ live s'.lookups, x ∈ live s.lookups ∧ x.request.handle ≠ handle := by
    intro x hx
    rw [hlive] at hx
    obtain ⟨hx, hk⟩ := List.mem_filter.mp hx
    exact ⟨hx, by simpa [keeps] using hk⟩
  have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hcs, hcc]
  have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
    intro hh d; funext x; cases x with
    | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
    | _ => rfl
  refine ⟨inv2_frame h.inv (.dns .lookups :: .live :: .dns .output :: Inv2Part.unread) (by inv2_same) (fun f hf => ?_), ?_⟩
  · cases f with
    | slots => exact hsl
    | handles => dsimp only [Inv2Fld.holds]; rw [hlive]; exact h.inv.handles.filter _
    | begun => intro x hx; exact h.inv.begun x (hkeep x hx).1
    | servers => intro x hx; exact h.inv.servers x (hkeep x hx).1
    | queries =>
      intro ys hys hh route id q opt hm
      have hin := (hq ys hys).sub; have hno := (hq ys hys).noQuery
      obtain ⟨x, hx, xq⟩ := h.inv.queries xs hxs hh route id q opt (hin _ hm)
      have hxh := xq.handle
      refine ⟨x, ?_, xq⟩
      rw [hlive]
      refine List.mem_filter.mpr ⟨hx, ?_⟩
      have hne : hh ≠ handle := fun he => by subst he; exact hno route id q opt hm
      simp [keeps, hxh, hne]
    | backoff =>
      intro ys hys hh d
      have hf := (hq ys hys).sends
      have := h.inv.backoff xs hxs hh d
      unfold recordOfServer at this ⊢
      rw [hnow, hf]
      split
      · rw [List.append_nil]; exact BOk.prefix this
      · exact this
    | armed =>
      intro ys hys x hx j hj hjc t0 ht0
      have hf := (hq ys hys).sends
      obtain ⟨hx, hne⟩ := hkeep x hx
      unfold recordOfServer at ht0
      rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)] at ht0
      exact h.inv.armed xs hxs x hx j hj hjc t0 (by unfold recordOfServer; exact ht0)
    | counted =>
      intro ys hys x hx j hj hjc
      have hf := (hq ys hys).sends
      obtain ⟨hx, hne⟩ := hkeep x hx
      have := h.inv.counted xs hxs x hx j hj hjc
      unfold recordOfServer at this ⊢
      rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact this
    | strays =>
      intro ys hys x hx d hd
      have hf := (hq ys hys).sends
      obtain ⟨hx, hne⟩ := hkeep x hx
      have := h.inv.strays xs hxs x hx d hd
      unfold recordOfServer at this ⊢
      rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact this
    | sendsCap =>
      intro x hx j hj hjc
      rw [hcfg]
      exact h.inv.sendsCap x (hkeep x hx).1 j hj hjc
    | capped =>
      intro ys hys hh d hnl
      have hf := (hq ys hys).sends
      unfold recordOfServer
      rw [hnow, hf, hcfg]
      split
      · rename_i hhe
        subst hhe
        rw [List.append_nil]
        by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = hh
        · obtain ⟨p, hp, hph⟩ := hl'
          have := h.inv.live_capped xs hxs p hp d
          rw [hph] at this
          unfold recordOfServer at this
          exact Nat.le_trans (sendCount_le_append _ _) this
        · have := h.inv.capped xs hxs hh d (fun p hp he => hl' ⟨p, hp, he⟩)
          unfold recordOfServer at this
          exact Nat.le_trans (sendCount_le_append _ _) this
      · rename_i hhe
        have := h.inv.capped xs hxs hh d (fun p hp hph => by
          refine hnl p ?_ hph
          rw [hlive]
          refine List.mem_filter.mpr ⟨hp, ?_⟩
          have hne : p.request.handle ≠ handle := fun he => hhe (hph ▸ he)
          simp [keeps, hne])
        unfold recordOfServer at this
        exact this
    | worked =>
      intro ys hys x hx
      have hc := (hq ys hys).counts
      obtain ⟨hx, hne⟩ := hkeep x hx
      have := h.inv.worked xs hxs x hx
      rw [hcfg]
      unfold workOf at this ⊢
      rw [hc, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact this
    | workCap =>
      intro ys hys hh hnl
      have hc := (hq ys hys).counts
      rw [hcfg]
      unfold workOf
      rw [hc]
      split
      · rename_i hhe
        subst hhe
        by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = hh
        · obtain ⟨p, hp, hph⟩ := hl'
          have := h.inv.worked xs hxs p hp
          rw [hph] at this
          unfold workOf at this
          omega
        · have := h.inv.workCap xs hxs hh (fun p hp he => hl' ⟨p, hp, he⟩)
          unfold workOf at this
          omega
      · rename_i hhe
        have := h.inv.workCap xs hxs hh (fun p hp hph => by
          refine hnl p ?_ hph
          rw [hlive]
          refine List.mem_filter.mpr ⟨hp, ?_⟩
          have hne : p.request.handle ≠ handle := fun he => hhe (hph ▸ he)
          simp [keeps, hne])
        unfold workOf at this
        exact this
    | rowsGood => intro x hx; rw [hcfg]; exact h.inv.rowsGood x (hkeep x hx).1
    | countedGe =>
      intro ys hys x hx j hj hjc
      have hf := (hq ys hys).sends
      obtain ⟨hx, hne⟩ := hkeep x hx
      have := h.inv.countedGe xs hxs x hx j hj hjc
      unfold recordOfServer at this ⊢
      rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact this
    | optOk =>
      intro ys hys x hx hreq
      have hin := (hq ys hys).sub
      obtain ⟨h1, h2⟩ := h.inv.optOk xs hxs x (hkeep x hx).1 hreq
      exact ⟨h1, fun r id q opt hm => h2 r id q opt (hin _ hm)⟩
    | fails =>
      intro ys hys hh why hm
      have hin := (hq ys hys).sub
      rw [hcfg, hnow]; exact h.inv.fails xs hxs hh why (hin _ hm)
    | tcpGe =>
      intro ys hys x hx j hj hjc
      have hct := (hq ys hys).tcp
      obtain ⟨hx, hne⟩ := hkeep x hx
      rw [hqt, hct _ _ hne]
      exact h.inv.tcpGe xs hxs x hx j hj hjc
    | _ => exact absurd hf (by decide)
  · by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = handle
    · exact ⟨_, hlv hl'⟩
    · exact ⟨_, hnl (fun p hp he => hl' ⟨p, hp, he⟩)⟩

end DnsResolverLog
