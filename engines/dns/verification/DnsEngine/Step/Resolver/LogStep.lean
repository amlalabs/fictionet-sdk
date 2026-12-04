import DnsEngine.Lemmas.Resolver.LogStepUnsent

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
  ⟨Inv2.frame h.1 (by rw [hl]; exact h.1.slots) (by rw [hl]) hn (QKeep.same ho) hcfg hconn,
    by unfold QHolds; rw [ho]; exact h.2⟩

/-- `any_loop` that says no: no row from `at_` passes the test. -/
theorem any_loop_false {T K : Type} {N : Usize} (inst : table.Test K T) (rows : Array T N)
    (count : Usize) (test : K) :
    ∀ (n : Nat) (at_ : Usize), at_.val + n = count.val →
      table.any_loop inst rows count test at_ = ok false →
      ∀ i (hi : i < N.val), at_.val ≤ i → i < count.val →
        inst.test test (rows.val[i]'(by rw [rows.property]; exact hi)) ≠ ok true := by
  intro n
  induction n with
  | zero => intro at_ hn _ i hi h1 h2; omega
  | succ n ih =>
    intro at_ hn h i hi h1 h2
    have hlt : at_ < count := by scalar_tac
    obtain ⟨a1, ha1, hv⟩ := usize_add1 at_ (by scalar_tac)
    unfold table.any_loop at h
    simp only [hlt, ↓reduceIte] at h
    split at h
    · rename_i hN
      have hNv : at_.val < N.val := by scalar_tac
      have hidx : Array.index_usize rows at_ = ok (rows.val[at_.val]'(by rw [rows.property]; exact hNv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show at_.val < rows.val.length by rw [rows.property]; exact hNv)]
      rw [hidx, bind_ok] at h
      obtain ⟨b, hb, h⟩ := DnsResolverInv.bind_eq_ok.mp h
      split at h
      · rw [ok_eq_ok] at h; cases h
      · rename_i hbf
        rw [ha1, bind_ok] at h
        by_cases he : i = at_.val
        · subst he; rw [hb]; intro hh; rw [ok_eq_ok] at hh; exact hbf hh
        · exact ih a1 (by omega) h i hi (by omega) h2
    · rename_i hN
      rw [ha1, bind_ok] at h
      by_cases he : i = at_.val
      · subst he; exact absurd (by scalar_tac) hN
      · exact ih a1 (by omega) h i hi (by omega) h2

theorem remove_opening_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (loc remote : Endpoint) (h : K m tr s) :
    Ok (Dns.remove_opening s loc remote) (K m tr) := by
  intro s' h'
  unfold Dns.remove_opening at h'
  ok_simp h'
  obtain ⟨i, a, -, rfl⟩ := h'
  exact h.same rfl rfl rfl

/-- RFC 7766 6: a connection key names one connection; an established notice
for a live key is ignored (board ruling), so the live keys stay distinct, and
every live connection keeps its remote end. -/
theorem established_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (c : Connection) (h : K m tr s) :
    Ok (Dns.established s c) (K m tr) := by
  intro s' h'
  unfold Dns.established at h'
  ok_simp h'
  obtain ⟨b, hb, i, _hr18⟩ := h'; obtain ⟨a, hia, h'⟩ := _hr18
  refine remove_opening_K _ _ _ ?_ s' h'
  split at hia
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨hcC, hbf⟩ := hc
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    ok_simp hia
    obtain ⟨a1, ha1, i1, _hr17⟩ := hia; obtain ⟨hi1, hh⟩ := _hr17
    rw [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hcCv : s.connection_count.val < C.val := by scalar_tac
    have hav := DnsResolverInv.arr_update _ _ _ _ hcCv ha1
    have hi1v := DnsResolverInv.usize_succ hi1
    have hcon : connsOf { s with connection_count := i1, connections := a1 } = connsOf s ++ [c] := by
      unfold connsOf
      simp only
      rw [hav, hi1v, DnsResolverInv.take_set_succ _ _ _ (by rw [s.connections.property]; exact hcCv)]
    have hfresh : ∀ c' ∈ connsOf s, c'.key ≠ c.key := by
      intro c' hc' he
      unfold Dns.has_connection table.any at hb
      unfold connsOf at hc'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
      have hkl : k < s.connection_count.val ∧ k < C.val := by
        simp [s.connections.property] at hk; exact ⟨by omega, by omega⟩
      have := any_loop_false _ s.connections s.connection_count c.key s.connection_count.val 0#usize
        (by simp) hb k hkl.2 (by simp) hkl.1
      apply this
      rw [List.getElem_take] at he
      simp [table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test, he]
    have hkeys : (connsOf { s with connection_count := i1, connections := a1 }).Pairwise
        (fun a b => a.key ≠ b.key) := by
      rw [hcon, List.pairwise_append]
      exact ⟨h.1.keysOk, List.pairwise_singleton _ _, fun x hx y hy => by
        simp at hy; subst hy; exact hfresh x hx⟩
    refine ⟨Inv2.conns h.1 i1 a1 hkeys (fun xs hxs x hx hh r id q o hxe d hd => ?_), h.2⟩
    cases r with
    | Udp l rm => exact hd
    | Tcp k =>
      by_cases hex : ∃ c' ∈ connsOf s, c'.key = k
      · obtain ⟨c', hc', rfl⟩ := hex
        have hc'' : c' ∈ connsOf { s with connection_count := i1, connections := a1 } := by
          rw [hcon]; exact List.mem_append_left _ hc'
        rw [srcOf_conn _ hkeys c' hc'', ← srcOf_conn _ h.1.keysOk c' hc']
        exact hd
      · rw [srcOf_none _ k (fun c' hc' he => hex ⟨c', hc', he⟩)] at hd
        cases hd
  · rw [ok_eq_ok, Prod.mk.injEq] at hia
    obtain ⟨rfl, rfl⟩ := hia
    exact h

theorem abort_K {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (key : U64) (hi : Inv cfg d s)
    (h : K m tr s) :
    Ok (Dns.abort_connection s key) (K m tr) := by
  intro s' h'
  unfold Dns.abort_connection at h'
  ok_simp h'
  obtain ⟨b, _, b1, _hr16⟩ := h'; obtain ⟨-, h'⟩ := _hr16
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, h'⟩ := h'
    exact K.enqueue_nf _ _ rfl rfl (lose_connection_K s key hi h s1 hs1) s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem spend_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : K m tr s) (hp : LivePos s at_ slot) :
    Ok (retry.Dns.spend s slot) (K m tr) := by
  intro s' h'
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  split at h'
  · ok_simp h'
    obtain ⟨i, hi, i1, _hr15⟩ := h'; obtain ⟨-, rfl⟩ := _hr15
    refine h.write at_ slot hp hsL _ ?_ rfl rfl rfl
    exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := (by have := DnsResolverInv.u32_pred hi; simp only; omega) }
  · rw [ok_eq_ok] at h'; subst h'
    exact h.write at_ slot hp hsL _ {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }
      (by rw [DnsEngineTakeReplyServer.set_same _ slot _ (List.getElem?_eq_getElem _)]) rfl rfl

theorem reduce_udp_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (handle : U64) (size : U16) (h : K m tr s) :
    Ok (Dns.reduce_udp s handle size) (K m tr) := by
  intro s' h'
  unfold Dns.reduce_udp at h'
  ok_simp h'
  obtain ⟨at_, -, h'⟩ := h'
  split at h'
  · rename_i hat
    ok_simp h'
    obtain ⟨slot, hslot, h'⟩ := h'
    have hp : LivePos s at_ slot := ⟨by scalar_tac, hslot⟩
    split at h'
    · ok_simp h'
      obtain ⟨p, _, allowed, _hr14⟩ := h'; obtain ⟨-, h'⟩ := _hr14
      split at h'
      · unfold Dns.reduce_row at h'
        ok_simp h'
        obtain ⟨row, back, hmut, h'⟩ := h'
        obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
        refine spend_K _ at_ slot ?_ ?_ s' h'
        · refine h.write at_ slot hp hsL _ ?_ rfl rfl rfl
          exact {
            request := rfl,
            current := rfl,
            server_next := rfl,
            udp_sends := rfl,
            remaining_le := Nat.le_refl _ }
        · exact hp.congr rfl rfl
      · rw [ok_eq_ok] at h'; subst h'; exact h
    · rw [ok_eq_ok] at h'; subst h'; exact h
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## A cancel -/

theorem remove_handle_loop_slots (handle : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (credits : U64) (at_ : Usize),
      Ok (lookup.remove_handle_loop sl handle credits at_)
        (fun r => SlotsOk sl → SlotsOk ({ rows := r.1, order := r.2.1, count := r.2.2.1 } :
          slots.Slots (Pending S A) L)) := by
  apply lookup.remove_handle_loop.fixpoint_induct handle
    (motive := fun f => ∀ (sl : slots.Slots (Pending S A) L) credits at_, Ok (f sl credits at_)
      (fun r => SlotsOk sl → SlotsOk ({ rows := r.1, order := r.2.1, count := r.2.2.1 } :
        slots.Slots (Pending S A) L)))
  · exact Ok.admissible3 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize × U64)
      (fun sl _ _ r => SlotsOk sl → SlotsOk ({ rows := r.1, order := r.2.1, count := r.2.2.1 } :
        slots.Slots (Pending S A) L))
  · intro f ih sl credits at_ r h hs
    dsimp only at h
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨slot, _, c1, _hr12⟩ := h; obtain ⟨_, sl1, hsl1, _hr13⟩ := _hr12
      obtain ⟨at1, -, h⟩ := _hr13
      exact ih sl1 c1 at1 r h (remove_at_live _ _ _ hs at_ (by scalar_tac) hsl1).1
    · rw [ok_eq_ok] at h; subst h; exact hs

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

structure CancelFrame (s s' : Dns L S A C Q P X) (handle : U64) : Prop where
  now : s'.now = s.now
  config : s'.config = s.config
  connections : s'.connections = s.connections
  connection_count : s'.connection_count = s.connection_count
  lookups_loop : ∃ at0 res, lookup.remove_handle_loop s.lookups handle 0#u64 at0 = ok res ∧
    s'.lookups = ({ rows := res.1, order := res.2.1, count := res.2.2.1 } :
      slots.Slots (Pending S A) L)

theorem cancel_frame (s s' : Dns L S A C Q P X) (handle : U64)
    (h : Dns.cancel s handle = ok s') :
    CancelFrame s s' handle := by
  unfold Dns.cancel lookup.remove_handle at h
  obtain ⟨⟨credits, sl⟩, hrh, h⟩ := DnsResolverInv.bind_eq_ok.mp h
  obtain ⟨at0, -, hloop⟩ := DnsResolverInv.bind_eq_ok.mp hrh
  obtain ⟨res, hres, hmk⟩ := DnsResolverInv.bind_eq_ok.mp hloop
  obtain ⟨rows, order, count, cr⟩ := res
  have hmk' : (ok (cr, ({ rows := rows, order := order, count := count } :
      slots.Slots (Pending S A) L)) : Result _) = ok (credits, sl) := hmk
  simp only [ok.injEq, Prod.mk.injEq] at hmk'
  obtain ⟨-, rfl⟩ := hmk'
  by_cases hc : credits > 0#u64
  · simp only [Aeneas.Std.uncurry_apply_pair, hc, ↓reduceIte] at h
    obtain ⟨i, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    obtain ⟨q, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    rw [ok_eq_ok] at h; subst h
    exact {
      now := rfl, config := rfl, connections := rfl, connection_count := rfl,
      lookups_loop := ⟨at0, _, hres, rfl⟩ }
  · simp only [Aeneas.Std.uncurry_apply_pair, hc, ↓reduceIte] at h
    obtain ⟨q, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    rw [ok_eq_ok] at h; subst h
    exact {
      now := rfl, config := rfl, connections := rfl, connection_count := rfl,
      lookups_loop := ⟨at0, _, hres, rfl⟩ }

theorem cancel_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (handle : U64) (h : K m tr s) :
    Ok (Dns.cancel s handle) (K m tr) := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h.2
  obtain ⟨hlive, hlv, hnl⟩ := cancel_retracts s s' handle xs hxs h.1.slots.1 h'
  have _hcf := cancel_frame s s' handle h'
  have hnow := _hcf.now; have hcfg := _hcf.config; have hcs := _hcf.connections; have hcc := _hcf.connection_count
  obtain ⟨at0, res, hres, hl⟩ := _hcf.lookups_loop
  have hsl : SlotsOk s'.lookups := by
    rw [hl]; exact remove_handle_loop_slots handle s.lookups 0#u64 at0 res hres h.1.slots
  -- the queue: the old one without what the cancel takes back, and no query of `handle`
  have hq : ∀ ys, QueueProofs.Holds s'.output ys →
      (∀ y ∈ ys, y ∈ xs) ∧ (∀ route id q opt, Queued.Query handle route id q opt ∉ ys) ∧
      (∀ hh d t, ys.filterMap (qsendOf hh d t) =
        if hh = handle then [] else xs.filterMap (qsendOf hh d t)) ∧
      (∀ hh, ys.countP (qIs hh) = if hh = handle then 0 else xs.countP (qIs hh)) ∧
      ∀ hh d, hh ≠ handle → ys.countP (qTcpTo s hh d) = xs.countP (qTcpTo s hh d) := by
    intro ys hys
    have hfl : ∀ (f : Queued → Bool), (∀ y, f y = false → ∀ hh d, hh ≠ handle → qTcpTo s hh d y = false) →
        ∀ hh d, hh ≠ handle → (xs.filter f).countP (qTcpTo s hh d) = xs.countP (qTcpTo s hh d) :=
      fun f hf hh d hne => countP_filter_of _ _ xs (fun y hy => hf y hy hh d hne)
    by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = handle
    · rw [QueueProofs.holds_unique _ _ _ hys (hlv hl')]
      refine ⟨fun y hy => (List.mem_filter.mp hy).1, fun route id q opt hm => ?_, fun hh d t => qsends_drop_query _ _ _ _ _, ⟨fun hh => countP_drop_query _ _ _, hfl _ (fun y hy hh d hne => ?_)⟩⟩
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
      refine ⟨fun y hy => (List.mem_filter.mp hy).1, fun route id q opt hm => ?_, fun hh d t => qsends_drop_owned _ _ _ _ _, ⟨fun hh => countP_drop_owned _ _ _, hfl _ (fun y hy hh d hne => ?_)⟩⟩
      · obtain ⟨p, hp, hph, -⟩ := h.1.queries xs hxs handle route id q opt (List.mem_filter.mp hm).1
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
  refine ⟨inv2_frame h.1 (.dns .lookups :: .live :: .dns .output :: Inv2Part.unread) (by inv2_same) (fun f hf => ?_), ?_⟩
  · cases f with
    | slots => exact hsl
    | handles => dsimp only [Inv2Fld.holds]; rw [hlive]; exact h.1.handles.filter _
    | begun => intro x hx; exact h.1.begun x (hkeep x hx).1
    | servers => intro x hx; exact h.1.servers x (hkeep x hx).1
    | queries =>
      intro ys hys hh route id q opt hm
      obtain ⟨hin, hno, _, _hr4⟩ := hq ys hys; obtain ⟨-, -⟩ := _hr4
      obtain ⟨x, hx, hxh, _hr3⟩ := h.1.queries xs hxs hh route id q opt (hin _ hm)
      obtain ⟨hxq, hxr⟩ := _hr3
      refine ⟨x, ?_, hxh, ⟨hxq, hxr⟩⟩
      rw [hlive]
      refine List.mem_filter.mpr ⟨hx, ?_⟩
      have hne : hh ≠ handle := fun he => by subst he; exact hno route id q opt hm
      simp [keeps, hxh, hne]
    | backoff =>
      intro ys hys hh d
      obtain ⟨_, _, hf, _hr2⟩ := hq ys hys; obtain ⟨-, -⟩ := _hr2
      have := h.1.backoff xs hxs hh d
      unfold recordOfServer at this ⊢
      rw [hnow, hf]
      split
      · rw [List.append_nil]; exact BOk.prefix this
      · exact this
    | armed =>
      intro ys hys x hx j hj hjc t0 ht0
      obtain ⟨_, _, hf, _hr1⟩ := hq ys hys; obtain ⟨-, -⟩ := _hr1
      obtain ⟨hx, hne⟩ := hkeep x hx
      unfold recordOfServer at ht0
      rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)] at ht0
      exact h.1.armed xs hxs x hx j hj hjc t0 (by unfold recordOfServer; exact ht0)
    | counted =>
      intro ys hys x hx j hj hjc
      obtain ⟨_, _, hf, _hr7⟩ := hq ys hys; obtain ⟨-, -⟩ := _hr7
      obtain ⟨hx, hne⟩ := hkeep x hx
      have := h.1.counted xs hxs x hx j hj hjc
      unfold recordOfServer at this ⊢
      rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact this
    | strays =>
      intro ys hys x hx d hd
      obtain ⟨_, _, hf, _hr6⟩ := hq ys hys; obtain ⟨-, -⟩ := _hr6
      obtain ⟨hx, hne⟩ := hkeep x hx
      have := h.1.strays xs hxs x hx d hd
      unfold recordOfServer at this ⊢
      rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact this
    | sendsCap =>
      intro x hx j hj hjc
      rw [hcfg]
      exact h.1.sendsCap x (hkeep x hx).1 j hj hjc
    | capped =>
      intro ys hys hh d hnl
      obtain ⟨_, _, hf, _hr5⟩ := hq ys hys; obtain ⟨-, -⟩ := _hr5
      unfold recordOfServer
      rw [hnow, hf, hcfg]
      split
      · rename_i hhe
        subst hhe
        rw [List.append_nil]
        by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = hh
        · obtain ⟨p, hp, hph⟩ := hl'
          have := h.1.live_capped xs hxs p hp d
          rw [hph] at this
          unfold recordOfServer at this
          exact Nat.le_trans (sendCount_le_append _ _) this
        · have := h.1.capped xs hxs hh d (fun p hp he => hl' ⟨p, hp, he⟩)
          unfold recordOfServer at this
          exact Nat.le_trans (sendCount_le_append _ _) this
      · rename_i hhe
        have := h.1.capped xs hxs hh d (fun p hp hph => by
          refine hnl p ?_ hph
          rw [hlive]
          refine List.mem_filter.mpr ⟨hp, ?_⟩
          have hne : p.request.handle ≠ handle := fun he => hhe (hph ▸ he)
          simp [keeps, hne])
        unfold recordOfServer at this
        exact this
    | worked =>
      intro ys hys x hx
      obtain ⟨_, _, _, _hr9⟩ := hq ys hys; obtain ⟨hc, -⟩ := _hr9
      obtain ⟨hx, hne⟩ := hkeep x hx
      have := h.1.worked xs hxs x hx
      rw [hcfg]
      unfold workOf at this ⊢
      rw [hc, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact this
    | workCap =>
      intro ys hys hh hnl
      obtain ⟨_, _, _, _hr8⟩ := hq ys hys; obtain ⟨hc, -⟩ := _hr8
      rw [hcfg]
      unfold workOf
      rw [hc]
      split
      · rename_i hhe
        subst hhe
        by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = hh
        · obtain ⟨p, hp, hph⟩ := hl'
          have := h.1.worked xs hxs p hp
          rw [hph] at this
          unfold workOf at this
          omega
        · have := h.1.workCap xs hxs hh (fun p hp he => hl' ⟨p, hp, he⟩)
          unfold workOf at this
          omega
      · rename_i hhe
        have := h.1.workCap xs hxs hh (fun p hp hph => by
          refine hnl p ?_ hph
          rw [hlive]
          refine List.mem_filter.mpr ⟨hp, ?_⟩
          have hne : p.request.handle ≠ handle := fun he => hhe (hph ▸ he)
          simp [keeps, hne])
        unfold workOf at this
        exact this
    | rowsGood => intro x hx; rw [hcfg]; exact h.1.rowsGood x (hkeep x hx).1
    | countedGe =>
      intro ys hys x hx j hj hjc
      obtain ⟨_, _, hf, _hr11⟩ := hq ys hys; obtain ⟨-, -⟩ := _hr11
      obtain ⟨hx, hne⟩ := hkeep x hx
      have := h.1.countedGe xs hxs x hx j hj hjc
      unfold recordOfServer at this ⊢
      rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact this
    | optOk =>
      intro ys hys x hx hreq
      obtain ⟨hin, -⟩ := hq ys hys
      obtain ⟨h1, h2⟩ := h.1.optOk xs hxs x (hkeep x hx).1 hreq
      exact ⟨h1, fun r id q opt hm => h2 r id q opt (hin _ hm)⟩
    | fails =>
      intro ys hys hh why hm
      obtain ⟨hin, -⟩ := hq ys hys
      rw [hcfg, hnow]; exact h.1.fails xs hxs hh why (hin _ hm)
    | tcpGe =>
      intro ys hys x hx j hj hjc
      obtain ⟨_, _, _, _hr10⟩ := hq ys hys; obtain ⟨-, hct⟩ := _hr10
      obtain ⟨hx, hne⟩ := hkeep x hx
      rw [hqt, hct _ _ hne]
      exact h.1.tcpGe xs hxs x hx j hj hjc
    | _ => exact absurd hf (by decide)
  · by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = handle
    · exact ⟨_, hlv hl'⟩
    · exact ⟨_, hnl (fun p hp he => hl' ⟨p, hp, he⟩)⟩

end DnsResolverLog
