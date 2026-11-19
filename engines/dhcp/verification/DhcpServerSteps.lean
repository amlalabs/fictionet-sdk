import DhcpServerView

/-! # The server's restart, clock, storage completion and drain

Two-sided theorems for the translated `Server::new`, `tick`, `stored`,
`drain` and `room` (`engines/dhcp/src/server.rs`) against
`serverInitial` and the `tick`, `stored`, `drainEmpty`, `drain` and
`drainStore` rules of `ServerTransition`. A call either takes an allowed
transition to the state the result stands for, or refuses with the state
unchanged, and then the spec has no transition (`stored`) or the action
is past the machine domain (`tick` past `LIMIT`, decision 1). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w32 limit reached_spec limit_eq)

namespace DhcpServer

/-! ## The binding rule of `serverTick` -/

/-- `serverTick`'s binding rule on one Rust binding. -/
def expireOne (now : U64) (b : server.Binding) : server.Binding :=
  if DhcpEngineSpec.reached now.val (b.expires.map (·.val)) then
    { b with activity := .Inactive }
  else b

/-- `serverTick`'s binding rule on one spec binding. -/
def specExpire (now : Nat) (b : DhcpEngineSpec.Binding) : DhcpEngineSpec.Binding :=
  if DhcpEngineSpec.reached now b.expires then { b with active := false } else b

theorem binding_expireOne (now : U64) (b : server.Binding) :
    binding (expireOne now b) = specExpire now.val (binding b) := by
  unfold expireOne specExpire
  cases hr : DhcpEngineSpec.reached now.val (b.expires.map (·.val)) <;>
    simp [binding, active, hr]

theorem slice_len {α : Type} (s : Slice α) : (Slice.len s).val = s.val.length := by simp

/-- The loop of `expire_bindings` applies the rule to every binding from
`i` on. -/
theorem expire_loop_spec (now : U64) :
    ∀ (k : Nat) (bs : Slice server.Binding) (i : Usize), bs.val.length - i.val ≤ k →
      ∃ bs', server.expire_bindings_loop bs now i = ok bs' ∧
        ∀ j, bs'.val[j]? = (bs.val[j]?).map (fun b => if j < i.val then b else expireOne now b) := by
  intro k
  induction k with
  | zero =>
    intro bs i hk
    have hge : ¬ i < Slice.len bs := by
      rw [UScalar.lt_equiv, slice_len]
      omega
    refine ⟨bs, ?_, ?_⟩
    · rw [server.expire_bindings_loop]
      simp only [hge, ↓reduceIte]
    · intro j
      cases hj : bs.val[j]? with
      | none => rfl
      | some b =>
        have : j < bs.val.length := (List.getElem?_eq_some_iff.mp hj).1
        simp only [Option.map_some]
        simp [show j < i.val by omega]
  | succ k ih =>
    intro bs i hk
    have hp := bs.property
    by_cases hi : i.val < bs.val.length
    · have hlt : i < Slice.len bs := by
        rw [UScalar.lt_equiv, slice_len]
        exact hi
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec bs i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hxi : bs.val[i.val]? = some x := by rw [hxv]; simp
      by_cases hr : DhcpEngineSpec.reached now.val (x.expires.map (·.val)) = true
      · obtain ⟨⟨y, back⟩, hm, hy, hback⟩ := ok_of_spec (Slice.index_mut_usize_spec bs i hi)
        have hset := Slice.set_val_eq bs i { y with activity := server.Activity.Inactive }
        obtain ⟨bs', hl, hv⟩ := ih (bs.set i { y with activity := server.Activity.Inactive }) i2
          (by simp only [hset, List.length_set]; omega)
        refine ⟨bs', ?_, ?_⟩
        · rw [server.expire_bindings_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok, reached_spec, hr, hm, hi2, hback]
          exact hl
        · intro j
          rw [hv j, hset]
          by_cases e : j = i.val
          · subst e
            rw [List.getElem?_set_self hi, hxi]
            rw [hy, ← hxv]
            simp [expireOne, hr, show i.val < i2.val by omega]
          · rw [List.getElem?_set_ne (Ne.symm e)]
            cases bs.val[j]? with
            | none => rfl
            | some b =>
              simp only [Option.map_some, Option.some.injEq]
              by_cases hj : j < i.val
              · simp [show j < i2.val by omega, hj]
              · simp [show ¬ j < i2.val by omega, hj]
      · obtain ⟨bs', hl, hv⟩ := ih bs i2 (by omega)
        refine ⟨bs', ?_, ?_⟩
        · rw [server.expire_bindings_loop]
          have hr' : DhcpEngineSpec.reached now.val (x.expires.map (·.val)) = false := by
            simpa using hr
          simp only [hlt, ↓reduceIte, hx, bind_ok, reached_spec, hr', Bool.false_eq_true, hi2]
          exact hl
        · intro j
          rw [hv j]
          by_cases e : j = i.val
          · subst e
            rw [hxi]
            have hr' : DhcpEngineSpec.reached now.val (x.expires.map (·.val)) = false := by
              simpa using hr
            simp [expireOne, hr', show i.val < i2.val by omega]
          · cases bs.val[j]? with
            | none => rfl
            | some b =>
              simp only [Option.map_some, Option.some.injEq]
              by_cases hj : j < i.val
              · simp [show j < i2.val by omega, hj]
              · simp [show ¬ j < i2.val by omega, hj]
    · have hge : ¬ i < Slice.len bs := by
        rw [UScalar.lt_equiv, slice_len]
        omega
      refine ⟨bs, ?_, ?_⟩
      · rw [server.expire_bindings_loop]
        simp only [hge, ↓reduceIte]
      · intro j
        cases hj : bs.val[j]? with
        | none => rfl
        | some b =>
          have : j < bs.val.length := (List.getElem?_eq_some_iff.mp hj).1
          simp only [Option.map_some]
          simp [show j < i.val by omega]

/-- `expire_bindings` applies `serverTick`'s binding rule to every binding. -/
theorem expire_bindings_spec (bs : Slice server.Binding) (now : U64) :
    ∃ bs', server.expire_bindings bs now = ok bs' ∧ bs'.val = bs.val.map (expireOne now) := by
  obtain ⟨bs', h, hv⟩ := expire_loop_spec now bs.val.length bs 0#usize (by simp)
  refine ⟨bs', h, List.ext_getElem? fun j => ?_⟩
  rw [hv j, List.getElem?_map]
  cases bs.val[j]? <;> simp

theorem expire_view (bs : List server.Binding) (now : U64) :
    (bs.map (expireOne now)).map binding = (bs.map binding).map (specExpire now.val) := by
  simp only [List.map_map]
  congr 1
  funext b
  exact binding_expireOne now b

/-! ## The offer rule of `serverTick` -/

/-- The loop of `held_offers` keeps, after `kept`, the offers still held
at `now`. -/
theorem held_loop_spec (now : U64) :
    ∀ (l : List server.HeldOffer) (iter : alloc.vec.into_iter.IntoIter server.HeldOffer)
      (kept : alloc.vec.Vec server.HeldOffer), iter.val = l →
      kept.val.length + l.length ≤ Usize.max →
      ∃ v, server.held_offers_loop iter now kept = ok v ∧
        v.val = kept.val ++ l.filter (fun o => decide (now.val < o.held_until.val)) := by
  intro l
  induction l with
  | nil =>
    intro iter kept hl _
    have hnext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none, iter) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i hd tl heq
        rw [hl] at heq
        cases heq
    refine ⟨kept, ?_, by simp⟩
    rw [server.held_offers_loop, hnext, bind_ok]
    rfl
  | cons o rest ih =>
    intro iter kept hl hlen
    obtain ⟨it', hnext, hit⟩ : ∃ it' : alloc.vec.into_iter.IntoIter server.HeldOffer,
        alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some o, it') ∧ it'.val = rest := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i heq
        rw [hl] at heq
        cases heq
      · rename_i hd tl heq
        rw [hl] at heq
        cases heq
        exact ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩
    by_cases hh : now.val < o.held_until.val
    · obtain ⟨kept1, hpush, hpv⟩ := ok_of_spec
        (alloc.vec.Vec.push_spec kept o (by simp at hlen; omega))
      obtain ⟨v, hv, hvv⟩ := ih it' kept1 hit
        (by simp only [hpv, List.length_append, List.length_singleton]; simp at hlen; omega)
      refine ⟨v, ?_, ?_⟩
      · rw [server.held_offers_loop, hnext, bind_ok]
        simp [hpush, hv]
        all_goals (intro h; exfalso; omega)
      · rw [hvv, hpv]
        simp [hh]
    · obtain ⟨v, hv, hvv⟩ := ih it' kept hit (by simp at hlen; omega)
      refine ⟨v, ?_, ?_⟩
      · rw [server.held_offers_loop, hnext, bind_ok]
        simp [hv]
        all_goals (intro h; exfalso; omega)
      · rw [hvv]
        simp [hh]

/-- `held_offers` keeps the offers still held at `now`. -/
theorem held_offers_spec (offers : alloc.vec.Vec server.HeldOffer) (now : U64) :
    ∃ v, server.held_offers offers now = ok v ∧
      v.val = offers.val.filter (fun o => decide (now.val < o.held_until.val)) := by
  obtain ⟨v, hv, hvv⟩ := held_loop_spec now offers.val offers (alloc.vec.Vec.new _) rfl
    (by simp [offers.property])
  refine ⟨v, ?_, by simpa using hvv⟩
  unfold server.held_offers
  exact (bind_tc_ok (α := alloc.vec.into_iter.IntoIter server.HeldOffer) offers _).trans hv

theorem held_view (offers : List server.HeldOffer) (now : U64) :
    (offers.filter (fun o => decide (now.val < o.held_until.val))).map offer =
      (offers.map offer).filter (fun o => now.val < o.heldUntil) := by
  rw [List.filter_map]
  rfl


/-! ## The restart, the clock, storage completion, the drain and room -/

section Server

variable {B : Type} {OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ServerConfig} {r : DhcpEngineSpec.Entropy}

/-- Moving the clock of a translated server, its bindings and offers as
`expire_bindings` and `held_offers` leave them, is `serverTick`. -/
theorem tick_view (s : server.Server B OUT) (xs : List server.ServerOutput) (ms : Nat)
    (now : U64) (bs : alloc.vec.Vec server.Binding) (offers : alloc.vec.Vec server.HeldOffer)
    (hn : now.val = s.now.val + ms) (hb : bs.val = s.bindings.val.map (expireOne now))
    (ho : offers.val = s.offers.val.filter (fun o => decide (now.val < o.held_until.val))) :
    view msg { s with now, bindings := bs, offers } xs =
      DhcpEngineSpec.serverTick (view msg s xs) ms := by
  simp only [view, DhcpEngineSpec.serverTick, hb, ho, expire_view, held_view]
  rw [hn]
  rfl

/-! ## Expiries within 32-bit seconds -/

/-- `serverTick` keeps every expiry less than 2^32 seconds ahead: it
changes no expiry and the clock only grows. -/
theorem expiriesFit_serverTick {a : DhcpEngineSpec.ServerState}
    (h : DhcpEngineSpec.Interface.ExpiriesFit a.now a.bindings) (ms : Nat) :
    DhcpEngineSpec.Interface.ExpiriesFit (DhcpEngineSpec.serverTick a ms).now
      (DhcpEngineSpec.serverTick a ms).bindings := by
  intro b hb t ht
  simp only [DhcpEngineSpec.serverTick, List.mem_map] at hb ⊢
  obtain ⟨b0, hb0, rfl⟩ := hb
  have ht0 : t ∈ b0.expires := by
    by_cases hr : DhcpEngineSpec.reached (a.now + ms) b0.expires = true
    · simpa [hr] using ht
    · simpa [hr] using ht
  have := h b0 hb0 t ht0
  omega

/-- The test of `too_late`: an expiry 2^32 seconds or more after `now`. -/
def late (now : U64) (b : server.Binding) : Bool :=
  match b.expires with
  | none => false
  | some t => decide (now.val + 2 ^ 32 * 1000 ≤ t.val)

theorem too_late_spec (b : server.Binding) (now : U64) :
    server.too_late b.expires now = ok (late now b) := by
  unfold server.too_late late
  cases b.expires with
  | none => rfl
  | some t =>
    simp only
    by_cases htn : now.val < t.val
    · have hgt : t > now := (UScalar.lt_equiv _ _).mpr htn
      obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.sub_spec (x := t) (y := now)
        ((UScalar.le_equiv _ _).mpr (by omega)))
      simp only [hgt, ↓reduceIte, hd, bind_ok, ok.injEq]
      have hR : server.REMAINING.val = 2 ^ 32 * 1000 := by
        simp [server.REMAINING]
      apply decide_eq_decide.mpr
      rw [ge_iff_le, UScalar.le_equiv, hR, hdv.1]
      omega
    · have hgt : ¬ t > now := fun h => htn ((UScalar.lt_equiv _ _).mp h)
      simp only [hgt, ↓reduceIte, ok.injEq]
      symm
      simp only [decide_eq_false_iff_not]
      omega

/-- The loop of `expires_too_late` from row `i`. -/
theorem expires_too_late_loop_spec (l : Slice server.Binding) (now : U64) :
    ∀ (n : Nat) (i : Usize), l.val.length - i.val ≤ n → i.val ≤ l.val.length →
      server.expires_too_late_loop l now i = ok ((l.val.drop i.val).any (late now)) := by
  intro n
  induction n with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, slice_len]; omega
    rw [server.expires_too_late_loop]
    simp only [hge, ↓reduceIte]
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ n ih =>
    intro i hk hle
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := by rw [UScalar.lt_equiv, slice_len]; exact hi
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec l i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : l.val.drop i.val = y :: l.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hyv]
      rw [server.expires_too_late_loop]
      simp only [hlt, ↓reduceIte, hy, bind_ok, too_late_spec]
      rw [hdrop, List.any_cons]
      cases hl : late now y
      · simp only [Bool.false_eq_true, ↓reduceIte, hi2, bind_ok, Bool.false_or]
        rw [ih i2 (by omega) (by omega), hi2']
      · simp
    · have hge : ¬ i < Slice.len l := by rw [UScalar.lt_equiv, slice_len]; omega
      rw [server.expires_too_late_loop]
      simp only [hge, ↓reduceIte]
      have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- No binding is late exactly when every expiry is less than 2^32
seconds ahead. -/
theorem late_iff (now : U64) (l : List server.Binding) :
    l.any (late now) = false ↔
      DhcpEngineSpec.Interface.ExpiriesFit now.val (l.map binding) := by
  simp only [List.any_eq_false, DhcpEngineSpec.Interface.ExpiriesFit, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro _
  unfold late
  cases he : b.expires with
  | none => simp [binding, he]
  | some t => simp [binding, he]

/-- The invariant holds after any allowed transition that keeps the clock
and the entropy count within `LIMIT` and every expiry within 2^32 seconds
ahead. -/
theorem Inv.step {a t : DhcpEngineSpec.ServerState} {x : DhcpEngineSpec.ServerAction}
    {o : DhcpEngineSpec.ServerObservation} (hi : Inv c a)
    (ht : DhcpEngineSpec.ServerTransition c r a x o t) (hn : t.now ≤ limit)
    (he : t.entropyIndex ≤ limit) (hw : t.storage = .ready ↔ t.afterStored = [])
    (hx : DhcpEngineSpec.Interface.ExpiriesFit t.now t.bindings) : Inv c t where
  now := hn
  entropy := he
  safe := DhcpEngineSpec.ServerProgress.transition_storage_safe ht hi.safe
  charge := DhcpEngineSpec.Capacity.output_step ht hi.charge
  waiting := hw
  remaining := hx

/-- `Server::new` restarts in `serverInitial` from the clock and the
committed database it is handed, or refuses exactly when the clock is past
`LIMIT`, the queue has no room for a write and its reply (which no sound
configuration has), or a binding expires 2^32 seconds or more ahead (which
no server commits, `ExpiriesFit`). -/
theorem new_spec (cfg : server.ServerConfig) (hc : Corresponds OUT cfg c) (now : U64)
    (committed : alloc.vec.Vec server.Binding) (unavailable : alloc.vec.Vec U32) :
    ∃ res, server.Server.new B OUT cfg now committed unavailable = ok res ∧
      ((∃ s, res = some s ∧ now.val ≤ limit ∧ 2 ≤ OUT.val ∧
          DhcpEngineSpec.Interface.ExpiriesFit now.val (committed.val.map binding) ∧
          Related msg c s (DhcpEngineSpec.serverInitial now.val (committed.val.map binding)
            (unavailable.val.map w32)) ∧
          Inv c (DhcpEngineSpec.serverInitial now.val (committed.val.map binding)
            (unavailable.val.map w32))) ∨
        (res = none ∧ (limit < now.val ∨ OUT.val < 2 ∨
          ¬ DhcpEngineSpec.Interface.ExpiriesFit now.val (committed.val.map binding)))) := by
  unfold server.Server.new
  rw [limit_eq]
  simp only [bind_ok]
  by_cases hr : limit < now.val ∨ OUT.val < 2
  · have hb : (decide (now > 4611686018427387904#u64) || decide (OUT < 2#usize)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv]
      simpa using hr
    simp only [hb, ↓reduceIte]
    refine ⟨none, rfl, Or.inr ⟨rfl, ?_⟩⟩
    rcases hr with hr | hr
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
  · have hb : (decide (now > 4611686018427387904#u64) || decide (OUT < 2#usize)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, UScalar.lt_equiv]
      simpa using hr
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hlate : server.expires_too_late (alloc.vec.Vec.deref committed) now =
        ok (committed.val.any (late now)) := by
      have e := expires_too_late_loop_spec (alloc.vec.Vec.deref committed) now
        committed.val.length 0#usize (by simp [alloc.vec.Vec.deref]) (by simp)
      simpa [server.expires_too_late, alloc.vec.Vec.deref] using e
    rw [hlate, bind_ok]
    cases hl : committed.val.any (late now)
    case true =>
      refine ⟨none, by simp, Or.inr ⟨rfl, Or.inr (Or.inr ?_)⟩⟩
      rw [← late_iff]
      simp [hl]
    case false =>
    have hfit := (late_iff now committed.val).mp hl
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bs, hbs, hbv⟩ := expire_bindings_spec committed.slice now
    obtain ⟨q, hq, hqh⟩ := QueueProofs.new_spec server.ServerOutput OUT
    refine ⟨some (⟨now, 0#u64, server.Storage.Ready, none, q, ⟨bs⟩, unavailable,
        alloc.vec.Vec.new server.HeldOffer, alloc.vec.Vec.new (server.PendingOffer B), cfg⟩ :
          server.Server B OUT), by simp [lift, alloc.vec.Vec.deref_mut, hbs, hq],
      Or.inl ⟨_, rfl, by omega, by omega, hfit,
        ⟨hc, ⟨[], hqh, ?_⟩, by simp [alloc.vec.Vec.new]⟩, ?_⟩⟩
    · simp only [view, DhcpEngineSpec.serverInitial, DhcpEngineSpec.serverTick, Nat.add_zero]
      have hv : (alloc.vec.Vec.mk bs).val = committed.val.map (expireOne now) := hbv
      rw [hv, expire_view]
      simp [storage, alloc.vec.Vec.new]
      intro b _
      rfl
    · refine ⟨by simp [DhcpEngineSpec.serverInitial, DhcpEngineSpec.serverTick]; omega,
        by simp [DhcpEngineSpec.serverInitial, DhcpEngineSpec.serverTick], ?_, ?_, ?_, ?_⟩
      · simp [DhcpEngineSpec.ServerProgress.StorageSafe, DhcpEngineSpec.serverInitial,
          DhcpEngineSpec.serverTick]
      · simp [DhcpEngineSpec.Capacity.outputSize, DhcpEngineSpec.serverInitial,
          DhcpEngineSpec.serverTick]
      · simp [DhcpEngineSpec.serverInitial, DhcpEngineSpec.serverTick]
      · unfold DhcpEngineSpec.serverInitial
        exact expiriesFit_serverTick hfit 0

/-- `tick`: the clock moves by `ms` (`ServerTransition.tick`, an allowed
transition at every state), or, exactly when the clock would pass
`LIMIT`, it refuses with the server unchanged. -/
theorem tick_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (hi : Inv c a) (ms : U64) :
    ∃ o s', server.Server.tick s ms = ok (o, s') ∧
      ((o = .Consumed ∧ a.now + ms.val ≤ limit ∧
          DhcpEngineSpec.ServerTransition c r a (.tick ms.val) .consumed
            (DhcpEngineSpec.serverTick a ms.val) ∧
          Related msg c s' (DhcpEngineSpec.serverTick a ms.val) ∧
          Inv c (DhcpEngineSpec.serverTick a ms.val)) ∨
        (o = .Refused ∧ s' = s ∧ limit < a.now + ms.val)) := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hn : s.now.val ≤ limit := hi.now
  unfold server.Server.tick
  rw [limit_eq]
  simp only [bind_ok]
  have hgt : ¬ s.now > 4611686018427387904#u64 := by
    rw [gt_iff_lt, UScalar.lt_equiv]
    simpa using hn
  simp only [hgt, ↓reduceIte]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.sub_spec (x := 4611686018427387904#u64)
    (y := s.now) (by scalar_tac))
  simp only [hi1, bind_ok]
  by_cases hms : limit < s.now.val + ms.val
  · have hgt2 : ms > i1 := by
      rw [gt_iff_lt, UScalar.lt_equiv, hi1v.1]
      have hL : (4611686018427387904#u64).val = limit := rfl
      omega
    simp only [hgt2, ↓reduceIte]
    exact ⟨_, _, rfl, Or.inr ⟨rfl, rfl, hms⟩⟩
  · have hgt2 : ¬ ms > i1 := by
      rw [gt_iff_lt, UScalar.lt_equiv, hi1v.1]
      have hL : (4611686018427387904#u64).val = limit := rfl
      omega
    simp only [hgt2, ↓reduceIte]
    obtain ⟨now', hnow, hnowv⟩ := ok_of_spec (U64.add_spec (x := s.now) (y := ms)
      (by scalar_tac))
    obtain ⟨bs, hbs, hbv⟩ := expire_bindings_spec s.bindings.slice now'
    obtain ⟨v, hv, hvv⟩ := held_offers_spec s.offers now'
    have hn' : (view msg s xs).now + ms.val ≤ limit := by simp [view]; omega
    refine ⟨_, { s with now := now', bindings := ⟨bs⟩, offers := v },
      by simp [hnow, lift, alloc.vec.Vec.deref_mut, hbs, core.mem.replace, hv],
      Or.inl ⟨rfl, hn', .tick _ _, ⟨h.config, ⟨xs, hq, ?_⟩, h.keys⟩, ?_⟩⟩
    · exact (tick_view s xs ms.val now' ⟨bs⟩ v hnowv hbv hvv).symm
    · refine hi.step (r := r) (.tick _ _) ?_ hi.entropy ?_ (expiriesFit_serverTick hi.remaining _)
      · simpa [DhcpEngineSpec.serverTick] using hn'
      · simpa [DhcpEngineSpec.serverTick] using hi.waiting

/-- `stored`: with a drained write waiting, the reply behind it joins the
queue (`ServerTransition.stored`); otherwise it refuses with the server
unchanged, and then the spec has no transition. -/
theorem stored_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (hi : Inv c a) :
    ∃ o s', server.Server.stored s = ok (o, s') ∧
      ((o = .Consumed ∧ a.storage = .waiting ∧
          DhcpEngineSpec.ServerTransition c r a .stored .consumed
            { a with storage := .ready, outputs := a.outputs ++ a.afterStored, afterStored := [] } ∧
          Related msg c s'
            { a with storage := .ready, outputs := a.outputs ++ a.afterStored, afterStored := [] } ∧
          Inv c { a with storage := .ready, outputs := a.outputs ++ a.afterStored, afterStored := [] }) ∨
        (o = .Refused ∧ s' = s ∧ ∀ o' t, ¬ DhcpEngineSpec.ServerTransition c r a .stored o' t)) := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hcap := h.config.outputCapacity
  have hcharge := hi.charge
  unfold server.Server.stored
  cases hs : s.storage with
  | Ready =>
    refine ⟨_, _, rfl, Or.inr ⟨rfl, rfl, fun o' t ht => ?_⟩⟩
    cases ht with
    | stored hw => simp [view, hs, storage] at hw
  | Queued =>
    refine ⟨_, _, rfl, Or.inr ⟨rfl, rfl, fun o' t ht => ?_⟩⟩
    cases ht with
    | stored hw => simp [view, hs, storage] at hw
  | Waiting =>
    have hw : (view msg s xs).storage = .waiting := by simp [view, hs, storage]
    have hst := DhcpEngineSpec.ServerTransition.stored (c := c) (entropy := r) _ hw
    have hinv := hi.step hst hi.now hi.entropy (by simp) hi.remaining
    cases ha : s.after_stored with
    | none =>
      refine ⟨_, { s with storage := server.Storage.Ready, after_stored := none },
        by simp [core.option.Option.take],
        Or.inl ⟨rfl, hw, hst, ⟨h.config, ⟨xs, hq, ?_⟩, h.keys⟩, hinv⟩⟩
      simp [view, ha, storage]
    | some out =>
      have hlen : xs.length < OUT.val := by
        simp only [DhcpEngineSpec.Capacity.outputSize, view, ha, List.length_map,
          Option.map_some, Option.toList_some, List.length_singleton] at hcharge
        omega
      obtain ⟨res, q, hpush, hcase⟩ := QueueProofs.push_spec s.outputs xs hq out
      rcases hcase with ⟨-, -, hq'⟩ | ⟨hfull, -, -⟩
      · refine ⟨_, { s with storage := server.Storage.Ready, after_stored := none, outputs := q },
          by simp [core.option.Option.take, hpush],
          Or.inl ⟨rfl, hw, hst, ⟨h.config, ⟨xs ++ [out], hq', ?_⟩, h.keys⟩, hinv⟩⟩
        simp [view, ha, storage]
      · omega

/-- `drain`: the oldest output, the spec's `drainEmpty`, `drain` or
`drainStore` (a drain is allowed at every state the invariant holds in, so
it is never refused). -/
theorem drain_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) (hi : Inv c a) :
    ∃ o s', server.Server.drain s = ok (o, s') ∧ ∃ x, o = .Output x ∧
      a.outputs.head? = x.map output ∧
      ∃ a', DhcpEngineSpec.ServerTransition c r a .drain (.output (x.map output)) a' ∧
        Related msg c s' a' ∧ Inv c a' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨q, hpop, hq'⟩ := QueueProofs.pop_spec s.outputs xs hq
  unfold server.Server.drain
  rw [hpop]
  simp only [bind_ok]
  cases xs with
  | nil =>
    refine ⟨_, _, rfl, none, rfl, by simp [view], view msg s [], .drainEmpty _ (by simp [view]),
      ⟨h.config, ⟨[], hq', rfl⟩, h.keys⟩, hi⟩
  | cons x rest =>
    have hhead : (view msg s (x :: rest)).outputs = output x :: rest.map output := by
      simp [view]
    cases x
    case Persist bs u =>
      have hqd := queued_of_head hi.safe hhead
      have hst := DhcpEngineSpec.ServerTransition.drainStore (c := c) (entropy := r) _ _ _ _
        hhead hqd
      refine ⟨_, _, rfl, _, rfl, by simp [view], _, hst, ⟨h.config, ⟨rest, hq', ?_⟩, h.keys⟩,
        hi.step hst hi.now hi.entropy ?_ hi.remaining⟩
      · simp [view, storage]
      · have := hi.waiting
        rw [hqd] at this
        simp only [reduceCtorEq, false_iff] at this
        simp [this]
    all_goals
      first
      | (have hst := DhcpEngineSpec.ServerTransition.drain (c := c) (entropy := r) _ _ _
            hhead (by intro bs u; simp [output])
         exact ⟨_, _, rfl, _, rfl, by simp [view], _, hst,
           ⟨h.config, ⟨rest, hq', by simp [view]⟩, h.keys⟩,
           hi.step hst hi.now hi.entropy hi.waiting hi.remaining⟩)

/-- `room` is `ServerRoom`: room for a durable write and its reply, after
the outputs and the reply already waiting. -/
theorem room_spec {s : server.Server B OUT} {a : DhcpEngineSpec.ServerState}
    (h : Related msg c s a) :
    server.Server.room s = ok (decide (DhcpEngineSpec.ServerRoom c a)) := by
  have hcap := h.config.outputCapacity
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec s.outputs xs hq
  unfold server.Server.room
  cases ha : s.after_stored <;> simp only [bind_ok]
  all_goals
    first
    | (generalize hk0 : (0#usize : Usize) = k
       have hkv : k.val = (view msg s xs).afterStored.length := by rw [← hk0]; simp [view, ha])
    | (generalize hk0 : (1#usize : Usize) = k
       have hkv : k.val = (view msg s xs).afterStored.length := by rw [← hk0]; simp [view, ha])
    by_cases h2 : 2 ≤ OUT.val
    · have hge : OUT ≥ 2#usize := by scalar_tac
      obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.sub_spec (x := OUT) (y := 2#usize) (by scalar_tac))
      simp only [hge, ↓reduceIte, hn, hm, bind_ok]
      have h2' : (2#usize).val = 2 := by scalar_tac
      by_cases hle : n.val ≤ m.val
      · have hle' : n ≤ m := (UScalar.le_equiv _ _).mpr hle
        obtain ⟨p, hp, hpv⟩ := ok_of_spec (Usize.sub_spec (x := m) (y := n) hle)
        simp only [hle', ↓reduceIte, hp, bind_ok, ok.injEq]
        apply decide_eq_decide.mpr
        rw [UScalar.le_equiv, hpv.1, hkv, hmv.1, h2']
        simp only [DhcpEngineSpec.ServerRoom, view, List.length_map, hcap] at hnv ⊢
        omega
      · have hle' : ¬ n ≤ m := fun h => hle ((UScalar.le_equiv _ _).mp h)
        simp only [hle', ↓reduceIte, ok.injEq]
        symm
        simp only [decide_eq_false_iff_not, DhcpEngineSpec.ServerRoom, view, List.length_map,
          hcap]
        rw [hmv.1, h2'] at hle
        omega
    · have hlt : ¬ OUT ≥ 2#usize := by scalar_tac
      simp only [hlt, ↓reduceIte, ok.injEq]
      symm
      simp only [decide_eq_false_iff_not, DhcpEngineSpec.ServerRoom, hcap]
      omega

/-- With a sound configuration, a clock within `LIMIT` and every expiry
less than 2^32 seconds ahead (`ExpiriesFit`, part of `DatabaseFits`),
`Server::new` starts: the restart the spec's `ServerRun.nil` begins from. -/
theorem new_of_sound (cfg : server.ServerConfig) (hc : Corresponds OUT cfg c)
    (hs : c.Sound) (now : U64) (hn : now.val ≤ limit)
    (committed : alloc.vec.Vec server.Binding) (unavailable : alloc.vec.Vec U32)
    (hx : DhcpEngineSpec.Interface.ExpiriesFit now.val (committed.val.map binding)) :
    ∃ s, server.Server.new B OUT cfg now committed unavailable = ok (some s) ∧
      Related msg c s (DhcpEngineSpec.serverInitial now.val (committed.val.map binding)
        (unavailable.val.map w32)) ∧
      Inv c (DhcpEngineSpec.serverInitial now.val (committed.val.map binding)
        (unavailable.val.map w32)) := by
  obtain ⟨res, hres, hcase⟩ := new_spec (B := B) (msg := msg) cfg hc now committed unavailable
  rcases hcase with ⟨s, rfl, -, -, -, hr, hi⟩ | ⟨-, hr⟩
  · exact ⟨s, hres, hr, hi⟩
  · have h2 := hs.1
    rw [hc.outputCapacity] at h2
    rcases hr with hr | hr | hr
    · omega
    · omega
    · exact absurd hx hr

end Server

#print axioms new_spec
#print axioms new_of_sound
#print axioms tick_spec
#print axioms stored_spec
#print axioms drain_spec
#print axioms room_spec

end DhcpServer
