import DnsEngine.Step.Resolver.LogReply

/-! # `Inv2` through a tick

`tick_K`: a tick from a state with no query queued (the driver took every
output before handing in the tick) keeps `Inv2`. Time moves first, while no
query waits in the queue; each lookup then sends at most once, only to a
server whose own wait has passed, and arms that server's wait for at least
`udp_minimum`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- What a tick keeps: `Inv2`, and a queue that holds a list. -/
def K {L S A C Q P X : Usize} (m : Nat) (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop :=
  Inv2 m tr s ∧ QHolds s

theorem K.of_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)} {s : Dns L S A C Q P X}
    (h : J m tr s) : K m tr s := ⟨h.1, h.2.2⟩

/-- A write of the row in a live slot that keeps what `Inv2` reads. -/
theorem K.write {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : K m tr s) (at_ slot : Usize) (hp : LivePos s at_ slot)
    (hsL : slot.val < L.val) (p' : Pending S A)
    (hsame : SameRow (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) p')
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (hnow : s'.now = s.now) (hq : s'.output = s.output)
    (hcfg : s'.config = s.config := by rfl)
    (hg : RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle)
        (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) →
      RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle) p' :=
      by exact fun g => RowGood.keep Keep.of g)
    (htcps : p'.tcp_sends = (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).tcp_sends := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) : K m tr s' := by
  obtain ⟨hi, hh⟩ := h
  obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ hi.slots at_ slot hp.1 hp.2
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hi.slots, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
      List.getElem?_eq_getElem]
  refine ⟨Inv2.setRow hi (by rw [hl]; exact hi.slots) at_.val p' (fun p hp' => ?_) ?_ hnow hq hcfg
      hconn, by rw [QHolds, hq]; exact hh⟩
  · rw [hpl] at hp'; cases hp'; exact ⟨hsame, hg, htcps⟩
  · rw [hl]
    have := set_live s.lookups hi.slots slot p' at_.val o ho hso
    simp only [hp.1, ↓reduceIte] at this
    exact this

/-- Queueing an output that is not a query keeps `K`. -/
theorem K.enqueue {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (x : Queued) (hx : isQuery x = false) (h : K m tr s)
    (hf : ∀ hh why, x = .Failed hh why → FailReason s.config tr hh why s.now.val :=
      by intro hh why he; cases he) :
    Ok (Dns.enqueue s x) (K m tr) := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h.2
  unfold Dns.enqueue at h'
  ok_simp h'
  obtain ⟨res, q2, hpush, rfl⟩ := h'
  obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec s.output xs hxs x
  rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
  obtain ⟨-, rfl⟩ := hpush'
  have hfilt : ∀ ys, ys = xs ++ [x] ∨ ys = xs → ys.filter isQuery = xs.filter isQuery := by
    rintro ys (rfl | rfl)
    · rw [List.filter_append]; simp [hx]
    · rfl
  rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · refine ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨xs, hxs, hfilt ys (Or.inl
      (QueueProofs.holds_unique _ _ _ hys h3)), fun hh why hm => ?_⟩), _, h3⟩
    rw [QueueProofs.holds_unique _ _ _ hys h3] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl hm
    · simp at hm; exact Or.inr (hf hh why hm.symm)
  · subst h3
    exact ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨xs, hxs, hfilt ys (Or.inr
      (QueueProofs.holds_unique _ _ _ hys hxs)), fun hh why hm => Or.inl (by
        rwa [QueueProofs.holds_unique _ _ _ hys hxs] at hm)⟩), _, hxs⟩

theorem finish_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : K m tr s)
    (hat : at_.val < s.lookups.count.val)
    (hwhy : ∀ p, (live s.lookups)[at_.val]? = some p →
      FailReason s.config tr p.request.handle why s.now.val) :
    Ok (tick.Dns.finish s at_ why) (K m tr) := by
  intro s' h'
  exact ⟨finish_inv2 s at_ why h.1 hat h.2 hwhy s' h', (finish_queue s at_ why h.2 s' h').2.1⟩

/-- `finish` only takes a lookup away. -/
theorem finish_live_sub {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure)
    (hsl : SlotsOk s.lookups) (hat : at_.val < s.lookups.count.val) :
    Ok (tick.Dns.finish s at_ why) (fun s' => (∀ p ∈ live s'.lookups, p ∈ live s.lookups) ∧
      s'.config = s.config ∧ s'.now = s.now) := by
  intro s' h'
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨p, hp, i, -, i1, -, credits, -, sl, hsl', i2, -, q, hq, h'⟩ := h'
    obtain ⟨hok, hlive⟩ := remove_at_live _ _ _ hsl at_ hat hsl'
    unfold Dns.enqueue at h'
    ok_simp h'
    obtain ⟨res, q2, hpush, rfl⟩ := h'
    refine ⟨fun x hx => ?_, rfl, rfl⟩
    simp only at hx; rw [hlive] at hx
    exact List.mem_of_mem_eraseIdx hx
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨fun x hx => hx, rfl, rfl⟩

theorem FailReason.mono {S P X : Usize} {cfg : Config P X} {tr : List (LEv S)} {h : U64}
    {why : Failure} {n n' : Nat} (hr : FailReason cfg tr h why n) (hn : n ≤ n') :
    FailReason cfg tr h why n' := by
  rcases hr with hb | ⟨pre, hpre, req, hl, hok⟩
  · exact Or.inl hb
  · refine Or.inr ⟨pre, hpre, req, hl, ?_⟩
    cases why <;> simp only [FailOk] at hok ⊢ <;> first | exact hok | omega

/-- What every lookup alive at a tick's start shows of its work: its queries
the driver took, its other work and the work it has left reach the limit. -/
def WF {L S A C Q P X : Usize} (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop :=
  ∀ p ∈ live s.lookups, s.config.work_limit.val ≤
    (lifeOf tr p.request.handle).countP (LEv.worksFor p.request.handle) + p.remaining.val

/-! ## Time moves -/

/-- With no query queued, a later clock keeps `Inv2`. -/
theorem Inv2.later {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (hn : NoQ s) (t : U64) (ht : s.now.val ≤ t.val) :
    Inv2 m tr { s with now := t } := by
  have hrec : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh d,
      recordOfServer tr xs t.val hh d = recordOfServer tr xs s.now.val hh d := by
    intro xs hxs hh d
    unfold recordOfServer
    rw [qsends_noq _ _ _ xs (hn xs hxs), qsends_noq _ _ _ xs (hn xs hxs)]
  refine ⟨h.slots, h.handles, h.begun, h.servers, h.queries, fun e he t' ht' => ?_,
    fun xs hxs hh d => ?_, fun xs hxs p hp j hj hjc t0 ht0 => ?_,
    fun xs hxs p hp j hj hjc => ?_, fun xs hxs p hp d' hd => ?_, h.sendsCap,
    fun xs hxs hh d hnl => ?_, fun xs hxs p hp => ?_, fun xs hxs hh hnl => ?_, h.rowsGood,
    fun xs hxs p hp j hj hjc => ?_, h.optOk, fun xs hxs hh why hm => ?_, h.keysOk, h.tcpGe⟩
  · have := h.clock e he t' ht'; simp only; omega
  · simp only; rw [hrec xs hxs]; exact h.backoff xs hxs hh d
  · simp only at ht0; rw [hrec xs hxs] at ht0; exact h.armed xs hxs p hp j hj hjc t0 ht0
  · simp only; rw [hrec xs hxs]; exact h.counted xs hxs p hp j hj hjc
  · simp only; rw [hrec xs hxs]; exact h.strays xs hxs p hp d' hd
  · simp only; rw [hrec xs hxs]; exact h.capped xs hxs hh d hnl
  · exact h.worked xs hxs p hp
  · exact h.workCap xs hxs hh hnl
  · simp only; rw [hrec xs hxs]; exact h.countedGe xs hxs p hp j hj hjc
  · exact (h.fails xs hxs hh why hm).mono ht

theorem expire_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : J m tr s) (hat : at_.val < s.lookups.count.val)
    (hW : WF tr s) :
    Ok (tick.Dns.expire s at_) (fun r => J m tr r.2 ∧ r.2.now = s.now ∧ WF tr r.2) := by
  intro r h'
  unfold tick.Dns.expire at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  have hWf : ∀ why s1, tick.Dns.finish s at_ why = ok s1 → WF tr s1 := by
    intro why s1 h1
    obtain ⟨hsub, hc, -⟩ := finish_live_sub s at_ _ h.1.slots hat s1 h1
    intro p hp; rw [hc]; exact hW p (hsub p hp)
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl, hW⟩
  · ok_simp h'
    obtain ⟨p, hp0, h'⟩ := h'
    obtain ⟨hsL', rfl⟩ := rows_index _ _ _ hp0
    obtain ⟨hsL, hpl⟩ := livePos_row h.1.slots ⟨hat, hslot⟩
    have hpm := List.mem_of_getElem? hpl
    have hbeg := (h.1.begun _ hpm).1
    split at h'
    · -- RFC 1034 5.2.1: the client's deadline passed
      rename_i hdl
      ok_simp h'
      obtain ⟨s1, h1, rfl⟩ := h'
      refine ⟨finish_J s at_ _ h hat (fun p' hp' => ?_) s1 h1, (finish_queue s at_ _ h.2.2 s1 h1).1,
        hWf _ _ h1⟩
      rw [hpl] at hp'; cases hp'
      exact Or.inr ⟨tr, List.prefix_refl tr, _, hbeg, by simp only [FailOk]; scalar_tac⟩
    · split at h'
      · -- RFC 1035 7.1: the work counter reached zero
        rename_i hdl hex
        ok_simp h'
        obtain ⟨s1, h1, rfl⟩ := h'
        refine ⟨finish_J s at_ _ h hat (fun p' hp' => ?_) s1 h1, (finish_queue s at_ _ h.2.2 s1 h1).1,
          hWf _ _ h1⟩
        rw [hpl] at hp'; cases hp'
        refine Or.inr ⟨tr, List.prefix_refl tr, _, hbeg, ?_⟩
        simp only [FailOk]
        have hr0 : (s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsL)).remaining.val = 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
          rw [hex.1]; rfl
        have h1' := hW _ hpm
        obtain ⟨xs, hxs⟩ := h.2.2
        have h2 := h.1.worked xs hxs _ hpm
        unfold workOf at h2
        omega
      · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl, hW⟩

theorem advance_loop_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.advance_loop s at_)
        (fun r => J m tr s → WF tr s →
          ∃ s', J m tr s' ∧ s'.now = s.now ∧ WF tr s' ∧ r = loopFields s') := by
  apply tick.Dns.advance_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) at_, Ok (f s at_)
      (fun r => J m tr s → WF tr s → ∃ s', J m tr s' ∧ s'.now = s.now ∧ WF tr s' ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun (s : Dns L S A C Q P X) _ r =>
      J m tr s → WF tr s → ∃ s', J m tr s' ∧ s'.now = s.now ∧ WF tr s' ∧ r = loopFields s')
  · intro f ih s at_ r h hs hw
    dsimp only at h
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      obtain ⟨hs1, hn1, hw1⟩ := expire_J s at_ hs (by scalar_tac) hw _ h1
      split at h
      · obtain ⟨s2, hs2, hn2, hw2, rfl⟩ := ih s1 at_ r h hs1 hw1
        exact ⟨s2, hs2, hn2.trans hn1, hw2, rfl⟩
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        obtain ⟨s2, hs2, hn2, hw2, rfl⟩ := ih s1 at1 r h hs1 hw1
        exact ⟨s2, hs2, hn2.trans hn1, hw2, rfl⟩
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl, hw, rfl⟩

/-- `advance` from a state with no query queued. -/
theorem advance_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : J m tr s) (hw : WF tr s) :
    Ok (tick.Dns.advance s elapsed) (fun s' => J m tr s' ∧ s.now.val ≤ s'.now.val) := by
  intro s' h'
  unfold tick.Dns.advance at h'
  ok_simp h'
  obtain ⟨i, hi, i1, i2, i3, i4, o, o1, q, c, a, a1, i5, s0, a2, a3, hl, i6, a4, -, rfl⟩ := h'
  have hiv : s.now.val ≤ i.val := by
    have := UScalar.add_equiv s.now elapsed
    rw [hi] at this; simp at this; omega
  have hJ0 : J m tr { s with now := i } :=
    ⟨Inv2.later h.1 h.2.1 i hiv, h.2.1, h.2.2⟩
  obtain ⟨s2, hs2, hn2, -, he⟩ := advance_loop_J _ 0#usize _ hl hJ0 hw
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, -, -, -, -, rfl, rfl, rfl, rfl, rfl, -, rfl, -⟩ := he
  refine ⟨?_, by simp only at hn2 ⊢; rw [hn2]; exact hiv⟩
  obtain ⟨hi2, hn, hq⟩ := hs2
  exact ⟨Inv2.frame hi2 hi2.slots rfl rfl (QKeep.same rfl), hn, hq⟩

/-! ## Each lookup serviced once -/

theorem server_count_cnt {S : Usize} (r : Lookup S) (c : Usize) (h : lookup.server_count r = ok c) :
    c.val = cntOf r := by
  unfold lookup.server_count at h
  unfold cntOf
  split at h <;> (rw [ok_eq_ok] at h; subst h; scalar_tac)

/-! ## Which servers a due lookup may use -/

theorem usize_add1 (a : Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := spec_ok (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- `first_next_loop` from `srv`: a server below the count it gives is next,
and when it gives the count no server from `srv` on is next. -/
theorem first_next_loop_spec {S A : Usize} (p : Pending S A) (retry : U32) (all_in : Bool)
    (count : Usize) :
    ∀ (k : Nat) (srv : Usize), srv.val + k = count.val →
      ∀ res, lookup.first_next_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next
        p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred retry all_in count srv =
          ok res →
      (res.val < count.val → lookup.is_next p res retry all_in = ok true) ∧
      (count.val ≤ res.val → ∀ j : Usize, srv.val ≤ j.val → j.val < count.val →
        lookup.is_next p j retry all_in = ok false) := by
  intro k
  induction k with
  | zero =>
    intro srv hk res hres
    have hge : ¬ (srv < count) := by scalar_tac
    unfold lookup.first_next_loop at hres
    simp only [hge, ↓reduceIte, ok_eq_ok] at hres
    subst hres
    exact ⟨fun h => absurd h (lt_irrefl _), fun _ j h1 h2 => by omega⟩
  | succ k ih =>
    intro srv hk res hres
    have hlt : srv < count := by scalar_tac
    unfold lookup.first_next_loop at hres
    simp only [hlt, ↓reduceIte] at hres
    obtain ⟨b, his, hres⟩ := bind_eq_ok.mp hres
    cases b with
    | true =>
      simp only [↓reduceIte, ok_eq_ok] at hres; subst hres
      exact ⟨fun _ => his, fun h => absurd h (by scalar_tac)⟩
    | false =>
      obtain ⟨srv1, hsrv1, hv⟩ := usize_add1 srv (by scalar_tac)
      simp only [Bool.false_eq_true, ↓reduceIte, hsrv1, bind_ok] at hres
      obtain ⟨h1, h2⟩ := ih srv1 (by omega) res hres
      refine ⟨h1, fun hc j hj1 hj2 => ?_⟩
      by_cases hj : j.val = srv.val
      · rw [UScalar.eq_of_val_eq hj]; exact his
      · exact h2 hc j (by omega) hj2

/-- `all_in_round_loop` from `srv` is false only for an eligible server from
`srv` on that is not in the round. -/
theorem all_in_round_loop_false {S A : Usize} (p : Pending S A) (retry : U32) (count : Usize) :
    ∀ (k : Nat) (srv : Usize), srv.val + k = count.val →
      lookup.all_in_round_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next
        p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred retry count srv =
          ok false →
      ∃ j : Usize, srv.val ≤ j.val ∧ j.val < count.val ∧ lookup.eligible p j retry = ok true ∧
        lookup.in_round p j = ok false := by
  intro k
  induction k with
  | zero =>
    intro srv hk h
    have hge : ¬ (srv < count) := by scalar_tac
    unfold lookup.all_in_round_loop at h
    simp [hge] at h
  | succ k ih =>
    intro srv hk h
    have hlt : srv < count := by scalar_tac
    unfold lookup.all_in_round_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨be, he, h⟩ := bind_eq_ok.mp h
    obtain ⟨srv1, hsrv1, hv⟩ := usize_add1 srv (by scalar_tac)
    cases be with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hsrv1, bind_ok] at h
      obtain ⟨j, h1, h2, h3, h4⟩ := ih srv1 (by omega) h
      exact ⟨j, by omega, h2, h3, h4⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨bi, hi, h⟩ := bind_eq_ok.mp h
      cases bi with
      | false => exact ⟨srv, le_refl _, by scalar_tac, he, hi⟩
      | true =>
        simp only [↓reduceIte, hsrv1, bind_ok] at h
        obtain ⟨j, h1, h2, h3, h4⟩ := ih srv1 (by omega) h
        exact ⟨j, by omega, h2, h3, h4⟩

theorem server_count_ok {S : Usize} (r : Lookup S) :
    ∃ c, lookup.server_count r = ok c ∧ c.val = cntOf r := by
  unfold lookup.server_count cntOf
  split
  · exact ⟨_, rfl, by scalar_tac⟩
  · exact ⟨_, rfl, by scalar_tac⟩

theorem sentOn_eq {S A : Usize} (p : Pending S A) (j : Usize) (t : Bool) :
    DnsEngineRetry.sentOn p j t = sentAt p j.val t := rfl

/-- RFC 1035 7.1: when `first_next` gives the server count, every server of
the lookup is removed or has had the most queries allowed on its transport. -/
theorem no_next_servers {S A P X : Usize} {cfg : Config P X} {life : List (LEv S)}
    (p : Pending S A) (hg : RowGood cfg life p) (all_in : Bool) (first : Usize)
    (hall : lookup.all_in_round p cfg.retry_limit = ok all_in)
    (hfirst : lookup.first_next p cfg.retry_limit all_in = ok first)
    (hge : cntOf p.request ≤ first.val) :
    ∀ j, j < cntOf p.request → RemovedBit p j ∨ cfg.retry_limit.val ≤ sentAt p j p.tcp := by
  obtain ⟨c, hc, hcv⟩ := server_count_ok p.request
  unfold lookup.first_next at hfirst
  rw [hc, bind_ok] at hfirst
  obtain ⟨-, hnone⟩ := first_next_loop_spec p _ all_in c c.val 0#usize (by simp) first hfirst
  have hnone' := hnone (by omega)
  -- a server below the count that is eligible
  have helig : ∀ j : Usize, j.val < cntOf p.request → lookup.eligible p j cfg.retry_limit = ok true →
      False := by
    intro j hj he
    have hn := hnone' j (by simp) (by omega)
    unfold lookup.is_next at hn
    rw [he, bind_ok] at hn
    simp only [↓reduceIte] at hn
    cases hpr : p.preferred with
    | some k =>
      obtain ⟨hk1, hk2, hk3⟩ := hg.pref k hpr
      have hkS : k.val < S.val := by
        have : cntOf p.request ≤ S.val := by unfold cntOf; omega
        omega
      have hk' : (UScalar.cast .Usize k : Usize).val = k.val := by scalar_tac
      have hek : lookup.eligible p (UScalar.cast .Usize k) cfg.retry_limit = ok true := by
        rw [DnsEngineRetry.eligible_spec, sentOn_eq, hk', ok_eq_ok, decide_eq_true_eq]
        exact ⟨hk2, hk3⟩
      have hn2 := hnone' (UScalar.cast .Usize k) (by simp) (by omega)
      unfold lookup.is_next at hn2
      rw [hek, bind_ok] at hn2
      simp only [↓reduceIte, hpr, lift, bind_ok, ok_eq_ok, decide_eq_false_iff_not] at hn2
      simp at hn2
    | none =>
      rw [hpr] at hn
      simp only at hn
      cases hai : all_in with
      | true => rw [hai] at hn; simp at hn
      | false =>
        rw [hai] at hall
        unfold lookup.all_in_round at hall
        rw [hc, bind_ok] at hall
        obtain ⟨j', -, hj'c, he', hin⟩ := all_in_round_loop_false p _ c c.val 0#usize (by simp) hall
        have hn2 := hnone' j' (by simp) hj'c
        unfold lookup.is_next at hn2
        rw [he', bind_ok] at hn2
        simp only [↓reduceIte, hpr, hai, hin, bind_ok, ok_eq_ok] at hn2
        simp at hn2
  intro j hjc
  have hj : j < S.val := by have : cntOf p.request ≤ S.val := by unfold cntOf; omega
                            omega
  set jj : Usize := UScalar.ofNatCore j (by have := S.hBounds; omega) with hjj
  have hjjv : jj.val = j := by simp [hjj]
  have he := DnsEngineRetry.eligible_spec p jj cfg.retry_limit
  by_contra hcon
  rw [not_or] at hcon
  apply helig jj (by omega)
  rw [he, sentOn_eq, hjjv, ok_eq_ok, decide_eq_true_eq]
  exact ⟨fun hb => hcon.1 (by rw [RemovedBit]; exact hb), by omega⟩

/-! ## Sources -/

/-- `source_to_loop` from `source`, while nothing is found: a result below
`found` is a source below `P` that fits, and the result is `found` exactly
when no source from `source` on fits. -/
theorem source_to_loop_spec {P : Usize} (a : Array Endpoint P) (found : Usize) (remote : Endpoint)
    (wanted : Address) :
    ∀ (k : Nat) (source : Usize), source.val + k = found.val → ∀ r,
      tick.Config.source_to_loop a found remote wanted found source = ok r →
      (r.val < found.val → ∃ hr : r.val < P.val,
        tick.fits (a.val[r.val]'(by rw [a.property]; exact hr)) remote wanted = ok true) ∧
      (found.val ≤ r.val ↔ ∀ k (hk : k < P.val), source.val ≤ k → k < found.val →
        tick.fits (a.val[k]'(by rw [a.property]; exact hk)) remote wanted ≠ ok true) := by
  intro k
  induction k with
  | zero =>
    intro source hk r h
    have hge : ¬ (source < found) := by scalar_tac
    unfold tick.Config.source_to_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    subst h
    exact ⟨fun h => absurd h (lt_irrefl _), ⟨fun _ k hk h1 h2 => by omega, fun _ => le_refl _⟩⟩
  | succ k ih =>
    intro source hk r h
    have hlt : source < found := by scalar_tac
    unfold tick.Config.source_to_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨s1, hs1, hv⟩ := usize_add1 source (by scalar_tac)
    by_cases hP : source < P
    · have hPv : source.val < P.val := by scalar_tac
      have hidx : Array.index_usize a source = ok (a.val[source.val]'(by rw [a.property]; exact hPv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show source.val < a.val.length by rw [a.property]; exact hPv)]
      have hc : ((decide (source < P)) && (decide True)) = true := by simp [hP]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      obtain ⟨f2, hf2, h⟩ := bind_eq_ok.mp h
      rw [hidx, bind_ok] at hf2
      obtain ⟨b, hb, hf2⟩ := bind_eq_ok.mp hf2
      rw [hs1, bind_ok] at h
      cases b with
      | true =>
        simp only [↓reduceIte, ok_eq_ok] at hf2
        rw [← hf2] at h
        have hne0 : ¬ (source = found) := by
          intro he; have := hlt; rw [he] at this; scalar_tac
        -- found, then nothing more is looked at
        have hrest : ∀ (k : Nat) (src : Usize), src.val + k = found.val → ∀ r,
            tick.Config.source_to_loop a found remote wanted source src = ok r → r = source := by
          intro k
          induction k with
          | zero =>
            intro src hk r h
            have hge : ¬ (src < found) := by scalar_tac
            unfold tick.Config.source_to_loop at h
            simp only [hge, ↓reduceIte, ok_eq_ok] at h
            exact h.symm
          | succ k ih2 =>
            intro src hk r h
            have hlt2 : src < found := by scalar_tac
            unfold tick.Config.source_to_loop at h
            obtain ⟨s2, hs2, hv2⟩ := usize_add1 src (by scalar_tac)
            simp only [hlt2, ↓reduceIte, hne0, decide_false, Bool.and_false, Bool.false_eq_true,
              hs2, bind_ok] at h
            exact ih2 s2 (by omega) r h
        have hr := hrest k s1 (by omega) r h
        subst r
        refine ⟨fun _ => ⟨hPv, hb⟩, ⟨fun h => absurd h (by scalar_tac), fun hall => ?_⟩⟩
        exact absurd hb (hall source.val hPv (le_refl _) (by scalar_tac))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hf2
        rw [← hf2] at h
        obtain ⟨h1, h2⟩ := ih s1 (by omega) r h
        refine ⟨h1, ?_⟩
        rw [h2]
        constructor
        · intro hall k' hk' h3 h4
          by_cases he : k' = source.val
          · subst he; rw [hb]; simp
          · exact hall k' hk' (by omega) h4
        · intro hall k' hk' h3 h4
          exact hall k' hk' (by omega) h4
    · have hPv : ¬ source.val < P.val := by scalar_tac
      simp only [hP, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs1, bind_ok] at h
      obtain ⟨h1, h2⟩ := ih s1 (by omega) r h
      refine ⟨h1, ?_⟩
      rw [h2]
      constructor
      · intro hall k' hk' h3 h4
        by_cases he : k' = source.val
        · subst he; exact absurd hk' hPv
        · exact hall k' hk' (by omega) h4
      · intro hall k' hk' h3 h4
        exact hall k' hk' (by omega) h4

/-- `source_to`: a source that fits, or the source count exactly when the
server cannot be reached from this host (`Unreach`). -/
theorem source_to_spec {S P X : Usize} (cfg : Config P X) (r : Lookup S) (j : Nat) (hj : j < S.val)
    (v : Usize)
    (h : tick.Config.source_to cfg (r.servers.val[j]'(by rw [r.servers.property]; exact hj))
      (r.sources.val[j]'(by rw [r.sources.property]; exact hj)) = ok v) :
    (v.val < cfg.source_count.val → ∃ hv : v.val < P.val,
      tick.fits (cfg.sources.val[v.val]'(by rw [cfg.sources.property]; exact hv))
        (r.servers.val[j]'(by rw [r.servers.property]; exact hj))
        (r.sources.val[j]'(by rw [r.sources.property]; exact hj)) = ok true) ∧
    (cfg.source_count.val ≤ v.val ↔ Unreach cfg r j hj) := by
  unfold tick.Config.source_to at h
  obtain ⟨h1, h2⟩ := source_to_loop_spec cfg.sources cfg.source_count _ _ cfg.source_count.val 0#usize
    (by simp) v h
  refine ⟨h1, ?_⟩
  rw [h2]
  unfold Unreach
  constructor
  · intro hall k hk hkc; exact hall k hk (by simp) hkc
  · intro hall k hk _ hkc; exact hall k hk hkc

/-- A source that fits is of the server's family. -/
theorem fits_wide (frm remote : Endpoint) (wanted : Address) (h : tick.fits frm remote wanted = ok true) :
    frm.wide = remote.wide := by
  unfold tick.fits at h
  by_contra hne
  have : (frm.wide != remote.wide) = true := by simpa using hne
  simp [this] at h

/-- `source_for_loop` from `source`: below the source count when a source
from `source` on is of the server's family. -/
theorem source_for_loop_some {P X : Usize} (cfg : Config P X) (remote : Endpoint) :
    ∀ (k : Nat) (source : Usize), source.val + k = cfg.source_count.val →
      (∃ k', ∃ hk : k' < P.val, source.val ≤ k' ∧ k' < cfg.source_count.val ∧
        (cfg.sources.val[k']'(by rw [cfg.sources.property]; exact hk)).wide = remote.wide) →
      ∀ r, tick.Config.source_for_loop cfg remote source = ok r → r.val < cfg.source_count.val := by
  intro k
  induction k with
  | zero =>
    intro source hk hex
    obtain ⟨k', -, h1, h2, -⟩ := hex
    omega
  | succ k ih =>
    intro source hk hex r h
    have hlt : source < cfg.source_count := by scalar_tac
    unfold tick.Config.source_for_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨s1, hs1, hv⟩ := usize_add1 source (by scalar_tac)
    obtain ⟨k', hk', h1, h2, h3⟩ := hex
    split at h
    · rename_i hP
      have hPv : source.val < P.val := by scalar_tac
      have hidx : Array.index_usize cfg.sources source =
          ok (cfg.sources.val[source.val]'(by rw [cfg.sources.property]; exact hPv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show source.val < cfg.sources.val.length by rw [cfg.sources.property]; exact hPv)]
      rw [hidx, bind_ok] at h
      split at h
      · rw [ok_eq_ok] at h; subst h; scalar_tac
      · rename_i hne
        rw [hs1, bind_ok] at h
        refine ih s1 (by omega) ⟨k', hk', ?_, h2, h3⟩ r h
        by_contra hc
        have : k' = source.val := by omega
        subst this
        exact hne h3
    · rename_i hP
      rw [hs1, bind_ok] at h
      refine ih s1 (by omega) ⟨k', hk', ?_, h2, h3⟩ r h
      by_contra hc
      have : k' = source.val := by omega
      subst this
      exact hP (by scalar_tac)

/-- `udp_wait_loop` gives a time when it had one, or when a next server from
`srv` on has a source of its family. -/
theorem udp_wait_loop_some {S A P X : Usize} (p : Pending S A) (cfg : Config P X) (all_in : Bool)
    (count : Usize) (hc : count.val ≤ S.val) :
    ∀ (k : Nat) (srv : Usize) (best : Option U64), srv.val + k = count.val →
      (best.isSome ∨ ∃ j : Usize, srv.val ≤ j.val ∧ j.val < count.val ∧
        lookup.is_next p j cfg.retry_limit all_in = ok true ∧ ∃ hj : j.val < S.val,
        ∀ v, tick.Config.source_for cfg (p.request.servers.val[j.val]'(by
          rw [p.request.servers.property]; exact hj)) = ok v → v.val < cfg.source_count.val) →
      ∀ r, tick.udp_wait_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next
        p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred
        cfg.work_limit cfg.max_retained cfg.max_lookups cfg.udp_receive
        cfg.udp_minimum cfg.no_history cfg.retry_limit cfg.tcp_wait
        cfg.server_idle cfg.sources cfg.source_count cfg.excluded
        cfg.excluded_count cfg.unicast cfg.unicast_count all_in
        cfg.retry_limit count best srv = ok r → r.isSome := by
  intro k
  induction k with
  | zero =>
    intro srv best hk hex r h
    have hge : ¬ (srv < count) := by scalar_tac
    unfold tick.udp_wait_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    subst h
    rcases hex with hb | ⟨j, h1, h2, -⟩
    · exact hb
    · omega
  | succ k ih =>
    intro srv best hk hex r h
    have hlt : srv < count := by scalar_tac
    unfold tick.udp_wait_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨srv1, hs1, hv⟩ := usize_add1 srv (by scalar_tac)
    ok_simp h
    obtain ⟨l1, best1, hpr, s1', hs1', h⟩ := h
    rw [hs1, ok_eq_ok] at hs1'
    subst hs1'
    have hSv : srv.val < S.val := by scalar_tac
    have hsS : srv < S := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsS)] at hpr
    obtain ⟨b3, hb3, hpr⟩ := bind_eq_ok.mp hpr
    have hidx : Array.index_usize p.request.servers srv =
        ok (p.request.servers.val[srv.val]'(by rw [p.request.servers.property]; exact hSv)) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
        (show srv.val < p.request.servers.val.length by rw [p.request.servers.property]; exact hSv)]
    have hb3' : lookup.is_next p srv cfg.retry_limit all_in = ok b3 := hb3
    split at hpr
    · rename_i hb
      rw [hidx, bind_ok] at hpr
      obtain ⟨v, hvv, hpr⟩ := bind_eq_ok.mp hpr
      have hvv' : tick.Config.source_for cfg (p.request.servers.val[srv.val]'(by
          rw [p.request.servers.property]; exact hSv)) = ok v := hvv
      obtain ⟨o1, ho1, hpr⟩ := bind_eq_ok.mp hpr
      rw [ok_eq_ok, Prod.mk.injEq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      refine ih srv1 _ (by omega) ?_ r h
      split at ho1
      · ok_simp ho1
        obtain ⟨t, -, i19, -, rfl⟩ := ho1
        left; rfl
      · rename_i hge
        rw [ok_eq_ok] at ho1; subst ho1
        rcases hex with hbest | ⟨j, h1, h2, h3, hj, h4⟩
        · exact Or.inl hbest
        · by_cases hje : j.val = srv.val
          · exfalso
            have hjs : j = srv := UScalar.eq_of_val_eq hje
            subst hjs
            exact hge (by have := h4 v hvv'; scalar_tac)
          · exact Or.inr ⟨j, by omega, h2, h3, hj, h4⟩
    · rename_i hb
      rw [ok_eq_ok, Prod.mk.injEq] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      refine ih srv1 _ (by omega) ?_ r h
      rcases hex with hbest | ⟨j, h1, h2, h3, hj, h4⟩
      · exact Or.inl hbest
      · by_cases hje : j.val = srv.val
        · exfalso
          have hjs : j = srv := UScalar.eq_of_val_eq hje
          subst hjs
          rw [hb3', ok_eq_ok] at h3; exact hb h3
        · exact Or.inr ⟨j, by omega, h2, h3, hj, h4⟩

/-- `open_choice_loop` gives `Wait` or `Open` when a next server from `srv` on
can be reached from this host. -/
theorem open_choice_loop_some {S A C P X : Usize} (p : Pending S A) (cfg : Config P X)
    (opening : Array Open C) (opening_count : Usize) (all_in : Bool) (count : Usize)
    (hc : count.val ≤ S.val) :
    ∀ (k : Nat) (srv : Usize), srv.val + k = count.val →
      (∃ j : Usize, srv.val ≤ j.val ∧ j.val < count.val ∧
        lookup.is_next p j cfg.retry_limit all_in = ok true ∧ ∃ hj : j.val < S.val,
        ∀ v, tick.Config.source_to cfg (p.request.servers.val[j.val]'(by
          rw [p.request.servers.property]; exact hj)) (p.request.sources.val[j.val]'(by
          rw [p.request.sources.property]; exact hj)) = ok v →
            v.val < cfg.source_count.val ∧ v.val < P.val) →
      ∀ r, tick.open_choice_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next
        p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred
        cfg.work_limit cfg.max_retained cfg.max_lookups cfg.udp_receive
        cfg.udp_minimum cfg.no_history cfg.retry_limit cfg.tcp_wait
        cfg.server_idle cfg.sources cfg.source_count cfg.excluded
        cfg.excluded_count cfg.unicast cfg.unicast_count opening opening_count all_in
        cfg.retry_limit count srv = ok r → r ≠ tick.OpenChoice.Nothing := by
  intro k
  induction k with
  | zero =>
    intro srv hk hex
    obtain ⟨j, h1, h2, -⟩ := hex
    omega
  | succ k ih =>
    intro srv hk hex r h
    have hlt : srv < count := by scalar_tac
    have hSv : srv.val < S.val := by scalar_tac
    have hsS : srv < S := by scalar_tac
    obtain ⟨srv1, hs1, hv⟩ := usize_add1 srv (by scalar_tac)
    obtain ⟨j, h1, h2, h3, hj, h4⟩ := hex
    unfold tick.open_choice_loop at h
    simp only [hlt, hsS, ↓reduceIte] at h
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
    have hb3' : lookup.is_next p srv cfg.retry_limit all_in = ok b3 := hb3
    by_cases hje : j.val = srv.val
    · have hjs : j = srv := UScalar.eq_of_val_eq hje
      subst hjs
      rw [hb3', ok_eq_ok] at h3
      subst h3
      simp only [↓reduceIte] at h
      have hidx : Array.index_usize p.request.servers j =
          ok (p.request.servers.val[j.val]'(by rw [p.request.servers.property]; exact hSv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show j.val < p.request.servers.val.length by rw [p.request.servers.property]; exact hSv)]
      have hidx2 : Array.index_usize p.request.sources j =
          ok (p.request.sources.val[j.val]'(by rw [p.request.sources.property]; exact hSv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show j.val < p.request.sources.val.length by rw [p.request.sources.property]; exact hSv)]
      rw [hidx, bind_ok] at h
      obtain ⟨b4, -, h⟩ := bind_eq_ok.mp h
      split at h
      · rw [ok_eq_ok] at h; subst h; intro he; cases he
      · rw [hidx2, bind_ok] at h
        obtain ⟨v, hvv, h⟩ := bind_eq_ok.mp h
        obtain ⟨hv1, hv2⟩ := h4 v hvv
        have hvP : v < P := by scalar_tac
        have hvc : v < cfg.source_count := by scalar_tac
        simp only [hvP, hvc, ↓reduceIte] at h
        obtain ⟨l, -, h⟩ := bind_eq_ok.mp h
        rw [ok_eq_ok] at h; subst h; intro he; cases he
    · have hw : ∃ j : Usize, srv1.val ≤ j.val ∧ j.val < count.val ∧
          lookup.is_next p j cfg.retry_limit all_in = ok true ∧ ∃ hj : j.val < S.val,
          ∀ v, tick.Config.source_to cfg (p.request.servers.val[j.val]'(by
            rw [p.request.servers.property]; exact hj)) (p.request.sources.val[j.val]'(by
            rw [p.request.sources.property]; exact hj)) = ok v →
              v.val < cfg.source_count.val ∧ v.val < P.val := ⟨j, by omega, h2, h3, hj, h4⟩
      split at h
      · ok_simp h
        obtain ⟨remote, -, b4, -, h⟩ := h
        split at h
        · rw [ok_eq_ok] at h; subst h; intro he; cases he
        · ok_simp h
          obtain ⟨wanted, -, v, -, h⟩ := h
          split at h
          · split at h
            · ok_simp h
              obtain ⟨l, -, rfl⟩ := h
              intro he; cases he
            · ok_simp h
              obtain ⟨s2, hs2, h⟩ := h
              rw [hs1, ok_eq_ok] at hs2; subst hs2
              exact ih srv1 (by omega) hw r h
          · ok_simp h
            obtain ⟨s2, hs2, h⟩ := h
            rw [hs1, ok_eq_ok] at hs2; subst hs2
            exact ih srv1 (by omega) hw r h
      · ok_simp h
        obtain ⟨s2, hs2, h⟩ := h
        rw [hs1, ok_eq_ok] at hs2; subst hs2
        exact ih srv1 (by omega) hw r h

/-! ## The connection a TCP query goes on -/

/-- `tcp_connection_loop` gives the key of a live client connection to `remote`. -/
theorem tcp_connection_loop_key {L S A C Q P X : Usize} (self : Dns L S A C Q P X) (id : U16)
    (remote : Endpoint) :
    ∀ (k : Nat) (at_ : Usize), at_.val + k = self.connection_count.val → ∀ key,
      tick.Dns.tcp_connection_loop self id remote at_ = ok (some key) →
      ∃ c ∈ connsOf self, c.key = key ∧ epOf c.remote = epOf remote := by
  intro k
  induction k with
  | zero =>
    intro at_ hk key h
    have hge : ¬ (at_ < self.connection_count) := by scalar_tac
    unfold tick.Dns.tcp_connection_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    cases h
  | succ k ih =>
    intro at_ hk key h
    have hlt : at_ < self.connection_count := by scalar_tac
    obtain ⟨a1, ha1, hv⟩ := usize_add1 at_ (by scalar_tac)
    unfold tick.Dns.tcp_connection_loop at h
    simp only [hlt, ↓reduceIte] at h
    split at h
    · rename_i hC
      have hCv : at_.val < C.val := by scalar_tac
      have hidx : Array.index_usize self.connections at_ =
          ok (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hCv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show at_.val < self.connections.val.length by rw [self.connections.property]; exact hCv)]
      rw [hidx, bind_ok] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      have hmem : self.connections.val[at_.val]'(by rw [self.connections.property]; exact hCv) ∈
          connsOf self := by
        unfold connsOf
        exact List.mem_iff_getElem.mpr ⟨at_.val, by simp; scalar_tac, by simp⟩
      split at h
      · rename_i hbt
        subst hbt
        obtain ⟨b1, -, h⟩ := bind_eq_ok.mp h
        split at h
        · rw [ok_eq_ok, Option.some.injEq] at h
          subst h
          refine ⟨_, hmem, rfl, ?_⟩
          unfold table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test at hb
          split at hb
          · obtain ⟨r, hr, hiff⟩ := DnsEngineTakeReplyServer.endpoint_same_iff
              (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hCv)).remote remote
            rw [hr, ok_eq_ok] at hb
            exact hiff.mp hb
          · rw [ok_eq_ok] at hb; cases hb
        · rw [ha1, bind_ok] at h
          exact ih a1 (by omega) key h
      · rw [ha1, bind_ok] at h
        exact ih a1 (by omega) key h
    · rw [ha1, bind_ok] at h
      exact ih a1 (by omega) key h

theorem tcp_route_loop_conn {L S A C Q P X : Usize} (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option (U16 × U16)) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.tcp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id retry1 count server)
      (fun r => ∀ srv key, r = some (srv, key) → ∀ p, Array.index_usize a3 slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ (a5.val.take i1), c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs))) := by
  apply tick.Dns.tcp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv key, r = some (srv, key) → ∀ p, Array.index_usize a3 slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ (a5.val.take i1), c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs))))
  · exact Ok.admissible1 (fun _ r => ∀ (srv : Usize) (key : U64), r = some (srv, key) →
      ∀ (p : Pending S A), Array.index_usize a3 slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ (a5.val.take i1), c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs)))
  · intro f ih server r h
    dsimp only at h
    split at h
    · split at h
      · rename_i hlt
        ok_simp h
        obtain ⟨p, hp, b, hb, h⟩ := h
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          ok_simp h
          obtain ⟨e, he, o2, ho2, h⟩ := h
          cases o2 with
          | none =>
            simp only at h
            ok_simp h
            obtain ⟨s1, -, h⟩ := h
            exact ih s1 r h
          | some key0 =>
            simp only at h
            rw [ok_eq_ok] at h; subst h
            intro srv key hr p' hp'
            simp only [Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            rw [hp, ok_eq_ok] at hp'
            subst hp'
            have hsS : server.val < S.val := (UScalar.lt_equiv _ _).mp hlt
            refine ⟨hsS, ?_⟩
            obtain ⟨hsl, rfl⟩ := DnsResolverInv.arr_index _ _ _ he
            obtain ⟨c, hc, hck, hcr⟩ := tcp_connection_loop_key _ id _ i1.val 0#usize (by simp) key0 ho2
            exact ⟨c, hc, hck, hcr⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv key hr; cases hr

/-- `tcp_route` picks a live client connection to the chosen server. -/
theorem tcp_route_conn {L S A C Q P X : Usize} (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id : U16) :
    Ok (tick.Dns.tcp_route self slot all_in id)
      (fun r => ∀ srv key, r = some (srv, key) → ∀ p, Array.index_usize self.lookups.rows slot = ok p →
        ∃ hs : srv.val < S.val, ∃ c ∈ connsOf self, c.key = key ∧
          epOf c.remote = epOf (p.request.servers.val[srv.val]'(by
            rw [p.request.servers.property]; exact hs))) := by
  intro r h
  unfold tick.Dns.tcp_route at h
  ok_simp h
  obtain ⟨p, -, count, -, h⟩ := h
  exact tcp_route_loop_conn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    0#usize r h

/-- `connection_remote` from `at_` with a found end kept: some end when a
connection from `at_` on has the key. -/
theorem connection_remote_loop_some {C : Usize} (conns : Array Connection C) (count : Usize)
    (key : U64) :
    ∀ (n : Nat) (found : Option Endpoint) (at_ : Usize), count.val - at_.val = n →
      (found.isSome ∨ ∃ i, ∃ hi : i < C.val, at_.val ≤ i ∧ i < count.val ∧
        (conns.val[i]'(by rw [conns.property]; exact hi)).key = key) →
      ∀ o, reply.connection_remote_loop conns count key found at_ = ok o → o.isSome := by
  intro n
  induction n with
  | zero =>
    intro found at_ hn hex o h
    have hge : ¬ (at_ < count) := by scalar_tac
    unfold reply.connection_remote_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    subst h
    rcases hex with hf | ⟨i, -, h1, h2, -⟩
    · exact hf
    · omega
  | succ n ih =>
    intro found at_ hn hex o h
    have hlt : at_ < count := by scalar_tac
    obtain ⟨a1, ha1, hv⟩ := usize_add1 at_ (by scalar_tac)
    unfold reply.connection_remote_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨f1, hf1, h⟩ := bind_eq_ok.mp h
    rw [ha1, bind_ok] at h
    refine ih f1 a1 (by omega) ?_ o h
    split at hf1
    · rename_i hC
      have hCv : at_.val < C.val := by scalar_tac
      have hidx : Array.index_usize conns at_ =
          ok (conns.val[at_.val]'(by rw [conns.property]; exact hCv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show at_.val < conns.val.length by rw [conns.property]; exact hCv)]
      rw [hidx, bind_ok] at hf1
      split at hf1
      · rw [ok_eq_ok] at hf1; subst hf1; left; rfl
      · rename_i hne
        rw [ok_eq_ok] at hf1; subst hf1
        rcases hex with hf | ⟨i, hi, h1, h2, h3⟩
        · exact Or.inl hf
        · by_cases he : i = at_.val
          · subst he; exact absurd h3 hne
          · exact Or.inr ⟨i, hi, by omega, h2, h3⟩
    · rename_i hC
      rw [ok_eq_ok] at hf1; subst hf1
      rcases hex with hf | ⟨i, hi, h1, h2, h3⟩
      · exact Or.inl hf
      · by_cases he : i = at_.val
        · subst he; exact absurd (by scalar_tac) hC
        · exact Or.inr ⟨i, hi, by omega, h2, h3⟩

/-- With one connection per key, a live connection's key names its remote end. -/
theorem srcOf_conn {L S A C Q P X : Usize} (s : Dns L S A C Q P X)
    (hk : (connsOf s).Pairwise (fun a b => a.key ≠ b.key)) (c : Connection) (hc : c ∈ connsOf s) :
    srcOf s (.Tcp c.key) = some (epOf c.remote) := by
  have hc' := hc
  unfold connsOf at hc'
  obtain ⟨i, hi, hce⟩ := List.mem_iff_getElem.mp hc'
  rw [List.getElem_take] at hce
  have hil : i < s.connection_count.val ∧ i < C.val := by
    have hi' := hi
    simp [s.connections.property] at hi'
    exact ⟨by omega, by omega⟩
  have hiC : i < s.connections.val.length := by rw [s.connections.property]; exact hil.2
  obtain ⟨o, ho, hsome, -⟩ := DnsEngineTakeReplyServer.connection_remote_loop_spec s.connections
    s.connection_count c.key _ none 0#usize rfl
  have hos := connection_remote_loop_some s.connections s.connection_count c.key _ none
    0#usize rfl (Or.inr ⟨i, hil.2, by simp, hil.1, by rw [← hce]⟩) o ho
  obtain ⟨e, rfl⟩ := Option.isSome_iff_exists.mp hos
  rcases hsome e rfl with hn | ⟨i', hi', -, hi'c, hk', hr'⟩
  · cases hn
  · -- one connection per key: the one `connection_remote` found is `c`
    have hl : i' < (connsOf s).length := by
      unfold connsOf; simp [s.connections.property]; omega
    have hl2 : i < (connsOf s).length := by
      unfold connsOf; simp [s.connections.property]; omega
    have hg1 : (connsOf s)[i']'hl = s.connections.val[i']'(by rw [s.connections.property]; exact hi') := by
      simp only [connsOf, List.getElem_take]
    have hg2 : (connsOf s)[i]'hl2 = c := by
      simp only [connsOf, List.getElem_take]; exact hce
    have hii : i' = i := by
      by_contra hne
      have := pairwise_ne_getElem (f := fun a : Connection => a.key) hk hl2 hl hne
      apply this
      rw [hg1, hg2, hk']
    subst hii
    unfold srcOf
    simp only [reply.connection_remote, ho, ofResult_ok]
    rw [← hr', hce]

/-- `udp_route` picks one of the lookup's servers whose wait has passed. -/
theorem udp_route_cnt {L S A C Q P X : Usize} (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) →
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          srv.val < cntOf p.request ∧ lookup.ready p srv self.now = ok true) := by
  intro r h
  unfold tick.Dns.udp_route at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨b1, -, h⟩ := h
    split at h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr
    · ok_simp h
      obtain ⟨p, hp, count, hcount, h⟩ := h
      intro srv route hr p' hp'
      rw [hp, ok_eq_ok] at hp'
      subst hp'
      obtain ⟨h1, h2⟩ := udp_route_loop_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ 0#usize r h srv route hr
      exact ⟨by rw [← server_count_cnt _ _ hcount]; exact h1, (h2 _ hp).2⟩
  · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem enqueue_qholds {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (x : Queued)
    (h : QHolds s) : Ok (Dns.enqueue s x) QHolds := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h
  unfold Dns.enqueue at h'
  ok_simp h'
  obtain ⟨res, q2, hpush, rfl⟩ := h'
  obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec s.output xs hxs x
  rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
  obtain ⟨-, rfl⟩ := hpush'
  rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · exact ⟨_, h3⟩
  · subst h3; exact ⟨_, hxs⟩

theorem send_qholds {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (slot srv : Usize)
    (route : Route) (id : U16) (delay : U64) (all_in : Bool) (h : QHolds s) :
    Ok (tick.Dns.send s slot srv route id delay all_in) QHolds := by
  intro s' h'
  unfold tick.Dns.send at h'
  split at h'
  · ok_simp h'
    obtain ⟨p, -, opt, -, p1, back, -, p2, -, i, -, s1, htouch, i1, -, question, -,
      p3, -, h'⟩ := h'
    obtain ⟨-, e2, -, -, -⟩ := touch_frame _ route s1 htouch
    refine enqueue_qholds _ _ ?_ s' h'
    show ∃ xs, QueueProofs.Holds s1.output xs
    rw [e2]; exact h
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## While a tick services the lookups: a lookup with a queued query waits -/

/-- No query of a lookup is queued unless the lookup waits (`now < next`):
what a tick keeps while it services the lookups one by one, from a queue
with no query at its start. -/
def QNext {L S A C Q P X : Usize} (s : Dns L S A C Q P X) : Prop :=
  ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups,
    (∃ r id q o, Queued.Query p.request.handle r id q o ∈ xs) → s.now.val < p.next.val

theorem QNext.of_noq {L S A C Q P X : Usize} {s : Dns L S A C Q P X} (hn : NoQ s) : QNext s := by
  intro xs hxs p _ ⟨r, id, q, o, hm⟩
  have := hn xs hxs _ hm
  simp [isQuery] at this

theorem QNext.of_sub {L S A C Q P X : Usize} {s s' : Dns L S A C Q P X} (h : QNext s)
    (hsub : ∀ p ∈ live s'.lookups, p ∈ live s.lookups) (hnow : s'.now = s.now)
    (hq : QueriesFrom s s') : QNext s' := by
  intro ys hys p hp ⟨r, id, q, o, hm⟩
  obtain ⟨xs, hxs, hin⟩ := hq ys hys
  rw [hnow]
  exact h xs hxs p (hsub p hp) ⟨r, id, q, o, hin _ hm rfl⟩

theorem QNext.same {L S A C Q P X : Usize} {s s' : Dns L S A C Q P X} (h : QNext s)
    (hl : s'.lookups = s.lookups) (hnow : s'.now = s.now) (ho : s'.output = s.output) : QNext s' :=
  h.of_sub (fun p hp => by rw [hl] at hp; exact hp) hnow
    (fun ys hys => ⟨ys, by rw [← ho]; exact hys, fun _ hy _ => hy⟩)

/-- A row in a live slot rewritten with the same request, waiting while the
old one waited, keeps `QNext`. -/
theorem QNext.write {L S A C Q P X : Usize} {s s' : Dns L S A C Q P X} (h : QNext s)
    (hsl : SlotsOk s.lookups) (at_ slot : Usize) (hp : LivePos s at_ slot) (hsL : slot.val < L.val)
    (p' : Pending S A)
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (hnow : s'.now = s.now) (hq : s'.output = s.output)
    (hreq : p'.request = (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).request)
    (hnext : s.now.val < (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).next.val → s.now.val < p'.next.val) : QNext s' := by
  obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ hsl at_ slot hp.1 hp.2
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
      List.getElem?_eq_getElem]
  have hlive : live s'.lookups = (live s.lookups).set at_.val p' := by
    rw [hl]
    have := set_live s.lookups hsl slot p' at_.val o ho hso
    simp only [hp.1, ↓reduceIte] at this
    exact this
  intro ys hys y hy hm
  rw [hq] at hys
  rw [hnow]
  rw [hlive] at hy
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact h ys hys y hy hm
  · apply hnext
    rw [hreq] at hm
    exact h ys hys _ (List.mem_of_getElem? hpl) hm

theorem QNext.enqueue {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (x : Queued)
    (hx : isQuery x = false) (h : QNext s) (hQ : QHolds s) : Ok (Dns.enqueue s x) QNext := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := hQ
  unfold Dns.enqueue at h'
  ok_simp h'
  obtain ⟨res, q2, hpush, rfl⟩ := h'
  obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec s.output xs hxs x
  rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
  obtain ⟨-, rfl⟩ := hpush'
  refine h.of_sub (fun p hp => hp) rfl (fun ys hys => ⟨xs, hxs, fun y hy hyq => ?_⟩)
  rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · rw [QueueProofs.holds_unique _ _ _ hys h3] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hy
    · simp at hy; subst hy; rw [hx] at hyq; cases hyq
  · subst h3; rw [QueueProofs.holds_unique _ _ _ hys hxs] at hy; exact hy

theorem record_next {S A : Usize} (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    p'.next.val = attempt.sent.val + delay.val := by
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, i, -, a1, i1, -, p2, h2, b, -, i2, hi2, i3, -, hfin⟩ := h
  obtain ⟨sn, hp', -, -⟩ := arm_server_spec _ _ server hfin
  have hi2v : i2.val = attempt.sent.val + delay.val := by
    have := UScalar.add_equiv attempt.sent delay
    rw [hi2] at this; simp at this; omega
  subst hp'
  exact hi2v

/-- A row set in place at position `at_` of a list with distinct handles: a
member is the new row, or an old one with another handle. -/
theorem mem_set_other {S A : Usize} (l : List (Pending S A))
    (hd : l.Pairwise (fun a b => a.request.handle ≠ b.request.handle)) (at_ : Nat) (p v : Pending S A)
    (hpl : l[at_]? = some p) (y : Pending S A) (hy : y ∈ l.set at_ v) :
    y = v ∨ (y ∈ l ∧ y.request.handle ≠ p.request.handle) := by
  have hat' : at_ < l.length := (List.getElem?_eq_some_iff.mp hpl).1
  obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
  by_cases hka : k = at_
  · subst hka; left; rw [← hky]; simp
  · right
    have hk' : k < l.length := by simpa using hk
    have hyk : y = l[k] := by
      rw [← hky, List.getElem_set]; simp [Ne.symm hka]
    refine ⟨hyk ▸ List.getElem_mem hk', ?_⟩
    rw [hyk]
    have := pairwise_ne_getElem (f := fun a : Pending S A => a.request.handle) hd hat' hk' hka
    have hp' : l[at_] = p := Option.some.inj ((List.getElem?_eq_getElem hat').symm.trans hpl)
    rw [hp'] at this
    exact this

/-- `send` keeps `QNext`: the lookup it sends for waits for at least `delay`. -/
theorem send_qnext {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot srv : Usize) (route : Route) (id : U16) (delay : U64)
    (all_in : Bool) (hi2 : Inv2 m tr s) (hQ : QHolds s) (hq : QNext s) (hp : LivePos s at_ slot)
    (hdel : 0 < delay.val) :
    Ok (tick.Dns.send s slot srv route id delay all_in) QNext := by
  intro s' h'
  unfold tick.Dns.send at h'
  split at h'
  · ok_simp h'
    obtain ⟨p, hp0, opt, -, p1, back, hmut, p2, hrec, i, -, s1, htouch, i1, -, question, -,
      p3, hp3, h'⟩ := h'
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)
    obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ hi2.slots at_ slot hp.1 hp.2
    have hpl : (live s.lookups)[at_.val]? = some p := by
      rw [live_getElem? _ hi2.slots, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
        List.getElem?_eq_getElem]
    obtain ⟨hreq, -, -, -, -⟩ := record_log p p2 srv _ delay _ _ hrec
    have hnx := record_next p p2 srv _ delay _ _ hrec
    obtain ⟨e1, e2, e3, -, -, -, -⟩ := touch_frame _ route s1 htouch
    simp only at e1 e2 e3
    have hrows1 : s1.lookups.rows = s.lookups.rows.set slot p2 := by rw [e1]
    have hp3' : p3 = p2 := by
      rw [hrows1] at hp3
      rw [DnsEngineTakeReplyRetry.index_set _ slot p2 hsL, ok_eq_ok] at hp3
      exact hp3.symm
    subst hp3'
    have hlive' : live s1.lookups = (live s.lookups).set at_.val p3 := by
      rw [e1]
      have := set_live s.lookups hi2.slots slot p3 at_.val o ho hso
      simp only [hp.1, ↓reduceIte] at this
      exact this
    obtain ⟨xs, hxs⟩ := hQ
    have hxs1 : QueueProofs.Holds s1.output xs := by rw [e2]; exact hxs
    unfold Dns.enqueue at h'
    ok_simp h'
    obtain ⟨res, q2, hpush, rfl⟩ := h'
    obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec s1.output xs hxs1
      (Queued.Query p3.request.handle route id question opt)
    rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
    obtain ⟨-, rfl⟩ := hpush'
    intro ys hys y hy hm
    simp only at hy hys ⊢
    rw [e3]
    rw [hlive'] at hy
    rcases mem_set_other _ hi2.handles at_.val p p3 hpl y hy with rfl | ⟨hy, hne⟩
    · rw [hnx]; simp only; omega
    · have hys' : ∃ r id q o, Queued.Query y.request.handle r id q o ∈ xs := by
        obtain ⟨r', id', q', o', hm'⟩ := hm
        rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
        · rw [QueueProofs.holds_unique _ _ _ hys h3] at hm'
          rcases List.mem_append.mp hm' with hm' | hm'
          · exact ⟨r', id', q', o', hm'⟩
          · simp only [List.mem_singleton, Queued.Query.injEq] at hm'
            exact absurd (hm'.1.trans (by rw [hreq])) hne
        · subst h3
          rw [QueueProofs.holds_unique _ _ _ hys hxs1] at hm'
          exact ⟨r', id', q', o', hm'⟩
      exact hq xs hxs y hy hys'
  · rw [ok_eq_ok] at h'; subst h'; exact hq

/-- `enqueue` of an output that is neither a query nor a failure keeps `K`. -/
theorem K.enqueue_nf {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (x : Queued) (hx : isQuery x = false) (hnf : isFailed x = false)
    (h : K m tr s) : Ok (Dns.enqueue s x) (K m tr) :=
  K.enqueue s x hx h (fun hh why he => by subst he; cases hnf)

theorem start_open_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (loc remote : Endpoint) (h : K m tr s)
    (hq : QNext s) (hp : LivePos s at_ slot) :
    Ok (tick.Dns.start_open s slot loc remote) (fun s' => K m tr s' ∧ QNext s') := by
  intro s' h'
  unfold tick.Dns.start_open at h'
  ok_simp h'
  obtain ⟨i, c, a, hica, p, hp0, i1, hi1, p1, back, hmut, i2, -, h'⟩ := h'
  have hc : c = s.config := by
    split at hica
    · ok_simp hica
      obtain ⟨_, -, _, -, _, -, hh⟩ := hica
      simp only [Prod.mk.injEq] at hh
      exact hh.2.1.symm
    · simp only [ok_eq_ok, Prod.mk.injEq] at hica
      exact hica.2.1.symm
  subst hc
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  obtain ⟨hsL0, rfl⟩ := rows_index _ _ _ hp0
  refine ⟨K.enqueue_nf _ _ rfl rfl ?_ s' h', QNext.enqueue _ _ rfl ?_ ?_ s' h'⟩
  · refine h.write at_ slot hp hsL _ ?_ rfl rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, by have := DnsResolverInv.u32_pred hi1; simp only; omega⟩
  · exact QNext.write hq h.1.slots at_ slot hp hsL _ rfl rfl rfl rfl id
  · exact h.2

/-- `Dns::room`: the queue has a place. -/
theorem room_lt {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (h : Dns.room s = ok true) :
    s.output.len.val < Q.val := by
  unfold Dns.room fictionet_core.queue.Queue.impl.len at h
  ok_simp h
  obtain ⟨i1, hi1, a, ha, h⟩ := h
  have := UScalar.sub_equiv Q i1
  rw [ha] at this
  simp at this
  have h2 : s.lookups.count < a := by simpa using h
  subst hi1
  scalar_tac

/-- A server `is_next` gives is not removed. -/
theorem is_next_not_removed {S A : Usize} (p : Pending S A) (j : Usize) (retry : U32) (all_in : Bool)
    (h : lookup.is_next p j retry all_in = ok true) : ¬ RemovedBit p j.val := by
  unfold lookup.is_next at h
  rw [DnsEngineRetry.eligible_spec, bind_ok] at h
  intro hb
  have hd : decide (¬ (j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1) ∧
      DnsEngineRetry.sentOn p j p.tcp < retry.val) = false :=
    decide_eq_false (by rintro ⟨hn, -⟩; exact hn hb)
  rw [hd] at h
  simp at h

/-- A server that is not removed can be reached: some source fits it. -/
theorem fits_of_not_removed {S A P X : Usize} {cfg : Config P X} {life : List (LEv S)}
    (p : Pending S A) (hg : RowGood cfg life p) (j : Nat) (hj : j < S.val) (hjc : j < cntOf p.request)
    (hr : ¬ RemovedBit p j) :
    ∃ k, ∃ hk : k < P.val, k < cfg.source_count.val ∧
      tick.fits (cfg.sources.val[k]'(by rw [cfg.sources.property]; exact hk))
        (p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj))
        (p.request.sources.val[j]'(by rw [p.request.sources.property]; exact hj)) = ok true := by
  by_contra hno
  exact hr (hg.unreach j hj hjc (fun k hk hkc hf => hno ⟨k, hk, hkc, hf⟩))

/-- RFC 1035 7.2: a due lookup with a next server: `udp_wait` gives a time. -/
theorem udp_wait_some {S A P X : Usize} {life : List (LEv S)} (cfg : Config P X) (p : Pending S A)
    (hg : RowGood cfg life p) (all_in : Bool) (first : Usize)
    (hfirst : lookup.first_next p cfg.retry_limit all_in = ok first) (hlt : first.val < cntOf p.request)
    (w : Option U64) (hw : tick.udp_wait p cfg all_in = ok w) : w.isSome := by
  obtain ⟨c, hc, hcv⟩ := server_count_ok p.request
  have hcS : c.val ≤ S.val := by rw [hcv]; unfold cntOf; omega
  unfold lookup.first_next at hfirst
  rw [hc, bind_ok] at hfirst
  obtain ⟨hnx, -⟩ := first_next_loop_spec p _ all_in c c.val 0#usize (by simp) first hfirst
  have hnext := hnx (by omega)
  have hfS : first.val < S.val := by omega
  obtain ⟨k, hk, hkc, hfit⟩ := fits_of_not_removed p hg first.val hfS (by omega)
    (is_next_not_removed p first _ _ hnext)
  unfold tick.udp_wait at hw
  rw [hc, bind_ok] at hw
  refine udp_wait_loop_some p cfg all_in c hcS c.val 0#usize none (by simp)
    (Or.inr ⟨first, by simp, by omega, hnext, hfS, fun v hv => ?_⟩) w hw
  unfold tick.Config.source_for at hv
  exact source_for_loop_some cfg _ cfg.source_count.val 0#usize (by simp)
    ⟨k, hk, by simp, hkc, fits_wide _ _ _ hfit⟩ v hv

/-- RFC 7766 6.2.1: a due TCP lookup with a next server has an open to wait
for or a source to open one from. -/
theorem open_choice_some {S A C P X : Usize} {life : List (LEv S)} (cfg : Config P X)
    (p : Pending S A) (hg : RowGood cfg life p) (opening : Array Open C) (oc : Usize) (all_in : Bool)
    (first : Usize) (hfirst : lookup.first_next p cfg.retry_limit all_in = ok first)
    (hlt : first.val < cntOf p.request) (r : tick.OpenChoice)
    (hr : tick.open_choice p cfg opening oc all_in = ok r) : r ≠ tick.OpenChoice.Nothing := by
  obtain ⟨c, hc, hcv⟩ := server_count_ok p.request
  have hcS : c.val ≤ S.val := by rw [hcv]; unfold cntOf; omega
  unfold lookup.first_next at hfirst
  rw [hc, bind_ok] at hfirst
  obtain ⟨hnx, -⟩ := first_next_loop_spec p _ all_in c c.val 0#usize (by simp) first hfirst
  have hnext := hnx (by omega)
  have hfS : first.val < S.val := by omega
  have hnr := is_next_not_removed p first _ _ hnext
  unfold tick.open_choice at hr
  rw [hc, bind_ok] at hr
  refine open_choice_loop_some p cfg opening oc all_in c hcS c.val 0#usize (by simp)
    ⟨first, by simp, by omega, hnext, hfS, fun v hv => ?_⟩ r hr
  obtain ⟨h1, h2⟩ := source_to_spec cfg p.request first.val hfS v hv
  have hlt' : v.val < cfg.source_count.val := by
    by_contra hge
    exact hnr (hg.unreach first.val hfS (by omega) (h2.mp (by omega)))
  exact ⟨hlt', (h1 hlt').1⟩

theorem service_udp_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (at_ slot : Usize)
    (all_in : Bool) (hi : Inv cfg d s) (h : K m tr s) (hq : QNext s) (hm : m ≤ cfg.udp_minimum.val)
    (hm0 : 0 < m) (hL : L.val < 2 ^ 16) (hp : LivePos s at_ slot)
    (htcp : ∀ p, Array.index_usize s.lookups.rows slot = ok p → p.tcp = false)
    (hroom : s.output.len.val < Q.val)
    (hwait : ∀ p, Array.index_usize s.lookups.rows slot = ok p → ∀ w,
      tick.udp_wait p s.config all_in = ok w → w.isSome) :
    Ok (tick.Dns.service_udp s at_ slot all_in) (fun r => K m tr r.2 ∧ QNext r.2) := by
  intro r h'
  unfold tick.Dns.service_udp at h'
  ok_simp h'
  obtain ⟨p, hp0, o, ho, h'⟩ := h'
  have hos := hwait p hp0 o ho
  obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
  split at h'
  · simp at hos
  split at h'
  · rename_i time hgt
    ok_simp h'
    obtain ⟨p1, back, hmut, rfl⟩ := h'
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine ⟨h.write at_ slot hp hsL _ ?_ rfl rfl rfl, QNext.write hq h.1.slots at_ slot hp hsL _ rfl rfl
      rfl rfl (fun _ => by simp only; scalar_tac)⟩
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, hq⟩
    · rename_i pr hdraw
      obtain ⟨id, port⟩ := pr
      ok_simp h'
      obtain ⟨o1, ho1, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'
        exact ⟨⟨Inv2.frame h.1 h.1.slots rfl rfl (QKeep.same rfl), h.2⟩, hq.same rfl rfl rfl⟩
      · rename_i pr2
        obtain ⟨srv, route⟩ := pr2
        ok_simp h'
        obtain ⟨delay, hdelay, s1, hs1, rfl⟩ := h'
        obtain ⟨hsS, hnx⟩ := udp_route_next s slot all_in id port _ ho1 srv route rfl
        have helig := DnsResolverInv.is_next_elig _ srv _ all_in (hnx _ hp0).1 hsS
        simp only [htcp _ hp0, Bool.false_eq_true, ↓reduceIte] at helig
        obtain ⟨hcnt, hrdy⟩ := udp_route_cnt s slot all_in id port _ ho1 srv route rfl _ hp0
        obtain ⟨loc, rem, hrem, hroute⟩ := udp_route_rem s slot all_in id port _ ho1 srv route rfl
          _ hp0
        subst hroute
        have hm' : m ≤ delay.val := by
          have := route_delay_ge s loc rem delay hdelay
          rw [hi.config] at this; omega
        refine ⟨⟨send_inv2 s at_ slot srv _ id delay all_in h.1 h.2 hL hp.1 hp.2 (fun p' hp' => ?_)
          hroom (fun _ _ _ => by omega) (fun _ _ key _ he => by cases he) s1 hs1,
          send_qholds s slot srv _ id delay all_in h.2 s1 hs1⟩,
          send_qnext s at_ slot srv _ id delay all_in h.1 h.2 hq hp (by omega) s1 hs1⟩
        rw [hp0, ok_eq_ok] at hp'
        subst hp'
        refine ⟨hsS, fun loc' rem' he => ?_, fun key he => by cases he⟩
        simp only [Route.Udp.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hs2, hle⟩ := ready_le _ srv s.now hrdy
        have hrem' : rem = (s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsL)).request.servers.val[srv.val]'(by
            rw [(s.lookups.rows.val[slot.val]'(by
              rw [s.lookups.rows.property]; exact hsL)).request.servers.property]; exact hsS) := by
          have hl : srv.val < ((s.lookups.rows.val[slot.val]'(by
              rw [s.lookups.rows.property]; exact hsL)).request.servers.val).length := by
            rw [(s.lookups.rows.val[slot.val]'(by
              rw [s.lookups.rows.property]; exact hsL)).request.servers.property]; exact hsS
          simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl] at hrem
          exact hrem.symm
        exact ⟨hcnt, htcp _ hp0, by rw [hrem']; rfl, hle, hm', helig⟩

theorem service_tcp_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : K m tr s) (hq : QNext s)
    (htw : 0 < s.config.tcp_wait.val) (hL : L.val < 2 ^ 16) (hp : LivePos s at_ slot)
    (htcp : ∀ p, Array.index_usize s.lookups.rows slot = ok p → p.tcp = true)
    (hroom : s.output.len.val < Q.val)
    (hopen : ∀ p, Array.index_usize s.lookups.rows slot = ok p → ∀ r,
      tick.open_choice p s.config s.opening s.opening_count all_in = ok r → r ≠ tick.OpenChoice.Nothing) :
    Ok (tick.Dns.service_tcp s at_ slot all_in) (fun r => K m tr r.2 ∧ QNext r.2) := by
  intro r h'
  unfold tick.Dns.service_tcp at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, hq⟩
    · rename_i pr hdraw
      obtain ⟨id, port⟩ := pr
      ok_simp h'
      obtain ⟨o, ho, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'
        exact ⟨⟨Inv2.frame h.1 h.1.slots rfl rfl (QKeep.same rfl), h.2⟩, hq.same rfl rfl rfl⟩
      · rename_i pr2
        obtain ⟨srv, key⟩ := pr2
        ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        obtain ⟨hsS, -⟩ := tcp_route_next s slot all_in id _ ho srv key rfl
        have hconn := tcp_route_conn s slot all_in id _ ho srv key rfl
        refine ⟨⟨send_inv2 s at_ slot srv (Route.Tcp key) id s.config.tcp_wait all_in h.1 h.2 hL
          hp.1 hp.2 (fun p' hp' => ⟨hsS, fun loc rem (he : Route.Tcp key = Route.Udp loc rem) =>
            Route.noConfusion he, fun _ _ => htcp p' hp'⟩) hroom
          (fun loc rem (he : Route.Tcp key = Route.Udp loc rem) => Route.noConfusion he)
          (fun p' hp' key' hs he => ?_) s1 hs1,
          send_qholds s slot srv _ id _ all_in h.2 s1 hs1⟩,
          send_qnext s at_ slot srv _ id _ all_in h.1 h.2 hq hp htw s1 hs1⟩
        simp only [Route.Tcp.injEq] at he
        subst he
        obtain ⟨hs', c, hc, hck, hcr⟩ := hconn p' hp'
        rw [← hck, srcOf_conn s h.1.keysOk c hc, hcr]
        rfl
  · ok_simp h'
    obtain ⟨p, hp0, choice, hch, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, hq⟩
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact start_open_K s at_ slot _ _ h hq hp s1 hs1
    · exact absurd rfl (hopen p hp0 _ hch)

/-- The clause of `FailOk` for no servers, from a due lookup's row: what a
removed server rests on, and the sends the run shows when the lookup has
nothing queued. -/
theorem no_servers_reason {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (h : K m tr s) (p : Pending S A) (hp : p ∈ live s.lookups)
    (hnoq : ∀ xs, QueueProofs.Holds s.output xs → ¬ ∃ r id q o, Queued.Query p.request.handle r id q o ∈ xs)
    (hall : ∀ j, j < cntOf p.request → RemovedBit p j ∨ s.config.retry_limit.val ≤ sentAt p j p.tcp) :
    FailOk s.config p.request (lifeOf tr p.request.handle) .NoServers s.now.val := by
  have hg := h.1.rowsGood p hp
  obtain ⟨xs, hxs⟩ := h.2
  have hnq := hnoq xs hxs
  have hqs : ∀ d, xs.filterMap (qsendOf p.request.handle d s.now.val) = [] := by
    intro d
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm =>
        simp only [qsendOf]
        split
        · rename_i hc; obtain ⟨rfl, -⟩ := hc; exact absurd ⟨_, _, _, _, hx⟩ hnq
        · rfl
      | Tcp k => rfl
    | _ => rfl
  have hqt : ∀ d, xs.countP (qTcpTo s p.request.handle d) = 0 := by
    intro d
    rw [List.countP_eq_zero]
    intro x hx
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm => simp [qTcpTo]
      | Tcp k =>
        simp only [qTcpTo, decide_eq_true_eq, not_and]
        rintro rfl; exact absurd ⟨_, _, _, _, hx⟩ hnq
    | _ => simp [qTcpTo]
  refine ⟨hg.cntPos, fun j hj hjc => ?_⟩
  rcases hall j hjc with hr | hs
  · rcases hg.removedOk j hj hjc hr with hu | he
    · exact Or.inl hu
    · exact Or.inr (Or.inl he)
  · right; right
    have hgetu : (p.udp_sends.val.getD j 0#u32) = p.udp_sends.val[j]'(by
        rw [p.udp_sends.property]; exact hj) := by
      rw [List.getD_eq_getElem]
    have hgett : (p.tcp_sends.val.getD j 0#u32) = p.tcp_sends.val[j]'(by
        rw [p.tcp_sends.property]; exact hj) := by
      rw [List.getD_eq_getElem]
    cases ht : p.tcp with
    | false =>
      left
      simp only [sentAt, ht, Bool.false_eq_true, ↓reduceIte, hgetu] at hs
      have h1 := h.1.counted xs hxs p hp j hj hjc
      have h2 := h.1.countedGe xs hxs p hp j hj hjc
      have h3 := h.1.sendsCap p hp j hj hjc
      unfold recordOfServer at h1 h2
      rw [hqs, List.append_nil] at h1 h2
      omega
    | true =>
      right
      simp only [sentAt, ht, ↓reduceIte, hgett] at hs
      have h1 := h.1.tcpGe xs hxs p hp j hj hjc
      rw [hqt, Nat.add_zero] at h1
      omega

theorem service_one_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (at_ : Usize)
    (hi : Inv cfg d s) (h : K m tr s) (hq : QNext s) (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m)
    (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16) (hat : at_.val < s.lookups.count.val) :
    Ok (tick.Dns.service_one s at_) (fun r => K m tr r.2 ∧ QNext r.2) := by
  intro r h'
  unfold tick.Dns.service_one at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  have hp : LivePos s at_ slot := ⟨hat, hslot⟩
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, hq⟩
  · ok_simp h'
    obtain ⟨p, hp0, h'⟩ := h'
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
    obtain ⟨_, hpl⟩ := livePos_row h.1.slots hp
    have hpm := List.mem_of_getElem? hpl
    have hg := h.1.rowsGood _ hpm
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, hq⟩
    · rename_i hdue
      ok_simp h'
      obtain ⟨b, hb, h'⟩ := h'
      split at h'
      · rename_i hbt
        subst hbt
        have hroom := room_lt s hb
        ok_simp h'
        obtain ⟨all_in, hall, first, hfirst, i, hi', h'⟩ := h'
        have hiv : i.val = cntOf (s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsL)).request := server_count_cnt _ _ hi'
        split at h'
        · -- RFC 1035 7.1: no server is left
          rename_i hge
          ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          have hall' := no_next_servers _ hg all_in first hall hfirst (by scalar_tac)
          have hwhy : ∀ p', (live s.lookups)[at_.val]? = some p' →
              FailReason s.config tr p'.request.handle .NoServers s.now.val := by
            intro p' hp'
            rw [hpl] at hp'; cases hp'
            refine Or.inr ⟨tr, List.prefix_refl tr, _, (h.1.begun _ hpm).1, ?_⟩
            refine no_servers_reason s h _ hpm (fun xs hxs hex => hdue ?_) hall'
            have := hq xs hxs _ hpm hex
            scalar_tac
          obtain ⟨hsub, -, hn1⟩ := finish_live_sub s at_ _ h.1.slots hat s1 hs1
          obtain ⟨-, -, hfrom⟩ := finish_queue s at_ _ h.2 s1 hs1
          exact ⟨finish_K s at_ _ h hat hwhy s1 hs1, hq.of_sub hsub hn1 hfrom⟩
        · rename_i hlt
          have hlt' : first.val < cntOf (s.lookups.rows.val[slot.val]'(by
              rw [s.lookups.rows.property]; exact hsL)).request := by scalar_tac
          split at h'
          · rename_i ht
            exact service_tcp_K s at_ slot all_in h hq (by rw [hi.config]; exact htw) hL hp
              (fun p' hp' => by rw [hp0, ok_eq_ok] at hp'; subst hp'; exact ht) hroom
              (fun p' hp' r' hr' => by
                rw [hp0, ok_eq_ok] at hp'; subst hp'
                exact open_choice_some _ _ hg _ _ _ first hfirst hlt' r' hr') r h'
          · rename_i ht
            exact service_udp_K s at_ slot all_in hi h hq hm hm0 hL hp
              (fun p' hp' => by rw [hp0, ok_eq_ok] at hp'; subst hp'; simpa using ht) hroom
              (fun p' hp' w hw => by
                rw [hp0, ok_eq_ok] at hp'; subst hp'
                exact udp_wait_some _ _ hg _ first hfirst hlt' w hw) r h'
      · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, hq⟩

theorem service_loop_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m)
    (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16) :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.service_loop s at_)
        (fun r => Inv cfg d s → K m tr s → QNext s →
          ∃ s', Inv cfg d s' ∧ K m tr s' ∧ r = loopFields s') := by
  apply tick.Dns.service_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) at_, Ok (f s at_)
      (fun r => Inv cfg d s → K m tr s → QNext s → ∃ s', Inv cfg d s' ∧ K m tr s' ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun (s : Dns L S A C Q P X) _ r =>
      Inv cfg d s → K m tr s → QNext s → ∃ s', Inv cfg d s' ∧ K m tr s' ∧ r = loopFields s')
  · intro f ih s at_ r h hi hk hq
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hi1 := service_one_inv s at_ hi _ h1
      obtain ⟨hk1, hq1⟩ := service_one_K s at_ hi hk hq hm hm0 htw hL (by scalar_tac) _ h1
      split at h
      · exact ih s1 at_ r h hi1 hk1 hq1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hi1 hk1 hq1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hi, hk, rfl⟩

theorem service_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (hi : Inv cfg d s)
    (h : K m tr s) (hq : QNext s) (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m)
    (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16) :
    Ok (tick.Dns.service s) (fun s' => K m tr s') := by
  intro s' h'
  unfold tick.Dns.service at h'
  ok_simp h'
  obtain ⟨i, i1, i2, i3, o, o1, q, c, a, a1, i4, s0, a2, a3, hl, rfl⟩ := h'
  obtain ⟨s2, -, hs2, he⟩ := service_loop_K hm hm0 htw hL s 0#usize _ hl hi h hq
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  exact hs2

/-! ## Idle connections close -/

/-- Whether a queued output writes on connection `key`. -/
def usesKey (key : U64) : Queued → Bool
  | .Query _ (.Tcp k) _ _ _ => decide (k = key)
  | _ => false

theorem uses_test (key : U64) (x : Queued) :
    table.Test.test table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key x = ok (usesKey key x) := by
  unfold table.Uses.Insts.Fictionet_engine_dnsTableTestQueued
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test Queued.uses
  cases x with
  | Query h r id q opt => cases r <;> rfl
  | _ => rfl

/-- `outstanding` puts the queue back as it was, and when it says no, no
queued output writes on the connection. -/
theorem outstanding_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (key : U64) (h : K m tr s) :
    Ok (wake.Dns.outstanding s key) (fun r => K m tr r.2 ∧ r.2.lookups = s.lookups ∧
      r.2.now = s.now ∧ r.2.config = s.config ∧ r.2.connections = s.connections ∧
      r.2.connection_count = s.connection_count ∧
      (r.1 = false → ∀ xs, QueueProofs.Holds r.2.output xs → ∀ x ∈ xs, usesKey key x = false)) := by
  intro r h'
  unfold wake.Dns.outstanding at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl, rfl, rfl, rfl, rfl, fun hf => by cases hf⟩
  · ok_simp h'
    obtain ⟨b1, q, hq, rfl⟩ := h'
    obtain ⟨xs, hxs⟩ := h.2
    obtain ⟨q', hq', hh'⟩ := DnsEngineIdle.table_queue_any_spec _ key (usesKey key)
      (uses_test key) s.output xs hxs
    rw [hq, ok_eq_ok, Prod.mk.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    refine ⟨⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨xs, hxs, by
      rw [QueueProofs.holds_unique _ _ _ hys hh'], fun hh why hm => Or.inl (by
        rwa [QueueProofs.holds_unique _ _ _ hys hh'] at hm)⟩), _, hh'⟩, rfl, rfl, rfl, rfl, rfl,
      fun hf ys hys x hx => ?_⟩
    simp only at hf hys
    rw [QueueProofs.holds_unique _ _ _ hys hh'] at hx
    rw [List.any_eq_false] at hf
    simpa using hf x hx

/-- `table::remove` with a total test keeps the rows the test refuses, in order. -/
theorem remove_loop_filter {T K : Type} {N : Usize} (inst : table.Test K T) (test : K) (f : T → Bool)
    (htest : ∀ x, inst.test test x = ok (f x)) (orig : Array T N) (count : Usize) :
    ∀ (n : Nat) (rows : Array T N) (kept at_ : Usize), count.val - at_.val = n →
      kept.val ≤ at_.val →
      (∀ i (hi : i < N.val), at_.val ≤ i →
        rows.val[i]'(by rw [rows.property]; exact hi) = orig.val[i]'(by rw [orig.property]; exact hi)) →
      ∀ r, table.remove_loop inst rows count test kept at_ = ok r →
        r.2.val.take r.1.val = rows.val.take kept.val ++
          ((orig.val.take count.val).drop at_.val).filter (fun x => !f x) := by
  intro n
  induction n with
  | zero =>
    intro rows kept at_ hn hka hsame r hr
    have hge : ¬ (at_ < count) := by scalar_tac
    unfold table.remove_loop at hr
    simp only [hge, ↓reduceIte, ok_eq_ok] at hr
    subst hr
    have : (orig.val.take count.val).drop at_.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp [this]
  | succ n ih =>
    intro rows kept at_ hn hka hsame r hr
    have hlt : at_ < count := by scalar_tac
    unfold table.remove_loop at hr
    simp only [hlt, ↓reduceIte] at hr
    split at hr
    · rename_i hN
      have hN' : at_.val < N.val := by scalar_tac
      ok_simp hr
      obtain ⟨row, hrow, b, hb, hr⟩ := hr
      have hl : at_.val < rows.val.length := by rw [rows.property]; exact hN'
      have hrowv : row = orig.val[at_.val]'(by rw [orig.property]; exact hN') := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl] at hrow
        rw [← hrow]; exact hsame _ hN' (le_refl _)
      rw [htest, ok_eq_ok] at hb
      subst hb
      have hdrop : (orig.val.take count.val).drop at_.val =
          row :: (orig.val.take count.val).drop (at_.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [orig.property]; omega), List.getElem_take, hrowv]
      split at hr
      · rename_i hf
        ok_simp hr
        obtain ⟨a1, ha1, hr⟩ := hr
        have ha1v := DnsResolverInv.usize_succ ha1
        rw [ih rows kept a1 (by omega) (by omega) (fun i hi hai => hsame i hi (by omega)) r hr, hdrop,
          ha1v]
        simp [hf]
      · rename_i hf
        ok_simp hr
        obtain ⟨rows1, hu, k1, hk1, a1, ha1, hr⟩ := hr
        have ha1v := DnsResolverInv.usize_succ ha1
        have hk1v := DnsResolverInv.usize_succ hk1
        obtain ⟨rows1', hu', hrv⟩ := spec_ok (Array.update_spec rows kept row (by scalar_tac))
        rw [hu, ok_eq_ok] at hu'
        subst hu'
        have hkN : kept.val < N.val := by omega
        have hset : rows1.val = rows.val.set kept.val row := by rw [hrv]; simp [Aeneas.Std.Array.set]
        rw [ih rows1 k1 a1 (by omega) (by omega) (fun i hi hai => by
          simp only [hset, List.getElem_set]
          split
          · omega
          · exact hsame i hi (by omega)) r hr, hdrop, ha1v, hset, hk1v,
          DnsResolverInv.take_set_succ _ _ _ (by rw [rows.property]; exact hkN)]
        simp [hf]
    · rename_i hN
      ok_simp hr
      obtain ⟨a1, ha1, hr⟩ := hr
      have ha1v := DnsResolverInv.usize_succ ha1
      have hN' : N.val ≤ at_.val := by scalar_tac
      rw [ih rows kept a1 (by omega) (by omega) (fun i hi hai => hsame i hi (by omega)) r hr, ha1v]
      have h1 : (orig.val.take count.val).drop at_.val = [] := by
        apply List.drop_eq_nil_of_le; simp [orig.property]; omega
      have h2 : (orig.val.take count.val).drop (at_.val + 1) = [] := by
        apply List.drop_eq_nil_of_le; simp [orig.property]; omega
      rw [h1, h2]

/-- No live connection with the key: no remote end for it. -/
theorem srcOf_none {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (k : U64)
    (hno : ∀ c ∈ connsOf s, c.key ≠ k) : srcOf s (.Tcp k) = none := by
  obtain ⟨o, ho, hsome, -⟩ := DnsEngineTakeReplyServer.connection_remote_loop_spec s.connections
    s.connection_count k _ none 0#usize rfl
  cases o with
  | none =>
    unfold srcOf
    simp only [reply.connection_remote, ho, ofResult_ok]
  | some e =>
    rcases hsome e rfl with hn | ⟨i, hi, -, hic, hk, -⟩
    · cases hn
    · exfalso
      apply hno _ _ hk
      unfold connsOf
      exact List.mem_iff_getElem.mpr ⟨i, by simp [s.connections.property]; omega, by simp⟩

/-- A state with other connections whose remote ends agree with the old ones
on every queued query keeps `Inv2`. -/
theorem Inv2.conns {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (cc : Usize) (cs : Array Connection C)
    (hkeys : (connsOf { s with connection_count := cc, connections := cs }).Pairwise
      (fun a b => a.key ≠ b.key))
    (hsrc : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ xs, ∀ hh r id q o, x = .Query hh r id q o →
      ∀ d, srcOf s r = some d → srcOf { s with connection_count := cc, connections := cs } r = some d) :
    Inv2 m tr { s with connection_count := cc, connections := cs } := by
  have hqt : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh d,
      xs.countP (qTcpTo s hh d) ≤
        xs.countP (qTcpTo { s with connection_count := cc, connections := cs } hh d) := by
    intro xs hxs hh d
    apply List.countP_mono_left
    intro x hx hq
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm => simp [qTcpTo] at hq
      | Tcp k =>
        simp only [qTcpTo, decide_eq_true_eq] at hq ⊢
        exact ⟨hq.1, hsrc xs hxs _ hx h' (.Tcp k) id q o rfl d hq.2⟩
    | _ => simp [qTcpTo] at hq
  exact ⟨h.slots, h.handles, h.begun, h.servers, h.queries, h.clock, h.backoff, h.armed, h.counted,
    h.strays, h.sendsCap, h.capped, h.worked, h.workCap, h.rowsGood, h.countedGe, h.optOk, h.fails,
    hkeys, fun xs hxs p hp j hj hjc => Nat.le_trans (h.tcpGe xs hxs p hp j hj hjc)
      (Nat.add_le_add_left (hqt xs hxs _ _) _)⟩

theorem keyIs_test (key : U64) (c : Connection) :
    table.Test.test table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key c =
      ok (decide (c.key = key)) := rfl

/-- `remove` of the connection `key`: the other live connections, in order. -/
theorem remove_conns {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (key : U64) (cc : Usize)
    (cs : Array Connection C)
    (h : table.remove Connection.Insts.CoreMarkerCopy
      table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection s.connections s.connection_count key =
        ok (cc, cs)) :
    connsOf { s with connection_count := cc, connections := cs } =
      (connsOf s).filter (fun c => !decide (c.key = key)) := by
  unfold table.remove at h
  have := remove_loop_filter table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key
    (fun c => decide (c.key = key)) (keyIs_test key) s.connections s.connection_count
    s.connection_count.val s.connections 0#usize 0#usize (by simp) (le_refl _) (fun _ _ _ => rfl) _ h
  unfold connsOf
  simpa using this

theorem close_if_idle_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : K m tr s) :
    Ok (tick.Dns.close_if_idle s at_) (fun r => K m tr r.2 ∧ r.2.now = s.now) := by
  intro r h'
  unfold tick.Dns.close_if_idle at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl⟩
  · ok_simp h'
    obtain ⟨c, -, idle, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl⟩
    · ok_simp h'
      obtain ⟨i, -, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl⟩
      · ok_simp h'
        obtain ⟨b, s1, hs1, h'⟩ := h'
        obtain ⟨h1, hl1, hn1, hc1, hcs1, hcc1, hnone⟩ := outstanding_K s _ h _ hs1
        split at h'
        · rw [ok_eq_ok] at h'; subst h'; exact ⟨h1, hn1⟩
        · rename_i hbf
          have hb : b = false := by simpa using hbf
          ok_simp h'
          obtain ⟨b1, -, h'⟩ := h'
          split at h'
          · ok_simp h'
            obtain ⟨i1, a, hrem, s2, hs2, rfl⟩ := h'
            have hcon := remove_conns s1 c.key i1 a hrem
            have hkeys : (connsOf { s1 with connection_count := i1, connections := a }).Pairwise
                (fun a b => a.key ≠ b.key) := by
              rw [hcon]; exact h1.1.keysOk.filter _
            have hsrc : ∀ xs, QueueProofs.Holds s1.output xs → ∀ x ∈ xs, ∀ hh r id q o,
                x = .Query hh r id q o →
                srcOf { s1 with connection_count := i1, connections := a } r = srcOf s1 r := by
              intro xs hxs x hx hh r id q o hxe
              cases r with
              | Udp l rm => rfl
              | Tcp k =>
                have hk : k ≠ c.key := by
                  have := hnone hb xs hxs x hx
                  subst hxe
                  simpa [usesKey] using this
                by_cases hex : ∃ c' ∈ connsOf s1, c'.key = k
                · obtain ⟨c', hc', rfl⟩ := hex
                  have hc'' : c' ∈ connsOf { s1 with connection_count := i1, connections := a } := by
                    rw [hcon]; exact List.mem_filter.mpr ⟨hc', by simpa using hk⟩
                  rw [srcOf_conn _ hkeys c' hc'', srcOf_conn _ h1.1.keysOk c' hc']
                · have hno : ∀ c' ∈ connsOf s1, c'.key ≠ k := fun c' hc' he => hex ⟨c', hc', he⟩
                  rw [srcOf_none _ k hno, srcOf_none _ k (fun c' hc' => by
                    rw [hcon] at hc'; exact hno c' (List.mem_filter.mp hc').1)]
            refine ⟨K.enqueue_nf _ (Queued.Close c.key) rfl rfl
              ⟨Inv2.conns h1.1 i1 a hkeys (fun xs hxs x hx hh r id q o hxe d hd => by
                rw [hsrc xs hxs x hx hh r id q o hxe]; exact hd), h1.2⟩ s2 hs2, ?_⟩
            unfold Dns.enqueue at hs2
            ok_simp hs2
            obtain ⟨res, q2, -, rfl⟩ := hs2
            exact hn1
          · rw [ok_eq_ok] at h'; subst h'; exact ⟨h1, hn1⟩

theorem close_idle_loop_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.close_idle_loop s at_)
        (fun r => K m tr s → ∃ s', K m tr s' ∧ r = loopFields' s') := by
  apply tick.Dns.close_idle_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) at_, Ok (f s at_)
      (fun r => K m tr s → ∃ s', K m tr s' ∧ r = loopFields' s'))
  · exact Ok.admissible2 (fun (s : Dns L S A C Q P X) _ r => K m tr s → ∃ s', K m tr s' ∧ r = loopFields' s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hs1 := (close_if_idle_K s at_ hs _ h1).1
      split at h
      · exact ih s1 at_ r h hs1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hs1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem close_idle_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (h : K m tr s) : Ok (tick.Dns.close_idle s) (K m tr) := by
  intro s' h'
  unfold tick.Dns.close_idle at h'
  ok_simp h'
  obtain ⟨i, i1, i2, i3, o, o1, q, c, sl, s1, a, a1, hl, rfl⟩ := h'
  obtain ⟨s2, hs2, he⟩ := close_idle_loop_K s 0#usize _ hl h
  simp only [loopFields', Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  exact hs2

/-- A tick from a state with no query queued, whose lookups' work is all
accounted (`WF`), keeps `Inv2`. -/
theorem tick_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (elapsed : U64)
    (hi : Inv cfg d s) (h : J m tr s) (hw : WF tr s) (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m)
    (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16) :
    Ok (tick.Dns.tick s elapsed) (K m tr) := by
  intro s' h'
  unfold tick.Dns.tick at h'
  ok_simp h'
  obtain ⟨s1, hs1, s2, hs2, h'⟩ := h'
  obtain ⟨hj1, -⟩ := advance_J s elapsed h hw s1 hs1
  have hi1 := advance_inv s elapsed hi s1 hs1
  have hk2 := service_K s1 hi1 (K.of_J hj1) (QNext.of_noq hj1.2.1) hm hm0 htw hL s2 hs2
  exact close_idle_K s2 hk2 s' h'

end DnsResolverLog
