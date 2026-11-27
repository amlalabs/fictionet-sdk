import DnsResolverLogReply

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
    (hcfg : s'.config = s.config := by rfl) : K m tr s' := by
  obtain ⟨hi, hh⟩ := h
  obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ hi.slots at_ slot hp.1 hp.2
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hi.slots, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
      List.getElem?_eq_getElem]
  refine ⟨Inv2.setRow hi (by rw [hl]; exact hi.slots) at_.val p' (fun p hp' => ?_) ?_ hnow hq hcfg,
    by rw [QHolds, hq]; exact hh⟩
  · rw [hpl] at hp'; cases hp'; exact hsame
  · rw [hl]
    have := set_live s.lookups hi.slots slot p' at_.val o ho hso
    simp only [hp.1, ↓reduceIte] at this
    exact this

/-- Queueing an output that is not a query keeps `K`. -/
theorem K.enqueue {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (x : Queued) (hx : isQuery x = false) (h : K m tr s) :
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
      (QueueProofs.holds_unique _ _ _ hys h3))⟩), _, h3⟩
  · subst h3
    exact ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨xs, hxs, hfilt ys (Or.inr
      (QueueProofs.holds_unique _ _ _ hys hxs))⟩), _, hxs⟩

theorem finish_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : K m tr s)
    (hat : at_.val < s.lookups.count.val) :
    Ok (tick.Dns.finish s at_ why) (K m tr) := by
  intro s' h'
  exact ⟨finish_inv2 s at_ why h.1 hat h.2 s' h', (finish_queue s at_ why h.2 s' h').2.1⟩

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
    fun xs hxs hh d hnl => ?_, fun xs hxs p hp => ?_, fun xs hxs hh hnl => ?_⟩
  · have := h.clock e he t' ht'; simp only; omega
  · simp only; rw [hrec xs hxs]; exact h.backoff xs hxs hh d
  · simp only at ht0; rw [hrec xs hxs] at ht0; exact h.armed xs hxs p hp j hj hjc t0 ht0
  · simp only; rw [hrec xs hxs]; exact h.counted xs hxs p hp j hj hjc
  · simp only; rw [hrec xs hxs]; exact h.strays xs hxs p hp d' hd
  · simp only; rw [hrec xs hxs]; exact h.capped xs hxs hh d hnl
  · exact h.worked xs hxs p hp
  · exact h.workCap xs hxs hh hnl

theorem expire_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : J m tr s) (hat : at_.val < s.lookups.count.val) :
    Ok (tick.Dns.expire s at_) (fun r => J m tr r.2 ∧ r.2.now = s.now) := by
  intro r h'
  unfold tick.Dns.expire at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl⟩
  · ok_simp h'
    obtain ⟨p, -, h'⟩ := h'
    split at h'
    · ok_simp h'
      obtain ⟨s1, h1, rfl⟩ := h'
      exact ⟨finish_J s at_ _ h hat s1 h1, (finish_queue s at_ _ h.2.2 s1 h1).1⟩
    · split at h'
      · ok_simp h'
        obtain ⟨s1, h1, rfl⟩ := h'
        exact ⟨finish_J s at_ _ h hat s1 h1, (finish_queue s at_ _ h.2.2 s1 h1).1⟩
      · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl⟩

theorem advance_loop_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.advance_loop s at_)
        (fun r => J m tr s → ∃ s', J m tr s' ∧ s'.now = s.now ∧ r = loopFields s') := by
  apply tick.Dns.advance_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) at_, Ok (f s at_)
      (fun r => J m tr s → ∃ s', J m tr s' ∧ s'.now = s.now ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun (s : Dns L S A C Q P X) _ r =>
      J m tr s → ∃ s', J m tr s' ∧ s'.now = s.now ∧ r = loopFields s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      obtain ⟨hs1, hn1⟩ := expire_J s at_ hs (by scalar_tac) _ h1
      split at h
      · obtain ⟨s2, hs2, hn2, rfl⟩ := ih s1 at_ r h hs1
        exact ⟨s2, hs2, hn2.trans hn1, rfl⟩
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        obtain ⟨s2, hs2, hn2, rfl⟩ := ih s1 at1 r h hs1
        exact ⟨s2, hs2, hn2.trans hn1, rfl⟩
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl, rfl⟩

/-- `advance` from a state with no query queued. -/
theorem advance_J {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : J m tr s) :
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
  obtain ⟨s2, hs2, hn2, he⟩ := advance_loop_J _ 0#usize _ hl hJ0
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨rfl, -, -, -, -, -, rfl, rfl, rfl, rfl, rfl, -, -, -⟩ := he
  refine ⟨?_, by simp only at hn2 ⊢; rw [hn2]; exact hiv⟩
  obtain ⟨hi2, hn, hq⟩ := hs2
  exact ⟨Inv2.frame hi2 hi2.slots rfl rfl (fun ys hys => ⟨ys, hys, rfl⟩), hn, hq⟩

/-! ## Each lookup serviced once -/

theorem server_count_cnt {S : Usize} (r : Lookup S) (c : Usize) (h : lookup.server_count r = ok c) :
    c.val = cntOf r := by
  unfold lookup.server_count at h
  unfold cntOf
  split at h <;> (rw [ok_eq_ok] at h; subst h; scalar_tac)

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

theorem start_open_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (loc remote : Endpoint) (h : K m tr s)
    (hp : LivePos s at_ slot) :
    Ok (tick.Dns.start_open s slot loc remote) (K m tr) := by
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
  refine K.enqueue _ _ rfl ?_ s' h'
  refine h.write at_ slot hp hsL _ ?_ rfl rfl rfl
  exact ⟨rfl, rfl, rfl, rfl, by have := DnsResolverInv.u32_pred hi1; simp only; omega⟩

theorem service_udp_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (at_ slot : Usize)
    (all_in : Bool) (hi : Inv cfg d s) (h : K m tr s) (hm : m ≤ cfg.udp_minimum.val)
    (hL : L.val < 2 ^ 16) (hp : LivePos s at_ slot)
    (htcp : ∀ p, Array.index_usize s.lookups.rows slot = ok p → p.tcp = false) :
    Ok (tick.Dns.service_udp s at_ slot all_in) (fun r => K m tr r.2) := by
  intro r h'
  unfold tick.Dns.service_udp at h'
  ok_simp h'
  obtain ⟨p, hp0, o, -, h'⟩ := h'
  obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp0
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, rfl⟩ := h'
    exact finish_K s at_ _ h hp.1 s1 hs1
  split at h'
  · ok_simp h'
    obtain ⟨p1, back, hmut, rfl⟩ := h'
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine h.write at_ slot hp hsL _ ?_ rfl rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · rename_i pr hdraw
      obtain ⟨id, port⟩ := pr
      ok_simp h'
      obtain ⟨o1, ho1, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'
        exact ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨ys, hys, rfl⟩), h.2⟩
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
        refine ⟨send_inv2 s at_ slot srv _ id delay all_in h.1 h.2 hL hp.1 hp.2 (fun p' hp' => ?_)
          s1 hs1, ?_⟩
        · rw [hp0, ok_eq_ok] at hp'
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
        · exact send_qholds s slot srv _ id delay all_in h.2 s1 hs1

theorem service_tcp_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : K m tr s)
    (hL : L.val < 2 ^ 16) (hp : LivePos s at_ slot)
    (htcp : ∀ p, Array.index_usize s.lookups.rows slot = ok p → p.tcp = true) :
    Ok (tick.Dns.service_tcp s at_ slot all_in) (fun r => K m tr r.2) := by
  intro r h'
  unfold tick.Dns.service_tcp at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · rename_i pr hdraw
      obtain ⟨id, port⟩ := pr
      ok_simp h'
      obtain ⟨o, ho, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'
        exact ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨ys, hys, rfl⟩), h.2⟩
      · rename_i pr2
        obtain ⟨srv, key⟩ := pr2
        ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        obtain ⟨hsS, -⟩ := tcp_route_next s slot all_in id _ ho srv key rfl
        refine ⟨send_inv2 s at_ slot srv (Route.Tcp key) id s.config.tcp_wait all_in h.1 h.2 hL
          hp.1 hp.2 (fun p' hp' => ⟨hsS, fun loc rem (he : Route.Tcp key = Route.Udp loc rem) =>
            Route.noConfusion he, fun _ _ => htcp p' hp'⟩) s1 hs1,
          send_qholds s slot srv _ id _ all_in h.2 s1 hs1⟩
  · ok_simp h'
    obtain ⟨p, -, choice, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact start_open_K s at_ slot _ _ h hp s1 hs1
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact finish_K s at_ _ h hp.1 s1 hs1

theorem service_one_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (at_ : Usize)
    (hi : Inv cfg d s) (h : K m tr s) (hm : m ≤ cfg.udp_minimum.val) (hL : L.val < 2 ^ 16)
    (hat : at_.val < s.lookups.count.val) :
    Ok (tick.Dns.service_one s at_) (fun r => K m tr r.2) := by
  intro r h'
  unfold tick.Dns.service_one at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  have hp : LivePos s at_ slot := ⟨hat, hslot⟩
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨p, hp0, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨b, -, h'⟩ := h'
      split at h'
      · ok_simp h'
        obtain ⟨all_in, -, first, -, i, -, h'⟩ := h'
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_K s at_ _ h hat s1 hs1
        · split at h'
          · rename_i ht
            exact service_tcp_K s at_ slot all_in h hL hp
              (fun p' hp' => by rw [hp0, ok_eq_ok] at hp'; subst hp'; exact ht) r h'
          · rename_i ht
            exact service_udp_K s at_ slot all_in hi h hm hL hp
              (fun p' hp' => by rw [hp0, ok_eq_ok] at hp'; subst hp'; simpa using ht) r h'
      · rw [ok_eq_ok] at h'; subst h'; exact h

theorem service_loop_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (hm : m ≤ cfg.udp_minimum.val)
    (hL : L.val < 2 ^ 16) :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.service_loop s at_)
        (fun r => Inv cfg d s → K m tr s → ∃ s', Inv cfg d s' ∧ K m tr s' ∧ r = loopFields s') := by
  apply tick.Dns.service_loop.fixpoint_induct
    (motive := fun f => ∀ (s : Dns L S A C Q P X) at_, Ok (f s at_)
      (fun r => Inv cfg d s → K m tr s → ∃ s', Inv cfg d s' ∧ K m tr s' ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun (s : Dns L S A C Q P X) _ r =>
      Inv cfg d s → K m tr s → ∃ s', Inv cfg d s' ∧ K m tr s' ∧ r = loopFields s')
  · intro f ih s at_ r h hi hk
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hi1 := service_one_inv s at_ hi _ h1
      have hk1 := service_one_K s at_ hi hk hm hL (by scalar_tac) _ h1
      split at h
      · exact ih s1 at_ r h hi1 hk1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hi1 hk1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hi, hk, rfl⟩

theorem service_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (hi : Inv cfg d s)
    (h : K m tr s) (hm : m ≤ cfg.udp_minimum.val) (hL : L.val < 2 ^ 16) :
    Ok (tick.Dns.service s) (fun s' => K m tr s') := by
  intro s' h'
  unfold tick.Dns.service at h'
  ok_simp h'
  obtain ⟨i, i1, i2, i3, o, o1, q, c, a, a1, i4, s0, a2, a3, hl, rfl⟩ := h'
  obtain ⟨s2, -, hs2, he⟩ := service_loop_K hm hL s 0#usize _ hl hi h
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨rfl, -, -, -, -, -, rfl, rfl, rfl, rfl, rfl, -, -, -⟩ := he
  exact ⟨Inv2.frame hs2.1 hs2.1.slots rfl rfl (fun ys hys => ⟨ys, hys, rfl⟩), hs2.2⟩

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

/-- `outstanding` puts the queue back as it was. -/
theorem outstanding_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (key : U64) (h : K m tr s) :
    Ok (wake.Dns.outstanding s key) (fun r => K m tr r.2 ∧ r.2.lookups = s.lookups ∧
      r.2.now = s.now) := by
  intro r h'
  unfold wake.Dns.outstanding at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, rfl, rfl⟩
  · ok_simp h'
    obtain ⟨b1, q, hq, rfl⟩ := h'
    obtain ⟨xs, hxs⟩ := h.2
    obtain ⟨q', hq', hh'⟩ := DnsEngineIdle.table_queue_any_spec _ key (usesKey key)
      (uses_test key) s.output xs hxs
    rw [hq, ok_eq_ok, Prod.mk.injEq] at hq'
    obtain ⟨-, rfl⟩ := hq'
    refine ⟨⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨xs, hxs, by
      rw [QueueProofs.holds_unique _ _ _ hys hh']⟩), _, hh'⟩, rfl, rfl⟩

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
        obtain ⟨h1, hl1, hn1⟩ := outstanding_K s _ h _ hs1
        split at h'
        · rw [ok_eq_ok] at h'; subst h'; exact ⟨h1, hn1⟩
        · ok_simp h'
          obtain ⟨b1, -, h'⟩ := h'
          split at h'
          · ok_simp h'
            obtain ⟨i1, a, -, s2, hs2, rfl⟩ := h'
            refine ⟨K.enqueue _ (Queued.Close c.key) rfl ?_ s2 hs2, ?_⟩
            · exact ⟨Inv2.frame h1.1 h1.1.slots rfl rfl (fun ys hys => ⟨ys, hys, rfl⟩), h1.2⟩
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
  obtain ⟨rfl, -, -, -, -, -, rfl, rfl, rfl, -, -, -⟩ := he
  exact ⟨Inv2.frame hs2.1 hs2.1.slots rfl rfl (fun ys hys => ⟨ys, hys, rfl⟩), hs2.2⟩

/-- A tick from a state with no query queued keeps `Inv2`. -/
theorem tick_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (elapsed : U64)
    (hi : Inv cfg d s) (h : J m tr s) (hm : m ≤ cfg.udp_minimum.val) (hL : L.val < 2 ^ 16) :
    Ok (tick.Dns.tick s elapsed) (K m tr) := by
  intro s' h'
  unfold tick.Dns.tick at h'
  ok_simp h'
  obtain ⟨s1, hs1, s2, hs2, h'⟩ := h'
  obtain ⟨hj1, -⟩ := advance_J s elapsed h s1 hs1
  have hi1 := advance_inv s elapsed hi s1 hs1
  have hk2 := service_K s1 hi1 (K.of_J hj1) hm hL s2 hs2
  exact close_idle_K s2 hk2 s' h'

end DnsResolverLog
