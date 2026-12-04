import DnsEngine.Lemmas.Resolver.LogTickHelpers

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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

theorem QNext.of_noq {L S A C Q P X : Usize} {s : Dns L S A C Q P X} (hn : NoQ s) : QNext s := by
  intro xs hxs p _ ⟨r, id, q, o, hm⟩
  have := hn xs hxs _ hm
  simp [isQuery] at this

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
