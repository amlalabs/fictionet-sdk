import DnsEngine.Inv.Resolver.Log
import DnsEngine.Lemmas.Resolver.TickHelpers

/-! # What one send and one reply do to a lookup's row

Row-level facts the log invariant (`Inv2`) needs: `record` keeps the
request and the current name and, over UDP, sets the server's next-send time
to the send time plus the retry wait (`arm_server`); `ready` reads that time;
a UDP route `udp_route` picks goes to the chosen server's endpoint; the UDP
retry wait is at least `udp_minimum` (RFC 1035 7.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-- `arm_server`: over UDP, server `server`'s next-send time becomes the
row's `next`; nothing else changes. -/
theorem arm_server_spec (p p' : Pending S A) (server : Usize)
    (h : lookup.arm_server p server = ok p') :
    ∃ sn, p' = { p with server_next := sn } ∧
      (p.tcp = false → server.val < S.val → sn.val = p.server_next.val.set server.val p.next) ∧
      (p.tcp = true ∨ ¬ server.val < S.val → sn = p.server_next) := by
  unfold lookup.arm_server at h
  split at h
  · rename_i ht
    rw [ok_eq_ok] at h; subst h
    refine ⟨p.server_next, rfl, ?_, fun _ => rfl⟩
    intro hf; rw [ht] at hf; cases hf
  · rename_i ht
    split at h
    · rename_i hs
      ok_simp h
      obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨a', ha', hav⟩ := spec_ok (Array.update_spec p.server_next server p.next (by scalar_tac))
      rw [ha, ok_eq_ok] at ha'
      subst ha'
      refine ⟨a, rfl, fun _ _ => by rw [hav]; simp [Aeneas.Std.Array.set], fun hor => ?_⟩
      rcases hor with h1 | h1
      · simp at ht; rw [ht] at h1; cases h1
      · exact absurd (by scalar_tac) h1
    · rename_i hs
      rw [ok_eq_ok] at h; subst h
      exact ⟨p.server_next, rfl, by intro _ h2; exact absurd (by scalar_tac) hs, fun _ => rfl⟩

/-- What `rotate` and `count_send` leave as it was. -/
structure Keeps (p p' : Pending S A) : Prop where
  request : p'.request = p.request
  current : p'.current = p.current
  server_next : p'.server_next = p.server_next
  tcp : p'.tcp = p.tcp
  removed : p'.removed = p.removed
  edns : p'.edns = p.edns
  attempts : p'.attempts = p.attempts
  attempt_count : p'.attempt_count = p.attempt_count

theorem rotate_keeps (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool) :
    Ok (lookup.rotate p server retry all_in) (Keeps p) := by
  intro p1 h1
  unfold lookup.rotate at h1
  ok_simp h1
  obtain ⟨q1, hq1, h1⟩ := h1
  have : Keeps p q1 := by
    split at hq1 <;> (rw [ok_eq_ok] at hq1; subst hq1; exact {
      request := rfl, current := rfl, server_next := rfl, tcp := rfl,
      removed := rfl, edns := rfl, attempts := rfl, attempt_count := rfl })
  obtain ⟨place, -, h1⟩ := h1
  split at h1
  · ok_simp h1
    obtain ⟨a, _, i, _hr24⟩ := h1; obtain ⟨_, a1, _, _hr25⟩ := _hr24; obtain ⟨i1, _, b, _hr26⟩ := _hr25
    obtain ⟨-, h1⟩ := _hr26
    split at h1 <;> (rw [ok_eq_ok] at h1; subst h1; exact {
      request := this.request, current := this.current, server_next := this.server_next,
      tcp := this.tcp, removed := this.removed, edns := this.edns,
      attempts := this.attempts, attempt_count := this.attempt_count })
  · ok_simp h1
    obtain ⟨b, -, h1⟩ := h1
    split at h1 <;> (rw [ok_eq_ok] at h1; subst h1; exact {
      request := this.request, current := this.current, server_next := this.server_next,
      tcp := this.tcp, removed := this.removed, edns := this.edns,
      attempts := this.attempts, attempt_count := this.attempt_count })

theorem count_send_keeps (p : Pending S A) (server : Usize) :
    Ok (lookup.count_send p server) (Keeps p) := by
  intro p2 h2
  unfold lookup.count_send at h2
  split at h2
  · split at h2
    · ok_simp h2; obtain ⟨_, _, _, _hr23⟩ := h2; obtain ⟨-, _, -, rfl⟩ := _hr23; exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      tcp := rfl,
      removed := rfl,
      edns := rfl,
      attempts := rfl,
      attempt_count := rfl }
    · ok_simp h2; obtain ⟨_, _, _, _hr22⟩ := h2; obtain ⟨-, _, -, rfl⟩ := _hr22; exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      tcp := rfl,
      removed := rfl,
      edns := rfl,
      attempts := rfl,
      attempt_count := rfl }
  · rw [ok_eq_ok] at h2; subst h2; exact {
    request := rfl,
    current := rfl,
    server_next := rfl,
    tcp := rfl,
    removed := rfl,
    edns := rfl,
    attempts := rfl,
    attempt_count := rfl }

/-- `record` keeps the row's request, current name and transport; over UDP
the chosen server's next-send time becomes the send time plus `delay`. -/
structure RecordLog (p p' : Pending S A) (server : Usize) (attempt : Attempt) (delay : U64) : Prop where
  request : p'.request = p.request
  current : p'.current = p.current
  tcp : p'.tcp = p.tcp
  udp_arm : p.tcp = false → server.val < S.val →
    p'.server_next.val = p.server_next.val.set server.val p'.next ∧
    p'.next.val = attempt.sent.val + delay.val
  tcp_unchanged : p.tcp = true → p'.server_next = p.server_next

theorem record_log (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    RecordLog p p' server attempt delay := by
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, _hr17⟩ := h; obtain ⟨i, _, a1, _hr18⟩ := _hr17; obtain ⟨i1, _, p2, _hr19⟩ := _hr18
  obtain ⟨h2, b, _, _hr20⟩ := _hr19; obtain ⟨i2, hi2, i3, _hr21⟩ := _hr20; obtain ⟨-, hfin⟩ := _hr21
  obtain ⟨sn, hp', hsn, hsn'⟩ := arm_server_spec _ _ server hfin
  have hk1 := rotate_keeps p server retry all_in p1 h1
  have hk2 := count_send_keeps _ server p2 h2
  have r1 := hk1.request; have c1 := hk1.current; have n1 := hk1.server_next; have t1 := hk1.tcp
  have r2 := hk2.request; have c2 := hk2.current; have n2 := hk2.server_next; have t2 := hk2.tcp
  simp only at r2 c2 n2 t2
  have hi2v : i2.val = attempt.sent.val + delay.val := by
    have := UScalar.add_equiv attempt.sent delay
    rw [hi2] at this; simp at this; omega
  subst hp'
  refine {
    request := by simp only; rw [r2, r1],
    current := by simp only; rw [c2, c1],
    tcp := by simp only; rw [t2, t1],
    udp_arm := fun hf hs => ⟨?_, hi2v⟩,
    tcp_unchanged := fun ht => ?_ }
  · simp only
    rw [hsn (by simp only; rw [t2, t1]; exact hf) hs]
    simp only; rw [n2, n1]
  · simp only
    rw [hsn' (Or.inl (by simp only; rw [t2, t1]; exact ht)), n2, n1]

/-- `record` keeps the servers' marks and the extension, takes the preference
away, and adds at most the new transmission to those in flight. -/
theorem record_more (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    p'.removed = p.removed ∧ p'.edns = p.edns ∧ p'.preferred = none ∧
      ∀ a ∈ attList p', a ∈ attList p ∨ a = attempt := by
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, _hr12⟩ := h; obtain ⟨i, ha, a1, _hr13⟩ := _hr12; obtain ⟨i1, _, p2, _hr14⟩ := _hr13
  obtain ⟨h2, b, _, _hr15⟩ := _hr14; obtain ⟨i2, _, i3, _hr16⟩ := _hr15; obtain ⟨-, hfin⟩ := _hr16
  obtain ⟨sn, hp', -, -⟩ := arm_server_spec _ _ server hfin
  have _hs11 := rotate_keeps p server retry all_in p1 h1; have m1 := _hs11.removed; have e1 := _hs11.edns
  have at1 := _hs11.attempts; have ac1 := _hs11.attempt_count
  have _hs10 := count_send_keeps _ server p2 h2; have m2 := _hs10.removed; have e2 := _hs10.edns
  have at2 := _hs10.attempts; have ac2 := _hs10.attempt_count
  simp only at m2 e2 at2 ac2
  subst hp'
  refine ⟨by simp only; rw [m2, m1], by simp only; rw [e2, e1], rfl, fun x hx => ?_⟩
  unfold attList at hx ⊢
  simp only at hx
  rw [at2, ac2] at hx
  split at ha
  · ok_simp ha
    obtain ⟨a', ha', i', _hr9⟩ := ha; obtain ⟨hi', heq⟩ := _hr9
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hae, hie⟩ := heq
    obtain ⟨a'', ha'', hav⟩ := spec_ok (Array.update_spec p1.attempts p1.attempt_count attempt
      (by scalar_tac))
    rw [ha', ok_eq_ok] at ha''
    subst ha''
    have hiv : a.val = (p1.attempts.val.set p1.attempt_count.val attempt) := by
      rw [← hae, hav]; simp [Aeneas.Std.Array.set]
    have hcnt : i.val = p1.attempt_count.val + 1 := by rw [← hie]; exact DnsResolverInv.usize_succ hi'
    rw [hiv, hcnt, DnsResolverInv.take_set_succ _ _ _ (by rw [p1.attempts.property]; scalar_tac)] at hx
    rw [at1, ac1] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl hx
    · simp at hx; exact Or.inr hx
  · rw [ok_eq_ok, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    rw [at1, ac1] at hx
    exact Or.inl hx

/-- `table::remove` keeps only rows it was given among the first `count`. -/
theorem remove_loop_sub {T K : Type} {N : Usize} (inst : table.Test K T) (test : K)
    (orig : Array T N) (count : Usize) :
    ∀ (n : Nat) (rows : Array T N) (kept at_ : Usize), count.val - at_.val = n →
      kept.val ≤ at_.val →
      (∀ i (hi : i < N.val), at_.val ≤ i →
        rows.val[i]'(by rw [rows.property]; exact hi) = orig.val[i]'(by rw [orig.property]; exact hi)) →
      (∀ x ∈ rows.val.take kept.val, x ∈ orig.val.take count.val) →
      ∀ r, table.remove_loop inst rows count test kept at_ = ok r →
        ∀ x ∈ r.2.val.take r.1.val, x ∈ orig.val.take count.val := by
  intro n
  induction n with
  | zero =>
    intro rows kept at_ hn hka hsame hsub r hr
    have hge : ¬ (at_ < count) := by scalar_tac
    unfold table.remove_loop at hr
    simp only [hge, ↓reduceIte, ok_eq_ok] at hr
    subst hr
    exact hsub
  | succ n ih =>
    intro rows kept at_ hn hka hsame hsub r hr
    have hlt : at_ < count := by scalar_tac
    unfold table.remove_loop at hr
    simp only [hlt, ↓reduceIte] at hr
    split at hr
    · rename_i hN
      have hN' : at_.val < N.val := by scalar_tac
      ok_simp hr
      obtain ⟨row, hrow, b, _hr8⟩ := hr; obtain ⟨-, hr⟩ := _hr8
      have hl : at_.val < rows.val.length := by rw [rows.property]; exact hN'
      have hrowv : row = rows.val[at_.val]'hl := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl] at hrow
        exact hrow.symm
      split at hr
      · ok_simp hr
        obtain ⟨a1, ha1, hr⟩ := hr
        have ha1v := DnsResolverInv.usize_succ ha1
        exact ih rows kept a1 (by omega) (by omega)
          (fun i hi hai => hsame i hi (by omega)) hsub r hr
      · ok_simp hr
        obtain ⟨rows1, hu, k1, _hr7⟩ := hr; obtain ⟨hk1, a1, ha1, hr⟩ := _hr7
        have ha1v := DnsResolverInv.usize_succ ha1
        have hk1v := DnsResolverInv.usize_succ hk1
        obtain ⟨rows1', hu', hrv⟩ := spec_ok (Array.update_spec rows kept row (by scalar_tac))
        rw [hu, ok_eq_ok] at hu'
        subst hu'
        have hkN : kept.val < N.val := by omega
        refine ih rows1 k1 a1 (by omega) (by omega) (fun i hi hai => ?_) (fun x hx => ?_) r hr
        · have : rows1.val = rows.val.set kept.val row := by rw [hrv]; simp [Aeneas.Std.Array.set]
          simp only [this, List.getElem_set]
          split
          · omega
          · exact hsame i hi (by omega)
        · have : rows1.val = rows.val.set kept.val row := by rw [hrv]; simp [Aeneas.Std.Array.set]
          rw [this, hk1v, DnsResolverInv.take_set_succ _ _ _ (by rw [rows.property]; exact hkN)] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hsub x hx
          · simp at hx
            subst hx
            rw [hrowv, hsame at_.val hN' (le_refl _)]
            exact List.mem_take_iff_getElem.mpr ⟨at_.val, by simp [orig.property]; omega, rfl⟩
    · ok_simp hr
      obtain ⟨a1, ha1, hr⟩ := hr
      have ha1v := DnsResolverInv.usize_succ ha1
      exact ih rows kept a1 (by omega) (by omega) (fun i hi hai => hsame i hi (by omega)) hsub r hr

/-- `ready`: the server's next-send time has come. -/
theorem ready_le (p : Pending S A) (server : Usize) (now : U64)
    (h : lookup.ready p server now = ok true) :
    ∃ hs : server.val < S.val,
      (p.server_next.val[server.val]'(by rw [p.server_next.property]; exact hs)).val ≤ now.val := by
  unfold lookup.ready at h
  split at h
  · simp at h
  · rename_i hs
    have hsv : server.val < S.val := by scalar_tac
    have hl : server.val < p.server_next.val.length := by rw [p.server_next.property]; exact hsv
    have hidx : Array.index_usize p.server_next server = ok (p.server_next.val[server.val]'hl) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
    simp only [hidx, bind_ok, bind_tc_ok, ok_eq_ok] at h
    refine ⟨hsv, ?_⟩
    simp at h
    scalar_tac

/-- The UDP retry wait is at least `udp_minimum`. -/
theorem udp_delay_ge (cfg : Config P X) (predicted d : U64)
    (h : Config.udp_delay cfg predicted = ok d) : cfg.udp_minimum.val ≤ d.val := by
  unfold Config.udp_delay at h
  ok_simp h
  obtain ⟨i, _, i1, _hr5⟩ := h; obtain ⟨_, w, _, _hr6⟩ := _hr5; obtain ⟨i2, hi2, h⟩ := _hr6
  have hi2v : i2.val = cfg.udp_minimum.val := by
    simp only [lift, ok_eq_ok] at hi2; subst hi2; scalar_tac
  split at h
  · rw [ok_eq_ok] at h; subst h; scalar_tac
  · rename_i hlt
    rw [ok_eq_ok] at h; subst h
    scalar_tac

/-- A UDP send's retry wait is at least `udp_minimum`. -/
theorem route_delay_ge (s : Dns L S A C Q P X) (loc rem : Endpoint)
    (d : U64) (h : tick.Dns.route_delay s (.Udp loc rem) = ok d) :
    s.config.udp_minimum.val ≤ d.val := by
  unfold tick.Dns.route_delay at h
  ok_simp h
  obtain ⟨pr, -, h⟩ := h
  exact udp_delay_ge _ _ _ h

theorem udp_source_loop_rem (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option (U16 × U16)) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (c : Config P X) (a : Array (Pending S A) L) (a1 : Array U16 L) (i4 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a2 : Array Connection C) (a3 : Array Open C)
    (id port : U16) (remote : Endpoint) (wanted : Address) :
    ∀ source, Ok (tick.Dns.udp_source_loop i i1 i2 i3 o o1 q c a a1 i4 s a2 a3 id port remote
      wanted source) (fun r => ∀ route, r = some route → ∃ loc, route = Route.Udp loc remote) := by
  apply tick.Dns.udp_source_loop.fixpoint_induct i i1 i2 i3 o o1 q c a a1 i4 s a2 a3 id port
    remote wanted (motive := fun f => ∀ source, Ok (f source)
      (fun r => ∀ route, r = some route → ∃ loc, route = Route.Udp loc remote))
  · exact Ok.admissible1 (fun _ r => ∀ route, r = some route → ∃ loc, route = Route.Udp loc remote)
  · intro f ih source r h
    dsimp only at h
    split at h
    · split at h
      · ok_simp h
        obtain ⟨frm, _, b, _hr4⟩ := h; obtain ⟨-, h⟩ := _hr4
        split at h
        · ok_simp h
          obtain ⟨b1, -, h⟩ := h
          split at h
          · rw [ok_eq_ok] at h; subst h
            intro route hr
            simp only [Option.some.injEq] at hr
            exact ⟨_, hr.symm⟩
          · ok_simp h
            obtain ⟨s1, -, h⟩ := h
            exact ih s1 r h
        · ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro route hr; cases hr

/-- A route `udp_source` gives goes to the server's endpoint. -/
theorem udp_source_rem (self : Dns L S A C Q P X) (slot server : Usize)
    (id port : U16) :
    Ok (tick.Dns.udp_source self slot server id port)
      (fun r => ∀ route, r = some route → ∀ p, Array.index_usize self.lookups.rows slot = ok p →
        ∃ loc rem, Array.index_usize p.request.servers server = ok rem ∧ route = Route.Udp loc rem) := by
  intro r h
  unfold tick.Dns.udp_source at h
  split at h
  · rw [ok_eq_ok] at h; subst h; intro route hr; cases hr
  · ok_simp h
    obtain ⟨p, hp, remote, _hr3⟩ := h; obtain ⟨hrem, wanted, -, h⟩ := _hr3
    intro route hr p' hp'
    rw [hp, ok_eq_ok] at hp'
    subst hp'
    obtain ⟨loc, hl⟩ := udp_source_loop_rem _ _ _ _ _ _ _ _ _ _ _ _ _ _ id port remote wanted _ r h
      route hr
    exact ⟨loc, remote, hrem, hl⟩

theorem udp_route_loop_rem (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option (U16 × U16)) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id port : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.udp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count server)
      (fun r => ∀ srv route, r = some (srv, route) → ∀ p, Array.index_usize a3 slot = ok p →
        ∃ loc rem, Array.index_usize p.request.servers srv = ok rem ∧ route = Route.Udp loc rem) := by
  apply tick.Dns.udp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv route, r = some (srv, route) → ∀ p, Array.index_usize a3 slot = ok p →
        ∃ loc rem, Array.index_usize p.request.servers srv = ok rem ∧ route = Route.Udp loc rem))
  · exact Ok.admissible1 (fun _ r => ∀ srv route, r = some (srv, route) →
      ∀ p, Array.index_usize a3 slot = ok p →
        ∃ loc rem, Array.index_usize p.request.servers srv = ok rem ∧ route = Route.Udp loc rem)
  · intro f ih server r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨p, _, b, _hr2⟩ := h; obtain ⟨-, b1, -, h⟩ := _hr2
      split at h
      · ok_simp h
        obtain ⟨o2, ho2, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
        · rename_i route0
          rw [ok_eq_ok] at h; subst h
          intro srv route hr p' hp'
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact udp_source_rem _ slot server id port _ ho2 route0 rfl p' hp'
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

/-- `udp_route` picks a route to the chosen server's endpoint. -/
theorem udp_route_rem (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) →
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          ∃ loc rem, Array.index_usize p.request.servers srv = ok rem ∧ route = Route.Udp loc rem) := by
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
      obtain ⟨p, _, count, _hr1⟩ := h; obtain ⟨-, h⟩ := _hr1
      exact udp_route_loop_rem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        0#usize r h
  · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

end DnsResolverLog
