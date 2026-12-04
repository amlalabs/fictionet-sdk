import DnsEngine.Lemmas.Resolver.TickHelpers

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

theorem expire_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.expire s at_) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.expire at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨p, -, h'⟩ := h'
    split at h'
    · ok_simp h'
      obtain ⟨s1, h1, rfl⟩ := h'
      exact finish_inv s at_ _ h timeout_ok s1 h1
    · split at h'
      · ok_simp h'
        obtain ⟨s1, h1, rfl⟩ := h'
        exact finish_inv s at_ _ h exhausted_ok s1 h1
      · rw [ok_eq_ok] at h'; subst h'; exact h

/-- The fields of a state, as the tick loops return them. -/
def loopFields (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups.rows, s.lookups.order, s.lookups.count, s.rtts,
    s.connections, s.opening)

theorem advance_loop_inv {cfg : Config P X} {d : List (U16 × U16)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.advance_loop s at_)
        (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s') := by
  apply tick.Dns.advance_loop.fixpoint_induct
    (motive := fun f => ∀ s at_, Ok (f s at_)
      (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun s _ r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hs1 := expire_inv s at_ hs _ h1
      split at h
      · exact ih s1 at_ r h hs1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hs1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem advance_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : Inv cfg d s) :
    Ok (tick.Dns.advance s elapsed) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.advance at h'
  ok_simp h'
  obtain ⟨i, _, i1, _hr48⟩ := h'; obtain ⟨i2, i3, i4, _hr49⟩ := _hr48; obtain ⟨o, o1, q, _hr50⟩ := _hr49
  obtain ⟨c, a, a1, _hr51⟩ := _hr50; obtain ⟨i5, s0, a2, _hr52⟩ := _hr51
  obtain ⟨a3, hl, i6, _hr53⟩ := _hr52; obtain ⟨a4, -, rfl⟩ := _hr53
  obtain ⟨s2, hs2, he⟩ := advance_loop_inv _ 0#usize _ hl (h.same rfl rfl rfl rfl)
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨_, _, _, _hr44⟩ := he; obtain ⟨_, rfl, _, _hr45⟩ := _hr44
  obtain ⟨rfl, rfl, rfl, _hr46⟩ := _hr45; obtain ⟨_, _, _, _hr47⟩ := _hr46; obtain ⟨-, -⟩ := _hr47
  exact hs2.same rfl rfl rfl rfl

/-! ## Sending a query -/

/-- The fields of a state, as the loops that keep the lookup table whole
return them. -/
def loopFields' (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups, s.rtts, s.connections, s.opening)

theorem touch_loop_inv {cfg : Config P X} {d : List (U16 × U16)}
    (key : U64) :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.touch_loop s key at_)
        (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s') := by
  apply tick.Dns.touch_loop.fixpoint_induct key
    (motive := fun f => ∀ s at_, Ok (f s at_)
      (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s'))
  · exact Ok.admissible2 (fun s _ r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · split at h
      · ok_simp h
        obtain ⟨c, -, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨c1, back, _, _hr43⟩ := h; obtain ⟨at1, -, h⟩ := _hr43
          exact ih _ at1 r h (hs.same rfl rfl rfl rfl)
        · ok_simp h
          obtain ⟨at1, -, h⟩ := h
          exact ih _ at1 r h hs
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih _ at1 r h hs
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem touch_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (route : Route) (h : Inv cfg d s) :
    Ok (tick.Dns.touch s route) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.touch at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨i, i1, i2, _hr39⟩ := h'; obtain ⟨i3, o, o1, _hr40⟩ := _hr39
    obtain ⟨q, c, sl, _hr41⟩ := _hr40; obtain ⟨s1, a, a1, _hr42⟩ := _hr41; obtain ⟨hl, rfl⟩ := _hr42
    obtain ⟨s2, hs2, he⟩ := touch_loop_inv _ s 0#usize _ hl h
    simp only [loopFields', Prod.mk.injEq] at he
    obtain ⟨_, _, _, _hr36⟩ := he; obtain ⟨_, rfl, _, _hr37⟩ := _hr36
    obtain ⟨rfl, rfl, rfl, _hr38⟩ := _hr37; obtain ⟨-, -, -⟩ := _hr38
    exact hs2.same rfl rfl rfl rfl

/-- The root name's octets are a valid domain name's. -/
theorem nameOk_root : NameOk names.Name.ROOT :=
  ⟨[], DnsQueryWire.root_valid, DnsResolverRun.root_nameOf _ _⟩

/-- The question a row's query asks: its request's, with a valid name and no
zone-transfer QTYPE. -/
theorem question_ok {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : U16) (h : Inv cfg d s) :
    Ok (Dns.question s slot) (fun q => NameOk q.name ∧ q.qtype.val ≠ 252) := by
  intro q h'
  unfold Dns.question at h'
  ok_simp h'
  obtain ⟨at_, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨nameOk_root, by decide⟩
  · ok_simp h'
    obtain ⟨row, hrow, rfl⟩ := h'
    obtain ⟨hs, rfl⟩ := rows_index _ _ _ hrow
    obtain ⟨h1, h2, h3, -⟩ := rowsOk_get h.rows at_ hs
    exact ⟨by simp only; rw [h1]; exact h2, h3⟩

theorem send_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (route : Route) (id : U16) (delay : U64)
    (all_in : Bool) (h : Inv cfg d s) (hsrv : server.val < S.val)
    (hnext : ∀ p, Array.index_usize s.lookups.rows slot = ok p →
      ∃ ai, lookup.is_next p server s.config.retry_limit ai = ok true)
    (hdraw : ∃ port, (id, port) ∈ d ∧ ∀ loc rem, route = .Udp loc rem → loc.port = port)
    (hudp : ∀ loc rem, route = .Udp loc rem →
      Dns.QueryPortRange (portFin loc.port) ∧ portFin loc.port ∉ excludedOf cfg ∧
        Dns.Endpoint.SameFamily (epOf loc) (epOf rem) ∧ (epOf loc).addr ∈ unicastOf cfg) :
    Ok (tick.Dns.send s slot server route id delay all_in) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.send at h'
  split at h'
  · ok_simp h'
    obtain ⟨p, hp, opt, _hr30⟩ := h'; obtain ⟨hopt, p1, back, _hr31⟩ := _hr30
    obtain ⟨hmut, p2, hrec, _hr32⟩ := _hr31; obtain ⟨i, _, s1, _hr33⟩ := _hr32
    obtain ⟨htouch, i1, _, _hr34⟩ := _hr33; obtain ⟨question, hq, p3, _hr35⟩ := _hr34
    obtain ⟨-, h'⟩ := _hr35
    obtain ⟨hs, rfl⟩ := rows_index _ _ _ hp
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    have hrow := rowsOk_get h.rows slot hs
    obtain ⟨ai, hnx⟩ := hnext _ hp
    have helig := is_next_elig _ server _ ai hnx hsrv
    rw [h.config] at helig
    have hrow2 := record_rowOk _ server _ _ _ _ hrow h.dims.1 h.dims.2 hsrv helig p2 hrec
    have hinv0 : Inv cfg d ({ s with client_credits := i, lookups := { s.lookups with
        rows := s.lookups.rows.set slot p2 } } : Dns L S A C Q P X) :=
      h.row slot p2 hrow2 rfl rfl rfl rfl
    have hs1 := touch_inv _ route hinv0 s1 htouch
    have hs1' : Inv cfg d { s1 with draw := none } :=
      {
        config := hs1.config,
        cfgOk := hs1.cfgOk,
        queue := hs1.queue,
        rows := hs1.rows,
        draw := (fun _ _ h => by cases h),
        dims := hs1.dims }
    obtain ⟨hqn, hqt⟩ := question_ok _ i1 hs1' question hq
    refine enqueue_inv _ _ hs1' ?_ s' h'
    refine { name_ok := hqn, not_axfr := hqt, opt_le := ?_, drawn := hdraw, udp_route := hudp }
    intro sz hsz
    split at hopt
    · rw [ok_eq_ok] at hopt; subst hopt
      simp only [Option.some.injEq] at hsz; subst hsz
      exact hrow.udp_size_le
    · rw [ok_eq_ok] at hopt; subst hopt; cases hsz
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## The UDP route a query goes on -/

/-- A UDP route from source `j` of `sources` (one of the first `count`)
with port `port`. -/
def FromSources (sources : Array Endpoint P) (count : Usize) (port : U16)
    (r : Route) : Prop :=
  ∃ j, ∃ hj : j < P.val, j < count.val ∧ ∃ remote,
    r = .Udp { sources.val[j]'(by rw [sources.property]; exact hj) with port } remote

/-- A UDP route from a configured source with port `port`. -/
def FromSource (c : Config P X) (port : U16) (r : Route) : Prop :=
  FromSources c.sources c.source_count port r

theorem udp_source_loop_src (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option (U16 × U16)) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (c : Config P X) (a : Array (Pending S A) L) (a1 : Array U16 L) (i4 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a2 : Array Connection C) (a3 : Array Open C)
    (id port : U16) (remote : Endpoint) (wanted : Address) :
    ∀ source, Ok (tick.Dns.udp_source_loop i i1 i2 i3 o o1 q c a a1 i4 s a2 a3 id port remote
      wanted source) (fun r => ∀ route, r = some route → FromSource c port route) := by
  apply tick.Dns.udp_source_loop.fixpoint_induct i i1 i2 i3 o o1 q c a a1 i4 s a2 a3 id port
    remote wanted (motive := fun f => ∀ source, Ok (f source)
      (fun r => ∀ route, r = some route → FromSource c port route))
  · exact Ok.admissible1 (fun _ r => ∀ route, r = some route → FromSource c port route)
  · intro f ih source r h
    dsimp only at h
    split at h
    · split at h
      · ok_simp h
        obtain ⟨frm, hfrm, b, _hr29⟩ := h; obtain ⟨-, h⟩ := _hr29
        obtain ⟨hs, rfl⟩ : ∃ hs : source.val < P.val,
            frm = c.sources.val[source.val]'(by rw [c.sources.property]; exact hs) := by
          by_cases hs : source.val < P.val
          · have hl : source.val < c.sources.val.length := by rw [c.sources.property]; exact hs
            have hidx : Array.index_usize c.sources source = ok (c.sources.val[source.val]'hl) := by
              simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
            rw [hidx, ok_eq_ok] at hfrm
            exact ⟨hs, hfrm.symm⟩
          · have hl : c.sources.val.length ≤ source.val := by rw [c.sources.property]; omega
            have hidx : Array.index_usize c.sources source = fail .arrayOutOfBounds := by
              simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_none hl]
            rw [hidx] at hfrm
            exact absurd hfrm fail_not_ok
        rename_i hsc _
        split at h
        · ok_simp h
          obtain ⟨b1, -, h⟩ := h
          split at h
          · rw [ok_eq_ok] at h; subst h
            intro route hr
            simp only [Option.some.injEq] at hr
            subst hr
            exact ⟨source.val, hs, by scalar_tac, ⟨remote, rfl⟩⟩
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

theorem udp_source_src (self : Dns L S A C Q P X) (slot server : Usize)
    (id port : U16) :
    Ok (tick.Dns.udp_source self slot server id port)
      (fun r => ∀ route, r = some route → FromSource self.config port route) := by
  intro r h
  unfold tick.Dns.udp_source at h
  split at h
  · rw [ok_eq_ok] at h; subst h; intro route hr; cases hr
  · ok_simp h
    obtain ⟨p, _, remote, _hr28⟩ := h; obtain ⟨-, wanted, -, h⟩ := _hr28
    exact udp_source_loop_src _ _ _ _ _ _ _ _ _ _ _ _ _ _ id port remote wanted _ r h

theorem udp_route_loop_src (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option (U16 × U16)) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id port : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.udp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count server)
      (fun r => ∀ srv route, r = some (srv, route) →
        FromSources a i12 port route) := by
  apply tick.Dns.udp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv route, r = some (srv, route) →
        FromSources a i12 port route))
  · exact Ok.admissible1 (fun _ r => ∀ srv route, r = some (srv, route) →
        FromSources a i12 port route)
  · intro f ih server r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨p, _, b, _hr27⟩ := h; obtain ⟨-, b1, -, h⟩ := _hr27
      split at h
      · ok_simp h
        obtain ⟨o2, ho2, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
        · rename_i route0
          rw [ok_eq_ok] at h; subst h
          intro srv route hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, rfl⟩ := hr
          exact udp_source_src _ slot server id port _ ho2 route0 rfl
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem udp_route_src (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) → FromSource self.config port route) := by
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
      obtain ⟨p, _, count, _hr26⟩ := h; obtain ⟨-, h⟩ := _hr26
      exact udp_route_loop_src _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        0#usize r h
  · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem udp_route_loop_next (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option (U16 × U16)) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id port : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.udp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count server)
      (fun r => ∀ srv route, r = some (srv, route) → srv.val < count.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true ∧
          lookup.ready p srv i = ok true) := by
  apply tick.Dns.udp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv route, r = some (srv, route) → srv.val < count.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true ∧
          lookup.ready p srv i = ok true))
  · exact Ok.admissible1 (fun _ r => ∀ srv route, r = some (srv, route) → srv.val < count.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true ∧
          lookup.ready p srv i = ok true)
  · intro f ih server r h
    dsimp only at h
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨p, hp, b, _hr25⟩ := h; obtain ⟨hb, b1, hb1, h⟩ := _hr25
      cases hbb : (b && b1) with
      | true =>
        simp only [hbb, ↓reduceIte] at h
        rw [Bool.and_eq_true] at hbb
        obtain ⟨rfl, rfl⟩ := hbb
        ok_simp h
        obtain ⟨o2, -, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
        · rw [ok_eq_ok] at h; subst h
          intro srv route hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          refine ⟨(UScalar.lt_equiv _ _).mp hlt, fun p' hp' => ?_⟩
          rw [hp, ok_eq_ok] at hp'
          subst hp'
          exact ⟨hb, hb1⟩
      | false =>
        simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
        ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem server_count_le (l : Lookup S) (c : Usize) (h : lookup.server_count l = ok c) :
    c.val ≤ S.val := by
  unfold lookup.server_count at h
  split at h <;> (rw [ok_eq_ok] at h; subst h; scalar_tac)

/-- `udp_route` picks a server of the table that `is_next`. -/
theorem udp_route_next (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) → srv.val < S.val ∧
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          lookup.is_next p srv self.config.retry_limit all_in = ok true ∧
          lookup.ready p srv self.now = ok true) := by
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
      obtain ⟨p, _, count, _hr24⟩ := h; obtain ⟨hcount, h⟩ := _hr24
      have hc := server_count_le _ _ hcount
      intro srv route hr
      obtain ⟨h1, h2⟩ := udp_route_loop_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ 0#usize r h srv route hr
      exact ⟨by omega, h2⟩
  · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem tcp_route_loop_next (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option (U16 × U16)) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.tcp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id retry1 count server)
      (fun r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true) := by
  apply tick.Dns.tcp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true))
  · exact Ok.admissible1 (fun _ r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true)
  · intro f ih server r h
    dsimp only at h
    split at h
    · split at h
      · rename_i hlt
        ok_simp h
        obtain ⟨p, hp, b, _hr23⟩ := h; obtain ⟨hb, h⟩ := _hr23
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          ok_simp h
          obtain ⟨e, _, o2, _hr22⟩ := h; obtain ⟨-, h⟩ := _hr22
          split at h
          · ok_simp h
            obtain ⟨s1, -, h⟩ := h
            exact ih s1 r h
          · rw [ok_eq_ok] at h; subst h
            intro srv key hr
            simp only [Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, -⟩ := hr
            refine ⟨(UScalar.lt_equiv _ _).mp hlt, fun p' hp' => ?_⟩
            rw [hp, ok_eq_ok] at hp'
            subst hp'
            exact hb
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv key hr; cases hr

/-- `tcp_route` picks a server of the table that `is_next`. -/
theorem tcp_route_next (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id : U16) :
    Ok (tick.Dns.tcp_route self slot all_in id)
      (fun r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          lookup.is_next p srv self.config.retry_limit all_in = ok true) := by
  intro r h
  unfold tick.Dns.tcp_route at h
  ok_simp h
  obtain ⟨p, _, count, _hr21⟩ := h; obtain ⟨-, h⟩ := _hr21
  exact tcp_route_loop_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    0#usize r h

/-- What `udp_route` chose meets `send_inv`'s UDP premises. -/
theorem udp_route_ok {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (hslot : slot.val < L.val) (all_in : Bool)
    (id port : U16) (h : Inv cfg d s) (hd : (id, port) ∈ d) (srv : Usize) (route : Route)
    (hr : tick.Dns.udp_route s slot all_in id port = ok (some (srv, route))) :
    (∃ port, (id, port) ∈ d ∧ ∀ loc rem, route = .Udp loc rem → loc.port = port) ∧
    (∀ loc rem, route = .Udp loc rem →
      Dns.QueryPortRange (portFin loc.port) ∧ portFin loc.port ∉ excludedOf cfg ∧
        Dns.Endpoint.SameFamily (epOf loc) (epOf rem) ∧ (epOf loc).addr ∈ unicastOf cfg) := by
  have hx : s.config.excluded_count.val ≤ X.val := h.config ▸ h.cfgOk.excluded
  obtain ⟨hrange, hnex, loc0, _hr19⟩ := DnsEngineRetry.udp_route_rfc s slot all_in id port srv route hslot hx hr
  obtain ⟨rem0, hroute, hport, _hr20⟩ := _hr19; obtain ⟨hfam, -⟩ := _hr20
  obtain ⟨j, hj, hjc, _hr18⟩ := udp_route_src s slot all_in id port _ hr srv route rfl
  obtain ⟨remote, hsrc⟩ := _hr18
  subst hroute
  refine ⟨⟨port, hd, fun loc rem he => ?_⟩, fun loc rem he => ?_⟩
  · simp only [Route.Udp.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact hport
  · simp only [Route.Udp.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hcfg := h.config
    refine ⟨hport ▸ hrange, ?_, hfam, ?_⟩
    · rw [hport]; unfold excludedOf; rw [← hcfg]; exact hnex
    · simp only [Route.Udp.injEq] at hsrc
      obtain ⟨rfl, -⟩ := hsrc
      subst hcfg
      exact h.cfgOk.own j hj hjc

theorem service_udp_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : Inv cfg d s) :
    Ok (tick.Dns.service_udp s at_ slot all_in) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.service_udp at h'
  ok_simp h'
  obtain ⟨p, hp, o, _hr17⟩ := h'; obtain ⟨-, h'⟩ := _hr17
  obtain ⟨hs, rfl⟩ := rows_index _ _ _ hp
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, rfl⟩ := h'
    exact finish_inv s at_ _ h exhausted_ok s1 hs1
  split at h'
  · -- RFC 1035 7.2: no next server's wait has passed; the lookup waits.
    ok_simp h'
    obtain ⟨p1, back, hmut, rfl⟩ := h'
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine h.row slot _ ?_ rfl rfl rfl rfl
    exact rowOk_of_same (rowsOk_get h.rows slot hs) ⟨rfl, rfl, rfl⟩
      (SameCount.refl' rfl rfl rfl rfl rfl)
  · split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · rename_i pr hdraw
      obtain ⟨id, port⟩ := pr
      ok_simp h'
      obtain ⟨o, ho, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'
        exact {
          config := h.config,
          cfgOk := h.cfgOk,
          queue := h.queue,
          rows := h.rows,
          draw := (fun _ _ h => by cases h),
          dims := h.dims }
      · rename_i pr2
        obtain ⟨srv, route⟩ := pr2
        ok_simp h'
        obtain ⟨delay, _, s1, _hr16⟩ := h'; obtain ⟨hs1, rfl⟩ := _hr16
        obtain ⟨hdr, hudp⟩ := udp_route_ok s slot hs all_in id port h (h.draw id port hdraw) srv
          route ho
        obtain ⟨hsrv, hnx⟩ := udp_route_next s slot all_in id port _ ho srv route rfl
        replace hnx := fun p hp => (hnx p hp).1
        exact send_inv s slot srv route id delay all_in h hsrv (fun p hp => ⟨all_in, hnx p hp⟩)
          hdr hudp s1 hs1

theorem start_open_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (loc remote : Endpoint) (h : Inv cfg d s) :
    Ok (tick.Dns.start_open s slot loc remote) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.start_open at h'
  ok_simp h'
  obtain ⟨i, c, a, _hr12⟩ := h'; obtain ⟨hica, p, hp, _hr13⟩ := _hr12
  obtain ⟨i1, hi1, p1, _hr14⟩ := _hr13; obtain ⟨back, hmut, i2, _hr15⟩ := _hr14; obtain ⟨-, h'⟩ := _hr15
  have hc : c = s.config := by
    split at hica
    · ok_simp hica
      obtain ⟨_, _, _, _hr11⟩ := hica; obtain ⟨-, _, -, hh⟩ := _hr11
      simp only [Prod.mk.injEq] at hh
      exact hh.2.1.symm
    · simp only [ok_eq_ok, Prod.mk.injEq] at hica
      exact hica.2.1.symm
  subst hc
  obtain ⟨hs, rfl⟩ := rows_index _ _ _ hp
  obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  have hrow := rowsOk_get h.rows slot hs
  refine enqueue_inv _ (Queued.Connect loc remote) ?_ trivial s' h'
  refine h.row slot _ ?_ rfl rfl rfl rfl
  have hv := u32_pred hi1
  exact rowOk_of_same hrow ⟨rfl, rfl, rfl⟩ {
    sent := rfl,
    sent_count := rfl,
    udp_sends := rfl,
    tcp_sends := rfl,
    remaining_le := (by simp only; omega) }

theorem service_tcp_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : Inv cfg d s) :
    Ok (tick.Dns.service_tcp s at_ slot all_in) (fun r => Inv cfg d r.2) := by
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
        exact {
          config := h.config,
          cfgOk := h.cfgOk,
          queue := h.queue,
          rows := h.rows,
          draw := (fun _ _ h => by cases h),
          dims := h.dims }
      · rename_i pr2
        obtain ⟨srv, key⟩ := pr2
        ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        obtain ⟨hsrv, hnx⟩ := tcp_route_next s slot all_in id _ ho srv key rfl
        refine send_inv s slot srv (Route.Tcp key) id _ all_in h hsrv
          (fun p hp => ⟨all_in, hnx p hp⟩)
          ⟨port, h.draw id port hdraw, fun _ _ he => by cases he⟩ (fun _ _ he => by cases he) s1 hs1
  · ok_simp h'
    obtain ⟨p, _, choice, _hr10⟩ := h'; obtain ⟨-, h'⟩ := _hr10
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact start_open_inv s slot _ _ h s1 hs1
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact finish_inv s at_ _ h exhausted_ok s1 hs1

theorem service_one_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.service_one s at_) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.service_one at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨p, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨b, -, h'⟩ := h'
      split at h'
      · ok_simp h'
        obtain ⟨all_in, _, first, _hr9⟩ := h'; obtain ⟨-, i, -, h'⟩ := _hr9
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_inv s at_ _ h no_servers_ok s1 hs1
        · split at h'
          · exact service_tcp_inv s at_ slot all_in h r h'
          · exact service_udp_inv s at_ slot all_in h r h'
      · rw [ok_eq_ok] at h'; subst h'; exact h

theorem service_loop_inv {cfg : Config P X} {d : List (U16 × U16)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.service_loop s at_)
        (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s') := by
  apply tick.Dns.service_loop.fixpoint_induct
    (motive := fun f => ∀ s at_, Ok (f s at_)
      (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun s _ r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hs1 := service_one_inv s at_ hs _ h1
      split at h
      · exact ih s1 at_ r h hs1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hs1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem service_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (h : Inv cfg d s) :
    Ok (tick.Dns.service s) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.service at h'
  ok_simp h'
  obtain ⟨i, i1, i2, _hr5⟩ := h'; obtain ⟨i3, o, o1, _hr6⟩ := _hr5; obtain ⟨q, c, a, _hr7⟩ := _hr6
  obtain ⟨a1, i4, s0, _hr8⟩ := _hr7; obtain ⟨a2, a3, hl, rfl⟩ := _hr8
  obtain ⟨s2, hs2, he⟩ := service_loop_inv s 0#usize _ hl h
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨_, _, _, _hr1⟩ := he; obtain ⟨_, rfl, _, _hr2⟩ := _hr1; obtain ⟨rfl, rfl, rfl, _hr3⟩ := _hr2
  obtain ⟨_, _, _, _hr4⟩ := _hr3; obtain ⟨-, -⟩ := _hr4
  exact hs2.same rfl rfl rfl rfl


end DnsResolverInv
